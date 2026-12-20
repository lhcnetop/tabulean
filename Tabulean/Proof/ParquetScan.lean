import Tabulean.Proof.ParquetFooter

/-! # O leitor acha cada página de um chunk

`scanChunk` percorre os cabeçalhos de página sem ler os valores. `scanChunk_pages`: num chunk que é a
sequência de páginas gravadas por `page`, ele devolve cada uma com a posição, o tamanho, a contagem e
a codificação certos, e para no fim do chunk. Vale para páginas V1, V2 e de dicionário.
`scanChunk_encodeChunk` aplica isso aos chunks que `encodeChunk` grava sem dicionário. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.Thrift.W Tabulean.IO

/-- Os três tipos de página que o escritor grava, com o que vai no cabeçalho específico. -/
inductive PageKind where
  | dict (n : Nat)
  | v1 (nrows enc : Nat)
  | v2 (nrows nnull enc lv : Nat) (comp : Bool)

/-- Uma página gravada: cabeçalho e corpo (já comprimido). -/
structure WPage where
  kind : PageKind
  usize : Nat
  crc : Option UInt32
  body : ByteArray

namespace PageKind

/-- Número do tipo de página no formato. -/
def typ : PageKind → Nat
  | .dict _ => 2 | .v1 .. => 0 | .v2 .. => 3

/-- O cabeçalho específico, como `dataPage` e `encodeChunk` o montam. -/
def sub : PageKind → Nat × W
  | .dict n => (7, .struct #[(1, .i32 n), (2, .i32 0)])
  | .v1 nrows enc => (5, .struct #[(1, .i32 nrows), (2, .i32 enc), (3, .i32 3), (4, .i32 3)])
  | .v2 nrows nnull enc lv comp =>
    (8, .struct #[(1, .i32 nrows), (2, .i32 nnull), (3, .i32 nrows), (4, .i32 enc), (5, .i32 lv), (6, .i32 0),
      (7, .bool comp)])

/-- Linhas da página (dicionário não tem). -/
def rows : PageKind → Nat
  | .dict _ => 0 | .v1 n _ => n | .v2 n _ _ _ _ => n

/-- Limites de tamanho; em V2 os níveis cabem no corpo. -/
def Fits (csize : Nat) : PageKind → Prop
  | .dict n => n < 2 ^ 64
  | .v1 n e => n < 2 ^ 64 ∧ e < 2 ^ 64
  | .v2 n nn e lv _ => n < 2 ^ 64 ∧ nn < 2 ^ 64 ∧ e < 2 ^ 64 ∧ lv < 2 ^ 64 ∧ lv ≤ csize

end PageKind

namespace WPage

def header (p : WPage) : ByteArray :=
  W.encode (.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub))

/-- Os bytes da página no arquivo. -/
def bytes (p : WPage) : ByteArray := p.header ++ p.body

structure Fits (p : WPage) : Prop where
  usize : p.usize < 2 ^ 64
  csize : p.body.size < 2 ^ 64
  kind : p.kind.Fits p.body.size

/-- O que o leitor registra ao passar pela página gravada em `pos`, com `row` linhas já vistas, num chunk de tipo físico `ph`
(em FIXED_LEN_BYTE_ARRAY, o 7, PLAIN vira `encBig`). -/
def record (p : WPage) (pos row : Nat) (d : Option DictPage) (ps : Array Page) (ph : Nat := 0) : Option DictPage × Array Page :=
  let body := pos + p.header.size
  match p.kind with
  | .dict n => (some { body, csize := p.body.size, usize := p.usize, n, enc := dictEnc ph 0 }, ps)
  | .v1 nv enc => (d, ps.push { v2 := false, body, csize := p.body.size, usize := p.usize, nv, enc := pageEnc ph enc, dl := 0, rl := 0,
                                compressed := true, row })
  | .v2 nv _ enc lv comp => (d, ps.push { v2 := true, body, csize := p.body.size, usize := p.usize, nv, enc := pageEnc ph enc, dl := lv,
                                          rl := 0, compressed := comp, row })

end WPage

/-- O registro de todas as páginas, gravadas em sequência a partir de `pos`. -/
def recordAll (l : List WPage) (pos row : Nat) (d : Option DictPage) (ps : Array Page) (ph : Nat := 0) : Option DictPage × Array Page :=
  match l with
  | [] => (d, ps)
  | p :: rest =>
    let r := p.record pos row d ps ph
    recordAll rest (pos + p.bytes.size) (row + p.kind.rows) r.1 r.2 ph

theorem pageEnc_ne {ph : Nat} (h : ph ≠ 7) (e : Nat) : pageEnc ph e = e := by simp [pageEnc, h]
theorem dictEnc_ne {ph : Nat} (h : ph ≠ 7) (e : Nat) : dictEnc ph e = e := by simp [dictEnc, h]

theorem record_ne {ph : Nat} (h : ph ≠ 7) (p : WPage) (pos row : Nat) (d : Option DictPage) (ps : Array Page) :
    p.record pos row d ps ph = p.record pos row d ps := by
  unfold WPage.record; cases p.kind <;> simp only [pageEnc_ne h, dictEnc_ne h] <;> rfl

theorem recordAll_ne {ph : Nat} (h : ph ≠ 7) (l : List WPage) (pos row : Nat) (d : Option DictPage) (ps : Array Page) :
    recordAll l pos row d ps ph = recordAll l pos row d ps := by
  induction l generalizing pos row d ps with
  | nil => rfl
  | cons p rest ih => simp only [recordAll, record_ne h, ih]

def pagesBytes (ps : List WPage) : ByteArray := joined (ps.map WPage.bytes)
def pagesRows (ps : List WPage) : Nat := (ps.map (·.kind.rows)).sum

/-- Toda página é seguida (ou é ela mesma) de linhas: o leitor para quando já viu todas. -/
def Live : List WPage → Prop
  | [] => True
  | p :: rest => 0 < pagesRows (p :: rest) ∧ Live rest

theorem wf_header {p : WPage} (h : p.Fits) :
    (W.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub)).WF := by
  have hk := h.kind
  cases hp : p.kind with
  | dict n => rw [hp] at hk; exact wf_pageHeader (lt64 rfl) h.usize h.csize (lt64 rfl) (wf_dictHeader hk)
  | v1 n e => rw [hp] at hk; exact wf_pageHeader (lt64 rfl) h.usize h.csize (lt64 rfl) (wf_dataHeaderV1 hk.1 hk.2)
  | v2 n nn e lv c =>
    rw [hp] at hk
    exact wf_pageHeader (lt64 rfl) h.usize h.csize (lt64 rfl) (wf_dataHeaderV2 hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1)

/-- Os campos comuns a todos os cabeçalhos. -/
theorem header_fields (p : WPage) :
    let v := (W.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub)).toVal
    v.getNat 3 = some p.body.size ∧ v.getNat 2 = some p.usize ∧ v.getNat 1 = some p.kind.typ := by
  unfold pageHeader
  cases p.crc <;> simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?]

/-- O cabeçalho específico está no campo que o leitor procura. -/
theorem header_sub (p : WPage) :
    (W.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub)).toVal.field p.kind.sub.1 =
      some p.kind.sub.2.toVal := by
  unfold pageHeader
  cases p.crc <;> cases p.kind <;> simp [toVal, toFields, Val.field, PageKind.sub]

theorem encode_pos (fs : Array (Nat × W)) : 0 < (W.encode (.struct fs)).size := by
  simp [W.encode, writeVal]

/-- Estado da varredura: posição, linhas vistas, dicionário e páginas. -/
abbrev ScanSt := Nat × Nat × Option DictPage × Array Page

/-- O laço de `scanChunk`, por indução nas páginas. `f` é o corpo do laço, descrito por duas hipóteses:
para quando viu todas as linhas e, diante de uma página gravada, a registra e avança. -/
theorem scan_loop {bs : ByteArray} {stop last ph : Nat} {f : Nat → ScanSt → Except String (ForInStep ScanSt)}
    (hdone : ∀ i (s : ScanSt), last ≤ s.2.1 → f i s = pure (.done s))
    (hpage : ∀ i (pre suf : ByteArray) (p : WPage) (s : ScanSt), bs = pre ++ p.bytes ++ suf → p.Fits →
      s.1 = pre.size → s.2.1 < last → pre.size + p.bytes.size ≤ stop →
      f i s = pure (.yield (pre.size + p.bytes.size, s.2.1 + p.kind.rows, p.record pre.size s.2.1 s.2.2.1 s.2.2.2 ph))) :
    ∀ (ps : List WPage) (pre suf : ByteArray) (a n row : Nat) (d : Option DictPage) (pgs : Array Page),
      bs = pre ++ pagesBytes ps ++ suf → (∀ p ∈ ps, p.Fits) → Live ps → row + pagesRows ps = last →
      pre.size + (pagesBytes ps).size ≤ stop → ps.length < n →
      forIn (List.range' a n) (pre.size, row, d, pgs) f =
        pure (pre.size + (pagesBytes ps).size, last, recordAll ps pre.size row d pgs ph) := by
  intro ps
  induction ps with
  | nil =>
    intro pre suf a n row d pgs _ _ _ hr _ hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [pagesRows] at hr
    rw [List.range'_succ, List.forIn_cons, hdone _ _ (by simp [hr])]
    simp [pagesBytes, joined, recordAll, hr]
  | cons p ps ih =>
    intro pre suf a n row d pgs hb hf hl hr hs hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hb' : bs = pre ++ p.bytes ++ (pagesBytes ps ++ suf) := by
      rw [hb]; simp [pagesBytes, joined, ByteArray.append_assoc]
    have hz : (pagesBytes (p :: ps)).size = p.bytes.size + (pagesBytes ps).size := by simp [pagesBytes, joined]
    have hrr : pagesRows (p :: ps) = p.kind.rows + pagesRows ps := by simp [pagesRows]
    have hl1 := hl.1
    rw [List.range'_succ, List.forIn_cons,
      hpage a pre _ p _ hb' (hf p List.mem_cons_self) rfl (by dsimp only; omega) (by omega)]
    simp only [pure_bind]
    have := ih (pre ++ p.bytes) suf (a + 1) n (row + p.kind.rows) (p.record pre.size row d pgs ph).1
      (p.record pre.size row d pgs ph).2 (by rw [hb', ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc])
      (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hl.2 (by omega) (by simp; omega) (by simp at hn; omega)
    simp only [ByteArray.size_append] at this
    rw [this, hz]
    simp only [recordAll, Nat.add_assoc]

/-- O escritor só usa FIXED_LEN_BYTE_ARRAY nos decimais de 128 bits. -/
theorem physOf_ne (t : DType) (h : t.prim ≠ .int128) : physOf t ≠ 7 := by
  unfold physOf; cases hp : t.prim <;> first | decide | exact absurd hp h

/-- Um tipo de largura fixa de até 8 bytes não é de 128 bits. -/
theorem prim_ne_of_width {t : DType} (h : width t ≤ 8) : t.prim ≠ .int128 := by
  intro e; unfold width at h; rw [e] at h; exact absurd h (by decide)

/-- De um chunk que é a sequência `ps` de páginas, em qualquer posição do arquivo, `scanChunk` tira o
registro de cada uma. -/
theorem scanChunk_pagesP (pre suf : ByteArray) (ps : List WPage) (cm : ColMeta) (rowBase rows : Nat)
    (hf : ∀ p ∈ ps, p.Fits) (hl : Live ps) (hr : pagesRows ps = rows)
    (hsz : cm.totalCompressed = (pagesBytes ps).size)
    (hstart : (cm.dictPageOffset = none ∧ cm.dataPageOffset = pre.size) ∨
      (cm.dictPageOffset = some pre.size ∧ 0 < pre.size ∧ pre.size < cm.dataPageOffset)) :
    scanChunk (pre ++ pagesBytes ps ++ suf) cm rowBase rows =
      .ok (let r := recordAll ps pre.size rowBase none #[] cm.physType
           { codec := cm.codec, dict := r.1, pages := r.2 }) := by
  have hlen : ps.length ≤ (pagesBytes ps).size := by
    clear hf hl hr hsz
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have : 0 < p.header.size := encode_pos _
      simp only [pagesBytes, List.map_cons, joined, ByteArray.size_append, List.length_cons, WPage.bytes] at ih ⊢
      omega
  have hbig : ¬ pre.size + (pagesBytes ps).size > (pre ++ pagesBytes ps ++ suf).size := by simp
  obtain ⟨start, hst, hstart⟩ : ∃ start, start = pre.size ∧
      scanChunk (pre ++ pagesBytes ps ++ suf) cm rowBase rows = scanChunk (pre ++ pagesBytes ps ++ suf)
        { cm with dictPageOffset := none, dataPageOffset := start } rowBase rows := by
    refine ⟨pre.size, rfl, ?_⟩
    unfold scanChunk
    rcases hstart with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp only [h1, h2]
    · simp only [h1, h2, h3, decide_true, Bool.and_self, ↓reduceIte]
  rw [hstart, hst]
  unfold scanChunk
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', hsz, hbig, ↓reduceIte]
  rw [scan_loop (stop := pre.size + (pagesBytes ps).size) (last := rowBase + rows) ?_ ?_ ps pre suf _ _ _ _ _ rfl hf hl
    (by omega) (by omega) (by simp [Std.Legacy.Range.size]; omega)]
  · simp; rfl
  · intro i s hs
    simp [hs]
  · intro i pre' suf' p s hb hp h1 h2 h3
    obtain ⟨pos, row, d, pgs⟩ := s
    simp only at h1 h2 ⊢
    subst h1
    have hh : 0 < p.header.size := encode_pos _
    have hbs : p.bytes.size = p.header.size + p.body.size := by simp [WPage.bytes]
    have hrd : readStruct (pre' ++ p.bytes ++ suf') pre'.size =
        .ok ((W.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub)).toVal,
          pre'.size + p.header.size) := by
      have := readStruct_encode pre' (p.body ++ suf') _ (wf_header hp)
      have e : pre' ++ p.bytes ++ suf' = pre' ++ p.header ++ (p.body ++ suf') := by
        simp [WPage.bytes, ByteArray.append_assoc]
      rw [e]
      exact this
    have c1 : (decide (row ≥ rowBase + rows) || decide (pre'.size ≥ pre.size + (pagesBytes ps).size)) = false := by
      simp; omega
    rw [hb, hrd]
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e3, e2, e1⟩ := header_fields p
    have c2 : ¬ pre'.size + p.header.size + p.body.size > pre.size + (pagesBytes ps).size := by omega
    have ok_bind : ∀ {α β : Type} (x : α) (g : α → Except String β), (Except.ok x >>= g) = g x := fun _ _ => rfl
    simp only [ok_bind, e1, e2, e3, Option.getD_some, c2, ↓reduceIte]
    have e4 := header_sub p
    have hk := hp.kind
    rw [hbs, ← Nat.add_assoc]
    unfold WPage.record
    generalize (W.struct (pageHeader p.kind.typ p.usize p.body.size p.crc p.kind.sub)).toVal = v at *
    generalize p.kind = k at *
    cases k with
    | dict n =>
      simp only [PageKind.typ, PageKind.sub, PageKind.rows] at e4 ⊢
      rw [e4]
      simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?]
    | v1 n e =>
      simp only [PageKind.typ, PageKind.sub, PageKind.rows] at e4 ⊢
      rw [e4]
      simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?]
    | v2 n nn e lv c =>
      have hlv : ¬ lv > p.body.size := by have := hk.2.2.2.2; omega
      simp only [PageKind.typ, PageKind.sub, PageKind.rows] at e4 ⊢
      rw [e4]
      simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?, Val.bool?, hlv]

/-- `scanChunk_pagesP` fora de FIXED_LEN_BYTE_ARRAY: as encodings ficam como gravadas. -/
theorem scanChunk_pages (pre suf : ByteArray) (ps : List WPage) (cm : ColMeta) (rowBase rows : Nat)
    (hph : cm.physType ≠ 7) (hf : ∀ p ∈ ps, p.Fits) (hl : Live ps) (hr : pagesRows ps = rows)
    (hsz : cm.totalCompressed = (pagesBytes ps).size)
    (hstart : (cm.dictPageOffset = none ∧ cm.dataPageOffset = pre.size) ∨
      (cm.dictPageOffset = some pre.size ∧ 0 < pre.size ∧ pre.size < cm.dataPageOffset)) :
    scanChunk (pre ++ pagesBytes ps ++ suf) cm rowBase rows =
      .ok (let r := recordAll ps pre.size rowBase none #[]
           { codec := cm.codec, dict := r.1, pages := r.2 }) := by
  rw [scanChunk_pagesP pre suf ps cm rowBase rows hf hl hr hsz hstart, recordAll_ne hph]

/-! ## As páginas que `encodeChunk` grava sem dicionário -/

/-- A página que `dataPage` grava, com níveis `lv` e valores `vals`. -/
def dataPageOf (o : WriteOpts) (nrows nnull enc : Nat) (lv vals : ByteArray) : WPage :=
  let pieces : Pieces := if o.pageV2 then #[lv, compressBody o.codec vals]
    else
      let pre := wr32 (ByteArray.replicate 4 0) 0 lv.size.toUInt32 ++ lv
      if o.codec == .uncompressed then #[pre, vals] else #[compressBody o.codec (pre ++ vals)]
  { kind := if o.pageV2 then .v2 nrows nnull enc lv.size (o.codec != .uncompressed) else .v1 nrows enc
    usize := if o.pageV2 then lv.size + vals.size else 4 + lv.size + vals.size
    crc := if o.crc then some (crc32Pieces pieces) else none
    body := joined pieces.toList }

theorem size_wr32 (a : ByteArray) (i : Nat) (v : UInt32) : (wr32 a i v).size = a.size := by
  unfold wr32; dsimp only; split
  · exact W32.size_uset ..
  · rfl

theorem dataPage_bytes (o : WriteOpts) (nrows nnull enc : Nat) (lv vals : ByteArray) :
    joined (dataPage o nrows nnull enc lv vals).1.toList = (dataPageOf o nrows nnull enc lv vals).bytes := by
  unfold dataPage dataPageOf page WPage.bytes WPage.header
  cases h : o.pageV2
  · simp [joined, PageKind.typ, PageKind.sub, pieces_size, size_wr32, Buf.size_replicate]
  · simp [joined, PageKind.typ, PageKind.sub, pieces_size]

/-- A página das linhas `[s, e)` de uma coluna gravada sem dicionário. -/
def plainPage (o : WriteOpts) (c : RawCol) (s e : Nat) : WPage :=
  let cnt := E.countValid c.valid s e
  dataPageOf o (e - s) (e - s - cnt) 0 (E.defLevels c.valid s e cnt) (match c.vals with
    | .fixed w src => E.compactFixed w src c.valid s e cnt
    | .bits src => E.compactBits src c.valid s e cnt
    | .str offs data => E.plainStr offs data c.valid s e cnt)

/-- As páginas das linhas `[a, b)`. -/
def plainPages (o : WriteOpts) (c : RawCol) (a b : Nat) : List WPage :=
  (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList.map fun x => plainPage o c x.1 x.2

/-- Laço que acrescenta pedaços ao primeiro componente do estado. -/
theorem foldl_pieces {α σ : Type} (f : Pieces × σ → α → Pieces × σ) (g : α → List ByteArray) (l : List α)
    (h : ∀ s x, x ∈ l → (f s x).1.toList = s.1.toList ++ g x) :
    ∀ s, (l.foldl f s).1.toList = s.1.toList ++ l.flatMap g := by
  induction l with
  | nil => intro s; simp
  | cons x l ih =>
    intro s
    rw [List.foldl_cons, ih (fun s y hy => h s y (List.mem_cons_of_mem _ hy)), h s x List.mem_cons_self]
    simp

theorem flatMap_indices {α β : Type} (arr : Array α) (g : α → List β)
    (hr : ∀ i ∈ List.range' 0 arr.size, i < arr.size) :
    (List.range' 0 arr.size).attach.flatMap (fun x => g (arr[x.1]'(hr x.1 x.2))) = arr.toList.flatMap g := by
  have e : (List.range' 0 arr.size).attach.map (fun x => arr[x.1]'(hr x.1 x.2)) = arr.toList := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [← e, List.flatMap_map]

theorem forIn'_pieces {α σ : Type} (arr : Array α)
    (F : (i : Nat) → i ∈ List.range' 0 arr.size → Pieces × σ → Pieces × σ) (g : α → List ByteArray)
    (h : ∀ i hi s (hi' : i < arr.size), (F i hi s).1.toList = s.1.toList ++ g arr[i]) (s0 : Pieces × σ) :
    (forIn' (m := Id) (List.range' 0 arr.size) s0 fun i hi s => pure (.yield (F i hi s))).1.toList =
      s0.1.toList ++ arr.toList.flatMap g := by
  have hr : ∀ i ∈ List.range' 0 arr.size, i < arr.size := by intro i hi; simp at hi; exact hi
  rw [List.forIn'_pure_yield_eq_foldl]
  refine (foldl_pieces (fun s (x : {i // i ∈ List.range' 0 arr.size}) => F x.1 x.2 s)
    (fun x => g (arr[x.1]'(hr x.1 x.2))) _ ?_ s0).trans ?_
  · intro s x _; exact h _ _ _ _
  · rw [flatMap_indices arr g hr]

theorem joined_flatMap {α : Type} (g : α → List ByteArray) (l : List α) :
    joined (l.flatMap g) = joined (l.map fun x => joined (g x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [joined, joined_append, ih]

/-- Sem dicionário, um chunk é a sequência das suas páginas de dados, e nada mais. -/
theorem encodeChunk_bytes {o : WriteOpts} (hd : o.dictionary = false) (c : RawCol) (a b : Nat) :
    joined (encodeChunk o c a b).pieces.toList = pagesBytes (plainPages o c a b) := by
  have hz : ∀ n, [:n].size = n := by intro n; simp [Std.Legacy.Range.size]
  unfold encodeChunk
  simp only [Id.run, hd, Bool.not_false, ↓reduceIte, Std.Legacy.Range.forIn'_eq_forIn'_range', hz]
  refine (congrArg joined (forIn'_pieces (pageBounds (max 8 (o.pageRows / 8 * 8)) a b) _
    (fun x => (dataPage o (x.2 - x.1) (x.2 - x.1 - E.countValid c.valid x.1 x.2) 0
      (E.defLevels c.valid x.1 x.2 (E.countValid c.valid x.1 x.2)) (match c.vals with
        | .fixed w src => E.compactFixed w src c.valid x.1 x.2 (E.countValid c.valid x.1 x.2)
        | .bits src => E.compactBits src c.valid x.1 x.2 (E.countValid c.valid x.1 x.2)
        | .str offs data => E.plainStr offs data c.valid x.1 x.2 (E.countValid c.valid x.1 x.2))).1.toList) ?_ _)).trans ?_
  · intro i hi s hi'
    have hc : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
        E.countValid c.valid (pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i].1
          (pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i].2 := by
      rw [getElem!_pos _ i (by simpa using hi')]; simp
    simp only [hc, Array.toList_append]
    rfl
  · simp only [List.nil_append, joined_flatMap, dataPage_bytes]
    unfold pagesBytes plainPages
    rw [List.map_map]
    rfl

/-! ### Fronteiras das páginas -/

/-- `pageBounds` como recursão. -/
def boundsFrom (pr b : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f + 1, s => if s < b then (s, min b (s + pr)) :: boundsFrom pr b f (s + pr) else []

theorem pageBounds_eq (pr a b : Nat) : (pageBounds pr a b).toList = boundsFrom pr b ((b - a) / pr + 1) a := by
  have h : ∀ (f i s : Nat) (out : Array (Nat × Nat)),
      ((List.range' i f).foldl (fun (st : Array (Nat × Nat) × Nat) _ =>
        if st.2 < b then (st.1.push (st.2, min b (st.2 + pr)), st.2 + pr) else st) (out, s)).1.toList =
      out.toList ++ boundsFrom pr b f s := by
    intro f
    induction f with
    | zero => intro i s out; simp [boundsFrom]
    | succ f ih =>
      intro i s out
      rw [List.range'_succ, List.foldl_cons]
      by_cases hs : s < b
      · simp only [hs, ↓reduceIte, ih, boundsFrom]; simp
      · simp only [hs, ↓reduceIte, ih, boundsFrom]
        cases f <;> simp [boundsFrom, hs]
  have hf : (fun (_ : Nat) (st : Array (Nat × Nat) × Nat) =>
        if st.2 < b then (pure (ForInStep.yield (st.1.push (st.2, min b (st.2 + pr)), st.2 + pr)) : Id _)
        else pure (ForInStep.yield (st.1, st.2))) =
      fun _ st => pure (ForInStep.yield
        (if st.2 < b then (st.1.push (st.2, min b (st.2 + pr)), st.2 + pr) else st)) := by
    funext _ st; split <;> rfl
  unfold pageBounds
  have hz : ∀ n, [:n].size = n := by intro n; simp [Std.Legacy.Range.size]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hf, List.forIn_pure_yield_eq_foldl, hz]
  exact (h ((b - a) / pr + 1) 0 a #[]).trans (by simp)

/-- As páginas cobrem as linhas `[a, b)` e nenhuma é vazia. -/
theorem boundsFrom_spec {pr b : Nat} (hp : 0 < pr) : ∀ (f s : Nat), b - s < f * pr → 
    ((boundsFrom pr b f s).map fun x => x.2 - x.1).sum = b - s ∧ ∀ x ∈ boundsFrom pr b f s, x.1 < x.2 ∧ x.2 ≤ b := by
  intro f
  induction f with
  | zero => intro s h; omega
  | succ f ih =>
    intro s h
    rw [Nat.succ_mul] at h
    by_cases hs : s < b
    · simp only [boundsFrom, hs, ↓reduceIte, List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hl : s + pr < b
      · obtain ⟨h1, h2⟩ := ih (s + pr) (by omega)
        refine ⟨by rw [h1]; omega, ?_⟩
        rintro x (rfl | hx)
        · simp only; omega
        · exact h2 x hx
      · have : boundsFrom pr b f (s + pr) = [] := by cases f <;> simp [boundsFrom, hl]
        rw [this]
        refine ⟨by simp; omega, ?_⟩
        rintro x (rfl | hx)
        · simp only; omega
        · simp at hx
    · simp only [boundsFrom, hs, ↓reduceIte]
      simp; omega

theorem pageBounds_spec {pr : Nat} (hp : 0 < pr) (a b : Nat) :
    ((pageBounds pr a b).toList.map fun x => x.2 - x.1).sum = b - a ∧
      ∀ x ∈ (pageBounds pr a b).toList, x.1 < x.2 ∧ x.2 ≤ b := by
  rw [pageBounds_eq]
  refine boundsFrom_spec hp _ _ ?_
  have := Nat.lt_div_mul_add (a := b - a) hp
  rw [Nat.succ_mul]; omega

theorem plainPage_rows (o : WriteOpts) (c : RawCol) (s e : Nat) : (plainPage o c s e).kind.rows = e - s := by
  unfold plainPage dataPageOf
  cases h : o.pageV2 <;> simp [PageKind.rows]

/-- `Fits` se resume a limites de tamanho: que os níveis de V2 cabem no corpo é fato do codificador. -/
theorem plainPage_fits {o : WriteOpts} {c : RawCol} {s e : Nat} (h1 : e - s < 2 ^ 64)
    (h2 : (plainPage o c s e).usize < 2 ^ 64) (h3 : (plainPage o c s e).body.size < 2 ^ 64) :
    (plainPage o c s e).Fits := by
  refine ⟨h2, h3, ?_⟩
  unfold plainPage dataPageOf at h3 ⊢
  cases h : o.pageV2
  · simp only [Bool.false_eq_true, ↓reduceIte, PageKind.Fits]
    exact ⟨h1, by decide⟩
  · simp only [h, ↓reduceIte, PageKind.Fits, joined, ByteArray.size_append] at h3 ⊢
    refine ⟨h1, by omega, by decide, by omega, by omega⟩

theorem live_of_pos (ps : List WPage) (h : ∀ p ∈ ps, 0 < p.kind.rows) : Live ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    have := h p List.mem_cons_self
    exact ⟨by simp [pagesRows]; omega, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem plainPages_rows (o : WriteOpts) (c : RawCol) (a b : Nat) :
    pagesRows (plainPages o c a b) = b - a ∧ Live (plainPages o c a b) := by
  obtain ⟨h1, h2⟩ := pageBounds_spec (pr := max 8 (o.pageRows / 8 * 8)) (by omega) a b
  constructor
  · rw [← h1]; simp [pagesRows, plainPages, Function.comp_def, plainPage_rows]
  · apply live_of_pos
    intro p hp
    simp only [plainPages, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have := h2 x hx
    rw [plainPage_rows]; omega

/-- **O leitor percorre o chunk do escritor:** sem dicionário, `scanChunk` devolve as páginas das linhas
`[a, b)`, cada uma com a posição do corpo, o tamanho, a contagem e a primeira linha certas. O chunk pode
estar em qualquer posição do arquivo; `chunkMeta` é o que `readFooter_writeRaw` diz que o leitor tem. -/
theorem scanChunk_encodeChunk {o : WriteOpts} (hd : o.dictionary = false) (c : RawCol) (a b : Nat)
    (hf : ∀ p ∈ plainPages o c a b, p.Fits) (pre suf : ByteArray) (rowBase : Nat) :
    let ch := encodeChunk o c a b
    scanChunk (pre ++ joined ch.pieces.toList ++ suf) (chunkMeta o.codec c ch pre.size) rowBase (b - a) =
      .ok { codec := o.codec.id, dict := (recordAll (plainPages o c a b) pre.size rowBase none #[] (physOf c.t)).1
            pages := (recordAll (plainPages o c a b) pre.size rowBase none #[] (physOf c.t)).2 } := by
  dsimp only
  have hn : (encodeChunk o c a b).dictLen = none := by
    unfold encodeChunk
    simp only [Id.run, hd]
    rfl
  have hz : (encodeChunk o c a b).size = (pagesBytes (plainPages o c a b)).size := by
    rw [encodeChunk_size, pieces_size, encodeChunk_bytes hd]
  rw [encodeChunk_bytes hd]
  exact scanChunk_pagesP pre suf _ _ rowBase (b - a) hf (plainPages_rows o c a b).2 (plainPages_rows o c a b).1 hz
    (Or.inl (by simp [chunkMeta, hn]))

end Tabulean.Parquet
