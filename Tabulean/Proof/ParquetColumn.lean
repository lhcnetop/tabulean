import Tabulean.Proof.ParquetDecode

/-! # Uma coluna inteira volta como foi gravada

As páginas de uma coluna, de todos os row groups, formam uma cadeia que cobre as linhas `[0, n)`
(`Chain`); percorrê-la preenche o buffer (`finish_loop`). `columnTask_dense`: a tarefa que lê a coluna
devolve o buffer original. Largura fixa, sem nulos, sem dicionário e sem compressão.

`ChainP` e `columnTask_loop` são as versões gerais, usadas também nas colunas com nulos (`ParquetNullsRoundtrip`). -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.Thrift.W Tabulean.IO

/-- O que `columnTask` guarda de cada página: dicionário, registro e página descomprimida. -/
abbrev Job := Task (Except String (Option Dict)) × Page × Task (Except String PageBuf)

/-- `js` são as páginas das linhas `[s, r)` da coluna `c`, em ordem e sem buracos, cada uma gravada em
algum lugar do arquivo `bs`. -/
inductive Chain (o : WriteOpts) (c : RawCol) (bs : ByteArray) : Nat → List Job → Nat → Prop where
  | nil (s : Nat) : Chain o c bs s [] s
  | cons {s e r : Nat} {j : Job} {js : List Job} (pre suf : ByteArray) (hse : s < e)
      (hb : bs = pre ++ (plainPage o c s e).bytes ++ suf) (hd : j.1.get = .ok none)
      (hp : j.2.1 = plainRec o c s e pre.size s) (ht : j.2.2.get = pageBuf true bs o.codec.id j.2.1)
      (h : Chain o c bs e js r) : Chain o c bs s (j :: js) r

theorem Chain.le {o : WriteOpts} {c : RawCol} {bs : ByteArray} {s r : Nat} {js : List Job} (h : Chain o c bs s js r) :
    s ≤ r := by
  induction h with
  | nil => omega
  | cons => omega

theorem Chain.append {o : WriteOpts} {c : RawCol} {bs : ByteArray} {s m r : Nat} {js ks : List Job}
    (h : Chain o c bs s js m) (h' : Chain o c bs m ks r) : Chain o c bs s (js ++ ks) r := by
  induction h with
  | nil => exact h'
  | cons pre suf hse hb hd hp ht _ ih => exact .cons pre suf hse hb hd hp ht (ih h')

/-- `Chain` em que toda página `[s, e)` satisfaz `P` (alinhamento e tamanho, nas colunas com nulos). -/
inductive ChainP (P : Nat → Nat → Prop) (o : WriteOpts) (c : RawCol) (bs : ByteArray) : Nat → List Job → Nat → Prop where
  | nil (s : Nat) : ChainP P o c bs s [] s
  | cons {s e r : Nat} {j : Job} {js : List Job} (pre suf : ByteArray) (hse : s < e) (hP : P s e)
      (hb : bs = pre ++ (plainPage o c s e).bytes ++ suf) (hd : j.1.get = .ok none)
      (hp : j.2.1 = plainRec o c s e pre.size s) (ht : j.2.2.get = pageBuf true bs o.codec.id j.2.1)
      (h : ChainP P o c bs e js r) : ChainP P o c bs s (j :: js) r

theorem ChainP.chain {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray} {s r : Nat} {js : List Job}
    (h : ChainP P o c bs s js r) : Chain o c bs s js r := by
  induction h with
  | nil s => exact .nil s
  | cons pre suf hse _ hb hd hp ht _ ih => exact .cons pre suf hse hb hd hp ht ih

theorem Chain.chainP {o : WriteOpts} {c : RawCol} {bs : ByteArray} {s r : Nat} {js : List Job}
    (h : Chain o c bs s js r) : ChainP (fun _ _ => True) o c bs s js r := by
  induction h with
  | nil s => exact .nil s
  | cons pre suf hse hb hd hp ht _ ih => exact .cons pre suf hse trivial hb hd hp ht ih

theorem ChainP.append {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray} {s m r : Nat} {js ks : List Job}
    (h : ChainP P o c bs s js m) (h' : ChainP P o c bs m ks r) : ChainP P o c bs s (js ++ ks) r := by
  induction h with
  | nil => exact h'
  | cons pre suf hse hP hb hd hp ht _ ih => exact .cons pre suf hse hP hb hd hp ht (ih h')

/-! ## Das páginas ao buffer da coluna -/

/-- Hipóteses sobre uma coluna de largura fixa, sem nulos, com `n` linhas. -/
structure Dense (c : RawCol) (n w : Nat) (src : ByteArray) : Prop where
  width : width c.t = w
  pos : 0 < w
  valid : c.valid = none
  vals : c.vals = .fixed w src
  size : src.size = n * w
  small : n * 8 < USize.size

theorem extract_append_rows (src : ByteArray) {a b : Nat} (h : a ≤ b) :
    src.extract 0 a ++ src.extract a b = src.extract 0 b := by
  simp [ByteArray.extract_append_extract, h]

/-- Percorrer a cadeia preenche o buffer com as linhas da coluna, e nenhum nulo é contado. -/
theorem finish_loop {o : WriteOpts} {c : RawCol} {bs : ByteArray} {n w : Nat} {src : ByteArray}
    (hc : o.codec = .uncompressed) (hD : Dense c n w src) (hbs : bs.size < USize.size)
    {f : Job → ColState → Except String (ForInStep ColState)}
    (hf : ∀ j st, f j st = (do
      let d ← j.1.get
      let pb ← j.2.2.get
      let st ← decodeInto c.t true d j.2.1 pb j.2.1.row st
      pure (.yield st))) {s r : Nat} {js : List Job} (h : Chain o c bs s js r) :
    r ≤ n → ∀ st : ColState, Filled (n * w) st.vals (src.extract 0 (s * w)) → st.nulls = 0 →
      ∃ st', forIn js st f = .ok st' ∧ Filled (n * w) st'.vals (src.extract 0 (r * w)) ∧ st'.nulls = 0 := by
  induction h with
  | nil s => intro _ st h1 h2; exact ⟨st, rfl, h1, h2⟩
  | @cons s e r j js pre suf hse hb hd hp ht h ih =>
    intro hr st h1 h2
    have her := h.le
    have hsm := hD.small
    have hus := usize_le
    have hew : e * w ≤ n * w := Nat.mul_le_mul_right _ (by omega)
    have hsw : s * w ≤ e * w := Nat.mul_le_mul_right _ (by omega)
    have hws : (e - s) * w = e * w - s * w := Nat.sub_mul ..
    have hsz := hD.size
    have hU : 2 ^ 32 ≤ USize.size := USize.le_size
    obtain ⟨pb, valid, e1, e2⟩ := decodePage_plain (o := o) (s := s) (e := e) hc hD.valid hD.vals hD.width hD.pos (by omega)
      (by omega) pre suf (by rw [← hb]; exact hbs) (by have : 2 ^ 64 < 128 ^ 10 := by decide
                                                       omega) (by omega) s st none
    rw [← hb, ← hp] at e1
    rw [← hp] at e2
    have hrow : j.2.1.row = s := by rw [hp]; rfl
    have hstep : f j st = .ok (.yield ⟨(src.extract (s * w) (e * w)).copySlice 0 st.vals (s * w) ((e - s) * w) false, valid,
        st.nulls⟩) := by
      rw [hf, hd, ht, e1, hrow]
      simp only [bind, Except.bind]
      rw [e2]; rfl
    have hF := h1.copy (src.extract (s * w) (e * w)) (by simp; omega)
    have z1 : (src.extract 0 (s * w)).size = s * w := by simp; omega
    have z2 : (src.extract (s * w) (e * w)).size = (e - s) * w := by simp; omega
    rw [z1, z2, extract_append_rows src hsw] at hF
    obtain ⟨st', i1, i2, i3⟩ := ih hr ⟨_, valid, st.nulls⟩ hF h2
    refine ⟨st', ?_, i2, i3⟩
    rw [List.forIn_cons, hstep]
    exact i1

/-! ## Do chunk à cadeia -/

/-- As páginas de um chunk, registradas em sequência, cobrem `[s, b)`. `I` vale em todo início de página. -/
theorem recordAll_chainP {P : Nat → Nat → Prop} {I : Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray} {pr b : Nat}
    (hpr : 0 < pr) (hI : ∀ s, I s → I (s + pr)) (hP : ∀ s e, I s → e ≤ s + pr → P s e) (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p) :
    ∀ (f s : Nat) (pre suf : ByteArray) (acc : Array Page), I s → s ≤ b → b - s < f * pr →
      let ps := (boundsFrom pr b f s).map fun x => plainPage o c x.1 x.2
      bs = pre ++ pagesBytes ps ++ suf →
      ∃ recs, recordAll ps pre.size s none acc = (none, acc ++ recs) ∧ ChainP P o c bs s (recs.toList.map mk) b := by
  intro f
  induction f with
  | zero => intro s pre suf acc _ _ h; omega
  | succ f ih =>
    intro s pre suf acc hs0 hsb h ps hbs
    rw [Nat.succ_mul] at h
    by_cases hs : s < b
    · have hps : ps = plainPage o c s (min b (s + pr)) :: (boundsFrom pr b f (s + pr)).map fun x => plainPage o c x.1 x.2 := by
        simp [ps, boundsFrom, hs]
      have key : ∀ (rest : List WPage) (e : Nat), e = min b (s + pr) → ps = plainPage o c s e :: rest →
          (∀ pre' acc', bs = pre' ++ pagesBytes rest ++ suf → ∃ recs, recordAll rest pre'.size e none acc' = (none, acc' ++ recs) ∧
            ChainP P o c bs e (recs.toList.map mk) b) →
          ∃ recs, recordAll ps pre.size s none acc = (none, acc ++ recs) ∧ ChainP P o c bs s (recs.toList.map mk) b := by
        intro rest e he hr hk
        obtain ⟨recs, k1, k2⟩ := hk (pre ++ (plainPage o c s e).bytes) (acc.push (plainRec o c s e pre.size s)) (by
          rw [hbs, hr]; simp [pagesBytes, joined, ByteArray.append_assoc])
        refine ⟨#[plainRec o c s e pre.size s] ++ recs, ?_, ?_⟩
        · rw [hr]
          simp only [recordAll, record_plainPage, plainPage_rows]
          rw [ByteArray.size_append] at k1
          rw [show s + (e - s) = e by omega, k1]
          simp
        · obtain ⟨m1, m2, m3⟩ := hmk (plainRec o c s e pre.size s)
          simp only [Array.toList_append, List.cons_append, List.nil_append, List.map_cons]
          refine .cons pre (pagesBytes rest ++ suf) (by omega) (hP s e hs0 (by omega)) ?_ m1 m2 (by rw [m2]; exact m3) k2
          rw [hbs, hr]; simp [pagesBytes, joined, ByteArray.append_assoc]
      refine key _ _ rfl hps ?_
      by_cases hl : s + pr ≤ b
      · rw [show min b (s + pr) = s + pr by omega]
        intro pre' acc' hb'
        exact ih (s + pr) pre' suf acc' (hI s hs0) hl (by omega) hb'
      · have : boundsFrom pr b f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < b by omega]
        rw [this, show min b (s + pr) = b by omega]
        intro pre' acc' _
        exact ⟨#[], by simp [recordAll], .nil b⟩
    · have : s = b := by omega
      subst this
      have : ps = [] := by simp [ps, boundsFrom]
      rw [this]
      exact ⟨#[], by simp [recordAll], .nil s⟩

/-- As páginas de um chunk, registradas em sequência, cobrem `[s, b)`. -/
theorem recordAll_chain {o : WriteOpts} {c : RawCol} {bs : ByteArray} {pr b : Nat} (hpr : 0 < pr) (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p) :
    ∀ (f s : Nat) (pre suf : ByteArray) (acc : Array Page), s ≤ b → b - s < f * pr →
      let ps := (boundsFrom pr b f s).map fun x => plainPage o c x.1 x.2
      bs = pre ++ pagesBytes ps ++ suf →
      ∃ recs, recordAll ps pre.size s none acc = (none, acc ++ recs) ∧ Chain o c bs s (recs.toList.map mk) b := by
  intro f s pre suf acc h1 h2 ps h3
  obtain ⟨recs, k1, k2⟩ := recordAll_chainP (P := fun _ _ => True) (I := fun _ => True) hpr (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    mk hmk f s pre suf acc trivial h1 h2 h3
  exact ⟨recs, k1, k2.chain⟩

/-- Sem compressão, o tamanho declarado é o do corpo. -/
theorem plainPage_usize {o : WriteOpts} (hc : o.codec = .uncompressed) (c : RawCol) (s e : Nat) :
    (plainPage o c s e).usize = (plainPage o c s e).body.size := by
  unfold plainPage dataPageOf
  cases h : o.pageV2 <;> simp [hc, joined, compressBody, size_wr32, Buf.size_replicate]

/-- Sem compressão, o tamanho declarado cabe em 64 bits se o corpo cabe. -/
theorem usizeOK_plain {P : Nat → Nat → Prop} {b : Nat} {o : WriteOpts} (hc : o.codec = .uncompressed) {c : RawCol} (s e : Nat) (_ : P s e)
    (_ : s < e) (_ : e ≤ b) (h : (plainPage o c s e).body.size < 2 ^ 64) : (plainPage o c s e).usize < 2 ^ 64 := by
  rw [plainPage_usize hc]; exact h

theorem size_pagesBytes_mem {ps : List WPage} {p : WPage} (h : p ∈ ps) : p.bytes.size ≤ (pagesBytes ps).size := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [pagesBytes, List.map_cons, joined, ByteArray.size_append, List.mem_cons] at ih h ⊢
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- Os limites das páginas saem do tamanho do arquivo. -/
theorem plainPages_fits {o : WriteOpts} (hc : o.codec = .uncompressed) (c : RawCol) {a b : Nat} (hb : b < 2 ^ 64)
    (hs : (pagesBytes (plainPages o c a b)).size < 2 ^ 64) : ∀ p ∈ plainPages o c a b, p.Fits := by
  intro p hp
  have h1 := size_pagesBytes_mem hp
  obtain ⟨_, h2⟩ := pageBounds_spec (pr := max 8 (o.pageRows / 8 * 8)) (by omega) a b
  simp only [plainPages, List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have h3 := h2 x hx
  have h4 : (plainPage o c x.1 x.2).body.size < 2 ^ 64 := by
    simp only [WPage.bytes, ByteArray.size_append] at h1; omega
  exact plainPage_fits (by omega) (by rw [plainPage_usize hc]; exact h4) h4

/-- Toda página do intervalo satisfaz `P`, se `I` vale em todo início de página. -/
theorem boundsFrom_P {P : Nat → Nat → Prop} {I : Nat → Prop} {pr b : Nat} (hpr : 0 < pr) (hI : ∀ s, I s → I (s + pr))
    (hP : ∀ s e, I s → e ≤ s + pr → P s e) : ∀ (f s : Nat), I s → ∀ x ∈ boundsFrom pr b f s, P x.1 x.2 ∧ x.1 < x.2 ∧ x.2 ≤ b := by
  intro f
  induction f with
  | zero => intro s _ x hx; simp [boundsFrom] at hx
  | succ f ih =>
    intro s hs x hx
    unfold boundsFrom at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hP _ _ hs (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
      · exact ih _ (hI s hs) x hx
    · simp at hx

/-- O chunk das linhas `[a, b)`, lido pelo `scanChunk`, dá a cadeia `[a, b)`, com `P` em cada página. Serve para qualquer
codec, se o tamanho descomprimido declarado em cada página cabe em 64 bits (`hU`). -/
theorem scanChunk_chainP {P : Nat → Nat → Prop} {I : Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray}
    (hI : ∀ s, I s → I (s + max 8 (o.pageRows / 8 * 8))) (hP : ∀ s e, I s → e ≤ s + max 8 (o.pageRows / 8 * 8) → P s e)
    (hd : o.dictionary = false)
    (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p) {a b : Nat}
    
    (hU : ∀ s e, P s e → s < e → e ≤ b → (plainPage o c s e).body.size < 2 ^ 64 → (plainPage o c s e).usize < 2 ^ 64)
    (ha : I a) (hab : a ≤ b) (hus : bs.size < USize.size) (hb : b < 2 ^ 64) (pre suf : ByteArray)
    (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) :
    ∃ recs, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) =
        .ok { codec := o.codec.id, dict := none, pages := recs } ∧ ChainP P o c bs a (recs.toList.map mk) b := by
  have e := encodeChunk_bytes hd c a b
  have hu := usize_le
  have hz : (pagesBytes (plainPages o c a b)).size < 2 ^ 64 := by
    rw [hbs, e] at hus; simp at hus; omega
  have hps : plainPages o c a b = (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a).map
      fun x => plainPage o c x.1 x.2 := by
    unfold plainPages; rw [pageBounds_eq]
  have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
  have hfit : ∀ p ∈ plainPages o c a b, p.Fits := by
    intro p hp
    have h1 := size_pagesBytes_mem hp
    rw [hps] at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨x1, x2, x3⟩ := boundsFrom_P hpr hI hP _ a ha x hx
    have h4 : (plainPage o c x.1 x.2).body.size < 2 ^ 64 := by
      simp only [WPage.bytes, ByteArray.size_append] at h1; omega
    exact plainPage_fits (by omega) (hU _ _ x1 x2 x3 h4) h4
  have h1 := scanChunk_encodeChunk hd c a b hfit pre suf a
  obtain ⟨recs, k1, k2⟩ := recordAll_chainP (o := o) (c := c) (bs := bs) hpr hI hP mk hmk _ a pre suf #[] ha hab (by
      have := Nat.lt_div_mul_add (a := b - a) hpr
      rw [Nat.succ_mul]; exact this) (by rw [← hps, ← e]; exact hbs)
  rw [← hps] at k1
  refine ⟨recs, ?_, k2⟩
  dsimp only at h1
  rw [← hbs, k1] at h1
  simpa using h1

/-- O chunk das linhas `[a, b)`, lido pelo `scanChunk`, dá a cadeia `[a, b)`. -/
theorem scanChunk_chain {o : WriteOpts} {c : RawCol} {bs : ByteArray} (hc : o.codec = .uncompressed) (hd : o.dictionary = false)
    (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p) {a b : Nat}
    (hab : a ≤ b) (hus : bs.size < USize.size) (hb : b < 2 ^ 64) (pre suf : ByteArray)
    (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) :
    ∃ recs, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) =
        .ok { codec := o.codec.id, dict := none, pages := recs } ∧ Chain o c bs a (recs.toList.map mk) b := by
  obtain ⟨recs, k1, k2⟩ := scanChunk_chainP (P := fun _ _ => True) (I := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    hd mk hmk (usizeOK_plain hc) trivial hab hus hb pre suf hbs
  exact ⟨recs, k1, k2.chain⟩

/-! ## A coluna no row group -/

/-- Pedaços dos chunks de um row group. -/
def groupPieces (o : WriteOpts) (a b : Nat) (l : List RawCol) : List ByteArray :=
  l.flatMap fun c => (encodeChunk o c a b).pieces.toList

theorem chunkSpec_find (o : WriteOpts) (a b : Nat) (c : RawCol) (l2 : List RawCol) : ∀ (l1 : List RawCol) (pos : Nat),
    (∀ x ∈ l1, x.name ≠ c.name) →
    (chunkSpec o.codec ((l1 ++ c :: l2).map fun c => (c, encodeChunk o c a b)) pos).find? (·.name == c.name) =
      some (chunkMeta o.codec c (encodeChunk o c a b) (pos + (joined (groupPieces o a b l1)).size)) := by
  intro l1
  induction l1 with
  | nil => intro pos _; simp [chunkSpec, chunkMeta, groupPieces, joined]
  | cons x l1 ih =>
    intro pos h
    have hx : x.name ≠ c.name := h x List.mem_cons_self
    simp only [List.cons_append, List.map_cons, chunkSpec]
    rw [List.find?_cons_of_neg (by simpa [chunkMeta] using hx), ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [groupPieces, List.flatMap_cons, joined_append, ByteArray.size_append, encodeChunk_size, pieces_size,
      Nat.add_assoc]

/-- O laço de `columnTask` sobre os row groups: junta os chunks da coluna numa cadeia só. -/
theorem groups_loopP {P : Nat → Nat → Prop} {I : Nat → Prop} {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {bs : ByteArray}
    (hI : ∀ s, I s → I (s + max 8 (o.pageRows / 8 * 8))) (hP : ∀ s e, I s → e ≤ s + max 8 (o.pageRows / 8 * 8) → P s e)
    (hd : o.dictionary = false) (hcols : cols.toList = l1 ++ c :: l2)
    (hne : ∀ x ∈ l1, x.name ≠ c.name) (hus : bs.size < USize.size) (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p)
    {F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat))}
    (hF : ∀ rows cms jobs row cm recs, cms.find? (·.name == c.name) = some cm →
      scanChunk bs cm row rows = .ok { codec := o.codec.id, dict := none, pages := recs } →
      F (rows, cms) (jobs, row) = .ok (.yield (jobs ++ recs.map mk, row + rows))) {pr n : Nat} (hpr : 0 < pr) (hIg : ∀ s, I s → I (s + pr))
    (hn : n < 2 ^ 64)
    (hU : ∀ s e, P s e → s < e → e ≤ n → (plainPage o c s e).body.size < 2 ^ 64 → (plainPage o c s e).usize < 2 ^ 64) :
    ∀ (f s : Nat) (pre suf : ByteArray) (jobs : Array Job), I s → s ≤ n → n - s < f * pr →
      let l := (boundsFrom pr n f s).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2)
      bs = pre ++ joined (l.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf →
      ChainP P o c bs 0 jobs.toList s →
      ∃ jobs', forIn (groupSpec cols o.codec l pre.size) (jobs, s) F = .ok (jobs', n) ∧ ChainP P o c bs 0 jobs'.toList n := by
  intro f
  induction f with
  | zero => intro s pre suf jobs _ _ h; omega
  | succ f ih =>
    intro s pre suf jobs hs0 hsn h l hbs hch
    rw [Nat.succ_mul] at h
    by_cases hs : s < n
    · obtain ⟨e, he⟩ : ∃ e, e = min n (s + pr) := ⟨_, rfl⟩
      obtain ⟨rest, hrest⟩ : ∃ rest, rest = (boundsFrom pr n f (s + pr)).map fun x =>
        (x, cols.map fun c => encodeChunk o c x.1 x.2) := ⟨_, rfl⟩
      have hl : l = ((s, e), cols.map fun c => encodeChunk o c s e) :: rest := by
        simp [l, boundsFrom, hs, hrest, he]
      have hzip : (cols.zip (cols.map fun c => encodeChunk o c s e)).toList =
          (l1 ++ c :: l2).map fun c => (c, encodeChunk o c s e) := by
        rw [Array.toList_zip, Array.toList_map, zip_map_self, hcols]
      have hgz : chunksSize (cols.zip (cols.map fun c => encodeChunk o c s e)).toList =
          (joined (groupPieces o s e cols.toList)).size := by
        rw [← size_group, Array.toList_map, List.flatMap_map]; rfl
      have hfind := chunkSpec_find o s e c l2 l1 pre.size hne
      have hsplit : joined (groupPieces o s e cols.toList) = joined (groupPieces o s e l1) ++
          joined (encodeChunk o c s e).pieces.toList ++ joined (groupPieces o s e l2) := by
        rw [hcols]; simp [groupPieces, joined_append, ByteArray.append_assoc]
      have hbs' : bs = pre ++ joined (groupPieces o s e cols.toList) ++
          (joined (rest.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf) := by
        rw [hbs, hl]; simp [joined_append, ByteArray.append_assoc]
      obtain ⟨recs, k1, k2⟩ := scanChunk_chainP (c := c) hI hP hd mk hmk (a := s) (b := e) (fun s' e' h1 h2 h3 => hU s' e' h1 h2 (by omega)) hs0 (by omega) hus (by omega)
        (pre ++ joined (groupPieces o s e l1)) (joined (groupPieces o s e l2) ++
          (joined (rest.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf)) (by
          rw [hbs', hsplit]; simp [ByteArray.append_assoc])
      rw [ByteArray.size_append] at k1
      have hstep := hF (e - s) (chunkSpec o.codec (cols.zip (cols.map fun c => encodeChunk o c s e)).toList pre.size).toArray
        jobs s _ recs (by rw [List.find?_toArray, hzip]; exact hfind) k1
      rw [show s + (e - s) = e by omega] at hstep
      have hch' : ChainP P o c bs 0 (jobs ++ recs.map mk).toList e := by
        rw [Array.toList_append, Array.toList_map]; exact hch.append k2
      have hgo : ∃ jobs', forIn (groupSpec cols o.codec rest (pre ++ joined (groupPieces o s e cols.toList)).size)
          (jobs ++ recs.map mk, e) F = .ok (jobs', n) ∧ ChainP P o c bs 0 jobs'.toList n := by
        by_cases hle : s + pr ≤ n
        · have : e = s + pr := by omega
          subst this
          have := ih (s + pr) (pre ++ joined (groupPieces o s (s + pr) cols.toList)) suf (jobs ++ recs.map mk) (hIg s hs0) hle (by omega)
          rw [← hrest] at this
          exact this (by rw [hbs']; simp [ByteArray.append_assoc]) hch'
        · have h0 : boundsFrom pr n f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < n by omega]
          have : e = n := by omega
          rw [hrest, h0]
          exact ⟨jobs ++ recs.map mk, by rw [this]; rfl, by rw [← this]; exact hch'⟩
      obtain ⟨jobs', g1, g2⟩ := hgo
      refine ⟨jobs', ?_, g2⟩
      rw [hl]
      simp only [groupSpec]
      rw [List.forIn_cons, hstep, hgz]
      rw [ByteArray.size_append] at g1
      exact g1
    · have : s = n := by omega
      subst this
      have : l = [] := by simp [l, boundsFrom]
      rw [this]
      exact ⟨jobs, rfl, hch⟩

/-- O laço de `columnTask` sobre os row groups: junta os chunks da coluna numa cadeia só. -/
theorem groups_loop {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {bs : ByteArray}
    (hc : o.codec = .uncompressed) (hd : o.dictionary = false) (hcols : cols.toList = l1 ++ c :: l2)
    (hne : ∀ x ∈ l1, x.name ≠ c.name) (hus : bs.size < USize.size) (mk : Page → Job)
    (hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p)
    {F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat))}
    (hF : ∀ rows cms jobs row cm recs, cms.find? (·.name == c.name) = some cm →
      scanChunk bs cm row rows = .ok { codec := o.codec.id, dict := none, pages := recs } →
      F (rows, cms) (jobs, row) = .ok (.yield (jobs ++ recs.map mk, row + rows))) {pr n : Nat} (hpr : 0 < pr)
    (hn : n < 2 ^ 64) :
    ∀ (f s : Nat) (pre suf : ByteArray) (jobs : Array Job), s ≤ n → n - s < f * pr →
      let l := (boundsFrom pr n f s).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2)
      bs = pre ++ joined (l.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf →
      Chain o c bs 0 jobs.toList s →
      ∃ jobs', forIn (groupSpec cols o.codec l pre.size) (jobs, s) F = .ok (jobs', n) ∧ Chain o c bs 0 jobs'.toList n := by
  intro f s pre suf jobs h1 h2 l h3 h4
  obtain ⟨jobs', k1, k2⟩ := groups_loopP (P := fun _ _ => True) (I := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    hd hcols hne hus mk hmk hF hpr (fun _ _ => trivial) hn (usizeOK_plain hc) f s pre suf jobs trivial h1 h2 h3 h4.chainP
  exact ⟨jobs', k1, k2.chain⟩

/-! ## `columnTask` -/

theorem leafOf_dtype (c : RawCol) : (leafOf c).dtype? = some c.t := by
  unfold leafOf leafRaw Leaf.dtype? Leaf.annot schemaElem
  cases c.t <;> simp [physOf, toVal, toFields, Val.getNat, Val.getInt, Val.field, logicalAnnot]

/-- A conferência de nome e tipo passa para as colunas gravadas. -/
theorem checkColumn_leafOf {fm : FileMeta} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol}
    (hfm : fm.leaves = cols.map leafOf) (hcols : cols.toList = l1 ++ c :: l2) (h1 : ∀ x ∈ l1, x.name ≠ c.name)
    (h2 : ∀ x ∈ l2, x.name ≠ c.name) : checkColumn fm c.name c.t = .ok (leafOf c) := by
  have hl : fm.leaves = ((l1 ++ c :: l2).map leafOf).toArray := by
    rw [hfm, ← hcols, ← Array.toList_map]
  have hf : fm.leaves.find? (·.name == c.name) = some (leafOf c) := by
    have hn : l1.find? ((·.name == c.name) ∘ leafOf) = none := List.find?_eq_none.2 (by
      intro x hx; simpa [leafOf, leafRaw] using h1 x hx)
    rw [hl, List.find?_toArray, List.find?_map, List.find?_append, hn]
    simp [leafOf, leafRaw]
  have hz : ∀ l : List RawCol, (∀ x ∈ l, x.name ≠ c.name) → (l.map leafOf).countP (·.name == c.name) = 0 := by
    intro l hl
    rw [List.countP_eq_zero]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simpa [leafOf, leafRaw] using hl x hx
  have hk : fm.leaves.countP (·.name == c.name) = 1 := by
    rw [hl, List.countP_toArray, List.map_append, List.map_cons, List.countP_append, List.countP_cons, hz l1 h1, hz l2 h2]
    simp [leafOf, leafRaw]
  unfold checkColumn
  simp only [hf, hk, leafOf_dtype]
  simp [leafOf, leafRaw]
  rfl

theorem mapList_get {α β : Type} (f : List α → β) (b : β) (h : ∀ xs, f xs = b) (ts : List (Task α)) :
    (Task.mapList f ts).get = b := by
  unfold Task.mapList
  generalize ([] : List α) = as
  induction ts generalizing as with
  | nil => exact h _
  | cons t ts ih =>
    cases ts with
    | nil => exact h _
    | cons u ts => exact ih _

theorem bind_ok {α β : Type} {x : Except String α} {g : α → Except String β} {Q : α → Prop} {P : β → Prop}
    (h : ∃ a, x = .ok a ∧ Q a) (hg : ∀ a, Q a → ∃ b, g a = .ok b ∧ P b) : ∃ b, (x >>= g) = .ok b ∧ P b := by
  obtain ⟨a, rfl, ha⟩ := h
  exact hg a ha

theorem foldl_push_map {α β : Type} (l : Array α) (f : α → β) (acc : Array β) :
    l.toList.foldl (fun a x => a.push (f x)) acc = acc ++ l.map f := by
  have : ∀ (l : List α) (acc : Array β), (l.foldl (fun a x => a.push (f x)) acc).toList = acc.toList ++ l.map f := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih => intro acc; rw [List.foldl_cons, ih]; simp
  apply Array.ext'
  rw [this]; simp

theorem spawnIf_get {α : Type} (p : Bool) (f : Unit → α) : (spawnIf p f).get = f () := by
  unfold spawnIf; split <;> rfl

/-- O estado inicial da leitura de uma coluna anulável de `n` linhas. -/
def initState (t : DType) (n : Nat) : ColState :=
  { vals := ByteArray.replicate (n * width t) 0, valid := ByteArray.replicate ((n + 7) / 8) 0, nulls := 0 }

/-- O corpo do laço de `finish`: decodifica uma página no estado da coluna. -/
def decodeStep (t : DType) (j : Job) (st : ColState) : Except String (ForInStep ColState) := do
  let d ← j.1.get
  let pb ← j.2.2.get
  let st ← decodeInto t true d j.2.1 pb j.2.1.row st
  pure (.yield st)

/-- A tarefa de uma coluna de largura fixa: se percorrer qualquer cadeia `[0, n)` leva o estado inicial a um estado
com `R`, a tarefa devolve os buffers de um estado com `R`. `bs` é o arquivo, com o que quer que venha depois dos chunks. -/
theorem columnTask_loop {P : Nat → Nat → Prop} {I : Nat → Prop} {R : ColState → Prop} {o : WriteOpts} {cols : Array RawCol}
    {c : RawCol} {l1 l2 : List RawCol} {n : Nat}
    (hd : o.dictionary = false) (hcols : cols.toList = l1 ++ c :: l2)
    (h1 : ∀ x ∈ l1, x.name ≠ c.name) (h2 : ∀ x ∈ l2, x.name ≠ c.name) (hpos : 0 < width c.t) (hn : n * 8 < USize.size) (tail : ByteArray)
    {bs : ByteArray} (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) (hus : bs.size < USize.size)
    {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf) (par : Bool)
    (hI0 : I 0) (hI : ∀ s, I s → I (s + max 8 (o.pageRows / 8 * 8))) (hIg : ∀ s, I s → I (s + max 8 (o.rowGroupRows / 8 * 8)))
    (hP : ∀ s e, I s → e ≤ s + max 8 (o.pageRows / 8 * 8) → P s e)
    (hU : ∀ s e, P s e → s < e → e ≤ n → (plainPage o c s e).body.size < 2 ^ 64 → (plainPage o c s e).usize < 2 ^ 64)
    (hfin : ∀ js, ChainP P o c bs 0 js n → ∃ st, forIn js (initState c.t n) (decodeStep c.t) = .ok st ∧ R st) :
    ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par c.name c.t = .ok tk ∧
      ∃ st, R st ∧
      tk.get = .ok { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } := by
  have hun : (c.t == .utf8) = false := by
    cases h : c.t <;> simp_all [width]
  have hbo : (c.t == .bool) = false := by
    cases h : c.t <;> simp_all [width]
  have hu := usize_le
  have hlay : layoutOf cols n o = (boundsFrom (max 8 (o.rowGroupRows / 8 * 8)) n
      ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2) := by
    unfold layoutOf groupsOf; rw [pageBounds_eq]
  have hpr : 0 < max 8 (o.rowGroupRows / 8 * 8) := by omega
  unfold columnTask
  rw [checkColumn_leafOf hfm hcols h1 h2]
  simp only [List.forIn_toArray]
  let mk : Page → Job := fun pg => (Task.pure (.ok none), pg, spawnIf (par && o.codec.id != 0) fun _ =>
    pageBuf true bs o.codec.id pg)
  have hmk : ∀ p, (mk p).1.get = .ok none ∧ (mk p).2.1 = p ∧ (mk p).2.2.get = pageBuf true bs o.codec.id p :=
    fun p => ⟨rfl, rfl, spawnIf_get _ _⟩
  have hL := fun F hF => groups_loopP (P := P) (I := I) (o := o) (cols := cols) (c := c) (l1 := l1) (l2 := l2) (bs := bs) hI hP hd hcols h1 hus mk hmk
    (F := F) hF hpr hIg (n := n) (by omega) hU ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0 magic tail #[] hI0 (by omega) (by
      have := Nat.lt_div_mul_add (a := n - 0) hpr
      rw [Nat.succ_mul]; exact this) (by
        rw [hbs, ← hlay]; congr 3
        unfold allPieces chunksOf layoutOf groupPieces
        simp [List.flatMap_map]) (.nil 0)
  simp only [← hlay, size_magic] at hL
  have hL' : ∀ F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat)), _ →
      ∃ a, forIn (groupSpec cols o.codec (layoutOf cols n o) 4) (#[], 0) F = .ok a ∧ ChainP P o c bs 0 a.1.toList n :=
    fun F hF => let ⟨jobs, j1, j2⟩ := hL F hF; ⟨(jobs, n), j1, j2⟩
  refine bind_ok (Q := fun a => a = leafOf c) ⟨_, rfl, rfl⟩ ?_
  rintro _ rfl
  refine bind_ok (Q := fun a => ChainP P o c bs 0 a.1.toList n) (hL' _ ?_) ?_
  · intro rows cms jobs row cm recs hf hs
    have ok_bind : ∀ {α β : Type} (x : α) (g : α → Except String β), (Except.ok x >>= g) = g x := fun _ _ => rfl
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [hf, hs, ok_bind, hr]
    rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl, foldl_push_map _ mk]
    rfl
  · rintro ⟨jobs, row⟩ hch
    refine ⟨_, rfl, ?_⟩
    obtain ⟨st, f1, f2⟩ := hfin _ hch
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [initState] at f1
    refine ⟨st, f2, ?_⟩
    have f1' : (forIn jobs.toList ({ vals := ByteArray.replicate (n * width c.t) 0, valid := ByteArray.replicate ((n + 7) / 8) 0, nulls := 0 } : ColState)
        fun j st => (do
          let d ← j.1.get
          let pb ← j.2.2.get
          let st ← decodeInto c.t true d j.2.1 pb j.2.1.row st
          pure (ForInStep.yield st) : Except String (ForInStep ColState))) = .ok st := f1
    rw [Array.forIn_toList] at f1'
    simp only [hun, hbo, hr, Bool.false_eq_true, ↓reduceIte, f1']
    split
    · apply mapList_get
      intro _
      simp only [bind, Except.bind]; rfl
    · simp only [bind, Except.bind]; rfl

/-- **A coluna volta inteira:** a tarefa que lê a coluna `c` de um arquivo gravado devolve exatamente o buffer
original, sem bitmap de nulos. `bs` é o arquivo, com o que quer que venha depois dos chunks. -/
theorem columnTask_dense {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {n w : Nat} {src : ByteArray}
    (hc : o.codec = .uncompressed) (hd : o.dictionary = false) (hcols : cols.toList = l1 ++ c :: l2)
    (h1 : ∀ x ∈ l1, x.name ≠ c.name) (h2 : ∀ x ∈ l2, x.name ≠ c.name) (hD : Dense c n w src) (tail : ByteArray)
    {bs : ByteArray} (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) (hus : bs.size < USize.size)
    {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf) (par : Bool) :
    ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par c.name c.t = .ok tk ∧
      tk.get = .ok { vals := src, offs := .empty, valid := none } := by
  obtain ⟨tk, k1, st, ⟨f2, f3⟩, k2⟩ := columnTask_loop (P := fun _ _ => True) (I := fun _ => True)
    (R := fun st => st.vals = src ∧ st.nulls = 0) hd hcols h1 h2 (by rw [hD.width]; exact hD.pos) hD.small tail hbs hus hfm par
    trivial (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) (usizeOK_plain hc) (by
      intro js hch
      obtain ⟨st, f1, f2, f3⟩ := finish_loop hc hD hus (f := decodeStep c.t) (fun _ _ => rfl) hch.chain (Nat.le_refl n)
        (initState c.t n) (by unfold initState; rw [hD.width]; exact ⟨Buf.size_replicate _ _, by simp, by simp⟩) rfl
      refine ⟨st, f1, ?_, f3⟩
      rw [f2.done (by simp [hD.size])]
      rw [← hD.size]; simp)
  exact ⟨tk, k1, by rw [k2, f2, f3]; rfl⟩

end Tabulean.Parquet
