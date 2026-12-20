import Tabulean.Proof.ParquetColumn
import Tabulean.Proof.ParquetNarrow

/-! # Ida e volta do Parquet

`read_write`: gravar um dataframe e ler o resultado devolve as mesmas linhas. As hipóteses estão em
`Writable`. As opções padrão do escritor usam dicionário e compressão, e estão em
`ParquetDictRoundtrip` (ver `docs/parquet-ida-e-volta.md`). -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.Thrift.W Tabulean.IO

/-! ## As colunas do dataframe -/

/-- `rawCols` como lista. -/
def rawList : {σ : Schema} → {n : Nat} → Cols σ n → List RawCol
  | [], _, .nil => []
  | _ :: _, _, .cons nm c rest => rawOf nm c :: rawList rest

theorem rawCols_eq {σ : Schema} {n : Nat} (cs : Cols σ n) : ∀ acc, (rawCols cs acc).toList = acc.toList ++ rawList cs := by
  induction cs with
  | nil => intro acc; simp [rawCols, rawList]
  | cons nm c rest ih => intro acc; simp [rawCols, rawList, ih]

theorem rawList_names {σ : Schema} {n : Nat} (cs : Cols σ n) : (rawList cs).map (·.name) = σ.map Prod.fst := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih => simp [rawList, ih, rawOf]

/-- Todas as colunas são de largura fixa (int32, int64, float32, float64 ou timestamp) e sem bitmap de nulos. -/
def DenseCols : {σ : Schema} → {n : Nat} → Cols σ n → Prop
  | [], _, .nil => True
  | (_, t) :: _, _, .cons _ c rest => 0 < width t ∧ c.valid = none ∧ DenseCols rest

/-- Os bytes de uma coluna. -/
def srcOf (c : RawCol) : ByteArray := match c.vals with | .fixed _ b => b | _ => .empty

theorem dense_rawOf {t : DType} {n : Nat} (nm : String) (c : Column t n) (hw : 0 < width t) (hv : c.valid = none)
    (hn : n * 16 < USize.size) : Dense (rawOf nm c) n (width t) (srcOf (rawOf nm c)) := by
  have := Nat.mul_le_mul_left n (width_le_16 t)
  refine ⟨rfl, hw, by simp [rawOf, hv], ?_, ?_, by omega, by omega⟩
  · cases t <;> first | rfl | (simp [width] at hw)
  · cases t <;> first | exact c.data.size_eq | exact size_widen (by omega) _ _ | exact size_bigEndian128 c.data | (simp [width] at hw)

theorem dite_ok {P : Prop} [Decidable P] {α : Type} {x : P → Except String α} {y : ¬ P → Except String α} {r : Except String α}
    (h : P) (e : x h = r) : dite P x y = r := by
  rw [← e]; exact dite_eq_left h

/-- O buffer original vira a coluna original. -/
theorem mkColumn_rawOf {t : DType} {n : Nat} (nm : String) (c : Column t n) (hw : 0 < width t) (hv : c.valid = none) (hn : n * 8 < USize.size) :
    mkColumn t n { vals := srcOf (rawOf nm c), offs := .empty, valid := none } = .ok c := by
  obtain ⟨d, v⟩ := c
  subst hv
  cases t <;> first
    | (simp [width] at hw; done)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column _ n))
        (dite_ok (α := DType.Store _ n) ⟨d.size_eq, d.lt_usize⟩ rfl)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column .int8 n))
        (mkStore_wide8 hn ⟨widen (wide8 true) d, .empty, none⟩ true d rfl)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column .int16 n))
        (mkStore_wide16 hn ⟨widen (wide16 true) d, .empty, none⟩ true d rfl)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column .uint8 n))
        (mkStore_wide8 hn ⟨widen (wide8 false) d, .empty, none⟩ false d rfl)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column .uint16 n))
        (mkStore_wide16 hn ⟨widen (wide16 false) d, .empty, none⟩ false d rfl)
    | exact congrArg (fun x => x >>= fun s => Except.ok ({ data := s, valid := none } : Column (.decimal128 _ _ _) n))
        (mkStore_w128 hn ⟨bigEndian128 d, .empty, none⟩ d rfl)

/-- As colunas do arquivo, lidas na ordem do schema. `l1` são as já vistas. -/
theorem buildCols_dense {o : WriteOpts} {cols : Array RawCol} {n : Nat} (hc : o.codec = .uncompressed)
    (hd : o.dictionary = false) (hnd : (cols.toList.map (·.name)).Nodup) (hn : n * 16 < USize.size) (tail : ByteArray)
    {bs : ByteArray} (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) (hus : bs.size < USize.size)
    {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf) (par : Bool) {σ : Schema} (cs : Cols σ n) :
    ∀ l1, cols.toList = l1 ++ rawList cs → DenseCols cs →
      ∃ tks, (σ.mapM fun (nm, t) => columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t) =
          .ok tks ∧ buildCols.go n σ tks = .ok cs := by
  induction cs with
  | nil => intro l1 _ _; exact ⟨[], rfl, rfl⟩
  | @cons n σ nm t c rest ih =>
    intro l1 hl hD
    obtain ⟨d1, d2, d3⟩ := hD
    rw [hl] at hnd
    simp only [rawList, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map, List.mem_cons] at hnd
    obtain ⟨_, ⟨n2, _⟩, n3⟩ := hnd
    obtain ⟨tk, k1, k2⟩ := columnTask_dense (l1 := l1) (l2 := rawList rest) hc hd hl
      (fun x hx he => n3 _ ⟨x, hx, rfl⟩ _ (Or.inl rfl) he) (fun x hx he => n2 ⟨x, hx, he⟩) (dense_rawOf nm c d1 d2 hn)
      tail hbs hus hfm par
    obtain ⟨tks, t1, t2⟩ := ih hn hbs (l1 ++ [rawOf nm c]) (by rw [hl]; simp [rawList]) d3
    refine ⟨tk :: tks, ?_, ?_⟩
    · rw [List.mapM_cons]
      have k1' : columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t = .ok tk := k1
      simp only [k1', t1]; rfl
    · simp only [buildCols.go, k2, bind, Except.bind, mkColumn_rawOf nm c d1 d2 (by omega), t2]; rfl

/-! ## Os limites de tamanho -/

theorem forIn'_inv {σ : Type} (P : σ → Prop) (l : List Nat) (F : (i : Nat) → i ∈ l → σ → σ)
    (h : ∀ i hi s, P s → P (F i hi s)) (s0 : σ) (h0 : P s0) : P (forIn' (m := Id) l s0 fun i hi s => pure (.yield (F i hi s))) := by
  rw [List.forIn'_pure_yield_eq_foldl]
  have : ∀ (xs : List {i // i ∈ l}) s, P s → P (xs.foldl (fun s x => F x.1 x.2 s) s) := by
    intro xs
    induction xs with
    | nil => intro s hs; exact hs
    | cons x xs ih => intro s hs; exact ih _ (h _ _ _ hs)
  exact this _ _ h0

/-- As estatísticas (mínimo e máximo) têm no máximo 8 bytes. -/
def SmallMM (mm : Option (ByteArray × ByteArray)) : Prop := ∀ x ∈ mm, x.1.size ≤ 8 ∧ x.2.size ≤ 8

theorem statsFixed_small (k : Nat) (v : ByteArray) (cnt : Nat) : SmallMM (E.statsFixed k v cnt) := by
  have h8 : ∀ v : UInt64, (wr64 (ByteArray.replicate 8 0) 0 v).size ≤ 8 := by
    intro v; rw [size_wr64, Buf.size_replicate]; omega
  have h4 : ∀ v : UInt32, (wr32 (ByteArray.replicate 4 0) 0 v).size ≤ 8 := by
    intro v; rw [size_wr32, Buf.size_replicate]; omega
  have hr8 : (ByteArray.replicate 8 0).size ≤ 8 := by rw [Buf.size_replicate]; omega
  have hr4 : (ByteArray.replicate 4 0).size ≤ 8 := by rw [Buf.size_replicate]; omega
  intro x hx
  unfold E.statsFixed at hx
  dsimp only at hx
  split at hx
  · split at hx
    · simp at hx
    · simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx; exact ⟨h4 _, h4 _⟩
  · split at hx
    · simp at hx
    · simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx; exact ⟨h8 _, h8 _⟩
  · split at hx
    · simp at hx
    · simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx; exact ⟨h4 _, h4 _⟩
  · split at hx
    · simp at hx
    · simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx; exact ⟨h8 _, h8 _⟩
  · split at hx
    · simp at hx
    · split at hx
      all_goals
        simp only [Option.mem_def] at hx
        split at hx
      all_goals
        simp only [Option.some.injEq] at hx
        subst hx
        dsimp only
        constructor <;> split <;> first | (rw [size_wr64]; exact hr8) | (rw [size_wr32]; exact hr4)

theorem pieces_append (p q : Pieces) : Pieces.size (p ++ q) = Pieces.size p + Pieces.size q := by
  rw [pieces_size, pieces_size, pieces_size, Array.toList_append, joined_append, ByteArray.size_append]

theorem dataPage_usize {o : WriteOpts} (hc : o.codec = .uncompressed) (nr nn enc : Nat) (lv vals : ByteArray) :
    (dataPage o nr nn enc lv vals).2 = Pieces.size (dataPage o nr nn enc lv vals).1 := by
  unfold dataPage page
  cases h : o.pageV2 <;> simp [hc, pieces_size, joined, compressBody]

/-- Sem dicionário, uma relação `K` entre o tamanho descomprimido e o gravado, aditiva e válida em cada página, vale no
chunk; e as estatísticas são pequenas. -/
theorem encodeChunk_limitsK {K : Nat → Nat → Prop} (h0 : K 0 0) (hadd : ∀ {a b c d}, K a b → K c d → K (a + c) (b + d))
    {o : WriteOpts} {c : RawCol} {w : Nat} {src : ByteArray} (hd : o.dictionary = false) (hv : c.vals = .fixed w src) (a b : Nat)
    (hK : ∀ x ∈ (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList, ∀ nn,
      let pg := dataPage o (x.2 - x.1) nn 0 (E.defLevels c.valid x.1 x.2 (E.countValid c.valid x.1 x.2))
        (E.compactFixed w src c.valid x.1 x.2 (E.countValid c.valid x.1 x.2))
      K pg.2 (Pieces.size pg.1)) :
    K (encodeChunk o c a b).usize (encodeChunk o c a b).size ∧
      ∃ nulls mm, nulls ≤ b - a ∧ SmallMM mm ∧ (encodeChunk o c a b).stats = statsW nulls mm := by
  have key : ∃ (st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat) (total : Nat),
      (K st.2.1 (Pieces.size st.1) ∧ SmallMM st.2.2.1) ∧
      encodeChunk o c a b = { pieces := st.1, size := Pieces.size st.1, dictLen := none, numValues := b - a, usize := st.2.1
                              encodings := #[0, 3], stats := statsW (b - a - total) st.2.2.1 } := by
    unfold encodeChunk
    simp only [Id.run, hd, hv, Bool.not_false, ↓reduceIte, Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ⟨_, _, ?_, rfl⟩
    refine forIn'_inv (fun st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat =>
      K st.2.1 (Pieces.size st.1) ∧ SmallMM st.2.2.1) _ _ ?_ _ ⟨h0, by intro x hx; simp at hx⟩
    rintro i hi ⟨out, us, mm, ones⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hi' : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size := by simp at hi; exact hi
    have hcn : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
        E.countValid c.valid ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).1 ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).2 := by
      rw [getElem!_pos _ i (by simpa using hi')]; simp
    refine ⟨?_, ?_⟩
    · rw [pieces_append]
      refine hadd h1 ?_
      have := hK _ (Array.getElem_mem_toList hi')
      simp only [hcn]
      exact this _
    have hs := fun v n => statsFixed_small (statKind c.t) v n
    split
    · split
      · exact hs _ _
      · intro x hx; simp at hx
    · exact h2
    · rename_i l1 h1' l2 h2' _ hp
      split
      · rename_i e1 e2
        intro x hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨(hs _ _ _ e1).1, (hs _ _ _ e2).2⟩
      · exact h2
  obtain ⟨st, total, ⟨h1, h2⟩, e⟩ := key
  rw [e]
  exact ⟨h1, _, _, by omega, h2, rfl⟩

/-- Sem compressão nem dicionário, o tamanho descomprimido é o gravado, e as estatísticas são pequenas. -/
theorem encodeChunk_limits {o : WriteOpts} {c : RawCol} {w : Nat} {src : ByteArray} (hd : o.dictionary = false)
    (hc : o.codec = .uncompressed) (hv : c.vals = .fixed w src) (a b : Nat) :
    (encodeChunk o c a b).usize = (encodeChunk o c a b).size ∧
      ∃ nulls mm, nulls ≤ b - a ∧ SmallMM mm ∧ (encodeChunk o c a b).stats = statsW nulls mm :=
  encodeChunk_limitsK (K := (· = ·)) rfl (fun h1 h2 => by rw [h1, h2]) hd hv a b fun _ _ _ => dataPage_usize hc ..

theorem dense_vals {σ : Schema} {n : Nat} (cs : Cols σ n) (h : DenseCols cs) : ∀ c ∈ rawList cs,
    ∃ w src, c.vals = .fixed w src := by
  induction cs with
  | nil => intro c hc; simp [rawList] at hc
  | @cons n σ nm t d rest ih =>
    obtain ⟨h1, h2, h3⟩ := h
    intro c hc
    simp only [rawList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · cases t <;> first | exact ⟨_, _, rfl⟩ | (simp [width] at h1)
    · exact ih h3 c hc

theorem length_le_sum (l : List Nat) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp; omega

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- Tamanho do rodapé, em bytes. -/
def footerSize {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Nat :=
  (W.encode (.struct (footerOf (rawCols df.cols #[]) df.nrows o))).size

/-- Tamanho do arquivo, em bytes: "PAR1", chunks, rodapé, tamanho do rodapé e "PAR1". -/
def fileSize {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Nat :=
  4 + groupsSize (rawCols df.cols #[]) (layoutOf (rawCols df.cols #[]) df.nrows o) + footerSize df o + 8

/-- O que a ida e volta supõe nesta etapa: opções sem dicionário e sem compressão, colunas de largura fixa
sem nulos, nomes diferentes (senão `writeBytes` dá erro) e tamanhos que cabem no formato e na memória. -/
structure Writable {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  dictionary : o.dictionary = false
  codec : o.codec = .uncompressed
  names : σ.Distinct
  cols : DenseCols df.cols
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o < USize.size
  rows : df.nrows * 16 < USize.size

theorem chunksUsize_eq {o : WriteOpts} {cols : Array RawCol} (hd : o.dictionary = false) (hc : o.codec = .uncompressed)
    (hv : ∀ c ∈ cols.toList, ∃ w src, c.vals = .fixed w src) (a b : Nat) :
    chunksUsize (cols.zip (cols.map fun c => encodeChunk o c a b)).toList =
      chunksSize (cols.zip (cols.map fun c => encodeChunk o c a b)).toList := by
  unfold chunksUsize chunksSize
  rw [Array.toList_zip, Array.toList_map, zip_map_self, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc'
  obtain ⟨w, src, h⟩ := hv c hc'
  exact (encodeChunk_limits hd hc h a b).1

/-- Os limites que `readFooter_writeRaw` pede, se cada chunk cumpre `ChunkOK` e o tamanho descomprimido de cada row group
cabe em 64 bits. -/
theorem footerFits_of_chunks {σ : Schema} {df : DataFrame σ} {o : WriteOpts}
    (husize : ∀ x ∈ layoutOf (rawCols df.cols #[]) df.nrows o, chunksUsize ((rawCols df.cols #[]).zip x.2).toList < 2 ^ 64)
    (hchunks : ∀ x ∈ (groupsOf df.nrows o).toList, ∀ c ∈ (rawCols df.cols #[]).toList, ChunkOK (encodeChunk o c x.1 x.2))
    (hncols : σ.length + 1 < 2 ^ 64) (hname : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64) (hfooter : footerSize df o < 2 ^ 32)
    (hfile : fileSize df o < USize.size) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  have hl : (rawCols df.cols #[]).toList = rawList df.cols := by rw [rawCols_eq]; simp
  have hnm := rawList_names df.cols
  have hu := usize_le
  have hsm := df.small
  have hf := hfile
  unfold fileSize footerSize at hf
  obtain ⟨g1, g2⟩ := pageBounds_spec (pr := max 8 (o.rowGroupRows / 8 * 8)) (by omega) 0 df.nrows
  have hgs : (groupsOf df.nrows o).size ≤ df.nrows := by
    have := length_le_sum ((pageBounds (max 8 (o.rowGroupRows / 8 * 8)) 0 df.nrows).toList.map fun x => x.2 - x.1) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := (g2 y hy).1; omega)
    rw [g1] at this
    simpa [groupsOf] using this
  refine ⟨?_, ?_, by omega, ⟨by omega, fun x hx => by have := (g2 x hx).2; omega⟩, husize, hchunks, hfooter, hfile⟩
  · have : (rawCols df.cols #[]).size = σ.length := by
      rw [← Array.length_toList, hl, ← List.length_map (f := (·.name)), hnm, List.length_map]
    rw [this]; exact hncols
  · intro c hc
    rw [hl] at hc
    have : c.name ∈ σ.map Prod.fst := by rw [← hnm]; exact List.mem_map_of_mem hc
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    rw [← e]; exact hname p hp

/-- Os limites que `readFooter_writeRaw` pede, para colunas de largura fixa com ou sem nulos,
se o tamanho descomprimido de cada row group cabe em 64 bits. -/
theorem footerFits_of_usize {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (hdict : o.dictionary = false)
    (husize : ∀ x ∈ layoutOf (rawCols df.cols #[]) df.nrows o, chunksUsize ((rawCols df.cols #[]).zip x.2).toList < 2 ^ 64)
    (hvals : ∀ c ∈ rawList df.cols, ∃ w src, c.vals = .fixed w src)
    (hncols : σ.length + 1 < 2 ^ 64) (hname : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64) (hfooter : footerSize df o < 2 ^ 32)
    (hfile : fileSize df o < USize.size) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  have hu := usize_le
  have hsm := df.small
  refine footerFits_of_chunks husize ?_ hncols hname hfooter hfile
  intro x hx c hc
  rw [rawCols_eq, List.nil_append] at hc
  obtain ⟨w, src, e⟩ := hvals c hc
  obtain ⟨_, nulls, mm, m1, m2, m3⟩ := encodeChunk_limitsK (K := fun _ _ => True) trivial (fun _ _ => trivial) hdict e x.1 x.2
    fun _ _ _ => trivial
  have := ((pageBounds_spec (pr := max 8 (o.rowGroupRows / 8 * 8)) (by omega) 0 df.nrows).2 x hx).2
  refine chunkOK_plain hdict c x.1 x.2 (by omega) ?_
  rw [m3]
  exact wf_statsW (by omega) (fun x he => by have := m2 x he; omega)

/-- Um row group não passa do arquivo. -/
theorem chunksSize_le {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : ∀ x ∈ layoutOf (rawCols df.cols #[]) df.nrows o,
    chunksSize ((rawCols df.cols #[]).zip x.2).toList ≤ fileSize df o := by
  intro x hx
  have : chunksSize ((rawCols df.cols #[]).zip x.2).toList ≤
      groupsSize (rawCols df.cols #[]) (layoutOf (rawCols df.cols #[]) df.nrows o) := by
    unfold groupsSize
    exact le_sum_of_mem (List.mem_map_of_mem (f := fun x : (Nat × Nat) × Array ChunkOut =>
      chunksSize ((rawCols df.cols #[]).zip x.2).toList) hx)
  unfold fileSize; omega

/-- Os limites que `readFooter_writeRaw` pede, para colunas de largura fixa com ou sem nulos, sem compressão. -/
theorem footerFits_of_fixed {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (hdict : o.dictionary = false)
    (hcodec : o.codec = .uncompressed) (hvals : ∀ c ∈ rawList df.cols, ∃ w src, c.vals = .fixed w src)
    (hncols : σ.length + 1 < 2 ^ 64) (hname : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64) (hfooter : footerSize df o < 2 ^ 32)
    (hfile : fileSize df o < USize.size) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  refine footerFits_of_usize hdict (fun x hx => ?_) hvals hncols hname hfooter hfile
  have hle := chunksSize_le df o x hx
  have hu := usize_le
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  rw [chunksUsize_eq hdict hcodec (by rw [rawCols_eq]; simpa using hvals)]
  dsimp only at hle; omega

/-- Os limites que `readFooter_writeRaw` pede saem de `Writable`. -/
theorem footerFits_of_writable {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : Writable df o) :
    FooterFits (rawCols df.cols #[]) df.nrows o :=
  footerFits_of_fixed h.dictionary h.codec (dense_vals _ h.cols) h.ncols h.nameSize h.footer h.file

/-! ## Ida e volta -/

theorem groupSpec_rows (cols : Array RawCol) (codec : Codec) : ∀ (l : List ((Nat × Nat) × Array ChunkOut)) (pos a : Nat),
    (groupSpec cols codec l pos).foldl (fun a rg => a + rg.1) a = a + (l.map fun x => x.1.2 - x.1.1).sum := by
  intro l
  induction l with
  | nil => intro pos a; simp [groupSpec]
  | cons x l ih =>
    obtain ⟨⟨c, d⟩, chs⟩ := x
    intro pos a; simp only [groupSpec, List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

/-- O rodapé do escritor passa na conferência do total de linhas. -/
theorem checkRows_writer (cols : Array RawCol) (n : Nat) (o : WriteOpts) (leaves : Array Leaf) :
    checkRows { numRows := n, leaves, rowGroups := (groupSpec cols o.codec (layoutOf cols n o) 4).toArray } = .ok () := by
  have h : groupsRows (groupSpec cols o.codec (layoutOf cols n o) 4).toArray = n := by
    unfold groupsRows
    rw [List.foldl_toArray, groupSpec_rows]
    unfold layoutOf groupsOf
    rw [pageBounds_eq]
    simp only [List.map_map]
    generalize hq : max 8 (o.rowGroupRows / 8 * 8) = q
    have hp : 0 < q := by omega
    have := (boundsFrom_spec (b := n) hp ((n - 0) / q + 1) 0 (by
      rw [Nat.succ_mul]; have h1 := Nat.div_add_mod' (n - 0) q; have h2 := Nat.mod_lt (n - 0) hp; omega)).1
    exact (Nat.zero_add _).trans this
  simp only [checkRows, h, ↓reduceIte]

/-- O arquivo gravado volta como o mesmo dataframe, buffers inclusive. -/
theorem readBytes_writeBytes {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : Writable df o) (parallel : Bool := true) :
    ∃ bs, writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df := by
  have hF := footerFits_of_writable h
  refine ⟨writeRaw (rawCols df.cols #[]) df.nrows o, ?_, ?_⟩
  · unfold writeBytes; simp [h.names]
  have hl : (rawCols df.cols #[]).toList = [] ++ rawList df.cols := by rw [rawCols_eq]
  have hw := writeRaw_eq _ _ _ hF.file
  have hz : (writeRaw (rawCols df.cols #[]) df.nrows o).size < USize.size := by
    have := hF.file
    rw [hw]
    simp only [ByteArray.size_append, size_magic, size_le32, size_body]; omega
  obtain ⟨tks, t1, t2⟩ := buildCols_dense (cols := rawCols df.cols #[]) h.codec h.dictionary
    (by rw [hl, List.nil_append, rawList_names]; exact h.names) h.rows _
    (by dsimp only at hw; rw [hw, ByteArray.append_assoc, ByteArray.append_assoc]) hz
    (fm := { numRows := df.nrows, leaves := (rawCols df.cols #[]).map leafOf
             rowGroups := (groupSpec (rawCols df.cols #[]) o.codec (layoutOf (rawCols df.cols #[]) df.nrows o) 4).toArray })
    rfl parallel df.cols [] hl h.cols
  unfold readBytes
  rw [readFooter_writeRaw hF]
  simp only [bind, Except.bind, checkRows_writer, df.small, ↓reduceDIte]
  unfold buildCols
  simp only [t1, bind, Except.bind, t2]
  rw [nanosCols_written (cols := rawCols df.cols #[]) rfl]
  rfl

/-- **Ida e volta:** gravar um dataframe e ler o resultado devolve as mesmas linhas, na mesma ordem. -/
theorem read_write {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : Writable df o) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs = .ok df' ∧ df'.toRows = df.toRows := by
  obtain ⟨bs, h1, h2⟩ := readBytes_writeBytes df o h
  exact ⟨bs, df, h1, h2, rfl⟩

end Tabulean.Parquet
