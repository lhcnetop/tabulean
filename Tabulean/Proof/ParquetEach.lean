import Tabulean.Proof.ParquetBoolCol

/-! # Ida e volta, coluna a coluna

`read_write_each`: se a tarefa de cada coluna devolve as linhas gravadas e os metadados de cada chunk cabem no formato, o
arquivo inteiro volta. A condição `P` sobre cada coluna é de quem usa o teorema. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-- `P` vale em todas as colunas. -/
def EachCol (P : (t : DType) → (n : Nat) → Column t n → Prop) : {σ : Schema} → {n : Nat} → Cols σ n → Prop
  | [], _, .nil => True
  | (_, t) :: _, n, .cons _ c rest => P t n c ∧ EachCol P rest

/-- A coluna `nm` do arquivo `bs`, gravado de `cols`, é lida com as linhas de `col`. -/
def ColBack (o : WriteOpts) (cols : Array RawCol) (bs : ByteArray) (fm : FileMeta) (par : Bool) (nm : String) {t : DType} {n : Nat}
    (col : Column t n) : Prop :=
  ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t = .ok tk ∧
    ∃ b c', tk.get = .ok b ∧ mkColumn t n b = .ok c' ∧ ∀ i, c'.get i = col.get i

theorem buildCols_each {P : (t : DType) → (n : Nat) → Column t n → Prop} {o : WriteOpts} {cols : Array RawCol} {bs : ByteArray} {fm : FileMeta}
    {par : Bool} (hnd : (cols.toList.map (·.name)).Nodup) {σ : Schema} {n : Nat} (cs : Cols σ n)
    (hR : ∀ {t : DType} (nm : String) (c : Column t n) (l1 l2 : List RawCol), cols.toList = l1 ++ rawOf nm c :: l2 → (∀ x ∈ l1, x.name ≠ nm) →
      (∀ x ∈ l2, x.name ≠ nm) → P t n c → ColBack o cols bs fm par nm c) :
    ∀ l1, cols.toList = l1 ++ rawList cs → EachCol P cs →
      ∃ tks, (σ.mapM fun (nm, t) => columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t) =
          .ok tks ∧ ∃ cs', buildCols.go n σ tks = .ok cs' ∧ ∀ i, cs'.row i = cs.row i := by
  induction cs with
  | nil => intro l1 _ _; exact ⟨[], rfl, .nil, rfl, fun _ => rfl⟩
  | @cons n σ nm t c rest ih =>
    intro l1 hl hD
    obtain ⟨d1, d2⟩ := hD
    rw [hl] at hnd
    simp only [rawList, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map, List.mem_cons] at hnd
    obtain ⟨_, ⟨n2, _⟩, n3⟩ := hnd
    obtain ⟨tk, k1, b, c', k2, c1, c2⟩ := hR nm c l1 (rawList rest) hl
      (fun x hx he => n3 _ ⟨x, hx, rfl⟩ _ (Or.inl rfl) he) (fun x hx he => n2 ⟨x, hx, he⟩) d1
    obtain ⟨tks, t1, cs', t2, t3⟩ := ih hR (l1 ++ [rawOf nm c]) (by rw [hl]; simp [rawList]) d2
    refine ⟨tk :: tks, ?_, .cons nm c' cs', ?_, fun i => ?_⟩
    · rw [List.mapM_cons]
      simp only [k1, t1]; rfl
    · simp only [buildCols.go, k2, bind, Except.bind, c1, t2]; rfl
    · simp only [Cols.row, c2, t3]; rfl

theorem each_rawList {P : (t : DType) → (n : Nat) → Column t n → Prop} {σ : Schema} {n : Nat} (cs : Cols σ n) (h : EachCol P cs) :
    ∀ c ∈ rawList cs, ∃ (t : DType) (nm : String) (d : Column t n), P t n d ∧ c = rawOf nm d := by
  induction cs with
  | nil => intro c hc; simp [rawList] at hc
  | @cons n σ nm t d rest ih =>
    obtain ⟨h1, h2⟩ := h
    intro c hc
    simp only [rawList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨t, nm, d, h1, rfl⟩
    · exact ih h2 c hc

/-- O que a ida e volta supõe das opções, dos nomes e dos tamanhos, para qualquer tipo. As opções padrão cumprem os três
primeiros limites (2¹⁷ linhas por página, 2²⁰ por row group e 2²⁰ bytes de dicionário). O arquivo é limitado em bits porque
as posições dos booleanos são contadas em bits; em 64 bits, `total` já garante `file`. -/
structure WriteLimits {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  pageRows : o.pageRows ≤ 2 ^ 26
  rowGroupRows : o.rowGroupRows ≤ 2 ^ 31
  dictBytes : o.maxDictBytes ≤ 2 ^ 28
  names : σ.Distinct
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  rows : df.nrows * 16 + 64 < USize.size
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o * 8 < USize.size
  total : fileSize df o < 2 ^ 58

theorem WriteLimits.read {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) {bs : ByteArray} (hz : bs.size = fileSize df o) :
    ReadLimits o df.nrows bs :=
  ⟨h.pageRows, h.dictBytes, h.rows, by have := h.file; omega, by have := h.total; omega⟩

/-- Os metadados de um chunk cabem no formato, e o tamanho descomprimido não passa de 64 vezes o gravado. -/
def MetaFits (o : WriteOpts) (c : RawCol) (n : Nat) : Prop := ∀ (a b : Nat), a % 8 = 0 → a < b → b ≤ n → b - a < 2 ^ 32 →
  (encodeChunk o c a b).usize ≤ 64 * (encodeChunk o c a b).size ∧ ChunkOK (encodeChunk o c a b)

theorem footerFits_each {P : (t : DType) → (n : Nat) → Column t n → Prop} {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o)
    (hC : ∀ {t : DType} (nm : String) (c : Column t df.nrows), P t df.nrows c → MetaFits o (rawOf nm c) df.nrows) (hP : EachCol P df.cols) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  have hrg := h.rowGroupRows
  have key : ∀ x ∈ (groupsOf df.nrows o).toList, ∀ c ∈ (rawCols df.cols #[]).toList,
      (encodeChunk o c x.1 x.2).usize ≤ 64 * (encodeChunk o c x.1 x.2).size ∧ ChunkOK (encodeChunk o c x.1 x.2) := by
    intro x hx c hc
    unfold groupsOf at hx
    rw [pageBounds_eq] at hx
    obtain ⟨⟨y1, y4⟩, y2, y3⟩ := boundsFrom_P (P := fun s e => s % 8 = 0 ∧ e - s < 2 ^ 32) (I := fun s => s % 8 = 0) (by omega) (fun s h => by omega)
      (fun s e h1 h2 => ⟨h1, by omega⟩) _ 0 rfl x hx
    rw [rawCols_eq, List.nil_append] at hc
    obtain ⟨t, nm, d, hd, rfl⟩ := each_rawList _ hP c hc
    exact hC nm d hd x.1 x.2 y1 y2 y3 y4
  refine footerFits_of_chunks (fun x hx => ?_) (fun x hx c hc => (key x hx c hc).2) h.ncols h.nameSize h.footer (by have := h.file; omega)
  have hle := chunksSize_le df o x hx
  have ht := h.total
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hk : chunksUsize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList ≤
      64 * chunksSize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList := by
    unfold chunksUsize chunksSize
    rw [Array.toList_zip, Array.toList_map, zip_map_self]
    refine sum_le_mul _ _ _ _ fun z hz => ?_
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hz
    exact (key y hy c hcm).1
  dsimp only at hle ⊢; omega

/-- A ida e volta do arquivo, se cada coluna volta e os metadados cabem no formato. -/
theorem read_write_each {P : (t : DType) → (n : Nat) → Column t n → Prop} {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WriteLimits df o)
    (parallel : Bool) (hP : EachCol P df.cols)
    (hC : ∀ {t : DType} (nm : String) (c : Column t df.nrows), P t df.nrows c → MetaFits o (rawOf nm c) df.nrows)
    (hR : ∀ (tail bs : ByteArray) (fm : FileMeta), bs = magic ++ joined (allPieces (chunksOf (rawCols df.cols #[]) df.nrows o)) ++ tail →
      bs.size = fileSize df o → fm.leaves = (rawCols df.cols #[]).map leafOf →
      ∀ {t : DType} (nm : String) (c : Column t df.nrows) (l1 l2 : List RawCol), (rawCols df.cols #[]).toList = l1 ++ rawOf nm c :: l2 →
        (∀ x ∈ l1, x.name ≠ nm) → (∀ x ∈ l2, x.name ≠ nm) → P t df.nrows c → ColBack o (rawCols df.cols #[]) bs fm parallel nm c) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  have hF := footerFits_each h hC hP
  have hnm := h.names
  have hl : (rawCols df.cols #[]).toList = [] ++ rawList df.cols := by rw [rawCols_eq]
  have hw := writeRaw_eq _ _ _ hF.file
  have hz : (writeRaw (rawCols df.cols #[]) df.nrows o).size = fileSize df o := by
    rw [hw]
    simp only [ByteArray.size_append, size_magic, size_le32, size_body, fileSize, footerSize]
  obtain ⟨tks, t1, cs', t2, t3⟩ := buildCols_each (cols := rawCols df.cols #[]) (by rw [hl, List.nil_append, rawList_names]; exact hnm) df.cols
    (hR _ _
      { numRows := df.nrows, leaves := (rawCols df.cols #[]).map leafOf
        rowGroups := (groupSpec (rawCols df.cols #[]) o.codec (layoutOf (rawCols df.cols #[]) df.nrows o) 4).toArray }
      (by dsimp only at hw; rw [hw, ByteArray.append_assoc, ByteArray.append_assoc]) hz rfl) [] hl hP
  refine ⟨writeRaw (rawCols df.cols #[]) df.nrows o, ⟨df.nrows, cs', df.small⟩, ?_, ?_, ?_⟩
  · unfold writeBytes; simp [hnm]
  · unfold readBytes
    rw [readFooter_writeRaw hF]
    simp only [bind, Except.bind, checkRows_writer, df.small, ↓reduceDIte]
    unfold buildCols
    simp only [t1, bind, Except.bind, t2]
    rw [nanosCols_written (cols := rawCols df.cols #[]) rfl]
    rfl
  · exact congrArg List.ofFn (funext t3)

/-! ## Largura fixa e booleanos -/

theorem fixed_back {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) {tail bs : ByteArray} {fm : FileMeta}
    (hbs : bs = magic ++ joined (allPieces (chunksOf (rawCols df.cols #[]) df.nrows o)) ++ tail) (hz : bs.size = fileSize df o)
    (hfm : fm.leaves = (rawCols df.cols #[]).map leafOf) (par : Bool) {t : DType} (hw : 0 < width t) (nm : String) (c : Column t df.nrows)
    {l1 l2 : List RawCol} (hl : (rawCols df.cols #[]).toList = l1 ++ rawOf nm c :: l2) (h1 : ∀ x ∈ l1, x.name ≠ nm) (h2 : ∀ x ∈ l2, x.name ≠ nm) :
    ColBack o (rawCols df.cols #[]) bs fm par nm c := by
  obtain ⟨tk, k1, st, k2, k3⟩ := columnTask_steps (h.read hz) h.rowGroupRows tail hbs hfm par hl h1 h2 (fixed_rawOf nm c hw (by have := h.rows; omega))
  obtain ⟨c', c1, c2⟩ := mkColumn_got nm c hw (by have := h.rows; omega) k2
  exact ⟨tk, k1, _, c', k3, c1, c2⟩

theorem fixed_fits {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) {t : DType} (hw : 0 < width t) (nm : String)
    (c : Column t df.nrows) : MetaFits o (rawOf nm c) df.nrows := fun _ _ h1 h2 h3 h4 =>
  chunk_limits (fixed_rawOf nm c hw (by have := h.rows; omega)) h.pageRows h.dictBytes (by have := h.rows; omega) h1 h2 h3 h4

theorem bits_back {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) {tail bs : ByteArray} {fm : FileMeta}
    (hbs : bs = magic ++ joined (allPieces (chunksOf (rawCols df.cols #[]) df.nrows o)) ++ tail) (hz : bs.size = fileSize df o)
    (hfm : fm.leaves = (rawCols df.cols #[]).map leafOf) (par : Bool) (nm : String) (c : Column .bool df.nrows)
    {l1 l2 : List RawCol} (hl : (rawCols df.cols #[]).toList = l1 ++ rawOf nm c :: l2) (h1 : ∀ x ∈ l1, x.name ≠ nm) (h2 : ∀ x ∈ l2, x.name ≠ nm) :
    ColBack o (rawCols df.cols #[]) bs fm par nm c := by
  obtain ⟨tk, k1, st, k2, k3⟩ := columnTask_run (t := .bool) (by decide) (by decide) (G := GotB (vbit (rawOf nm c).valid) c.data.bytes df.nrows) (o := o)
    (c := rawOf nm c) rfl (by simp only [width, DType.prim]; have := h.rows; omega) h.rowGroupRows tail hbs hfm par hl h1 h2
    (fun a b pre suf g1 g2 g3 _ _ g6 => chunk_bits (bits_rawOf nm c) (h.read hz) (by rw [hz]; exact h.file) g1 g2 g3 pre suf g6 par)
    (gotB_init _ _ _)
  obtain ⟨c', c1, c2⟩ := mkColumn_bits nm c df.small k2
  exact ⟨tk, k1, _, c', k3, c1, c2⟩

/-- Um chunk de booleanos: `K` é uma relação aditiva entre o tamanho descomprimido e o gravado, válida em cada página. -/
theorem encodeChunk_bitsK {K : Nat → Nat → Prop} (h0 : K 0 0) (hadd : ∀ {a b c d}, K a b → K c d → K (a + c) (b + d))
    {o : WriteOpts} {c : RawCol} {src : ByteArray} (hd : o.dictionary = false) (hv : c.vals = .bits src) (a b : Nat)
    (hK : ∀ x ∈ (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList, ∀ nn,
      let pg := dataPage o (x.2 - x.1) nn 0 (E.defLevels c.valid x.1 x.2 (E.countValid c.valid x.1 x.2)) (plainVals c x.1 x.2 (E.countValid c.valid x.1 x.2))
      K pg.2 (Pieces.size pg.1)) :
    K (encodeChunk o c a b).usize (encodeChunk o c a b).size ∧
      ∃ nulls mm, nulls ≤ b - a ∧ SmallMM mm ∧ (encodeChunk o c a b).stats = statsW nulls mm := by
  have key : ∃ (st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat) (total : Nat) (mm : Option (ByteArray × ByteArray)),
      (K st.2.1 (Pieces.size st.1) ∧ SmallMM mm) ∧
      encodeChunk o c a b = { pieces := st.1, size := Pieces.size st.1, dictLen := none, numValues := b - a, usize := st.2.1
                              encodings := #[0, 3], stats := statsW (b - a - total) mm } := by
    unfold encodeChunk
    simp only [Id.run, hd, hv, Bool.not_false, ↓reduceIte, Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ⟨_, _, _, ⟨?_, ?_⟩, rfl⟩
    · refine forIn'_inv (fun st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat => K st.2.1 (Pieces.size st.1)) _ _ ?_ _ h0
      rintro i hi ⟨out, us, mm, ones⟩ h1
      dsimp only at h1 ⊢
      have hi' : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size := by simp at hi; exact hi
      have hcn : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
          E.countValid c.valid ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).1 ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).2 := by
        rw [getElem!_pos _ i (by simpa using hi')]; simp
      rw [pieces_append]
      refine hadd h1 ?_
      have := hK _ (Array.getElem_mem_toList hi')
      simp only [plainVals, hv] at this
      simp only [hcn]
      exact this _
    · intro x hx
      split at hx
      · cases hx
      · cases hx
        dsimp only
        constructor <;> split <;> decide
  obtain ⟨st, total, mm, ⟨h1, h2⟩, e⟩ := key
  rw [e]
  exact ⟨h1, _, _, by omega, h2, rfl⟩

theorem bits_fits {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) (nm : String) (c : Column .bool df.nrows) :
    MetaFits o (rawOf nm c) df.nrows := by
  intro a b h1 h2 h3 h4
  have hpg := h.pageRows
  have hrows := h.rows
  have hF := bits_rawOf nm c
  rw [encodeChunk_bits hF.vals]
  obtain ⟨k1, nulls, mm, m1, m2, m3⟩ := encodeChunk_bitsK (K := fun u z => u ≤ 64 * z) (o := { o with dictionary := false }) (Nat.le_refl _)
    (fun h1 h2 => by omega) rfl hF.vals a b (by
      intro x hx nn
      rw [pageBounds_eq] at hx
      obtain ⟨x1, x2, x3⟩ := boundsFrom_P (P := PageSmall) (I := fun s => s % 8 = 0) (by omega) (fun s h => by omega)
        (fun s e h1 h2 => ⟨h1, by dsimp only at h2; omega⟩) _ a h1 x hx
      have := (bits_small hF (by omega) x1 x2 (by omega)).2
      exact dataPage_usize64 _ _ _ (levels_small hF.valid df.small x1 x2 (by omega)) (by omega))
  refine ⟨k1, chunkOK_plain rfl _ a b (by omega) ?_⟩
  rw [m3]
  exact wf_statsW (by omega) (fun x he => by have := m2 x he; omega)

/-- **Ida e volta de todos os tipos menos texto:** gravar um dataframe de colunas de largura fixa e booleanos, com ou sem nulos,
com ou sem dicionário, com ou sem Snappy, em páginas V1 ou V2, e ler o resultado, com ou sem paralelismo, devolve as mesmas
linhas, na mesma ordem. -/
theorem read_write_notext {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WriteLimits df o) (hcols : ∀ p ∈ σ, p.2 ≠ .utf8 ∧ p.2.prim ≠ .int128)
    (parallel : Bool := true) : ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  have each : ∀ {σ : Schema} {n : Nat} (cs : Cols σ n), (∀ p ∈ σ, p.2 ≠ .utf8 ∧ p.2.prim ≠ .int128) → EachCol (fun t _ _ => t ≠ .utf8 ∧ t.prim ≠ .int128) cs := by
    intro σ n cs
    induction cs with
    | nil => intro _; trivial
    | cons nm c rest ih => intro h; exact ⟨h _ List.mem_cons_self, ih fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
  refine read_write_each (P := fun t _ _ => t ≠ .utf8 ∧ t.prim ≠ .int128) df o h parallel (each _ hcols) ?_ ?_
  · intro t nm c ht
    by_cases hb : t = .bool
    · subst hb; exact bits_fits h nm c
    · exact fixed_fits h (by cases t <;> first | decide | exact (by decide : 0 < 8) | exact absurd rfl ht.1 | exact absurd rfl ht.2 | exact absurd rfl hb) nm c
  · intro tail bs fm hbs hz hfm t nm c l1 l2 hl h1 h2 ht
    by_cases hb : t = .bool
    · subst hb; exact bits_back h hbs hz hfm parallel nm c hl h1 h2
    · exact fixed_back h hbs hz hfm parallel (by cases t <;> first | decide | exact (by decide : 0 < 8) | exact absurd rfl ht.1 | exact absurd rfl ht.2 | exact absurd rfl hb) nm c hl h1 h2

end Tabulean.Parquet
