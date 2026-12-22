import Tabulean.Proof.ParquetStrCol

/-! # Ida e volta de todos os tipos

`read_write_all`: `read_write_notext` mais as colunas de texto. `TextOK` diz o que se supõe de uma coluna de texto. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## O que o escritor recebe de uma coluna de texto -/

/-- Offsets e bytes gravados de uma coluna de texto. -/
def textBufs {n : Nat} (s : StrBuf n) : ByteArray × ByteArray :=
  match s.text? with
  | some b => (b.offsets.bytes, b.data)
  | none => boxedToArrow (Array.ofFn s.load)

/-- O que a ida e volta supõe de uma coluna de texto: offsets em ordem e dentro dos dados, UTF-8 válido nas linhas não nulas,
menos de 2 GiB de texto na coluna e no máximo 512 MiB em cada página de linhas. Fora do layout Arrow (`boxed`), os offsets são do escritor. -/
structure TextOK (o : WriteOpts) {n : Nat} (c : Column .utf8 n) : Prop where
  arrow : ∀ b, StrBuf.text? c.data = some b → (∀ i < n, offAt b.offsets.bytes i ≤ offAt b.offsets.bytes (i + 1)) ∧
    offAt b.offsets.bytes n ≤ b.data.size ∧ b.data.size < USize.size ∧ offAt b.offsets.bytes n < 2 ^ 31 ∧
    ∀ i : Fin n, c.validAt i = true → (b.data.extract (b.start i) (b.stop i)).IsValidUTF8
  boxed : StrBuf.text? c.data = none → (joined ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8))).size < 2 ^ 31
  page : PageText o (textBufs c.data).1 n

theorem boxed_spec (a : Array String) (hn : a.size * 8 + 64 < USize.size) (hl : (joined (a.toList.map (·.toUTF8))).size < 2 ^ 31) :
    (boxedToArrow a).1.size = 4 * (a.size + 1) ∧ (boxedToArrow a).2 = joined (a.toList.map (·.toUTF8)) ∧
      ∀ i ≤ a.size, offAt (boxedToArrow a).1 i = (joined ((a.toList.map (·.toUTF8)).take i)).size := by
  have hU := usize_big
  have hz : [:a.size].size = a.size := by simp [Std.Legacy.Range.size]
  have mono : ∀ i, (joined ((a.toList.map (·.toUTF8)).take i)).size ≤ (joined (a.toList.map (·.toUTF8))).size := by
    intro i
    conv => rhs; rw [← List.take_append_drop i (a.toList.map (·.toUTF8)), joined_append, ByteArray.size_append]
    omega
  have key : ∃ st : ByteArray × ByteArray, (st.1.size = 4 * (a.size + 1) ∧ st.2 = joined ((a.toList.map (·.toUTF8)).take a.size) ∧
      ∀ i ≤ a.size, offAt st.1 i = if i ≤ a.size then (joined ((a.toList.map (·.toUTF8)).take i)).size else 0) ∧ boxedToArrow a = st := by
    unfold boxedToArrow
    simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', hz]
    refine ⟨_, ?_, rfl⟩
    refine forIn'_index (fun k (st : ByteArray × ByteArray) => st.1.size = 4 * (a.size + 1) ∧ st.2 = joined ((a.toList.map (·.toUTF8)).take k) ∧
      ∀ i ≤ a.size, offAt st.1 i = if i ≤ k then (joined ((a.toList.map (·.toUTF8)).take i)).size else 0) _ ?_ _ ?_
    · rintro i hi ⟨offs, data⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      have hi' : i < a.size := by simp at hi; exact hi
      have e : data ++ a[i].toUTF8 = joined ((a.toList.map (·.toUTF8)).take (i + 1)) := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi'), joined_append, h2]; simp [joined]
      refine ⟨by rw [size_wr32]; exact h1, e, fun j hj => ?_⟩
      have m := mono (i + 1)
      rw [e]
      unfold offAt
      rw [rd32_wr32 _ _ _ _ (by omega) (by omega)]
      by_cases c : i + 1 = j
      · subst c; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _)]
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt m (Nat.lt_trans hl (by decide)))
      · rw [ite_eq_right c]
        have := h3 j hj
        unfold offAt at this; rw [this]
        by_cases d : j ≤ i
        · rw [ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right d, ite_eq_right (by omega)]
    · refine ⟨Buf.size_replicate _ _, by simp [joined], fun i _ => ?_⟩
      have : offAt (ByteArray.replicate (4 * (a.size + 1)) 0) i = 0 := by
        have := (offsTo_zeros a.size).zero
        unfold offAt
        rw [rd32_congr (b := ByteArray.replicate (4 * (a.size + 1)) 0) (j := 4 * 0) fun k _ => by rw [gb_replicate, gb_replicate]]
        exact this
      rw [this]; split
      · have : i = 0 := by omega
        subst this; simp [joined]
      · rfl
  obtain ⟨st, ⟨h1, h2, h3⟩, e⟩ := key
  rw [e]
  refine ⟨h1, by rw [h2, List.take_of_length_le (by simp)], fun i hi => ?_⟩
  rw [h3 i hi, ite_eq_left hi]

theorem strOf_utf8 (s : String) : strOf s.toUTF8 = s := by
  unfold strOf Utf8.decode
  rw [ByteArray.extract_zero_size, fromUTF8?_toUTF8]

/-- O escritor recebe textos que o leitor aceita, e cada linha é o valor da coluna. -/
theorem texts_rawOf {o : WriteOpts} {n : Nat} (nm : String) (c : Column .utf8 n) (hn : n * 8 + 64 < USize.size) (h : TextOK o c) :
    Texts (rawOf nm c) n (textBufs c.data).1 (textBufs c.data).2 ∧
      ∀ i : Fin n, strOf (slice (textBufs c.data).1 (textBufs c.data).2 i.val) = DType.utf8.load c.data i := by
  have hU := usize_big
  have hv : ValidOK (rawOf nm c).valid n := by
    intro bm hbm
    simp only [rawOf, Option.mem_def, Option.map_eq_some_iff] at hbm
    obtain ⟨v, _, rfl⟩ := hbm
    have : v.bytes.size = (n + 7) / 8 := v.size_eq.trans (Nat.mul_one _)
    exact ⟨by omega, v.lt_usize⟩
  have hva : (rawOf nm c).vals = .str (textBufs c.data).1 (textBufs c.data).2 := by
    unfold rawOf textBufs
    dsimp only
    cases StrBuf.text? c.data <;> rfl
  cases hb : StrBuf.text? c.data with
  | some b =>
    have hbu : textBufs c.data = (b.offsets.bytes, b.data) := by unfold textBufs; rw [hb]
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.arrow b hb
    rw [hbu] at hva ⊢
    have hsz : b.offsets.bytes.size = 4 * (n + 1) := b.offsets.size_eq.trans (Nat.mul_comm _ _)
    have hok : OffsOK b.offsets.bytes b.data n := ⟨hsz, a1, a2, a3, a4, hn⟩
    have hst : ∀ i : Fin n, b.start i = offAt b.offsets.bytes i.val ∧ b.stop i = offAt b.offsets.bytes (i.val + 1) := by
      intro i
      simp only [TextBuf.start, TextBuf.stop, buf32_rd, offAt, Nat.mul_comm 4, and_self]
    refine ⟨⟨rfl, hv, hva, hok, fun i hi hvi => ?_⟩, fun i => ?_⟩
    · have := a5 ⟨i, hi⟩ (by rw [← vbit_rawOf nm c]; exact hvi)
      rw [(hst _).1, (hst _).2] at this; exact this
    · have := hok.le n (Nat.le_refl _) (i.val + 1) (by omega)
      rw [slice_str (a1 i.val i.isLt) (by show _ ≤ b.data.size; omega)]
      show _ = StrBuf.load c.data i
      rw [← StrBuf.load_text? hb]
      simp only [TextBuf.load, (hst i).1, (hst i).2]
  | none =>
    generalize ha : Array.ofFn (StrBuf.load c.data) = a
    have hbt : textBufs c.data = boxedToArrow a := by unfold textBufs; rw [hb, ha]
    have b1 : a.size = n := by rw [← ha]; simp
    have hl : ∀ i (h : i < a.size), a[i] = StrBuf.load c.data ⟨i, b1 ▸ h⟩ := by subst ha; intro i h; simp
    have b2 := h.boxed hb
    rw [show List.ofFn (StrBuf.load c.data) = a.toList by rw [← ha]; simp] at b2
    clear ha
    subst b1
    rw [hbt] at hva ⊢
    obtain ⟨s1, s2, s3⟩ := boxed_spec a hn b2
    have ht : ∀ L : List ByteArray, txt (L.map some) = joined L := fun L => by unfold txt; rw [somes_map]
    have hsl : ∀ i (hi : i < a.size), slice (boxedToArrow a).1 (boxedToArrow a).2 i = a[i].toUTF8 := fun i hi =>
      slice_of (R := (a.toList.map (·.toUTF8)).map some) (fun j hj => by rw [s3 j (by simpa using hj), ← List.map_take (f := some), ht])
        (by rw [ht, s2]; exact Nat.le_refl _) (fun k _ => by rw [ht, s2]) (by simpa using hi) (by simp)
    have hlast := s3 a.size (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at hlast
    refine ⟨⟨rfl, hv, hva, ⟨s1, fun i hi => ?_, by rw [hlast, s2]; exact Nat.le_refl _, by rw [s2]; omega, by omega, hn⟩, fun i hi _ => ?_⟩, fun i => ?_⟩
    · rw [s3 i (by omega), s3 (i + 1) (by omega), List.take_succ_eq_append_getElem (by simpa using hi), joined_append, ByteArray.size_append]; omega
    · rw [hsl i hi]; exact a[i].isValidUTF8
    · rw [hsl i.val i.isLt, strOf_utf8]
      exact hl i.val i.isLt

/-! ## Uma coluna de texto -/

theorem text_fits {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) (nm : String) (c : Column .utf8 df.nrows) (hc : TextOK o c) :
    MetaFits o (rawOf nm c) df.nrows :=
  str_limits (texts_rawOf nm c h.rows hc).1 hc.page h.pageRows h.dictBytes

theorem text_back {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WriteLimits df o) {tail bs : ByteArray} {fm : FileMeta}
    (hbs : bs = magic ++ joined (allPieces (chunksOf (rawCols df.cols #[]) df.nrows o)) ++ tail) (hz : bs.size = fileSize df o)
    (hfm : fm.leaves = (rawCols df.cols #[]).map leafOf) (par : Bool) (nm : String) (c : Column .utf8 df.nrows) (hc : TextOK o c)
    {l1 l2 : List RawCol} (hl : (rawCols df.cols #[]).toList = l1 ++ rawOf nm c :: l2) (h1 : ∀ x ∈ l1, x.name ≠ nm) (h2 : ∀ x ∈ l2, x.name ≠ nm) :
    ColBack o (rawCols df.cols #[]) bs fm par nm c := by
  obtain ⟨hT, hval⟩ := texts_rawOf nm c h.rows hc
  have hrg := h.rowGroupRows
  have hsm := h.rows
  have hpr : 0 < max 8 (o.rowGroupRows / 8 * 8) := by omega
  generalize hcols : rawCols df.cols #[] = cols at *
  have hlay : layoutOf cols df.nrows o = (boundsFrom (max 8 (o.rowGroupRows / 8 * 8)) df.nrows
      ((df.nrows - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2) := by
    unfold layoutOf groupsOf; rw [pageBounds_eq]
  have hck := checkColumn_leafOf hfm hl h1 h2
  have hG := str_groups (o := o) (cols := cols) (c := rawOf nm c) (l1 := l1) (l2 := l2) (bs := bs) (n := df.nrows) hl h1 hpr (by omega)
    (fun a b pre suf g1 g2 g3 g4 g5 g6 => str_chunk hT (h.read hz) hc.page g1 g2 g3 (by omega) pre suf g5 g6)
    ((df.nrows - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0 magic tail (by rw [size_magic]; omega) rfl (by omega) (by
      have := Nat.lt_div_mul_add (a := df.nrows - 0) hpr
      rw [Nat.succ_mul]; exact this) (by
        rw [hbs, ← hlay]; congr 3
        unfold allPieces chunksOf layoutOf groupPieces
        simp [List.flatMap_map])
  dsimp only at hG
  rw [← hlay, size_magic] at hG
  simp only [Nat.sub_zero] at hG
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have hst := hT.ok.somes_le (rawOf nm c).valid df.nrows 0 (by omega)
  have hlast := hT.ok.last
  obtain ⟨col, k1, k2⟩ := str_ok g2 g1.symm (by omega) (by rw [g4]; unfold txt; rw [Nat.zero_add] at hst; omega)
  obtain ⟨tk, t1, t2⟩ := (task_of hck (groupSpec cols o.codec (layoutOf cols df.nrows o) 4).toArray df.nrows par col).2 k1
  have hrows : ∀ i, col.get i = c.get i := by
    have e : List.ofFn col.get = List.ofFn c.get := by
      refine (k2.trans g3).trans ?_
      refine (List.ext_getElem (by simp [vrows]) fun i q1 q2 => ?_)
      have hi : i < df.nrows := by simpa using q2
      simp only [vrows, List.getElem_map, List.getElem_range', List.getElem_ofFn, Nat.zero_add, Nat.one_mul]
      rw [Column.get_eq_validAt, ← vbit_rawOf nm c ⟨i, hi⟩]
      unfold vrow
      by_cases hvi : vbit (rawOf nm c).valid i = true
      · simp only [hvi, ↓reduceIte, Option.map_some]; rw [hval ⟨i, hi⟩]
      · simp only [hvi, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    intro i
    have := congrArg (fun l => l[i.val]?) e
    simpa using this
  cases hg : tk.get with
  | error e => rw [hg] at t2; cases t2
  | ok b => rw [hg] at t2; exact ⟨tk, t1, b, col, hg, t2, hrows⟩

/-- O que se supõe de cada coluna: nada, exceto nas de texto. -/
def ColOK (o : WriteOpts) : (t : DType) → (n : Nat) → Column t n → Prop
  | .utf8, _, c => TextOK o c
  | _, _, _ => True

/-- **Guarda da ida e volta:** fora do texto, `ColOK` não supõe nada, e assim `read_write_all` vale para toda coluna de todo
outro tipo. A prova lista os construtores de `DType` um a um, sem caso genérico: um tipo novo não compila sem entrar aqui, e uma
exclusão em `ColOK` (como `| .novo .. => False`) torna este teorema falso. O enunciado está em `scripts/ida-e-volta.txt`. -/
theorem ColOK_of_ne_utf8 (o : WriteOpts) {t : DType} {n : Nat} (c : Column t n) (ht : t ≠ .utf8) : ColOK o t n c :=
  match t, c, ht with
  | .bool, _, _ => trivial
  | .int8, _, _ => trivial
  | .int16, _, _ => trivial
  | .int32, _, _ => trivial
  | .int64, _, _ => trivial
  | .uint8, _, _ => trivial
  | .uint16, _, _ => trivial
  | .uint32, _, _ => trivial
  | .uint64, _, _ => trivial
  | .float64, _, _ => trivial
  | .float32, _, _ => trivial
  | .timestamp, _, _ => trivial
  | .date, _, _ => trivial
  | .timestampMs, _, _ => trivial
  | .timestampNs, _, _ => trivial
  | .time, _, _ => trivial
  | .decimal _ _ _, _, _ => trivial
  | .utf8, _, h => absurd rfl h

/-- **Ida e volta de todos os tipos:** gravar um dataframe, com ou sem nulos, com ou sem dicionário, com ou sem Snappy, em
páginas V1 ou V2, e ler o resultado, com ou sem paralelismo, devolve as mesmas linhas, na mesma ordem. -/
theorem read_write_all {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WriteLimits df o) (htext : EachCol (ColOK o) df.cols)
    (parallel : Bool := true) : ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  refine read_write_each (P := ColOK o) df o h parallel htext ?_ ?_
  · intro t nm c hc
    by_cases hb : t = .bool
    · subst hb; exact bits_fits h nm c
    by_cases ht : t = .utf8
    · subst ht; exact text_fits h nm c hc
    · exact fixed_fits h (by cases t <;> first | decide | exact (by decide : 0 < 8) | exact absurd rfl ht | exact absurd rfl hb) nm c
  · intro tail bs fm hbs hz hfm t nm c l1 l2 hl h1 h2 hc
    by_cases hb : t = .bool
    · subst hb; exact bits_back h hbs hz hfm parallel nm c hl h1 h2
    by_cases ht : t = .utf8
    · subst ht; exact text_back h hbs hz hfm parallel nm c hc hl h1 h2
    · exact fixed_back h hbs hz hfm parallel (by cases t <;> first | decide | exact (by decide : 0 < 8) | exact absurd rfl ht | exact absurd rfl hb) nm c hl h1 h2

end Tabulean.Parquet
