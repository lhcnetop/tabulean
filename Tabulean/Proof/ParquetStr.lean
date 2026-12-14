import Tabulean.Proof.ParquetEach

/-! # Textos no formato PLAIN

Um texto PLAIN é o tamanho em 4 bytes seguido dos bytes (`encV`). `plainStr_eq`: o escritor grava os textos das linhas
válidas, um depois do outro. `plainStrs_read`: o leitor tira deles os mesmos textos, cada um na sua linha. As linhas de uma
página são uma `List (Option ByteArray)`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Listas de textos -/

/-- Os textos das linhas válidas, em ordem. -/
def somes (rs : List (Option ByteArray)) : List ByteArray := rs.filterMap id

@[simp] theorem somes_none (rs : List (Option ByteArray)) : somes (none :: rs) = somes rs := rfl
@[simp] theorem somes_some (v : ByteArray) (rs : List (Option ByteArray)) : somes (some v :: rs) = v :: somes rs := rfl
@[simp] theorem somes_nil : somes [] = [] := rfl
theorem somes_append (a b : List (Option ByteArray)) : somes (a ++ b) = somes a ++ somes b := List.filterMap_append ..

/-- Um texto PLAIN. -/
def encV (v : ByteArray) : ByteArray := le32 v.size.toUInt32 ++ v
/-- Textos PLAIN em sequência. -/
def encVs (vs : List ByteArray) : ByteArray := joined (vs.map encV)

theorem encVs_cons (v : ByteArray) (vs : List ByteArray) : encVs (v :: vs) = le32 v.size.toUInt32 ++ v ++ encVs vs := rfl
@[simp] theorem size_encV (v : ByteArray) : (encV v).size = 4 + v.size := by simp [encV]
theorem size_encVs (vs : List ByteArray) : (encVs vs).size = 4 * vs.length + (joined vs).size := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [encVs_cons]; simp only [joined, ByteArray.size_append, size_le32, ih, List.length_cons]; omega

/-- Os `n` offsets e os bytes de uma coluna de textos cujos trechos cabem em `data`, com deslocamentos de 31 bits. -/
structure OffsOK (offs data : ByteArray) (n : Nat) : Prop where
  size : offs.size = 4 * (n + 1)
  mono : ∀ i < n, offAt offs i ≤ offAt offs (i + 1)
  fit : offAt offs n ≤ data.size
  dsize : data.size < USize.size
  last : offAt offs n < 2 ^ 31
  small : n * 8 + 64 < USize.size

theorem OffsOK.le {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) : ∀ j ≤ n, ∀ i ≤ j, offAt offs i ≤ offAt offs j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    intro hj i hi
    by_cases c : i = j + 1
    · rw [c]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) i (by omega)) (h.mono j (by omega))

/-- O texto do trecho `i`. -/
def slice (offs data : ByteArray) (i : Nat) : ByteArray := data.extract (offAt offs i) (offAt offs (i + 1))

theorem OffsOK.size_slice {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) {i : Nat} (hi : i < n) :
    (slice offs data i).size = offAt offs (i + 1) - offAt offs i := by
  have := h.le n (Nat.le_refl _) (i + 1) (by omega)
  have := h.fit
  unfold slice; simp; omega

/-- A linha `i`: `none` se nula. -/
def vrow (valid : Option ByteArray) (offs data : ByteArray) (i : Nat) : Option ByteArray :=
  if vbit valid i then some (slice offs data i) else none

/-- As `m` linhas a partir de `a`. -/
def vrows (valid : Option ByteArray) (offs data : ByteArray) (a m : Nat) : List (Option ByteArray) :=
  (List.range' a m).map (vrow valid offs data)

theorem vrows_succ (valid : Option ByteArray) (offs data : ByteArray) (a m : Nat) :
    vrows valid offs data a (m + 1) = vrow valid offs data a :: vrows valid offs data (a + 1) m := by
  unfold vrows; rw [List.range'_succ]; rfl

theorem vrows_add (valid : Option ByteArray) (offs data : ByteArray) (m k : Nat) : ∀ a,
    vrows valid offs data a (m + k) = vrows valid offs data a m ++ vrows valid offs data (a + m) k := by
  induction m with
  | zero => intro a; rw [Nat.zero_add]; rfl
  | succ m ih => intro a; rw [show m + 1 + k = (m + k) + 1 by omega, vrows_succ, vrows_succ, ih]; rw [show a + 1 + m = a + (m + 1) by omega]; rfl

theorem length_somes (valid : Option ByteArray) (offs data : ByteArray) : ∀ m a, (somes (vrows valid offs data a m)).length = cnt (vbit valid) a m := by
  intro m
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    have := cnt_add (vbit valid) a 1 m
    rw [Nat.add_comm 1 m] at this
    rw [vrows_succ, this, ← ih (a + 1)]
    unfold vrow
    cases h : vbit valid a <;> simp [cnt, h]
    omega

/-- Os textos de um trecho de linhas não passam dos bytes que ele cobre. -/
theorem OffsOK.somes_le {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) (valid : Option ByteArray) : ∀ m a, a + m ≤ n →
    (joined (somes (vrows valid offs data a m))).size ≤ offAt offs (a + m) - offAt offs a := by
  intro m
  induction m with
  | zero => intro a _; exact Nat.zero_le _
  | succ m ih =>
    intro a ha
    have i1 := ih (a + 1) (by omega)
    have i2 := h.mono a (by omega)
    have i3 := h.le (a + 1 + m) (by omega) (a + 1) (by omega)
    have i4 := h.size_slice (i := a) (by omega)
    rw [vrows_succ, show a + (m + 1) = a + 1 + m by omega]
    unfold vrow
    split
    · rw [somes_some]; simp only [joined, ByteArray.size_append]; omega
    · rw [somes_none]; omega

theorem sOff_eq {offs : ByteArray} {i : Nat} (h : i * 4 < USize.size) : E.sOff offs i.toUSize = (offAt offs i).toUSize := by
  have hU := usize_big
  unfold E.sOff offAt
  rw [rdu32_off h]
  exact u32_usize _ (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) hU)

theorem usize_sub {a b : Nat} (h : b ≤ a) (ha : a < USize.size) : a.toUSize - b.toUSize = (a - b).toUSize := by
  apply USize.toNat_inj.1
  rw [USize.toNat_sub_of_le _ _ ((ofN_le (by omega) ha).2 h), toUSize_toNat ha, toUSize_toNat (by omega), toUSize_toNat (by omega)]

/-! ## Escrita em sequência -/

/-- Copiar um trecho de outro buffer para o fim do que já foi escrito. -/
theorem Filled.slice {n : Nat} {out b : ByteArray} (h : Filled n out b) (src : ByteArray) {s len : Nat} (hs : s + len ≤ src.size)
    (hn : b.size + len ≤ n) : Filled n (src.copySlice s out b.size len false) (b ++ src.extract s (s + len)) := by
  rw [ByteArray.copySlice_eq_append, h.pre]
  refine .of_append _ _ ?_
  have := h.size
  have e : src.data.size = src.size := rfl
  have e2 : out.data.size = out.size := rfl
  rw [e, e2]
  simp; omega

theorem Filled.gb {n : Nat} {out b : ByteArray} (h : Filled n out b) {i : Nat} (hi : i < b.size) : IO.gb out i = IO.gb b i := by
  have := gb_extract (b := out) hi
  rw [← this, h.pre]

theorem Filled.of_gb {n : Nat} {out b : ByteArray} (h1 : out.size = n) (h2 : b.size ≤ n) (h : ∀ i < b.size, IO.gb out i = IO.gb b i) : Filled n out b := by
  refine ⟨h1, h2, ext_gb (by simp; omega) fun i => ?_⟩
  by_cases c : i < b.size
  · rw [gb_extract c, h i c]
  · rw [gb_ge (by simp; omega), gb_ge (by omega)]

theorem plainStr_succ (offs data : ByteArray) (valid : Option ByteArray) (out : ByteArray) (r b o : USize) (f : Nat) :
    E.plainStr.go offs data valid out r b o (f + 1) = if r ≥ b then out.extract 0 o.toNat else
      if (!okU valid r) = true then E.plainStr.go offs data valid out (r + 1) b o f else
        E.plainStr.go offs data valid (data.copySlice (E.sOff offs r).toNat (wru32 out o (E.sOff offs (r + 1) - E.sOff offs r).toUInt32)
          (o + 4).toNat (E.sOff offs (r + 1) - E.sOff offs r).toNat false) (r + 1) b (o + 4 + (E.sOff offs (r + 1) - E.sOff offs r)) f := rfl

theorem usize_u32 {n : Nat} (h : n < 2 ^ 32) : n.toUSize.toUInt32 = n.toUInt32 := by
  have hU := usize_big
  apply UInt32.toNat_inj.1
  rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; simp

/-- Um passo da gravação PLAIN: o tamanho e os bytes do trecho `i`. -/
theorem plain_put {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) {i D : Nat} (hi : i < n) {out B : ByteArray} (hF : Filled D out B)
    (hD : B.size + 4 + (slice offs data i).size ≤ D) (hu : D < USize.size) :
    Filled D (data.copySlice (E.sOff offs i.toUSize).toNat (wru32 out B.size.toUSize (E.sOff offs (i + 1).toUSize - E.sOff offs i.toUSize).toUInt32)
      (B.size.toUSize + 4).toNat (E.sOff offs (i + 1).toUSize - E.sOff offs i.toUSize).toNat false) (B ++ encV (slice offs data i)) ∧
    B.size.toUSize + 4 + (E.sOff offs (i + 1).toUSize - E.sOff offs i.toUSize) = (B ++ encV (slice offs data i)).size.toUSize := by
  have hU := usize_big
  have hn := h.small
  have hz := h.size_slice hi
  have h1 := h.mono i hi
  have h2 := h.le n (Nat.le_refl _) (i + 1) (by omega)
  have h3 := h.fit
  have h4 := h.last
  have h5 := h.dsize
  have e4 : (4 : USize) = (4 : Nat).toUSize := rfl
  rw [sOff_eq (by omega), sOff_eq (by omega), usize_sub h1 (by omega), ← hz, e4, ofN_add (by omega), ofN_add (by omega),
    toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), usize_u32 (by omega)]
  refine ⟨?_, by simp only [ByteArray.size_append, size_encV, Nat.add_assoc]⟩
  have w := hF.wr32 (slice offs data i).size.toUInt32 (by omega) hu
  have hbu := wru32_eq (a := out) B.size.toUSize (slice offs data i).size.toUInt32 (by rw [hF.size]; exact hu)
    (by rw [toUSize_toNat (by omega), hF.size]; omega)
  rw [toUSize_toNat (by omega)] at hbu
  rw [hbu]
  have := w.slice data (s := offAt offs i) (len := (slice offs data i).size) (by omega) (by simp only [ByteArray.size_append, size_le32]; omega)
  simp only [ByteArray.size_append, size_le32] at this
  rw [show offAt offs i + (slice offs data i).size = offAt offs (i + 1) by omega, ByteArray.append_assoc] at this
  exact this

theorem plainStr_go {valid : Option ByteArray} {offs data : ByteArray} {n b D : Nat} (h : OffsOK offs data n) (hv : ∀ bm ∈ valid, bm.size < USize.size)
    (hb : b ≤ n) (hu : D < USize.size) : ∀ (f r : Nat) (out B : ByteArray), r ≤ b → b - r < f → Filled D out B →
      B.size + (encVs (somes (vrows valid offs data r (b - r)))).size ≤ D →
      E.plainStr.go offs data valid out r.toUSize b.toUSize B.size.toUSize f = B ++ encVs (somes (vrows valid offs data r (b - r))) := by
  have hn := h.small
  intro f
  induction f with
  | zero => intro r out B _ h; omega
  | succ f ih =>
    intro r out B hr hf hF hD
    rw [plainStr_succ]
    simp only [usize_ge (show r < USize.size by omega) (show b < USize.size by omega)]
    by_cases c : b ≤ r
    · simp only [c, ↓reduceIte]
      rw [toUSize_toNat (by omega), hF.pre, show b - r = 0 by omega]
      exact (ByteArray.append_empty ..).symm
    simp only [c, ↓reduceIte]
    rw [show b - r = (b - (r + 1)) + 1 by omega, vrows_succ] at hD ⊢
    rw [ok_eq hv (by omega)]
    unfold vrow at hD ⊢
    by_cases hp : vbit valid r = true
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, somes_some, encVs, List.map_cons, joined, ByteArray.size_append, size_encV] at hD ⊢
      obtain ⟨p1, p2⟩ := plain_put h (show r < n by omega) hF (by omega) hu
      rw [usize_succ (by omega), p2, ih (r + 1) _ _ (by omega) (by omega) p1 (by
        simp only [ByteArray.size_append, size_encV]; unfold encVs; omega), ByteArray.append_assoc]; rfl
    · have hp : vbit valid r = false := by simpa using hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, somes_none] at hD ⊢
      rw [usize_succ (by omega)]
      exact ih (r + 1) out B (by omega) (by omega) hF hD

/-- **Os valores PLAIN de uma página de texto** são os textos das linhas válidas, em ordem. -/
theorem plainStr_eq {valid : Option ByteArray} {offs data : ByteArray} {n a b : Nat} (h : OffsOK offs data n) (hv : ∀ bm ∈ valid, bm.size < USize.size)
    (hab : a ≤ b) (hb : b ≤ n) (hu : 4 * (b - a) + offAt offs n < USize.size) :
    E.plainStr offs data valid a b (cnt (vbit valid) a (b - a)) = encVs (somes (vrows valid offs data a (b - a))) := by
  have hn := h.small
  have hU := usize_big
  have h1 := h.le b hb a hab
  have h2 := h.le n (Nat.le_refl _) b hb
  have h3 := h.last
  have hl := length_somes valid offs data (b - a) a
  have hs := h.somes_le valid (b - a) a (by omega)
  rw [show a + (b - a) = b by omega] at hs
  have hc := cnt_le (vbit valid) a (b - a)
  unfold E.plainStr
  dsimp only
  rw [sOff_eq (by omega), sOff_eq (by omega), usize_sub h1 (by omega), toUSize_toNat (by omega)]
  have := plainStr_go h hv hb (D := 4 * cnt (vbit valid) a (b - a) + (offAt offs b - offAt offs a)) (by omega) (b - a + 1) a
    (ByteArray.replicate (4 * cnt (vbit valid) a (b - a) + (offAt offs b - offAt offs a)) 0) .empty hab (by omega)
    ⟨Buf.size_replicate _ _, by simp, by simp⟩ (by rw [size_encVs, hl]; simp; omega)
  rw [ByteArray.empty_append] at this
  exact this

theorem plainDictStr_go {offs data : ByteArray} {n D : Nat} (h : OffsOK offs data n) (hu : D < USize.size) :
    ∀ (f j : Nat) (out B : ByteArray), j ≤ n → n - j < f → Filled D out B → B.size + (encVs (somes (vrows none offs data j (n - j)))).size = D →
      E.plainDictStr.go offs data out j.toUSize n.toUSize B.size.toUSize f = B ++ encVs (somes (vrows none offs data j (n - j))) := by
  have hn := h.small
  intro f
  induction f with
  | zero => intro r out B _ h; omega
  | succ f ih =>
    intro r out B hr hf hF hD
    unfold E.plainDictStr.go
    simp only [usize_ge (show r < USize.size by omega) (show n < USize.size by omega)]
    by_cases c : n ≤ r
    · simp only [c, ↓reduceIte]
      rw [show n - r = 0 by omega] at hD ⊢
      rw [hF.done (by rw [← hD]; rfl)]
      exact (ByteArray.append_empty ..).symm
    simp only [c, ↓reduceIte]
    rw [show n - r = (n - (r + 1)) + 1 by omega, vrows_succ] at hD ⊢
    unfold vrow at hD ⊢
    simp only [vbit, ↓reduceIte, somes_some, encVs, List.map_cons, joined, ByteArray.size_append, size_encV] at hD ⊢
    obtain ⟨p1, p2⟩ := plain_put h (show r < n by omega) hF (by omega) hu
    rw [usize_succ (by omega), p2, ih (r + 1) _ _ (by omega) (by omega) p1 (by
      simp only [ByteArray.size_append, size_encV]; unfold encVs; omega), ByteArray.append_assoc]; rfl

end Tabulean.Parquet
