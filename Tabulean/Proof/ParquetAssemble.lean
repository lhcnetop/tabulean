import Tabulean.Proof.ParquetFrags
import Tabulean.Proof.ParquetDictRead

/-! # Textos: juntar os fragmentos

`assembleStr_rows`: a coluna montada tem as linhas dos fragmentos, em ordem. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## `Utf8.decode` só olha os bytes do valor -/

theorem byteAt_gb (b : ByteArray) (i : Nat) : Utf8.byteAt b i = gb b i := by
  unfold Utf8.byteAt
  split
  · rename_i h; rw [gb_lt h]
  · rename_i h; rw [gb_ge (by omega)]

theorem lossyGo_shift {a b : ByteArray} {s d len : Nat} (h : ∀ k < len, gb a (s + k) = gb b (d + k)) :
    ∀ (m k : Nat) (acc : String), len - k ≤ m → Utf8.lossyGo a (s + len) (s + k) acc = Utf8.lossyGo b (d + len) (d + k) acc := by
  intro m
  induction m with
  | zero =>
    intro k acc hm
    unfold Utf8.lossyGo
    rw [ite_eq_right (show ¬ s + k < s + len by omega), ite_eq_right (show ¬ d + k < d + len by omega)]
  | succ m ih =>
    intro k acc hm
    unfold Utf8.lossyGo
    by_cases hk : k < len
    · rw [ite_eq_left (show s + k < s + len by omega), ite_eq_left (show d + k < d + len by omega)]
      have g : ∀ j, k + j < len → Utf8.byteAt a (s + k + j) = Utf8.byteAt b (d + k + j) := by
        intro j hj; rw [byteAt_gb, byteAt_gb, Nat.add_assoc, Nat.add_assoc]; exact h _ hj
      have g0 := g 0 (by omega)
      simp only [Nat.add_zero] at g0
      have i1 := fun acc => ih (k + 1) acc (by omega)
      have i2 := fun acc => ih (k + 2) acc (by omega)
      have i3 := fun acc => ih (k + 3) acc (by omega)
      have i4 := fun acc => ih (k + 4) acc (by omega)
      simp only [← Nat.add_assoc] at i1 i2 i3 i4
      have d1 : decide (s + k + 1 < s + len) = decide (k + 1 < len) := by simp; omega
      have d2 : decide (s + k + 2 < s + len) = decide (k + 2 < len) := by simp; omega
      have d3 : decide (s + k + 3 < s + len) = decide (k + 3 < len) := by simp; omega
      have e1 : decide (d + k + 1 < d + len) = decide (k + 1 < len) := by simp; omega
      have e2 : decide (d + k + 2 < d + len) = decide (k + 2 < len) := by simp; omega
      have e3 : decide (d + k + 3 < d + len) = decide (k + 3 < len) := by simp; omega
      dsimp only
      rw [g0, d1, d2, d3, e1, e2, e3, i1, i1, i2, i3, i4]
      by_cases c1 : k + 1 < len
      · rw [g 1 c1]
        by_cases c2 : k + 2 < len
        · rw [g 2 c2]
          by_cases c3 : k + 3 < len
          · rw [g 3 c3]
          · simp [c3]
        · simp [c2, show ¬ k + 3 < len by omega]
      · simp [c1, show ¬ k + 2 < len by omega, show ¬ k + 3 < len by omega]
    · rw [ite_eq_right (show ¬ s + k < s + len by omega), ite_eq_right (show ¬ d + k < d + len by omega)]

theorem decode_shift {a b : ByteArray} {s d len : Nat} (ha : s + len ≤ a.size) (hb : d + len ≤ b.size) (h : ∀ k < len, gb a (s + k) = gb b (d + k)) :
    Utf8.decode a s (s + len) = Utf8.decode b d (d + len) := by
  have e : a.extract s (s + len) = b.extract d (d + len) := by
    apply ext_gb
    · simp; omega
    · intro i
      rw [gb_extract', gb_extract']
      by_cases c : i < len
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h i c
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold Utf8.decode
  rw [e, Nat.min_eq_left ha, Nat.min_eq_left hb]
  have := lossyGo_shift h len 0 "" (by omega)
  simp only [Nat.add_zero] at this
  rw [this]

/-! ## Os offsets deslocados -/

theorem shiftOffs_spec {src : ByteArray} {n d B m : Nat} (hn : n * 8 < USize.size) (hd : d + m ≤ n + 1) (hB : ∀ j < m, offAt src j + B < 2 ^ 32) :
    ∀ (f j : Nat) (dst : ByteArray), j ≤ m → m ≤ j + f → dst.size = 4 * (n + 1) →
      let R := shiftOffs src dst d.toUSize B.toUInt32 j.toUSize m.toUSize f
      R.size = 4 * (n + 1) ∧ ∀ i, offAt R i = if d + j ≤ i ∧ i < d + m then offAt src (i - d) + B else offAt dst i := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro j dst hjm hj hz; exact ⟨hz, fun i => by rw [ite_eq_right (by omega)]; rfl⟩
  | succ f ih =>
    intro j dst hjm hj hz
    by_cases c : j < m
    · dsimp only
      unfold shiftOffs
      rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 c)]
      have e1 : j.toUSize + 1 = (j + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      have hb := hB j c
      have ev : rdu32 src (j.toUSize <<< 2) + B.toUInt32 = (offAt src j + B).toUSize.toUInt32 := by
        rw [rdu32_off (by omega)]
        apply UInt32.toNat_inj.1
        rw [UInt32.toNat_add, USize.toNat_toUInt32, toUSize_toNat (by omega)]
        show (offAt src j + B % 2 ^ 32) % 2 ^ 32 = (offAt src j + B) % 2 ^ 32
        omega
      rw [e1, ev, ofN_add (by omega)]
      have g := offAt_wr (b := dst) hz (show d + j ≤ n by omega) hn hb
      obtain ⟨i1, i2⟩ := ih (j + 1) (wru32 dst ((d + j).toUSize <<< 2) (offAt src j + B).toUSize.toUInt32) (by omega) (by omega) (by rw [size_wru32]; exact hz)
      refine ⟨i1, fun i => ?_⟩
      rw [i2, g]
      by_cases h1 : i = d + j
      · subst h1; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]; congr 2; omega
      · rw [ite_eq_right h1]
        by_cases h2 : d + j ≤ i ∧ i < d + m
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · dsimp only
      unfold shiftOffs
      rw [ite_eq_right (fun h => c ((ofN_lt (by omega) (by omega)).1 h))]
      exact ⟨hz, fun i => by rw [ite_eq_right (by omega)]⟩

/-! ## O estado do laço -/

/-- Bytes de um fragmento. -/
def flen (f : Frag) : Nat := (rd32 f.offs (4 * f.nv)).toNat
def flens (fs : List Frag) : Nat := (fs.map flen).sum

/-- O valor da linha `i` de um fragmento. -/
def fragGet (f : Frag) (i : Nat) : Option String :=
  if f.nulls = 0 ∨ bitAt f.valid i = true then some (Utf8.decode f.vals (offAt f.offs i) (offAt f.offs (i + 1))) else none

/-- As linhas de um fragmento. -/
def fragRows (f : Frag) : List (Option String) := (List.range f.nv).map (fragGet f)

/-- O valor da linha `i` da coluna em montagem; `an` diz se há bitmap. -/
def strAt (an : Bool) (valid data offs : ByteArray) (i : Nat) : Option String :=
  if an = false ∨ bitAt valid i = true then some (Utf8.decode data (offAt offs i) (offAt offs (i + 1))) else none

abbrev AsmSt := ByteArray × Nat × ByteArray × ByteArray × Nat

def asmStep (an : Bool) (s : AsmSt) (f : Frag) : AsmSt :=
  (if an then (if (f.nulls == 0) = true then setRange s.1 s.2.1 (s.2.1 + f.nv) else orBits f.valid 0 s.1 s.2.1 f.nv) else s.1,
    s.2.1 + f.nv,
    f.vals.copySlice 0 s.2.2.1 s.2.2.2.2 (flen f) false,
    shiftOffs f.offs s.2.2.2.1 s.2.1.toUSize s.2.2.2.2.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1),
    s.2.2.2.2 + flen f)

structure Asm (n tot : Nat) (an : Bool) (s : AsmSt) (L : List (Option String)) : Prop where
  row : s.2.1 ≤ n
  base : s.2.2.2.2 ≤ tot
  data : s.2.2.1.size = tot
  offs : s.2.2.2.1.size = 4 * (n + 1)
  last : offAt s.2.2.2.1 s.2.1 = s.2.2.2.2
  mono : ∀ i < s.2.1, offAt s.2.2.2.1 i ≤ offAt s.2.2.2.1 (i + 1) ∧ offAt s.2.2.2.1 (i + 1) ≤ s.2.2.2.2
  valid : an = true → s.1.size = (n + 7) / 8 ∧ ∀ i, s.2.1 ≤ i → bitAt s.1 i = false
  rows : (List.range s.2.1).map (strAt an s.1 s.2.2.1 s.2.2.2.1) = L

theorem range_map_add {α : Type} (f : Nat → α) (a b : Nat) : (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun i => f (a + i) := by
  rw [List.range_add]; simp [Function.comp_def]

theorem asmStep_ok {n tot : Nat} {an : Bool} {s : AsmSt} {L : List (Option String)} {f : Frag} (hn : n * 8 < USize.size) (ht : tot < 2 ^ 31)
    (h : Asm n tot an s L) (hf : FragOK f) (hr : s.2.1 + f.nv ≤ n) (hb : s.2.2.2.2 + flen f ≤ tot) (ha : an = false → f.nulls = 0) :
    Asm n tot an (asmStep an s f) (L ++ fragRows f) := by
  have hU := usize_big
  obtain ⟨valid, row, data, offs, base⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 hr hb
  have fl : flen f = f.vals.size := hf.offs.last
  have fz := hf.offs.zero
  have fm := hf.offs.mono
  have fe : offAt f.offs f.nv = flen f := rfl
  obtain ⟨o1, o2⟩ := shiftOffs_spec (src := f.offs) (d := row) (B := base) (m := f.nv + 1) hn (by omega)
    (fun j hj => by have := fm j f.nv (by omega) (Nat.le_refl _); omega) (f.nv + 1) 1 offs (by omega) (by omega) h4
  change (shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1)).size = _ at o1
  change ∀ i, offAt (shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1)) i = _ at o2
  obtain ⟨d1, d2⟩ := copySlice_any f.vals data 0 base (flen f) false (by omega)
  unfold asmStep
  dsimp only
  generalize hO : shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1) = O at *
  generalize hD : f.vals.copySlice 0 data base (flen f) false = D at *
  have oOld : ∀ i ≤ row, offAt O i = offAt offs i := fun i hi => by rw [o2, ite_eq_right (by omega)]
  have oNew : ∀ i ≤ f.nv, offAt O (row + i) = offAt f.offs i + base := by
    intro i hi
    by_cases c : i = 0
    · subst c; rw [Nat.add_zero, oOld _ (Nat.le_refl _), h5, fz]; omega
    · rw [o2, ite_eq_left (by omega)]; congr 2; omega
  generalize hV : (if an then (if (f.nulls == 0) = true then setRange valid row (row + f.nv) else orBits f.valid 0 valid row f.nv) else valid) = V
  have v : an = true → V.size = (n + 7) / 8 ∧ (∀ i, row + f.nv ≤ i → bitAt V i = false) ∧ (∀ i < row, bitAt V i = bitAt valid i) ∧
      ∀ i < f.nv, (bitAt V (row + i) = true ↔ f.nulls = 0 ∨ bitAt f.valid i = true) := by
    intro a
    obtain ⟨v1, v2⟩ := h7 a
    subst hV
    rw [ite_eq_left a]
    by_cases c : f.nulls = 0
    · rw [ite_eq_left (by simpa using c)]
      obtain ⟨s1, s2⟩ := setRange_bits valid row (row + f.nv) (by omega) (by omega)
      refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [s2, v2 i (by omega)]; simp; omega
      · rw [s2]; simp; omega
      · rw [s2]; simp [c, hi]
    · rw [ite_eq_right (by simpa using c)]
      have hs := hf.valid c
      have hsm := hf.small
      obtain ⟨s1, s2⟩ := orBits_any (src := f.valid) (dst := valid) (sb := 0) (row := row) (c := f.nv) (by
        have := usize_le; omega) (by omega) (by omega) (by omega) (by omega) v2
      refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [s2, ite_eq_right (by omega)]; simp; omega
      · rw [s2, ite_eq_left hi]
      · rw [s2, ite_eq_right (by omega)]; simp [c, hi, show row + i - row = i by omega]
  refine ⟨hr, hb, by dsimp only; omega, o1, ?_, ?_, fun a => ⟨(v a).1, (v a).2.1⟩, ?_⟩
  · dsimp only; rw [oNew _ (Nat.le_refl _), fe]; omega
  · dsimp only
    intro i hi
    by_cases c : i < row
    · rw [oOld _ (by omega), oOld _ (by omega)]; have := h6 i c; omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = row + k := ⟨i - row, by omega⟩
      rw [Nat.add_assoc, oNew _ (by omega), oNew _ (by omega)]
      have a := fm k (k + 1) (by omega) (by omega)
      have b := fm (k + 1) f.nv (by omega) (Nat.le_refl _)
      omega
  · dsimp only
    rw [range_map_add, ← h8]
    congr 1
    · apply List.map_congr_left
      intro i hi
      have hi : i < row := by simpa using hi
      have m := h6 i hi
      unfold strAt
      rw [oOld _ (by omega), oOld _ (by omega)]
      have : Utf8.decode D (offAt offs i) (offAt offs (i + 1)) = Utf8.decode data (offAt offs i) (offAt offs (i + 1)) := by
        have := decode_shift (a := D) (b := data) (s := offAt offs i) (d := offAt offs i) (len := offAt offs (i + 1) - offAt offs i) (by omega) (by omega)
          (fun k hk => by rw [d2, ite_eq_right (by omega)])
        rwa [show offAt offs i + (offAt offs (i + 1) - offAt offs i) = offAt offs (i + 1) by omega] at this
      rw [this]
      cases an
      · simp
      · simp only [Bool.true_eq_false, false_or]; rw [(v rfl).2.2.1 i hi]
    · unfold fragRows
      apply List.map_congr_left
      intro i hi
      have hi : i < f.nv := by simpa using hi
      have a := fm i (i + 1) (by omega) (by omega)
      have b := fm (i + 1) f.nv (by omega) (Nat.le_refl _)
      unfold strAt fragGet
      rw [Nat.add_assoc, oNew _ (by omega), oNew _ (by omega)]
      have : Utf8.decode D (offAt f.offs i + base) (offAt f.offs (i + 1) + base) = Utf8.decode f.vals (offAt f.offs i) (offAt f.offs (i + 1)) := by
        have := decode_shift (a := D) (b := f.vals) (s := offAt f.offs i + base) (d := offAt f.offs i) (len := offAt f.offs (i + 1) - offAt f.offs i) (by omega) (by omega)
          (fun k hk => by rw [d2, ite_eq_left (by omega)]; congr 1; omega)
        rwa [show offAt f.offs i + base + (offAt f.offs (i + 1) - offAt f.offs i) = offAt f.offs (i + 1) + base by omega,
          show offAt f.offs i + (offAt f.offs (i + 1) - offAt f.offs i) = offAt f.offs (i + 1) by omega] at this
      rw [this]
      cases an
      · simp [ha rfl]
      · simp only [Bool.true_eq_false, false_or, (v rfl).2.2.2 i hi]

end Tabulean.Parquet
