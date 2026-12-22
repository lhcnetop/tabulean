import Tabulean.IO.Kernels
import Tabulean.IO.Encode

/-! # Bytes e bits dos laços do Parquet

Escrita de um byte e de uma palavra, `setRange` e `popcount`. Só fala dos laços, e não do leitor: por isso o leitor pode importar este arquivo
e os que dependem dele (`ParquetBits`, `KernelWords`, `ParquetStrOffs`, `ParquetStrFast`, `TextPages`). -/

namespace Tabulean.Parquet
open Tabulean.IO

/-! ## Bytes -/

theorem gb_lt {b : ByteArray} {i : Nat} (h : i < b.size) : gb b i = b[i] := by simp [gb, h]
theorem gb_ge {b : ByteArray} {i : Nat} (h : b.size ≤ i) : gb b i = 0 := by simp [gb]; omega

theorem gb_wr8 (a : ByteArray) (i j : Nat) (v : UInt8) (h : i < a.size) :
    gb (wr8 a i v) j = if j = i then v else gb a j := by
  unfold wr8
  simp only [h, ↓reduceDIte]
  have hs : (a.set i v h).size = a.size := by simp [← ByteArray.size_data]
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_set, Array.getElem_set]
    by_cases e : i = j
    · simp [e]
    · simp [e, show ¬ j = i by omega]
  · rw [gb_ge (by omega), gb_ge (by omega)]
    simp [show ¬ j = i by omega]

theorem size_wr8 (a : ByteArray) (i : Nat) (v : UInt8) : (wr8 a i v).size = a.size := by
  unfold wr8; split <;> simp [← ByteArray.size_data]

theorem size_wr64 (a : ByteArray) (i : Nat) (v : UInt64) : (wr64 a i v).size = a.size := by
  unfold wr64; dsimp only; split
  · exact W64.size_uset ..
  · rfl

theorem gb_wr64_ones (a : ByteArray) (i j : Nat) (h : i + 8 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr64 a i 0xFFFFFFFFFFFFFFFF) j = if i ≤ j ∧ j < i + 8 then 0xff else gb a j := by
  have hi : (USize.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  have hz := size_wr64 a i 0xFFFFFFFFFFFFFFFF
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    unfold wr64
    simp only [hi, h, and_self, ↓reduceDIte]
    unfold ByteArray.usetUInt64LE
    simp only [hi, getElem_set!']
    by_cases c : i ≤ j ∧ j < i + 8
    · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [c, ↓reduceIte]
      simp [show ¬ i + 7 = j by omega, show ¬ i + 6 = j by omega, show ¬ i + 5 = j by omega, show ¬ i + 4 = j by omega,
        show ¬ i + 3 = j by omega, show ¬ i + 2 = j by omega, show ¬ i + 1 = j by omega, show ¬ i = j by omega]
  · rw [gb_ge (by omega), gb_ge (by omega)]
    simp [show ¬ (i ≤ j ∧ j < i + 8) by omega]

theorem size_wr32 (a : ByteArray) (i : Nat) (v : UInt32) : (wr32 a i v).size = a.size := by
  unfold wr32; dsimp only; split
  · exact W32.size_uset ..
  · rfl

theorem usize_le : USize.size ≤ 2 ^ 64 := by
  unfold USize.size
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-! ## Bits ligados -/

open IO.K

theorem bit_ones : ∀ k : Nat, k < 8 → ((0xff : UInt8) >>> k.toUInt8) &&& 1 != 0 := by
  have : ∀ k : Fin 8, (((0xff : UInt8) >>> k.val.toUInt8) &&& 1 != 0) = true := by decide
  exact fun k h => this ⟨k, h⟩

theorem bit_or (x : UInt8) (a b : Nat) (ha : a < 8) (hb : b < 8) :
    (((x ||| ((1 : UInt8) <<< a.toUInt8)) >>> b.toUInt8) &&& 1 != 0) = ((x >>> b.toUInt8 &&& 1 != 0) || decide (a = b)) := by
  have : ∀ a b : Fin 8, ∀ x : BitVec 8, (((UInt8.ofBitVec x ||| ((1 : UInt8) <<< a.val.toUInt8)) >>> b.val.toUInt8) &&& 1 != 0) =
      ((UInt8.ofBitVec x >>> b.val.toUInt8 &&& 1 != 0) || decide (a = b)) := by decide +kernel
  have := this ⟨a, ha⟩ ⟨b, hb⟩ x.toBitVec
  simpa using this

theorem ones_of_bits (x : UInt8) (h : ∀ k < 8, (x >>> k.toUInt8 &&& 1 != 0) = true) : x = 0xff := by
  have : ∀ x : BitVec 8, (∀ k : Fin 8, (UInt8.ofBitVec x >>> k.val.toUInt8 &&& 1 != 0) = true) → UInt8.ofBitVec x = 0xff := by
    decide +kernel
  exact this x.toBitVec fun k => h k.val k.isLt

theorem bitAt_setBit (b : ByteArray) (i j : Nat) (h : i / 8 < b.size) :
    bitAt (setBit b i) j = (bitAt b j || decide (i = j)) := by
  unfold bitAt setBit
  dsimp only
  rw [gb_wr8 _ _ _ _ h]
  by_cases e : j / 8 = i / 8
  · simp only [e, ↓reduceIte]
    rw [bit_or _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    congr 1
    simp only [decide_eq_decide]; omega
  · simp only [e, ↓reduceIte]
    simp [show ¬ i = j by intro h; subst h; exact e rfl]

/-- Os primeiros `k` bits ligados. -/
def Ones (b : ByteArray) (k : Nat) : Prop := ∀ i < k, bitAt b i = true

theorem bitAt_ff {b : ByteArray} {i : Nat} (h : gb b (i / 8) = 0xff) : bitAt b i = true := by
  unfold bitAt; rw [h]; exact bit_ones _ (Nat.mod_lt _ (by omega))

theorem gb_ones {b : ByteArray} {k j : Nat} (h : Ones b k) (hj : 8 * j + 8 ≤ k) : gb b j = 0xff := by
  apply ones_of_bits
  intro i hi
  have := h (8 * j + i) (by omega)
  unfold bitAt at this
  rwa [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega] at this

/-- `setRange` liga os bits `[r, stop)` e não mexe nos anteriores. -/
theorem setRange_ones (b : ByteArray) (r stop : Nat) (hb : Ones b r) (hr : r ≤ stop) (hs : stop ≤ 8 * b.size)
    (hu : b.size < USize.size) : Ones (setRange b r stop) stop ∧ (setRange b r stop).size = b.size := by
  fun_induction setRange b r stop with
  | case1 b r h1 h2 ih =>
    simp at h2
    have hz := size_wr64 b (r / 8) 0xFFFFFFFFFFFFFFFF
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      by_cases c : i < r
      · have := hb i c
        unfold bitAt at this ⊢
        rw [gb_wr64_ones _ _ _ (by omega) hu]; split
        · exact bit_ones _ (Nat.mod_lt _ (by omega))
        · exact this
      · apply bitAt_ff
        rw [gb_wr64_ones _ _ _ (by omega) hu]; simp; omega
  | case2 b r h1 h2 h3 ih =>
    simp at h3
    have hz := size_wr8 b (r / 8) 0xff
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      by_cases c : i < r
      · have := hb i c
        unfold bitAt at this ⊢
        rw [gb_wr8 _ _ _ _ (by omega)]; split
        · exact bit_ones _ (Nat.mod_lt _ (by omega))
        · exact this
      · apply bitAt_ff
        rw [gb_wr8 _ _ _ _ (by omega)]; simp; omega
  | case3 b r h1 h2 h3 ih =>
    have hz : (setBit b r).size = b.size := size_wr8 ..
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      rw [bitAt_setBit _ _ _ (by omega)]
      by_cases c : i < r
      · simp [hb i c]
      · simp; right; omega
  | case4 b r h => 
    have : r = stop := by omega
    subst this; exact ⟨hb, rfl⟩

theorem rd64_ones {b : ByteArray} {i : Nat} (h : ∀ k < 8, gb b (i + k) = 0xff) : rd64 b i = 0xFFFFFFFFFFFFFFFF := by
  unfold rd64
  dsimp only
  split
  · rename_i hc
    have g : ∀ k (hk : k < 8), b[(USize.ofNat i).toNat + k]'(by omega) = 0xff := by
      intro k hk
      rw [← gb_lt, hc.2]; exact h k hk
    unfold ByteArray.ugetUInt64LE
    dsimp only
    rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega), g 6 (by omega),
      g 7 (by omega)]
    decide
  · have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
    decide

/-- Com todos os bits ligados, `popcount` conta todos. -/
theorem popcount_go_ones {b : ByteArray} {n : Nat} (h : Ones b n) (i acc : Nat) (hi : i ≤ n)
    (hm : i % 8 = 0 ∨ n < i + 64) : popcount.go b n i acc = acc + (n - i) := by
  fun_induction popcount.go b n i acc with
  | case1 i acc h1 ih =>
    have e : popcount64 (rd64 b (i / 8)) = 64 := by
      rw [rd64_ones (fun k hk => gb_ones h (by omega))]; decide
    rw [ih (by omega) (by omega), e]; omega
  | case2 i acc h1 h2 ih =>
    simp only [h i h2, ↓reduceIte, ↓reduceDIte] at ih ⊢
    rw [ih (by omega) (by omega)]; omega
  | case3 i acc h1 h2 => omega

theorem popcount_ones {b : ByteArray} {n : Nat} (h : Ones b n) : popcount b n = n := by
  unfold popcount
  rw [popcount_go_ones h 0 0 (by omega) (by omega)]; omega

end Tabulean.Parquet
