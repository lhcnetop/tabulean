import Tabulean.Proof.ParquetBits

/-! # Palavras e posições `USize`

Contas de posição sem volta, igualdade de buffers byte a byte, os bytes de uma palavra, oito escritas de uma vez e a cópia de um trecho. -/

namespace Tabulean.Parquet
open Tabulean.IO
open IO.K

theorem shl_toNat (r : USize) (k w : Nat) (hk : k ≤ 8) (hw : w = 2 ^ k) (h : r.toNat * w < USize.size) :
    (r <<< (OfNat.ofNat k : USize)).toNat = r.toNat * w := by
  rw [USize.toNat_shiftLeft, lit_toNat k hk, Nat.mod_eq_of_lt (a := k) (by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega), Nat.shiftLeft_eq, ← hw]
  exact Nat.mod_eq_of_lt h

end Tabulean.Parquet

namespace Tabulean.IO.Snappy
open Tabulean.Parquet Tabulean.IO.K

theorem ofN_add {a b : Nat} (h : a + b < USize.size) : a.toUSize + b.toUSize = (a + b).toUSize := by
  apply USize.toNat_inj.1
  rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; exact h), toUSize_toNat (by omega),
    toUSize_toNat (by omega), toUSize_toNat h]

theorem ofN_sub {a b : Nat} (h : b ≤ a) (ha : a < USize.size) : a.toUSize - b.toUSize = (a - b).toUSize := by
  apply USize.toNat_inj.1
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, toUSize_toNat (by omega), toUSize_toNat ha]; exact h), toUSize_toNat ha,
    toUSize_toNat (by omega), toUSize_toNat (by omega)]

theorem ofN_lt {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : a.toUSize < b.toUSize ↔ a < b := by
  rw [USize.lt_iff_toNat_lt, toUSize_toNat ha, toUSize_toNat hb]

theorem ofN_le {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : a.toUSize ≤ b.toUSize ↔ a ≤ b := by
  rw [USize.le_iff_toNat_le, toUSize_toNat ha, toUSize_toNat hb]

theorem ofN_beq {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : (a.toUSize == b.toUSize) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  rw [← USize.toNat_inj, toUSize_toNat ha, toUSize_toNat hb]

/-- Os `k` primeiros bytes de `out` são os de `s`. -/
def Good (s out : ByteArray) (k : Nat) : Prop := ∀ i < k, gb out i = gb s i

theorem size_wr64' (a : ByteArray) (i : USize) (v : UInt64) : (wru64 a i v).size = a.size := by
  unfold wru64; split
  · exact W64.size_uset ..
  · rfl

theorem good_all {s out : ByteArray} (hz : out.size = s.size) (h : Good s out s.size) : out = s := by
  apply ByteArray.ext_getElem hz
  intro i h1 h2
  have := h i h2
  rwa [gb_lt h1, gb_lt h2] at this

theorem ext_gb {a b : ByteArray} (hz : a.size = b.size) (h : ∀ i, gb a i = gb b i) : a = b :=
  good_all (s := b) hz fun i _ => h i

theorem size_wru32 (a : ByteArray) (i : USize) (v : UInt32) : (wru32 a i v).size = a.size := by
  unfold wru32; split
  · exact W32.size_uset ..
  · rfl

end Tabulean.IO.Snappy

namespace Tabulean.Parquet
open Tabulean.IO
open IO.K IO.Snappy

/-! ## Os bytes de uma palavra -/

/-- O byte `i` de uma palavra. -/
def byt (v : UInt64) (i : Nat) : UInt8 := (v >>> (8 * i).toUInt64).toUInt8

theorem byt_bit (v : UInt64) (i k : Nat) (hi : i < 8) (hk : k < 8) : (byt v i).toNat.testBit k = v.toNat.testBit (8 * i + k) := by
  have e : (8 * i).toUInt64.toNat = 8 * i := by simp; omega
  unfold byt
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (a := 8 * i) (by omega),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

theorem u8_ext {x y : UInt8} (h : ∀ k < 8, x.toNat.testBit k = y.toNat.testBit k) : x = y := u8_of_bits fun k hk => h k hk

theorem byt32 (v : UInt64) (i : Nat) (hi : i < 4) : (v.toUInt32 >>> (8 * i).toUInt32).toUInt8 = byt v i := by
  apply u8_ext
  intro k hk
  have e : (8 * i).toUInt32.toNat = 8 * i := by simp; omega
  rw [byt_bit v i k (by omega) hk, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, e, Nat.mod_eq_of_lt (a := 8 * i) (by omega),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]
  simp [hk]; omega

/-! ## Oito escritas -/

theorem usize_uset (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.size) : (a.usetUInt64LE i v h).usize = a.usize := by
  unfold ByteArray.usize; rw [W64.size_uset]

theorem wru64_uset {a : ByteArray} {o : USize} (h : o + 64 ≤ a.usize ∧ o ≤ o + 64) (k : USize) (hk : k.toNat ≤ 56) (v : UInt64) :
    wru64 a (o + k) v = a.usetUInt64LE (o + k) v (fits8 h k hk) := by
  have f := fits8 h k hk
  have hu := usize_le_size a
  have hb := usize_big
  have e64 : (64 : USize).toNat = 64 := toUSize_toNat (n := 64) (by omega)
  have e8 : (8 : USize).toNat = 8 := toUSize_toNat (n := 8) (by omega)
  have h1 := USize.le_iff_toNat_le.1 h.1
  have h2 := USize.le_iff_toNat_le.1 h.2
  have hs : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, e64, ← hs] at h1 h2
  have ho := o.toNat_lt_size
  have g : o.toNat + 64 < USize.size := by
    by_cases c : o.toNat + 64 < USize.size
    · exact c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  rw [Nat.mod_eq_of_lt g] at h1 h2
  have ek : (o + k).toNat = o.toNat + k.toNat := by rw [USize.toNat_add, ← hs, Nat.mod_eq_of_lt (by omega)]
  have ek8 : (o + k + 8).toNat = o.toNat + k.toNat + 8 := by rw [USize.toNat_add, ek, e8, ← hs, Nat.mod_eq_of_lt (by omega)]
  unfold wru64
  rw [dite_eq_left ⟨by rw [USize.le_iff_toNat_le, ek8]; omega, by rw [USize.le_iff_toNat_le, ek8, ek]; omega⟩]

theorem wr8x64_eq (a : ByteArray) (o : USize) (v0 v1 v2 v3 v4 v5 v6 v7 : UInt64) : wr8x64 a o v0 v1 v2 v3 v4 v5 v6 v7 =
    wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 a (o + 0) v0) (o + 8) v1) (o + 16) v2) (o + 24) v3) (o + 32) v4) (o + 40) v5) (o + 48) v6)
      (o + 56) v7 := by
  unfold wr8x64
  split
  · rename_i h
    dsimp only
    rw [wru64_uset h 0 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 8 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 16 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 24 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 32 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 40 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 48 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 56 (lit8 _ (by decide))]
  · rfl

/-! ## Cópia direta -/

theorem copySlice_any (src dst : ByteArray) (s d len : Nat) (ex : Bool) (h : d + len ≤ dst.size) :
    (src.copySlice s dst d len ex).size = dst.size ∧ ∀ j, gb (src.copySlice s dst d len ex) j =
      if d ≤ j ∧ j < d + min len (src.size - s) then gb src (s + (j - d)) else gb dst j := by
  rw [ByteArray.copySlice_eq_append]
  generalize hm : min len (src.size - s) = m
  have e : min len (src.data.size - s) = m := by rw [← hm]; simp only [ByteArray.size_data]
  have z1 : (dst.extract 0 d).size = d := by simp; omega
  have z2 : (src.extract s (s + len)).size = m := by simp; omega
  rw [e]
  refine ⟨by simp; omega, fun j => ?_⟩
  rw [ByteArray.append_assoc, gb_append, z1, gb_append, z2, gb_extract', gb_extract', gb_extract']
  by_cases c1 : j < d
  · simp [c1, show ¬ d ≤ j by omega]
  · by_cases c2 : j < d + m
    · simp [c1, c2, show d ≤ j by omega, show j - d < m by omega, show j - d < len by omega]
    · simp only [c1, c2, ↓reduceIte, show ¬ j - d < m by omega, and_false, ByteArray.size_data]
      rw [show d + m + (j - d - m) = j by omega]
      split
      · rfl
      · rw [gb_ge (by omega)]

end Tabulean.Parquet
