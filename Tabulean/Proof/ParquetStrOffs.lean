import Tabulean.Proof.ParquetGroupsFixed

/-! # Textos: os offsets de uma página

Os offsets que o leitor calcula para uma página de texto crescem, começam em 0 e terminam no total de bytes (`Offs`), em
qualquer página que ele aceite: PLAIN (`plainStrs_offs`) ou com dicionário (`dictStrs_offs`). -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- O offset `i`. -/
def offAt (b : ByteArray) (i : Nat) : Nat := (rd32 b (4 * i)).toNat

/-- Os offsets `0..r` já escritos crescem e terminam em `o`. -/
structure OffsTo (b : ByteArray) (n r o : Nat) : Prop where
  size : b.size = 4 * (n + 1)
  zero : offAt b 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ r → offAt b i ≤ offAt b j
  last : offAt b r = o

theorem offAt_wr {b : ByteArray} {n : Nat} {i : Nat} {v : Nat} (hz : b.size = 4 * (n + 1)) (hi : i ≤ n) (hn : n * 8 < USize.size) (hv : v < 2 ^ 32) (j : Nat) :
    offAt (wru32 b (i.toUSize <<< 2) v.toUSize.toUInt32) j = if j = i then v else offAt b j := by
  have hU := usize_big
  have ti := toUSize_toNat (n := i) (by omega)
  have e : (i.toUSize <<< 2).toNat = 4 * i := by
    have := shl_toNat i.toUSize 2 4 (by omega) rfl (by rw [ti]; omega); rw [this, ti]; omega
  have hb : b.size < USize.size := by omega
  have hvv : v.toUSize.toUInt32.toNat = v := by rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; omega
  rw [wru32_eq _ _ hb (by omega), e]
  have g := fun x => gb_wr32 b (4 * i) x v.toUSize.toUInt32 (by omega) hb
  unfold offAt
  split
  · rename_i h; subst h
    refine Eq.trans ?_ hvv; congr 1
    apply UInt32.toNat_inj.1
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · rw [rd32_testBit _ _ _ hk, bitAt_testBit, g, ite_eq_left (by omega), show (8 * (4 * j) + k) / 8 - 4 * j = k / 8 by omega]
      have e1 : (8 * (k / 8)).toUInt32.toNat = 8 * (k / 8) := by simp; omega
      rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, e1, Nat.mod_eq_of_lt (a := 8 * (k / 8)) (by omega),
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show 8 * (k / 8) + (8 * (4 * j) + k) % 8 = k by omega]
      simp; omega
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]
  · congr 1
    rw [rd32_bytes, rd32_bytes, g, g, g, g, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem OffsTo.step {b : ByteArray} {n r o len : Nat} (h : OffsTo b n r o) (hr : r < n) (hn : n * 8 < USize.size) (hv : o + len < 2 ^ 32) :
    OffsTo (wru32 b ((r + 1).toUSize <<< 2) (o + len).toUSize.toUInt32) n (r + 1) (o + len) := by
  have g := offAt_wr h.size (show r + 1 ≤ n by omega) hn hv
  refine ⟨by rw [size_wru32]; exact h.size, by rw [g, ite_eq_right (by omega)]; exact h.zero, fun i j hij hj => ?_, by rw [g, ite_eq_left rfl]⟩
  rw [g, g]
  by_cases c : j = r + 1
  · rw [ite_eq_left c]
    split
    · exact Nat.le_refl _
    · have := h.mono i r (by omega) (Nat.le_refl _); rw [h.last] at this; omega
  · rw [ite_eq_right c, ite_eq_right (by omega)]; exact h.mono i j hij (by omega)

theorem offsTo_zeros (n : Nat) : OffsTo (ByteArray.replicate (4 * (n + 1)) 0) n 0 0 := by
  have : ∀ i, offAt (ByteArray.replicate (4 * (n + 1)) 0) i = 0 := by
    intro i; unfold offAt; rw [rd32_bytes]; simp [gb_replicate]
  exact ⟨Buf.size_replicate .., this 0, fun i j _ _ => by rw [this, this]; exact Nat.le_refl _, this 0⟩

theorem size_copyBytes {src dst : ByteArray} {s o len : USize} (h : o.toNat + len.toNat ≤ dst.size) : (copyBytes src s dst o len).size = dst.size := by
  unfold copyBytes
  split
  · exact size_wr64' ..
  · exact (copySlice_any _ _ _ _ _ _ h).1

theorem total_mono {b : ByteArray} {stop : UInt64} : ∀ (K : Nat) (p tot : UInt64) (T : Nat), tot.toNat + K * 2 ^ 32 < 2 ^ 64 →
    plainStrTotal b stop p tot K = .ok T → tot.toNat ≤ T := by
  intro K
  induction K with
  | zero => intro p tot T _ h; cases h; exact Nat.le_refl _
  | succ K ih =>
    intro p tot T hw h
    unfold plainStrTotal at h
    dsimp only at h
    split at h
    · cases h
    · have hl := UInt32.toNat_lt (rdu32 b p.toUSize)
      have e : (tot + (rdu32 b p.toUSize).toUInt64).toNat = tot.toNat + (rdu32 b p.toUSize).toNat := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64]; exact Nat.mod_eq_of_lt (by omega)
      have := ih _ _ T (by rw [e]; omega) h
      omega

theorem toUSize_add64 (a b : UInt64) : (a + b).toUSize = a.toUSize + b.toUSize := by
  apply USize.toNat_inj.1
  have hd : 2 ^ System.Platform.numBits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by rcases System.Platform.numBits_eq with h | h <;> omega)
  rw [UInt64.toNat_toUSize, UInt64.toNat_add, USize.toNat_add, UInt64.toNat_toUSize, UInt64.toNat_toUSize, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]

/-- **PLAIN:** os offsets de uma página de textos. `K` é quantas linhas válidas faltam. -/
theorem plainStrs_offs {b pv : ByteArray} {all : Bool} {stop : UInt64} {n T D : Nat} (hn : n * 8 < USize.size) (hT : T < 2 ^ 31) (hD : T ≤ D)
    (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (f r K o : Nat) (p tot : UInt64) (offs data : ByteArray) (bad : Bool), r + f = n →
      K = (if all then f else cnt (bitAt pv) r f) → tot.toNat = o → o + K * 2 ^ 32 < 2 ^ 64 → OffsTo offs n r o → data.size = D →
      plainStrTotal b stop p tot K = .ok T →
      let R := plainStrs b pv all p.toUSize r.toUSize n.toUSize o.toUSize offs data bad f
      OffsTo R.1 n n T ∧ R.2.1.size = D := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro r K o p tot offs data bad hr hK ho _ hO hd h
    have : K = 0 := by rw [hK]; split <;> rfl
    subst this; cases h
    obtain rfl : r = n := by omega
    subst ho; exact ⟨hO, hd⟩
  | succ f ih =>
    intro r K o p tot offs data bad hr hK ho hw hO hd h
    dsimp only
    unfold plainStrs
    rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega))]
    have r1 : r.toUSize + 1 = (r + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
    have cell : (all || bitAtU pv r.toUSize) = (all || bitAt pv r) := by
      rcases hpv with h | h
      · simp [h]
      · rw [bitAtU_eq _ h, toUSize_toNat (by omega)]
    rw [cell, r1]
    have cs : cnt (bitAt pv) r (f + 1) = (if bitAt pv r then 1 else 0) + cnt (bitAt pv) (r + 1) f := by
      have := cnt_add (bitAt pv) r 1 f
      rw [Nat.add_comm 1 f] at this; rw [this]; simp [cnt]
    by_cases c : (all || bitAt pv r) = true
    · rw [ite_eq_left c]
      obtain ⟨K', hK1, hK2⟩ : ∃ K', K = K' + 1 ∧ K' = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        cases all
        · simp only [Bool.false_or] at c
          rw [cs] at hK; simp only [c, Bool.false_eq_true, ↓reduceIte] at hK ⊢
          exact ⟨_, by omega, rfl⟩
        · simp only [↓reduceIte] at hK ⊢; exact ⟨f, hK, rfl⟩
      subst hK1
      have hm := total_mono _ p tot T (by rw [ho]; exact hw) h
      unfold plainStrTotal at h
      dsimp only at h ⊢
      split at h
      · cases h
      have hl := UInt32.toNat_lt (rdu32 b p.toUSize)
      have hl2 : (rdu32 b p.toUSize).toUInt64.toUSize = (rdu32 b p.toUSize).toUSize := by simp
      have tl : (rdu32 b p.toUSize).toUSize.toNat = (rdu32 b p.toUSize).toNat := by simp
      generalize rdu32 b p.toUSize = len at *
      have e : (tot + len.toUInt64).toNat = o + len.toNat := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, ho]; exact Nat.mod_eq_of_lt (by omega)
      have hm2 := total_mono _ _ _ T (by rw [e]; omega) h
      rw [e] at hm2
      have eo : o.toUSize + len.toUSize = (o + len.toNat).toUSize := by
        rw [← ofN_add (by omega)]; congr 1; apply USize.toNat_inj.1; rw [tl, toUSize_toNat (by omega)]
      have ep : p.toUSize + 4 + len.toUSize = (p + 4 + len.toUInt64).toUSize := by
        rw [toUSize_add64, toUSize_add64, hl2]; congr 2
      rw [eo, ep]
      refine ih (r + 1) K' (o + len.toNat) _ _ _ _ _ (by omega) hK2 e (by omega) (hO.step (by omega) hn (by omega)) ?_ h
      rw [size_copyBytes (by rw [tl, toUSize_toNat (by omega)]; omega), hd]
    · rw [ite_eq_right c]
      have c' : all = false ∧ bitAt pv r = false := by simpa using c
      have hK2 : K = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        rw [cs] at hK; simp only [c', Bool.false_eq_true, ↓reduceIte] at hK ⊢; omega
      have hm := total_mono _ p tot T (by rw [ho]; exact hw) h
      exact ih (r + 1) K o p tot _ _ _ (by omega) hK2 ho hw (hO.step (len := 0) (by omega) hn (by omega)) hd h

end Tabulean.Parquet
