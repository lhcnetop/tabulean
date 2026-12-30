import Tabulean.Proof.FloatBits

/-! # O que os bits de um `Float` dizem do valor

O expoente e a mantissa como contas sobre `b.toNat`, e quando `Float.ofBits b` é `NaN`. Fica à parte porque `Compute/FloatDecode.lean`,
de que as colunas dependem, só precisa disto. -/

namespace Tabulean.FloatKey
open Float.Model Float.Model.UnpackedFloat FloatBits

section
variable {spec : Format}

theorem unpack_zero_iff (b : BitVec spec.numBits) :
    (∃ s, UnpackedFloat.unpack spec b = .zero s) ↔ unpackExponent b = 0#_ ∧ unpackMantissa b = 0#_ := by
  have : (0#spec.exponentBits) ≠ -1#_ := by
    have := spec.he
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at this
    have h4 : 4 ≤ 2 ^ spec.exponentBits := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) spec.he
    simp at this; omega
  unfold UnpackedFloat.unpack
  simp only
  by_cases he : unpackExponent b = -1#_
  · by_cases hm : unpackMantissa b = 0#_ <;> simp [he, hm, Ne.symm this]
  · by_cases hz : unpackExponent b = 0#_
    · by_cases hm : unpackMantissa b = 0#_ <;> simp [hz, hm, this]
    · simp [he, hz]

theorem unpack_nan (b : BitVec spec.numBits) (he : unpackExponent b = -1#_) (hm : unpackMantissa b ≠ 0#_) :
    UnpackedFloat.unpack spec b = .notANumber := by
  unfold UnpackedFloat.unpack; simp [he, hm]

end

section
open Float.Model (Format)

theorem exp64 (b : UInt64) :
    (unpackExponent (spec := Format.binary64) b.toBitVec).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
  show (b.toBitVec.extractLsb' 52 11).toNat = _
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem mant64 (b : UInt64) :
    (unpackMantissa (spec := Format.binary64) b.toBitVec).toNat = b.toNat % 2 ^ 52 := by
  show (b.toBitVec.extractLsb' 0 52).toNat = _
  simp [BitVec.extractLsb'_toNat]

def isNan64 (b : UInt64) : Prop := b.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 ∧ b.toNat % 2 ^ 52 ≠ 0
def isZero64 (b : UInt64) : Prop := b = 0 ∨ b = 0x8000000000000000

theorem expOnes64 (b : UInt64) : unpackExponent (spec := Format.binary64) b.toBitVec = -1#_ ↔
    b.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 := by
  rw [← exp64, BitVec.toNat_eq]; rfl

theorem mantZero64 (b : UInt64) : unpackMantissa (spec := Format.binary64) b.toBitVec = 0#_ ↔ b.toNat % 2 ^ 52 = 0 := by
  rw [← mant64, BitVec.toNat_eq]; rfl

theorem expZero64 (b : UInt64) : unpackExponent (spec := Format.binary64) b.toBitVec = 0#_ ↔
    b.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by
  rw [← exp64, BitVec.toNat_eq]; rfl

/-- `ofBits` guarda os bits, exceto que todo `NaN` vira o canônico. -/
theorem bits_ofBits64 (b : UInt64) [Decidable (isNan64 b)] :
    (Float.ofBits b).toBits = if isNan64 b then 0x7FF8000000000000 else b := by
  show UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 (UnpackedFloat.unpack Format.binary64 b.toBitVec)) = _
  split
  · rename_i h
    rw [unpack_nan _ ((expOnes64 b).mpr h.1) (fun e => h.2 ((mantZero64 b).mp e))]
    decide
  · rename_i h
    rw [pack_unpack (spec := Format.binary64) b.toBitVec
      ⟨fun he hm => absurd ⟨(expOnes64 b).mp he, fun e => hm ((mantZero64 b).mpr e)⟩ h⟩]

end
end Tabulean.FloatKey

namespace Tabulean.Float64Key
open Float.Model Float.Model.UnpackedFloat FloatKey

theorem toNat_mag (b : UInt64) : (b &&& 0x7FFFFFFFFFFFFFFF).toNat = b.toNat % 2 ^ 63 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 63

theorem unpack_ofBits {b : UInt64} (h : ¬ isNan64 b) :
    (Float.ofBits b).toModel.unpack = UnpackedFloat.unpack Format.binary64 b.toBitVec := by
  classical
  have := bits_ofBits64 b
  rw [ite_eq_right h] at this
  show UnpackedFloat.unpack Format.binary64 (Float.ofBits b).toBits.toBitVec = _
  rw [this]

end Tabulean.Float64Key
