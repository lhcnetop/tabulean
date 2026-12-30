import Tabulean.Proof.FloatUnpack

/-! # `-x` nos bits

O modelo de `Float.neg` abre o valor, troca o sinal e o remonta; `ofBits_flip` diz que o resultado é o do bit de sinal trocado. -/

namespace Tabulean.FloatNeg
open Float.Model Float.Model.UnpackedFloat FloatBits FloatKey

/-- Vale também para `NaN`, que vira o canônico. -/
theorem unpack_ofBits_all (b : UInt64) : (Float.ofBits b).toModel.unpack = UnpackedFloat.unpack Format.binary64 b.toBitVec := by
  by_cases h : isNan64 b
  · rw [unpack_nan _ ((expOnes64 b).mpr h.1) (fun e => h.2 ((mantZero64 b).mp e))]
    have : (Float.ofBits b).toBits = 0x7FF8000000000000 := by
      classical
      rw [bits_ofBits64 b, ite_eq_left h]
    show UnpackedFloat.unpack Format.binary64 (Float.ofBits b).toBits.toBitVec = _
    rw [this]; exact unpack_nan _ (by decide) (by decide)
  · exact Float64Key.unpack_ofBits h

/-- Trocar o sinal é trocar um bit. -/
theorem ofBits_flip (b : UInt64) : Float.ofBits (b ^^^ 0x8000000000000000) = -Float.ofBits b := by
  have hx : (b ^^^ 0x8000000000000000).toBitVec = b.toBitVec ^^^ 0x8000000000000000#64 := rfl
  have hs : Sign.ofBitVec (unpackSign (spec := Format.binary64) (b ^^^ 0x8000000000000000).toBitVec) =
      -Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec) := by
    have h1 : ∀ x : BitVec 1, Sign.ofBitVec (x ^^^ 1#1) = -Sign.ofBitVec x := by decide
    rw [← h1, hx]
    exact congrArg Sign.ofBitVec (BitVec.extractLsb'_xor (x := b.toBitVec) (y := 0x8000000000000000#64) (start := 63) (len := 1))
  have he : unpackExponent (spec := Format.binary64) (b ^^^ 0x8000000000000000).toBitVec = unpackExponent (spec := Format.binary64) b.toBitVec := by
    rw [hx]
    refine (BitVec.extractLsb'_xor (x := b.toBitVec) (y := 0x8000000000000000#64) (start := 52) (len := 11)).trans ?_
    exact BitVec.xor_zero
  have hm : unpackMantissa (spec := Format.binary64) (b ^^^ 0x8000000000000000).toBitVec = unpackMantissa (spec := Format.binary64) b.toBitVec := by
    rw [hx]
    refine (BitVec.extractLsb'_xor (x := b.toBitVec) (y := 0x8000000000000000#64) (start := 0) (len := 52)).trans ?_
    exact BitVec.xor_zero
  have hu : UnpackedFloat.unpack Format.binary64 (b ^^^ 0x8000000000000000).toBitVec = (UnpackedFloat.unpack Format.binary64 b.toBitVec).neg := by
    unfold UnpackedFloat.unpack
    simp only [hs, he, hm]
    split <;> (try split) <;> (try split) <;> rfl
  show Float.ofModel (Float.Model.pack (UnpackedFloat.unpack Format.binary64 (b ^^^ 0x8000000000000000).toBitVec)) =
    Float.ofModel (Float.Model.pack (Float.ofBits b).toModel.unpack.neg)
  rw [unpack_ofBits_all, hu]
end Tabulean.FloatNeg
