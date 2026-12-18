import Tabulean.Proof.FloatBits
import Tabulean.Compute.Sort

/-! # Chaves de `Float` decidem a igualdade da API

`DType.floatEq` (`NaN == NaN`, `-0.0 == 0.0`) é definida pelo `==` de IEEE; os kernels comparam
chaves `UInt64` calculadas dos bits (`keyF64`, `keyF32`). Aqui se prova que as duas igualdades
coincidem, no modelo lógico de `Float` do Lean. -/

namespace Tabulean.FloatKey
open Float.Model Float.Model.UnpackedFloat FloatBits

theorem compare_eq_iff (a b : UnpackedFloat) :
    a.compare b = some .eq ↔ a ≠ .notANumber ∧ (a = b ∨ ((∃ s, a = .zero s) ∧ ∃ t, b = .zero t)) := by
  cases a with
  | notANumber => simp [UnpackedFloat.compare]
  | infinity s =>
    cases b with
    | infinity t => cases s <;> cases t <;> simp [UnpackedFloat.compare] <;> decide
    | _ => cases s <;> simp [UnpackedFloat.compare]
  | zero s =>
    cases b with
    | infinity t => cases t <;> simp [UnpackedFloat.compare]
    | finite t _ _ _ => cases t <;> simp [UnpackedFloat.compare]
    | _ => simp [UnpackedFloat.compare]
  | finite s m e h =>
    cases b with
    | infinity t => cases s <;> cases t <;> simp [UnpackedFloat.compare]
    | notANumber => cases s <;> simp [UnpackedFloat.compare]
    | zero t => cases s <;> simp [UnpackedFloat.compare]
    | finite t m' e' h' =>
      cases s <;> cases t <;> simp [UnpackedFloat.compare, Ordering.then_eq_eq, Ordering.swap_eq_eq] <;>
        exact And.comm

/-- Igualdade da API em termos da forma desempacotada. -/
theorem eqv_iff (a b : UnpackedFloat) :
    ((a.isNaN && b.isNaN) || a.beq b) = true ↔ a = b ∨ ((∃ s, a = .zero s) ∧ ∃ t, b = .zero t) := by
  have hb : a.beq b = true ↔ a.compare b = some .eq := by simp [UnpackedFloat.beq]
  rw [Bool.or_eq_true, hb, compare_eq_iff, Bool.and_eq_true]
  cases a <;> cases b <;> simp [UnpackedFloat.isNaN]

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

/-! ## Float -/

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

theorem zero_iff64 (x : Float) : (∃ s, x.toModel.unpack = .zero s) ↔ isZero64 x.toBits := by
  show (∃ s, UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec = .zero s) ↔ _
  rw [unpack_zero_iff, expZero64, mantZero64]
  unfold isZero64
  have := x.toBits.toNat_lt
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  have e0 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  have e1 : (0 : UInt64).toNat = 0 := rfl
  rw [e0, e1]
  omega

theorem unpack_inj64 (x y : Float) : x.toModel.unpack = y.toModel.unpack ↔ x.toBits = y.toBits := by
  constructor
  · intro h
    have := congrArg (UnpackedFloat.pack Format.binary64) h
    have hx := pack_unpack (spec := Format.binary64) x.toBits.toBitVec x.toModel.valid
    have hy := pack_unpack (spec := Format.binary64) y.toBits.toBitVec y.toModel.valid
    exact UInt64.toBitVec_inj.mp (hx.symm.trans (this.trans hy))
  · intro h
    show UnpackedFloat.unpack Format.binary64 x.toBits.toBitVec = UnpackedFloat.unpack Format.binary64 y.toBits.toBitVec
    rw [h]

/-- A igualdade da API, em bits: os mesmos bits, ou dois zeros. -/
theorem floatEq_iff64 (x y : Float) :
    DType.floatEq x y = true ↔ x.toBits = y.toBits ∨ (isZero64 x.toBits ∧ isZero64 y.toBits) := by
  rw [← unpack_inj64, ← zero_iff64, ← zero_iff64]
  exact eqv_iff _ _

/-- A chave do kernel, a partir dos bits. -/
def bkey64 (b : UInt64) : UInt64 :=
  let b := if b == 0x8000000000000000 then 0 else if b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else b
  if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000

theorem nanTest64 (b : UInt64) : b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 ↔ isNan64 b := by
  show UInt64.lt _ _ ↔ _
  have h1 : (b &&& 0x7FFFFFFFFFFFFFFF).toNat = b.toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 63
  have h2 : (0x7FF0000000000000 : UInt64).toNat = (2 ^ 11 - 1) * 2 ^ 52 := rfl
  have : UInt64.lt 0x7FF0000000000000 (b &&& 0x7FFFFFFFFFFFFFFF) ↔ (0x7FF0000000000000 : UInt64).toNat < (b &&& 0x7FFFFFFFFFFFFFFF).toNat := UInt64.lt_iff_toNat_lt
  rw [this, h1, h2]
  unfold isNan64
  omega

theorem flip_inj64 (a b : UInt64)
    (h : (if a >>> 63 == 1 then ~~~a else a ||| 0x8000000000000000) = (if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000)) :
    a = b := by
  have T : ∀ a : UInt64, (if a >>> 63 == 1 then ~~~a else a ||| 0x8000000000000000).toNat =
      if 2 ^ 63 ≤ a.toNat then 2 ^ 64 - 1 - a.toNat else a.toNat + 2 ^ 63 := by
    intro a
    have hl := a.toNat_lt
    have hs : (a >>> 63 == 1) = true ↔ 2 ^ 63 ≤ a.toNat := by
      rw [beq_iff_eq, ← UInt64.toNat_inj]
      have : (a >>> 63).toNat = a.toNat / 2 ^ 63 := by
        rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
      rw [this]
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    by_cases hc : 2 ^ 63 ≤ a.toNat
    · rw [ite_eq_left (hs.mpr hc), ite_eq_left hc, UInt64.toNat_not]
    · rw [ite_eq_right (fun h => hc (hs.mp h)), ite_eq_right hc, UInt64.toNat_or]
      show a.toNat ||| 2 ^ 63 = _
      have := Nat.two_pow_add_eq_or_of_lt (show a.toNat < 2 ^ 63 by omega) 1
      rw [Nat.mul_one] at this
      rw [Nat.or_comm, ← this, Nat.add_comm]
  have := congrArg UInt64.toNat h
  rw [T, T] at this
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  apply UInt64.toNat_inj.mp
  split at this <;> split at this <;> omega

/-- **A chave do kernel decide a igualdade da API.** -/
theorem bkey_eq_iff64 (a b : UInt64) :
    bkey64 a = bkey64 b ↔ DType.floatEq (Float.ofBits a) (Float.ofBits b) = true := by
  classical
  rw [floatEq_iff64, bits_ofBits64, bits_ofBits64]
  have N0 : ¬ isNan64 0x8000000000000000 := by unfold isNan64; decide
  have Nn : (0x7FF8000000000000 : UInt64) ≠ 0x8000000000000000 := by decide
  have Z : ∀ a : UInt64, (if a == 0x8000000000000000 then 0 else if a &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else a) =
      (if isZero64 (if isNan64 a then 0x7FF8000000000000 else a) then 0 else if isNan64 a then 0x7FF8000000000000 else a) := by
    intro a
    simp only [nanTest64, beq_iff_eq]
    by_cases h : a = 0x8000000000000000
    · subst h; simp [N0, isZero64]
    · by_cases hn : isNan64 a
      · have : ¬ isZero64 0x7FF8000000000000 := by unfold isZero64; decide
        simp [h, hn, this]
      · simp only [h, hn, ite_false, isZero64, or_false]
        split
        · rename_i e; exact e
        · rfl
  have F : bkey64 a = bkey64 b ↔
      (if a == 0x8000000000000000 then 0 else if a &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else a) =
      (if b == 0x8000000000000000 then 0 else if b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else b) :=
    ⟨flip_inj64 _ _, fun h => by unfold bkey64; simp only [h]⟩
  rw [F, Z, Z]
  generalize (if isNan64 a then 0x7FF8000000000000 else a) = x
  generalize (if isNan64 b then 0x7FF8000000000000 else b) = y
  by_cases hx : isZero64 x <;> by_cases hy : isZero64 y <;> simp only [hx, hy, ite_true, ite_false, and_true,
    and_false, or_false, or_true]
  · constructor
    · intro h; exact absurd (Or.inl h.symm) hy
    · intro h; subst h; exact absurd hx hy
  · constructor
    · intro h; exact absurd (Or.inl h) hx
    · intro h; subst h; exact absurd hy hx

end

/-! ## Float32 -/

section
open Float.Model (Format)

theorem exp32 (b : UInt32) :
    (unpackExponent (spec := Format.binary32) b.toBitVec).toNat = b.toNat / 2 ^ 23 % 2 ^ 8 := by
  show (b.toBitVec.extractLsb' 23 8).toNat = _
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem mant32 (b : UInt32) :
    (unpackMantissa (spec := Format.binary32) b.toBitVec).toNat = b.toNat % 2 ^ 23 := by
  show (b.toBitVec.extractLsb' 0 23).toNat = _
  simp [BitVec.extractLsb'_toNat]

def isNan32 (b : UInt32) : Prop := b.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 ∧ b.toNat % 2 ^ 23 ≠ 0
def isZero32 (b : UInt32) : Prop := b = 0 ∨ b = 0x80000000

theorem expOnes32 (b : UInt32) : unpackExponent (spec := Format.binary32) b.toBitVec = -1#_ ↔
    b.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 := by
  rw [← exp32, BitVec.toNat_eq]; rfl

theorem mantZero32 (b : UInt32) : unpackMantissa (spec := Format.binary32) b.toBitVec = 0#_ ↔ b.toNat % 2 ^ 23 = 0 := by
  rw [← mant32, BitVec.toNat_eq]; rfl

theorem expZero32 (b : UInt32) : unpackExponent (spec := Format.binary32) b.toBitVec = 0#_ ↔
    b.toNat / 2 ^ 23 % 2 ^ 8 = 0 := by
  rw [← exp32, BitVec.toNat_eq]; rfl

/-- `ofBits` guarda os bits, exceto que todo `NaN` vira o canônico. -/
theorem bits_ofBits32 (b : UInt32) [Decidable (isNan32 b)] :
    (Float32.ofBits b).toBits = if isNan32 b then 0x7FC00000 else b := by
  show UInt32.ofBitVec (UnpackedFloat.pack Format.binary32 (UnpackedFloat.unpack Format.binary32 b.toBitVec)) = _
  split
  · rename_i h
    rw [unpack_nan _ ((expOnes32 b).mpr h.1) (fun e => h.2 ((mantZero32 b).mp e))]
    decide
  · rename_i h
    rw [pack_unpack (spec := Format.binary32) b.toBitVec
      ⟨fun he hm => absurd ⟨(expOnes32 b).mp he, fun e => hm ((mantZero32 b).mpr e)⟩ h⟩]

theorem zero_iff32 (x : Float32) : (∃ s, x.toModel.unpack = .zero s) ↔ isZero32 x.toBits := by
  show (∃ s, UnpackedFloat.unpack Format.binary32 x.toBits.toBitVec = .zero s) ↔ _
  rw [unpack_zero_iff, expZero32, mantZero32]
  unfold isZero32
  have := x.toBits.toNat_lt
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj]
  have e0 : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
  have e1 : (0 : UInt32).toNat = 0 := rfl
  rw [e0, e1]
  omega

theorem unpack_inj32 (x y : Float32) : x.toModel.unpack = y.toModel.unpack ↔ x.toBits = y.toBits := by
  constructor
  · intro h
    have := congrArg (UnpackedFloat.pack Format.binary32) h
    have hx := pack_unpack (spec := Format.binary32) x.toBits.toBitVec x.toModel.valid
    have hy := pack_unpack (spec := Format.binary32) y.toBits.toBitVec y.toModel.valid
    exact UInt32.toBitVec_inj.mp (hx.symm.trans (this.trans hy))
  · intro h
    show UnpackedFloat.unpack Format.binary32 x.toBits.toBitVec = UnpackedFloat.unpack Format.binary32 y.toBits.toBitVec
    rw [h]

/-- A igualdade da API, em bits: os mesmos bits, ou dois zeros. -/
theorem floatEq_iff32 (x y : Float32) :
    DType.float32Eq x y = true ↔ x.toBits = y.toBits ∨ (isZero32 x.toBits ∧ isZero32 y.toBits) := by
  rw [← unpack_inj32, ← zero_iff32, ← zero_iff32]
  exact eqv_iff _ _

/-- A chave do kernel, a partir dos bits. -/
def bkey32 (b : UInt32) : UInt32 :=
  let b := if b == 0x80000000 then 0 else if b &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else b
  if b >>> 31 == 1 then ~~~b else b ||| 0x80000000

theorem nanTest32 (b : UInt32) : b &&& 0x7FFFFFFF > 0x7F800000 ↔ isNan32 b := by
  show UInt32.lt _ _ ↔ _
  have h1 : (b &&& 0x7FFFFFFF).toNat = b.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 31
  have h2 : (0x7F800000 : UInt32).toNat = (2 ^ 8 - 1) * 2 ^ 23 := rfl
  have : UInt32.lt 0x7F800000 (b &&& 0x7FFFFFFF) ↔ (0x7F800000 : UInt32).toNat < (b &&& 0x7FFFFFFF).toNat := UInt32.lt_iff_toNat_lt
  rw [this, h1, h2]
  unfold isNan32
  omega

theorem flip_inj32 (a b : UInt32)
    (h : (if a >>> 31 == 1 then ~~~a else a ||| 0x80000000) = (if b >>> 31 == 1 then ~~~b else b ||| 0x80000000)) :
    a = b := by
  have T : ∀ a : UInt32, (if a >>> 31 == 1 then ~~~a else a ||| 0x80000000).toNat =
      if 2 ^ 31 ≤ a.toNat then 2 ^ 32 - 1 - a.toNat else a.toNat + 2 ^ 31 := by
    intro a
    have hl := a.toNat_lt
    have hs : (a >>> 31 == 1) = true ↔ 2 ^ 31 ≤ a.toNat := by
      rw [beq_iff_eq, ← UInt32.toNat_inj]
      have : (a >>> 31).toNat = a.toNat / 2 ^ 31 := by
        rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
      rw [this]
      have : (1 : UInt32).toNat = 1 := rfl
      omega
    by_cases hc : 2 ^ 31 ≤ a.toNat
    · rw [ite_eq_left (hs.mpr hc), ite_eq_left hc, UInt32.toNat_not]
    · rw [ite_eq_right (fun h => hc (hs.mp h)), ite_eq_right hc, UInt32.toNat_or]
      show a.toNat ||| 2 ^ 31 = _
      have := Nat.two_pow_add_eq_or_of_lt (show a.toNat < 2 ^ 31 by omega) 1
      rw [Nat.mul_one] at this
      rw [Nat.or_comm, ← this, Nat.add_comm]
  have := congrArg UInt32.toNat h
  rw [T, T] at this
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  apply UInt32.toNat_inj.mp
  split at this <;> split at this <;> omega

/-- **A chave do kernel decide a igualdade da API.** -/
theorem bkey_eq_iff32 (a b : UInt32) :
    bkey32 a = bkey32 b ↔ DType.float32Eq (Float32.ofBits a) (Float32.ofBits b) = true := by
  classical
  rw [floatEq_iff32, bits_ofBits32, bits_ofBits32]
  have N0 : ¬ isNan32 0x80000000 := by unfold isNan32; decide
  have Nn : (0x7FC00000 : UInt32) ≠ 0x80000000 := by decide
  have Z : ∀ a : UInt32, (if a == 0x80000000 then 0 else if a &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else a) =
      (if isZero32 (if isNan32 a then 0x7FC00000 else a) then 0 else if isNan32 a then 0x7FC00000 else a) := by
    intro a
    simp only [nanTest32, beq_iff_eq]
    by_cases h : a = 0x80000000
    · subst h; simp [N0, isZero32]
    · by_cases hn : isNan32 a
      · have : ¬ isZero32 0x7FC00000 := by unfold isZero32; decide
        simp [h, hn, this]
      · simp only [h, hn, ite_false, isZero32, or_false]
        split
        · rename_i e; exact e
        · rfl
  have F : bkey32 a = bkey32 b ↔
      (if a == 0x80000000 then 0 else if a &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else a) =
      (if b == 0x80000000 then 0 else if b &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else b) :=
    ⟨flip_inj32 _ _, fun h => by unfold bkey32; simp only [h]⟩
  rw [F, Z, Z]
  generalize (if isNan32 a then 0x7FC00000 else a) = x
  generalize (if isNan32 b then 0x7FC00000 else b) = y
  by_cases hx : isZero32 x <;> by_cases hy : isZero32 y <;> simp only [hx, hy, ite_true, ite_false, and_true,
    and_false, or_false, or_true]
  · constructor
    · intro h; exact absurd (Or.inl h.symm) hy
    · intro h; subst h; exact absurd hx hy
  · constructor
    · intro h; exact absurd (Or.inl h) hx
    · intro h; subst h; exact absurd hy hx

end

theorem ofBits_toBits32 (x : Float32) : Float32.ofBits x.toBits = x := by
  obtain ⟨m⟩ := x
  simp only [Float32.ofBits, Float32.toBits, Float32.ofModel.injEq]
  obtain ⟨b, hv⟩ := m
  simp only [Float32.Model.ofBits, Float32.Model.pack]
  congr 1
  rw [FloatBits.pack_unpack _ hv]

end Tabulean.FloatKey

namespace Tabulean.DType

/-- Ida e volta pelo armazenamento é a identidade em todos os tipos. -/
theorem canon_id : (t : DType) → ∀ x : t.Val, t.canon x = x
  | .bool, _ | .int8, _ | .int16, _ | .int32, _ | .int64, _ | .uint8, _ | .uint16, _ | .uint32, _ | .uint64, _ | .utf8, _ | .timestamp, _ | .date, _ | .timestampMs, _ | .timestampNs, _ | .time, _ | .decimal _ _ _, _ | .decimal128 _ _ _, _ => rfl
  | .float64, x => Float.ofBits_toBits x
  | .float32, x => FloatKey.ofBits_toBits32 x

instance : LawfulBEq Timestamp where
  rfl {a} := by cases a; simp [BEq.beq, instBEqTimestamp.beq]
  eq_of_beq {a b} h := by cases a; cases b; simpa [BEq.beq, instBEqTimestamp.beq] using h

end Tabulean.DType

namespace Tabulean

/-- A igualdade da API entre dois valores, vistos como estão no buffer. -/
def Prim.beq : (p : Prim) → p.layout.Raw → p.layout.Raw → Bool
  | .bool, a, b => a == b
  | .int32, a, b => a == b
  | .int8, a, b => a == b
  | .int16, a, b => a == b
  | .uint8, a, b => a == b
  | .uint16, a, b => a == b
  | .uint32, a, b => a == b
  | .uint64, a, b => a == b
  | .int64, a, b => a == b
  | .float32, a, b => DType.float32Eq (Float32.ofBits a) (Float32.ofBits b)
  | .float64, a, b => DType.floatEq (Float.ofBits a) (Float.ofBits b)
  | .utf8, a, b => a == b
  | .int128, a, b => a == b

theorem DType.ofRaw_toRaw' (t : DType) (x : t.Val) : t.ofRaw (t.toRaw x) = x := (t.ofRaw_toRaw x).trans (t.canon_id x)

/-- Uma conversão sem perda preserva a igualdade. -/
theorem beq_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : β → α) (g : α → β) (h : ∀ x, g (f x) = x) (x y : β) :
    (f x == f y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => by rw [← h x, e, h], fun e => by rw [e]⟩

theorem DType.beq_ofRaw (t : DType) (x y : t.layout.Raw) : (t.ofRaw x == t.ofRaw y) = t.prim.beq x y := by
  cases t with
  | bool | utf8 | float32 | float64 | uint8 | uint16 | uint32 | uint64 => rfl
  | int32 => exact beq_map (α := Int32) (β := UInt32) UInt32.toInt32 Int32.toUInt32 (fun _ => rfl) x y
  | int8 => exact beq_map (α := Int8) (β := UInt8) UInt8.toInt8 Int8.toUInt8 (fun _ => rfl) x y
  | int16 => exact beq_map (α := Int16) (β := UInt16) UInt16.toInt16 Int16.toUInt16 (fun _ => rfl) x y
  | int64 => exact beq_map (α := Int64) (β := UInt64) UInt64.toInt64 Int64.toUInt64 (fun _ => rfl) x y
  | date => exact beq_map (α := Date) (β := UInt32) (fun x => ⟨x.toInt32⟩) (fun d => d.days.toUInt32) (fun _ => rfl) x y
  | timestamp => exact beq_map (α := Timestamp) (β := UInt64) (fun x => ⟨x.toInt64⟩) (fun d => d.micros.toUInt64) (fun _ => rfl) x y
  | timestampMs => exact beq_map (α := TimestampMs) (β := UInt64) (fun x => ⟨x.toInt64⟩) (fun d => d.ticks.toUInt64) (fun _ => rfl) x y
  | timestampNs => exact beq_map (α := TimestampNs) (β := UInt64) (fun x => ⟨x.toInt64⟩) (fun d => d.ticks.toUInt64) (fun _ => rfl) x y
  | time => exact beq_map (α := Time) (β := UInt64) (fun x => ⟨x.toInt64⟩) (fun d => d.nanos.toUInt64) (fun _ => rfl) x y
  | decimal p s ok => exact beq_map (α := Decimal p s ok) (β := UInt64) (fun x => ⟨x.toInt64⟩) (fun d => d.units.toUInt64) (fun _ => rfl) x y
  | decimal128 p s ok => rfl

theorem DType.beq_eq_prim (t : DType) (a b : t.Val) : (a == b) = t.prim.beq (t.toRaw a) (t.toRaw b) := by
  rw [← t.beq_ofRaw, t.ofRaw_toRaw', t.ofRaw_toRaw']

/-- Um código com volta decide a igualdade. -/
theorem Prim.backInj {α β : Type} {f : α → β} (g : β → α) (h : ∀ x, g (f x) = x) {a b : α} : f a = f b ↔ a = b :=
  ⟨fun e => by rw [← h a, e, h], fun e => by rw [e]⟩

theorem Prim.sext8 (x : UInt8) : x.toInt8.toInt64.toUInt64.toInt64.toInt8.toUInt8 = x := by simp
theorem Prim.sext16 (x : UInt16) : x.toInt16.toInt64.toUInt64.toInt64.toInt16.toUInt16 = x := by simp
theorem Prim.zext8 (x : UInt8) : x.toUInt64.toUInt8 = x := by simp
theorem Prim.zext16 (x : UInt16) : x.toUInt64.toUInt16 = x := by simp
theorem Prim.zext32 (x : UInt32) : x.toUInt64.toUInt32 = x := by simp
theorem Prim.sextInj {a b : UInt32} : a.toInt32.toInt64.toUInt64 = b.toInt32.toInt64.toUInt64 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h : a.toInt32.toInt64 = b.toInt32.toInt64 := by simpa using congrArg UInt64.toInt64 h
  have h : a.toInt32 = b.toInt32 := by
    apply Int32.toInt_inj.mp
    rw [← Int32.toInt_toInt64, ← Int32.toInt_toInt64, h]
  simpa using congrArg Int32.toUInt32 h

theorem Prim.sortKey_spec (p : Prim) (k : {n : Nat} → p.layout.Store n → Fin n → UInt64) (hk : p.sortKey = some @k)
    {n : Nat} (s : p.layout.Store n) (i j : Fin n) : (k s i == k s j) = p.beq (p.layout.load s i) (p.layout.load s j) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  cases p with
  | utf8 | int128 => cases hk
  | bool =>
    cases hk
    show DType.keyBool s i = DType.keyBool s j ↔ ((Bitmap.get s i == Bitmap.get s j) = true)
    unfold DType.keyBool
    cases Bitmap.get s i <;> cases Bitmap.get s j <;> decide
  | int32 =>
    cases hk
    show DType.keyI32 s i = DType.keyI32 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyI32
    rw [UInt64.xor_left_inj, beq_iff_eq, sextInj]
  | int8 =>
    cases hk
    show DType.keyI8 s i = DType.keyI8 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyI8
    rw [UInt64.xor_left_inj, beq_iff_eq]; exact backInj (fun c : UInt64 => c.toInt64.toInt8.toUInt8) sext8
  | int16 =>
    cases hk
    show DType.keyI16 s i = DType.keyI16 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyI16
    rw [UInt64.xor_left_inj, beq_iff_eq]; exact backInj (fun c : UInt64 => c.toInt64.toInt16.toUInt16) sext16
  | uint8 =>
    cases hk
    show DType.keyU8 s i = DType.keyU8 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyU8
    rw [beq_iff_eq]; exact backInj UInt64.toUInt8 zext8
  | uint16 =>
    cases hk
    show DType.keyU16 s i = DType.keyU16 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyU16
    rw [beq_iff_eq]; exact backInj UInt64.toUInt16 zext16
  | uint32 =>
    cases hk
    show DType.keyU32 s i = DType.keyU32 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyU32
    rw [beq_iff_eq]; exact backInj UInt64.toUInt32 zext32
  | uint64 =>
    cases hk
    show DType.keyU64 s i = DType.keyU64 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyU64
    rw [beq_iff_eq]
  | int64 =>
    cases hk
    show DType.keyI64 s i = DType.keyI64 s j ↔ ((Buf.get s i == Buf.get s j) = true)
    unfold DType.keyI64
    rw [UInt64.xor_left_inj, beq_iff_eq]
  | float64 =>
    cases hk
    exact FloatKey.bkey_eq_iff64 (Buf.get s i) (Buf.get s j)
  | float32 =>
    cases hk
    show DType.keyF32 s i = DType.keyF32 s j ↔ _
    have e : ∀ i, DType.keyF32 s i = (FloatKey.bkey32 (Buf.get s i)).toUInt64 := fun _ => rfl
    rw [e, e]
    refine Iff.trans ⟨fun h => ?_, fun h => by rw [h]⟩ (FloatKey.bkey_eq_iff32 (Buf.get s i) (Buf.get s j))
    apply UInt32.toNat_inj.mp
    simpa using congrArg UInt64.toNat h

/-- **A chave do kernel (`sortKey`) decide a igualdade da API**, para todo tipo que a tem. -/
theorem DType.sortKey_spec (t : DType) (k : {n : Nat} → t.Store n → Fin n → UInt64) (hk : t.sortKey = some @k)
    {n : Nat} (s : t.Store n) (i j : Fin n) :
    (k s i == k s j) = (t.load s i == t.load s j) := by
  rw [t.load_eq, t.load_eq, t.beq_ofRaw]; exact Prim.sortKey_spec t.prim k hk s i j

/-- `withKey` não muda o resultado: em textos é `none`, e nos outros tipos é `f` de uma chave que decide a igualdade. -/
theorem Column.withKey_spec {t : DType} {n : Nat} (c : Column t n) :
    (∀ {β : Type} (f : (Fin n → UInt64) → (Fin n → Bool) → β), c.withKey f = none) ∨
    ∃ key, (∀ i j, (key i == key j) = (t.load c.data i == t.load c.data j)) ∧
      ∀ {β : Type} (f : (Fin n → UInt64) → (Fin n → Bool) → β), c.withKey f = some (f key c.validAt) := by
  obtain ⟨d, v⟩ := c
  have go : (∀ {β : Type} (f : (Fin n → UInt64) → β), t.prim.withKey d f = none) ∨
      ∃ key, (∀ i j, (key i == key j) = t.prim.beq (t.layout.load d i) (t.layout.load d j)) ∧
        ∀ {β : Type} (f : (Fin n → UInt64) → β), t.prim.withKey d f = some (f key) := by
    have : ∀ (p : Prim) (d : p.layout.Store n), (∀ {β : Type} (f : (Fin n → UInt64) → β), p.withKey d f = none) ∨
        ∃ key, (∀ i j, (key i == key j) = p.beq (p.layout.load d i) (p.layout.load d j)) ∧
          ∀ {β : Type} (f : (Fin n → UInt64) → β), p.withKey d f = some (f key) := fun p d => by
      cases p with
      | utf8 | int128 => exact .inl fun _ => rfl
      | _ => exact .inr ⟨_, Prim.sortKey_spec _ _ rfl d, fun _ => rfl⟩
    exact this _ d
  rcases go with h | ⟨key, h1, h2⟩
  · exact .inl fun f => by
      cases v with
      | none => exact h fun key => f key fun _ => true
      | some v => exact h fun key => f key fun i => v.get i
  · refine .inr ⟨key, fun i j => by rw [h1, t.load_eq, t.load_eq, t.beq_ofRaw], fun f => ?_⟩
    cases v with
    | none => exact h2 fun key => f key fun _ => true
    | some v => exact h2 fun key => f key fun i => v.get i

end Tabulean

/-! ## Chave codificada, para todo tipo (inclusive `utf8`) -/

namespace Tabulean.DType

/-- Código de um valor, como está no buffer, cuja igualdade (estrutural) é a igualdade da API. -/
def _root_.Tabulean.Prim.enc : (p : Prim) → p.layout.Raw → UInt64 ⊕ String
  | .bool, x => .inl (if x then 1 else 0)
  | .int32, x => .inl x.toInt32.toInt64.toUInt64
  | .int8, x => .inl x.toInt8.toInt64.toUInt64
  | .int16, x => .inl x.toInt16.toInt64.toUInt64
  | .uint8, x => .inl x.toUInt64
  | .uint16, x => .inl x.toUInt64
  | .uint32, x => .inl x.toUInt64
  | .uint64, x => .inl x
  | .int64, x => .inl x
  | .float64, x => .inl (FloatKey.bkey64 x)
  | .float32, x => .inl (FloatKey.bkey32 x).toUInt64
  | .utf8, x => .inr x
  | .int128, x => .inr x.encode

/-- O hash das chaves de `enc`. Quem agrupa por hash o liga com `attribute [local instance]`. -/
@[instance_reducible] def encHash : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

theorem _root_.Tabulean.Prim.enc_spec (p : Prim) (a b : p.layout.Raw) : p.beq a b = (p.enc a == p.enc b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq (a := p.enc a)]
  cases p with
  | bool => cases a <;> cases b <;> decide
  | int32 =>
    show ((a : UInt32) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact Prim.sextInj.symm
  | int8 =>
    show ((a : UInt8) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact (Prim.backInj (fun c : UInt64 => c.toInt64.toInt8.toUInt8) Prim.sext8).symm
  | int16 =>
    show ((a : UInt16) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact (Prim.backInj (fun c : UInt64 => c.toInt64.toInt16.toUInt16) Prim.sext16).symm
  | uint8 =>
    show ((a : UInt8) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact (Prim.backInj UInt64.toUInt8 Prim.zext8).symm
  | uint16 =>
    show ((a : UInt16) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact (Prim.backInj UInt64.toUInt16 Prim.zext16).symm
  | uint32 =>
    show ((a : UInt32) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]; exact (Prim.backInj UInt64.toUInt32 Prim.zext32).symm
  | uint64 =>
    show ((a : UInt64) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]
  | int64 =>
    show ((a : UInt64) == b) = true ↔ Sum.inl _ = Sum.inl _
    rw [beq_iff_eq, Sum.inl.injEq]
  | utf8 =>
    show ((a : String) == b) = true ↔ Sum.inr _ = Sum.inr _
    rw [beq_iff_eq, Sum.inr.injEq]
  | int128 =>
    show ((a : I128) == b) = true ↔ Sum.inr _ = Sum.inr _
    rw [beq_iff_eq, Sum.inr.injEq, I128.encode_eq_iff]
  | float64 =>
    show _ ↔ Sum.inl _ = Sum.inl _
    rw [Sum.inl.injEq]; exact (FloatKey.bkey_eq_iff64 a b).symm
  | float32 =>
    show _ ↔ Sum.inl _ = Sum.inl _
    rw [Sum.inl.injEq]
    refine (FloatKey.bkey_eq_iff32 a b).symm.trans ⟨fun h => by rw [h], fun h => ?_⟩
    apply UInt32.toNat_inj.mp
    simpa using congrArg UInt64.toNat h

/-- Código de um valor cuja igualdade (estrutural) é a igualdade da API. -/
def enc (t : DType) (x : t.Val) : UInt64 ⊕ String := t.prim.enc (t.toRaw x)

theorem enc_spec (t : DType) (a b : t.Val) : (a == b) = (t.enc a == t.enc b) := by
  rw [t.beq_eq_prim]; exact t.prim.enc_spec _ _

theorem beq_self (t : DType) (a : t.Val) : (a == a) = true := by rw [enc_spec]; exact beq_self_eq_true _

theorem toRaw_ofRaw (t : DType) (h : t.prim.exact = true) (x : t.layout.Raw) : t.toRaw (t.ofRaw x) = x := by
  cases t <;> first | rfl | cases h

end Tabulean.DType
