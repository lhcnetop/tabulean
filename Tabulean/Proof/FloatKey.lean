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
  | .bool, _ | .int32, _ | .int64, _ | .utf8, _ | .timestamp, _ | .date, _ => rfl
  | .float64, x => Float.ofBits_toBits x
  | .float32, x => FloatKey.ofBits_toBits32 x

instance : LawfulBEq Timestamp where
  rfl {a} := by cases a; simp [BEq.beq, instBEqTimestamp.beq]
  eq_of_beq {a b} h := by cases a; cases b; simpa [BEq.beq, instBEqTimestamp.beq] using h

/-- **A chave do kernel (`sortKey`) decide a igualdade da API**, para todo tipo que a tem. -/
theorem sortKey_spec (t : DType) (k : {n : Nat} → t.Store n → Fin n → UInt64) (hk : t.sortKey = some @k)
    {n : Nat} (s : t.Store n) (i j : Fin n) :
    (k s i == k s j) = (t.load s i == t.load s j) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  cases t with
  | utf8 => cases hk
  | bool =>
    cases hk
    show keyBool s i = keyBool s j ↔ ((Bitmap.get s i == Bitmap.get s j) = true)
    unfold keyBool
    cases Bitmap.get s i <;> cases Bitmap.get s j <;> decide
  | int32 =>
    cases hk
    show keyI32 s i = keyI32 s j ↔ (((Buf.get s i).toInt32 == (Buf.get s j).toInt32) = true)
    unfold keyI32
    rw [UInt64.xor_left_inj, beq_iff_eq]
    constructor
    · intro h
      have h : ∀ a b : Int64, a.toUInt64 = b.toUInt64 → a = b := fun a b h => by simpa using congrArg UInt64.toInt64 h
      have h := h _ _ ‹_›
      apply Int32.toInt_inj.mp
      rw [← Int32.toInt_toInt64, ← Int32.toInt_toInt64, h]
    · intro h; rw [h]
  | date =>
    cases hk
    show keyI32 s i = keyI32 s j ↔ (((⟨(Buf.get s i).toInt32⟩ : Date) == ⟨(Buf.get s j).toInt32⟩) = true)
    unfold keyI32
    rw [UInt64.xor_left_inj, beq_iff_eq, Date.mk.injEq]
    constructor
    · intro h
      have h : ∀ a b : Int64, a.toUInt64 = b.toUInt64 → a = b := fun a b h => by simpa using congrArg UInt64.toInt64 h
      have h := h _ _ ‹_›
      apply Int32.toInt_inj.mp
      rw [← Int32.toInt_toInt64, ← Int32.toInt_toInt64, h]
    · intro h; rw [h]
  | int64 =>
    cases hk
    show keyI64 s i = keyI64 s j ↔ (((Buf.get s i).toInt64 == (Buf.get s j).toInt64) = true)
    unfold keyI64
    rw [UInt64.xor_left_inj, beq_iff_eq]
    constructor
    · intro h; rw [h]
    · intro h; simpa using congrArg Int64.toUInt64 h
  | timestamp =>
    cases hk
    show keyI64 s i = keyI64 s j ↔ (((⟨(Buf.get s i).toInt64⟩ : Timestamp) == ⟨(Buf.get s j).toInt64⟩) = true)
    unfold keyI64
    rw [UInt64.xor_left_inj, beq_iff_eq]
    constructor
    · intro h; rw [h]
    · intro h; simpa using congrArg (fun t => Int64.toUInt64 (Timestamp.micros t)) h
  | float64 =>
    cases hk
    exact FloatKey.bkey_eq_iff64 (Buf.get s i) (Buf.get s j)
  | float32 =>
    cases hk
    show keyF32 s i = keyF32 s j ↔ _
    have e : ∀ i, keyF32 s i = (FloatKey.bkey32 (Buf.get s i)).toUInt64 := fun _ => rfl
    rw [e, e]
    refine Iff.trans ⟨fun h => ?_, fun h => by rw [h]⟩ (FloatKey.bkey_eq_iff32 (Buf.get s i) (Buf.get s j))
    apply UInt32.toNat_inj.mp
    simpa using congrArg UInt64.toNat h

end Tabulean.DType

/-! ## Chave codificada, para todo tipo (inclusive `utf8`) -/

namespace Tabulean.DType

/-- Código de um valor cuja igualdade (estrutural) é a igualdade da API. -/
def enc : (t : DType) → t.Val → UInt64 ⊕ String
  | .bool, x => .inl (if x then 1 else 0)
  | .int32, x => .inl x.toInt64.toUInt64
  | .int64, x => .inl x.toUInt64
  | .float64, x => .inl (FloatKey.bkey64 x.toBits)
  | .float32, x => .inl (FloatKey.bkey32 x.toBits).toUInt64
  | .timestamp, x => .inl x.micros.toUInt64
  | .date, x => .inl x.days.toInt64.toUInt64
  | .utf8, x => .inr x

/-- O hash das chaves de `enc`. Quem agrupa por hash o liga com `attribute [local instance]`. -/
@[instance_reducible] def encHash : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

theorem enc_spec (t : DType) (a b : t.Val) : (a == b) = (t.enc a == t.enc b) := by
  have U : ∀ a b : Int64, a.toUInt64 = b.toUInt64 → a = b := fun a b h => by
    simpa using congrArg UInt64.toInt64 h
  rw [Bool.eq_iff_iff, beq_iff_eq (a := t.enc a)]
  cases t with
  | bool => cases a <;> cases b <;> decide
  | int32 =>
    show ((a : Int32) == b) = true ↔ Sum.inl (Int32.toInt64 a).toUInt64 = Sum.inl (Int32.toInt64 b).toUInt64
    rw [beq_iff_eq]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have h := U _ _ (Sum.inl.inj h)
    apply Int32.toInt_inj.mp
    rw [← Int32.toInt_toInt64, ← Int32.toInt_toInt64, h]
  | date =>
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    show ((⟨a⟩ : Date) == ⟨b⟩) = true ↔ Sum.inl (Int32.toInt64 a).toUInt64 = Sum.inl (Int32.toInt64 b).toUInt64
    rw [beq_iff_eq, Date.mk.injEq]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have h := U _ _ (Sum.inl.inj h)
    apply Int32.toInt_inj.mp
    rw [← Int32.toInt_toInt64, ← Int32.toInt_toInt64, h]
  | int64 =>
    show ((a : Int64) == b) = true ↔ Sum.inl (Int64.toUInt64 a) = Sum.inl (Int64.toUInt64 b)
    rw [beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => U _ _ (Sum.inl.inj h)⟩
  | timestamp =>
    show ((a : Timestamp) == b) = true ↔ Sum.inl (Timestamp.micros a).toUInt64 = Sum.inl (Timestamp.micros b).toUInt64
    rw [beq_iff_eq]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have h := U _ _ (Sum.inl.inj h)
    cases a; cases b; exact congrArg Timestamp.mk h
  | utf8 =>
    show ((a : String) == b) = true ↔ Sum.inr a = Sum.inr b
    rw [beq_iff_eq]
    exact ⟨fun h => by rw [h], fun h => Sum.inr.inj h⟩
  | float64 =>
    show DType.floatEq a b = true ↔ Sum.inl (FloatKey.bkey64 (Float.toBits a)) = Sum.inl (FloatKey.bkey64 (Float.toBits b))
    have := FloatKey.bkey_eq_iff64 (Float.toBits a) (Float.toBits b)
    rw [Float.ofBits_toBits, Float.ofBits_toBits] at this
    exact this.symm.trans ⟨fun h => by rw [h], fun h => Sum.inl.inj h⟩
  | float32 =>
    show DType.float32Eq a b = true ↔
      Sum.inl (FloatKey.bkey32 (Float32.toBits a)).toUInt64 = Sum.inl (FloatKey.bkey32 (Float32.toBits b)).toUInt64
    have := FloatKey.bkey_eq_iff32 (Float32.toBits a) (Float32.toBits b)
    rw [FloatKey.ofBits_toBits32, FloatKey.ofBits_toBits32] at this
    refine this.symm.trans ⟨fun h => by rw [h], fun h => ?_⟩
    apply UInt32.toNat_inj.mp
    simpa using congrArg UInt64.toNat (Sum.inl.inj h)

end Tabulean.DType
