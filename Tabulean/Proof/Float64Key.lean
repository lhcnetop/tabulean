import Tabulean.Proof.FloatOrder

/-! # `abs` e `clip` de `Float` pelos bits

Ler um `Float` guardado e gravar o resultado custa duas chamadas de função por linha (`Float.ofBits` e
`Float.toBits`). Aqui as duas contas são feitas nos próprios bits:

* `absB`: apaga o bit do sinal (`ofBits_absB`);
* `clipB`: compara `okey`, um `UInt64` que cresce com o valor, como em `Proof/Float32Key.lean` (`ofBits_clipB`).

Todo `NaN` sai com os bits do canônico, como em `Float.toBits`. -/

namespace Tabulean.Float64Key
open Float.Model Float.Model.UnpackedFloat FloatKey FloatLt

/-- Chave que cresce com o valor; `nan` é a chave de todo `NaN`. -/
@[inline] def okey (nan : UInt64) (b : UInt64) : UInt64 :=
  let m := b &&& 0x7FFFFFFFFFFFFFFF
  if m > 0x7FF0000000000000 then nan else if b < 0x8000000000000000 then 0x8000000000000000 + m else 0x8000000000000000 - m

/-- O valor com sinal que a chave guarda. -/
def rank (b : UInt64) : Int := if b.toNat < 2 ^ 63 then b.toNat else 2 ^ 63 - b.toNat

theorem toNat_mag (b : UInt64) : (b &&& 0x7FFFFFFFFFFFFFFF).toNat = b.toNat % 2 ^ 63 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 63

theorem okey_nan {b : UInt64} (nan : UInt64) (h : isNan64 b) : okey nan b = nan := by
  simp only [okey, (nanTest64 b).mpr h, ite_true]

theorem okey_toNat {b : UInt64} (nan : UInt64) (h : ¬ isNan64 b) : ((okey nan b).toNat : Int) = 2 ^ 63 + rank b := by
  have hm := toNat_mag b
  have hl := b.toNat_lt
  have hle : b.toNat % 2 ^ 63 ≤ 0x7FF0000000000000 := by
    have := mt (nanTest64 b).mp h
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp this)
    rwa [hm] at this
  have e : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  simp only [okey, mt (nanTest64 b).mp h, ite_false]
  unfold rank
  by_cases hb : b.toNat < 2 ^ 63
  · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hb), ite_eq_left hb, UInt64.toNat_add, e, hm]
    have : (2 ^ 63 + b.toNat % 2 ^ 63) % 2 ^ 64 = 2 ^ 63 + b.toNat := by omega
    rw [this]; omega
  · rw [ite_eq_right (fun k => hb (UInt64.lt_iff_toNat_lt.mp k)), ite_eq_right hb,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hm, e]; omega)), e, hm]
    omega

theorem rank_le {b : UInt64} (h : ¬ isNan64 b) : -0x7FF0000000000000 ≤ rank b ∧ rank b ≤ 0x7FF0000000000000 := by
  have hl := b.toNat_lt
  unfold isNan64 at h; unfold rank; split <;> omega

/-- A chave do modelo, pelos campos dos bits. -/
theorem tkey_bits (b : UInt64) (h : ¬ isNan64 b) : ∃ c e m : Int, tkey (UnpackedFloat.unpack Format.binary64 b.toBitVec) = (c, e, m) ∧
    ∃ E M : Nat, E = b.toNat / 2 ^ 52 % 2 ^ 11 ∧ M = b.toNat % 2 ^ 52 ∧ ∃ s : Int, (s = if b.toNat < 2 ^ 63 then 1 else -1) ∧
    ((E = 2047 ∧ M = 0 ∧ c = 2 * s ∧ e = 0 ∧ m = 0) ∨ (E = 0 ∧ M = 0 ∧ c = 0 ∧ e = 0 ∧ m = 0) ∨
    (E = 0 ∧ M ≠ 0 ∧ c = s ∧ e = s * (-1074) ∧ m = s * M) ∨
    (E ≠ 0 ∧ E < 2047 ∧ c = s ∧ e = s * ((E : Int) - 1075) ∧ m = s * (2 ^ 52 + M))) := by
  have hs : Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec) = if b.toNat < 2 ^ 63 then .positive else .negative := by
    have hl := b.toNat_lt
    have e : (unpackSign (spec := Format.binary64) b.toBitVec).toNat = b.toNat / 2 ^ 63 := by
      show (b.toBitVec.extractLsb' 63 1).toNat = _
      simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    by_cases hb : b.toNat < 2 ^ 63
    · have : unpackSign (spec := Format.binary64) b.toBitVec = 0#1 := BitVec.eq_of_toNat_eq (by rw [e]; show _ = 0; omega)
      rw [this, ite_eq_left hb]; rfl
    · have : unpackSign (spec := Format.binary64) b.toBitVec = 1#1 := BitVec.eq_of_toNat_eq (by rw [e]; show _ = 1; omega)
      rw [this, ite_eq_right hb]; rfl
  have hE := exp64 b
  have hM := mant64 b
  have hbias : ((Format.binary64.exponentBias : Int) + (Format.binary64.mantissaBitsWithoutImplicit : Int)) = 1075 := by decide
  have unf : UnpackedFloat.unpack Format.binary64 b.toBitVec = UnpackedFloat.unpack Format.binary64 b.toBitVec := rfl
  conv at unf => rhs; unfold UnpackedFloat.unpack
  simp only [hs] at unf
  by_cases h1 : unpackExponent (spec := Format.binary64) b.toBitVec = -1#_
  · have hE1 := (expOnes64 b).mp h1
    have hm : unpackMantissa (spec := Format.binary64) b.toBitVec = 0#_ := by
      rw [mantZero64]; exact Decidable.byContradiction fun k => h ⟨hE1, k⟩
    rw [ite_eq_left h1, ite_eq_left hm] at unf
    refine ⟨_, 0, 0, ?_, _, _, rfl, rfl, _, rfl, .inl ⟨hE1, (mantZero64 b).mp hm, rfl, rfl, rfl⟩⟩
    rw [unf]; split <;> rfl
  · have hE1 := mt (expOnes64 b).mpr h1
    rw [ite_eq_right h1] at unf
    by_cases h0 : unpackExponent (spec := Format.binary64) b.toBitVec = 0#_
    · have hE0 := (expZero64 b).mp h0
      rw [ite_eq_left h0] at unf
      by_cases hm : unpackMantissa (spec := Format.binary64) b.toBitVec = 0#_
      · rw [dite_eq_left hm] at unf
        refine ⟨0, 0, 0, ?_, _, _, rfl, rfl, _, rfl, .inr (.inl ⟨hE0, (mantZero64 b).mp hm, rfl, rfl, rfl⟩)⟩
        rw [unf]; rfl
      · rw [dite_eq_right hm] at unf
        refine ⟨_, _, _, ?_, _, _, rfl, rfl, _, rfl, .inr (.inr (.inl ⟨hE0, mt (mantZero64 b).mpr hm, rfl, rfl, rfl⟩))⟩
        rw [unf]
        split <;> simp [tkey, key, UnpackedFloat.isNaN, hM, hE, hE0] <;> decide
    · have hj : (1#1 ++ unpackMantissa (spec := Format.binary64) b.toBitVec).toNat = 2 ^ 52 + b.toNat % 2 ^ 52 := by
        rw [BitVec.toNat_append, hM]
        show 1 <<< 52 ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; rfl
      rw [ite_eq_right h0] at unf
      refine ⟨_, _, _, ?_, _, _, rfl, rfl, _, rfl, .inr (.inr (.inr ⟨mt (expZero64 b).mpr h0, by omega, rfl, rfl, rfl⟩))⟩
      rw [unf]
      split <;> simp only [tkey, key, UnpackedFloat.isNaN, hj, hE, hbias] <;> simp <;> omega

theorem unpack_ofBits {b : UInt64} (h : ¬ isNan64 b) :
    (Float.ofBits b).toModel.unpack = UnpackedFloat.unpack Format.binary64 b.toBitVec := by
  classical
  have := bits_ofBits64 b
  rw [ite_eq_right h] at this
  show UnpackedFloat.unpack Format.binary64 (Float.ofBits b).toBits.toBitVec = _
  rw [this]

theorem isNaN_ofBits (b : UInt64) : (Float.ofBits b).isNaN = true ↔ isNan64 b := by
  classical
  constructor
  · intro h
    refine Decidable.byContradiction fun k => ?_
    have h : (Float.ofBits b).toModel.unpack.isNaN = true := h
    rw [unpack_ofBits k] at h
    obtain ⟨c, e, m, hk, _, _, _, _, s, hs, hc⟩ := tkey_bits b k
    rw [tkey, ite_eq_left h] at hk
    have := congrArg Prod.fst hk
    simp only at this
    split at hs <;> omega
  · intro h
    have := bits_ofBits64 b
    rw [ite_eq_left h] at this
    show (UnpackedFloat.unpack Format.binary64 (Float.ofBits b).toBits.toBitVec).isNaN = true
    rw [this]; decide

/-- Sem `NaN`, a ordem é a das chaves. -/
theorem lt_rank {a b : UInt64} (ha : ¬ isNan64 a) (hb : ¬ isNan64 b) :
    DType.floatLt (Float.ofBits a) (Float.ofBits b) = true ↔ rank a < rank b := by
  rw [DType.floatLt_iff, unpack_ofBits ha, unpack_ofBits hb]
  obtain ⟨c, e, m, hk, E, M, hE, hM, s, hs, h⟩ := tkey_bits a ha
  obtain ⟨c', e', m', hk', E', M', hE', hM', s', hs', h'⟩ := tkey_bits b hb
  have hla := a.toNat_lt
  have hlb := b.toNat_lt
  rw [hk, hk']
  unfold lex rank
  simp only
  have ea : a.toNat = (if a.toNat < 2 ^ 63 then 0 else 2 ^ 63) + E * 2 ^ 52 + M := by split <;> omega
  have eb : b.toNat = (if b.toNat < 2 ^ 63 then 0 else 2 ^ 63) + E' * 2 ^ 52 + M' := by split <;> omega
  have bM : M < 2 ^ 52 := by omega
  have bM' : M' < 2 ^ 52 := by omega
  by_cases a63 : a.toNat < 2 ^ 63 <;> by_cases b63 : b.toNat < 2 ^ 63 <;>
    simp only [a63, b63, ite_true, ite_false] at hs hs' ea eb ⊢ <;> subst hs <;> subst hs' <;> clear hk hk' hE hM hE' hM' <;> omega

/-- **Chave do `min`**: `NaN` no topo. -/
theorem okey_lt (a b : UInt64) :
    decide (okey 0xFFFFFFFFFFFFFFFF a < okey 0xFFFFFFFFFFFFFFFF b) = DType.floatLt (Float.ofBits a) (Float.ofBits b) := by
  classical
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  by_cases ha : isNan64 a
  · rw [okey_nan _ ha]
    constructor
    · intro h
      have h := UInt64.lt_iff_toNat_lt.mp h
      have := (okey 0xFFFFFFFFFFFFFFFF b).toNat_lt
      have e : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
      omega
    · intro h
      have := DType.floatLt_nan h
      rw [(isNaN_ofBits a).mpr ha] at this; cases this
  · by_cases hb : isNan64 b
    · have ka := okey_toNat 0xFFFFFFFFFFFFFFFF ha
      have ra := rank_le ha
      rw [okey_nan _ hb, UInt64.lt_iff_toNat_lt, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl]
      have := DType.floatLt_nan_right (a := Float.ofBits a) (b := Float.ofBits b)
        (by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha) ((isNaN_ofBits b).mpr hb)
      rw [this]; constructor
      · intro _; rfl
      · intro _; omega
    · rw [lt_rank ha hb, UInt64.lt_iff_toNat_lt]
      have ka := okey_toNat 0xFFFFFFFFFFFFFFFF ha
      have kb := okey_toNat 0xFFFFFFFFFFFFFFFF hb
      omega

/-! ## `abs` -/

/-- `Float.abs` nos bits. -/
@[inline] def absB (b : UInt64) : UInt64 :=
  let m := b &&& 0x7FFFFFFFFFFFFFFF
  if m > 0x7FF0000000000000 then 0x7FF8000000000000 else m

theorem unpack_abs (b : UInt64) : UnpackedFloat.unpack Format.binary64 (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec =
    (UnpackedFloat.unpack Format.binary64 b.toBitVec).abs := by
  have hm := toNat_mag b
  have e : unpackExponent (spec := Format.binary64) (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec = unpackExponent (spec := Format.binary64) b.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [exp64, exp64, hm]; omega)
  have m : unpackMantissa (spec := Format.binary64) (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec = unpackMantissa (spec := Format.binary64) b.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [mant64, mant64, hm]; omega)
  have s : unpackSign (spec := Format.binary64) (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    show ((b &&& 0x7FFFFFFFFFFFFFFF).toBitVec.extractLsb' 63 1).toNat = 0
    have : (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec.toNat = b.toNat % 2 ^ 63 := hm
    rw [BitVec.extractLsb'_toNat, this, Nat.shiftRight_eq_div_pow]; omega
  unfold UnpackedFloat.unpack
  simp only [e, m, s]
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

/-- **`absB` é `Float.abs`.** -/
theorem ofBits_absB (b : UInt64) : Float.ofBits (absB b) = (Float.ofBits b).abs := by
  classical
  by_cases h : isNan64 b
  · have hb : Float.ofBits b = Float.ofBits 0x7FF8000000000000 := by
      have := bits_ofBits64 b
      rw [ite_eq_left h] at this
      rw [← this, Float.ofBits_toBits]
    simp only [absB, (nanTest64 b).mpr h, ite_true, hb]
    exact DType.float_nan_eq (by decide +kernel) (by decide +kernel)
  · simp only [absB, mt (nanTest64 b).mp h, ite_false]
    show Float.ofModel (Float.Model.pack (UnpackedFloat.unpack Format.binary64 (b &&& 0x7FFFFFFFFFFFFFFF).toBitVec)) =
      Float.ofModel (Float.Model.pack (Float.ofBits b).toModel.unpack.abs)
    rw [unpack_ofBits h, unpack_abs]

/-! ## `clip` -/

/-- A chave do limite de baixo: `0`, menor que todas, se ele é `NaN` (não limita nada). -/
def loKey (lo : Float) : UInt64 := if lo.isNaN then 0 else okey 0xFFFFFFFFFFFFFFFF lo.toBits

/-- `clip` nos bits; `kl` e `kh` são as chaves dos limites. -/
@[inline] def clipB (lo hi kl kh b : UInt64) : UInt64 :=
  let m := b &&& 0x7FFFFFFFFFFFFFFF
  if m > 0x7FF0000000000000 then 0x7FF8000000000000
  else
    let k := if b < 0x8000000000000000 then 0x8000000000000000 + m else 0x8000000000000000 - m
    if k < kl then lo else if kh < k then hi else b

/-- **`clipB` é o `clip` da API**, com qualquer limite. -/
theorem ofBits_clipB (lo hi : Float) (b : UInt64) :
    Float.ofBits (clipB lo.toBits hi.toBits (loKey lo) (okey 0xFFFFFFFFFFFFFFFF hi.toBits) b) =
      if DType.floatLt (Float.ofBits b) lo && !lo.isNaN then lo
      else if DType.floatLt hi (Float.ofBits b) && !(Float.ofBits b).isNaN then hi else Float.ofBits b := by
  classical
  by_cases h : isNan64 b
  · have hn := (isNaN_ofBits b).mpr h
    have h1 : DType.floatLt (Float.ofBits b) lo = false := by
      rw [Bool.eq_false_iff]; intro k; rw [DType.floatLt_nan k] at hn; cases hn
    simp only [clipB, (nanTest64 b).mpr h, ite_true, h1, hn, Bool.false_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact DType.float_nan_eq (by decide +kernel) hn
  · have hn : (Float.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp h
    have k : (if b < 0x8000000000000000 then 0x8000000000000000 + (b &&& 0x7FFFFFFFFFFFFFFF) else 0x8000000000000000 - (b &&& 0x7FFFFFFFFFFFFFFF)) =
        okey 0xFFFFFFFFFFFFFFFF b := by simp only [okey, mt (nanTest64 b).mp h, ite_false]
    have h1 : (okey 0xFFFFFFFFFFFFFFFF b < loKey lo) ↔ (DType.floatLt (Float.ofBits b) lo && !lo.isNaN) = true := by
      unfold loKey
      cases e : lo.isNaN with
      | true =>
        simp only [ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, iff_false]
        intro k
        have k := UInt64.lt_iff_toNat_lt.mp k
        have e0 : (0 : UInt64).toNat = 0 := rfl
        omega
      | false =>
        have := okey_lt b lo.toBits
        rw [Float.ofBits_toBits] at this
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, ← this, decide_eq_true_eq]
    have h2 : (okey 0xFFFFFFFFFFFFFFFF hi.toBits < okey 0xFFFFFFFFFFFFFFFF b) ↔ DType.floatLt hi (Float.ofBits b) = true := by
      have := okey_lt hi.toBits b
      rw [Float.ofBits_toBits] at this
      rw [← this, decide_eq_true_eq]
    simp only [clipB, mt (nanTest64 b).mp h, ite_false, k, h1, h2, hn, Bool.not_false, Bool.and_true]
    split
    · exact Float.ofBits_toBits lo
    · split
      · exact Float.ofBits_toBits hi
      · rfl

/-! ## O melhor até aqui -/

/-- **`a` dá lugar a `b` como máximo**, nos bits: `NaN` tem a menor chave, e no empate fica o último. -/
theorem okey_max (a b : UInt64) : decide (okey 0 a ≤ okey 0 b) =
    ((Float.ofBits a).isNaN || (!DType.floatLt (Float.ofBits b) (Float.ofBits a) && !(Float.ofBits b).isNaN)) := by
  classical
  by_cases ha : isNan64 a
  · have h0 : okey 0 a ≤ okey 0 b := by rw [okey_nan _ ha, UInt64.le_iff_toNat_le]; exact Nat.zero_le _
    rw [(isNaN_ofBits a).mpr ha, decide_eq_true h0]; rfl
  · have na : (Float.ofBits a).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha
    have ka := okey_toNat 0 ha
    have ra := rank_le ha
    by_cases hb : isNan64 b
    · have h0 : ¬ okey 0 a ≤ okey 0 b := by
        rw [okey_nan _ hb, UInt64.le_iff_toNat_le]; have : (0 : UInt64).toNat = 0 := rfl; omega
      rw [na, (isNaN_ofBits b).mpr hb, decide_eq_false h0]; simp
    · have nb : (Float.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp hb
      have kb := okey_toNat 0 hb
      rw [na, nb, Bool.false_or, Bool.not_false, Bool.and_true, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, lt_rank hb ha,
        UInt64.le_iff_toNat_le]
      omega

/-- **Chave do `max`**: `NaN` embaixo de todos. -/
theorem okey_gt (m x : UInt64) : decide (okey 0 m < okey 0 x) =
    (!(Float.ofBits x).isNaN && ((Float.ofBits m).isNaN || DType.floatLt (Float.ofBits m) (Float.ofBits x))) := by
  have h : decide (okey 0 m < okey 0 x) = !decide (okey 0 x ≤ okey 0 m) := by
    rw [Bool.eq_iff_iff]; simp [UInt64.not_le]
  rw [h, okey_max]
  cases (Float.ofBits x).isNaN <;> cases (Float.ofBits m).isNaN <;> cases DType.floatLt (Float.ofBits m) (Float.ofBits x) <;> rfl

/-- **`a` dá lugar a `b` como mínimo**: `NaN` tem a maior chave. -/
theorem okey_min (a b : UInt64) : decide (okey 0xFFFFFFFFFFFFFFFF b ≤ okey 0xFFFFFFFFFFFFFFFF a) =
    ((Float.ofBits a).isNaN || (!DType.floatLt (Float.ofBits a) (Float.ofBits b) && !(Float.ofBits b).isNaN)) := by
  classical
  have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  by_cases ha : isNan64 a
  · have h0 : okey 0xFFFFFFFFFFFFFFFF b ≤ okey 0xFFFFFFFFFFFFFFFF a := by
      rw [okey_nan _ ha, UInt64.le_iff_toNat_le, top]; have := (okey 0xFFFFFFFFFFFFFFFF b).toNat_lt; omega
    rw [(isNaN_ofBits a).mpr ha, decide_eq_true h0]; rfl
  · have na : (Float.ofBits a).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha
    have ka := okey_toNat 0xFFFFFFFFFFFFFFFF ha
    have ra := rank_le ha
    by_cases hb : isNan64 b
    · have h0 : ¬ okey 0xFFFFFFFFFFFFFFFF b ≤ okey 0xFFFFFFFFFFFFFFFF a := by rw [okey_nan _ hb, UInt64.le_iff_toNat_le, top]; omega
      rw [na, (isNaN_ofBits b).mpr hb, decide_eq_false h0]; simp
    · have nb : (Float.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp hb
      have kb := okey_toNat 0xFFFFFFFFFFFFFFFF hb
      rw [na, nb, Bool.false_or, Bool.not_false, Bool.and_true, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, lt_rank ha hb,
        UInt64.le_iff_toNat_le]
      omega

end Tabulean.Float64Key
