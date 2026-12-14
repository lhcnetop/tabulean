import Tabulean.Proof.FloatOrder

/-! # A ordem de `float32` numa chave inteira

`okey nan b` leva os bits de um `Float32` a um `UInt32` que cresce com o valor: `-0.0` e `0.0` têm a mesma chave,
e todo `NaN` vira `nan`. Com `nan` no topo é a ordem do `min`; com `nan = 0`, a do `max`. Comparar chaves evita
as chamadas de função que cada teste de `Float32` custa.

A prova usa a forma desempacotada do modelo de `Float32` do Lean, como em `Proof/FloatOrder.lean`. -/

namespace Tabulean.Float32Key
open Float.Model Float.Model.UnpackedFloat FloatKey FloatLt

/-- Chave que cresce com o valor; `nan` é a chave de todo `NaN`. -/
@[inline] def okey (nan : UInt32) (b : UInt32) : UInt32 :=
  let m := b &&& 0x7FFFFFFF
  if m > 0x7F800000 then nan else if b < 0x80000000 then 0x80000000 + m else 0x80000000 - m

/-- O valor com sinal que a chave guarda. -/
def rank (b : UInt32) : Int := if b.toNat < 2 ^ 31 then b.toNat else 2 ^ 31 - b.toNat

theorem toNat_mag (b : UInt32) : (b &&& 0x7FFFFFFF).toNat = b.toNat % 2 ^ 31 := by
  rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 31

theorem okey_nan {b : UInt32} (nan : UInt32) (h : isNan32 b) : okey nan b = nan := by
  simp only [okey, (nanTest32 b).mpr h, ite_true]

theorem okey_toNat {b : UInt32} (nan : UInt32) (h : ¬ isNan32 b) : ((okey nan b).toNat : Int) = 2 ^ 31 + rank b := by
  have hm := toNat_mag b
  have hl := b.toNat_lt
  have hle : b.toNat % 2 ^ 31 ≤ 0x7F800000 := by
    have := mt (nanTest32 b).mp h
    have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp this)
    rwa [hm] at this
  have e : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
  simp only [okey, mt (nanTest32 b).mp h, ite_false]
  unfold rank
  by_cases hb : b.toNat < 2 ^ 31
  · rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr hb), ite_eq_left hb, UInt32.toNat_add, e, hm]
    have : (2 ^ 31 + b.toNat % 2 ^ 31) % 2 ^ 32 = 2 ^ 31 + b.toNat := by omega
    rw [this]; omega
  · rw [ite_eq_right (fun k => hb (UInt32.lt_iff_toNat_lt.mp k)), ite_eq_right hb,
      UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hm, e]; omega)), e, hm]
    omega

theorem rank_le {b : UInt32} (h : ¬ isNan32 b) : -0x7F800000 ≤ rank b ∧ rank b ≤ 0x7F800000 := by
  have hl := b.toNat_lt
  unfold isNan32 at h; unfold rank; split <;> omega

/-- A chave do modelo, pelos campos dos bits. -/
theorem tkey_bits (b : UInt32) (h : ¬ isNan32 b) : ∃ c e m : Int, tkey (UnpackedFloat.unpack Format.binary32 b.toBitVec) = (c, e, m) ∧
    ∃ E M : Nat, E = b.toNat / 2 ^ 23 % 2 ^ 8 ∧ M = b.toNat % 2 ^ 23 ∧ ∃ s : Int, (s = if b.toNat < 2 ^ 31 then 1 else -1) ∧
    ((E = 255 ∧ M = 0 ∧ c = 2 * s ∧ e = 0 ∧ m = 0) ∨ (E = 0 ∧ M = 0 ∧ c = 0 ∧ e = 0 ∧ m = 0) ∨
    (E = 0 ∧ M ≠ 0 ∧ c = s ∧ e = s * (-149) ∧ m = s * M) ∨
    (E ≠ 0 ∧ E < 255 ∧ c = s ∧ e = s * ((E : Int) - 150) ∧ m = s * (2 ^ 23 + M))) := by
  have hs : Sign.ofBitVec (unpackSign (spec := Format.binary32) b.toBitVec) = if b.toNat < 2 ^ 31 then .positive else .negative := by
    have hl := b.toNat_lt
    have e : (unpackSign (spec := Format.binary32) b.toBitVec).toNat = b.toNat / 2 ^ 31 := by
      show (b.toBitVec.extractLsb' 31 1).toNat = _
      simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    by_cases hb : b.toNat < 2 ^ 31
    · have : unpackSign (spec := Format.binary32) b.toBitVec = 0#1 := BitVec.eq_of_toNat_eq (by rw [e]; show _ = 0; omega)
      rw [this, ite_eq_left hb]; rfl
    · have : unpackSign (spec := Format.binary32) b.toBitVec = 1#1 := BitVec.eq_of_toNat_eq (by rw [e]; show _ = 1; omega)
      rw [this, ite_eq_right hb]; rfl
  have hE := exp32 b
  have hM := mant32 b
  have hbias : ((Format.binary32.exponentBias : Int) + (Format.binary32.mantissaBitsWithoutImplicit : Int)) = 150 := by decide
  have unf : UnpackedFloat.unpack Format.binary32 b.toBitVec = UnpackedFloat.unpack Format.binary32 b.toBitVec := rfl
  conv at unf => rhs; unfold UnpackedFloat.unpack
  simp only [hs] at unf
  by_cases h1 : unpackExponent (spec := Format.binary32) b.toBitVec = -1#_
  · have hE1 := (expOnes32 b).mp h1
    have hm : unpackMantissa (spec := Format.binary32) b.toBitVec = 0#_ := by
      rw [mantZero32]; exact Decidable.byContradiction fun k => h ⟨hE1, k⟩
    rw [ite_eq_left h1, ite_eq_left hm] at unf
    refine ⟨_, 0, 0, ?_, _, _, rfl, rfl, _, rfl, .inl ⟨hE1, (mantZero32 b).mp hm, rfl, rfl, rfl⟩⟩
    rw [unf]; split <;> rfl
  · have hE1 := mt (expOnes32 b).mpr h1
    rw [ite_eq_right h1] at unf
    by_cases h0 : unpackExponent (spec := Format.binary32) b.toBitVec = 0#_
    · have hE0 := (expZero32 b).mp h0
      rw [ite_eq_left h0] at unf
      by_cases hm : unpackMantissa (spec := Format.binary32) b.toBitVec = 0#_
      · rw [dite_eq_left hm] at unf
        refine ⟨0, 0, 0, ?_, _, _, rfl, rfl, _, rfl, .inr (.inl ⟨hE0, (mantZero32 b).mp hm, rfl, rfl, rfl⟩)⟩
        rw [unf]; rfl
      · rw [dite_eq_right hm] at unf
        refine ⟨_, _, _, ?_, _, _, rfl, rfl, _, rfl, .inr (.inr (.inl ⟨hE0, mt (mantZero32 b).mpr hm, rfl, rfl, rfl⟩))⟩
        rw [unf]
        split <;> simp [tkey, key, UnpackedFloat.isNaN, hM, hE, hE0] <;> decide
    · have hj : (1#1 ++ unpackMantissa (spec := Format.binary32) b.toBitVec).toNat = 2 ^ 23 + b.toNat % 2 ^ 23 := by
        rw [BitVec.toNat_append, hM]
        show 1 <<< 23 ||| _ = _
        rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; rfl
      rw [ite_eq_right h0] at unf
      refine ⟨_, _, _, ?_, _, _, rfl, rfl, _, rfl, .inr (.inr (.inr ⟨mt (expZero32 b).mpr h0, by omega, rfl, rfl, rfl⟩))⟩
      rw [unf]
      split <;> simp only [tkey, key, UnpackedFloat.isNaN, hj, hE, hbias] <;> simp <;> omega

theorem unpack_ofBits {b : UInt32} (h : ¬ isNan32 b) :
    (Float32.ofBits b).toModel.unpack = UnpackedFloat.unpack Format.binary32 b.toBitVec := by
  classical
  have := bits_ofBits32 b
  rw [ite_eq_right h] at this
  show UnpackedFloat.unpack Format.binary32 (Float32.ofBits b).toBits.toBitVec = _
  rw [this]

theorem isNaN_ofBits (b : UInt32) : (Float32.ofBits b).isNaN = true ↔ isNan32 b := by
  classical
  constructor
  · intro h
    refine Decidable.byContradiction fun k => ?_
    have h : (Float32.ofBits b).toModel.unpack.isNaN = true := h
    rw [unpack_ofBits k] at h
    obtain ⟨c, e, m, hk, _, _, _, _, s, hs, hc⟩ := tkey_bits b k
    rw [tkey, ite_eq_left h] at hk
    have := congrArg Prod.fst hk
    simp only at this
    split at hs <;> omega
  · intro h
    have := bits_ofBits32 b
    rw [ite_eq_left h] at this
    show (UnpackedFloat.unpack Format.binary32 (Float32.ofBits b).toBits.toBitVec).isNaN = true
    rw [this]; decide

/-- Sem `NaN`, a ordem é a das chaves. -/
theorem lt_rank {a b : UInt32} (ha : ¬ isNan32 a) (hb : ¬ isNan32 b) :
    DType.float32Lt (Float32.ofBits a) (Float32.ofBits b) = true ↔ rank a < rank b := by
  rw [DType.float32Lt_iff, unpack_ofBits ha, unpack_ofBits hb]
  obtain ⟨c, e, m, hk, E, M, hE, hM, s, hs, h⟩ := tkey_bits a ha
  obtain ⟨c', e', m', hk', E', M', hE', hM', s', hs', h'⟩ := tkey_bits b hb
  have hla := a.toNat_lt
  have hlb := b.toNat_lt
  rw [hk, hk']
  unfold lex rank
  simp only
  have ea : a.toNat = (if a.toNat < 2 ^ 31 then 0 else 2 ^ 31) + E * 2 ^ 23 + M := by split <;> omega
  have eb : b.toNat = (if b.toNat < 2 ^ 31 then 0 else 2 ^ 31) + E' * 2 ^ 23 + M' := by split <;> omega
  have bM : M < 2 ^ 23 := by omega
  have bM' : M' < 2 ^ 23 := by omega
  by_cases a31 : a.toNat < 2 ^ 31 <;> by_cases b31 : b.toNat < 2 ^ 31 <;>
    simp only [a31, b31, ite_true, ite_false] at hs hs' ea eb ⊢ <;> subst hs <;> subst hs' <;> clear hk hk' hE hM hE' hM' <;> omega

/-- **Chave do `min`**: `NaN` no topo. -/
theorem okey_lt (a b : UInt32) :
    decide (okey 0xFFFFFFFF a < okey 0xFFFFFFFF b) = DType.float32Lt (Float32.ofBits a) (Float32.ofBits b) := by
  classical
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  by_cases ha : isNan32 a
  · rw [okey_nan _ ha]
    constructor
    · intro h
      have h := UInt32.lt_iff_toNat_lt.mp h
      have := (okey 0xFFFFFFFF b).toNat_lt
      have e : (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 := rfl
      omega
    · intro h
      have := DType.float32Lt_nan h
      rw [(isNaN_ofBits a).mpr ha] at this; cases this
  · by_cases hb : isNan32 b
    · have ka := okey_toNat 0xFFFFFFFF ha
      have ra := rank_le ha
      rw [okey_nan _ hb, UInt32.lt_iff_toNat_lt, show (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 from rfl]
      have := DType.float32Lt_nan_right (a := Float32.ofBits a) (b := Float32.ofBits b)
        (by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha) ((isNaN_ofBits b).mpr hb)
      rw [this]; constructor
      · intro _; rfl
      · intro _; omega
    · rw [lt_rank ha hb, UInt32.lt_iff_toNat_lt]
      have ka := okey_toNat 0xFFFFFFFF ha
      have kb := okey_toNat 0xFFFFFFFF hb
      omega

/-- **Chave do `max`**: `NaN` embaixo de todos. -/
theorem okey_gt (m x : UInt32) : decide (okey 0 m < okey 0 x) =
    (!(Float32.ofBits x).isNaN && ((Float32.ofBits m).isNaN || DType.float32Lt (Float32.ofBits m) (Float32.ofBits x))) := by
  classical
  have e0 : (0 : UInt32).toNat = 0 := rfl
  have nn : ∀ {b}, ¬ isNan32 b → (Float32.ofBits b).isNaN = false := fun {b} h => by
    rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp h
  by_cases hx : isNan32 x
  · rw [okey_nan _ hx, (isNaN_ofBits x).mpr hx]
    exact decide_eq_false fun h => by have h := UInt32.lt_iff_toNat_lt.mp h; omega
  · have kx := okey_toNat 0 hx
    have rx := rank_le hx
    by_cases hm : isNan32 m
    · rw [okey_nan _ hm, (isNaN_ofBits m).mpr hm, nn hx]
      exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by omega))
    · have km := okey_toNat 0 hm
      rw [nn hx, nn hm, Bool.not_false, Bool.true_and, Bool.false_or, Bool.eq_iff_iff, decide_eq_true_eq, lt_rank hm hx,
        UInt32.lt_iff_toNat_lt]
      omega

/-! ## `clip` -/

theorem ofBits_toBits (x : Float32) : Float32.ofBits x.toBits = x := by
  obtain ⟨m⟩ := x
  simp only [Float32.ofBits, Float32.toBits, Float32.ofModel.injEq]
  obtain ⟨b, hv⟩ := m
  simp only [Float32.Model.ofBits, Float32.Model.pack]
  congr 1
  rw [FloatBits.pack_unpack _ hv]

/-- Todo `NaN` é o mesmo `Float32`. -/
theorem nan_eq {a b : Float32} (ha : a.isNaN = true) (hb : b.isNaN = true) : a = b := by
  have hn : ∀ x : Float32, x.isNaN = true → x.toModel.unpack = .notANumber := by
    intro x h
    have h : x.toModel.unpack.isNaN = true := h
    cases e : x.toModel.unpack <;> simp [e, UnpackedFloat.isNaN] at h ⊢
  have := (unpack_inj32 a b).mp ((hn a ha).trans (hn b hb).symm)
  rw [← ofBits_toBits a, this, ofBits_toBits]

/-- A chave do limite de baixo: `0`, menor que todas, se ele é `NaN` (não limita nada). -/
def loKey (lo : Float32) : UInt32 := if lo.isNaN then 0 else okey 0xFFFFFFFF lo.toBits

/-- `clip` nos bits; `kl` e `kh` são as chaves dos limites. -/
@[inline] def clipB (lo hi kl kh b : UInt32) : UInt32 :=
  let m := b &&& 0x7FFFFFFF
  if m > 0x7F800000 then 0x7FC00000
  else
    let k := if b < 0x80000000 then 0x80000000 + m else 0x80000000 - m
    if k < kl then lo else if kh < k then hi else b

/-- **`clipB` é o `clip` da API**, com qualquer limite. -/
theorem ofBits_clipB (lo hi : Float32) (b : UInt32) :
    Float32.ofBits (clipB lo.toBits hi.toBits (loKey lo) (okey 0xFFFFFFFF hi.toBits) b) =
      if DType.float32Lt (Float32.ofBits b) lo && !lo.isNaN then lo
      else if DType.float32Lt hi (Float32.ofBits b) && !(Float32.ofBits b).isNaN then hi else Float32.ofBits b := by
  classical
  by_cases h : isNan32 b
  · have hn := (isNaN_ofBits b).mpr h
    have h1 : DType.float32Lt (Float32.ofBits b) lo = false := by
      rw [Bool.eq_false_iff]; intro k; rw [DType.float32Lt_nan k] at hn; cases hn
    simp only [clipB, (nanTest32 b).mpr h, ite_true, h1, hn, Bool.false_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact nan_eq (by decide +kernel) hn
  · have hn : (Float32.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp h
    have k : (if b < 0x80000000 then 0x80000000 + (b &&& 0x7FFFFFFF) else 0x80000000 - (b &&& 0x7FFFFFFF)) =
        okey 0xFFFFFFFF b := by simp only [okey, mt (nanTest32 b).mp h, ite_false]
    have h1 : (okey 0xFFFFFFFF b < loKey lo) ↔ (DType.float32Lt (Float32.ofBits b) lo && !lo.isNaN) = true := by
      unfold loKey
      cases e : lo.isNaN with
      | true =>
        simp only [ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, iff_false]
        intro k
        have k := UInt32.lt_iff_toNat_lt.mp k
        have e0 : (0 : UInt32).toNat = 0 := rfl
        omega
      | false =>
        have := okey_lt b lo.toBits
        rw [ofBits_toBits] at this
        simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, ← this, decide_eq_true_eq]
    have h2 : (okey 0xFFFFFFFF hi.toBits < okey 0xFFFFFFFF b) ↔ DType.float32Lt hi (Float32.ofBits b) = true := by
      have := okey_lt hi.toBits b
      rw [ofBits_toBits] at this
      rw [← this, decide_eq_true_eq]
    simp only [clipB, mt (nanTest32 b).mp h, ite_false, k, h1, h2, hn, Bool.not_false, Bool.and_true]
    split
    · exact ofBits_toBits lo
    · split
      · exact ofBits_toBits hi
      · rfl

/-! ## O melhor até aqui -/

/-- **`a` dá lugar a `b` como máximo**, nos bits: `NaN` tem a menor chave, e no empate fica o último. -/
theorem okey_max (a b : UInt32) : decide (okey 0 a ≤ okey 0 b) =
    ((Float32.ofBits a).isNaN || (!DType.float32Lt (Float32.ofBits b) (Float32.ofBits a) && !(Float32.ofBits b).isNaN)) := by
  classical
  by_cases ha : isNan32 a
  · have h0 : okey 0 a ≤ okey 0 b := by rw [okey_nan _ ha, UInt32.le_iff_toNat_le]; exact Nat.zero_le _
    rw [(isNaN_ofBits a).mpr ha, decide_eq_true h0]; rfl
  · have na : (Float32.ofBits a).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha
    have ka := okey_toNat 0 ha
    have ra := rank_le ha
    by_cases hb : isNan32 b
    · have h0 : ¬ okey 0 a ≤ okey 0 b := by
        rw [okey_nan _ hb, UInt32.le_iff_toNat_le]; have : (0 : UInt32).toNat = 0 := rfl; omega
      rw [na, (isNaN_ofBits b).mpr hb, decide_eq_false h0]; simp
    · have nb : (Float32.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp hb
      have kb := okey_toNat 0 hb
      rw [na, nb, Bool.false_or, Bool.not_false, Bool.and_true, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, lt_rank hb ha,
        UInt32.le_iff_toNat_le]
      omega

/-- **`a` dá lugar a `b` como mínimo**: `NaN` tem a maior chave. -/
theorem okey_min (a b : UInt32) : decide (okey 0xFFFFFFFF b ≤ okey 0xFFFFFFFF a) =
    ((Float32.ofBits a).isNaN || (!DType.float32Lt (Float32.ofBits a) (Float32.ofBits b) && !(Float32.ofBits b).isNaN)) := by
  classical
  have top : (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 := rfl
  by_cases ha : isNan32 a
  · have h0 : okey 0xFFFFFFFF b ≤ okey 0xFFFFFFFF a := by
      rw [okey_nan _ ha, UInt32.le_iff_toNat_le, top]; have := (okey 0xFFFFFFFF b).toNat_lt; omega
    rw [(isNaN_ofBits a).mpr ha, decide_eq_true h0]; rfl
  · have na : (Float32.ofBits a).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits a).mp ha
    have ka := okey_toNat 0xFFFFFFFF ha
    have ra := rank_le ha
    by_cases hb : isNan32 b
    · have h0 : ¬ okey 0xFFFFFFFF b ≤ okey 0xFFFFFFFF a := by rw [okey_nan _ hb, UInt32.le_iff_toNat_le, top]; omega
      rw [na, (isNaN_ofBits b).mpr hb, decide_eq_false h0]; simp
    · have nb : (Float32.ofBits b).isNaN = false := by rw [Bool.eq_false_iff]; exact mt (isNaN_ofBits b).mp hb
      have kb := okey_toNat 0xFFFFFFFF hb
      rw [na, nb, Bool.false_or, Bool.not_false, Bool.and_true, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne, lt_rank ha hb,
        UInt32.le_iff_toNat_le]
      omega

end Tabulean.Float32Key
