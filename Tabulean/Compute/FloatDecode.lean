import Tabulean.Proof.FloatInt
import Tabulean.Proof.FloatUnpack

/-! # Ler um `float64` guardado como bits sem chamar uma função

`Float.ofBits` é uma chamada de função por valor (`LEAN_EXPORT` em `lean.h`, não `static inline`). `decode` dá o mesmo `Float` só com
operações que o compilador embute: a mantissa, convertida de inteiro, vezes a potência de dois do expoente, lida de uma tabela. As duas
são exatas, e a multiplicação também, porque só muda o expoente (`decode_eq`). Zero entra na mesma conta. Subnormais, infinitos, `NaN` e os
números abaixo de `2^-970`, que são raros, vão pela chamada.

Nem todo laço ganha: `decode` faz mais operações do que a chamada, e compensa onde ela é a única do laço, como nas somas, em que o
acumulador já é um `Float`. Onde o resultado volta a bits a cada linha (`Float.toBits`, também uma chamada), `Float.ofBits` é igual ou melhor.
O tipo do contexto tem de ser `Float`: com `t.Val`, o desvio faria o compilador guardar cada valor num objeto. -/

namespace Tabulean.FloatDecode
open Float.Model Float.Model.UnpackedFloat FloatKey FloatInt

/-- Os bits da potência de dois do sinal e expoente `i` (os 12 bits altos): `± 2^(e - 1075)`, ou `± 0` se `e = 0`. -/
def powBits (i : Nat) : UInt64 := UInt64.ofNat ((if i % 2048 = 0 then i else i - 52) * 2 ^ 52)

/-- As potências, uma por sinal e expoente. -/
def pows : FloatArray := ⟨Array.ofFn (n := 4096) fun i => Float.ofBits (powBits i.val)⟩

theorem size_pows : pows.size = 4096 := Array.size_ofFn

theorem get_pows (k : USize) (h : k.toNat < pows.size) : pows.uget k h = Float.ofBits (powBits k.toNat) := Array.getElem_ofFn _

theorem hi_lt (b : UInt64) : (b >>> 52).toUSize.toNat < pows.size := by
  have := b.toNat_lt
  have e : (b >>> 52).toNat = b.toNat / 2 ^ 52 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [size_pows, UInt64.toNat_toUSize, e]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem hi_toNat (b : UInt64) : (b >>> 52).toUSize.toNat = b.toNat / 2 ^ 52 := by
  have := b.toNat_lt
  have e : (b >>> 52).toNat = b.toNat / 2 ^ 52 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_toUSize, e]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : b.toNat / 2 ^ 52 < 2 ^ 32) USize.le_size)

/-- O `Float` de bits `b`. `m - 1` dá a volta em zero, e por isso zero passa no primeiro teste. -/
@[inline] def decode (b : UInt64) : Float :=
  let m := b &&& 0x7FFFFFFFFFFFFFFF
  if m - 1 < 0x34FFFFFFFFFFFFF || 0x7FF0000000000000 ≤ m then Float.ofBits b
  else pows.uget (b >>> 52).toUSize (hi_lt b) * ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toInt64.toFloat

theorem sign64 (b : UInt64) : (unpackSign (spec := Format.binary64) b.toBitVec).toNat = b.toNat / 2 ^ 63 % 2 := by
  show (b.toBitVec.extractLsb' 63 1).toNat = _
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- O valor dos números normais. -/
theorem unpack_normal (b : UInt64) (h0 : b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0) (h1 : b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2 ^ 11 - 1) (hp : 0 < 2 ^ 52 + b.toNat % 2 ^ 52) :
    unpack .binary64 b.toBitVec =
      .finite (Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec)) (2 ^ 52 + b.toNat % 2 ^ 52) ((b.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) hp := by
  have hM : (1#1 ++ unpackMantissa (spec := Format.binary64) b.toBitVec).toNat = 2 ^ 52 + b.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_append, mant64]
    show 1 <<< 52 ||| _ = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]; rfl
  unfold UnpackedFloat.unpack
  simp only
  rw [ite_eq_right (fun e => h1 ((expOnes64 b).mp e)), ite_eq_right (fun e => h0 ((expZero64 b).mp e))]
  simp only [hM, exp64]
  rfl

/-- **A multiplicação de `2^52 * 2^e` por uma mantissa de 53 bits é exata.** -/
theorem rwa_pow (s : Sign) (m : Nat) (e : Int) (h : 2 ^ 52 ≤ m) (he : -1074 ≤ e) (hm : m < 2 ^ 53) (hp : 0 < m) :
    roundWithAccuracy .binary64 s (2 ^ 52 * m) (e - 52) .exact = .finite s m e hp := by
  have hl : m.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨h, hm⟩
  have tg : ∀ (M : Nat) (x : Int), (M.log2 : Int) + x = m.log2 + e → Format.binary64.targetExponent (totalExponent M x) = e := by
    intro M x hx
    unfold Format.targetExponent totalExponent
    rw [show Format.binary64.mantissaBits = 53 from rfl, show Format.binary64.minExponent = -1074 from rfl]
    omega
  have e1 : shiftToTargetExponent .binary64 (2 ^ 52 * m) (e - 52) .exact = (⟨m, false, false⟩, e) := by
    unfold shiftToTargetExponent shiftToExponent
    simp only
    rw [Nat.mul_comm, tg _ _ (by rw [log2_mul_pow _ _ hp]; omega), show (e - (e - 52)).toNat = 52 by omega, shift_exact]
    congr 1; omega
  have e2 : shiftToTargetExponent .binary64 m e .exact = (⟨m, false, false⟩, e) := by
    unfold shiftToTargetExponent shiftToExponent
    simp only
    rw [tg _ _ rfl, show (e - e).toNat = 0 by omega]
    have := shift_exact m 0
    rw [Nat.pow_zero, Nat.mul_one] at this
    rw [this]; simp
  unfold roundWithAccuracy
  rw [e1]
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  have key : ∀ q : ExtendedMantissa × Int, q = (⟨m, false, false⟩, e) →
      (if h : q.1.mantissa = 0 then UnpackedFloat.zero s else .finite s q.1.mantissa q.2 (Nat.pos_of_ne_zero h)) = .finite s m e hp := by
    intro q e; subst e; simp only [Nat.ne_of_gt hp, ↓reduceDIte]
  exact key _ e2

theorem mant_toNat (b : UInt64) : ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toNat = 2 ^ 52 + b.toNat % 2 ^ 52 := by
  rw [UInt64.toNat_or, UInt64.toNat_and, show (0xFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x10000000000000 : UInt64).toNat = 1 <<< 52 from rfl, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  rfl

theorem unpack_mant (b : UInt64) (hp : 0 < 2 ^ 52 + b.toNat % 2 ^ 52) :
    ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toInt64.toFloat.toModel.unpack = .finite .positive (2 ^ 52 + b.toNat % 2 ^ 52) 0 hp := by
  have hm := mant_toNat b
  have hM : b.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hi : ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toInt64.toInt = ((2 ^ 52 + b.toNat % 2 ^ 52 : Nat) : Int) := by
    rw [← hm]
    show BitVec.toInt _ = ((BitVec.toNat _ : Nat) : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    exact ite_eq_left (by rw [hm]; omega : 2 * ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toNat < 2 ^ 64)
  have hF : ((b &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000).toInt64.toFloat = F ((2 ^ 52 + b.toNat % 2 ^ 52 : Nat) : Int) := by
    show Float.ofModel (Float.Model.pack (normalize .binary64 (Int64.toInt _) 0 .positive)) = _
    rw [hi]
    have := normalize_exact ((2 ^ 52 + b.toNat % 2 ^ 52 : Nat) : Int) 0 (by omega)
    rw [Int.pow_zero, Int.mul_one] at this
    exact congrArg (fun u => Float.ofModel (Float.Model.pack u)) this
  rw [hF, unpack_F _ (by omega)]
  have hl : (2 ^ 52 + b.toNat % 2 ^ 52).log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  unfold U can
  rw [ite_eq_right (by omega)]
  simp only [Int.natAbs_natCast, hp, ↓reduceDIte, up, hl, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  rfl

/-- **`decode` é `Float.ofBits`.** -/
theorem decode_eq (b : UInt64) : decode b = Float.ofBits b := by
  have hb := b.toNat_lt
  unfold decode
  simp only
  split
  · rfl
  rename_i h
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Float64Key.toNat_mag] at h
  obtain ⟨h1, h2⟩ := h
  rw [get_pows, hi_toNat]
  by_cases hz : b.toNat % 2 ^ 63 = 0
  · have : b = 0 ∨ b = 0x8000000000000000 := by
      rcases (by omega : b.toNat = 0 ∨ b.toNat = 2 ^ 63) with h | h
      · exact .inl (UInt64.toNat_inj.mp h)
      · exact .inr (UInt64.toNat_inj.mp h)
    rcases this with rfl | rfl <;> (rw [← Float.ofBits_toBits (_ * _)]; congr 1)
  · rw [UInt64.toNat_sub, Float64Key.toNat_mag] at h1
    have h1 : ¬ b.toNat % 2 ^ 63 - 1 < 0x34FFFFFFFFFFFFF := by
      have e : (2 ^ 64 - (1 : UInt64).toNat + b.toNat % 2 ^ 63) % 2 ^ 64 = b.toNat % 2 ^ 63 - 1 := by
        rw [show (1 : UInt64).toNat = 1 from rfl]; omega
      rwa [e] at h1
    have h2 : ¬ 0x7FF0000000000000 ≤ b.toNat % 2 ^ 63 := h2
    have hE : 53 ≤ b.toNat / 2 ^ 52 % 2 ^ 11 ∧ b.toNat / 2 ^ 52 % 2 ^ 11 < 2047 := by omega
    have hq : (powBits (b.toNat / 2 ^ 52)).toNat = (b.toNat / 2 ^ 52 - 52) * 2 ^ 52 := by
      unfold powBits
      rw [ite_eq_right (by omega), UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
    have hM : b.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hqE : (powBits (b.toNat / 2 ^ 52)).toNat / 2 ^ 52 % 2 ^ 11 = b.toNat / 2 ^ 52 % 2 ^ 11 - 52 := by rw [hq]; omega
    have hqM : (powBits (b.toNat / 2 ^ 52)).toNat % 2 ^ 52 = 0 := by rw [hq]; omega
    have hqS : unpackSign (spec := Format.binary64) (powBits (b.toNat / 2 ^ 52)).toBitVec = unpackSign (spec := Format.binary64) b.toBitVec := by
      apply BitVec.eq_of_toNat_eq; rw [sign64, sign64, hq]; omega
    show Float.ofModel (Float.Model.pack (UnpackedFloat.mul .binary64 _ _)) = Float.ofModel (Float.Model.pack (UnpackedFloat.unpack .binary64 b.toBitVec))
    congr 2
    rw [unpack_mant b (by omega), Float64Key.unpack_ofBits (fun h => h.2 hqM),
      unpack_normal _ (by omega) (by omega) (by omega), unpack_normal b (by omega) (by omega) (by omega), hqS]
    show roundWithAccuracy .binary64 (_ * .positive) _ _ .exact = _
    rw [show ∀ s : Sign, s * .positive = s by intro s; cases s <;> rfl]
    have := rwa_pow (Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec)) (2 ^ 52 + b.toNat % 2 ^ 52) ((b.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075)
      (by omega) (by omega) (by omega) (by omega)
    rw [← this]
    congr 1
    · rw [hqM]
    · rw [hqE]; omega

end Tabulean.FloatDecode
