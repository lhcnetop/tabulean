import Tabulean.Proof.FloatBits
import Tabulean.Compute.IntFloat

/-! # Somas exatas de inteiros em `Float`

Com `|a|`, `|b|` e `|a + b|` abaixo de `2^53`, `Float.ofInt a + Float.ofInt b = Float.ofInt (a + b)`: nada é arredondado. Então somar
inteiros em `Float`, um a um, dá o mesmo que somar em `Int` e converter no fim (`foldl_ofInt`), e a soma pode ser feita em qualquer ordem. -/

namespace Tabulean.FloatInt
open Float.Model Float.Model.UnpackedFloat FloatBits

theorem shift_exact (M s : Nat) : (ExtendedMantissa.ofMantissaAndAccuracy (M * 2 ^ s) .exact >>> s) = ⟨M, false, false⟩ := by
  show s.iterate ExtendedMantissa.shiftRightOne ⟨M * 2 ^ s, false, false⟩ = _
  induction s generalizing M with
  | zero => simp [Nat.iterate]
  | succ s ih =>
    rw [Nat.iterate, show M * 2 ^ (s + 1) = (M * 2) * 2 ^ s by rw [Nat.pow_succ]; ac_rfl, ih]
    simp [ExtendedMantissa.shiftRightOne]

theorem log2_mul_pow (m t : Nat) (h : 0 < m) : (m * 2 ^ t).log2 = m.log2 + t := by
  have h1 : m * 2 ^ t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos h (Nat.two_pow_pos t))
  have h2 := (Nat.log2_eq_iff (Nat.ne_of_gt h)).mp rfl
  rw [Nat.log2_eq_iff h1]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h2.1
  · rw [show m.log2 + t + 1 = (m.log2 + 1) + t by omega, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h2.2 (Nat.two_pow_pos t)

/-- Quantas posições a mantissa `m` sobe para ocupar os 53 bits. -/
def up (m : Nat) : Nat := 52 - m.log2

theorem log2_le {m : Nat} (h : 0 < m) (hm : m < 2 ^ 53) : m.log2 ≤ 52 :=
  Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt h)).mpr hm)

theorem log2_up {m : Nat} (h : 0 < m) (hm : m < 2 ^ 53) : (m * 2 ^ up m).log2 = 52 := by
  rw [log2_mul_pow m _ h]; have := log2_le h hm; unfold up; omega

/-- `± m`, com a mantissa de 53 bits. -/
def can (s : Sign) (m : Nat) : UnpackedFloat :=
  if h : 0 < m then .finite s (m * 2 ^ up m) (-(up m : Int)) (Nat.mul_pos h (Nat.two_pow_pos _)) else .zero .positive

theorem target (M : Nat) (e : Int) (E : Int) (h : (M.log2 : Int) + e = E + 52) (hE : -52 ≤ E) :
    Format.binary64.targetExponent (totalExponent M e) = E := by
  unfold Format.targetExponent totalExponent
  rw [show Format.binary64.mantissaBits = 53 from rfl, show Format.binary64.minExponent = -1074 from rfl]
  omega

theorem rwa_exact (s : Sign) (m t : Nat) (h : 0 < m) (hm : m < 2 ^ 53) :
    roundWithAccuracy .binary64 s (m * 2 ^ up m * 2 ^ t) (-(up m : Int) - t) .exact = can s m := by
  have hp : 0 < m * 2 ^ up m := Nat.mul_pos h (Nat.two_pow_pos _)
  have hl := log2_up h hm
  have hu : up m ≤ 52 := Nat.sub_le ..
  have e1 : shiftToTargetExponent .binary64 (m * 2 ^ up m * 2 ^ t) (-(up m : Int) - t) .exact = (⟨m * 2 ^ up m, false, false⟩, -(up m : Int)) := by
    unfold shiftToTargetExponent shiftToExponent
    simp only
    rw [target _ _ (-(up m : Int)) (by rw [log2_mul_pow _ _ hp, hl]; omega) (by omega), show (-(up m : Int) - (-(up m : Int) - t)).toNat = t by omega,
      shift_exact]
    congr 1; omega
  have e2 : shiftToTargetExponent .binary64 (m * 2 ^ up m) (-(up m : Int)) .exact = (⟨m * 2 ^ up m, false, false⟩, -(up m : Int)) := by
    unfold shiftToTargetExponent shiftToExponent
    simp only
    rw [target _ _ (-(up m : Int)) (by rw [hl]; omega) (by omega), show (-(up m : Int) - -(up m : Int)).toNat = 0 by omega]
    have := shift_exact (m * 2 ^ up m) 0
    rw [Nat.pow_zero, Nat.mul_one] at this
    rw [this]; simp
  unfold roundWithAccuracy
  rw [e1]
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  have key : ∀ q : ExtendedMantissa × Int, q = (⟨m * 2 ^ up m, false, false⟩, -(up m : Int)) →
      (if h : q.1.mantissa = 0 then UnpackedFloat.zero s else .finite s q.1.mantissa q.2 (Nat.pos_of_ne_zero h)) = can s m := by
    intro q e
    subst e
    unfold can
    simp only [Nat.ne_of_gt hp, h, ↓reduceDIte]
  exact key _ e2

theorem round_exact (s : Sign) (m t : Nat) (h : 0 < m) (hm : m < 2 ^ 53) : round .binary64 s (m * 2 ^ t) (-(t : Int)) = can s m := by
  have hu : up m ≤ 52 := Nat.sub_le ..
  have hl := log2_le h hm
  unfold UnpackedFloat.round
  simp only
  rw [target _ _ (-(up m : Int)) (by rw [log2_mul_pow _ _ h]; unfold up; omega) (by omega)]
  unfold decreaseExponent
  simp only
  by_cases ht : t ≤ up m
  · have := rwa_exact s m 0 h hm
    rw [Nat.pow_zero, Nat.mul_one] at this
    rw [show (-(t : Int) - -(up m : Int)).toNat = up m - t by omega, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, show t + (up m - t) = up m by omega,
      show -(t : Int) - ((up m - t : Nat) : Int) = -(up m : Int) - ((0 : Nat) : Int) by omega]
    exact this
  · have := rwa_exact s m (t - up m) h hm
    rw [show (-(t : Int) - -(up m : Int)).toNat = 0 by omega, Nat.shiftLeft_zero]
    rw [Nat.mul_assoc, ← Nat.pow_add, show up m + (t - up m) = t by omega] at this
    rw [← this]; congr 1; omega

/-- O inteiro `k`. -/
def U (k : Int) : UnpackedFloat := can (if k < 0 then .negative else .positive) k.natAbs

theorem normalize_exact (k : Int) (t : Nat) (hk : k.natAbs < 2 ^ 53) : normalize .binary64 (k * 2 ^ t) (-(t : Int)) .positive = U k := by
  have hp : (0 : Int) < 2 ^ t := Int.pow_pos (by decide)
  have hc : ((2 ^ t : Nat) : Int) = 2 ^ t := by simp
  unfold normalize U
  rcases Int.lt_trichotomy k 0 with h | h | h
  · have : k * 2 ^ t < 0 := Int.mul_neg_of_neg_of_pos h hp
    rw [show compare (k * 2 ^ t) 0 = .lt from Int.compare_eq_lt.mpr this]
    simp only [h, ite_true]
    rw [show (-(k * 2 ^ t)).toNat = k.natAbs * 2 ^ t from by
      rw [← Int.neg_mul, show -k = (k.natAbs : Int) by omega, ← hc, ← Int.natCast_mul, Int.toNat_natCast]]
    exact round_exact _ _ t (by omega) hk
  · subst h; rw [Int.zero_mul]; rfl
  · have : 0 < k * 2 ^ t := Int.mul_pos h hp
    rw [show compare (k * 2 ^ t) 0 = .gt from Int.compare_eq_gt.mpr this]
    simp only [Int.not_lt.mpr (Int.le_of_lt h), ite_false]
    rw [show (k * 2 ^ t).toNat = k.natAbs * 2 ^ t from by
      rw [show k * 2 ^ t = ((k.natAbs * 2 ^ t : Nat) : Int) by rw [Int.natCast_mul, hc]; congr 1; omega, Int.toNat_natCast]]
    exact round_exact _ _ t (by omega) hk

theorem unpackSign_pack {spec : Format} {sign exponent mantissa} : unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  have : i = 0 := by omega
  subst this
  have h : ¬ spec.mantissaBitsWithoutImplicit + spec.exponentBits < spec.mantissaBitsWithoutImplicit := by omega
  simp [unpackSign, packComponents, BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, h, BitVec.getElem_append]

theorem unpack_pack_can (s : Sign) (m : Nat) (hm : m < 2 ^ 53) : UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 (can s m)) = can s m := by
  by_cases h : 0 < m
  · have hl := log2_up h hm
    have hu : up m ≤ 52 := Nat.sub_le ..
    have hp : 0 < m * 2 ^ up m := Nat.mul_pos h (Nat.two_pow_pos _)
    have hb := (Nat.log2_eq_iff (Nat.ne_of_gt hp)).mp hl
    suffices key : ∀ M (hp : 0 < M), M.log2 = 52 → 2 ^ 52 ≤ M ∧ M < 2 ^ 53 →
        UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 (.finite s M (-(up m : Int)) hp)) = .finite s M (-(up m : Int)) hp by
      unfold can
      simp only [h, ↓reduceDIte]
      exact key _ hp hl hb
    clear hp hl hb
    intro M hp hl hb
    unfold UnpackedFloat.pack
    simp only
    rw [show (-(up m : Int) + (Format.binary64.exponentBias : Int) + ((52 : Nat) : Int)).toNat = 1075 - up m by
      rw [show Format.binary64.exponentBias = 1023 from rfl]; omega]
    rw [ite_eq_right (by show ¬ 2 ^ 11 ≤ _; omega), ite_eq_left (by rw [hl]; rfl)]
    have he : (BitVec.ofNat 11 (1075 - up m)).toNat = 1075 - up m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have n1 : BitVec.ofNat 11 (1075 - up m) ≠ -1#11 := fun e => by rw [e] at he; simp at he; omega
    have n2 : BitVec.ofNat 11 (1075 - up m) ≠ 0#11 := fun e => by rw [e] at he; simp at he; omega
    unfold UnpackedFloat.unpack
    simp only [unpackMantissa_packComponents, unpackExponent_packComponents, unpackSign_pack]
    rw [ite_eq_right n1, ite_eq_right n2]
    have hM : (1#1 ++ BitVec.ofNat 52 M).toNat = M := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
      simp; omega
    have hs : Sign.ofBitVec s.toBitVec = s := by cases s <;> rfl
    simp only [hM, hs, he]
    congr 1
    rw [show Format.binary64.exponentBias = 1023 from rfl]; omega
  · unfold can
    simp only [h, ↓reduceDIte]
    rfl

/-- O `Float` de `k`. -/
def F (k : Int) : Float := .ofModel (Float.Model.pack (U k))

theorem unpack_F (k : Int) (h : k.natAbs < 2 ^ 53) : (F k).toModel.unpack = U k := unpack_pack_can _ _ h

theorem add_U (a b : Int) (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53) (h : (a + b).natAbs < 2 ^ 53) :
    UnpackedFloat.add .binary64 (U a) (U b) = U (a + b) := by
  by_cases a0 : a = 0
  · subst a0
    rw [Int.zero_add]
    unfold U can
    by_cases b0 : 0 < b.natAbs
    · simp only [b0, ↓reduceDIte]; rfl
    · simp only [b0, ↓reduceDIte]; rfl
  by_cases b0 : b = 0
  · subst b0
    rw [Int.add_zero]
    unfold U can
    simp only [show 0 < a.natAbs by omega, ↓reduceDIte]; rfl
  · have key : ∀ (k : Int) (E : Nat), up k.natAbs ≤ E → (if k < 0 then Sign.negative else .positive).apply
        (((decreaseExponent (k.natAbs * 2 ^ up k.natAbs) (-(up k.natAbs : Int)) (-(E : Int))).1 : Nat) : Int) = k * 2 ^ E := by
      intro k E hE
      unfold decreaseExponent
      simp only
      rw [show (-(up k.natAbs : Int) - -(E : Int)).toNat = E - up k.natAbs by omega, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add,
        show up k.natAbs + (E - up k.natAbs) = E by omega, Int.natCast_mul, show ((2 ^ E : Nat) : Int) = 2 ^ E by simp]
      split
      · show -((k.natAbs : Int) * 2 ^ E) = _
        rw [← Int.neg_mul]; congr 1; omega
      · show (k.natAbs : Int) * 2 ^ E = _
        congr 1; omega
    rw [← normalize_exact (a + b) (max (up a.natAbs) (up b.natAbs)) h, Int.add_mul, ← key a _ (Nat.le_max_left ..), ← key b _ (Nat.le_max_right ..),
      show -((max (up a.natAbs) (up b.natAbs) : Nat) : Int) = min (-(up a.natAbs : Int)) (-(up b.natAbs : Int)) by omega]
    unfold U can
    simp only [show 0 < a.natAbs by omega, show 0 < b.natAbs by omega, ↓reduceDIte]
    rfl

theorem add_F (a b : Int) (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53) (h : (a + b).natAbs < 2 ^ 53) : F a + F b = F (a + b) := by
  show Float.ofModel (Float.Model.pack (UnpackedFloat.add .binary64 (F a).toModel.unpack (F b).toModel.unpack)) = _
  rw [unpack_F a ha, unpack_F b hb, add_U a b ha hb h]; rfl

theorem unpack_one : (1.0 : Float).toModel.unpack = .finite .positive (2 ^ 52) (-52) (by decide) := by rfl

theorem ofNat_F (m : Nat) (h : m < 2 ^ 53) : Float.ofNat m = F m := by
  have hU : ((m : Int)).natAbs = m := by simp
  rw [ofNat_small m h]
  have e : m.toUInt64.toFloat = F m := by
    show Float.ofModel (Float.Model.pack (normalize .binary64 ((m.toUInt64.toNat : Nat) : Int) 0 .positive)) = _
    rw [show m.toUInt64.toNat = m from UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
    have := normalize_exact m 0 (by omega)
    rw [Int.pow_zero, Int.mul_one] at this
    exact congrArg (fun u => Float.ofModel (Float.Model.pack u)) this
  rw [e]
  show Float.ofModel (Float.Model.pack (UnpackedFloat.mul .binary64 (F m).toModel.unpack (1.0 : Float).toModel.unpack)) = _
  rw [unpack_F _ (by omega), unpack_one]
  unfold F
  congr 2
  unfold U
  rw [hU, ite_eq_right (by omega)]
  by_cases h0 : 0 < m
  · have := rwa_exact .positive m 52 h0 h
    refine Eq.trans ?_ this
    unfold can
    simp only [h0, ↓reduceDIte]
    rfl
  · have : m = 0 := by omega
    subst this; rfl

theorem ofInt_F (k : Int) (h : k.natAbs < 2 ^ 53) : Float.ofInt k = F k := by
  cases k with
  | ofNat m => exact ofNat_F m h
  | negSucc m =>
    have h : m + 1 < 2 ^ 53 := h
    show Float.neg (Float.ofNat (m + 1)) = _
    rw [ofNat_F _ h]
    show Float.ofModel (Float.Model.pack (UnpackedFloat.neg (F ((m + 1 : Nat) : Int)).toModel.unpack)) = _
    rw [unpack_F _ (by omega)]
    unfold F
    congr 2
    unfold U can
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [show 0 < ((m + 1 : Nat) : Int).natAbs from Nat.succ_pos m, show 0 < (Int.negSucc m).natAbs from Nat.succ_pos m, ↓reduceDIte]
    rfl

/-- **A soma de dois inteiros é exata** se ela e as parcelas estão abaixo de `2^53`. -/
theorem ofInt_add (a b : Int) (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53) (h : (a + b).natAbs < 2 ^ 53) :
    Float.ofInt a + Float.ofInt b = Float.ofInt (a + b) := by
  rw [ofInt_F a ha, ofInt_F b hb, ofInt_F _ h, add_F a b ha hb h]

/-- **Somar inteiros em `Float`, um a um, é somar em `Int` e converter no fim**, se `B * (número de parcelas) < 2^53` e cada `|x| ≤ B`. -/
theorem foldl_ofInt (l : List Int) (B : Nat) (hB : ∀ x ∈ l, x.natAbs ≤ B) (hl : l.length * B < 2 ^ 53) :
    (l.map Float.ofInt).foldl (· + ·) 0 = Float.ofInt l.sum := by
  have key : ∀ (l : List Int) (s : Int), (∀ x ∈ l, x.natAbs ≤ B) → s.natAbs + l.length * B < 2 ^ 53 →
      (l.map Float.ofInt).foldl (· + ·) (Float.ofInt s) = Float.ofInt (s + l.sum) := by
    intro l
    induction l with
    | nil => intro s _ _; simp
    | cons x l ih =>
      intro s hx hs
      have hx1 := hx x (List.mem_cons_self ..)
      rw [List.length_cons, Nat.succ_mul] at hs
      rw [List.map_cons, List.foldl_cons, ofInt_add s x (by omega) (by omega) (by omega),
        ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by omega), List.sum_cons, Int.add_assoc]
  have := key l 0 hB (by simpa using hl)
  rw [Int.zero_add] at this
  exact this

end Tabulean.FloatInt
