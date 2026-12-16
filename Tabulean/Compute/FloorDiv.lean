/-! # Divisão inteira e resto que arredondam para baixo

`x / y` e `x % y`, do Lean, truncam na direção do zero: `-7 / 2 = -3` e `-7 % 2 = -1`. Aqui a divisão arredonda para baixo e o resto tem o
sinal do divisor, como no Python e no polars: `-4` e `1`. O resultado é o de `Int.fdiv` e `Int.fmod` nos inteiros.

Um quociente só não cabe no tipo: `minValue` por `-1`. Ele dá a volta e fica `minValue`, como em `/`. O resto sempre cabe. -/

namespace Tabulean

/-- `1` se falta arredondar para baixo: há resto, e os sinais são diferentes. Sem desvio: com sinais misturados, a CPU não o prevê. -/
@[inline] def floorAdj (rest xNeg yNeg : Bool) : UInt32 := rest.toUInt32 &&& (xNeg.toUInt32 ^^^ yNeg.toUInt32)

theorem floorAdj_eq (rest xNeg yNeg : Bool) : floorAdj rest xNeg yNeg = if rest && (xNeg != yNeg) then 1 else 0 := by
  cases rest <;> cases xNeg <;> cases yNeg <;> rfl

@[inline] def floorDivI64 (x y : Int64) : Int64 := x / y - (floorAdj (x % y != 0) (x < 0) (y < 0)).toUInt64.toInt64
@[inline] def floorModI64 (x y : Int64) : Int64 := x % y + y * (floorAdj (x % y != 0) (x < 0) (y < 0)).toUInt64.toInt64

theorem floorDivI64_if (x y : Int64) : floorDivI64 x y = if x % y != 0 && (decide (x < 0) != decide (y < 0)) then x / y - 1 else x / y := by
  unfold floorDivI64
  rw [floorAdj_eq]
  split
  · rfl
  · exact Int64.sub_zero _
theorem floorModI64_if (x y : Int64) : floorModI64 x y = if x % y != 0 && (decide (x < 0) != decide (y < 0)) then x % y + y else x % y := by
  unfold floorModI64
  rw [floorAdj_eq]
  split
  · exact congrArg (x % y + ·) (Int64.mul_one y)
  · exact (congrArg (x % y + ·) (Int64.mul_zero (a := y))).trans (Int64.add_zero _)

@[inline] def floorDivI32 (x y : Int32) : Int32 := x / y - (floorAdj (x % y != 0) (x < 0) (y < 0)).toInt32
@[inline] def floorModI32 (x y : Int32) : Int32 := x % y + y * (floorAdj (x % y != 0) (x < 0) (y < 0)).toInt32

theorem floorDivI32_if (x y : Int32) : floorDivI32 x y = if x % y != 0 && (decide (x < 0) != decide (y < 0)) then x / y - 1 else x / y := by
  unfold floorDivI32
  rw [floorAdj_eq]
  split
  · rfl
  · exact Int32.sub_zero _
theorem floorModI32_if (x y : Int32) : floorModI32 x y = if x % y != 0 && (decide (x < 0) != decide (y < 0)) then x % y + y else x % y := by
  unfold floorModI32
  rw [floorAdj_eq]
  split
  · exact congrArg (x % y + ·) (Int32.mul_one y)
  · exact (congrArg (x % y + ·) (Int32.mul_zero (a := y))).trans (Int32.add_zero _)

/-- `Int.fdiv` a partir da divisão que trunca. -/
theorem fdiv_of_tdiv (a b : Int) (hb : b ≠ 0) : a.fdiv b = if a.tmod b ≠ 0 ∧ decide (a < 0) ≠ decide (b < 0) then a.tdiv b - 1 else a.tdiv b := by
  rw [Int.fdiv_eq_tdiv]
  simp only [Int.dvd_iff_tmod_eq_zero]
  by_cases h0 : a.tmod b = 0
  · simp [h0]
  · rcases Int.lt_or_gt_of_ne hb with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      by_cases ha : a < 0 <;> simp [h0, h, ha, Int.not_le.mpr h] <;> omega
    · rw [Int.sign_eq_one_of_pos h]
      by_cases ha : a < 0 <;> simp [h0, ha, Int.not_lt.mpr (Int.le_of_lt h), Int.le_of_lt h] <;> omega

/-- `Int.fmod` a partir do resto que trunca. -/
theorem fmod_of_tmod (a b : Int) : a.fmod b = if a.tmod b ≠ 0 ∧ decide (a < 0) ≠ decide (b < 0) then a.tmod b + b else a.tmod b := by
  rw [Int.fmod_eq_tmod]
  simp only [Int.dvd_iff_tmod_eq_zero]
  by_cases h0 : a.tmod b = 0
  · simp [h0]
  · by_cases ha : a < 0 <;> by_cases h : b < 0 <;> simp [h0, h, ha] <;> omega

theorem floorDivI64_eq (x y : Int64) (hy : y.toInt ≠ 0) : floorDivI64 x y = Int64.ofInt (x.toInt.fdiv y.toInt) := by
  have hq : x / y = Int64.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int64.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int64.ofInt_toInt, Int64.ofInt_toInt]
  have hc : (x % y != 0 && (decide (x < 0) != decide (y < 0))) = decide (x.toInt.tmod y.toInt ≠ 0 ∧ decide (x.toInt < 0) ≠ decide (y.toInt < 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj, ne_eq, Int64.toInt_mod, Int64.toInt_zero]
  rw [floorDivI64_if]
  simp only [hc, hq, fdiv_of_tdiv _ _ hy, decide_eq_true_eq]
  split
  · rw [Int64.ofInt_sub]; rfl
  · rfl

theorem floorDivI32_eq (x y : Int32) (hy : y.toInt ≠ 0) : floorDivI32 x y = Int32.ofInt (x.toInt.fdiv y.toInt) := by
  have hq : x / y = Int32.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int32.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int32.ofInt_toInt, Int32.ofInt_toInt]
  have hc : (x % y != 0 && (decide (x < 0) != decide (y < 0))) = decide (x.toInt.tmod y.toInt ≠ 0 ∧ decide (x.toInt < 0) ≠ decide (y.toInt < 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj, ne_eq, Int32.toInt_mod, Int32.toInt_zero]
  rw [floorDivI32_if]
  simp only [hc, hq, fdiv_of_tdiv _ _ hy, decide_eq_true_eq]
  split
  · rw [Int32.ofInt_sub]; rfl
  · rfl

theorem floorModI64_eq (x y : Int64) : floorModI64 x y = Int64.ofInt (x.toInt.fmod y.toInt) := by
  have hr : x % y = Int64.ofInt (x.toInt.tmod y.toInt) := by rw [← Int64.toInt_mod, Int64.ofInt_toInt]
  have hc : (x % y != 0 && (decide (x < 0) != decide (y < 0))) = decide (x.toInt.tmod y.toInt ≠ 0 ∧ decide (x.toInt < 0) ≠ decide (y.toInt < 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj, ne_eq, Int64.toInt_mod, Int64.toInt_zero]
  rw [floorModI64_if]
  simp only [hc, fmod_of_tmod, decide_eq_true_eq]
  split
  · rw [Int64.ofInt_add, Int64.ofInt_toInt, hr]
  · exact hr

theorem floorModI32_eq (x y : Int32) : floorModI32 x y = Int32.ofInt (x.toInt.fmod y.toInt) := by
  have hr : x % y = Int32.ofInt (x.toInt.tmod y.toInt) := by rw [← Int32.toInt_mod, Int32.ofInt_toInt]
  have hc : (x % y != 0 && (decide (x < 0) != decide (y < 0))) = decide (x.toInt.tmod y.toInt ≠ 0 ∧ decide (x.toInt < 0) ≠ decide (y.toInt < 0)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj, ne_eq, Int32.toInt_mod, Int32.toInt_zero]
  rw [floorModI32_if]
  simp only [hc, fmod_of_tmod, decide_eq_true_eq]
  split
  · rw [Int32.ofInt_add, Int32.ofInt_toInt, hr]
  · exact hr

/-! ## Quando o resultado cabe -/

theorem fmod_nonpos_of_neg (a : Int) {b : Int} (h : b < 0) : a.fmod b ≤ 0 := by
  have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -b by omega)
  rw [Int.neg_fmod_neg] at h1
  omega

theorem lt_fmod_of_neg (a : Int) {b : Int} (h : b < 0) : b < a.fmod b := by
  have h1 := Int.fmod_lt_of_pos (-a) (show 0 < -b by omega)
  rw [Int.neg_fmod_neg] at h1
  omega

/-- O quociente só sai do intervalo `[-M, M)` em `-M` por `-1`. -/
theorem fdiv_bounds {a b M : Int} (h1 : -M ≤ a) (h2 : a < M) (hb : b ≠ 0) (h : ¬(a = -M ∧ b = -1)) : -M ≤ a.fdiv b ∧ a.fdiv b < M := by
  have hd := Int.mul_fdiv_add_fmod a b
  generalize a.fdiv b = q at hd ⊢
  rcases Int.lt_or_gt_of_ne hb with hn | hp
  · have m1 := fmod_nonpos_of_neg a hn
    have m2 := lt_fmod_of_neg a hn
    generalize a.fmod b = r at hd m1 m2
    obtain ⟨c, rfl⟩ : ∃ c, b = -c := ⟨-b, by omega⟩
    rw [Int.neg_mul] at hd
    constructor
    · refine Int.not_lt.mp fun hq => ?_
      have := Int.mul_le_mul_of_nonneg_left (show q ≤ -M - 1 by omega) (show (0 : Int) ≤ c by omega)
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ c by omega) (show (0 : Int) ≤ M by omega)
      rw [Int.mul_sub, Int.mul_neg] at *
      omega
    · refine Int.not_le.mp fun hq => ?_
      have h3 := Int.mul_le_mul_of_nonneg_left hq (show (0 : Int) ≤ c by omega)
      by_cases hc : c = 1
      · subst hc; omega
      · have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ c by omega) (show (0 : Int) ≤ M by omega)
        omega
  · have m1 := Int.fmod_nonneg_of_pos a hp
    have m2 := Int.fmod_lt_of_pos a hp
    generalize a.fmod b = r at hd m1 m2
    constructor
    · refine Int.not_lt.mp fun hq => ?_
      have := Int.mul_le_mul_of_nonneg_left (show q ≤ -M - 1 by omega) (show (0 : Int) ≤ b by omega)
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ b by omega) (show (0 : Int) ≤ M by omega)
      rw [Int.mul_sub, Int.mul_neg] at *
      omega
    · refine Int.not_le.mp fun hq => ?_
      have := Int.mul_le_mul_of_nonneg_left hq (show (0 : Int) ≤ b by omega)
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ b by omega) (show (0 : Int) ≤ M by omega)
      omega

/-- **O quociente é o de `Int.fdiv`**, menos em `minValue` por `-1`. -/
theorem toInt_floorDivI64 (x y : Int64) (hy : y ≠ 0) (h : ¬(x = Int64.minValue ∧ y = -1)) : (floorDivI64 x y).toInt = x.toInt.fdiv y.toInt := by
  have hy : y.toInt ≠ 0 := fun e => hy (Int64.toInt_inj.mp e)
  have hb := fdiv_bounds (M := 2 ^ 63) x.le_toInt x.toInt_lt hy fun e => h ⟨Int64.toInt_inj.mp e.1, Int64.toInt_inj.mp e.2⟩
  rw [floorDivI64_eq x y hy, Int64.toInt_ofInt_of_le hb.1 hb.2]
theorem toInt_floorDivI32 (x y : Int32) (hy : y ≠ 0) (h : ¬(x = Int32.minValue ∧ y = -1)) : (floorDivI32 x y).toInt = x.toInt.fdiv y.toInt := by
  have hy : y.toInt ≠ 0 := fun e => hy (Int32.toInt_inj.mp e)
  have hb := fdiv_bounds (M := 2 ^ 31) x.le_toInt x.toInt_lt hy fun e => h ⟨Int32.toInt_inj.mp e.1, Int32.toInt_inj.mp e.2⟩
  rw [floorDivI32_eq x y hy, Int32.toInt_ofInt_of_le hb.1 hb.2]

/-- `2^63` não cabe em `int64`: o quociente dá a volta. -/
theorem floorDivI64_minValue : floorDivI64 Int64.minValue (-1) = Int64.minValue := by decide +kernel
theorem floorDivI32_minValue : floorDivI32 Int32.minValue (-1) = Int32.minValue := by decide +kernel

theorem fmod_bounds {a b M : Int} (h1 : -M ≤ a) (h2 : a < M) (h3 : -M ≤ b) (h4 : b < M) : -M ≤ a.fmod b ∧ a.fmod b < M := by
  rcases Int.lt_trichotomy b 0 with h | h | h
  · have := fmod_nonpos_of_neg a h; have := lt_fmod_of_neg a h; omega
  · subst h; rw [Int.fmod_zero]; exact ⟨h1, h2⟩
  · have := Int.fmod_nonneg_of_pos a h; have := Int.fmod_lt_of_pos a h; omega

/-- **O resto é o de `Int.fmod`.** -/
theorem toInt_floorModI64 (x y : Int64) : (floorModI64 x y).toInt = x.toInt.fmod y.toInt := by
  have hb := fmod_bounds (M := 2 ^ 63) x.le_toInt x.toInt_lt y.le_toInt y.toInt_lt
  rw [floorModI64_eq, Int64.toInt_ofInt_of_le hb.1 hb.2]
theorem toInt_floorModI32 (x y : Int32) : (floorModI32 x y).toInt = x.toInt.fmod y.toInt := by
  have hb := fmod_bounds (M := 2 ^ 31) x.le_toInt x.toInt_lt y.le_toInt y.toInt_lt
  rw [floorModI32_eq, Int32.toInt_ofInt_of_le hb.1 hb.2]

end Tabulean
