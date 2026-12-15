/-! # Orders with steps

The case engine compares two kinds of points: integers (numbers, dates, booleans, the bit order of floats) and
texts. Both are linear orders in which every point has a next one: `x + 1`, and `s` followed by the character of
code 0 (nothing lies between `"ab"` and `"ab\0"`). So `x < y` is `shift x 1 ≤ y`, and every condition becomes
`shift x k ≤ y`. -/

namespace Tabulean.Guarantees

/-- A linear order where each point can be moved up by a step of type `K`. `O` are the steps used in conditions. -/
class Steps (P : Type) (K O : outParam Type) where
  le : P → P → Bool
  shift : P → K → P
  add : K → K → K
  /-- `noUp k`: moving by `k` does not go up. -/
  noUp : K → Bool
  /-- `kle j k`: moving by `k` goes at least as far as by `j`. -/
  kle : K → K → Bool
  step : O → K
  /-- The step of the opposite condition. -/
  flip : O → K
  zero : K
  /-- The `q` such that `shift x k ≤ p` is `x ≤ q`, if there is one. -/
  back : P → K → Option P
  le_total : ∀ a b, le a b = true ∨ le b a = true
  le_trans : ∀ {a b c}, le a b = true → le b c = true → le a c = true
  shift_add : ∀ p j k, shift (shift p j) k = shift p (add j k)
  shift_mono : ∀ {p q} k, le p q = true → le (shift p k) (shift q k) = true
  noUp_iff : ∀ p k, le (shift p k) p = noUp k
  kle_refl : ∀ k, kle k k = true
  kle_shift : ∀ p {j k}, kle j k = true → le (shift p j) (shift p k) = true
  shift_zero : ∀ p, shift p zero = p
  back_iff : ∀ {p k q}, back p k = some q → ∀ x, le (shift x k) p = le x q
  flip_iff : ∀ p q o, le (shift p (step o)) q = !le (shift q (flip o)) p

namespace Steps
variable {P K O : Type} [S : Steps P K O]

theorem le_refl (a : P) : S.le a a = true := (S.le_total a a).elim id id

end Steps

/-! ## Integers -/

instance : Steps Int Int Int where
  le a b := decide (a ≤ b)
  shift p k := p + k
  add := (· + ·)
  noUp k := decide (k ≤ 0)
  kle j k := decide (j ≤ k)
  step k := k
  flip k := 1 - k
  zero := 0
  back p k := some (p - k)
  shift_zero p := by omega
  back_iff h x := by cases h; rw [decide_eq_decide]; omega
  le_total a b := by simp only [decide_eq_true_eq]; omega
  le_trans h h' := by simp only [decide_eq_true_eq] at *; omega
  shift_add p j k := by omega
  shift_mono k h := by simp only [decide_eq_true_eq] at *; omega
  noUp_iff p k := by rw [decide_eq_decide]; omega
  kle_refl k := by simp
  kle_shift p h := by simp only [decide_eq_true_eq] at *; omega
  flip_iff p q o := by rw [← decide_not, decide_eq_decide]; omega

/-! ## Texts -/

/-- The character of code 0, the lowest of all. -/
def nul : Char := ⟨0, by decide⟩

/-- With a lowest element `z`: `l < m` exactly when `l` followed by `z` is not above `m`. -/
theorem lt_iff_low_le {z : UInt8} (hz : ∀ c, ¬ c < z) (l m : List UInt8) : l < m ↔ ¬ m < l ++ [z] := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons c m =>
      simp only [List.nil_append, List.nil_lt_cons, true_iff, List.cons_lt_cons_iff, List.not_lt_nil, and_false, or_false]
      exact hz c
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons c m =>
      simp only [List.cons_append, List.cons_lt_cons_iff, ih, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
      by_cases h : a.toNat = c.toNat
      · simp [h]
      · have : ¬ c.toNat = a.toNat := fun k => h k.symm
        simp only [h, this, false_and, or_false]; omega

/-- The order of texts is the order of their bytes in UTF-8. -/
theorem lt_iff_bytes (s t : String) : s < t ↔ s.toByteArray.data.toList < t.toByteArray.data.toList := Iff.rfl

/-- `s` followed by `k` characters of code 0. -/
def addNul (s : String) (k : Nat) : String := if k = 0 then s else String.ofList (s.toList ++ List.replicate k nul)

theorem toList_addNul (s : String) (k : Nat) : (addNul s k).toList = s.toList ++ List.replicate k nul := by
  unfold addNul; split
  · next h => simp [h]
  · simp

theorem addNul_addNul (s : String) (j k : Nat) : addNul (addNul s j) k = addNul s (j + k) := by
  rw [← String.toList_inj]; simp only [toList_addNul, List.append_assoc, List.replicate_append_replicate]

theorem bytes_addNul_one (s : String) : (addNul s 1).toByteArray.data.toList = s.toByteArray.data.toList ++ [0] := by
  have e : addNul s 1 = s ++ String.ofList [nul] := by rw [← String.toList_inj, toList_addNul]; simp
  rw [e, String.toByteArray_append, ByteArray.toList_data_append, String.toByteArray_ofList]
  rfl

theorem lt_iff_addNul_le (s t : String) : s < t ↔ ¬ t < addNul s 1 := by
  rw [lt_iff_bytes, lt_iff_bytes, bytes_addNul_one]
  exact lt_iff_low_le (fun c h => Nat.not_lt_zero _ (UInt8.lt_iff_toNat_lt.mp h)) _ _

theorem addNul_zero (s : String) : addNul s 0 = s := rfl

theorem lt_addNul (s : String) : s < addNul s 1 := (lt_iff_addNul_le s _).mpr Std.lt_irrefl

theorem addNul_mono {s t : String} (k : Nat) (h : ¬ t < s) : ¬ addNul t k < addNul s k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← addNul_addNul s, ← addNul_addNul t, ← lt_iff_addNul_le]
    exact Std.lt_of_le_of_lt (Std.not_lt.mp ih) (lt_addNul _)

theorem le_addNul (s : String) (k : Nat) : ¬ addNul s k < s := by
  induction k with
  | zero => exact Std.lt_irrefl
  | succ k ih =>
    rw [← addNul_addNul]
    exact Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp ih) (Std.le_of_lt (lt_addNul _)))

/-- The step `true` is `<`; `false` is `≤`. -/
instance : Steps String Nat Bool where
  le a b := !decide (b < a)
  shift := addNul
  add := (· + ·)
  noUp k := k == 0
  kle j k := decide (j ≤ k)
  step o := cond o 1 0
  flip o := cond o 0 1
  zero := 0
  back _ _ := none
  shift_zero _ := rfl
  back_iff h := by cases h
  le_total a b := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Std.not_lt]; exact Std.le_total
  le_trans h h' := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Std.not_lt] at *; exact Std.le_trans h h'
  shift_add := addNul_addNul
  shift_mono k h := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at *; exact addNul_mono k h
  noUp_iff p k := by
    cases k with
    | zero => simp [addNul_zero, Std.lt_irrefl]
    | succ k =>
      have : p < addNul p (k + 1) := by
        rw [Nat.add_comm, ← addNul_addNul]
        exact Std.lt_of_lt_of_le (lt_addNul p) (Std.not_lt.mp (le_addNul _ k))
      simp [this]
  kle_refl k := by simp
  kle_shift p j k h := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at *
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← addNul_addNul]; exact le_addNul _ i
  flip_iff p q o := by
    have key : ∀ s t : String, (!decide (t < addNul s 1)) = decide (s < t) := fun s t => by
      rw [← decide_not, decide_eq_decide]; exact (lt_iff_addNul_le s t).symm
    cases o with
    | false => show (!decide (q < p)) = !!decide (p < addNul q 1); rw [← key]
    | true => show (!decide (q < addNul p 1)) = !!decide (p < q); rw [key, Bool.not_not]

end Tabulean.Guarantees
