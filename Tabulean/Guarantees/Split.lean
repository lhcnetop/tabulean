import Tabulean.Guarantees.Cases

/-! # Splitting the rows into the cases

Whatever the data, each row goes to one group: the first case that holds, or the last group, "in no case". Nothing is
lost or repeated, totals are conserved, and if the cases are complete and the data meets the assumptions, the last group
is empty. -/

namespace Tabulean.Guarantees

variable {σ : Schema}

/-- Position of the first case that holds; `cases.length` if none does. -/
def caseOf (cases : List (Pred σ)) (r : Row σ) : Nat := cases.findIdx (·.holds r)

/-- The rows of case `k`, in order. -/
def rowsIn (cases : List (Pred σ)) (rows : List (Row σ)) (k : Nat) : List (Row σ) := rows.filter (caseOf cases · == k)

theorem caseOf_le (cases : List (Pred σ)) (r : Row σ) : caseOf cases r ≤ cases.length := List.findIdx_le_length

theorem caseOf_eq_length {cases : List (Pred σ)} {r : Row σ} : caseOf cases r = cases.length ↔ ¬ Covered cases r := by
  simp [caseOf, Covered, List.findIdx_eq_length]

/-- The case of a row holds on it, and no earlier one does. -/
theorem holds_caseOf {cases : List (Pred σ)} {r : Row σ} (h : caseOf cases r < cases.length) :
    cases[caseOf cases r].holds r = true ∧ ∀ j, (hj : j < caseOf cases r) → (cases[j]'(Nat.lt_trans hj h)).holds r = false :=
  ⟨List.findIdx_getElem (w := h), fun j hj => by simpa using List.not_of_lt_findIdx (p := fun e : Pred σ => e.holds r) hj⟩

/-- Groups by a number below `n`: nothing is lost or repeated. -/
theorem perm_groups {α : Type} (f : α → Nat) (n : Nat) (l : List α) (h : ∀ a ∈ l, f a < n) :
    ((List.range n).flatMap fun k => l.filter (f · == k)).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    refine List.Perm.trans ?_ (ih.cons a)
    have : ∀ ks : List Nat, ks.Nodup → (ks.flatMap fun k => (a :: l).filter (f · == k)).Perm
        (if f a ∈ ks then a :: ks.flatMap fun k => l.filter (f · == k) else ks.flatMap fun k => l.filter (f · == k)) := by
      intro ks hn
      induction ks with
      | nil => simp
      | cons k ks ihk =>
        obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
        have ihk := ihk hn
        simp only [List.filter_cons] at ihk
        simp only [List.flatMap_cons, List.filter_cons]
        by_cases e : f a = k
        · subst e
          rw [ite_eq_right hk] at ihk
          simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, List.cons_append]
          exact (List.Perm.append_left _ ihk).cons a
        · have e' : (f a == k) = false := by simpa using e
          simp only [e', Bool.false_eq_true, ite_false, List.mem_cons, e, false_or]
          by_cases m : f a ∈ ks
          · rw [ite_eq_left m] at ihk ⊢
            exact (List.Perm.append_left _ ihk).trans List.perm_middle
          · rw [ite_eq_right m] at ihk ⊢
            exact List.Perm.append_left _ ihk
    have := this (List.range n) List.nodup_range
    rwa [ite_eq_left (List.mem_range.mpr ha)] at this

/-- **No row is lost or repeated**, whatever the data. The last group is "in no case". -/
theorem rowsIn_perm (cases : List (Pred σ)) (rows : List (Row σ)) :
    ((List.range (cases.length + 1)).flatMap (rowsIn cases rows)).Perm rows :=
  perm_groups _ _ rows fun r _ => Nat.lt_succ_of_le (caseOf_le cases r)

theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- **Totals are conserved**, over exact integers. -/
theorem rowsIn_sum (cases : List (Pred σ)) (rows : List (Row σ)) (amount : Row σ → Int) :
    ((List.range (cases.length + 1)).map fun k => ((rowsIn cases rows k).map amount).sum).sum = (rows.map amount).sum := by
  rw [← perm_sum ((rowsIn_perm cases rows).map amount)]
  generalize List.range (cases.length + 1) = ks
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ih]

/-- **If the cases cover the assumptions and the data meets them, the last group is empty.** -/
theorem rowsIn_none (as cases : List (Pred σ)) (rows : List (Row σ)) (h : ∀ r, Meets as r → Covered cases r) (m : ∀ r ∈ rows, Meets as r) :
    rowsIn cases rows cases.length = [] := by
  rw [rowsIn, List.filter_eq_nil_iff]
  intro r hr
  rw [beq_iff_eq, caseOf_eq_length]
  exact fun n => n (h r (m r hr))

end Tabulean.Guarantees
