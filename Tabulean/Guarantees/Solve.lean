import Tabulean.Guarantees.Order

/-! # Conditions of the form `x + k ≤ y`

`solve` decides whether a list of such conditions has a solution, and gives one. It removes one unknown at a time:
from `l + j ≤ x` and `x + k ≤ u` it keeps `l + (j + k) ≤ u`. Nothing is lost, because `x` can then be put at the
highest of its lower limits. `solve_sound`: no answer means no solution. `solve_complete`: an answer is a solution. -/

namespace Tabulean.Guarantees

inductive Term (P : Type) where
  | var (i : Nat)
  | const (p : P)
  deriving DecidableEq, Repr

/-- `a + k ≤ b` -/
structure Con (P K : Type) where
  a : Term P
  k : K
  b : Term P
  deriving DecidableEq, Repr

variable {P K O : Type}

namespace Term

def val (ρ : Nat → P) : Term P → P
  | .var i => ρ i
  | .const p => p

def isVar (x : Nat) : Term P → Bool
  | .var i => i == x
  | .const _ => false

theorem isVar_iff {x : Nat} {t : Term P} : t.isVar x = true ↔ t = .var x := by cases t <;> simp [isVar]

/-- The value of `ρ`, except at `x`. -/
def upd (ρ : Nat → P) (x : Nat) (v : P) : Nat → P := fun i => if i = x then v else ρ i

theorem val_upd {ρ : Nat → P} {x : Nat} {v : P} {t : Term P} (h : t.isVar x = false) : t.val (upd ρ x v) = t.val ρ := by
  cases t with
  | var i => simp only [isVar, beq_eq_false_iff_ne] at h; simp [val, upd, h]
  | const p => rfl

end Term

namespace Con
variable [S : Steps P K O]

def holds (ρ : Nat → P) (c : Con P K) : Bool := S.le (S.shift (c.a.val ρ) c.k) (c.b.val ρ)

/-- False whatever the values. -/
def bad (c : Con P K) : Bool :=
  match c.a, c.b with
  | .const p, .const q => !S.le (S.shift p c.k) q
  | .var i, .var j => i == j && !S.noUp c.k
  | _, _ => false

theorem not_bad {ρ : Nat → P} {c : Con P K} (h : c.holds ρ = true) : c.bad = false := by
  obtain ⟨a, k, b⟩ := c
  unfold bad
  cases a <;> cases b <;> simp_all [holds, Term.val]
  rintro rfl
  rw [← S.noUp_iff]; exact h

/-- Moves the step of an upper limit into the constant, when it can. -/
def norm (c : Con P K) : Con P K :=
  match c.b with
  | .const q => match S.back q c.k with
    | some q' => ⟨c.a, S.zero, .const q'⟩
    | none => c
  | .var _ => c

theorem holds_norm (ρ : Nat → P) (c : Con P K) : (norm c).holds ρ = c.holds ρ := by
  obtain ⟨a, k, b⟩ := c
  cases b with
  | var i => rfl
  | const q =>
    simp only [norm]
    cases h : S.back q k with
    | none => rfl
    | some q' => simp only [holds, Term.val, S.shift_zero, S.back_iff h]

theorem norm_a (c : Con P K) : (norm c).a = c.a := by
  unfold norm; split
  · split <;> rfl
  · rfl

theorem norm_b (c : Con P K) (x : Nat) : (norm c).b.isVar x = c.b.isVar x := by
  unfold norm; split
  · next h => split <;> simp [h, Term.isVar]
  · rfl

variable [DecidableEq P]

/-- `c` is at least as strong as `d`, by a quick test. -/
def implies (c d : Con P K) : Bool :=
  match c.a, d.a, c.b, d.b with
  | .const p, .const q, .const p', .const q' => S.le (S.shift q d.k) (S.shift p c.k) && S.le p' q'
  | .const p, .const q, b, b' => decide (b = b') && S.le (S.shift q d.k) (S.shift p c.k)
  | a, a', .const p, .const q => decide (a = a') && S.kle d.k c.k && S.le p q
  | a, a', b, b' => decide (a = a') && decide (b = b') && S.kle d.k c.k

theorem holds_of_implies {ρ : Nat → P} {c d : Con P K} (h : c.implies d = true) (hc : c.holds ρ = true) : d.holds ρ = true := by
  obtain ⟨a, k, b⟩ := c
  obtain ⟨a', k', b'⟩ := d
  unfold implies at h
  unfold holds at *
  dsimp only at *
  split at h
  · simp only [Bool.and_eq_true] at h
    exact S.le_trans h.1 (S.le_trans hc h.2)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact S.le_trans h hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    exact S.le_trans (S.kle_shift _ h) (S.le_trans hc h')
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact S.le_trans (S.kle_shift _ h) hc

theorem implies_refl (c : Con P K) : c.implies c = true := by
  obtain ⟨a, k, b⟩ := c
  cases a <;> cases b <;> simp [implies, Steps.le_refl, S.kle_refl]

/-- What the weaker one mentions, the stronger one mentions too. -/
theorem implies_vars {c d : Con P K} (h : c.implies d = true) (i : Nat) (hi : d.a.isVar i = true ∨ d.b.isVar i = true) :
    c.a.isVar i = true ∨ c.b.isVar i = true := by
  obtain ⟨a, k, b⟩ := c
  obtain ⟨a', k', b'⟩ := d
  unfold implies at h
  dsimp only at *
  split at h
  · simp [Term.isVar] at hi
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, _⟩ := h
    exact .inr (hi.resolve_left (by simp [Term.isVar]))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact .inl (hi.resolve_right (by simp [Term.isVar]))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    exact hi

/-- Adds `c`, without repeating what is already known. -/
def insert (c : Con P K) (cs : List (Con P K)) : List (Con P K) :=
  if cs.any (·.implies c) then cs else c :: cs.filter (fun d => !c.implies d)

theorem mem_insert {c d : Con P K} {cs : List (Con P K)} (h : d ∈ insert c cs) : d = c ∨ d ∈ cs := by
  unfold insert at h; split at h
  · exact .inr h
  · rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · exact .inr (List.mem_filter.mp h).1

theorem holds_insert {ρ : Nat → P} {c : Con P K} {cs : List (Con P K)} (h : ∀ d ∈ insert c cs, d.holds ρ = true) :
    c.holds ρ = true ∧ ∀ d ∈ cs, d.holds ρ = true := by
  unfold insert at h; split at h
  · next ha =>
    obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp ha
    exact ⟨holds_of_implies hi (h d hd), h⟩
  · have hc := h c (by simp)
    refine ⟨hc, fun d hd => ?_⟩
    cases hi : c.implies d with
    | true => exact holds_of_implies hi hc
    | false => exact h d (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd, by simp [hi]⟩))

/-- Adds several, each in its simple form. -/
def insertAll (new cs : List (Con P K)) : List (Con P K) := new.foldr (fun c cs => insert (norm c) cs) cs

theorem mem_insertAll {d : Con P K} {new cs : List (Con P K)} (h : d ∈ insertAll new cs) : d ∈ cs ∨ ∃ c ∈ new, d = norm c := by
  induction new with
  | nil => exact .inl h
  | cons c new ih =>
    rcases mem_insert h with h | h
    · exact .inr ⟨c, by simp, h⟩
    · rcases ih h with h | ⟨c, hc, h⟩
      · exact .inl h
      · exact .inr ⟨c, by simp [hc], h⟩

theorem holds_insertAll {ρ : Nat → P} {new cs : List (Con P K)} :
    (∀ d ∈ insertAll new cs, d.holds ρ = true) ↔ (∀ d ∈ new, d.holds ρ = true) ∧ ∀ d ∈ cs, d.holds ρ = true := by
  constructor
  · intro h
    induction new with
    | nil => exact ⟨by simp, h⟩
    | cons c new ih =>
      have h := holds_insert h
      have ih := ih h.2
      rw [holds_norm] at h
      exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ h.1) (ih.1 d), ih.2⟩
  · rintro ⟨h, h'⟩ d hd
    rcases mem_insertAll hd with hd | ⟨c, hc, rfl⟩
    · exact h' d hd
    · rw [holds_norm]; exact h c hc

end Con

/-! ## Removing one unknown -/

section Solve
variable [S : Steps P K O] [DecidableEq P]

/-- Lower limits of `x`: `a + k ≤ x`. -/
def lows (x : Nat) (cs : List (Con P K)) : List (Con P K) := cs.filter fun c => c.b.isVar x && !c.a.isVar x
/-- Upper limits of `x`: `x + k ≤ b`. -/
def ups (x : Nat) (cs : List (Con P K)) : List (Con P K) := cs.filter fun c => c.a.isVar x && !c.b.isVar x
def others (x : Nat) (cs : List (Con P K)) : List (Con P K) := cs.filter fun c => !c.a.isVar x && !c.b.isVar x

/-- What is left without `x`. `lo` is the lowest value that `x` can take. -/
def elim (lo : P) (x : Nat) (cs : List (Con P K)) : List (Con P K) :=
  let ls := ⟨.const lo, S.zero, .var x⟩ :: lows x cs
  Con.insertAll ((ups x cs).flatMap fun u => ls.map fun l => ⟨l.a, S.add l.k u.k, u.b⟩) (others x cs)

def maxOf (a b : P) : P := if S.le a b then b else a

omit [DecidableEq P] in
theorem le_maxOf_left (a b : P) : S.le a (maxOf (S := S) a b) = true := by
  unfold maxOf; split
  · assumption
  · exact Steps.le_refl a

omit [DecidableEq P] in
theorem le_maxOf_right (a b : P) : S.le b (maxOf (S := S) a b) = true := by
  unfold maxOf; split
  · exact Steps.le_refl b
  · next h => exact (S.le_total a b).resolve_left h

/-- The highest lower limit of `x`. -/
def floorOf (lo : P) (ρ : Nat → P) (ls : List (Con P K)) : P := ls.foldr (fun l m => maxOf (S := S) (S.shift (l.a.val ρ) l.k) m) lo

omit [DecidableEq P] in
theorem floorOf_ge (lo : P) (ρ : Nat → P) (ls : List (Con P K)) :
    S.le lo (floorOf lo ρ ls) = true ∧ ∀ l ∈ ls, S.le (S.shift (l.a.val ρ) l.k) (floorOf lo ρ ls) = true := by
  induction ls with
  | nil => exact ⟨Steps.le_refl _, by simp⟩
  | cons c ls ih =>
    refine ⟨S.le_trans ih.1 (le_maxOf_right _ _), fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact le_maxOf_left _ _
    · exact S.le_trans (ih.2 l hl) (le_maxOf_right _ _)

omit [DecidableEq P] in
theorem floorOf_eq (lo : P) (ρ : Nat → P) (ls : List (Con P K)) :
    floorOf lo ρ ls = lo ∨ ∃ l ∈ ls, floorOf lo ρ ls = S.shift (l.a.val ρ) l.k := by
  induction ls with
  | nil => exact .inl rfl
  | cons c ls ih =>
    simp only [floorOf, List.foldr_cons, maxOf]
    split
    · rcases ih with h | ⟨l, hl, h⟩
      · exact .inl h
      · exact .inr ⟨l, by simp [hl], h⟩
    · exact .inr ⟨c, by simp, rfl⟩

/-- `v` is between the limits. -/
def fits (fl : P) (ρ : Nat → P) (us : List (Con P K)) (v : P) : Bool :=
  S.le fl v && us.all fun u => S.le (S.shift v u.k) (u.b.val ρ)

/-- The value for `x`: the preferred one if it fits, or the nearest limit. -/
def choose (pref fl : P) (ρ : Nat → P) (us : List (Con P K)) : P :=
  ((pref :: if S.le pref fl then [] else us.filterMap fun u => S.back (u.b.val ρ) u.k).find? (fits fl ρ us)).getD fl

omit [DecidableEq P] in
theorem choose_fits {pref fl : P} {ρ : Nat → P} {us : List (Con P K)} (h : fits fl ρ us fl = true) :
    fits fl ρ us (choose pref fl ρ us) = true := by
  unfold choose
  cases e : List.find? (fits fl ρ us) _ with
  | none => exact h
  | some v => exact List.find?_some e

/-- A solution of the conditions, with the unknowns `xs`. The others keep the preferred value. -/
def solve (lo pref : Nat → P) : List Nat → List (Con P K) → Option (Nat → P)
  | xs, cs => if cs.any (·.bad) then none else match xs with
    | [] => some pref
    | x :: xs => match solve lo pref xs (elim (lo x) x cs) with
      | none => none
      | some ρ => some (Term.upd ρ x (choose (pref x) (floorOf (lo x) ρ (lows x cs)) ρ (ups x cs)))

theorem elim_holds {lo : P} {x : Nat} {cs : List (Con P K)} {ρ : Nat → P} :
    (∀ c ∈ elim lo x cs, c.holds ρ = true) ↔
      (∀ u ∈ ups x cs, S.le (S.shift lo u.k) (u.b.val ρ) = true ∧
        ∀ l ∈ lows x cs, S.le (S.shift (S.shift (l.a.val ρ) l.k) u.k) (u.b.val ρ) = true) ∧ ∀ c ∈ others x cs, c.holds ρ = true := by
  have z : ∀ k, S.shift lo (S.add S.zero k) = S.shift lo k := fun k => by rw [← S.shift_add, S.shift_zero]
  unfold elim
  rw [Con.holds_insertAll]
  simp only [List.mem_flatMap, List.mem_map, List.map_cons, List.mem_cons, Con.holds]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun u hu => ⟨?_, fun l hl => ?_⟩, h'⟩
    · rw [← z]; exact h _ ⟨u, hu, .inl rfl⟩
    · rw [S.shift_add]; exact h _ ⟨u, hu, .inr ⟨l, hl, rfl⟩⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, h'⟩
    rintro d ⟨u, hu, rfl | ⟨l, hl, rfl⟩⟩
    · show S.le (S.shift lo _) _ = true
      rw [z]; exact (h u hu).1
    · show S.le (S.shift _ (S.add _ _)) _ = true
      rw [← S.shift_add]; exact (h u hu).2 l hl

omit [DecidableEq P] in
theorem mem_ups {x : Nat} {cs : List (Con P K)} {u : Con P K} : u ∈ ups x cs ↔ u ∈ cs ∧ u.a = .var x ∧ u.b.isVar x = false := by
  simp [ups, List.mem_filter, Term.isVar_iff]
omit [DecidableEq P] in
theorem mem_lows {x : Nat} {cs : List (Con P K)} {u : Con P K} : u ∈ lows x cs ↔ u ∈ cs ∧ u.b = .var x ∧ u.a.isVar x = false := by
  simp [lows, List.mem_filter, Term.isVar_iff]
omit [DecidableEq P] in
theorem mem_others {x : Nat} {cs : List (Con P K)} {u : Con P K} :
    u ∈ others x cs ↔ u ∈ cs ∧ u.a.isVar x = false ∧ u.b.isVar x = false := by
  simp [others, List.mem_filter]

/-- **No answer, no solution.** -/
theorem solve_sound {lo pref : Nat → P} {xs : List Nat} {cs : List (Con P K)} (h : solve lo pref xs cs = none) (ρ : Nat → P)
    (hl : ∀ i, S.le (lo i) (ρ i) = true) : ¬ ∀ c ∈ cs, c.holds ρ = true := by
  induction xs generalizing cs with
  | nil =>
    intro hc
    unfold solve at h; split at h
    · next hb => obtain ⟨c, hm, hb⟩ := List.any_eq_true.mp hb; rw [Con.not_bad (hc c hm)] at hb; cases hb
    · cases h
  | cons x xs ih =>
    intro hc
    unfold solve at h; split at h
    · next hb => obtain ⟨c, hm, hb⟩ := List.any_eq_true.mp hb; rw [Con.not_bad (hc c hm)] at hb; cases hb
    · dsimp only at h; split at h
      · next hn =>
        refine ih hn (elim_holds.mpr ⟨fun u hu => ?_, fun c hm => hc c (mem_others.mp hm).1⟩)
        obtain ⟨hu, ha, _⟩ := mem_ups.mp hu
        have hu := hc u hu
        unfold Con.holds at hu; rw [ha] at hu
        refine ⟨S.le_trans (S.shift_mono _ (hl x)) hu, fun l hm => ?_⟩
        obtain ⟨hm, hb, _⟩ := mem_lows.mp hm
        have hm := hc l hm
        unfold Con.holds at hm; rw [hb] at hm
        exact S.le_trans (S.shift_mono _ hm) hu
      · cases h

/-- Only the unknowns of `xs` appear. -/
def Scoped (xs : List Nat) (cs : List (Con P K)) : Prop := ∀ c ∈ cs, ∀ i, c.a.isVar i = true ∨ c.b.isVar i = true → i ∈ xs

theorem scoped_elim {lo : P} {x : Nat} {xs : List Nat} {cs : List (Con P K)} (h : Scoped (x :: xs) cs) : Scoped xs (elim lo x cs) := by
  have key : ∀ t : Term P, t.isVar x = false → ∀ i, t.isVar i = true → i ≠ x := by
    rintro t h i hi rfl; rw [h] at hi; cases hi
  intro d hd i hi
  rcases Con.mem_insertAll hd with hd | ⟨c, hc, rfl⟩
  · obtain ⟨hd, ha, hb⟩ := mem_others.mp hd
    exact (List.mem_cons.mp (h d hd i hi)).resolve_left (hi.elim (key _ ha i) (key _ hb i))
  · rw [Con.norm_a, Con.norm_b] at hi
    simp only [List.mem_flatMap, List.mem_map, List.map_cons, List.mem_cons] at hc
    obtain ⟨u, hu, hc⟩ := hc
    obtain ⟨hu, ha, hb⟩ := mem_ups.mp hu
    have up : u.b.isVar i = true → i ∈ xs := fun k => (List.mem_cons.mp (h u hu i (.inr k))).resolve_left (key _ hb i k)
    rcases hc with rfl | ⟨l, hl, rfl⟩
    · exact hi.elim (fun k => by cases k) up
    · obtain ⟨hl, _, hb'⟩ := mem_lows.mp hl
      exact hi.elim (fun k => (List.mem_cons.mp (h l hl i (.inl k))).resolve_left (key _ hb' i k)) up

/-- **An answer is a solution.** -/
theorem solve_complete {lo pref : Nat → P} {xs : List Nat} {cs : List (Con P K)} {ρ : Nat → P} (h : solve lo pref xs cs = some ρ)
    (hs : Scoped xs cs) (hp : ∀ i, S.le (lo i) (pref i) = true) : (∀ i, S.le (lo i) (ρ i) = true) ∧ ∀ c ∈ cs, c.holds ρ = true := by
  induction xs generalizing cs ρ with
  | nil =>
    unfold solve at h; split at h
    · cases h
    · next hb =>
      cases h
      refine ⟨hp, fun c hc => ?_⟩
      have hb : c.bad = false := by
        cases e : c.bad with
        | false => rfl
        | true => exact absurd (List.any_eq_true.mpr ⟨c, hc, e⟩) hb
      have hs := hs c hc
      obtain ⟨a, k, b⟩ := c
      cases a with
      | var i => exact absurd (hs i (.inl (by simp [Term.isVar]))) List.not_mem_nil
      | const p =>
        cases b with
        | var i => exact absurd (hs i (.inr (by simp [Term.isVar]))) List.not_mem_nil
        | const q => simpa [Con.bad, Con.holds, Term.val] using hb
  | cons x xs ih =>
    unfold solve at h; split at h
    · cases h
    · next hb =>
      dsimp only at h; split at h
      · cases h
      · next ρ' hn =>
        cases h
        obtain ⟨hl, hc⟩ := ih hn (scoped_elim hs)
        obtain ⟨hu, ho⟩ := elim_holds.mp hc
        have hf := floorOf_ge (S := S) (lo x) ρ' (lows x cs)
        have fit : fits (floorOf (lo x) ρ' (lows x cs)) ρ' (ups x cs) (floorOf (lo x) ρ' (lows x cs)) = true := by
          simp only [fits, Steps.le_refl, Bool.true_and, List.all_eq_true]
          intro u hm
          rcases floorOf_eq (S := S) (lo x) ρ' (lows x cs) with e | ⟨l, hl, e⟩
          · rw [e]; exact (hu u hm).1
          · rw [e]; exact (hu u hm).2 l hl
        have fit := choose_fits (pref := pref x) fit
        generalize choose (pref x) (floorOf (lo x) ρ' (lows x cs)) ρ' (ups x cs) = v at fit ⊢
        simp only [fits, Bool.and_eq_true, List.all_eq_true] at fit
        have here : Term.upd ρ' x v x = v := by simp [Term.upd]
        refine ⟨fun i => ?_, fun c hm => ?_⟩
        · by_cases hi : i = x
          · subst hi; rw [here]; exact S.le_trans hf.1 fit.1
          · simp only [Term.upd, hi, ite_false]; exact hl i
        · cases ha : c.a.isVar x <;> cases hb' : c.b.isVar x
          · unfold Con.holds; rw [Term.val_upd ha, Term.val_upd hb']; exact ho c (mem_others.mpr ⟨hm, ha, hb'⟩)
          · have hb' := Term.isVar_iff.mp hb'
            unfold Con.holds; rw [Term.val_upd ha, hb']
            simp only [Term.val, here]
            exact S.le_trans (hf.2 c (mem_lows.mpr ⟨hm, hb', ha⟩)) fit.1
          · have ha := Term.isVar_iff.mp ha
            unfold Con.holds; rw [Term.val_upd hb', ha]
            simp only [Term.val, here]
            exact fit.2 c (mem_ups.mpr ⟨hm, ha, hb'⟩)
          · have ha := Term.isVar_iff.mp ha
            have hb' := Term.isVar_iff.mp hb'
            have nb : c.bad = false := by
              cases e : c.bad with
              | false => rfl
              | true => exact absurd (List.any_eq_true.mpr ⟨c, hm, e⟩) hb
            unfold Con.holds; rw [ha, hb']
            unfold Con.bad at nb; rw [ha, hb'] at nb
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_false'] at nb
            rw [S.noUp_iff]; exact nb

/-- The other unknowns keep the preferred value. -/
theorem solve_outside {lo pref : Nat → P} {xs : List Nat} {cs : List (Con P K)} {ρ : Nat → P} (h : solve lo pref xs cs = some ρ)
    {i : Nat} (hi : i ∉ xs) : ρ i = pref i := by
  induction xs generalizing cs ρ with
  | nil => unfold solve at h; split at h <;> cases h; rfl
  | cons x xs ih =>
    unfold solve at h; split at h
    · cases h
    · dsimp only at h; split at h
      · cases h
      · next hn =>
        cases h
        have : i ≠ x := fun e => hi (by simp [e])
        simp only [Term.upd, this, ite_false]
        exact ih hn fun k => hi (by simp [k])

end Solve
end Tabulean.Guarantees
