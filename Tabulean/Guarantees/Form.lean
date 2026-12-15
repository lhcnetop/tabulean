/-! # Yes-or-no formulas, and the search for a way to make one true

`search` picks one undecided atom at a time, splits into the ways it can be decided, and drops at once the ways that
are impossible together with what is already known. What "possible" means comes from a `Theory`. -/

namespace Tabulean.Guarantees

inductive Form (A : Type) where
  | tt | ff
  | atom (a : A)
  | and (f g : Form A)
  | or (f g : Form A)
  | not (f : Form A)
  deriving Repr

namespace Form
variable {A B : Type}

def eval (v : A → Bool) : Form A → Bool
  | tt => true
  | ff => false
  | atom a => v a
  | and f g => f.eval v && g.eval v
  | or f g => f.eval v || g.eval v
  | not f => !f.eval v

/-- `and`, `or` and `not` without useless parts. -/
def mkAnd : Form A → Form A → Form A
  | ff, _ => ff
  | tt, g => g
  | _, ff => ff
  | f, tt => f
  | f, g => .and f g

def mkOr : Form A → Form A → Form A
  | tt, _ => tt
  | ff, g => g
  | _, tt => tt
  | f, ff => f
  | f, g => .or f g

def mkNot : Form A → Form A
  | tt => ff
  | ff => tt
  | .not f => f
  | f => .not f

@[simp] theorem eval_mkAnd (v : A → Bool) (f g : Form A) : (mkAnd f g).eval v = (f.eval v && g.eval v) := by
  unfold mkAnd; split <;> simp [eval]
@[simp] theorem eval_mkOr (v : A → Bool) (f g : Form A) : (mkOr f g).eval v = (f.eval v || g.eval v) := by
  unfold mkOr; split <;> simp [eval]
@[simp] theorem eval_mkNot (v : A → Bool) (f : Form A) : (mkNot f).eval v = !f.eval v := by
  unfold mkNot; split <;> simp [eval]
@[simp] theorem eval_tt (v : A → Bool) : (tt : Form A).eval v = true := rfl
@[simp] theorem eval_ff (v : A → Bool) : (ff : Form A).eval v = false := rfl
@[simp] theorem eval_atom (v : A → Bool) (a : A) : (atom a).eval v = v a := rfl

def ofBool (b : Bool) : Form A := cond b tt ff
@[simp] theorem eval_ofBool (v : A → Bool) (b : Bool) : (ofBool b : Form A).eval v = b := by cases b <;> rfl

/-- All of them; any of them. -/
def all (fs : List (Form A)) : Form A := fs.foldr mkAnd tt
def any (fs : List (Form A)) : Form A := fs.foldr mkOr ff

@[simp] theorem eval_all (v : A → Bool) (fs : List (Form A)) : (all fs).eval v = fs.all (·.eval v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [all, List.foldr_cons, eval_mkAnd, List.all_cons] at *; rw [ih]
@[simp] theorem eval_any (v : A → Bool) (fs : List (Form A)) : (any fs).eval v = fs.any (·.eval v) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [any, List.foldr_cons, eval_mkOr, List.any_cons] at *; rw [ih]

/-- Number of atoms. -/
def size : Form A → Nat
  | tt | ff => 0
  | atom _ => 1
  | and f g | or f g => f.size + g.size
  | not f => f.size

theorem size_mkAnd (f g : Form A) : (mkAnd f g).size ≤ f.size + g.size := by unfold mkAnd; split <;> simp [size]
theorem size_mkOr (f g : Form A) : (mkOr f g).size ≤ f.size + g.size := by unfold mkOr; split <;> simp [size]
theorem size_mkNot (f : Form A) : (mkNot f).size ≤ f.size := by unfold mkNot; split <;> simp [size]

/-- Replaces the atoms already decided by `p`. -/
def reduce (p : A → Option Bool) : Form A → Form A
  | tt => tt
  | ff => ff
  | atom a => match p a with
    | some b => ofBool b
    | none => atom a
  | and f g => mkAnd (f.reduce p) (g.reduce p)
  | or f g => mkOr (f.reduce p) (g.reduce p)
  | not f => mkNot (f.reduce p)

theorem eval_reduce {p : A → Option Bool} {v : A → Bool} (h : ∀ a b, p a = some b → v a = b) (f : Form A) :
    (f.reduce p).eval v = f.eval v := by
  induction f with
  | tt | ff => rfl
  | atom a =>
    simp only [reduce]; split
    · next e => simp [h a _ e]
    · rfl
  | and f g ihf ihg => simp [reduce, eval, ihf, ihg]
  | or f g ihf ihg => simp [reduce, eval, ihf, ihg]
  | not f ih => simp [reduce, eval, ih]

def Has (a : A) : Form A → Prop
  | tt | ff => False
  | atom b => b = a
  | and f g | or f g => f.Has a ∨ g.Has a
  | not f => f.Has a

theorem size_reduce (p : A → Option Bool) (f : Form A) : (f.reduce p).size ≤ f.size := by
  induction f with
  | tt | ff => exact Nat.le_refl _
  | atom a => simp only [reduce]; split <;> simp [size, ofBool]; rename_i b _; cases b <;> simp [size]
  | and f g ihf ihg => exact Nat.le_trans (size_mkAnd _ _) (Nat.add_le_add ihf ihg)
  | or f g ihf ihg => exact Nat.le_trans (size_mkOr _ _) (Nat.add_le_add ihf ihg)
  | not f ih => exact Nat.le_trans (size_mkNot _) ih

theorem size_reduce_lt {p : A → Option Bool} {a : A} (h : p a ≠ none) (f : Form A) (hf : f.Has a) : (f.reduce p).size < f.size := by
  induction f with
  | tt | ff => exact hf.elim
  | atom b =>
    cases hf
    simp only [reduce]; split
    · rename_i c _; cases c <;> simp [size, ofBool]
    · contradiction
  | and f g ihf ihg =>
    have := size_mkAnd (f.reduce p) (g.reduce p)
    have := size_reduce p f; have := size_reduce p g
    rcases hf with h | h
    · have := ihf h; simp only [reduce, size]; omega
    · have := ihg h; simp only [reduce, size]; omega
  | or f g ihf ihg =>
    have := size_mkOr (f.reduce p) (g.reduce p)
    have := size_reduce p f; have := size_reduce p g
    rcases hf with h | h
    · have := ihf h; simp only [reduce, size]; omega
    · have := ihg h; simp only [reduce, size]; omega
  | not f ih => exact Nat.lt_of_le_of_lt (size_mkNot _) (ih hf)

/-- The atom to decide next, and how many atoms compete with it. A part that must hold by itself goes first, the
smallest one. `pos` says whether the formula must be true or false. -/
def pick (pos : Bool) : Form A → Option (A × Nat)
  | tt | ff => none
  | atom a => some (a, 1)
  | not f => f.pick (!pos)
  | and f g => join pos (f.pick pos) (g.pick pos)
  | or f g => join (!pos) (f.pick pos) (g.pick pos)
where
  join (both : Bool) : Option (A × Nat) → Option (A × Nat) → Option (A × Nat)
    | some (a, n), some (b, m) =>
      if both then (if n ≤ m then some (a, n) else some (b, m)) else some (a, n + m)
    | some x, none => some x
    | none, y => y

theorem pick_join {both : Bool} {x y : Option (A × Nat)} {a : A} {n : Nat} (h : pick.join both x y = some (a, n)) :
    (∃ m, x = some (a, m)) ∨ ∃ m, y = some (a, m) := by
  unfold pick.join at h; split at h
  · split at h
    · split at h
      · cases h; exact .inl ⟨_, rfl⟩
      · cases h; exact .inr ⟨_, rfl⟩
    · cases h; exact .inl ⟨_, rfl⟩
  · cases h; exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, h⟩

theorem has_pick {pos : Bool} {f : Form A} {a : A} {n : Nat} (h : f.pick pos = some (a, n)) : f.Has a := by
  induction f generalizing pos n with
  | tt | ff => cases h
  | atom b => cases h; rfl
  | not f ih => exact ih h
  | and f g ihf ihg | or f g ihf ihg =>
    rcases pick_join h with ⟨m, h⟩ | ⟨m, h⟩
    · exact .inl (ihf h)
    · exact .inr (ihg h)

theorem pick_join_none {both : Bool} {x y : Option (A × Nat)} (h : pick.join both x y = none) : x = none ∧ y = none := by
  unfold pick.join at h; split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h
  · exact ⟨rfl, h⟩

/-- Without atoms, the value does not depend on them. -/
theorem eval_of_pick {pos : Bool} {f : Form A} (h : f.pick pos = none) (v w : A → Bool) : f.eval v = f.eval w := by
  induction f generalizing pos with
  | tt | ff => rfl
  | atom b => cases h
  | not f ih => exact congrArg _ (ih h)
  | and f g ihf ihg | or f g ihf ihg =>
    have h := pick_join_none h
    simp only [eval, ihf h.1, ihg h.2]

end Form

/-! ## Theories -/

/-- What the search needs to know about atoms. `Store` is a set of facts, `Env` gives a value to each unknown, and
`solve` decides exactly whether some facts can hold together. -/
structure Theory where
  Atom : Type
  Env : Type
  Store : Type
  eval : Env → Atom → Bool
  /-- The values are in the range of their types. -/
  Good : Env → Prop
  Sat : Env → Store → Prop
  empty : Store
  sat_empty : ∀ ρ, Sat ρ empty
  known : Store → Atom → Option Bool
  known_ok : ∀ {ρ s a b}, Sat ρ s → known s a = some b → eval ρ a = b
  /-- The ways to decide an atom. -/
  split : Store → Atom → List Store
  split_ok : ∀ {ρ s} a, Sat ρ s → ∃ s' ∈ split s a, Sat ρ s'
  split_sub : ∀ {ρ s a s'}, s' ∈ split s a → Sat ρ s' → Sat ρ s
  split_known : ∀ {s a s'}, s' ∈ split s a → known s' a ≠ none
  solve : Store → Option Env
  solve_none : ∀ {s ρ}, solve s = none → Good ρ → ¬ Sat ρ s
  solve_some : ∀ {s ρ}, solve s = some ρ → Good ρ ∧ Sat ρ s

/-- Two kinds of unknowns that do not meet. -/
def Theory.prod (T U : Theory) : Theory where
  Atom := T.Atom ⊕ U.Atom
  Env := T.Env × U.Env
  Store := T.Store × U.Store
  eval ρ := fun | .inl a => T.eval ρ.1 a | .inr a => U.eval ρ.2 a
  Good ρ := T.Good ρ.1 ∧ U.Good ρ.2
  Sat ρ s := T.Sat ρ.1 s.1 ∧ U.Sat ρ.2 s.2
  empty := (T.empty, U.empty)
  sat_empty ρ := ⟨T.sat_empty _, U.sat_empty _⟩
  known s := fun | .inl a => T.known s.1 a | .inr a => U.known s.2 a
  known_ok {ρ s a b} h e := by
    cases a with
    | inl a => exact T.known_ok h.1 e
    | inr a => exact U.known_ok h.2 e
  split s := fun | .inl a => (T.split s.1 a).map (·, s.2) | .inr a => (U.split s.2 a).map (s.1, ·)
  split_ok {ρ s} a h := by
    cases a with
    | inl a => obtain ⟨s', hs, h'⟩ := T.split_ok a h.1; exact ⟨_, List.mem_map.mpr ⟨s', hs, rfl⟩, h', h.2⟩
    | inr a => obtain ⟨s', hs, h'⟩ := U.split_ok a h.2; exact ⟨_, List.mem_map.mpr ⟨s', hs, rfl⟩, h.1, h'⟩
  split_sub {ρ s a s'} h h' := by
    cases a with
    | inl a => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact ⟨T.split_sub ht h'.1, h'.2⟩
    | inr a => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact ⟨h'.1, U.split_sub ht h'.2⟩
  split_known {s a s'} h := by
    cases a with
    | inl a => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact T.split_known ht
    | inr a => obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h; exact U.split_known ht
  solve s := match T.solve s.1, U.solve s.2 with
    | some ρ, some ρ' => some (ρ, ρ')
    | _, _ => none
  solve_none {s ρ} e g h := by
    split at e
    · cases e
    · next hn =>
      cases h1 : T.solve s.1 with
      | none => exact T.solve_none h1 g.1 h.1
      | some ρ1 => cases h2 : U.solve s.2 with
        | none => exact U.solve_none h2 g.2 h.2
        | some ρ2 => exact hn _ _ h1 h2
  solve_some {s ρ} e := by
    split at e
    · next h1 h2 =>
      cases e
      have h1 := T.solve_some h1; have h2 := U.solve_some h2
      exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
    · cases e

/-! ## The search -/

/-- `closed`: the formula is always false. `hit`: an accepted way to make it true. `maybe`: the formula can be true
for the unknowns, but no accepted example was found; these are the facts. -/
inductive Found (S R : Type) where
  | closed
  | hit (r : R)
  | maybe (s : S)

/-- The first `hit`; failing that, the first `maybe`. -/
def Found.first {S R X : Type} (g : X → Found S R) : List X → Found S R
  | [] => .closed
  | x :: xs => match g x with
    | .hit r => .hit r
    | .closed => first g xs
    | .maybe s => match first g xs with
      | .closed => .maybe s
      | y => y

theorem Found.first_closed {S R X : Type} {g : X → Found S R} {xs : List X} (h : first g xs = .closed) : ∀ x ∈ xs, g x = .closed := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    unfold first at h
    cases e : g x with
    | hit r => rw [e] at h; cases h
    | closed =>
      rw [e] at h
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · rw [hy, e]
      · exact ih h y hy
    | maybe s =>
      rw [e] at h; dsimp only at h
      cases k : first g xs <;> rw [k] at h <;> cases h

theorem Found.first_mem {S R X : Type} {g : X → Found S R} {xs : List X} {y : Found S R} (h : first g xs = y) (hy : y ≠ .closed) :
    ∃ x ∈ xs, g x = y := by
  induction xs with
  | nil => exact absurd h.symm hy
  | cons x xs ih =>
    unfold first at h
    have later : first g xs = y → ∃ z ∈ x :: xs, g z = y := fun h => by
      obtain ⟨z, hz, e⟩ := ih h; exact ⟨z, by simp [hz], e⟩
    cases e : g x with
    | hit r => rw [e] at h; exact ⟨x, by simp, e.trans h⟩
    | closed => rw [e] at h; exact later h
    | maybe s =>
      rw [e] at h; dsimp only at h
      cases k : first g xs with
      | closed => rw [k] at h; exact ⟨x, by simp, e.trans h⟩
      | hit r => rw [k] at h; exact later (k.trans h)
      | maybe t => rw [k] at h; exact later (k.trans h)

namespace Theory
variable (T : Theory) {R : Type}

/-- The end of a branch: nothing is left to decide. -/
def leaf (accept : T.Env → Option R) (s : T.Store) : Found T.Store R :=
  match T.solve s with
  | none => .closed
  | some ρ => match accept ρ with
    | some r => .hit r
    | none => .maybe s

/-- `fuel` is enough when it is at least the number of atoms (`search_exact`). -/
def search (accept : T.Env → Option R) : (fuel : Nat) → T.Store → Form T.Atom → Found T.Store R
  | fuel, s, f =>
    let f := f.reduce (T.known s)
    match f.pick true with
    | none => if f.eval (fun _ => false) then T.leaf accept s else .closed
    | some (a, _) => match fuel with
      | 0 => .maybe s
      | fuel + 1 => Found.first (fun s' => if (T.solve s').isNone then .closed else search accept fuel s' f) (T.split s a)

variable {T}

theorem search_closed {accept : T.Env → Option R} {fuel : Nat} {s : T.Store} {f : Form T.Atom} (h : T.search accept fuel s f = .closed)
    {ρ : T.Env} (g : T.Good ρ) (hs : T.Sat ρ s) : f.eval (T.eval ρ) = false := by
  induction fuel generalizing s f with
  | zero =>
    unfold search at h; dsimp only at h
    rw [← Form.eval_reduce (fun a b => T.known_ok hs) f]
    split at h
    · next hp =>
      rw [Form.eval_of_pick hp _ (fun _ => false)]
      split at h
      · unfold leaf at h; split at h
        · next e => exact absurd hs (T.solve_none e g)
        · split at h <;> cases h
      · next e => simpa using e
    · cases h
  | succ fuel ih =>
    unfold search at h; dsimp only at h
    rw [← Form.eval_reduce (fun a b => T.known_ok hs) f]
    split at h
    · next hp =>
      rw [Form.eval_of_pick hp _ (fun _ => false)]
      split at h
      · unfold leaf at h; split at h
        · next e => exact absurd hs (T.solve_none e g)
        · split at h <;> cases h
      · next e => simpa using e
    · next a _ hp =>
      obtain ⟨s', hm, hs'⟩ := T.split_ok a hs
      have h := Found.first_closed h s' hm
      split at h
      · next e => exact absurd hs' (T.solve_none (Option.isNone_iff_eq_none.mp e) g)
      · exact ih h hs'

theorem leaf_hit {accept : T.Env → Option R} {s : T.Store} {r : R} (h : T.leaf accept s = .hit r) :
    ∃ ρ, accept ρ = some r ∧ T.Good ρ ∧ T.Sat ρ s := by
  unfold leaf at h
  cases e : T.solve s with
  | none => rw [e] at h; cases h
  | some ρ =>
    rw [e] at h; dsimp only at h
    cases k : accept ρ with
    | none => rw [k] at h; cases h
    | some r' => rw [k] at h; cases h; exact ⟨ρ, k, T.solve_some e⟩

theorem leaf_maybe {accept : T.Env → Option R} {s s' : T.Store} (h : T.leaf accept s = .maybe s') :
    ∃ ρ, accept ρ = none ∧ T.Good ρ ∧ T.Sat ρ s := by
  unfold leaf at h
  cases e : T.solve s with
  | none => rw [e] at h; cases h
  | some ρ =>
    rw [e] at h; dsimp only at h
    cases k : accept ρ with
    | none => exact ⟨ρ, k, T.solve_some e⟩
    | some r' => rw [k] at h; cases h

/-- At a leaf, the formula is true for every solution of the facts. -/
theorem eval_leaf {s : T.Store} {f : Form T.Atom} (hp : (f.reduce (T.known s)).pick true = none)
    (e : (f.reduce (T.known s)).eval (fun _ => false) = true) {ρ : T.Env} (hs : T.Sat ρ s) : f.eval (T.eval ρ) = true := by
  rw [← Form.eval_reduce (fun a b => T.known_ok hs) f, Form.eval_of_pick hp _ (fun _ => false)]; exact e

theorem search_hit {accept : T.Env → Option R} {fuel : Nat} {s : T.Store} {f : Form T.Atom} {r : R} (h : T.search accept fuel s f = .hit r) :
    ∃ ρ, accept ρ = some r ∧ T.Good ρ ∧ T.Sat ρ s ∧ f.eval (T.eval ρ) = true := by
  induction fuel generalizing s f with
  | zero =>
    unfold search at h; dsimp only at h
    split at h
    · next hp =>
      split at h
      · next e => obtain ⟨ρ, ha, g, hs⟩ := leaf_hit h; exact ⟨ρ, ha, g, hs, eval_leaf hp e hs⟩
      · cases h
    · cases h
  | succ fuel ih =>
    unfold search at h; dsimp only at h
    split at h
    · next hp =>
      split at h
      · next e => obtain ⟨ρ, ha, g, hs⟩ := leaf_hit h; exact ⟨ρ, ha, g, hs, eval_leaf hp e hs⟩
      · cases h
    · obtain ⟨s', hm, h⟩ := Found.first_mem h (by simp)
      split at h
      · cases h
      · obtain ⟨ρ, ha, g, hs, e⟩ := ih h
        have hs := T.split_sub hm hs
        rw [Form.eval_reduce (fun a b => T.known_ok hs)] at e
        exact ⟨ρ, ha, g, hs, e⟩

/-- If every way to make the formula true is accepted, the search never ends in `maybe`. -/
theorem search_exact' {accept : T.Env → Option R} {fuel : Nat} {s : T.Store} {f : Form T.Atom} (hf : (f.reduce (T.known s)).size ≤ fuel)
    (ha : ∀ ρ, T.Good ρ → T.Sat ρ s → f.eval (T.eval ρ) = true → accept ρ ≠ none) (s' : T.Store) : T.search accept fuel s f ≠ .maybe s' := by
  induction fuel generalizing s f with
  | zero =>
    intro h
    unfold search at h; dsimp only at h; split at h
    · next hp =>
      split at h
      · next e => obtain ⟨ρ, hn, g, hs⟩ := leaf_maybe h; exact ha ρ g hs (eval_leaf hp e hs) hn
      · cases h
    · next hp =>
      have := Form.size_reduce_lt (p := fun _ => some true) (by simp) _ (Form.has_pick hp)
      omega
  | succ fuel ih =>
    intro h
    unfold search at h; dsimp only at h; split at h
    · next hp =>
      split at h
      · next e => obtain ⟨ρ, hn, g, hs⟩ := leaf_maybe h; exact ha ρ g hs (eval_leaf hp e hs) hn
      · cases h
    · next a n hp =>
      obtain ⟨t, hm, h⟩ := Found.first_mem h (by simp)
      split at h
      · cases h
      · have := Form.size_reduce_lt (T.split_known hm) _ (Form.has_pick hp)
        refine ih (by omega) (fun ρ g hs e => ?_) h
        have hs := T.split_sub hm hs
        rw [Form.eval_reduce (fun a b => T.known_ok hs)] at e
        exact ha ρ g hs e

theorem search_exact {accept : T.Env → Option R} {fuel : Nat} {s : T.Store} {f : Form T.Atom} (hf : f.size ≤ fuel)
    (ha : ∀ ρ, T.Good ρ → T.Sat ρ s → f.eval (T.eval ρ) = true → accept ρ ≠ none) (s' : T.Store) : T.search accept fuel s f ≠ .maybe s' :=
  search_exact' (Nat.le_trans (Form.size_reduce _ _) hf) ha s'

end Theory
end Tabulean.Guarantees
