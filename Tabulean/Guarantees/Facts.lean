import Tabulean.Guarantees.Solve
import Tabulean.Guarantees.Form

/-! # The theory of one kind of unknown

An unknown has a value or is null. The atoms are "`x` is null" and "`a + k ≤ b`"; the second one is false when a side is
null. `sortTheory` gives the search what it needs: facts, their consequences, and an exact `solve`. -/

namespace Tabulean.Guarantees

variable {P K O : Type}

inductive Atom (P O : Type) where
  | null (i : Nat)
  | le (a : Term P) (o : O) (b : Term P)
  deriving DecidableEq, Repr

structure Env (P : Type) where
  null : Nat → Bool
  val : Nat → P

/-- Is the term null? -/
def Term.isNull (ν : Nat → Bool) : Term P → Bool
  | .var i => ν i
  | .const _ => false

def Term.vars : Term P → List Nat
  | .var i => [i]
  | .const _ => []

theorem Term.mem_vars {t : Term P} {i : Nat} : i ∈ t.vars ↔ t.isVar i = true := by
  cases t <;> simp [vars, isVar]; exact eq_comm

theorem Term.isNull_iff {ν : Nat → Bool} {t : Term P} : t.isNull ν = true ↔ ∃ i, t.isVar i = true ∧ ν i = true := by
  cases t <;> simp [isNull, isVar]

def Con.vars (c : Con P K) : List Nat := c.a.vars ++ c.b.vars

theorem Con.mem_vars {c : Con P K} {i : Nat} : i ∈ c.vars ↔ c.a.isVar i = true ∨ c.b.isVar i = true := by
  simp [vars, Term.mem_vars]

/-- What is known: which unknowns are null, which have a value, and conditions on the values. -/
structure Facts (P K : Type) where
  nulls : List Nat := []
  vals : List Nat := []
  cons : List (Con P K) := []

section
variable [S : Steps P K O]

def Atom.eval (ρ : Env P) : Atom P O → Bool
  | .null i => ρ.null i
  | .le a o b => !a.isNull ρ.null && !b.isNull ρ.null && S.le (S.shift (a.val ρ.val) (S.step o)) (b.val ρ.val)

/-- The condition of an atom, and the opposite one. -/
def posCon (a : Term P) (o : O) (b : Term P) : Con P K := Con.norm ⟨a, S.step o, b⟩
def negCon (a : Term P) (o : O) (b : Term P) : Con P K := Con.norm ⟨b, S.flip o, a⟩

theorem posCon_holds (ρ : Nat → P) (a : Term P) (o : O) (b : Term P) :
    (posCon a o b).holds ρ = S.le (S.shift (a.val ρ) (S.step o)) (b.val ρ) := Con.holds_norm ρ _
theorem negCon_holds (ρ : Nat → P) (a : Term P) (o : O) (b : Term P) :
    (negCon a o b).holds ρ = !S.le (S.shift (a.val ρ) (S.step o)) (b.val ρ) := by
  rw [S.flip_iff, Bool.not_not]; exact Con.holds_norm ρ _

theorem posCon_vars (a : Term P) (o : O) (b : Term P) (i : Nat) :
    (posCon a o b).a.isVar i = true ∨ (posCon a o b).b.isVar i = true ↔ a.isVar i = true ∨ b.isVar i = true := by
  unfold posCon; rw [Con.norm_a, Con.norm_b]
theorem negCon_vars (a : Term P) (o : O) (b : Term P) (i : Nat) :
    (negCon a o b).a.isVar i = true ∨ (negCon a o b).b.isVar i = true ↔ a.isVar i = true ∨ b.isVar i = true := by
  unfold negCon; rw [Con.norm_a, Con.norm_b, or_comm]

namespace Facts

def Sat (ρ : Env P) (s : Facts P K) : Prop :=
  (∀ i ∈ s.nulls, ρ.null i = true) ∧ (∀ i ∈ s.vals, ρ.null i = false) ∧
    ∀ c ∈ s.cons, c.holds ρ.val = true ∧ ∀ i ∈ c.vars, ρ.null i = false

omit S in
/-- `i` is known to have a value. -/
def hasVal (s : Facts P K) (i : Nat) : Bool := s.vals.contains i || s.cons.any fun c => c.vars.contains i

theorem hasVal_ok {ρ : Env P} {s : Facts P K} (h : s.Sat ρ) {i : Nat} (hi : s.hasVal i = true) : ρ.null i = false := by
  simp only [hasVal, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hi
  rcases hi with hi | ⟨c, hc, hi⟩
  · exact h.2.1 i hi
  · exact (h.2.2 c hc).2 i hi

variable [DecidableEq P]

def addCon (s : Facts P K) (c : Con P K) : Facts P K := { s with cons := Con.insert c s.cons }

theorem sat_addCon {ρ : Env P} {s : Facts P K} {c : Con P K} (h : s.Sat ρ) (hc : c.holds ρ.val = true)
    (hv : ∀ i, c.a.isVar i = true ∨ c.b.isVar i = true → ρ.null i = false) : (s.addCon c).Sat ρ := by
  refine ⟨h.1, h.2.1, fun d hd => ?_⟩
  rcases Con.mem_insert hd with rfl | hd
  · exact ⟨hc, fun i hi => hv i (Con.mem_vars.mp hi)⟩
  · exact h.2.2 d hd

theorem insert_implies (c : Con P K) (cs : List (Con P K)) : (Con.insert c cs).any (·.implies c) = true := by
  unfold Con.insert; split
  · assumption
  · exact List.any_eq_true.mpr ⟨c, by simp, Con.implies_refl c⟩

/-- Every fact of `cs` follows from a fact of `insert c cs`, which mentions the same unknowns. -/
theorem insert_covers {c d : Con P K} {cs : List (Con P K)} (hd : d ∈ cs) : ∃ e ∈ Con.insert c cs, e.implies d = true := by
  unfold Con.insert; split
  · exact ⟨d, hd, Con.implies_refl d⟩
  · cases h : c.implies d with
    | true => exact ⟨c, by simp, h⟩
    | false => exact ⟨d, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd, by simp [h]⟩), Con.implies_refl d⟩

theorem sat_of_addCon {ρ : Env P} {s : Facts P K} {c : Con P K} (h : (s.addCon c).Sat ρ) : s.Sat ρ := by
  refine ⟨h.1, h.2.1, fun d hd => ?_⟩
  obtain ⟨e, he, hi⟩ := insert_covers (c := c) hd
  have := h.2.2 e he
  exact ⟨Con.holds_of_implies hi this.1, fun i hm => this.2 i (Con.mem_vars.mpr (Con.implies_vars hi i (Con.mem_vars.mp hm)))⟩

/-- What the facts say about an atom. -/
def known (s : Facts P K) : Atom P O → Option Bool
  | .null i => if s.nulls.contains i then some true else if s.hasVal i then some false else none
  | .le a o b =>
    if a.isNull s.nulls.contains || b.isNull s.nulls.contains then some false
    else if s.cons.any (·.implies (posCon a o b)) then some true
    else if s.cons.any (·.implies (negCon a o b)) then some false
    else none

theorem known_ok {ρ : Env P} {s : Facts P K} {a : Atom P O} {b : Bool} (h : s.Sat ρ) (e : s.known a = some b) : a.eval ρ = b := by
  have nul : ∀ t : Term P, t.isNull s.nulls.contains = true → t.isNull ρ.null = true := fun t ht => by
    obtain ⟨i, hi, hn⟩ := Term.isNull_iff.mp ht
    exact Term.isNull_iff.mpr ⟨i, hi, h.1 i (List.contains_iff_mem.mp hn)⟩
  have val : ∀ {c d : Con P K}, c ∈ s.cons → c.implies d = true →
      d.holds ρ.val = true ∧ d.a.isNull ρ.null = false ∧ d.b.isNull ρ.null = false := fun {c d} hc hi => by
    have := h.2.2 c hc
    have nn : ∀ t : Term P, (∀ i, t.isVar i = true → d.a.isVar i = true ∨ d.b.isVar i = true) → t.isNull ρ.null = false := fun t ht => by
      rw [← Bool.not_eq_true, Term.isNull_iff]
      rintro ⟨i, hi', hn⟩
      rw [this.2 i (Con.mem_vars.mpr (Con.implies_vars hi i (ht i hi')))] at hn; cases hn
    exact ⟨Con.holds_of_implies hi this.1, nn _ fun i => .inl, nn _ fun i => .inr⟩
  have pull : ∀ (a b : Term P), (∀ i, a.isVar i = true ∨ b.isVar i = true → ρ.null i = false) → a.isNull ρ.null = false ∧ b.isNull ρ.null = false := by
    intro a b hh
    constructor <;> (rw [← Bool.not_eq_true, Term.isNull_iff]; rintro ⟨i, hi', hn⟩; rw [hh i (by simp [hi'])] at hn; cases hn)
  cases a with
  | null i =>
    simp only [known] at e; split at e
    · next hi => cases e; exact h.1 i (List.contains_iff_mem.mp hi)
    · split at e
      · next hi => cases e; exact hasVal_ok h hi
      · cases e
  | le a o c =>
    simp only [known] at e; split at e
    · next hi =>
      cases e
      rcases (Bool.or_eq_true _ _).mp hi with hi | hi <;> simp [Atom.eval, nul _ hi]
    · split at e
      · next hi =>
        cases e
        obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp hi
        have v := val hd hi
        have n := pull a c fun i hi' => by
          have := (h.2.2 d hd).2 i (Con.mem_vars.mpr (Con.implies_vars hi i ((posCon_vars a o c i).mpr hi'))); exact this
        have v := v.1; rw [posCon_holds] at v
        simp [Atom.eval, n, v]
      · split at e
        · next hi =>
          cases e
          obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp hi
          have v := (val hd hi).1
          rw [negCon_holds, Bool.not_eq_true'] at v
          simp [Atom.eval, v]
        · cases e

/-- The ways to decide an atom. -/
def split (s : Facts P K) : Atom P O → List (Facts P K)
  | .null i => [{ s with vals := i :: s.vals }, { s with nulls := i :: s.nulls }]
  | .le a o b => s.addCon (posCon a o b) :: s.addCon (negCon a o b) :: (a.vars ++ b.vars).map fun i => { s with nulls := i :: s.nulls }

theorem split_ok {ρ : Env P} {s : Facts P K} (a : Atom P O) (h : s.Sat ρ) : ∃ s' ∈ s.split a, s'.Sat ρ := by
  have addNull : ∀ i, ρ.null i = true → Sat ρ { s with nulls := i :: s.nulls } := fun i hi =>
    ⟨fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hi) (h.1 j), h.2⟩
  cases a with
  | null i =>
    cases hi : ρ.null i with
    | true => exact ⟨_, by simp [split], addNull i hi⟩
    | false => exact ⟨_, List.mem_cons_self, h.1, fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hi) (h.2.1 j), h.2.2⟩
  | le a o b =>
    by_cases hn : ∃ i ∈ a.vars ++ b.vars, ρ.null i = true
    · obtain ⟨i, hi, hn⟩ := hn
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)), addNull i hn⟩
    · have hv : ∀ i, a.isVar i = true ∨ b.isVar i = true → ρ.null i = false := fun i hi => by
        rw [← Bool.not_eq_true]; exact fun k => hn ⟨i, by simpa [Term.mem_vars] using hi, k⟩
      cases e : S.le (S.shift (a.val ρ.val) (S.step o)) (b.val ρ.val) with
      | true =>
        exact ⟨_, List.mem_cons_self, sat_addCon h (by rw [posCon_holds, e]) fun i hi => hv i ((posCon_vars a o b i).mp hi)⟩
      | false =>
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          sat_addCon h (by rw [negCon_holds, e]; rfl) fun i hi => hv i ((negCon_vars a o b i).mp hi)⟩

theorem split_sub {ρ : Env P} {s s' : Facts P K} {a : Atom P O} (hm : s' ∈ s.split a) (h : s'.Sat ρ) : s.Sat ρ := by
  have dropNull : ∀ i, Sat ρ { s with nulls := i :: s.nulls } → s.Sat ρ := fun i h =>
    ⟨fun j hj => h.1 j (List.mem_cons_of_mem _ hj), h.2⟩
  cases a with
  | null i =>
    simp only [split, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨h.1, fun j hj => h.2.1 j (List.mem_cons_of_mem _ hj), h.2.2⟩
    · exact dropNull i h
  | le a o b =>
    simp only [split, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨i, _, rfl⟩
    · exact sat_of_addCon h
    · exact sat_of_addCon h
    · exact dropNull i h

theorem split_known {s s' : Facts P K} {a : Atom P O} (hm : s' ∈ s.split a) : s'.known a ≠ none := by
  cases a with
  | null i =>
    simp only [split, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [known]; split
      · simp
      · simp [hasVal]
    · simp [known]
  | le a o b =>
    simp only [split, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨i, hi, rfl⟩
    · simp only [known]; split
      · simp
      · simp [addCon, insert_implies]
    · simp only [known]; split
      · simp
      · split
        · simp
        · simp [addCon, insert_implies]
    · have : (a.isNull (i :: s.nulls).contains || b.isNull (i :: s.nulls).contains) = true := by
        rw [Bool.or_eq_true, Term.isNull_iff, Term.isNull_iff]
        rcases List.mem_append.mp hi with hi | hi
        · exact .inl ⟨i, Term.mem_vars.mp hi, by simp⟩
        · exact .inr ⟨i, Term.mem_vars.mp hi, by simp⟩
      simp only [known, this]; simp

omit S [DecidableEq P] in
/-- The unknowns with conditions, once each. -/
def unknowns (s : Facts P K) : List Nat := (s.cons.flatMap Con.vars).eraseDups

/-- Values for everything, if the facts can hold together. -/
def solve (lo pref : Nat → P) (hi : Nat → Option P) (s : Facts P K) : Option (Env P) :=
  if s.nulls.any s.hasVal then none else
    let xs := s.unknowns
    let tops := xs.filterMap fun i => (hi i).map fun h => (⟨.var i, S.zero, .const h⟩ : Con P K)
    (Guarantees.solve lo pref xs (Con.insertAll tops s.cons)).map fun ρ => ⟨s.nulls.contains, ρ⟩

/-- Every value is in the range of its unknown. -/
def Good (lo : Nat → P) (hi : Nat → Option P) (ρ : Env P) : Prop :=
  ∀ i, S.le (lo i) (ρ.val i) = true ∧ ∀ h, hi i = some h → S.le (ρ.val i) h = true

omit [DecidableEq P] in
theorem mem_unknowns {s : Facts P K} {i : Nat} : i ∈ s.unknowns ↔ ∃ c ∈ s.cons, i ∈ c.vars := by
  simp [unknowns, List.mem_eraseDups]

theorem solve_none {lo pref : Nat → P} {hi : Nat → Option P} {s : Facts P K} {ρ : Env P} (e : s.solve lo pref hi = none)
    (g : Good lo hi ρ) : ¬ s.Sat ρ := by
  intro h
  unfold solve at e; split at e
  · next hc =>
    obtain ⟨i, hi, hv⟩ := List.any_eq_true.mp hc
    have := h.1 i hi
    rw [hasVal_ok h hv] at this; cases this
  · refine solve_sound (Option.map_eq_none_iff.mp e) ρ.val (fun i => (g i).1) (Con.holds_insertAll.mpr ⟨fun c hc => ?_, fun c hc => (h.2.2 c hc).1⟩)
    obtain ⟨i, _, hc⟩ := List.mem_filterMap.mp hc
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hc
    show S.le (S.shift (ρ.val i) S.zero) t = true
    rw [S.shift_zero]; exact (g i).2 t ht

theorem solve_some {lo pref : Nat → P} {hi : Nat → Option P} {s : Facts P K} {ρ : Env P} (e : s.solve lo pref hi = some ρ)
    (hp : ∀ i, S.le (lo i) (pref i) = true ∧ ∀ h, hi i = some h → S.le (pref i) h = true) : Good lo hi ρ ∧ s.Sat ρ := by
  unfold solve at e; split at e
  · cases e
  · next hc =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    have scope : Scoped s.unknowns (Con.insertAll (s.unknowns.filterMap fun i => (hi i).map fun h => (⟨.var i, S.zero, .const h⟩ : Con P K)) s.cons) := by
      intro d hd i hi'
      rcases Con.mem_insertAll hd with hd | ⟨c, hc, rfl⟩
      · exact mem_unknowns.mpr ⟨d, hd, Con.mem_vars.mpr hi'⟩
      · rw [Con.norm_a, Con.norm_b] at hi'
        obtain ⟨j, hj, hc⟩ := List.mem_filterMap.mp hc
        obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp hc
        have : j = i := by simpa [Term.isVar] using hi'
        exact this ▸ hj
    obtain ⟨hl, hs⟩ := solve_complete hv scope fun i => (hp i).1
    obtain ⟨ht, hs⟩ := Con.holds_insertAll.mp hs
    have free : ∀ i, s.hasVal i = true → s.nulls.contains i = false := fun i hi' => by
      rw [← Bool.not_eq_true]; intro hn
      exact hc (List.any_eq_true.mpr ⟨i, List.contains_iff_mem.mp hn, hi'⟩)
    refine ⟨fun i => ⟨hl i, fun t ht' => ?_⟩, fun i hi' => List.contains_iff_mem.mpr hi', fun i hi' => free i ?_, fun c hc => ⟨hs c hc, fun i hi' => free i ?_⟩⟩
    · by_cases hx : i ∈ s.unknowns
      · have := ht ⟨.var i, S.zero, .const t⟩ (List.mem_filterMap.mpr ⟨i, hx, by rw [ht']; rfl⟩)
        have this : S.le (S.shift (v i) S.zero) t = true := this
        rw [S.shift_zero] at this; exact this
      · show S.le (v i) t = true
        rw [solve_outside hv hx]; exact (hp i).2 t ht'
    · simp [hasVal, hi']
    · simp only [hasVal, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]; exact .inr ⟨c, hc, hi'⟩

end Facts

/-- The theory of unknowns that go from `lo i` to `hi i`. `pref i` is the value shown when nothing else is asked. -/
def sortTheory [DecidableEq P] (lo pref : Nat → P) (hi : Nat → Option P)
    (hp : ∀ i, S.le (lo i) (pref i) = true ∧ ∀ h, hi i = some h → S.le (pref i) h = true) : Theory where
  Atom := Atom P O
  Env := Env P
  Store := Facts P K
  eval := Atom.eval
  Good := Facts.Good lo hi
  Sat := Facts.Sat
  empty := {}
  sat_empty _ := ⟨by simp, by simp, by simp⟩
  known := Facts.known
  known_ok := Facts.known_ok
  split := Facts.split
  split_ok := Facts.split_ok
  split_sub := Facts.split_sub
  split_known := Facts.split_known
  solve := Facts.solve lo pref hi
  solve_none := Facts.solve_none
  solve_some e := Facts.solve_some e hp

end
end Tabulean.Guarantees
