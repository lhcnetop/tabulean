import Tabulean.Guarantees.Compile

/-! # Missing cases

`caseEngine.check` compares the cases of a pipeline with what is assumed about the data:
* `complete`: every row that meets the assumptions falls in a case, whatever the data;
* `missing`: here is a row that meets them and falls in none;
* `possiblyMissing`: neither could be shown. It only happens when a condition uses something the engine does not look
  into (`Exact`).

The conditions are the same `Expr` that run on the data. -/

namespace Tabulean.Guarantees

abbrev Pred (σ : Schema) := Expr σ .bool

variable {σ : Schema}

/-- The row satisfies every assumption. A null condition does not hold. -/
def Meets (assumptions : List (Pred σ)) (r : Row σ) : Prop := ∀ e ∈ assumptions, e.holds r = true

/-- The row falls in some case. -/
def Covered (cases : List (Pred σ)) (r : Row σ) : Prop := ∃ c ∈ cases, c.holds r = true

/-! ## Conditions as formulas -/

/-- When the condition is true. -/
def truth (e : Pred σ) (u : Table σ) : Form2 × Table σ :=
  let A := comp e u
  match A.1.parts with
  | some p => (p.1, A.2)
  | none => let i := intern e A.2; (.atom (.inl (.le (.const 1) 0 (.var i.1))), i.2)

theorem truth_sub (e : Pred σ) (u : Table σ) : u <+: (truth e u).2 := by
  unfold truth; dsimp only; split
  · exact comp_sub e u
  · exact (comp_sub e u).trans (intern_sub _ _)

theorem truth_ok (e : Pred σ) (u : Table σ) {r : Row σ} {ρ : Env2} (h : Agree r (truth e u).2 ρ) :
    (truth e u).1.ev ρ = e.holds r := by
  unfold truth at h ⊢
  cases hp : (comp e u).1.parts with
  | some p => simp only [hp] at h ⊢; exact (Cases.parts_ok (v := e.eval r) hp (comp_ok e u h)).1
  | none =>
    simp only [hp] at h ⊢
    have := intern_ok e (comp e u).2 h
    generalize (intern e (comp e u).2).1 = i at this
    simp only [unk, reduceCtorEq, ite_false, Tm.eval, Lin.vars, Lin.val, at_, pt, Option.toList, List.append_nil, List.any_cons,
      List.any_nil, Bool.or_false] at this
    simp only [Form2.ev, Form.eval_atom, evalAtom, Atom.eval, Term.isNull, Term.val, Expr.holds]
    show (!false && !ρ.1.null i && decide (1 + 0 ≤ ρ.1.val i)) = _
    cases hn : ρ.1.null i <;> rw [hn] at this
    · cases hv : e.eval r with
      | none => rw [hv] at this; cases this
      | some b =>
        rw [hv] at this
        simp only [Option.map, Bool.false_eq_true, ite_false, Option.some.injEq, point, num, Pt.int.injEq] at this
        cases b
        · simp only [cond] at this; have : ¬ (1 + 0 ≤ ρ.1.val i) := by omega
          rw [decide_eq_false this]; rfl
        · simp only [cond] at this; have : 1 + 0 ≤ ρ.1.val i := by omega
          rw [decide_eq_true this]; rfl
    · cases hv : e.eval r with
      | none => rfl
      | some b => rw [hv] at this; cases this

def truths : List (Pred σ) → Table σ → List Form2 × Table σ
  | [], u => ([], u)
  | e :: es, u => let f := truth e u; let fs := truths es f.2; (f.1 :: fs.1, fs.2)

theorem truths_sub (es : List (Pred σ)) (u : Table σ) : u <+: (truths es u).2 := by
  induction es generalizing u with
  | nil => exact List.prefix_rfl
  | cons e es ih => exact (truth_sub e u).trans (ih _)

theorem truths_ok (es : List (Pred σ)) (u : Table σ) {r : Row σ} {ρ : Env2} (h : Agree r (truths es u).2 ρ) :
    (truths es u).1.map (·.ev ρ) = es.map (·.holds r) := by
  induction es generalizing u with
  | nil => rfl
  | cons e es ih => simp only [truths, List.map_cons]; rw [truth_ok e u (h.mono (truths_sub es _)), ih _ h]

/-- The row meets `as` and falls in none of `cs`. -/
def gapForm (as cs : List (Pred σ)) (u : Table σ) : Form2 × Table σ :=
  let A := truths as u
  let C := truths cs A.2
  (.mkAnd (.all A.1) (.mkNot (.any C.1)), C.2)

def isGap (as cs : List (Pred σ)) (r : Row σ) : Bool := as.all (·.holds r) && !cs.any (·.holds r)

theorem isGap_iff {as cs : List (Pred σ)} {r : Row σ} : isGap as cs r = true ↔ Meets as r ∧ ¬ Covered cs r := by
  simp [isGap, Meets, Covered]

theorem gapForm_ok (as cs : List (Pred σ)) (u : Table σ) {r : Row σ} {ρ : Env2} (h : Agree r (gapForm as cs u).2 ρ) :
    (gapForm as cs u).1.ev ρ = isGap as cs r := by
  have hc := truths_ok cs _ h
  have ha := truths_ok as u (h.mono (truths_sub cs _))
  simp only [gapForm, Form2.ev, Form.eval_mkAnd, Form.eval_all, Form.eval_mkNot, Form.eval_any, isGap]
  have e1 : (truths as u).1.all (Form.eval (evalAtom ρ)) = as.all (·.holds r) := by
    have := congrArg (·.all id) ha; simpa [List.all_map, Function.comp_def] using this
  have e2 : (truths cs (truths as u).2).1.any (Form.eval (evalAtom ρ)) = cs.any (·.holds r) := by
    have := congrArg (·.any id) hc; simpa [List.any_map, Function.comp_def] using this
  rw [e1, e2]

/-! ## The unknowns and their ranges -/

/-- The value shown when nothing is asked of it: the first day of 2026 for a timestamp or a `date`, midnight for a `time`, zero for the others. -/
def preferred : DType → Int
  | .timestamp => 1767225600000000
  | .timestampMs => 1767225600000
  | .timestampNs => 1767225600000000000
  | .date => 20454
  | _ => 0

theorem preferred_ok (t : DType) : lowest t ≤ preferred t ∧ preferred t ≤ highest t := by
  cases t
  case decimal => show (-2 ^ 63 : Int) ≤ 0 ∧ (0 : Int) ≤ 2 ^ 63 - 1; decide
  case decimal128 => show (-2 ^ 127 : Int) ≤ 0 ∧ (0 : Int) ≤ 2 ^ 127 - 1; decide
  all_goals decide

def typeAt (u : Table σ) (i : Nat) : DType := (u[i]?.map (·.1)).getD .bool

/-- The theory of the unknowns of a table. -/
def theory (u : Table σ) : Theory :=
  (sortTheory (P := Int) (fun i => lowest (typeAt u i)) (fun i => preferred (typeAt u i)) (fun i => some (highest (typeAt u i)))
    fun i => ⟨decide_eq_true (preferred_ok _).1, fun h e => by cases e; exact decide_eq_true (preferred_ok _).2⟩).prod
  (sortTheory (P := String) (fun _ => "") (fun _ => "") (fun _ => none) fun _ => ⟨by decide, fun h e => by cases e⟩)

theorem eval_theory (u : Table σ) (ρ : Env2) (f : Form2) : f.eval ((theory u).eval ρ) = f.ev ρ := by
  have : (theory u).eval ρ = evalAtom ρ := by funext a; cases a <;> rfl
  exact congrArg (Form.eval · f) this

/-- The values of the unknowns on a row. -/
def envOf (u : Table σ) (r : Row σ) : Env2 :=
  let v i := u[i]?.bind fun x => pt x.2 r
  (⟨fun i => (v i).isNone, fun i => match v i with | some (.int n) => n | _ => lowest (typeAt u i)⟩,
   ⟨fun i => (v i).isNone, fun i => match v i with | some (.str s) => s | _ => ""⟩)

theorem unk_utf8 (i : Nat) : unk .utf8 i = .str (.var i) := rfl
theorem unk_num {t : DType} (h : t ≠ .utf8) (i : Nat) : unk t i = .int { pos := some i } := by unfold unk; rw [ite_eq_right h]

theorem eval_unk {t : DType} (h : t ≠ .utf8) (i : Nat) (ρ : Env2) :
    (unk t i).eval ρ = if ρ.1.null i then none else some (.int (ρ.1.val i)) := by
  rw [unk_num h]; simp [Tm.eval, Lin.vars, Lin.val, at_]

theorem agree_envOf (u : Table σ) (r : Row σ) : Agree r u (envOf u r) := by
  rintro i ⟨t, e⟩ hx
  by_cases h : t = .utf8
  · subst h
    simp only [unk_utf8, Tm.eval, envOf, Term.isNull, Term.val, hx, Option.bind_some, pt]
    cases e.eval r <;> rfl
  · rw [eval_unk h]
    simp only [envOf, hx, Option.bind_some, pt]
    cases e.eval r with
    | none => rfl
    | some v => simp only [Option.map, point_num h]; rfl

theorem good_envOf (u : Table σ) (r : Row σ) : (theory u).Good (envOf u r) := by
  refine ⟨fun i => ?_, fun i => ⟨?_, fun h e => by cases e⟩⟩
  · have key : lowest (typeAt u i) ≤ (envOf u r).1.val i ∧ (envOf u r).1.val i ≤ highest (typeAt u i) := by
      have lo : lowest (typeAt u i) ≤ lowest (typeAt u i) ∧ lowest (typeAt u i) ≤ highest (typeAt u i) :=
        ⟨Int.le_refl _, Int.le_trans (preferred_ok _).1 (preferred_ok _).2⟩
      simp only [envOf]
      cases hx : u[i]? with
      | none => exact lo
      | some x =>
        obtain ⟨t, e⟩ := x
        simp only [Option.bind_some, pt]
        cases e.eval r with
        | none => exact lo
        | some v =>
          by_cases h : t = .utf8
          · subst h; exact lo
          · simp only [Option.map, point_num h, typeAt, hx, Option.getD]; exact num_range t v
    exact ⟨decide_eq_true key.1, fun h e => by cases e; exact decide_eq_true key.2⟩
  · show (!decide ((envOf u r).2.val i < "")) = true
    have : ¬ (envOf u r).2.val i < "" := by
      rw [lt_iff_bytes]; exact List.not_lt_nil _
    simp [this]

/-! ## The search, on rows -/

/-- Looks for a row that makes `f` true. -/
def find {R : Type} (u : Table σ) (accept : Env2 → Option R) (f : Form2) : Found (theory u).Store R :=
  (theory u).search accept f.size (theory u).empty f

theorem find_closed {R : Type} {u : Table σ} {accept : Env2 → Option R} {f : Form2} (h : find u accept f = .closed) (r : Row σ) :
    f.ev (envOf u r) = false := by
  have := Theory.search_closed h (good_envOf u r) ((theory u).sat_empty _)
  rwa [eval_theory] at this

theorem find_hit {R : Type} {u : Table σ} {accept : Env2 → Option R} {f : Form2} {x : R} (h : find u accept f = .hit x) :
    ∃ ρ, accept ρ = some x := by obtain ⟨ρ, h, _⟩ := Theory.search_hit h; exact ⟨ρ, h⟩

/-- A row with the given value in each column. -/
def mkRow : (σ : Schema) → ({t : DType} → Idx σ t → Option t.Val) → Row σ
  | [], _ => ()
  | _ :: σ, f => (f .here, mkRow σ fun i => f (.there i))

theorem getIdx_mkRow {t : DType} (i : Idx σ t) (f : {t : DType} → Idx σ t → Option t.Val) : (mkRow σ f).getIdx i = f i := by
  induction i with
  | here => rfl
  | there i ih => exact ih _

/-- The value of an unknown, back in its type. -/
def valOf (t : DType) (i : Nat) (ρ : Env2) : Option t.Val :=
  match t with
  | .utf8 => if ρ.2.null i then none else some (ρ.2.val i)
  | t => if ρ.1.null i then none else some (ofNum t (ρ.1.val i))

/-- The row whose columns have the values of the unknowns. A column in no condition has the preferred value. -/
def rowOf (u : Table σ) (ρ : Env2) : Row σ :=
  mkRow σ fun {t} c =>
    let i := u.findIdx fun x => same x.2 (.col c)
    if i < u.length then valOf t i ρ else some (ofNum t (preferred t))

/-- A row in no case, checked by running the conditions. -/
def acceptGap (as cs : List (Pred σ)) (u : Table σ) (ρ : Env2) : Option (Row σ) :=
  let r := rowOf u ρ
  if isGap as cs r then some r else none

theorem acceptGap_ok {as cs : List (Pred σ)} {u : Table σ} {ρ : Env2} {r : Row σ} (h : acceptGap as cs u ρ = some r) : isGap as cs r = true := by
  unfold acceptGap at h; dsimp only at h; split at h
  · next e => cases h; exact e
  · cases h

/-- Does some row meet `as` and fall in none of `cs`? -/
def findGap (as cs : List (Pred σ)) : Found (theory (gapForm as cs []).2).Store (Row σ) :=
  find (gapForm as cs []).2 (acceptGap as cs (gapForm as cs []).2) (gapForm as cs []).1

theorem findGap_closed {as cs : List (Pred σ)} (h : findGap as cs = .closed) (r : Row σ) (m : Meets as r) : Covered cs r := by
  have := find_closed h r
  rw [gapForm_ok as cs [] (agree_envOf _ r), ← Bool.not_eq_true, isGap_iff] at this
  exact Classical.byContradiction fun n => this ⟨m, n⟩

theorem findGap_hit {as cs : List (Pred σ)} {r : Row σ} (h : findGap as cs = .hit r) : Meets as r ∧ ¬ Covered cs r := by
  obtain ⟨ρ, h⟩ := find_hit h; exact isGap_iff.mp (acceptGap_ok h)

/-! ## When the answer is exact -/

/-- Every unknown is a column, and none appears twice. -/
structure OnlyCols (u : Table σ) : Prop where
  col : ∀ x ∈ u, ∃ c : Idx σ x.1, x.2 = .col c
  once : ∀ (i j : Nat) (x y : (t : DType) × Expr σ t), i < j → u[i]? = some x → u[j]? = some y → same x.2 y.2 = false

theorem OnlyCols.nil : OnlyCols ([] : Table σ) := ⟨by simp, by simp⟩

theorem OnlyCols.intern {u : Table σ} (h : OnlyCols u) {t : DType} (c : Idx σ t) : OnlyCols (intern (.col c) u).2 := by
  unfold Guarantees.intern; dsimp only; split
  · exact h
  · next hn =>
    have fresh : ∀ x ∈ u, same x.2 (.col c) = false := by
      have : u.findIdx (fun x => same x.2 (.col c)) = u.length := Nat.le_antisymm List.findIdx_le_length (Nat.le_of_not_lt hn)
      simpa using List.findIdx_eq_length.mp this
    refine ⟨fun x hx => ?_, fun i j x y hij hx hy => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact h.col x hx
      · cases List.mem_singleton.mp hx; exact ⟨c, rfl⟩
    · have hj := (List.getElem?_eq_some_iff.mp hy).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hj
      rw [List.getElem?_append_left (by omega)] at hx
      by_cases k : j < u.length
      · rw [List.getElem?_append_left k] at hy; exact h.once i j x y hij hx hy
      · obtain rfl : j = u.length := by omega
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy; exact fresh x (List.mem_of_getElem? hx)

theorem point_valOf {u : Table σ} {ρ : Env2} (g : (theory u).Good ρ) {i : Nat} {x : (t : DType) × Expr σ t} (hx : u[i]? = some x) :
    (valOf x.1 i ρ).map (point x.1) = (unk x.1 i).eval ρ := by
  obtain ⟨t, e⟩ := x
  by_cases h : t = .utf8
  · subst h; simp only [valOf, unk_utf8, Tm.eval, Term.isNull, Term.val]; by_cases k : ρ.2.null i = true <;> simp only [k] <;> rfl
  · rw [eval_unk h]
    have r := g.1 i
    simp only [typeAt, hx, Option.map, Option.getD] at r
    have e : valOf t i ρ = if ρ.1.null i then none else some (ofNum t (ρ.1.val i)) := by cases t <;> first | rfl | exact absurd rfl h
    dsimp only
    rw [e]; split
    · rfl
    · simp only [Option.map, point_num h, num_ofNum t h _ (of_decide_eq_true r.1) (of_decide_eq_true (r.2 _ rfl))]

theorem agree_rowOf {u : Table σ} (h : OnlyCols u) {ρ : Env2} (g : (theory u).Good ρ) : Agree (rowOf u ρ) u ρ := by
  intro i x hx
  obtain ⟨hi, hm⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨c, hc⟩ := h.col x (List.mem_of_getElem? hx)
  have at_ : u.findIdx (fun y => same y.2 (.col c)) = i := by
    rw [List.findIdx_eq hi]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hm, hc]; simp [same]
    · rw [← hc]; exact h.once j i _ x hj (List.getElem?_eq_getElem _) hx
  rw [← point_valOf g hx, pt, hc]
  simp only [Expr.eval, rowOf, getIdx_mkRow, at_, ite_eq_left hi]

/-- The engine sees the whole condition: its only unknowns are columns. -/
def Exact (e : Pred σ) : Prop := ∀ u : Table σ, OnlyCols u → OnlyCols (truth e u).2

theorem onlyCols_truths {es : List (Pred σ)} (h : ∀ e ∈ es, Exact e) {u : Table σ} (hu : OnlyCols u) : OnlyCols (truths es u).2 := by
  induction es generalizing u with
  | nil => exact hu
  | cons e es ih => exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) (h e List.mem_cons_self u hu)

theorem findGap_exact {as cs : List (Pred σ)} (h : ∀ e ∈ as ++ cs, Exact e) (s : (theory (gapForm as cs []).2).Store) : findGap as cs ≠ .maybe s := by
  have hu : OnlyCols (gapForm as cs []).2 :=
    onlyCols_truths (fun e he => h e (List.mem_append.mpr (.inr he)))
      (onlyCols_truths (fun e he => h e (List.mem_append.mpr (.inl he))) OnlyCols.nil)
  refine Theory.search_exact (Nat.le_refl _) (fun ρ g _ e => ?_) s
  have e := (eval_theory _ ρ _).symm.trans e
  rw [gapForm_ok as cs [] (agree_rowOf hu g)] at e
  simp [acceptGap, e]

/-! Which conditions are exact: columns, constants, `a - b` and `total_days` of two columns, sums with a constant,
comparisons, `is_in`, `is_null`, `is_nan`, `fill_null`, `when/then`, and `&`, `|`, `~` of them. A comparison may have two
unknowns in all: `a - b <= 30`, `a < b + 2`, but not `a - b < c`. -/

/-- How many unknowns a value may have: none, one, `x - y`, or the days of `x - y`. -/
inductive Kind where
  | const | one | diff | days
  deriving DecidableEq, Repr

def Kind.max : Kind → Kind → Kind
  | .days, _ | _, .days => .days
  | .diff, _ | _, .diff => .diff
  | .one, _ | _, .one => .one
  | .const, .const => .const

/-- Can the two be compared? -/
def Kind.fits : Kind → Kind → Bool
  | .const, _ | _, .const | .one, .one => true
  | _, _ => false

/-- The kind of a sum, and of a difference. -/
def Kind.add : Kind → Kind → Option Kind
  | .days, _ | _, .days => none
  | .const, k | k, .const => some k
  | _, _ => none
def Kind.sub : Kind → Kind → Option Kind
  | .days, _ | _, .days => none
  | k, .const => some k
  | .const, _ | .one, .one => some .diff
  | _, _ => none

def Kind.arith {t u v : DType} {f : t.Val → u.Val → Option v.Val} : Tag2 f → Kind → Kind → Option Kind
  | .add64, a, b | .add32, a, b => a.add b
  | .sub64, a, b | .sub32, a, b => a.sub b
  | .totalDays, a, b => (a.sub b).map fun _ => .days
  | .mul64, _, _ | .mul32, _, _ => none

/-- Is there a rule for the function? -/
def hasRule {t u : DType} {f : t.Val → Option u.Val} : Option (Tag1 f) → Bool
  | some (.isIn _) | some .isNaN | some .isNotNaN => true
  | _ => false

/-- The kind of an expression; `none` if a step of it has no rule. -/
def kindOf : {t : DType} → Expr σ t → Option Kind
  | _, .col _ => some .one
  | _, .lit _ => some .const
  | _, .cmp _ _ _ _ a b => match kindOf a, kindOf b with
    | some j, some k => if j.fits k then some .const else none
    | _, _ => none
  | _, .and a b | _, .or a b => match kindOf a, kindOf b with
    | some _, some _ => some .const
    | _, _ => none
  | _, .fillNull a b => match kindOf a, kindOf b with
    | some j, some k => some (j.max k)
    | _, _ => none
  | _, .isNull a => (kindOf a).map fun _ => .const
  | _, .cond c a b => match kindOf c, kindOf a, kindOf b with
    | some _, some j, some k => some (j.max k)
    | _, _, _ => none
  | _, .map (t := t) _ _ a => if t = .bool then (kindOf a).map fun _ => .const else none
  | _, .mapK (t := t) _ _ K a =>
    if t = .bool ∨ hasRule K.tag = true then (kindOf a).map fun _ => .const
    else none
  | _, .zipK _ _ K a b => match K.tag, kindOf a, kindOf b with
    | some T, some j, some k => Kind.arith T j k
    | _, _, _ => none
  | _, .zip .. | _, .zipOpt .. => none

/-- The engine has a rule for each step of the expression. -/
def handled {t : DType} (e : Expr σ t) : Bool := (kindOf e).isSome

/-- The value is of the kind. -/
def Kind.Has : Kind → Tm → Prop
  | .days, _ => True
  | _, .days _ => False
  | .const, .int l => l.pos = none ∧ l.neg = none
  | .one, .int l => l.neg = none
  | _, _ => True

def Of (k : Kind) (S : Cases) : Prop := ∀ c ∈ S, k.Has c.2

theorem Kind.Has.max_left {j k : Kind} {t : Tm} (h : j.Has t) : (j.max k).Has t := by
  cases j <;> cases k <;> cases t <;> first | exact h | exact h.2 | exact h.elim | exact True.intro
theorem Kind.Has.max_right {j k : Kind} {t : Tm} (h : k.Has t) : (j.max k).Has t := by
  cases j <;> cases k <;> cases t <;> first | exact h | exact h.2 | exact h.elim | exact True.intro

theorem cancel_one (a b : Option Nat) : (side (cancel a.toList b.toList).1).isSome ∧ (side (cancel a.toList b.toList).2).isSome := by
  rcases a with _ | a <;> rcases b with _ | b <;> try exact ⟨rfl, rfl⟩
  by_cases h : a = b <;> simp [cancel, side, h]

theorem leLin_some {a b : Lin} (x y : Option Nat) (hx : a.pos.toList ++ b.neg.toList = x.toList) (hy : b.pos.toList ++ a.neg.toList = y.toList)
    (d : Int) : leLin a d b ≠ none := by
  have := cancel_one x y
  unfold leLin; rw [hx, hy]; dsimp only
  split
  · intro h; cases h
  · intro h; cases h
  · next h =>
    obtain ⟨h1, h2⟩ := this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    exact absurd hy (h x y hx)

theorem leLin_const_right (a : Lin) (d k : Int) : leLin a d { k } ≠ none := leLin_some a.pos a.neg (by simp) (by simp) d
theorem leLin_const_left (b : Lin) (d k : Int) : leLin { k } d b ≠ none := leLin_some b.neg b.pos (by simp) (by simp) d

theorem leTm_some {j k : Kind} {a b : Tm} (ha : j.Has a) (hb : k.Has b) (h : j.fits k = true) (strict : Bool) : leTm strict a b ≠ none := by
  unfold leTm; split <;> (try (intro h; cases h; done))
  · next a b =>
    obtain ⟨p, n, c⟩ := a; obtain ⟨q, m, d⟩ := b
    cases j <;> cases k <;> simp only [Kind.fits, Bool.false_eq_true] at h <;> simp only [Kind.Has] at ha hb
    all_goals
      first
      | (obtain ⟨rfl, rfl⟩ := ha; exact leLin_const_left _ _ _)
      | (obtain ⟨rfl, rfl⟩ := hb; exact leLin_const_right _ _ _)
      | (obtain rfl := ha; obtain rfl := hb; exact leLin_some p q (by simp) (by simp) _)
  · next a b =>
    have : b.isConst = true := by
      cases j <;> cases k <;> simp only [Kind.fits, Bool.false_eq_true] at h <;> simp only [Kind.Has] at ha hb
      all_goals simp [Lin.isConst, hb]
    rw [ite_eq_left this]; exact leLin_const_right _ _ _
  · next a b =>
    have : a.isConst = true := by
      cases j <;> cases k <;> simp only [Kind.fits, Bool.false_eq_true] at h <;> simp only [Kind.Has] at ha hb
      all_goals simp [Lin.isConst, ha]
    rw [ite_eq_left this]; exact leLin_const_left _ _ _
  · cases j <;> cases k <;> simp only [Kind.fits, Bool.false_eq_true] at h <;> simp only [Kind.Has] at ha hb

theorem seq_ne_none {α : Type} {l : List (Option α)} (h : none ∉ l) : Cases.seq l ≠ none := by
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some a => simp only [Cases.seq, ne_eq, Option.map_eq_none_iff]; exact ih fun k => h (List.mem_cons_of_mem _ k)

theorem le_some {j k : Kind} {A B : Cases} (hA : Of j A) (hB : Of k B) (h : j.fits k = true) (strict : Bool) : ∃ f, A.le strict B = some f := by
  rw [← Option.ne_none_iff_exists']
  simp only [Cases.le, ne_eq, Option.map_eq_none_iff]
  refine seq_ne_none fun e => ?_
  obtain ⟨a, ha, e⟩ := List.mem_flatMap.mp e
  obtain ⟨b, hb, e⟩ := List.mem_map.mp e
  exact leTm_some (hA a ha) (hB b hb) h strict (Option.map_eq_none_iff.mp e)

theorem of_const (g : Form2) (p : Option Pt) : Of .const [(g, .ofPt p)] := by
  intro c hc
  cases List.mem_singleton.mp hc
  rcases p with _ | _ | _ <;> first | exact True.intro | exact ⟨rfl, rfl⟩

theorem of_bool (t f : Form2) : Of .const (.bool t f) := by
  intro c hc
  simp only [Cases.bool, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem of_unk (g : Form2) (t : DType) (i : Nat) : Of .one [(g, unk t i)] := by
  intro c hc
  cases List.mem_singleton.mp hc
  unfold unk; split
  · exact True.intro
  · exact rfl

theorem of_guard {j k : Kind} {A B : Cases} (g h : Form2) (hA : Of j A) (hB : Of k B) : Of (j.max k) (.guard g A ++ .guard h B) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  · exact (hA d hd).max_left
  · exact (hB d hd).max_right

theorem fits_const (k : Kind) : k.fits .const = true ∧ Kind.const.fits k = true := by cases k <;> exact ⟨rfl, rfl⟩
theorem fits_comm (j k : Kind) : j.fits k = k.fits j := by cases j <;> cases k <;> rfl

theorem le_const {k : Kind} {A : Cases} (h : Of k A) (p : Option Pt) (strict : Bool) :
    (∃ f, A.le strict [(.tt, .ofPt p)] = some f) ∧ ∃ f, Cases.le strict [(.tt, .ofPt p)] A = some f :=
  ⟨le_some h (of_const _ _) (fits_const k).1 _, le_some (of_const _ _) h (fits_const k).2 _⟩

theorem parts_some {k : Kind} {S : Cases} (h : Of k S) : ∃ p, S.parts = some p := by
  unfold Cases.parts; split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · next hn =>
      obtain ⟨x, hx⟩ := (le_const h (some (.int 1)) false).2
      obtain ⟨y, hy⟩ := (le_const h (some (.int 0)) false).1
      exact absurd hy (hn x y hx)

/-- There is a result, and it is of the kind. -/
def Gives (o : Option Cases) (k : Kind) : Prop := ∃ C, o = some C ∧ Of k C
theorem Gives.of {o : Option Cases} {k : Kind} {C : Cases} (h : Gives o k) (e : o = some C) : Of k C := by
  obtain ⟨_, e', hp⟩ := h; cases e'.symm.trans e; exact hp
theorem Gives.ne {o : Option Cases} {k : Kind} (h : Gives o k) (e : o = none) : False := by
  obtain ⟨_, e', _⟩ := h; cases e'.symm.trans e

theorem cmp_gives {j k : Kind} {A B : Cases} (hA : Of j A) (hB : Of k B) (h : j.fits k = true) (op : CmpOp) : Gives (A.cmp op B) .const := by
  obtain ⟨a, ha⟩ := le_some hA hB h true
  obtain ⟨b, hb⟩ := le_some hA hB h false
  obtain ⟨c, hc⟩ := le_some hB hA (fits_comm j k ▸ h) true
  obtain ⟨d, hd⟩ := le_some hB hA (fits_comm j k ▸ h) false
  cases op <;> simp only [Cases.cmp, ha, hb, hc, hd] <;> exact ⟨_, rfl, of_bool _ _⟩

theorem isIn_gives {k : Kind} {A : Cases} (hA : Of k A) (ps : List Pt) : Gives (A.isIn ps) .const := by
  have : Cases.seq (ps.map fun p => do some (Form.mkAnd (← A.le false [(.tt, .ofPt (some p))]) (← Cases.le false [(.tt, .ofPt (some p))] A))) ≠ none := by
    refine seq_ne_none fun h => ?_
    obtain ⟨p, _, h⟩ := List.mem_map.mp h
    obtain ⟨⟨b, hb⟩, ⟨d, hd⟩⟩ := le_const hA (some p) false
    simp [hb, hd] at h
  obtain ⟨fs, hf⟩ := Option.ne_none_iff_exists'.mp this
  exact ⟨_, by unfold Cases.isIn; rw [hf]; rfl, of_bool _ _⟩

theorem isNaN_gives {k : Kind} {A : Cases} (hA : Of k A) : Gives A.isNaN .const := by
  obtain ⟨b, hb⟩ := (le_const hA (some (.int (inf64 + 1))) true).1
  obtain ⟨d, hd⟩ := (le_const hA (some (.int (inf64 + 1))) false).2
  exact ⟨_, by simp only [Cases.isNaN, hb, hd]; rfl, of_bool _ _⟩

theorem onBool_gives {k : Kind} {u : DType} {f : DType.Val .bool → Option u.Val} {A : Cases} (hA : Of k A) : Gives (onBool f A) .const := by
  obtain ⟨p, hp⟩ := parts_some hA
  refine ⟨_, by simp only [onBool, hp]; rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact of_const p.1 _ _ (List.mem_singleton.mpr rfl)
  · exact of_const p.2 _ _ (List.mem_singleton.mpr rfl)

theorem isNotNaN_gives {k : Kind} {A : Cases} (hA : Of k A) : Gives (known1 .isNotNaN A) .const := by
  obtain ⟨B, hB, h⟩ := isNaN_gives hA
  obtain ⟨C, hC, h⟩ := onBool_gives (u := .bool) (f := fun b => some (!b)) h
  exact ⟨C, by simp only [known1, hB]; exact hC, h⟩

theorem rule_kind {t u : DType} {f : t.Val → Option u.Val} {o : Option (Tag1 f)} {k : Kind} {A C : Cases} (hA : Of k A)
    (h : o.bind (known1 · A) = some C) : Of .const C := by
  obtain ⟨T, _, hT⟩ := Option.bind_eq_some_iff.mp h
  cases T <;> simp only [known1] at hT
  case isIn => exact (isIn_gives hA _).of hT
  case isNaN => exact (isNaN_gives hA).of hT
  case isNotNaN => exact (isNotNaN_gives hA).of hT
  all_goals cases hT

theorem rule_gives {t u : DType} {f : t.Val → Option u.Val} {o : Option (Tag1 f)} {k : Kind} {A : Cases} (hA : Of k A)
    (h : hasRule o = true) : Gives (o.bind (known1 · A)) .const := by
  rcases o with _ | T
  · cases h
  · cases T <;> simp only [hasRule, Bool.false_eq_true] at h
    · exact isIn_gives hA _
    · exact isNaN_gives hA
    · exact isNotNaN_gives hA

theorem make_one (x y : Option Nat) (k : Int) : ∃ l, Lin.make x.toList y.toList k = some l ∧ (y = none → l.neg = none) ∧
    (x = none → y = none → l.pos = none) := by
  rcases x with _ | x <;> rcases y with _ | y <;> try exact ⟨_, rfl, by simp, by simp⟩
  by_cases h : x = y
  · subst h; exact ⟨{ k }, by simp [Lin.make, cancel], by simp, by simp⟩
  · exact ⟨{ pos := some x, neg := some y, k }, by simp [Lin.make, cancel, h], by simp, by simp⟩

theorem sum_gives {minus days : Bool} {H : Int} {i j k : Kind} {A B : Cases} (hA : Of i A) (hB : Of j B)
    (h : (if minus then i.sub j else i.add j) = some k) : Gives (Cases.sum minus days H A B) (if days then .days else k) := by
  -- the sum of two terms has a result, of the kind `k`
  have join : ∀ l m : Lin, i.Has (.int l) → j.Has (.int m) → ∃ r, Lin.join minus l m = some r ∧ ∀ c, k.Has (.int { r with k := c }) := by
    intro l m hl hm
    obtain ⟨p, n, c⟩ := l; obtain ⟨q, o, d⟩ := m
    cases minus <;> cases i <;> cases j <;>
      simp only [Kind.add, Kind.sub, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp only [Kind.Has] at hl hm <;> simp only [Lin.join, Bool.false_eq_true, ite_false, ite_true]
    all_goals (try obtain ⟨rfl, rfl⟩ := hl) <;> (try obtain ⟨rfl, rfl⟩ := hm) <;> (try obtain rfl := hl) <;> (try obtain rfl := hm)
    all_goals simp only [Option.toList_none, List.append_nil, List.nil_append]
    all_goals
      first
      | (obtain ⟨r, hr, h1, h2⟩ := make_one p n _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one q o _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one o q _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one p q _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one p none _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one none q _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one q none _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
      | (obtain ⟨r, hr, h1, h2⟩ := make_one none none _; exact ⟨r, hr, fun _ => by simp_all [Kind.Has]⟩)
  have noDays : (∀ l, ¬ i.Has (.days l)) ∧ ∀ l, ¬ j.Has (.days l) := by
    cases minus <;> cases i <;> cases j <;> simp_all [Kind.add, Kind.sub, Kind.Has]
  have one : ∀ a ∈ A, ∀ b ∈ B, ∃ C, Cases.sum2 minus days H a b = some C ∧ Of (if days then .days else k) C := by
    intro a ha b hb
    have ka := hA a ha; have kb := hB b hb
    unfold Cases.sum2
    split
    · next l m el em =>
      rw [el] at ka; rw [em] at kb
      obtain ⟨r, hr, hk⟩ := join l m ka kb
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (leLin_const_left r 0 H)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (leLin_const_right r 1 (-H))
      refine ⟨_, by unfold Cases.sum1; rw [hr]; simp only [Option.bind_eq_bind, Option.bind_some, hx, hy]; rfl, fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases days
      · rcases hc with rfl | rfl | rfl
        · exact hk r.k
        · exact hk _
        · exact hk _
      · exact True.intro
    · next l el => rw [el] at ka; exact (noDays.1 l ka).elim
    · next l el _ => rw [el] at kb; exact (noDays.2 l kb).elim
    · exact ⟨[], rfl, by intro c hc; cases hc⟩
  have ok : Cases.seq (A.flatMap fun a => B.map (Cases.sum2 minus days H a)) ≠ none := by
    refine seq_ne_none fun e => ?_
    obtain ⟨a, ha, e⟩ := List.mem_flatMap.mp e
    obtain ⟨b, hb, e⟩ := List.mem_map.mp e
    obtain ⟨C, hC, _⟩ := one a ha b hb
    cases hC.symm.trans e
  obtain ⟨Cs, hs⟩ := Option.ne_none_iff_exists'.mp ok
  refine ⟨Cs.flatten, by unfold Cases.sum; rw [hs]; rfl, fun c hc => ?_⟩
  obtain ⟨D, hD, hc⟩ := List.mem_flatten.mp hc
  obtain ⟨a, ha, hD⟩ := List.mem_flatMap.mp ((Cases.mem_seq hs).mp hD)
  obtain ⟨b, hb, hD⟩ := List.mem_map.mp hD
  obtain ⟨C, hC, hk⟩ := one a ha b hb
  cases hC.symm.trans hD
  exact hk c hc

theorem known2_gives {t u v : DType} {f : t.Val → u.Val → Option v.Val} {T : Tag2 f} {i j k : Kind} {A B : Cases} (hA : Of i A) (hB : Of j B)
    (h : Kind.arith T i j = some k) : Gives (known2 T A B) k := by
  cases T <;> simp only [Kind.arith] at h
  case add64 => exact sum_gives (minus := false) (days := false) hA hB h
  case add32 => exact sum_gives (minus := false) (days := false) hA hB h
  case sub64 => exact sum_gives (minus := true) (days := false) hA hB h
  case sub32 => exact sum_gives (minus := true) (days := false) hA hB h
  case totalDays =>
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sum_gives (minus := true) (days := true) hA hB hk
  all_goals cases h

theorem handled_ok {t : DType} (e : Expr σ t) {k : Kind} (h : kindOf e = some k) (u : Table σ) (hu : OnlyCols u) :
    OnlyCols (comp e u).2 ∧ Of k (comp e u).1 := by
  induction e generalizing u k with
  | col i => cases h; exact ⟨hu.intern i, of_unk _ _ _⟩
  | lit v => cases h; exact ⟨hu, of_const _ _⟩
  | map n f a ih =>
    simp only [kindOf] at h; split at h
    · next ht =>
      subst ht
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := ih hk u hu
      obtain ⟨C, hC, hp⟩ := onBool_gives (f := f) h2
      simp only [comp, hC]; exact ⟨h1, hp⟩
    · cases h
  | mapK n f K a ih =>
    simp only [kindOf] at h; split at h
    · next ht =>
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := ih hk u hu
      have : Gives ((K.tag.bind (known1 · (comp a u).1)).or (onBool f (comp a u).1)) .const := by
        rcases ht with rfl | ht
        · cases hk : K.tag.bind (known1 · (comp a u).1) with
          | some C => exact ⟨C, rfl, rule_kind h2 hk⟩
          | none => obtain ⟨C, hC, hp⟩ := onBool_gives (f := f) h2; exact ⟨C, hC, hp⟩
        · obtain ⟨C, hC, hp⟩ := rule_gives h2 ht; exact ⟨C, by rw [hC]; rfl, hp⟩
      obtain ⟨C, hC, hp⟩ := this
      simp only [comp, hC]; exact ⟨h1, hp⟩
    · cases h
  | zip | zipOpt => cases h
  | zipK n f K a b iha ihb =>
    simp only [kindOf] at h; split at h
    · next T i j hT ha hb =>
      obtain ⟨h1, h2⟩ := iha ha u hu
      obtain ⟨h3, h4⟩ := ihb hb _ h1
      obtain ⟨C, hC, hp⟩ := known2_gives h2 h4 h
      have : K.tag.bind (known2 · (comp a u).1 (comp b (comp a u).2).1) = some C := by rw [hT]; exact hC
      simp only [comp, this]; exact ⟨h3, hp⟩
    · cases h
  | cmp n op f hf a b iha ihb =>
    simp only [kindOf] at h; split at h
    · next i j ha hb =>
      split at h
      · next hf =>
        cases h
        obtain ⟨h1, h2⟩ := iha ha u hu
        obtain ⟨h3, h4⟩ := ihb hb _ h1
        obtain ⟨C, hC, hp⟩ := cmp_gives h2 h4 hf op
        simp only [comp, hC]; exact ⟨h3, hp⟩
      · cases h
    · cases h
  | and a b iha ihb | or a b iha ihb =>
    simp only [kindOf] at h; split at h
    · next i j ha hb =>
      cases h
      obtain ⟨h1, h2⟩ := iha ha u hu
      obtain ⟨h3, h4⟩ := ihb hb _ h1
      obtain ⟨p, hp⟩ := parts_some h2
      obtain ⟨q, hq⟩ := parts_some h4
      simp only [comp, hp, hq]; exact ⟨h3, of_bool _ _⟩
    · cases h
  | isNull a ih =>
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(ih hk u hu).1, of_bool _ _⟩
  | fillNull a b iha ihb =>
    simp only [kindOf] at h; split at h
    · next i j ha hb =>
      cases h
      obtain ⟨h1, h2⟩ := iha ha u hu
      obtain ⟨h3, h4⟩ := ihb hb _ h1
      exact ⟨h3, of_guard _ _ h2 h4⟩
    · cases h
  | cond c a b ihc iha ihb =>
    simp only [kindOf] at h; split at h
    · next l i j hc ha hb =>
      cases h
      obtain ⟨h1, h2⟩ := ihc hc u hu
      obtain ⟨h3, h4⟩ := iha ha _ h1
      obtain ⟨h5, h6⟩ := ihb hb _ h3
      obtain ⟨p, hp⟩ := parts_some h2
      simp only [comp, hp]; exact ⟨h5, of_guard _ _ h4 h6⟩
    · cases h

/-- **The answers are exact** for these conditions: never `possiblyMissing`. -/
theorem exact_of_handled {e : Pred σ} (h : handled e = true) : Exact e := fun u hu => by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2⟩ := handled_ok e hk u hu
  obtain ⟨p, hp⟩ := parts_some h2
  simp only [truth, hp]; exact h1

end Tabulean.Guarantees
