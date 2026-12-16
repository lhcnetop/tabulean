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

/-- The value shown when nothing is asked of it: the first day of 2026 for a `timestamp` or a `date`, zero for the others. -/
def preferred : DType → Int
  | .timestamp => 1767225600000000
  | .date => 20454
  | _ => 0

theorem preferred_ok (t : DType) : lowest t ≤ preferred t ∧ preferred t ≤ highest t := by cases t <;> decide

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

/-! Which conditions are exact: columns, constants, comparisons, `is_in`, `is_null`, `is_nan`, `fill_null`, `when/then`, and
`&`, `|`, `~` of them. -/

/-- The engine has a rule for each step of the expression. -/
def handled : {t : DType} → Expr σ t → Bool
  | _, .col _ | _, .lit _ => true
  | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => handled a && handled b
  | _, .isNull a => handled a
  | _, .cond c a b => handled c && handled a && handled b
  | _, .map (t := t) _ _ a => handled a && decide (t = .bool)
  | _, .mapK (t := t) _ _ K a => handled a && (decide (t = .bool) || match K.tag with | some (.isIn _) | some .isNaN | some .isNotNaN => true | _ => false)
  | _, .zip .. | _, .zipK .. | _, .zipOpt .. => false

/-- Each possible value has at most one unknown. -/
def Plain (S : Cases) : Prop := ∀ c ∈ S, ∀ l, c.2 = .int l → l.neg = none

theorem cancel_one (a b : Option Nat) : (side (cancel a.toList b.toList).1).isSome ∧ (side (cancel a.toList b.toList).2).isSome := by
  rcases a with _ | a <;> rcases b with _ | b <;> try exact ⟨rfl, rfl⟩
  by_cases h : a = b <;> simp [cancel, side, h]

theorem leTm_plain {a b : Tm} (ha : ∀ l, a = .int l → l.neg = none) (hb : ∀ l, b = .int l → l.neg = none) (strict : Bool) :
    leTm strict a b ≠ none := by
  unfold leTm; split <;> (try (intro h; cases h; done))
  rename_i a b
  have ha := ha a rfl; have hb := hb b rfl
  have := cancel_one a.pos b.pos
  unfold leLin; rw [ha, hb]; simp only [Option.toList, List.append_nil]
  split
  · intro h; cases h
  · intro h; cases h
  · next h =>
    obtain ⟨h1, h2⟩ := this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    exact absurd hy (h x y hx)

theorem seq_ne_none {α : Type} {l : List (Option α)} (h : none ∉ l) : Cases.seq l ≠ none := by
  induction l with
  | nil => intro h; cases h
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some a => simp only [Cases.seq, ne_eq, Option.map_eq_none_iff]; exact ih fun k => h (List.mem_cons_of_mem _ k)

theorem le_plain {A B : Cases} (hA : Plain A) (hB : Plain B) (strict : Bool) : A.le strict B ≠ none := by
  simp only [Cases.le, ne_eq, Option.map_eq_none_iff]
  refine seq_ne_none fun h => ?_
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, h⟩ := List.mem_map.mp h
  exact leTm_plain (hA a ha) (hB b hb) strict (Option.map_eq_none_iff.mp h)

theorem plain_const (g : Form2) (p : Option Pt) : Plain [(g, .ofPt p)] := by
  intro c hc l e
  cases List.mem_singleton.mp hc
  rcases p with _ | _ | _ <;> cases e <;> rfl

theorem plain_bool (t f : Form2) : Plain (.bool t f) := by
  intro c hc l e
  simp only [Cases.bool, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> cases e <;> rfl

theorem plain_unk (g : Form2) (t : DType) (i : Nat) : Plain [(g, unk t i)] := by
  intro c hc l e
  cases List.mem_singleton.mp hc
  unfold unk at e; split at e <;> cases e; rfl

theorem plain_guard {A B : Cases} (g h : Form2) (hA : Plain A) (hB : Plain B) : Plain (.guard g A ++ .guard h B) := by
  intro c hc l e
  rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  · exact hA d hd l e
  · exact hB d hd l e

theorem parts_plain {S : Cases} (h : Plain S) : ∃ p, S.parts = some p := by
  unfold Cases.parts; split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · next hn =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (le_plain (plain_const .tt (some (.int 1))) h false)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (le_plain h (plain_const .tt (some (.int 0))) false)
      exact absurd hy (hn x y hx)

theorem cmp_plain {A B : Cases} (hA : Plain A) (hB : Plain B) (op : CmpOp) : ∃ C, A.cmp op B = some C ∧ Plain C := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (le_plain hA hB true)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (le_plain hA hB false)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (le_plain hB hA true)
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (le_plain hB hA false)
  cases op <;> simp only [Cases.cmp, ha, hb, hc, hd] <;> exact ⟨_, rfl, plain_bool _ _⟩

theorem isIn_plain {A : Cases} (hA : Plain A) (ps : List Pt) : ∃ C, A.isIn ps = some C ∧ Plain C := by
  have : Cases.seq (ps.map fun p => do some (Form.mkAnd (← A.le false [(.tt, .ofPt (some p))]) (← Cases.le false [(.tt, .ofPt (some p))] A))) ≠ none := by
    refine seq_ne_none fun h => ?_
    obtain ⟨p, _, h⟩ := List.mem_map.mp h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (le_plain hA (plain_const .tt (some p)) false)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (le_plain (plain_const .tt (some p)) hA false)
    simp [hb, hd] at h
  obtain ⟨fs, hf⟩ := Option.ne_none_iff_exists'.mp this
  exact ⟨_, by unfold Cases.isIn; rw [hf]; rfl, plain_bool _ _⟩

theorem isNaN_plain {A : Cases} (hA : Plain A) : ∃ C, A.isNaN = some C ∧ Plain C := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (le_plain hA (plain_const .tt (some (.int (inf64 + 1)))) true)
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (le_plain (plain_const .tt (some (.int (inf64 + 1)))) hA false)
  exact ⟨_, by simp only [Cases.isNaN, hb, hd]; rfl, plain_bool _ _⟩

theorem onBool_plain {u : DType} {f : DType.Val .bool → Option u.Val} {A : Cases} (hA : Plain A) : ∃ C, onBool f A = some C ∧ Plain C := by
  obtain ⟨p, hp⟩ := parts_plain hA
  refine ⟨_, by simp only [onBool, hp]; rfl, fun c hc l e => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact plain_const p.1 _ _ (List.mem_singleton.mpr rfl) l e
  · exact plain_const p.2 _ _ (List.mem_singleton.mpr rfl) l e

theorem isNotNaN_plain {A : Cases} (hA : Plain A) : ∃ C, known1 .isNotNaN A = some C ∧ Plain C := by
  obtain ⟨B, hB, h⟩ := isNaN_plain hA
  obtain ⟨C, hC, h⟩ := onBool_plain (u := .bool) (f := fun b => some (!b)) h
  exact ⟨C, by simp only [known1, hB]; exact hC, h⟩

theorem plain_of {o : Option Cases} {C : Cases} (h : ∃ C, o = some C ∧ Plain C) (e : o = some C) : Plain C := by
  obtain ⟨_, e', hp⟩ := h; cases e'.symm.trans e; exact hp
theorem not_none_of {o : Option Cases} (h : ∃ C, o = some C ∧ Plain C) (e : o = none) : False := by
  obtain ⟨_, e', _⟩ := h; cases e'.symm.trans e

theorem handled_ok {t : DType} (e : Expr σ t) (h : handled e = true) (u : Table σ) (hu : OnlyCols u) :
    OnlyCols (comp e u).2 ∧ Plain (comp e u).1 := by
  induction e generalizing u with
  | col i => exact ⟨hu.intern i, plain_unk _ _ _⟩
  | lit v => exact ⟨hu, plain_const _ _⟩
  | map n f a ih =>
    simp only [handled, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih h u hu
    obtain ⟨C, hC, hp⟩ := onBool_plain (f := f) h2
    simp only [comp, hC]; exact ⟨h1, hp⟩
  | mapK n f K a ih =>
    simp only [handled, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih h.1 u hu
    have : ∃ C, (K.tag.bind (known1 · (comp a u).1)).or (onBool f (comp a u).1) = some C ∧ Plain C := by
      cases hk : K.tag.bind (known1 · (comp a u).1) with
      | some C =>
        refine ⟨C, rfl, ?_⟩
        obtain ⟨T, _, hT⟩ := Option.bind_eq_some_iff.mp hk
        cases T <;> simp only [known1] at hT
        case isIn => exact plain_of (isIn_plain h2 _) hT
        case isNaN => exact plain_of (isNaN_plain h2) hT
        case isNotNaN => exact plain_of (isNotNaN_plain h2) hT
        all_goals cases hT
      | none =>
        rcases (Bool.or_eq_true _ _).mp h.2 with hb | ht
        · obtain rfl := of_decide_eq_true hb
          obtain ⟨C, hC, hp⟩ := onBool_plain (f := f) h2
          exact ⟨C, hC, hp⟩
        · split at ht
          · next e => rw [e] at hk; exact (not_none_of (isIn_plain h2 _) hk).elim
          · next e => rw [e] at hk; exact (not_none_of (isNaN_plain h2) hk).elim
          · next e => rw [e] at hk; exact (not_none_of (isNotNaN_plain h2) hk).elim
          · cases ht
    obtain ⟨C, hC, hp⟩ := this
    simp only [comp, hC]; exact ⟨h1, hp⟩
  | zip | zipK | zipOpt => cases h
  | cmp n op f hf a b iha ihb =>
    simp only [handled, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := iha h.1 u hu
    obtain ⟨h3, h4⟩ := ihb h.2 _ h1
    obtain ⟨C, hC, hp⟩ := cmp_plain h2 h4 op
    simp only [comp, hC]; exact ⟨h3, hp⟩
  | and a b iha ihb | or a b iha ihb =>
    simp only [handled, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := iha h.1 u hu
    obtain ⟨h3, h4⟩ := ihb h.2 _ h1
    obtain ⟨p, hp⟩ := parts_plain h2
    obtain ⟨q, hq⟩ := parts_plain h4
    simp only [comp, hp, hq]; exact ⟨h3, plain_bool _ _⟩
  | isNull a ih => exact ⟨(ih h u hu).1, plain_bool _ _⟩
  | fillNull a b iha ihb =>
    simp only [handled, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := iha h.1 u hu
    obtain ⟨h3, h4⟩ := ihb h.2 _ h1
    exact ⟨h3, plain_guard _ _ h2 h4⟩
  | cond c a b ihc iha ihb =>
    simp only [handled, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ihc h.1.1 u hu
    obtain ⟨h3, h4⟩ := iha h.1.2 _ h1
    obtain ⟨h5, h6⟩ := ihb h.2 _ h3
    obtain ⟨p, hp⟩ := parts_plain h2
    simp only [comp, hp]; exact ⟨h5, plain_guard _ _ h4 h6⟩

/-- **The answers are exact** for these conditions: never `possiblyMissing`. -/
theorem exact_of_handled {e : Pred σ} (h : handled e = true) : Exact e := fun u hu => by
  obtain ⟨h1, h2⟩ := handled_ok e h u hu
  obtain ⟨p, hp⟩ := parts_plain h2
  simp only [truth, hp]; exact h1

end Tabulean.Guarantees
