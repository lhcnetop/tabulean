import Tabulean.Guarantees.Encode
import Tabulean.Guarantees.Facts

/-! # From conditions to formulas

`compile` reads an `Expr` and writes what it says about a few unknowns: the columns, and whatever it cannot look into
(a product, `contains`…), which becomes an unknown of its own. The result lists the possible values, each one with
the formula that says when it applies. `compile_ok`: on every row, the value that applies is `Expr.eval`. -/

namespace Tabulean.Guarantees

open Expr (eval lift2)
open FloatKey

variable {σ : Schema}

/-! ## Values and terms -/

/-- A value, as the engine sees it. -/
inductive Pt where
  | int (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

def point : (t : DType) → t.Val → Pt
  | .utf8, v => .str v
  | t, v => .int (num t v)

theorem point_num {t : DType} (h : t ≠ .utf8) (v : t.Val) : point t v = .int (num t v) := by
  cases t <;> first | rfl | exact absurd rfl h

/-- `x < y` (`strict`) or `x ≤ y`; false if a side is null. -/
def lePt (strict : Bool) : Option Pt → Option Pt → Bool
  | some (.int a), some (.int b) => decide (a + cond strict 1 0 ≤ b)
  | some (.str a), some (.str b) => cond strict (decide (a < b)) (!decide (b < a))
  | _, _ => false

theorem lePt_point (t : DType) (a b : t.Val) :
    lePt true (some (point t a)) (some (point t b)) = t.ordLt a b ∧ lePt false (some (point t a)) (some (point t b)) = !t.ordLt b a := by
  by_cases h : t = .utf8
  · subst h; exact ⟨rfl, rfl⟩
  · rw [point_num h, point_num h, ordLt_num t h, ordLt_num t h]
    simp only [lePt, cond]
    rw [← decide_not]
    constructor <;> (rw [decide_eq_decide]; omega)

/-- `pos - neg + k`, over the unknowns that are numbers. -/
structure Lin where
  pos : Option Nat := none
  neg : Option Nat := none
  k : Int := 0
  deriving DecidableEq, Repr

inductive Tm where
  | null
  | int (l : Lin)
  /-- Whole days in a number of microseconds, towards zero. -/
  | days (l : Lin)
  | str (t : Term String)
  deriving DecidableEq, Repr

/-- The values of all the unknowns: the numbers and the texts. -/
abbrev Env2 := Env Int × Env String
abbrev Atom2 := Atom Int Int ⊕ Atom String Bool
abbrev Form2 := Form Atom2

def evalAtom (ρ : Env2) : Atom2 → Bool
  | .inl a => a.eval ρ.1
  | .inr a => a.eval ρ.2

/-- The truth of a formula. -/
abbrev Form2.ev (f : Form2) (ρ : Env2) : Bool := f.eval (evalAtom ρ)

def Lin.vars (l : Lin) : List Nat := l.pos.toList ++ l.neg.toList

def at_ (v : Nat → Int) : Option Nat → Int
  | none => 0
  | some i => v i

def Lin.val (v : Nat → Int) (l : Lin) : Int := at_ v l.pos - at_ v l.neg + l.k

/-- The microseconds of a day. -/
abbrev dayLen : Int := 86400000000

def Tm.eval (ρ : Env2) : Tm → Option Pt
  | .null => none
  | .int l => if l.vars.any ρ.1.null then none else some (.int (l.val ρ.1.val))
  | .days l => if l.vars.any ρ.1.null then none else some (.int ((l.val ρ.1.val).tdiv dayLen))
  | .str t => if t.isNull ρ.2.null then none else some (.str (t.val ρ.2.val))

def Tm.ofPt : Option Pt → Tm
  | none => .null
  | some (.int n) => .int { k := n }
  | some (.str s) => .str (.const s)

@[simp] theorem Tm.eval_ofPt (ρ : Env2) (p : Option Pt) : (Tm.ofPt p).eval ρ = p := by
  rcases p with _ | n | s
  · rfl
  · simp [ofPt, eval, Lin.vars, Lin.val, at_]
  · simp [ofPt, eval, Term.isNull, Term.val]

def nullI (i : Nat) : Form2 := .atom (.inl (.null i))
def nullS (i : Nat) : Form2 := .atom (.inr (.null i))

/-- The unknowns have a value. -/
def allVals (vs : List Nat) : Form2 := Form.all (vs.map fun i => .mkNot (nullI i))

theorem ev_allVals (ρ : Env2) (vs : List Nat) : (allVals vs).ev ρ = !vs.any ρ.1.null := by
  simp only [allVals, Form2.ev, Form.eval_all, List.all_map]
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.all_cons, ih, List.any_cons, Bool.not_or]; simp [nullI, evalAtom, Atom.eval]

def Tm.hasVal : Tm → Form2
  | .null => .ff
  | .int l | .days l => allVals l.vars
  | .str (.var i) => .mkNot (nullS i)
  | .str (.const _) => .tt

theorem Tm.ev_hasVal (ρ : Env2) (t : Tm) : t.hasVal.ev ρ = (t.eval ρ).isSome := by
  rcases t with _ | l | l | t
  · rfl
  · simp only [hasVal, ev_allVals, eval]; split <;> simp_all
  · simp only [hasVal, ev_allVals, eval]; split <;> simp_all
  · cases t with
    | const p => rfl
    | var i => show (Form.mkNot (nullS i)).eval _ = (if ρ.2.null i = true then none else some (Pt.str (ρ.2.val i))).isSome; rw [Form.eval_mkNot]; show (!ρ.2.null i) = _; split <;> simp_all

/-! ## Comparing two terms -/

/-- Takes away what appears on both sides. -/
def cancel : List Nat → List Nat → List Nat × List Nat
  | [], r => ([], r)
  | x :: l, r => if x ∈ r then cancel l (r.erase x) else (x :: (cancel l r).1, (cancel l r).2)

def total (v : Nat → Int) (l : List Nat) : Int := (l.map v).sum

theorem total_erase (v : Nat → Int) {x : Nat} {r : List Nat} (h : x ∈ r) : total v r = v x + total v (r.erase x) := by
  induction r with
  | nil => cases h
  | cons y r ih =>
    by_cases e : y = x
    · subst e; simp [total]
    · have := ih (by simpa [Ne.symm e] using h)
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem cancel_total (v : Nat → Int) (l r : List Nat) :
    total v l - total v r = total v (cancel l r).1 - total v (cancel l r).2 := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    unfold cancel; split
    · next h => have := ih (r.erase x); have := total_erase v h; simp only [total, List.map_cons, List.sum_cons] at *; omega
    · have := ih r; simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem cancel_sub (l r : List Nat) : (∀ i ∈ (cancel l r).1, i ∈ l) ∧ ∀ i ∈ (cancel l r).2, i ∈ r := by
  induction l generalizing r with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons x l ih =>
    unfold cancel; split
    · have := ih (r.erase x)
      exact ⟨fun i hi => List.mem_cons_of_mem _ (this.1 i hi), fun i hi => List.mem_of_mem_erase (this.2 i hi)⟩
    · have := ih r
      exact ⟨fun i hi => (List.mem_cons.mp hi).elim (fun e => by simp [e]) fun h => List.mem_cons_of_mem _ (this.1 i h), this.2⟩

/-- One side of a comparison: nothing, or one unknown. -/
def side : List Nat → Option (Term Int)
  | [] => some (.const 0)
  | [i] => some (.var i)
  | _ => none

theorem side_const {l : List Nat} {p : Int} (h : side l = some (.const p)) : l = [] := by
  unfold side at h; split at h
  · rfl
  · cases h
  · cases h

theorem side_val {l : List Nat} {t : Term Int} (h : side l = some t) (ν : Nat → Bool) (v : Nat → Int) :
    t.val v = total v l ∧ t.isNull ν = l.any ν := by
  unfold side at h; split at h <;> cases h <;> simp [Term.val, Term.isNull, total]

/-- `a + d ≤ b`, if at most one unknown is left on each side. -/
def leLin (a : Lin) (d : Int) (b : Lin) : Option Form2 :=
  let c := cancel (a.pos.toList ++ b.neg.toList) (b.pos.toList ++ a.neg.toList)
  let k := a.k + d - b.k
  match side c.1, side c.2 with
  | some (.const _), some (.const _) => some (.mkAnd (allVals (a.vars ++ b.vars)) (.ofBool (decide (k ≤ 0))))
  | some x, some y =>
    some (.mkAnd (allVals ((a.vars ++ b.vars).filter fun i => !(c.1 ++ c.2).contains i)) (.atom (.inl (.le x k y))))
  | _, _ => none

theorem leLin_ok {a b : Lin} {d : Int} {f : Form2} (h : leLin a d b = some f) (ρ : Env2) :
    f.ev ρ = (!a.vars.any ρ.1.null && !b.vars.any ρ.1.null && decide (a.val ρ.1.val + d ≤ b.val ρ.1.val)) := by
  unfold leLin at h
  have tot := cancel_total ρ.1.val (a.pos.toList ++ b.neg.toList) (b.pos.toList ++ a.neg.toList)
  have sub := cancel_sub (a.pos.toList ++ b.neg.toList) (b.pos.toList ++ a.neg.toList)
  have one : ∀ o : Option Nat, total ρ.1.val o.toList = at_ ρ.1.val o := by intro o; cases o <;> simp [total, at_]
  have app : ∀ l r, total ρ.1.val (l ++ r) = total ρ.1.val l + total ρ.1.val r := by intro l r; simp [total, List.sum_append]
  rw [app, app, one, one, one, one] at tot
  generalize cancel (a.pos.toList ++ b.neg.toList) (b.pos.toList ++ a.neg.toList) = c at h tot sub
  have ha : a.val ρ.1.val = at_ ρ.1.val a.pos - at_ ρ.1.val a.neg + a.k := rfl
  have hb : b.val ρ.1.val = at_ ρ.1.val b.pos - at_ ρ.1.val b.neg + b.k := rfl
  dsimp only at h
  split at h
  · next p q h1 h2 =>
    cases h
    have e1 := side_const h1; have e2 := side_const h2
    rw [Form2.ev, Form.eval_mkAnd, Form.eval_ofBool]
    have := ev_allVals ρ (a.vars ++ b.vars)
    rw [Form2.ev] at this
    rw [this, List.any_append, Bool.not_or]
    congr 1
    rw [decide_eq_decide, ha, hb]
    rw [e1, e2] at tot; simp only [total, List.map_nil, List.sum_nil] at tot; omega
  · next x y _ h1 h2 =>
    cases h
    have h1 := side_val h1 ρ.1.null ρ.1.val; have h2 := side_val h2 ρ.1.null ρ.1.val
    rw [Form2.ev, Form.eval_mkAnd, Form.eval_atom]
    have := ev_allVals ρ ((a.vars ++ b.vars).filter fun i => !(c.1 ++ c.2).contains i)
    rw [Form2.ev] at this
    rw [this]
    simp only [evalAtom, Atom.eval, h1.2, h2.2]
    have nul : (!((a.vars ++ b.vars).filter fun i => !(c.1 ++ c.2).contains i).any ρ.1.null && (!c.1.any ρ.1.null && !c.2.any ρ.1.null)) =
        (!a.vars.any ρ.1.null && !b.vars.any ρ.1.null) := by
      rw [← Bool.not_or, ← Bool.not_or, ← Bool.not_or, ← List.any_append, ← List.any_append, ← List.any_append]
      congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨i, hi, hn⟩
        refine ⟨i, ?_, hn⟩
        rcases List.mem_append.mp hi with hi | hi
        · exact (List.mem_filter.mp hi).1
        · rcases List.mem_append.mp hi with hi | hi
          · have := sub.1 i hi
            simp only [Lin.vars, List.mem_append] at *; rcases this with h | h <;> simp [h]
          · have := sub.2 i hi
            simp only [Lin.vars, List.mem_append] at *; rcases this with h | h <;> simp [h]
      · rintro ⟨i, hi, hn⟩
        refine ⟨i, ?_, hn⟩
        by_cases hc : i ∈ c.1 ++ c.2
        · exact List.mem_append.mpr (.inr hc)
        · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi, by simpa using hc⟩))
    rw [← nul]
    simp only [Bool.and_assoc]
    congr 3
    show decide (x.val ρ.1.val + (a.k + d - b.k) ≤ y.val ρ.1.val) = _
    rw [decide_eq_decide, ha, hb, h1.1, h2.1]; omega
  · cases h

/-- The most microseconds that are at most `n` days, and the fewest that are at least `n` days. -/
def daysTop (n : Int) : Int := if 0 ≤ n then (n + 1) * dayLen - 1 else n * dayLen
def daysLow (n : Int) : Int := if n ≤ 0 then (n - 1) * dayLen + 1 else n * dayLen

theorem days_le (x n : Int) : x.tdiv dayLen ≤ n ↔ x ≤ daysTop n := by
  unfold daysTop dayLen
  rcases Int.le_total 0 x with h | h
  · rw [Int.tdiv_eq_ediv_of_nonneg h]; split <;> omega
  · rw [show x = -(-x) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; split <;> omega

theorem le_days (x n : Int) : n ≤ x.tdiv dayLen ↔ daysLow n ≤ x := by
  unfold daysLow dayLen
  rcases Int.le_total 0 x with h | h
  · rw [Int.tdiv_eq_ediv_of_nonneg h]; split <;> omega
  · rw [show x = -(-x) by omega, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; split <;> omega

def Lin.isConst (l : Lin) : Bool := l.pos.isNone && l.neg.isNone

theorem Lin.val_const {l : Lin} (h : l.isConst = true) (v : Nat → Int) : l.val v = l.k ∧ l.vars = [] := by
  obtain ⟨p, n, k⟩ := l
  cases p <;> cases n <;> simp_all [isConst, val, vars, at_]

/-- `a < b` (`strict`) or `a ≤ b`. -/
def leTm (strict : Bool) : Tm → Tm → Option Form2
  | .null, _ => some .ff
  | _, .null => some .ff
  | .int a, .int b => leLin a (cond strict 1 0) b
  | .days a, .int b => if b.isConst then leLin a 0 { k := daysTop (b.k - cond strict 1 0) } else none
  | .int a, .days b => if a.isConst then leLin { k := daysLow (a.k + cond strict 1 0) } 0 b else none
  | .days _, .days _ => none
  | .str (.const a), .str (.const b) => some (.ofBool (lePt strict (some (.str a)) (some (.str b))))
  | .str a, .str b => some (.atom (.inr (.le a strict b)))
  | .int _, .str _ | .days _, .str _ | .str _, .int _ | .str _, .days _ => some .ff

theorem leTm_ok {strict : Bool} {a b : Tm} {f : Form2} (h : leTm strict a b = some f) (ρ : Env2) :
    f.ev ρ = lePt strict (a.eval ρ) (b.eval ρ) := by
  unfold leTm at h; split at h
  · cases h; rfl
  · cases h; cases a.eval ρ with
    | none => rfl
    | some p => cases p <;> rfl
  · next a b =>
    rw [leLin_ok h]
    simp only [Tm.eval]
    cases a.vars.any ρ.1.null <;> cases b.vars.any ρ.1.null <;> rfl
  · next a b =>
    split at h
    · next hb =>
      rw [leLin_ok h]
      have k := Lin.val_const hb ρ.1.val
      have c := fun k => Lin.val_const (l := { k := k }) rfl ρ.1.val
      simp only [Tm.eval, k.1, k.2, (c _).1, (c _).2, List.any_nil]
      cases a.vars.any ρ.1.null
      · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, lePt]
        rw [decide_eq_decide]
        have := days_le (a.val ρ.1.val) (b.k - cond strict 1 0)
        omega
      · rfl
    · cases h
  · next a b =>
    split at h
    · next ha =>
      rw [leLin_ok h]
      have k := Lin.val_const ha ρ.1.val
      have c := fun k => Lin.val_const (l := { k := k }) rfl ρ.1.val
      simp only [Tm.eval, k.1, k.2, (c _).1, (c _).2, List.any_nil]
      cases b.vars.any ρ.1.null
      · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, lePt]
        rw [decide_eq_decide]
        have := le_days (b.val ρ.1.val) (a.k + cond strict 1 0)
        omega
      · rfl
    · cases h
  · cases h
  · cases h; simp [Tm.eval, Term.isNull, Term.val]
  · next a b _ =>
    cases h
    simp only [Form2.ev, Form.eval_atom, evalAtom, Atom.eval, Tm.eval]
    cases a.isNull ρ.2.null <;> cases b.isNull ρ.2.null <;> try rfl
    cases strict with
    | true =>
      simp only [lePt, cond, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false]
      show (!decide (_ < addNul _ 1)) = _
      rw [← decide_not, decide_eq_decide]; exact (lt_iff_addNul_le _ _).symm
    | false => rfl
  all_goals
    cases h
    simp only [Form2.ev, Form.eval_ff, Tm.eval]
    split <;> split <;> rfl

/-! ## Values by cases -/

/-- The possible values, each one with the condition under which it applies. If none applies, the value is null. -/
abbrev Cases := List (Form2 × Tm)

/-- `S` describes the value `v`. -/
def Den (ρ : Env2) (S : Cases) (v : Option Pt) : Prop :=
  (∀ c ∈ S, c.1.ev ρ = true → c.2.eval ρ = v) ∧ (v ≠ none → ∃ c ∈ S, c.1.ev ρ = true)

theorem den_const (ρ : Env2) (v : Option Pt) : Den ρ [(.tt, .ofPt v)] v :=
  ⟨fun c h _ => by cases List.mem_singleton.mp h; exact Tm.eval_ofPt ρ v, fun _ => ⟨_, List.mem_singleton.mpr rfl, rfl⟩⟩

namespace Cases

def hasVal (S : Cases) : Form2 := .any (S.map fun c => .mkAnd c.1 c.2.hasVal)

theorem ev_hasVal {ρ : Env2} {S : Cases} {v : Option Pt} (h : Den ρ S v) : S.hasVal.ev ρ = v.isSome := by
  simp only [hasVal, Form2.ev, Form.eval_any, List.any_map]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, e⟩
    simp only [Function.comp, Form.eval_mkAnd, Bool.and_eq_true] at e
    rw [← h.1 c hc e.1, ← Tm.ev_hasVal]; exact e.2
  · intro hv
    obtain ⟨c, hc, e⟩ := h.2 (by rintro rfl; cases hv)
    refine ⟨c, hc, ?_⟩
    simp only [Function.comp, Form.eval_mkAnd, Bool.and_eq_true]
    exact ⟨e, by have := Tm.ev_hasVal ρ c.2; rw [h.1 c hc e] at this; exact this.trans hv⟩

/-- All the results, if there is no `none`. -/
def seq {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: l => (seq l).map (a :: ·)

theorem mem_seq {α : Type} {l : List (Option α)} {l' : List α} (h : seq l = some l') {a : α} : a ∈ l' ↔ some a ∈ l := by
  induction l generalizing l' with
  | nil => cases h; simp
  | cons x l ih =>
    cases x with
    | none => cases h
    | some b =>
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih hm]

theorem not_none_seq {α : Type} {l : List (Option α)} {l' : List α} (h : seq l = some l') : none ∉ l := by
  induction l generalizing l' with
  | nil => simp
  | cons x l ih =>
    cases x with
    | none => cases h
    | some b => obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih hm]

/-- `A < B` or `A ≤ B`, for every pair of possible values. -/
def le (strict : Bool) (A B : Cases) : Option Form2 :=
  (seq (A.flatMap fun a => B.map fun b => (leTm strict a.2 b.2).map fun f => .mkAnd (.mkAnd a.1 b.1) f)).map .any

theorem le_ok {strict : Bool} {A B : Cases} {f : Form2} {ρ : Env2} {v w : Option Pt} (h : A.le strict B = some f)
    (hA : Den ρ A v) (hB : Den ρ B w) : f.ev ρ = lePt strict v w := by
  obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Form2.ev, Form.eval_any, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, e⟩
    have hg := (mem_seq hf).mp hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨b, hb, hg⟩ := List.mem_map.mp hg
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hg
    simp only [Form.eval_mkAnd, Bool.and_eq_true] at e
    have := leTm_ok ht ρ
    rw [← hA.1 a ha e.1.1, ← hB.1 b hb e.1.2, ← this]; exact e.2
  · intro e
    have nv : v ≠ none := by rintro rfl; cases e
    have nw : w ≠ none := by rintro rfl; cases v with
      | none => cases e
      | some p => cases p <;> cases e
    obtain ⟨a, ha, ea⟩ := hA.2 nv
    obtain ⟨b, hb, eb⟩ := hB.2 nw
    have mem : (leTm strict a.2 b.2).map (fun f => .mkAnd (.mkAnd a.1 b.1) f) ∈
        A.flatMap fun a => B.map fun b => (leTm strict a.2 b.2).map fun f => Form.mkAnd (.mkAnd a.1 b.1) f :=
      List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    cases ht : leTm strict a.2 b.2 with
    | none => rw [ht] at mem; exact absurd mem (not_none_seq hf)
    | some t =>
      rw [ht] at mem
      refine ⟨_, (mem_seq hf).mpr mem, ?_⟩
      simp only [Form.eval_mkAnd, Bool.and_eq_true]
      refine ⟨⟨ea, eb⟩, ?_⟩
      have := leTm_ok ht ρ
      rw [hA.1 a ha ea, hB.1 b hb eb, e] at this; exact this

/-- A yes-or-no value: when it is true and when it is false. -/
def bool (t f : Form2) : Cases := [(t, .int { k := 1 }), (f, .int { k := 0 })]

def pb (b : Bool) : Pt := .int (cond b 1 0)

theorem den_bool {ρ : Env2} {t f : Form2} {v : Option Bool} (ht : t.ev ρ = (v == some true)) (hf : f.ev ρ = (v == some false)) :
    Den ρ (bool t f) (v.map pb) := by
  have c := fun n => Tm.eval_ofPt ρ (some (.int n))
  constructor
  · intro d hd e
    simp only [bool, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [ht, beq_iff_eq] at e; subst e; exact c 1
    · rw [hf, beq_iff_eq] at e; subst e; exact c 0
  · intro hv
    rcases v with _ | _ | _
    · exact absurd rfl hv
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hf⟩
    · exact ⟨_, List.mem_cons_self, ht⟩

/-- When a yes-or-no value is true, and when it is false. -/
def parts (S : Cases) : Option (Form2 × Form2) :=
  match S with
  | [(t, .int ⟨none, none, 1⟩), (f, .int ⟨none, none, 0⟩)] => some (t, f)
  | _ => match le false [(.tt, .int { k := 1 })] S, le false S [(.tt, .int { k := 0 })] with
    | some t, some f => some (t, f)
    | _, _ => none

theorem parts_ok {S : Cases} {t f : Form2} {ρ : Env2} {v : Option Bool} (h : S.parts = some (t, f)) (hS : Den ρ S (v.map pb)) :
    t.ev ρ = (v == some true) ∧ f.ev ρ = (v == some false) := by
  have c := fun n => Tm.eval_ofPt ρ (some (.int n))
  unfold parts at h; split at h
  · cases h
    constructor
    · rw [Bool.eq_iff_iff]; constructor
      · intro e; have := hS.1 _ List.mem_cons_self e
        rw [show Tm.eval ρ (.int ⟨none, none, 1⟩) = _ from c 1] at this
        rcases v with _ | _ | _ <;> first | rfl | (simp [pb] at this)
      · intro e; rw [beq_iff_eq] at e; subst e
        obtain ⟨d, hd, e⟩ := hS.2 (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact e
        · have := hS.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) e
          rw [show Tm.eval ρ (.int ⟨none, none, 0⟩) = _ from c 0] at this; simp [pb] at this
    · rw [Bool.eq_iff_iff]; constructor
      · intro e; have := hS.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) e
        rw [show Tm.eval ρ (.int ⟨none, none, 0⟩) = _ from c 0] at this
        rcases v with _ | _ | _ <;> first | rfl | (simp [pb] at this)
      · intro e; rw [beq_iff_eq] at e; subst e
        obtain ⟨d, hd, e⟩ := hS.2 (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · have := hS.1 _ List.mem_cons_self e
          rw [show Tm.eval ρ (.int ⟨none, none, 1⟩) = _ from c 1] at this; simp [pb] at this
        · exact e
  · split at h
    · next h1 h2 =>
      cases h
      rw [le_ok h1 (den_const ρ (some (.int 1))) hS, le_ok h2 hS (den_const ρ (some (.int 0)))]
      rcases v with _ | _ | _ <;> exact ⟨rfl, rfl⟩
    · cases h

end Cases

/-! ## Sums and differences

The result of `a - b` on 64 bits is the true difference, or the true difference plus or minus `2^64`. Each of the three
becomes a possible value, with the condition under which it applies. -/

/-- What is left of a number that goes around at `±H`. -/
def wrap (H r : Int) : Int := if H ≤ r then r - 2 * H else if r < -H then r + 2 * H else r

/-- `pos - neg + k`, when at most one unknown is left on each side. -/
def Lin.make (pos neg : List Nat) (k : Int) : Option Lin :=
  match cancel pos neg with
  | ([], []) => some { k }
  | ([i], []) => some { pos := some i, k }
  | ([], [j]) => some { neg := some j, k }
  | ([i], [j]) => some { pos := some i, neg := some j, k }
  | _ => none

theorem Lin.make_val {pos neg : List Nat} {k : Int} {l : Lin} (h : Lin.make pos neg k = some l) (v : Nat → Int) :
    l.val v = total v pos - total v neg + k := by
  rw [cancel_total]
  unfold Lin.make at h
  split at h <;> first | cases h | skip
  all_goals (next e => rw [e]; simp [Lin.val, at_, total])

theorem Lin.make_vars {pos neg : List Nat} {k : Int} {l : Lin} (h : Lin.make pos neg k = some l) : ∀ i ∈ l.vars, i ∈ pos ++ neg := by
  have sub := cancel_sub pos neg
  unfold Lin.make at h
  split at h <;> first | cases h | skip
  all_goals (next e => rw [e] at sub; intro i hi; simp only [Lin.vars, Option.toList] at hi; simp_all <;> grind)

/-- `a + b`, or `a - b`. -/
def Lin.join (minus : Bool) (a b : Lin) : Option Lin :=
  if minus then Lin.make (a.pos.toList ++ b.neg.toList) (b.pos.toList ++ a.neg.toList) (a.k - b.k)
  else Lin.make (a.pos.toList ++ b.pos.toList) (a.neg.toList ++ b.neg.toList) (a.k + b.k)

def joined (minus : Bool) (a b : Int) : Int := if minus then a - b else a + b

theorem Lin.join_ok {minus : Bool} {a b l : Lin} (h : Lin.join minus a b = some l) (v : Nat → Int) :
    l.val v = joined minus (a.val v) (b.val v) ∧ ∀ i ∈ l.vars, i ∈ a.vars ++ b.vars := by
  have one : ∀ o : Option Nat, total v o.toList = at_ v o := by intro o; cases o <;> simp [total, at_]
  have app : ∀ l r, total v (l ++ r) = total v l + total v r := by intro l r; simp [total, List.sum_append]
  unfold Lin.join at h; split at h
  · next m =>
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Lin.make_val h, joined, ite_eq_left m, app, app, one, one, one, one]; simp only [Lin.val]; omega
    · have := Lin.make_vars h i hi; simp only [List.mem_append, Lin.vars] at this ⊢; grind
  · next m =>
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Lin.make_val h, joined, ite_eq_right m, app, app, one, one, one, one]; simp only [Lin.val]; omega
    · have := Lin.make_vars h i hi; simp only [List.mem_append, Lin.vars] at this ⊢; grind

namespace Cases

/-- The result, as it is or in whole days. -/
def out (days : Bool) (l : Lin) : Tm := if days then .days l else .int l
def outVal (days : Bool) (n : Int) : Int := if days then n.tdiv dayLen else n

/-- `l + m` or `l - m` going around at `±H`, when `g` holds. -/
def sum1 (minus days : Bool) (H : Int) (g : Form2) (l m : Lin) : Option Cases := do
  let r ← Lin.join minus l m
  let g := Form.mkAnd g (allVals (l.vars ++ m.vars))
  let over ← leLin { k := H } 0 r
  let under ← leLin r 1 { k := -H }
  some [(.mkAnd g (.mkAnd (.mkNot over) (.mkNot under)), out days r), (.mkAnd g over, out days { r with k := r.k - 2 * H }),
    (.mkAnd g under, out days { r with k := r.k + 2 * H })]

def sum2 (minus days : Bool) (H : Int) (a b : Form2 × Tm) : Option Cases :=
  match a.2, b.2 with
  | .int l, .int m => sum1 minus days H (.mkAnd a.1 b.1) l m
  | .days _, _ | _, .days _ => none
  | _, _ => some []

def sum (minus days : Bool) (H : Int) (A B : Cases) : Option Cases :=
  (seq (A.flatMap fun a => B.map (sum2 minus days H a))).map List.flatten

theorem sum1_ok {minus days : Bool} {H : Int} (hH : 0 < H) {g : Form2} {l m : Lin} {C : Cases} (h : sum1 minus days H g l m = some C) (ρ : Env2) :
    (∀ c ∈ C, c.1.ev ρ = true → g.ev ρ = true ∧ (l.vars ++ m.vars).any ρ.1.null = false ∧
      c.2.eval ρ = some (.int (outVal days (wrap H (joined minus (l.val ρ.1.val) (m.val ρ.1.val)))))) ∧
    (g.ev ρ = true → (l.vars ++ m.vars).any ρ.1.null = false → ∃ c ∈ C, c.1.ev ρ = true) := by
  simp only [sum1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨r, hr, over, ho, under, hu, rfl⟩ := h
  have hr := Lin.join_ok hr ρ.1.val
  have hv := ev_allVals ρ (l.vars ++ m.vars)
  have ho := leLin_ok ho ρ
  have hu := leLin_ok hu ρ
  have kc : ∀ k : Int, Lin.val ρ.1.val { k := k } = k := fun k => by simp [Lin.val, at_]
  have kv : ∀ k : Int, Lin.vars { k := k } = [] := fun k => rfl
  rw [kc, kv] at ho hu
  simp only [List.any_nil, Bool.not_false, Bool.true_and, Bool.and_true] at ho hu
  have nn : (l.vars ++ m.vars).any ρ.1.null = false → r.vars.any ρ.1.null = false := fun h => by
    rw [← Bool.not_eq_true, List.any_eq_true] at h ⊢
    exact fun ⟨i, hi, hn⟩ => h ⟨i, hr.2 i hi, hn⟩
  have ev : ∀ k : Int, r.vars.any ρ.1.null = false → (out days { r with k := k }).eval ρ = some (.int (outVal days (r.val ρ.1.val - r.k + k))) := fun k h => by
    have h' : Lin.vars { r with k := k } = r.vars := rfl
    have e : Lin.val ρ.1.val { r with k := k } = r.val ρ.1.val - r.k + k := by simp only [Lin.val]; omega
    cases days <;> simp [out, outVal, Tm.eval, h', h, e]
  rw [← hr.1]
  constructor
  · intro c hc e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [Form2.ev, Form.eval_mkAnd, Form.eval_mkNot, Bool.and_eq_true, Bool.not_eq_true'] at e <;>
      have hn := hv.symm.trans e.1.2 <;> rw [Bool.not_eq_true'] at hn <;> have hn' := nn hn <;> refine ⟨e.1.1, hn, ?_⟩
    · have h1 := ho.symm.trans e.2.1; have h2 := hu.symm.trans e.2.2
      simp only [hn', Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at h1 h2
      have := ev r.k hn'
      refine this.trans ?_
      rw [wrap, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 3; omega
    · have h1 := ho.symm.trans e.2
      simp only [hn', Bool.not_false, Bool.true_and, decide_eq_true_eq] at h1
      rw [ev _ hn', wrap, ite_eq_left (by omega)]; congr 3; omega
    · have h1 := hu.symm.trans e.2
      simp only [hn', Bool.not_false, Bool.true_and, decide_eq_true_eq] at h1
      rw [ev _ hn', wrap, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 3; omega
  · intro hg hn
    have hn' := nn hn
    simp only [hn', Bool.not_false, Bool.true_and] at ho hu
    rw [hn] at hv
    by_cases h1 : H + 0 ≤ r.val ρ.1.val
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true]
      exact ⟨⟨hg, hv⟩, ho.trans (decide_eq_true h1)⟩
    · by_cases h2 : r.val ρ.1.val + 1 ≤ -H
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true]
        exact ⟨⟨hg, hv⟩, hu.trans (decide_eq_true h2)⟩
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [Form2.ev, Form.eval_mkAnd, Form.eval_mkNot, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨hg, hv⟩, ho.trans (decide_eq_false h1), hu.trans (decide_eq_false h2)⟩

theorem sum_ok {minus days : Bool} {H : Int} (hH : 0 < H) {A B C : Cases} {ρ : Env2} {x y : Option Int} (h : sum minus days H A B = some C)
    (hA : Den ρ A (x.map .int)) (hB : Den ρ B (y.map .int)) :
    Den ρ C ((lift2 (fun a b => some (outVal days (wrap H (joined minus a b)))) x y).map .int) := by
  obtain ⟨Cs, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have evi : ∀ l : Lin, (Tm.int l).eval ρ = if l.vars.any ρ.1.null then none else some (.int (l.val ρ.1.val)) := fun _ => rfl
  constructor
  · intro c hc e
    obtain ⟨D, hD, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨a, ha, hD⟩ := List.mem_flatMap.mp ((mem_seq hs).mp hD)
    obtain ⟨b, hb, hD⟩ := List.mem_map.mp hD
    unfold sum2 at hD
    split at hD
    · next l m el em =>
      obtain ⟨hg, hn, hv⟩ := (sum1_ok hH hD ρ).1 c hc e
      simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true] at hg
      have va := hA.1 a ha hg.1; have vb := hB.1 b hb hg.2
      rw [List.any_append, Bool.or_eq_false_iff] at hn
      rw [el, evi, hn.1] at va; rw [em, evi, hn.2] at vb
      rw [hv]
      cases x <;> cases y <;> simp_all [lift2]
    · cases hD
    · cases hD
    · cases hD; cases hc
  · intro hv
    cases x with
    | none => exact absurd rfl hv
    | some x => cases y with
      | none => exact absurd rfl hv
      | some y =>
        obtain ⟨a, ha, ea⟩ := hA.2 (by simp)
        obtain ⟨b, hb, eb⟩ := hB.2 (by simp)
        have va := hA.1 a ha ea; have vb := hB.1 b hb eb
        have mem : sum2 minus days H a b ∈ A.flatMap fun a => B.map (sum2 minus days H a) :=
          List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩
        unfold sum2 at mem
        split at mem
        · next l m el em =>
          rw [el, evi] at va; rw [em, evi] at vb
          have nl : l.vars.any ρ.1.null = false := by cases k : l.vars.any ρ.1.null <;> simp_all
          have nm : m.vars.any ρ.1.null = false := by cases k : m.vars.any ρ.1.null <;> simp_all
          cases k : sum1 minus days H (.mkAnd a.1 b.1) l m with
          | none => rw [k] at mem; exact absurd mem (not_none_seq hs)
          | some D =>
            rw [k] at mem
            obtain ⟨c, hc, e⟩ := (sum1_ok hH k ρ).2 (by simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true]; exact ⟨ea, eb⟩)
              (by rw [List.any_append, nl, nm]; rfl)
            exact ⟨c, List.mem_flatten.mpr ⟨D, (mem_seq hs).mpr mem, hc⟩, e⟩
        · exact absurd mem (not_none_seq hs)
        · exact absurd mem (not_none_seq hs)
        · next h1 h2 h3 =>
          cases el : a.2 with
          | null => rw [el] at va; cases va
          | days l => exact (h1 l el).elim
          | str s => rw [el] at va; simp only [Tm.eval] at va; split at va <;> simp at va
          | int l => cases em : b.2 with
            | null => rw [em] at vb; cases vb
            | days l => exact (h2 l em).elim
            | str s => rw [em] at vb; simp only [Tm.eval] at vb; split at vb <;> simp at vb
            | int m => exact (h3 l m el em).elim

end Cases

/-! ## Equal expressions

Functions cannot be compared, so this is a sufficient test: it recognizes the same column, the same constants and the
same known operations. -/

/-- A value with its type. -/
abbrev AnyVal := (t : DType) × Option t.Val

def sameVal : (t : DType) → t.Val → t.Val → Bool
  | .bool, a, b => decide ((a : Bool) = b)
  | .int32, a, b => decide ((a : Int32) = b)
  | .int8, a, b => decide ((a : Int8) = b)
  | .int16, a, b => decide ((a : Int16) = b)
  | .uint8, a, b => decide ((a : UInt8) = b)
  | .uint16, a, b => decide ((a : UInt16) = b)
  | .uint32, a, b => decide ((a : UInt32) = b)
  | .uint64, a, b => decide ((a : UInt64) = b)
  | .int64, a, b => decide ((a : Int64) = b)
  | .timestamp, a, b => decide ((a : Timestamp) = b)
  | .date, a, b => decide ((a : Date) = b)
  | .timestampMs, a, b => decide ((a : TimestampMs) = b)
  | .timestampNs, a, b => decide ((a : TimestampNs) = b)
  | .time, a, b => decide ((a : Time) = b)
  | .decimal p s ok, a, b => decide ((a : Decimal p s ok) = b)
  | .decimal128 p s ok, a, b => decide ((a : Decimal128 p s ok) = b)
  | .utf8, a, b => decide ((a : String) = b)
  | .float64, a, b => decide (Float.toBits a = Float.toBits b)
  | .float32, a, b => decide (Float32.toBits a = Float32.toBits b)

theorem sameVal_ok : (t : DType) → {a b : t.Val} → sameVal t a b = true → a = b
  | .bool, _, _, h | .int8, _, _, h | .int16, _, _, h | .int32, _, _, h | .int64, _, _, h | .uint8, _, _, h | .uint16, _, _, h | .uint32, _, _, h | .uint64, _, _, h | .timestamp, _, _, h | .date, _, _, h | .timestampMs, _, _, h | .timestampNs, _, _, h | .time, _, _, h | .decimal _ _ _, _, _, h | .decimal128 _ _ _, _, _, h | .utf8, _, _, h => of_decide_eq_true h
  | .float64, a, b, h => by rw [← Float.ofBits_toBits a, of_decide_eq_true h, Float.ofBits_toBits]
  | .float32, a, b, h => by rw [← Float32Key.ofBits_toBits a, of_decide_eq_true h, Float32Key.ofBits_toBits]

/-- The same known function. -/
def sameTag {t u t' u' : DType} {f : t.Val → Option u.Val} {g : t'.Val → Option u'.Val} : Tag1 f → Tag1 g → Bool
  | .isNaN, .isNaN | .isNotNaN, .isNotNaN | .lenChars, .lenChars => true
  | .contains p, .contains q | .startsWith p, .startsWith q | .endsWith p, .endsWith q => p == q
  | _, _ => false

theorem sameTag_ok {t u t' u' : DType} {f : t.Val → Option u.Val} {g : t'.Val → Option u'.Val} {x : Tag1 f} {y : Tag1 g}
    (h : sameTag x y = true) (v : Option t.Val) (w : Option t'.Val) (e : (⟨t, v⟩ : AnyVal) = ⟨t', w⟩) :
    (⟨u, v.bind f⟩ : AnyVal) = ⟨u', w.bind g⟩ := by
  cases x <;> cases y <;> simp only [sameTag, beq_iff_eq, Bool.false_eq_true] at h <;> (try subst h) <;> cases e <;> rfl

def sameTag2 {t u v t' u' v' : DType} {f : t.Val → u.Val → Option v.Val} {g : t'.Val → u'.Val → Option v'.Val} : Tag2 f → Tag2 g → Bool
  | .add64, .add64 | .sub64, .sub64 | .mul64, .mul64 | .add32, .add32 | .sub32, .sub32 | .mul32, .mul32 | .totalDays, .totalDays => true
  | _, _ => false

theorem sameTag2_ok {t u v t' u' v' : DType} {f : t.Val → u.Val → Option v.Val} {g : t'.Val → u'.Val → Option v'.Val} {x : Tag2 f} {y : Tag2 g}
    (h : sameTag2 x y = true) (a : Option t.Val) (b : Option u.Val) (a' : Option t'.Val) (b' : Option u'.Val)
    (e : (⟨t, a⟩ : AnyVal) = ⟨t', a'⟩) (e' : (⟨u, b⟩ : AnyVal) = ⟨u', b'⟩) : (⟨v, lift2 f a b⟩ : AnyVal) = ⟨v', lift2 g a' b'⟩ := by
  cases x <;> cases y <;> simp only [sameTag2, Bool.false_eq_true] at h <;> cases e <;> cases e' <;> rfl

def same : {t u : DType} → Expr σ t → Expr σ u → Bool
  | _, _, .col i, .col j => i.toNat == j.toNat
  | t, u, .lit v, .lit w => if h : t = u then
      match v, w with
      | none, none => true
      | some v, some w => sameVal u (h ▸ v) w
      | _, _ => false
    else false
  | _, _, .mapK _ _ K a, .mapK _ _ L b => (match K.tag, L.tag with | some x, some y => sameTag x y | _, _ => false) && same a b
  | _, _, .zipK _ _ K a b, .zipK _ _ L a' b' =>
    (match K.tag, L.tag with | some x, some y => sameTag2 x y | _, _ => false) && same a a' && same b b'
  | _, _, .cmp _ op _ _ a b, .cmp _ op' _ _ a' b' => decide (op = op') && same a a' && same b b'
  | _, _, .and a b, .and a' b' | _, _, .or a b, .or a' b' => same a a' && same b b'
  | _, _, .isNull a, .isNull b => same a b
  | _, _, .fillNull a b, .fillNull a' b' => same a a' && same b b'
  | _, _, .cond c a b, .cond c' a' b' => same c c' && same a a' && same b b'
  | _, _, _, _ => false

theorem getIdx_toNat {t u : DType} (i : Idx σ t) (j : Idx σ u) (h : i.toNat = j.toNat) (r : Row σ) :
    (⟨t, r.getIdx i⟩ : AnyVal) = ⟨u, r.getIdx j⟩ := by
  induction i with
  | here => cases j with
    | here => rfl
    | there j => cases h
  | there i ih => cases j with
    | here => cases h
    | there j => exact ih j (Nat.succ.inj h) r.2

theorem val_eq {t : DType} {v w : Option t.Val} (h : (⟨t, v⟩ : AnyVal) = ⟨t, w⟩) : v = w := eq_of_heq (Sigma.mk.inj h).2

theorem same_ok {t u : DType} {a : Expr σ t} {b : Expr σ u} (h : same a b = true) (r : Row σ) :
    (⟨t, a.eval r⟩ : AnyVal) = ⟨u, b.eval r⟩ := by
  induction a generalizing u with
  | col i => cases b <;> simp only [same, Bool.false_eq_true, beq_iff_eq] at h; exact getIdx_toNat _ _ h r
  | lit v =>
    cases b <;> simp only [same, Bool.false_eq_true] at h
    split at h
    · next w e =>
      subst e
      cases v <;> cases w <;> simp only [Bool.false_eq_true] at h
      · rfl
      · exact congrArg (fun x => (⟨_, some x⟩ : AnyVal)) (sameVal_ok _ h)
    · cases h
  | map | zip | zipOpt => cases b <;> simp only [same, Bool.false_eq_true] at h
  | zipK nm f K a b iha ihb =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h1
    · exact sameTag2_ok h1 _ _ _ _ (iha h2) (ihb h3)
    · cases h1
  | mapK nm f K a ih =>
    cases b <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · exact sameTag_ok h1 _ _ (ih h2)
    · cases h1
  | cmp nm op f hf a b iha ihb =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rename_i t' nm' op' f' hf' a' b'
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    have h1 := iha h1; have h2 := ihb h2
    obtain rfl := (Sigma.mk.inj h1).1
    simp only [eval]
    rw [val_eq h1, val_eq h2, show f = f' from funext fun x => funext fun y => (hf x y).trans (hf' x y).symm]
  | and a b iha ihb | or a b iha ihb =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [eval]; rw [val_eq (iha h.1), val_eq (ihb h.2)]
  | isNull a ih =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true] at h
    have h := ih h
    obtain rfl := (Sigma.mk.inj h).1
    simp only [eval]; rw [val_eq h]
  | fillNull a b iha ihb =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    have h1 := iha h.1; have h2 := ihb h.2
    obtain rfl := (Sigma.mk.inj h1).1
    simp only [eval]; rw [val_eq h1, val_eq h2]
  | cond c a b ihc iha ihb =>
    cases ‹Expr σ u› <;> simp only [same, Bool.false_eq_true, Bool.and_eq_true] at h
    have h0 := ihc h.1.1; have h1 := iha h.1.2; have h2 := ihb h.2
    obtain rfl := (Sigma.mk.inj h1).1
    simp only [eval]; rw [val_eq h0, val_eq h1, val_eq h2]

/-! ## The unknowns -/

/-- What each unknown stands for, by position. -/
abbrev Table (σ : Schema) := List ((t : DType) × Expr σ t)

/-- The unknown `i`, of type `t`. -/
def unk (t : DType) (i : Nat) : Tm := if t = .utf8 then .str (.var i) else .int { pos := some i }

/-- The value of `e` on `r`, as a point. -/
def pt {t : DType} (e : Expr σ t) (r : Row σ) : Option Pt := (e.eval r).map (point t)

/-- `ρ` gives each unknown the value it has on the row. -/
def Agree (r : Row σ) (u : Table σ) (ρ : Env2) : Prop :=
  ∀ i x, u[i]? = some x → (unk x.1 i).eval ρ = pt x.2 r

theorem Agree.mono {r : Row σ} {u u' : Table σ} {ρ : Env2} (h : Agree r u' ρ) (p : u <+: u') : Agree r u ρ := by
  obtain ⟨l, rfl⟩ := p
  intro i x hx
  exact h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx)

/-- The unknown of an expression: the one it already has, or a new one. -/
def intern {t : DType} (e : Expr σ t) (u : Table σ) : Nat × Table σ :=
  let i := u.findIdx fun x => same x.2 e
  if i < u.length then (i, u) else (u.length, u ++ [⟨t, e⟩])

theorem intern_sub {t : DType} (e : Expr σ t) (u : Table σ) : u <+: (intern e u).2 := by
  unfold intern; dsimp only; split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem intern_ok {t : DType} (e : Expr σ t) (u : Table σ) {r : Row σ} {ρ : Env2} (h : Agree r (intern e u).2 ρ) :
    (unk t (intern e u).1).eval ρ = pt e r := by
  unfold intern at h ⊢; dsimp only at h ⊢; split
  · next hi =>
    rw [ite_eq_left hi] at h
    have hs := List.findIdx_getElem (w := hi)
    have hs := same_ok hs r
    have hv := h _ _ (List.getElem?_eq_getElem hi)
    generalize u[u.findIdx fun x => same x.2 e] = x at hs hv
    obtain ⟨t', e'⟩ := x
    dsimp only at hs hv ⊢
    obtain rfl := (Sigma.mk.inj hs).1
    rw [hv, pt, pt, val_eq hs]
  · next hi =>
    rw [ite_eq_right hi] at h
    exact h u.length ⟨t, e⟩ (by simp)

/-! ## Comparisons and constants -/

namespace Cases

theorem lePt_map {t : DType} (x y : Option t.Val) :
    lePt true (x.map (point t)) (y.map (point t)) = (lift2 (fun a b => some (t.ordLt a b)) x y == some true) ∧
    lePt false (x.map (point t)) (y.map (point t)) = (lift2 (fun a b => some (!t.ordLt b a)) x y == some true) := by
  cases x <;> cases y
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rename_i a; constructor <;> (simp only [Option.map, lift2]; cases point t a <;> rfl)
  · rename_i a b
    have := lePt_point t a b
    simp only [Option.map, lift2, this]
    constructor
    · cases t.ordLt a b <;> rfl
    · cases t.ordLt b a <;> rfl

/-- The comparison `op` of two values. -/
def cmp (op : CmpOp) (A B : Cases) : Option Cases :=
  match op with
  | .lt => do some (bool (← le true A B) (← le false B A))
  | .le => do some (bool (← le false A B) (← le true B A))
  | .gt => do some (bool (← le true B A) (← le false A B))
  | .ge => do some (bool (← le false B A) (← le true A B))
  | .eq => do some (bool (.mkAnd (← le false A B) (← le false B A)) (.mkOr (← le true A B) (← le true B A)))
  | .ne => do some (bool (.mkOr (← le true A B) (← le true B A)) (.mkAnd (← le false A B) (← le false B A)))

theorem cmp_ok {op : CmpOp} {t : DType} {A B C : Cases} {ρ : Env2} {x y : Option t.Val} (h : cmp op A B = some C)
    (hA : Den ρ A (x.map (point t))) (hB : Den ρ B (y.map (point t))) :
    Den ρ C ((lift2 (fun a b => some (op.run t a b)) x y).map pb) := by
  have L : ∀ {f}, le true A B = some f → f.ev ρ = (lift2 (fun a b => some (t.ordLt a b)) x y == some true) := fun h => (le_ok h hA hB).trans (lePt_map x y).1
  have L' : ∀ {f}, le false A B = some f → f.ev ρ = (lift2 (fun a b => some (!t.ordLt b a)) x y == some true) := fun h => (le_ok h hA hB).trans (lePt_map x y).2
  have G : ∀ {f}, le true B A = some f → f.ev ρ = (lift2 (fun a b => some (t.ordLt a b)) y x == some true) := fun h => (le_ok h hB hA).trans (lePt_map y x).1
  have G' : ∀ {f}, le false B A = some f → f.ev ρ = (lift2 (fun a b => some (!t.ordLt b a)) y x == some true) := fun h => (le_ok h hB hA).trans (lePt_map y x).2
  cases op <;> simp only [cmp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  case eq | ne =>
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := h
    apply den_bool <;> simp only [Form2.ev, Form.eval_mkAnd, Form.eval_mkOr]
    all_goals
      first
      | rw [show a.eval _ = _ from L ha, show b.eval _ = _ from G hb]
      | rw [show a.eval _ = _ from L' ha, show b.eval _ = _ from G' hb]
      | rw [show c.eval _ = _ from L hc, show d.eval _ = _ from G hd]
      | rw [show c.eval _ = _ from L' hc, show d.eval _ = _ from G' hd]
      cases x <;> cases y <;> first
        | rfl
        | (rename_i p q; simp only [lift2, CmpOp.run, DType.beq_eq_ordLt]; cases t.ordLt p q <;> cases t.ordLt q p <;> rfl)
  all_goals
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    apply den_bool
    all_goals
      first
      | rw [L ha] | rw [L' ha] | rw [G ha] | rw [G' ha] | rw [L hb] | rw [L' hb] | rw [G hb] | rw [G' hb]
      cases x <;> cases y <;> first
        | rfl
        | (rename_i p q; simp only [lift2, CmpOp.run]; cases t.ordLt p q <;> cases t.ordLt q p <;> rfl)

/-- Is the value one of these? -/
def isIn (A : Cases) (ps : List Pt) : Option Cases :=
  (seq (ps.map fun p => do some (Form.mkAnd (← le false A [(.tt, .ofPt (some p))]) (← le false [(.tt, .ofPt (some p))] A)))).map fun fs =>
    bool (.any fs) (.mkAnd A.hasVal (.mkNot (.any fs)))

theorem isIn_ok {t : DType} {A C : Cases} {ρ : Env2} {x : Option t.Val} {vs : List t.Val} (h : isIn A (vs.map (point t)) = some C)
    (hA : Den ρ A (x.map (point t))) : Den ρ C ((x.map fun a => vs.contains a).map pb) := by
  obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have one : ∀ v : t.Val, ∀ g : Form2, (do some (Form.mkAnd (← le false A [(.tt, .ofPt (some (point t v)))]) (← le false [(.tt, .ofPt (some (point t v)))] A))) = some g →
      g.ev ρ = (x.map (· == v) == some true) := by
    intro v g hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have hc := den_const ρ (some (point t v))
    rw [Form2.ev, Form.eval_mkAnd, show a.eval _ = _ from le_ok ha hA hc, show b.eval _ = _ from le_ok hb hc hA,
      show some (point t v) = (some v).map (point t) from rfl, (lePt_map _ _).2, (lePt_map _ _).2]
    cases x with
    | none => rfl
    | some a =>
      simp only [lift2, Option.map, DType.beq_eq_ordLt]
      cases t.ordLt a v <;> cases t.ordLt v a <;> rfl
  have any : (Form.any fs).eval (evalAtom ρ) = (x.map (fun a => vs.contains a) == some true) := by
    rw [Form.eval_any, Bool.eq_iff_iff, List.any_eq_true]
    cases x with
    | none =>
      constructor
      · rintro ⟨g, hg, e⟩
        obtain ⟨p, hp, hg⟩ := List.mem_map.mp ((mem_seq hf).mp hg)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        rw [show g.eval _ = _ from one v g hg] at e; cases e
      · intro e; cases e
    | some a =>
      simp only [Option.map, beq_iff_eq, Option.some.injEq]
      rw [List.contains_eq_any_beq, List.any_eq_true]
      constructor
      · rintro ⟨g, hg, e⟩
        obtain ⟨p, hp, hg⟩ := List.mem_map.mp ((mem_seq hf).mp hg)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        rw [show g.eval _ = _ from one v g hg] at e
        exact ⟨v, hv, by simpa using e⟩
      · rintro ⟨v, hv, e⟩
        have mem := List.mem_map_of_mem (f := fun p => do some (Form.mkAnd (← le false A [(.tt, .ofPt (some p))]) (← le false [(.tt, .ofPt (some p))] A))) (List.mem_map_of_mem (f := point t) hv)
        generalize hk : (do some (Form.mkAnd (← le false A [(.tt, .ofPt (some (point t v)))]) (← le false [(.tt, .ofPt (some (point t v)))] A)) : Option Form2) = k at mem
        cases k with
        | none => exact absurd mem (not_none_seq hf)
        | some g => exact ⟨g, (mem_seq hf).mpr mem, by rw [show g.eval _ = _ from one v g hk]; simpa using e⟩
  apply den_bool
  · exact any
  · rw [Form2.ev, Form.eval_mkAnd, Form.eval_mkNot, any, show A.hasVal.eval _ = _ from ev_hasVal hA]
    cases x with
    | none => rfl
    | some a => simp only [Option.map]; cases vs.contains a <;> rfl

/-- Is the number NaN? It is the last one in the order. -/
def isNaN (A : Cases) : Option Cases := do
  some (bool (← le false [(.tt, .ofPt (some (.int (inf64 + 1))))] A) (← le true A [(.tt, .ofPt (some (.int (inf64 + 1))))]))

theorem isNaN_ok {A C : Cases} {ρ : Env2} {x : Option (DType.Val .float64)} (h : isNaN A = some C)
    (hA : Den ρ A (x.map (point .float64))) : Den ρ C ((x.map fun a => Float.isNaN a).map pb) := by
  simp only [isNaN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have hc := den_const ρ (some (.int (inf64 + 1)))
  have key : ∀ y : Float, (decide (inf64 + 1 ≤ floatNum y) = Float.isNaN y) ∧ decide (floatNum y + 1 ≤ inf64 + 1) = !Float.isNaN y := fun y => by
    have r := (num_range .float64 y).2
    simp only [highest, num] at r
    cases hn : Float.isNaN y with
    | true =>
      have : floatNum y = inf64 + 1 := by unfold floatNum; rw [ite_eq_left hn]
      rw [this]; exact ⟨by simp, by simp [inf64]⟩
    | false =>
      have h1 : floatNum y = Float64Key.rank y.toBits := by unfold floatNum; rw [ite_eq_right (by simp [hn])]
      have : ¬ isNan64 y.toBits := fun k => by rw [(isNaN_toBits y).mpr k] at hn; cases hn
      have h2 : Float64Key.rank y.toBits ≤ inf64 := by
        unfold isNan64 at this; unfold Float64Key.rank inf64
        have := y.toBits.toNat_lt
        split <;> omega
      rw [h1]; constructor
      · simp only [decide_eq_false_iff_not]; omega
      · simp only [Bool.not_false, decide_eq_true_eq]; omega
  apply den_bool
  · rw [le_ok ha hc hA]
    cases x with
    | none => rfl
    | some y => have := (key y).1; simp only [Option.map, point, num, lePt, cond, Int.add_zero, this]; cases Float.isNaN y <;> rfl
  · rw [le_ok hb hA hc]
    cases x with
    | none => rfl
    | some y => have := (key y).2; simp only [Option.map, point, num, lePt, cond, this]; cases Float.isNaN y <;> rfl

/-- The same values, only when `g` holds. -/
def guard (g : Form2) (A : Cases) : Cases := A.map fun c => (.mkAnd g c.1, c.2)

/-- `A` when `g` holds, and `B` when `h` does. -/
theorem den_guard {ρ : Env2} {g h : Form2} {A B : Cases} {v w z : Option Pt} (hA : Den ρ A v) (hB : Den ρ B w)
    (e : h.ev ρ = !g.ev ρ) (k1 : g.ev ρ = true → v = z) (k2 : g.ev ρ = false → w = z) : Den ρ (guard g A ++ guard h B) z := by
  constructor
  · intro c hc k
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc <;>
      (simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true] at k)
    · exact (hA.1 d hd k.2).trans (k1 k.1)
    · exact (hB.1 d hd k.2).trans (k2 (by have := e.symm.trans k.1; simpa using this))
  · intro hz
    cases hg : g.ev ρ with
    | true =>
      obtain ⟨c, hc, k⟩ := hA.2 (k1 hg ▸ hz)
      exact ⟨_, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)), by simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true]; exact ⟨hg, k⟩⟩
    | false =>
      obtain ⟨c, hc, k⟩ := hB.2 (k2 hg ▸ hz)
      exact ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)), by
        simp only [Form2.ev, Form.eval_mkAnd, Bool.and_eq_true]; exact ⟨e.trans (by rw [hg]; rfl), k⟩⟩

end Cases

/-! ## The translation -/

/-- An expression the engine does not look into: an unknown, with a value only when `g` holds. -/
def opaque_ {t : DType} (g : Form2) (e : Expr σ t) (u : Table σ) : Cases × Table σ :=
  ([(g, unk t (intern e u).1)], (intern e u).2)

/-- A function of a yes-or-no value has only two results. -/
def onBool : {t u : DType} → (t.Val → Option u.Val) → Cases → Option Cases
  | .bool, u, f, A => A.parts.map fun p => [(p.1, .ofPt ((f true).map (point u))), (p.2, .ofPt ((f false).map (point u)))]
  | _, _, _, _ => none

/-- What a known function does to the possible values. -/
def known1 : {t u : DType} → {f : t.Val → Option u.Val} → Tag1 f → Cases → Option Cases
  | _, _, _, .isIn (t := t) vs, A => A.isIn (vs.map (point t))
  | _, _, _, .isNaN, A => A.isNaN
  | _, _, _, .isNotNaN, A => A.isNaN.bind (onBool (t := .bool) (u := .bool) fun b => some (!b))
  | _, _, _, _, _ => none

/-- The same for two operands. -/
def known2 : {t u v : DType} → {f : t.Val → u.Val → Option v.Val} → Tag2 f → Cases → Cases → Option Cases
  | _, _, _, _, .add64, A, B => Cases.sum false false (2 ^ 63) A B
  | _, _, _, _, .sub64, A, B => Cases.sum true false (2 ^ 63) A B
  | _, _, _, _, .add32, A, B => Cases.sum false false (2 ^ 31) A B
  | _, _, _, _, .sub32, A, B => Cases.sum true false (2 ^ 31) A B
  | _, _, _, _, .totalDays, A, B => Cases.sum true true (2 ^ 63) A B
  | _, _, _, _, .mul64, _, _ | _, _, _, _, .mul32, _, _ => none

def comp : {t : DType} → Expr σ t → Table σ → Cases × Table σ
  | t, .col i, u => opaque_ .tt (.col (t := t) i) u
  | t, .lit v, u => ([(.tt, .ofPt (v.map (point t)))], u)
  | _, .map n f a, u =>
    let A := comp a u
    match onBool f A.1 with
    | some C => (C, A.2)
    | none => opaque_ A.1.hasVal (.map n f a) A.2
  | _, .mapK n f K a, u =>
    let A := comp a u
    match (K.tag.bind (known1 · A.1)).or (onBool f A.1) with
    | some C => (C, A.2)
    | none => opaque_ A.1.hasVal (.mapK n f K a) A.2
  | _, .zip n f a b, u =>
    let A := comp a u; let B := comp b A.2
    opaque_ (.mkAnd A.1.hasVal B.1.hasVal) (.zip n f a b) B.2
  | _, .zipK n f K a b, u =>
    let A := comp a u; let B := comp b A.2
    match K.tag.bind (known2 · A.1 B.1) with
    | some C => (C, B.2)
    | none => opaque_ (.mkAnd A.1.hasVal B.1.hasVal) (.zipK n f K a b) B.2
  | _, .zipOpt n f K a b, u =>
    let A := comp a u; let B := comp b A.2
    opaque_ .tt (.zipOpt n f K a b) B.2
  | _, .cmp n op f hf a b, u =>
    let A := comp a u; let B := comp b A.2
    match A.1.cmp op B.1 with
    | some C => (C, B.2)
    | none => opaque_ (.mkAnd A.1.hasVal B.1.hasVal) (.cmp n op f hf a b) B.2
  | _, .and a b, u =>
    let A := comp a u; let B := comp b A.2
    match A.1.parts, B.1.parts with
    | some p, some q => (.bool (.mkAnd p.1 q.1) (.mkOr p.2 q.2), B.2)
    | _, _ => opaque_ .tt (.and a b) B.2
  | _, .or a b, u =>
    let A := comp a u; let B := comp b A.2
    match A.1.parts, B.1.parts with
    | some p, some q => (.bool (.mkOr p.1 q.1) (.mkAnd p.2 q.2), B.2)
    | _, _ => opaque_ .tt (.or a b) B.2
  | _, .isNull a, u =>
    let A := comp a u
    (.bool (.mkNot A.1.hasVal) A.1.hasVal, A.2)
  | _, .fillNull a b, u =>
    let A := comp a u; let B := comp b A.2
    (.guard A.1.hasVal A.1 ++ .guard (.mkNot A.1.hasVal) B.1, B.2)
  | _, .cond c a b, u =>
    let C := comp c u; let A := comp a C.2; let B := comp b A.2
    match C.1.parts with
    | some p => (.guard p.1 A.1 ++ .guard (.mkNot p.1) B.1, B.2)
    | none => opaque_ .tt (.cond c a b) B.2

theorem opaque_ok {t : DType} {g : Form2} {e : Expr σ t} {u : Table σ} {r : Row σ} {ρ : Env2} (h : Agree r (opaque_ g e u).2 ρ)
    (hg : pt e r ≠ none → g.ev ρ = true) : Den ρ (opaque_ g e u).1 (pt e r) :=
  ⟨fun c hc _ => by cases List.mem_singleton.mp hc; exact intern_ok e u h, fun hv => ⟨_, List.mem_singleton.mpr rfl, hg hv⟩⟩

theorem onBool_ok {t u : DType} {f : t.Val → Option u.Val} {A C : Cases} {ρ : Env2} {x : Option t.Val}
    (h : onBool f A = some C) (hA : Den ρ A (x.map (point t))) : Den ρ C ((x.bind f).map (point u)) := by
  cases t <;> simp only [onBool] at h
  case bool =>
    obtain ⟨⟨p, q⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have k := Cases.parts_ok (v := x) hp hA
    constructor
    · intro c hc e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have := k.1.symm.trans e; rw [beq_iff_eq] at this; subst this; exact Tm.eval_ofPt _ _
      · have := k.2.symm.trans e; rw [beq_iff_eq] at this; subst this; exact Tm.eval_ofPt _ _
    · intro hv
      rcases x with _ | _ | _
      · exact absurd rfl hv
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, k.2⟩
      · exact ⟨_, List.mem_cons_self, k.1⟩
  all_goals cases h

theorem known1_ok {t u : DType} {f : t.Val → Option u.Val} {T : Tag1 f} {A C : Cases} {ρ : Env2} {x : Option t.Val}
    (h : known1 T A = some C) (hA : Den ρ A (x.map (point t))) : Den ρ C ((x.bind f).map (point u)) := by
  cases T <;> simp only [known1] at h
  case isIn vs => have := Cases.isIn_ok h hA; cases x <;> exact this
  case isNaN => have := Cases.isNaN_ok h hA; cases x <;> exact this
  case isNotNaN =>
    obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
    have := onBool_ok (x := x.map Float.isNaN) h (Cases.isNaN_ok hB hA)
    cases x <;> exact this
  all_goals cases h

theorem wrap64 {a b : Int} {m : Bool} (ha : -2 ^ 63 ≤ a ∧ a < 2 ^ 63) (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    wrap (2 ^ 63) (joined m a b) = (joined m a b).bmod (2 ^ 64) := by
  unfold wrap joined Int.bmod; cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem wrap32 {a b : Int} {m : Bool} (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) :
    wrap (2 ^ 31) (joined m a b) = (joined m a b).bmod (2 ^ 32) := by
  unfold wrap joined Int.bmod; cases m <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem range64 (x : Int64) : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := ⟨x.le_toInt, x.toInt_lt⟩
theorem range32 (x : Int32) : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := ⟨x.le_toInt, x.toInt_lt⟩

theorem known2_ok {t u v : DType} {f : t.Val → u.Val → Option v.Val} {T : Tag2 f} {A B C : Cases} {ρ : Env2} {x : Option t.Val}
    {y : Option u.Val} (h : known2 T A B = some C) (hA : Den ρ A (x.map (point t))) (hB : Den ρ B (y.map (point u))) :
    Den ρ C ((lift2 f x y).map (point v)) := by
  have go : ∀ {minus days : Bool} {H : Int}, 0 < H → Cases.sum minus days H A B = some C →
      ∀ (fx : t.Val → Int) (fy : u.Val → Int), (∀ a, point t a = .int (fx a)) → (∀ b, point u b = .int (fy b)) →
      (∀ a b, (f a b).map (point v) = some (.int (Cases.outVal days (wrap H (joined minus (fx a) (fy b)))))) →
      Den ρ C ((lift2 f x y).map (point v)) := by
    intro minus days H hH h fx fy ex ey ef
    have := Cases.sum_ok (x := x.map fx) (y := y.map fy) hH h
      (by rw [Option.map_map, show (Pt.int ∘ fx) = point t from funext fun a => (ex a).symm]; exact hA)
      (by rw [Option.map_map, show (Pt.int ∘ fy) = point u from funext fun a => (ey a).symm]; exact hB)
    cases x with
    | none => exact this
    | some a => cases y with
      | none => exact this
      | some b => simp only [lift2]; rw [ef]; exact this
  cases T <;> simp only [known2] at h
  case add64 =>
    refine go (by decide) h Int64.toInt Int64.toInt (fun _ => rfl) (fun _ => rfl) fun a b => ?_
    show some (Pt.int (Int64.toInt (a + b))) = _
    rw [wrap64 (range64 a) (range64 b), Int64.toInt_add]; rfl
  case sub64 =>
    refine go (by decide) h Int64.toInt Int64.toInt (fun _ => rfl) (fun _ => rfl) fun a b => ?_
    show some (Pt.int (Int64.toInt (a - b))) = _
    rw [wrap64 (range64 a) (range64 b), Int64.toInt_sub]; rfl
  case add32 =>
    refine go (by decide) h Int32.toInt Int32.toInt (fun _ => rfl) (fun _ => rfl) fun a b => ?_
    show some (Pt.int (Int32.toInt (a + b))) = _
    rw [wrap32 (range32 a) (range32 b), Int32.toInt_add]; rfl
  case sub32 =>
    refine go (by decide) h Int32.toInt Int32.toInt (fun _ => rfl) (fun _ => rfl) fun a b => ?_
    show some (Pt.int (Int32.toInt (a - b))) = _
    rw [wrap32 (range32 a) (range32 b), Int32.toInt_sub]; rfl
  case totalDays =>
    refine go (by decide) h (fun t : Timestamp => t.micros.toInt) (fun t : Timestamp => t.micros.toInt) (fun _ => rfl) (fun _ => rfl) fun a b => ?_
    show some (Pt.int (Int64.toInt ((Timestamp.micros a - Timestamp.micros b) / 86400000000))) = _
    rw [wrap64 (range64 _) (range64 _), Int64.toInt_div_of_ne_right _ _ (by decide), Int64.toInt_sub]; rfl
  all_goals cases h

theorem comp_sub {t : DType} (e : Expr σ t) (u : Table σ) : u <+: (comp e u).2 := by
  induction e generalizing u with
  | col i => exact intern_sub _ _
  | lit v => exact List.prefix_rfl
  | map n f a ih | mapK n f K a ih =>
    simp only [comp]; split
    · exact ih u
    · exact (ih u).trans (intern_sub _ _)
  | zip n f a b iha ihb | zipOpt n f K a b iha ihb => exact ((iha u).trans (ihb _)).trans (intern_sub _ _)
  | zipK n f K a b iha ihb | cmp n op f hf a b iha ihb =>
    simp only [comp]; split
    · exact (iha u).trans (ihb _)
    · exact ((iha u).trans (ihb _)).trans (intern_sub _ _)
  | and a b iha ihb | or a b iha ihb =>
    simp only [comp]; split
    · exact (iha u).trans (ihb _)
    · exact ((iha u).trans (ihb _)).trans (intern_sub _ _)
  | isNull a ih => exact ih u
  | fillNull a b iha ihb => exact (iha u).trans (ihb _)
  | cond c a b ihc iha ihb =>
    simp only [comp]; split
    · exact ((ihc u).trans (iha _)).trans (ihb _)
    · exact (((ihc u).trans (iha _)).trans (ihb _)).trans (intern_sub _ _)

theorem pt_some {t : DType} {e : Expr σ t} {r : Row σ} : (pt e r).isSome = (e.eval r).isSome := by simp [pt]

/-- **The translation says what `Expr.eval` does**, on every row. -/
theorem comp_ok {t : DType} (e : Expr σ t) (u : Table σ) {r : Row σ} {ρ : Env2} (h : Agree r (comp e u).2 ρ) :
    Den ρ (comp e u).1 (pt e r) := by
  induction e generalizing u with
  | col i => exact opaque_ok h fun _ => rfl
  | lit v => exact den_const ρ _
  | map n f a ih =>
    cases hC : onBool f (comp a u).1 with
    | some C => simp only [comp, hC] at h ⊢; exact onBool_ok hC (ih u h)
    | none =>
      simp only [comp, hC] at h ⊢
      refine opaque_ok h fun hv => ?_
      rw [Cases.ev_hasVal (ih u (h.mono (intern_sub _ _))), pt_some]
      simp only [pt, eval] at hv; cases k : a.eval r <;> simp_all
  | mapK n f K a ih =>
    cases hC : (K.tag.bind (known1 · (comp a u).1)).or (onBool f (comp a u).1) with
    | some C =>
      simp only [comp, hC] at h ⊢
      rcases Option.or_eq_some_iff.mp hC with hC | ⟨_, hC⟩
      · obtain ⟨T, _, hT⟩ := Option.bind_eq_some_iff.mp hC
        exact known1_ok hT (ih u h)
      · exact onBool_ok hC (ih u h)
    | none =>
      simp only [comp, hC] at h ⊢
      refine opaque_ok h fun hv => ?_
      rw [Cases.ev_hasVal (ih u (h.mono (intern_sub _ _))), pt_some]
      simp only [pt, eval] at hv; cases k : a.eval r <;> simp_all
  | zipK n f K a b iha ihb =>
    cases hC : K.tag.bind (known2 · (comp a u).1 (comp b (comp a u).2).1) with
    | some C =>
      simp only [comp, hC] at h ⊢
      obtain ⟨T, _, hT⟩ := Option.bind_eq_some_iff.mp hC
      exact known2_ok hT (iha u (h.mono (comp_sub _ _))) (ihb _ h)
    | none =>
      simp only [comp, hC] at h ⊢
      refine opaque_ok h fun hv => ?_
      have hb := h.mono (intern_sub _ _)
      rw [Form2.ev, Form.eval_mkAnd, show Form.eval _ (Cases.hasVal (comp a u).1) = _ from Cases.ev_hasVal (iha u (hb.mono (comp_sub _ _))),
        show Form.eval _ (Cases.hasVal (comp b _).1) = _ from Cases.ev_hasVal (ihb _ hb), pt_some, pt_some]
      simp only [pt, eval] at hv
      cases k : a.eval r <;> cases k' : b.eval r <;> simp_all [lift2]
  | zip n f a b iha ihb =>
    refine opaque_ok h fun hv => ?_
    have hb := h.mono (intern_sub _ _)
    rw [Form2.ev, Form.eval_mkAnd, show Form.eval _ (Cases.hasVal (comp a u).1) = _ from Cases.ev_hasVal (iha u (hb.mono (comp_sub _ _))),
      show Form.eval _ (Cases.hasVal (comp b _).1) = _ from Cases.ev_hasVal (ihb _ hb), pt_some, pt_some]
    simp only [pt, eval] at hv
    cases k : a.eval r <;> cases k' : b.eval r <;> simp_all [lift2]
  | zipOpt => exact opaque_ok h fun _ => rfl
  | cmp n op f hf a b iha ihb =>
    have ff : f = fun x y => some (op.run _ x y) := funext fun x => funext fun y => hf x y
    cases hC : (comp a u).1.cmp op (comp b (comp a u).2).1 with
    | some C =>
      simp only [comp, hC] at h ⊢
      have := Cases.cmp_ok hC (iha u (h.mono (comp_sub _ _))) (ihb _ h)
      simp only [pt, eval]; rw [ff]; exact this
    | none =>
      simp only [comp, hC] at h ⊢
      refine opaque_ok h fun hv => ?_
      have hb := h.mono (intern_sub _ _)
      rw [Form2.ev, Form.eval_mkAnd, show Form.eval _ (Cases.hasVal (comp a u).1) = _ from Cases.ev_hasVal (iha u (hb.mono (comp_sub _ _))),
        show Form.eval _ (Cases.hasVal (comp b _).1) = _ from Cases.ev_hasVal (ihb _ hb), pt_some, pt_some]
      simp only [pt, eval] at hv
      cases k : a.eval r <;> cases k' : b.eval r <;> simp_all [lift2]
  | and a b iha ihb =>
    cases hp : (comp a u).1.parts with
    | none => simp only [comp, hp] at h ⊢; exact opaque_ok h fun _ => rfl
    | some p => cases hq : (comp b (comp a u).2).1.parts with
    | none => simp only [comp, hp, hq] at h ⊢; exact opaque_ok h fun _ => rfl
    | some q =>
      simp only [comp, hp, hq] at h ⊢
      have hp := Cases.parts_ok (v := a.eval r) hp (iha u (h.mono (comp_sub _ _)))
      have hq := Cases.parts_ok (v := b.eval r) hq (ihb _ h)
      apply Cases.den_bool <;> simp only [Form2.ev, Form.eval_mkAnd, Form.eval_mkOr]
      · rw [show p.1.eval _ = _ from hp.1, show q.1.eval _ = _ from hq.1]; simp only [eval]
        rcases a.eval r with _ | _ | _ <;> rcases b.eval r with _ | _ | _ <;> rfl
      · rw [show p.2.eval _ = _ from hp.2, show q.2.eval _ = _ from hq.2]; simp only [eval]
        rcases a.eval r with _ | _ | _ <;> rcases b.eval r with _ | _ | _ <;> rfl
  | or a b iha ihb =>
    cases hp : (comp a u).1.parts with
    | none => simp only [comp, hp] at h ⊢; exact opaque_ok h fun _ => rfl
    | some p => cases hq : (comp b (comp a u).2).1.parts with
    | none => simp only [comp, hp, hq] at h ⊢; exact opaque_ok h fun _ => rfl
    | some q =>
      simp only [comp, hp, hq] at h ⊢
      have hp := Cases.parts_ok (v := a.eval r) hp (iha u (h.mono (comp_sub _ _)))
      have hq := Cases.parts_ok (v := b.eval r) hq (ihb _ h)
      apply Cases.den_bool <;> simp only [Form2.ev, Form.eval_mkAnd, Form.eval_mkOr]
      · rw [show p.1.eval _ = _ from hp.1, show q.1.eval _ = _ from hq.1]; simp only [eval]
        rcases a.eval r with _ | _ | _ <;> rcases b.eval r with _ | _ | _ <;> rfl
      · rw [show p.2.eval _ = _ from hp.2, show q.2.eval _ = _ from hq.2]; simp only [eval]
        rcases a.eval r with _ | _ | _ <;> rcases b.eval r with _ | _ | _ <;> rfl
  | isNull a ih =>
    have := Cases.ev_hasVal (ih u h)
    rw [pt_some] at this
    apply Cases.den_bool (v := some (a.eval r).isNone)
    · rw [Form2.ev, Form.eval_mkNot, show Form.eval _ _ = _ from this]; cases a.eval r <;> rfl
    · rw [this]; cases a.eval r <;> rfl
  | fillNull a b iha ihb =>
    have ha := iha u (h.mono (comp_sub _ _))
    have e := Cases.ev_hasVal ha
    rw [pt_some] at e
    refine Cases.den_guard ha (ihb _ h) (by rw [Form2.ev, Form.eval_mkNot]) ?_ ?_ <;> rw [e] <;> simp only [pt, eval] <;>
      cases a.eval r <;> simp
  | cond c a b ihc iha ihb =>
    cases hp : (comp c u).1.parts with
    | none => simp only [comp, hp] at h ⊢; exact opaque_ok h fun _ => rfl
    | some p =>
      simp only [comp, hp] at h ⊢
      have hA := h.mono (comp_sub _ _)
      have hp := Cases.parts_ok (v := c.eval r) hp (ihc u (hA.mono (comp_sub _ _)))
      refine Cases.den_guard (iha _ hA) (ihb _ h) (by rw [Form2.ev, Form.eval_mkNot]) ?_ ?_ <;> rw [hp.1] <;> simp only [pt, eval] <;>
        intro k <;> simp_all

end Tabulean.Guarantees
