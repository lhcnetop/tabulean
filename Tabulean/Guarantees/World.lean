import Tabulean.Guarantees.Regions
import Tabulean.Api.Schema

/-! # Assumptions across tables

A condition on a row may count related rows of other tables. A few rows are enough to show a gap: the row itself, the
rows that each true count needs, the rows that those need in turn, and so on. So the engine tries each small number of
rows per table, puts all of them side by side in one wide row, and asks the engine of one table. -/

namespace Tabulean.Guarantees

/-- The content of all the tables. -/
abbrev World {k : Nat} (Δ : Fin k → Schema) := (i : Fin k) → List (Row (Δ i))

/-- A condition on a row of table `b` that may count related rows of the other tables. -/
inductive Cond {k : Nat} (Δ : Fin k → Schema) (b : Fin k) : Type where
  | row (e : Pred (Δ b))
  /-- At least `n` rows of table `i` satisfy `e` together with this one. -/
  | atLeast (n : Nat) (i : Fin k) {ρ : Schema} (A : SAppend (Δ b) (Δ i) ρ) (e : Pred ρ)
  | and (p q : Cond Δ b)
  | or (p q : Cond Δ b)
  | not (p : Cond Δ b)

namespace Cond
variable {k : Nat} {Δ : Fin k → Schema} {b : Fin k}

/-- Three-valued, as in `Expr.eval`: the negation of null is null. -/
def eval (w : World Δ) (r : Row (Δ b)) : Cond Δ b → Option Bool
  | .row e => e.eval r
  | .atLeast n i A e => some (decide (n ≤ (w i).countP fun s => e.holds (A.row r s)))
  | .and p q => Expr.kand (p.eval w r) (q.eval w r)
  | .or p q => Expr.kor (p.eval w r) (q.eval w r)
  | .not p => (p.eval w r).map (!·)

def holds (w : World Δ) (r : Row (Δ b)) (c : Cond Δ b) : Bool := c.eval w r == some true

end Cond

/-- Each assumption is about every row of its table. -/
def MeetsAll {k : Nat} {Δ : Fin k → Schema} (as : List ((b : Fin k) × Cond Δ b)) (w : World Δ) : Prop :=
  ∀ a ∈ as, ∀ r ∈ w a.1, a.2.holds w r = true

inductive WorldCoverage {k : Nat} (Δ : Fin k → Schema) (b : Fin k) where
  | complete
  | missing (tables : World Δ) (example_ : Row (Δ b))
  | possiblyMissing (region : String)

structure WorldEngine where
  check : {k : Nat} → {Δ : Fin k → Schema} → {b : Fin k} → List ((b : Fin k) × Cond Δ b) → List (Cond Δ b) → WorldCoverage Δ b
  complete_sound : ∀ {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)),
    check as cs = .complete → ∀ w, MeetsAll as w → ∀ r ∈ w b, ∃ c ∈ cs, c.holds w r = true
  missing_sound : ∀ {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) (w : World Δ) (r : Row (Δ b)),
    check as cs = .missing w r → MeetsAll as w ∧ r ∈ w b ∧ ∀ c ∈ cs, c.holds w r = false

/-! ## The same expression over other columns -/

def mapCols {ρ σ : Schema} (f : {t : DType} → Idx ρ t → Idx σ t) : {t : DType} → Expr ρ t → Expr σ t
  | _, .col i => .col (f i)
  | _, .lit v => .lit v
  | _, .map n g a => .map n g (mapCols f a)
  | _, .zip n g a b => .zip n g (mapCols f a) (mapCols f b)
  | _, .mapK n g K a => .mapK n g K (mapCols f a)
  | _, .zipK n g K a b => .zipK n g K (mapCols f a) (mapCols f b)
  | _, .zipOpt n g K a b => .zipOpt n g K (mapCols f a) (mapCols f b)
  | _, .cmp n op g h a b => .cmp n op g h (mapCols f a) (mapCols f b)
  | _, .and a b => .and (mapCols f a) (mapCols f b)
  | _, .or a b => .or (mapCols f a) (mapCols f b)
  | _, .isNull a => .isNull (mapCols f a)
  | _, .fillNull a b => .fillNull (mapCols f a) (mapCols f b)
  | _, .cond c a b => .cond (mapCols f c) (mapCols f a) (mapCols f b)

theorem eval_mapCols {ρ σ : Schema} {f : {t : DType} → Idx ρ t → Idx σ t} {r : Row σ} {r' : Row ρ}
    (h : ∀ {t : DType} (i : Idx ρ t), r.getIdx (f i) = r'.getIdx i) {t : DType} (e : Expr ρ t) : (mapCols f e).eval r = e.eval r' := by
  induction e <;> simp_all [mapCols, Expr.eval]

theorem splitL_append {σ τ : Schema} (r : Row σ) (s : Row τ) : Row.splitL σ (Row.append r s) = r := by
  induction σ with
  | nil => rfl
  | cons p σ ih => exact congrArg (Prod.mk r.1) (ih r.2)

theorem splitR_append {σ τ : Schema} (r : Row σ) (s : Row τ) : Row.splitR σ (Row.append r s) = s := by
  induction σ with
  | nil => rfl
  | cons p σ ih => exact ih r.2

variable {k : Nat} {Δ : Fin k → Schema}

/-! ## Many rows in one -/

/-- The columns of one row of each of these tables, side by side. -/
def Joint (Δ : Fin k → Schema) : List (Fin k) → Schema
  | [] => []
  | i :: l => Δ i ++ Joint Δ l

/-- A position in the list where table `i` is. -/
inductive Slot : List (Fin k) → Fin k → Type where
  | here {i : Fin k} {l : List (Fin k)} : Slot (i :: l) i
  | there {i j : Fin k} {l : List (Fin k)} (s : Slot l i) : Slot (j :: l) i

namespace Slot

def get : {l : List (Fin k)} → {i : Fin k} → Slot l i → Row (Joint Δ l) → Row (Δ i)
  | i :: _, _, .here, R => Row.splitL (Δ i) R
  | j :: _, _, .there s, R => s.get (Row.splitR (Δ j) R)

def idx : {l : List (Fin k)} → {i : Fin k} → Slot l i → {t : DType} → Idx (Δ i) t → Idx (Joint Δ l) t
  | _ :: l, _, .here, _, c => Idx.appL (Joint Δ l) c
  | j :: _, _, .there s, _, c => Idx.appR (Δ j) (s.idx c)

theorem getIdx_idx {l : List (Fin k)} {i : Fin k} (s : Slot l i) (R : Row (Joint Δ l)) {t : DType} (c : Idx (Δ i) t) :
    R.getIdx (s.idx c) = (s.get R).getIdx c := by
  induction s with
  | here => exact Row.getIdx_appL _ R c
  | there s ih => exact (Row.getIdx_appR _ R _).trans (ih _ c)

end Slot

/-- All the positions of table `i`. -/
def slots : (l : List (Fin k)) → (i : Fin k) → List (Slot l i)
  | [], _ => []
  | j :: l, i => (if h : j = i then [h ▸ .here] else []) ++ (slots l i).map .there

/-- The tables that a joint row stands for. -/
def worldOf (l : List (Fin k)) (R : Row (Joint Δ l)) : World Δ := fun i => (slots l i).map (·.get R)

theorem worldOf_cons {j : Fin k} {l : List (Fin k)} (R : Row (Joint Δ (j :: l))) (i : Fin k) :
    worldOf (j :: l) R i = (if h : j = i then [h ▸ Row.splitL (Δ j) R] else []) ++ worldOf l (Row.splitR (Δ j) R) i := by
  simp only [worldOf, slots, List.map_append, List.map_map]
  congr 1
  split
  · next h => subst h; rfl
  · rfl

/-! ## Conditions on the joint row -/

def atLeastE {σ : Schema} : Nat → List (Pred σ) → Pred σ
  | 0, _ => .lit (some true)
  | _ + 1, [] => .lit (some false)
  | n + 1, e :: es => .or (.and (.fillNull e (.lit (some false))) (atLeastE n es)) (atLeastE (n + 1) es)

theorem eval_atLeastE {σ : Schema} (r : Row σ) (es : List (Pred σ)) (n : Nat) : (atLeastE n es).eval r = some (decide (n ≤ es.countP (·.holds r))) := by
  induction es generalizing n with
  | nil => cases n <;> simp [atLeastE, Expr.eval]
  | cons e es ih =>
    cases n with
    | zero => simp [atLeastE, Expr.eval]
    | succ n =>
      simp only [atLeastE, Expr.eval, ih, List.countP_cons, Expr.holds]
      rcases e.eval r with _ | _ | _ <;> by_cases h1 : n ≤ es.countP (·.holds r) <;> by_cases h2 : n + 1 ≤ es.countP (·.holds r) <;>
        simp only [Expr.holds] at h1 h2 <;> simp [Expr.kand, Expr.kor, h1, h2] <;> omega

/-- The condition, about the row at the position `s`. -/
def Cond.on {b : Fin k} (l : List (Fin k)) (s : Slot l b) : Cond Δ b → Pred (Joint Δ l)
  | .row e => mapCols s.idx e
  | .atLeast n i A e => atLeastE n ((slots l i).map fun s' => mapCols (fun c => match A.src c with | .inl c => s.idx c | .inr c => s'.idx c) e)
  | .and p q => .and (p.on l s) (q.on l s)
  | .or p q => .or (p.on l s) (q.on l s)
  | .not p => .not (p.on l s)

theorem eval_not {σ : Schema} (e : Pred σ) (r : Row σ) : (Expr.not e).eval r = (e.eval r).map (!·) := by
  simp only [Expr.not, Expr.eval]; cases e.eval r <;> rfl

theorem Cond.eval_on {b : Fin k} (l : List (Fin k)) (s : Slot l b) (c : Cond Δ b) (R : Row (Joint Δ l)) :
    (c.on l s).eval R = c.eval (worldOf l R) (s.get R) := by
  induction c with
  | row e => exact eval_mapCols (fun i => s.getIdx_idx R i) e
  | atLeast n i A e =>
    simp only [on, eval, eval_atLeastE, worldOf, List.countP_map]
    congr 3
    refine List.countP_congr fun s' _ => ?_
    simp only [Function.comp, Expr.holds]
    rw [eval_mapCols (r' := A.row (s.get R) (s'.get R)) fun c => ?_]
    rw [A.src_spec]
    cases A.src c <;> exact Slot.getIdx_idx _ _ _
  | and p q hp hq => simp only [on, eval, Expr.eval, hp, hq]
  | or p q hp hq => simp only [on, eval, Expr.eval, hp, hq]
  | not p hp => simp only [on, eval, eval_not, hp]

theorem Cond.holds_on {b : Fin k} (l : List (Fin k)) (s : Slot l b) (c : Cond Δ b) (R : Row (Joint Δ l)) :
    (c.on l s).holds R = c.holds (worldOf l R) (s.get R) := by simp only [Expr.holds, Cond.holds, Cond.eval_on]

/-- The assumptions, about each row they speak of. -/
def allOn (as : List ((b : Fin k) × Cond Δ b)) (l : List (Fin k)) : List (Pred (Joint Δ l)) :=
  as.flatMap fun a => (slots l a.1).map fun s => a.2.on l s

theorem meets_allOn {as : List ((b : Fin k) × Cond Δ b)} {l : List (Fin k)} {R : Row (Joint Δ l)} :
    Meets (allOn as l) R ↔ MeetsAll as (worldOf l R) := by
  constructor
  · intro h a ha r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [← Cond.holds_on]
    exact h _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)
  · intro h e he
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    rw [Cond.holds_on]
    exact h a ha _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-! ## A few rows are enough -/

/-- Something to count: rows of table `i` that satisfy `e` next to a row of table `b`. `n`: how many may be needed. -/
structure Count (Δ : Fin k → Schema) (b : Fin k) where
  n : Nat
  i : Fin k
  e : Pred (Δ b ++ Δ i)

variable {b : Fin k}

def Count.of (g : Count Δ b) (w : World Δ) (r : Row (Δ b)) : Nat := (w g.i).countP fun s => g.e.holds (Row.append r s)

def Cond.counts : Cond Δ b → List (Count Δ b)
  | .row _ => []
  | .atLeast n i A e => [⟨n, i, mapCols (fun c => match A.src c with | .inl c => Idx.appL _ c | .inr c => Idx.appR _ c) e⟩]
  | .and p q | .or p q => p.counts ++ q.counts
  | .not p => p.counts

/-- The counts that must not become false when rows are left out, so that the condition does not go down (`up`) or up. -/
def Cond.needed (up : Bool) : Cond Δ b → List (Count Δ b)
  | .row _ => []
  | .atLeast n i A e => if up then (Cond.atLeast n i A e).counts else []
  | .and p q | .or p q => p.needed up ++ q.needed up
  | .not p => p.needed (!up)

/-- `false`, null, `true`, in this order. -/
def rank : Option Bool → Nat
  | some false => 0
  | none => 1
  | some true => 2

theorem rank_and (a b : Option Bool) : rank (Expr.kand a b) = min (rank a) (rank b) := by rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl
theorem rank_or (a b : Option Bool) : rank (Expr.kor a b) = max (rank a) (rank b) := by rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rfl
theorem rank_not (a : Option Bool) : rank (a.map (!·)) = 2 - rank a := by rcases a with _ | _ | _ <;> rfl
theorem rank_le (a : Option Bool) : rank a ≤ 2 := by rcases a with _ | _ | _ <;> decide
theorem rank_true (a : Option Bool) : (a == some true) = decide (2 ≤ rank a) := by rcases a with _ | _ | _ <;> rfl

theorem holds_counts {i : Fin k} {ρ : Schema} (A : SAppend (Δ b) (Δ i) ρ) (e : Pred ρ) (r : Row (Δ b)) (s : Row (Δ i)) :
    (mapCols (fun c => match A.src c with | .inl c => Idx.appL (Δ i) c | .inr c => Idx.appR (Δ b) c) e).holds (Row.append r s) =
      e.holds (A.row r s) := by
  simp only [Expr.holds]
  rw [eval_mapCols (r' := A.row r s) fun c => ?_]
  rw [A.src_spec]
  cases A.src c
  · exact (Row.getIdx_appL _ _ _).trans (by rw [splitL_append])
  · exact (Row.getIdx_appR _ _ _).trans (by rw [splitR_append])

/-- Counts the same rows as another one. -/
def Count.like : Count Δ b → Count Δ b → Bool
  | ⟨_, i, e⟩, ⟨_, j, e'⟩ => if h : j = i then same e (h ▸ e' : Pred (Δ b ++ Δ i)) else false

theorem Count.like_ok {g h : Count Δ b} (e : g.like h = true) (w : World Δ) (r : Row (Δ b)) : g.of w r = h.of w r := by
  obtain ⟨n, i, e1⟩ := g; obtain ⟨m, j, e2⟩ := h
  simp only [like] at e
  split at e
  · next h =>
    subst h
    refine List.countP_congr fun s _ => ?_
    have := same_ok e (Row.append r s)
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    simp only [Expr.holds, this]
  · cases e

/-- The same counts once each, with the highest number. -/
def merge : List (Count Δ b) → List (Count Δ b)
  | [] => []
  | g :: gs =>
    let gs := merge gs
    if gs.any (Count.like g) then gs.map fun h => if g.like h then { h with n := max g.n h.n } else h else g :: gs

/-- `w'` has all the rows that the true counts of `gs` need. -/
def Settled (gs : List (Count Δ b)) (w w' : World Δ) (r : Row (Δ b)) : Prop := ∀ g ∈ gs, ∀ n ≤ g.n, n ≤ g.of w r → n ≤ g.of w' r

theorem settled_merge {gs : List (Count Δ b)} {w w' : World Δ} {r : Row (Δ b)} (h : Settled (merge gs) w w' r) : Settled gs w w' r := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    unfold merge at h; dsimp only at h; split at h
    · next ha =>
      obtain ⟨x, hx, hl⟩ := List.any_eq_true.mp ha
      intro y hy n hn ho
      rcases List.mem_cons.mp hy with rfl | hy
      · have := h _ (List.mem_map.mpr ⟨x, hx, rfl⟩) n
        rw [ite_eq_left hl] at this
        rw [Count.like_ok hl] at ho ⊢
        exact this (Nat.le_trans hn (Nat.le_max_left _ _)) ho
      · refine ih (fun z hz m hm hz' => ?_) y hy n hn ho
        have := h _ (List.mem_map.mpr ⟨z, hz, rfl⟩) m
        split at this
        · exact this (Nat.le_trans hm (Nat.le_max_right _ _)) hz'
        · exact this hm hz'
    · intro y hy n hn ho
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h _ List.mem_cons_self n hn ho
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy n hn ho

theorem settled_of_merge {gs : List (Count Δ b)} {w w' : World Δ} {r : Row (Δ b)} (h : Settled gs w w' r) : Settled (merge gs) w w' r := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold merge; dsimp only; split
    · intro y hy n hn ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      split at hn
      · next hl =>
        simp only [hl, ite_true] at ho ⊢
        by_cases hg : n ≤ g.n
        · have e := fun w : World Δ => Count.like_ok hl w r
          exact (e w') ▸ h g List.mem_cons_self n hg ((e w).symm ▸ ho)
        · exact ih x hx n (by have : n ≤ max g.n x.n := hn; omega) ho
      · next hl =>
        rw [ite_eq_right hl] at ho ⊢
        exact ih x hx n hn ho
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h _ List.mem_cons_self
      · exact ih y hy

/-- Some of the rows of `w`. -/
def Part (w' w : World Δ) : Prop := ∀ i, (w' i).Sublist (w i)

theorem Part.of_le {w w' : World Δ} (h : Part w' w) (g : Count Δ b) (r : Row (Δ b)) : g.of w' r ≤ g.of w r := (h g.i).countP_le

theorem Settled.mono {gs : List (Count Δ b)} {w w' w'' : World Δ} {r : Row (Δ b)} (h : Settled gs w w' r) (p : Part w' w'') :
    Settled gs w w'' r := fun g hg n hn ho => Nat.le_trans (h g hg n hn ho) (p.of_le g r)

/-- With the rows it needs, a condition does not go down, or does not go up. -/
theorem eval_part {c : Cond Δ b} {up : Bool} {w w' : World Δ} {r : Row (Δ b)} (p : Part w' w) (h : Settled (c.needed up) w w' r) :
    if up then rank (c.eval w r) ≤ rank (c.eval w' r) else rank (c.eval w' r) ≤ rank (c.eval w r) := by
  induction c generalizing up with
  | row e => cases up <;> exact Nat.le_refl _
  | atLeast n i A e =>
    have le := (p i).countP_le (p := fun s => e.holds (A.row r s))
    cases up with
    | true =>
      have k := h _ (List.mem_singleton.mpr rfl) n (Nat.le_refl _)
      simp only [Count.of, holds_counts] at k
      simp only [Cond.eval, ite_true]
      by_cases hn : n ≤ (w i).countP fun s => e.holds (A.row r s)
      · rw [decide_eq_true hn, decide_eq_true (k hn)]; exact Nat.le_refl _
      · rw [decide_eq_false hn]; exact Nat.zero_le _
    | false =>
      simp only [Cond.eval, Bool.false_eq_true, ite_false]
      by_cases hn : n ≤ (w' i).countP fun s => e.holds (A.row r s)
      · rw [decide_eq_true hn, decide_eq_true (Nat.le_trans hn le)]; exact Nat.le_refl _
      · rw [decide_eq_false hn]; exact Nat.zero_le _
  | and a b ha hb | or a b ha hb =>
    have ha := ha (up := up) fun g hg => h g (List.mem_append.mpr (.inl hg))
    have hb := hb (up := up) fun g hg => h g (List.mem_append.mpr (.inr hg))
    simp only [Cond.eval, rank_and, rank_or]
    cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ha hb ⊢ <;> omega
  | not a ha =>
    have ha := ha (up := !up) h
    simp only [Cond.eval, rank_not]
    cases up <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ite_false, ite_true] at ha ⊢ <;> omega

theorem holds_up {c : Cond Δ b} {w w' : World Δ} {r : Row (Δ b)} (p : Part w' w) (h : Settled (c.needed true) w w' r)
    (k : c.holds w r = true) : c.holds w' r = true := by
  have := eval_part p h
  simp only [Cond.holds, rank_true, decide_eq_true_eq, ite_true] at *; omega

theorem holds_down {c : Cond Δ b} {w w' : World Δ} {r : Row (Δ b)} (p : Part w' w) (h : Settled (c.needed false) w w' r)
    (k : c.holds w' r = true) : c.holds w r = true := by
  have := eval_part p h
  simp only [Cond.holds, rank_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at *; omega

/-- Two choices of rows fit in one that is not larger than both together. -/
theorem sublist_union {α : Type} {l l1 l2 : List α} (h1 : l1.Sublist l) (h2 : l2.Sublist l) :
    ∃ l3, l3.Sublist l ∧ l1.Sublist l3 ∧ l2.Sublist l3 ∧ l3.length ≤ l1.length + l2.length ∧ ∀ x ∈ l3, x ∈ l1 ∨ x ∈ l2 := by
  induction l generalizing l1 l2 with
  | nil => cases List.sublist_nil.mp h1; cases List.sublist_nil.mp h2; exact ⟨[], by simp⟩
  | cons a l ih =>
    cases h1 with
    | cons _ h1 => cases h2 with
      | cons _ h2 =>
        obtain ⟨l3, a1, a2, a3, a4, a5⟩ := ih h1 h2
        exact ⟨l3, a1.cons _, a2, a3, a4, a5⟩
      | cons_cons _ h2 =>
        obtain ⟨l3, a1, a2, a3, a4, a5⟩ := ih h1 h2
        refine ⟨a :: l3, a1.cons_cons _, a2.cons _, a3.cons_cons _, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr List.mem_cons_self
        · exact (a5 x hx).imp id (List.mem_cons_of_mem _)
    | cons_cons _ h1 => cases h2 with
      | cons _ h2 =>
        obtain ⟨l3, a1, a2, a3, a4, a5⟩ := ih h1 h2
        refine ⟨a :: l3, a1.cons_cons _, a2.cons_cons _, a3.cons _, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl List.mem_cons_self
        · exact (a5 x hx).imp (List.mem_cons_of_mem _) id
      | cons_cons _ h2 =>
        obtain ⟨l3, a1, a2, a3, a4, a5⟩ := ih h1 h2
        refine ⟨a :: l3, a1.cons_cons _, a2.cons_cons _, a3.cons_cons _, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl List.mem_cons_self
        · exact (a5 x hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- A row of some table. -/
abbrev Any (Δ : Fin k → Schema) := (i : Fin k) × Row (Δ i)

/-- `w'` is `w` with at most the rows `new`, all of them from `all`. -/
structure Grow (all w w' : World Δ) (new : List (Any Δ)) : Prop where
  up : Part w w'
  part : Part w' all
  mem : ∀ i, ∀ x ∈ w' i, x ∈ w i ∨ ⟨i, x⟩ ∈ new
  size : ∀ i, (w' i).length ≤ (w i).length + (new.map (·.1)).count i

theorem Grow.refl {all w : World Δ} (h : Part w all) : Grow all w w [] :=
  ⟨fun _ => List.Sublist.refl _, h, fun _ _ => .inl, fun _ => Nat.le_refl _⟩

theorem Grow.trans {all w w' w'' : World Δ} {s t : List (Any Δ)} (h : Grow all w w' s) (h' : Grow all w' w'' t) : Grow all w w'' (s ++ t) where
  up i := (h.up i).trans (h'.up i)
  part := h'.part
  mem i x hx := by
    rcases h'.mem i x hx with hx | hx
    · exact (h.mem i x hx).imp id fun h => List.mem_append.mpr (.inl h)
    · exact .inr (List.mem_append.mpr (.inr hx))
  size i := by
    have := h.size i; have := h'.size i
    rw [List.map_append, List.count_append]; omega

/-- The rows that one true count needs. The list of new rows always has `g.n`, some of them of no use. -/
theorem grow_one {all w : World Δ} (h : Part w all) (g : Count Δ b) (r : Row (Δ b)) :
    ∃ w' new, Grow all w w' new ∧ new.map (·.1) = List.replicate g.n g.i ∧ Settled [g] all w' r := by
  let found := ((all g.i).filter fun s => g.e.holds (Row.append r s)).take g.n
  have hf : found.Sublist (all g.i) := (List.take_sublist _ _).trans List.filter_sublist
  obtain ⟨l, a1, a2, a3, a4, a5⟩ := sublist_union (h g.i) hf
  have hlen : found.length ≤ g.n := by simp only [found, List.length_take]; omega
  refine ⟨fun i => if e : g.i = i then e ▸ l else w i,
    found.map (fun s => ⟨g.i, s⟩) ++ List.replicate (g.n - found.length) ⟨g.i, Row.nulls _⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; dsimp only; split
    · next e => subst e; exact a2
    · exact List.Sublist.refl _
  · intro i; dsimp only; split
    · next e => subst e; exact a1
    · exact h i
  · intro i x hx; split at hx
    · next e =>
      subst e
      rcases a5 x hx with hx | hx
      · exact .inl hx
      · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    · exact .inl hx
  · intro i; split
    · next e =>
      subst e
      refine Nat.le_trans a4 (Nat.add_le_add_left ?_ _)
      have : (found.map fun _ => g.i).count g.i = found.length := by rw [List.map_const', List.count_replicate_self]
      simp [Function.comp_def, this]
    · omega
  · simp only [List.map_append, List.map_map, List.map_replicate, Function.comp_def, List.map_const', List.replicate_append_replicate]
    congr 1; omega
  · intro g' hg n hn ho
    cases List.mem_singleton.mp hg
    simp only [Count.of, dite_true] at ho ⊢
    refine Nat.le_trans ?_ a3.countP_le
    have hall : found.countP (fun s => g.e.holds (Row.append r s)) = found.length :=
      List.countP_eq_length.mpr fun x hx => by
        have := List.mem_of_mem_take hx
        exact (List.mem_filter.mp this).2
    rw [hall]
    simp only [found, List.length_take, ← List.countP_eq_length_filter]; omega

def needs (gs : List (Count Δ b)) : List (Fin k) := gs.flatMap fun g => List.replicate g.n g.i

theorem grow_all {all w : World Δ} (h : Part w all) (gs : List (Count Δ b)) (r : Row (Δ b)) :
    ∃ w' new, Grow all w w' new ∧ new.map (·.1) = needs gs ∧ Settled gs all w' r := by
  induction gs generalizing w with
  | nil => exact ⟨w, [], .refl h, rfl, fun g hg => by cases hg⟩
  | cons g gs ih =>
    obtain ⟨w1, s, h1, e1, k1⟩ := grow_one h g r
    obtain ⟨w2, t, h2, e2, k2⟩ := ih h1.part
    refine ⟨w2, s ++ t, h1.trans h2, ?_, fun x hx => ?_⟩
    · rw [List.map_append, e1, e2]; rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact k1.mono h2.up x (List.mem_singleton.mpr rfl)
      · exact k2 x hx

/-- The rows that a list of rows needs. -/
theorem grow_rows {all w : World Δ} (h : Part w all) (G : (i : Fin k) → List (Count Δ i)) (rs : List (Any Δ)) :
    ∃ w' new, Grow all w w' new ∧ new.map (·.1) = (rs.map (·.1)).flatMap (fun i => needs (G i)) ∧ ∀ x ∈ rs, Settled (G x.1) all w' x.2 := by
  induction rs generalizing w with
  | nil => exact ⟨w, [], .refl h, rfl, fun g hg => by cases hg⟩
  | cons x rs ih =>
    obtain ⟨w1, s, h1, e1, k1⟩ := grow_all h (G x.1) x.2
    obtain ⟨w2, t, h2, e2, k2⟩ := ih h1.part
    refine ⟨w2, s ++ t, h1.trans h2, ?_, fun y hy => ?_⟩
    · rw [List.map_append, e1, e2]; rfl
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact k1.mono h2.up
      · exact k2 y hy

/-- All the rows that may be needed, level by level; `none` if it does not end, or there are too many. -/
def levels (G : (i : Fin k) → List (Count Δ i)) : (fuel : Nat) → List (Fin k) → Option (List (Fin k))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, d :: ds => if ds.length > 64 then none else
    (levels G fuel ((d :: ds).flatMap fun i => needs (G i))).map ((d :: ds) ++ ·)

theorem grow_levels {all : World Δ} (G : (i : Fin k) → List (Count Δ i)) {fuel : Nat} {D N : List (Fin k)} (hN : levels G fuel D = some N)
    {w : World Δ} (h : Part w all) (rs : List (Any Δ)) (hr : rs.map (·.1) = D) (done : ∀ i, ∀ x ∈ w i, Settled (G i) all w x ∨ ⟨i, x⟩ ∈ rs) :
    ∃ w', Part w w' ∧ Part w' all ∧ (∀ i, (w' i).length ≤ (w i).length + (N.count i - D.count i)) ∧ (∀ i, D.count i ≤ N.count i) ∧
      ∀ i, ∀ x ∈ w' i, Settled (G i) all w' x := by
  induction fuel generalizing D N w rs with
  | zero =>
    cases D with
    | nil =>
      cases hN; cases List.map_eq_nil_iff.mp hr
      exact ⟨w, fun _ => List.Sublist.refl _, h, by simp, by simp, fun i x hx => (done i x hx).resolve_right (by simp)⟩
    | cons => cases hN
  | succ fuel ih =>
    cases D with
    | nil =>
      cases hN; cases List.map_eq_nil_iff.mp hr
      exact ⟨w, fun _ => List.Sublist.refl _, h, by simp, by simp, fun i x hx => (done i x hx).resolve_right (by simp)⟩
    | cons d ds =>
      unfold levels at hN; split at hN
      · cases hN
      · obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp hN
        obtain ⟨w1, new, g, e, k⟩ := grow_rows h G rs
        obtain ⟨w2, p1, p2, p3, p4, p5⟩ := ih (D := new.map (·.1)) (N := M) (by rw [e, hr]; exact hM) g.part new rfl fun i x hx => by
          rcases g.mem i x hx with hx | hx
          · rcases done i x hx with hx | hx
            · exact .inl (hx.mono g.up)
            · exact .inl (k _ hx)
          · exact .inr hx
        refine ⟨w2, fun i => (g.up i).trans (p1 i), p2, fun i => ?_, fun i => ?_, p5⟩
        · have := p3 i; have := p4 i; have := g.size i
          rw [List.count_append]; omega
        · rw [List.count_append]; omega

end Tabulean.Guarantees
