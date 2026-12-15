import Tabulean.Guarantees.WorldEngine

/-! # What was forgotten, with several tables

A gap is told by what it says about the row and about the related rows: "two or more contracts in force", "every
contract of the client has start > invoices.date". Choosing the words is free; what they claim is checked. -/

namespace Tabulean.Guarantees

variable {k : Nat} {Δ : Fin k → Schema} {b : Fin k}

/-- Every row of `b` that meets `must` is in one of `no`. -/
def allWorld (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) : Bool :=
  match seekWorld as must no with | .none => true | _ => false

theorem allWorld_ok {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} (h : allWorld as must no = true)
    {w : World Δ} (m : MeetsAll as w) {r : Row (Δ b)} (hr : r ∈ w b) (hm : ∀ c ∈ must, c.holds w r = true) : ∃ c ∈ no, c.holds w r = true := by
  unfold allWorld at h; split at h
  · next e => exact seekWorld_none e m hr hm
  · cases h

/-! ## The pieces of a region -/

@[instance_reducible] def joinCols : (σ τ : Schema) → SAppend σ τ (σ ++ τ)
  | [], _ => .nil
  | _ :: σ, τ => @SAppend.cons _ σ τ _ (joinCols σ τ)

inductive Part' (Δ : Fin k → Schema) (b : Fin k) where
  | row (e : Pred (Δ b))
  /-- At least `g.n` related rows; with `yes = false`, fewer. -/
  | count (yes : Bool) (g : Count Δ b)
  /-- Every row of table `i` that satisfies `link` satisfies `e` too. -/
  | every (i : Fin k) (link e : Pred (Δ b ++ Δ i))

def Part'.cond : Part' Δ b → Cond Δ b
  | .row e => .row e
  | .count yes g => let c := Cond.atLeast g.n g.i (joinCols _ _) g.e; if yes then c else .not c
  | .every i link e => .not (.atLeast 1 i (joinCols _ _) (.and link (.not (.fillNull e (.lit (some false))))))

def allOfC : List (Cond Δ b) → Cond Δ b
  | [] => .row (.lit (some true))
  | c :: cs => .and c (allOfC cs)

theorem holds_allOfC {cs : List (Cond Δ b)} {w : World Δ} {r : Row (Δ b)} : (allOfC cs).holds w r = true ↔ ∀ c ∈ cs, c.holds w r = true := by
  induction cs with
  | nil => simp [allOfC, Cond.holds, Cond.eval, Expr.eval]
  | cons c cs ih =>
    have : (allOfC (c :: cs)).holds w r = (c.holds w r && (allOfC cs).holds w r) := by
      simp only [allOfC, Cond.holds, Cond.eval]
      rcases c.eval w r with _ | _ | _ <;> rcases Cond.eval w r (allOfC cs) with _ | _ | _ <;> rfl
    rw [this, Bool.and_eq_true, ih]; simp

structure WorldGap (Δ : Fin k → Schema) (b : Fin k) where
  region : List (Part' Δ b)
  example_ : Option (World Δ × Row (Δ b))
  /-- Is it proved that every row of the region is a gap? -/
  whole : Bool

def WorldGap.conds (g : WorldGap Δ b) : List (Cond Δ b) := g.region.map (·.cond)

/-- The gaps, with what was proved about them. -/
structure WorldReport (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) where
  gaps : List (WorldGap Δ b)
  /-- Is it proved that nothing is left out of the cases and the regions? -/
  all : Bool
  real : ∀ g ∈ gaps, ∀ w r, g.example_ = some (w, r) → MeetsAll as w ∧ r ∈ w b ∧ (∀ c ∈ cs, c.holds w r = false) ∧ ∀ c ∈ g.conds, c.holds w r = true
  sound : ∀ g ∈ gaps, g.whole = true → ∀ w, MeetsAll as w → ∀ r ∈ w b, (∀ c ∈ g.conds, c.holds w r = true) → ∀ c ∈ cs, c.holds w r = false
  covers : all = true → ∀ w, MeetsAll as w → ∀ r ∈ w b, (∃ c ∈ cs, c.holds w r = true) ∨ ∃ g ∈ gaps, ∀ c ∈ g.conds, c.holds w r = true

/-! ## Finding the words -/

/-- The conditions on the row alone, without `and`, `or` and `not` between them. -/
def leaves {σ : Schema} : {t : DType} → Expr σ t → List (Pred σ)
  | _, .and a b | _, .or a b => leaves a ++ leaves b
  | .bool, .mapK (t := .bool) _ _ _ a => leaves a
  | .bool, e => [e]
  | _, _ => []

def Cond.leaves : Cond Δ b → List (Pred (Δ b))
  | .row e => Guarantees.leaves e
  | .atLeast .. => []
  | .and p q | .or p q => p.leaves ++ q.leaves
  | .not p => p.leaves

/-- What ties a related row to this one: the equalities between their columns. -/
def linkOf {σ τ : Schema} (e : Pred (σ ++ τ)) : List (Pred (σ ++ τ)) := (conjuncts e).filter fun
  | .cmp _ .eq _ _ (.col c) (.col d) => decide (c.toNat < σ.length) != decide (d.toNat < σ.length)
  | _ => false

def linksOf (gs : List (Count Δ b)) : List (Count Δ b) :=
  (gs.filterMap fun g => match linkOf g.e with
    | [] => none
    | es => some { g with n := 1, e := allOf es }).foldl (fun l g => if l.any (·.like g) then l else l ++ [g]) []

/-- Each count once for each number. -/
def distinct (gs : List (Count Δ b)) : List (Count Δ b) :=
  gs.foldl (fun l g => if g.n == 0 || l.any (fun h => h.n == g.n && h.like g) then l else l ++ [g]) []

/-- "None of the related rows satisfies these" as one condition about every related row, if one describes it. `known`: what
the assumptions say about a row of each table. -/
def everyOf {i : Fin k} (known : List (Pred (Δ b ++ Δ i))) (link : Pred (Δ b ++ Δ i)) (nots : List (Pred (Δ b ++ Δ i))) : Option (Pred (Δ b ++ Δ i)) :=
  let as := link :: known
  let R := report as nots 2
  match R.gaps with
  | [g] =>
    if !(g.whole && R.all) then none else
      -- without what the assumptions already say
      match minimal (fun es => allCovered (es ++ as) [allOf g.region]) g.region with
      | [] => none
      | es => some (allOf es)
  | _ => none

/-- The assumptions about one row of table `i`, without counts. -/
def plain (as : List ((b : Fin k) × Cond Δ b)) (i : Fin k) : List (Pred (Δ i)) := as.filterMap fun a => match a with
  | ⟨j, .row e⟩ => if h : j = i then some (h ▸ e) else none
  | _ => none

/-- A region around an example, as large as the checks allow. -/
def regionAt (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) (w : World Δ) (r : Row (Δ b)) : List (Part' Δ b) :=
  let gap (ps : List (Part' Δ b)) : Bool := cs.all fun c => allWorld as (c :: ps.map (·.cond)) []
  let gives (ps : List (Part' Δ b)) (p : Part' Δ b) : Bool := allWorld as (ps.map (·.cond)) [p.cond]
  let counts := distinct (cs.flatMap (·.counts))
  let links := linksOf counts
  let side (g : Count Δ b) : Part' Δ b := .count (decide (g.n ≤ g.of w r)) g
  let free := (cs.flatMap (·.leaves)).map (fun e => match e.eval r with
      | some true => Part'.row e
      | some false => .row (match e with
        | .cmp _ op _ _ a b => mkCmp (opposite op) a b
        | e => .not e)
      | none => .row (.isNull e)) ++ (counts.filter fun g => !links.any fun l => l.n == g.n && l.like g).map side
  let links := links.map side
  -- what is not needed goes away; a link only when the others already say it
  let free := minimal (fun ps => gap (ps ++ links)) free
  let links := minimal (fun ls => links.all fun l => gives (free ++ ls) l) links
  let region := links ++ free
  -- "every contract ..." instead of "no contract with ... and no contract with ..."
  (linksOf counts).foldl (init := region) fun region l =>
    let nots := region.filterMap fun
      | Part'.count false g => if h : g.i = l.i then (if g.n == 1 && (linksOf [g]).any (·.like l) then some (h ▸ g.e : Pred (Δ b ++ Δ l.i)) else none) else none
      | _ => none
    let some_ : Part' Δ b := .count true l
    if nots.isEmpty || !gives region some_ then region else
      let known := (plain as b).map (mapCols (Idx.appL _)) ++ (plain as l.i).map (mapCols (Idx.appR _))
      match everyOf known l.e nots with
      | none => region
      | some e =>
        let rest := region.filter fun
          | .count false g => !(g.n == 1 && g.i == l.i && (linksOf [g]).any (·.like l))
          | .count true g => !(g.n == 1 && g.like l)
          | _ => true
        let new := rest ++ [some_, .every l.i l.e e]
        if region.all (gives new) && new.all (gives region) then new else region

def worldGap (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) (region : List (Part' Δ b)) : WorldGap Δ b :=
  { region
    example_ := match seekWorld as (region.map (·.cond)) cs with | .some w r => some (w, r) | _ => none
    whole := cs.all fun c => allWorld as (c :: region.map (·.cond)) [] }

def worldGaps (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) : (limit : Nat) → List (WorldGap Δ b) → List (WorldGap Δ b)
  | 0, gs => gs
  | n + 1, gs => match seekWorld as [] (cs ++ gs.map fun g => allOfC g.conds) with
    | .some w r =>
      let g := worldGap as cs (regionAt as cs w r)
      if g.whole then worldGaps as cs n (gs ++ [g]) else gs ++ [{ g with example_ := some (w, r), region := [] }]
    | _ => gs

def worldReport (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) (limit : Nat := 10) : WorldReport as cs :=
  let gs := (worldGaps as cs limit []).map fun g => worldGap as cs g.region
  { gaps := gs
    all := allWorld as [] (cs ++ gs.map fun g => allOfC g.conds)
    real := fun g hg w r h => by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [worldGap] at h
      split at h
      · next e => cases h; obtain ⟨a, b, c, d⟩ := seekWorld_some e; exact ⟨a, b, d, c⟩
      · cases h
    sound := fun g hg hw w m r hr hm c hc => by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      rw [← Bool.not_eq_true]
      intro hc'
      obtain ⟨_, h, _⟩ := allWorld_ok (List.all_eq_true.mp hw c hc) m hr fun d hd => (List.mem_cons.mp hd).elim (fun e => e ▸ hc') (hm d)
      cases h
    covers := fun h w m r hr => by
      obtain ⟨c, hc, e⟩ := allWorld_ok h m hr (by simp)
      rcases List.mem_append.mp hc with hc | hc
      · exact .inl ⟨c, hc, e⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact .inr ⟨g, hg, holds_allOfC.mp e⟩ }

/-! ## The text -/

/-- Names for the report: of the tables, and of sets of related rows such as "contracts in force". -/
structure Names (Δ : Fin k → Schema) (b : Fin k) where
  table : Fin k → String
  sets : List ((i : Fin k) × Pred (Δ b ++ Δ i) × String) := []

def renamed (f : String → String) (σ : Schema) : Schema := σ.map fun c => (f c.1, c.2)
def renameIdx (f : String → String) : {σ : Schema} → {t : DType} → Idx σ t → Idx (renamed f σ) t
  | _ :: _, _, .here => .here
  | _ :: _, _, .there i => .there (renameIdx f i)

def columnsOf {σ : Schema} : {t : DType} → Expr σ t → List Nat
  | _, .col i => [i.toNat]
  | _, .lit _ => []
  | _, .map _ _ a | _, .mapK _ _ _ a | _, .isNull a => columnsOf a
  | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => columnsOf a ++ columnsOf b
  | _, .cond c a b => columnsOf c ++ columnsOf a ++ columnsOf b

/-- The same comparison, with the related row on the left: `start > invoices.date` and not `invoices.date < start`. -/
def facing {σ : Schema} (n : Nat) (e : Pred σ) : Pred σ := match e with
  | .cmp _ op _ _ a b =>
    if (columnsOf a).all (· < n) && (columnsOf b).any (n ≤ ·) then
      mkCmp (match op with | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | op => op) b a else e
  | e => e

/-- A condition on two rows, with the name of the table before the columns of this one. -/
def prettyPair (N : Names Δ b) {i : Fin k} (e : Pred (Δ b ++ Δ i)) : String :=
  let f (s : String) := N.table b ++ "." ++ s
  let e : Pred (renamed f (Δ b) ++ Δ i) := mapCols (fun c => match (joinCols (Δ b) (Δ i)).src c with
    | .inl c => Idx.appL _ (renameIdx f c)
    | .inr c => Idx.appR _ c) e
  Gap.text { region := (conjuncts e).map (facing (Δ b).length), example_ := none, whole := false }

def setName (N : Names Δ b) (g : Count Δ b) : String :=
  match N.sets.find? fun s => Count.like g ⟨1, s.1, s.2.1⟩ with
  | some s => s.2.2
  | none => s!"{N.table g.i} with {prettyPair N g.e}"

def numberWord (n : Nat) : String := (["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"][n]?).getD (toString n)

def Part'.text (N : Names Δ b) : Part' Δ b → String
  | .row e => Gap.text { region := [e], example_ := none, whole := false }
  | .count true g => s!"{numberWord g.n} or more {setName N g}"
  | .count false g => if g.n == 1 then s!"no {setName N g}" else s!"fewer than {numberWord g.n} {setName N g}"
  | .every i link e => s!"all {setName N ⟨1, i, link⟩} have {prettyPair N e}"

def WorldGap.text (N : Names Δ b) (g : WorldGap Δ b) : String :=
  -- "all contracts have ..." already says what "one or more contracts" is about
  let ps := g.region.filter fun
    | .count true c => !(c.n == 1 && g.region.any fun | .every i l _ => c.like ⟨1, i, l⟩ | _ => false)
    | _ => true
  if ps.isEmpty then "every row" else " and ".intercalate (ps.map (·.text N))

/-- The tables of an example, one row per line. The first one is the row in no case. -/
def showWorld (N : Names Δ b) (w : World Δ) (r : Row (Δ b)) : List String :=
  let wide := (List.finRange k).foldl (fun n i => max n (N.table i).length) 0
  let lines (name : String) (rs : List String) := match rs with
    | [] => []
    | x :: xs => let pad := String.ofList (List.replicate (wide + 3 - name.length) ' ')
      s!"     {name}:{pad}{x}" :: xs.map fun x => String.ofList (List.replicate (wide + 9) ' ') ++ x
  -- the engine puts the row first
  lines (N.table b) (rowText r :: ((w b).drop 1).map rowText) ++
    (List.finRange k).flatMap fun i => if i = b then [] else lines (N.table i) ((w i).map rowText)

/-- The engine for several tables. -/
def worldEngine : WorldEngine where
  check as cs := match seekWorld as [] cs with
    | .none => .complete
    | .some w r => .missing w r
    | .unsure => .possiblyMissing (if (toTry as [] cs).2 then "a condition is not understood"
      else "the assumptions lead from one table to another and back, or need too many rows")
  complete_sound as cs h w m r hr := by
    split at h
    · next e => exact seekWorld_none e m hr (by simp)
    · cases h
    · cases h
  missing_sound as cs w r h := by
    split at h
    · cases h
    · next e => cases h; obtain ⟨a, b, _, d⟩ := seekWorld_some e; exact ⟨a, b, d⟩
    · cases h

/-- The answer for cases with names. -/
def explainWorld (N : Names Δ b) (as : List ((b : Fin k) × Cond Δ b)) (cases : List (String × Cond Δ b)) : String :=
  let cs := cases.map (·.2)
  match seekWorld as [] ([] : List (Cond Δ b)) with
  | .none => s!"✘ contradictory assumptions: {N.table b} can have no row"
  | _ =>
    let R := worldReport as cs
    let head := if R.gaps.isEmpty then (if R.all then "✔ complete: every row that meets the assumptions falls in a case"
        else "? possibly missing, neither proved nor refuted")
      else s!"✘ {plural R.gaps.length "missing case" "missing cases"}{if R.all then "" else ", and there may be more"}"
    let body := (List.range R.gaps.length).zip R.gaps |>.flatMap fun (i, g) =>
      s!"  {i + 1}. {if g.whole then "" else "near "}{g.text N}" :: (match g.example_ with | some (w, r) => showWorld N w r | none => [])
    let dead := (List.range cases.length).zip cases |>.filterMap fun (i, n, c) =>
      if allWorld as [c] (cs.take i) then some s!"⚠ {n} is unreachable: {if allWorld as [c] [] then "the assumptions rule it out" else "earlier cases take its rows"}" else none
    "\n".intercalate (head :: body ++ dead)

end Tabulean.Guarantees
