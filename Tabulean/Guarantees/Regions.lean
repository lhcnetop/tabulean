import Tabulean.Guarantees.Engine

/-! # Reading the gaps

One example is not enough to see what was forgotten. `report` gathers the gaps into regions such as
`amount > 0 and description is null`. A region starts as everything the conditions can tell about one example, and loses
one condition after the other while the engine still proves that each row in it is a gap. Then the search goes on outside
the regions found, until it proves that nothing is left.

The pieces of a region are ordinary `Expr`, so the theorems are about what is printed: `Gap.sound` and
`Report.covers`. -/

namespace Tabulean.Guarantees

variable {σ : Schema}

/-! ## Writing conditions -/

def showVal : (t : DType) → t.Val → String
  | .utf8, s => String.quote s
  | .timestamp, x | .timestampMs, x | .timestampNs, x => ((toString x).dropSuffix " 00:00:00").toString
  | .date, x | .time, x | .decimal _ _ _, x => toString x
  | .float64, x => if x.isNaN then "NaN" else toString x
  | .float32, x => if x.isNaN then "NaN" else toString x
  | .bool, v | .int8, v | .int16, v | .int32, v | .int64, v | .uint8, v | .uint16, v | .uint32, v | .uint64, v => toString v

/-- The condition as text. Parts that bind less tightly than what is around them go in parentheses. -/
def pretty : {t : DType} → Expr σ t → (level : Nat) → String
  | _, .col i, _ => i.name
  | t, .lit (some v), _ => showVal t v
  | _, .lit none, _ => "null"
  | _, .cmp _ op _ _ a b, l => par l 3 s!"{pretty a 4} {sign op} {pretty b 4}"
  | _, .and a b, l => par l 2 s!"{pretty a 2} and {pretty b 2}"
  | _, .or a b, l => par l 1 s!"{pretty a 1} or {pretty b 1}"
  | _, .isNull a, l => par l 3 s!"{pretty a 4} is null"
  | _, .fillNull a b, _ => s!"fill_null({pretty a 0}, {pretty b 0})"
  | _, .cond c a b, l => par l 0 s!"when {pretty c 1} then {pretty a 1} otherwise {pretty b 1}"
  | _, .mapK (t := t) n _ K a, l => match K.tag with
    | some (.isIn vs) => par l 3 s!"{pretty a 4} in [{", ".intercalate (vs.map (showVal t))}]"
    | some .isNaN => par l 3 s!"{pretty a 4} is NaN"
    | some .isNotNaN => par l 3 s!"{pretty a 4} is not NaN"
    | _ => if n == "not" then par l 3 s!"not {pretty a 3}" else s!"{plain n}({pretty a 0})"
  | _, .map n _ a, _ => s!"{n}({pretty a 0})"
  | _, .zipK n _ K a b, l => match K.tag with
    | some .totalDays => s!"total_days({pretty a 5} - {pretty b 6})"
    | _ => if word n then s!"{n}({pretty a 0}, {pretty b 0})" else par l 5 s!"{pretty a 5} {n} {pretty b 6}"
  | _, .zip n _ a b, l => if word n then s!"{n}({pretty a 0}, {pretty b 0})" else par l 5 s!"{pretty a 5} {n} {pretty b 6}"
  | _, .zipOpt n _ _ a b, _ => s!"{n}({pretty a 0}, {pretty b 0})"
where
  par (l k : Nat) (s : String) : String := if l > k then s!"({s})" else s
  /-- A name and not a sign: `str.levenshtein(a, b)`, but `a + b`. -/
  word (n : String) : Bool := n.front.isAlpha
  /-- `cast[int64]`, without the names of Lean. -/
  plain (n : String) : String := n.replace "Tabulean.DType." ""
  sign : CmpOp → String
    | .eq => "=" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def showRow : (σ : Schema) → Row σ → List String
  | [], _ => []
  | (n, t) :: σ, (v, r) => s!"{n}={match v with | some v => showVal t v | none => "null"}" :: showRow σ r

/-- `amount=0, description="", date=2026-01-01` -/
def rowText (r : Row σ) : String := ", ".intercalate (showRow σ r)

/-! ## Pieces of a region -/

/-- A value of an unknown as a constant of its type. -/
def constOf (t : DType) : Pt → Option t.Val
  | .int n => if t ≠ .utf8 ∧ lowest t ≤ n ∧ n ≤ highest t then some (ofNum t n) else none
  | .str s => match t with | .utf8 => some s | _ => none

def mkCmp {t : DType} (op : CmpOp) (a b : Expr σ t) : Pred σ := .cmp (pretty.sign op) op (fun x y => some (op.run t x y)) (fun _ _ => rfl) a b

/-- What a region says about one unknown: null, or between two cuts (`from_ ≤ x < to`), or different from a value. -/
structure Zone where
  isNull : Bool := false
  notNull : Bool := true
  from_ : Option Pt := none
  to : Option Pt := none
  ne : Option Pt := none
  deriving Repr, DecidableEq

/-- What a region says about two unknowns: `x + k ≤ y`, or `x ≤ y` and `x < y` for texts. -/
inductive Link where
  | int (i : Nat) (k : Int) (j : Nat)
  | str (i : Nat) (strict : Bool) (j : Nat)
  deriving Repr, DecidableEq

/-- What the conditions compare: first the unknowns, then differences such as `a - b`, each with its possible values and
the cuts of its own. `pairs`: comparisons of two sides that say more than `x ≤ y` or `x < y`. -/
structure Terms (σ : Schema) where
  table : Table σ
  diffs : List (((t : DType) × Expr σ t) × Cases × List Pt) := []
  pairs : List (Pred σ × Form2) := []

def Terms.diff? (T : Terms σ) (i : Nat) : Option (((t : DType) × Expr σ t) × Cases × List Pt) :=
  if i < T.table.length then none else T.diffs[i - T.table.length]?

/-- `zones` are about the terms, by position; `pairs` are positions in `Terms.pairs`. -/
structure Shape where
  zones : List (Nat × Zone)
  links : List Link
  pairs : List Nat := []
  deriving DecidableEq

/-- The value just before a cut. Texts have none. -/
def before : Pt → Pt
  | .int n => .int (n - 1)
  | .str s => .str s

/-- Constants that the conditions compare with `<`, `<=`, `>` or `>=`. A region is written with them when it can. -/
def mentions : {t : DType} → Expr σ t → List (DType × Pt)
  | _, .cmp (t := t) _ op _ _ a b => (match op, a, b with
      | .eq, _, _ | .ne, _, _ => []
      | _, _, .lit (some v) | _, .lit (some v), _ => [(t, point t v)]
      | _, _, _ => []) ++ mentions a ++ mentions b
  | _, .and a b | _, .or a b | _, .fillNull a b | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b => mentions a ++ mentions b
  | _, .isNull a | _, .map _ _ a | _, .mapK _ _ _ a => mentions a
  | _, .cond c a b => mentions c ++ mentions a ++ mentions b
  | _, _ => []

/-- `s` without the character of code 0 at its end: `x ≥ s ++ "\0"` is `x > s`. -/
def chopNul (s : String) : Option String := if s.endsWith "\x00" then some (s.dropEnd 1).toString else none

/-- Types in which nobody counts by the next value. -/
def dense : DType → Bool
  | .float64 | .float32 | .timestamp | .timestampMs | .timestampNs | .time => true
  | _ => false

/-- The conditions of a zone, about the expression `e`. -/
def Zone.preds (ms : List (DType × Pt)) (z : Zone) {t : DType} (e : Expr σ t) : List (Pred σ) :=
  let cmp (op : CmpOp) (p : Pt) : List (Pred σ) := match constOf t p with
    | some v => [mkCmp op e (.lit (some v))]
    | none => []
  if z.isNull then [.isNull e] else
    let nan := t == .float64 || t == .float32
    let top := Pt.int (highest t)
    let up (a : Pt) : List (Pred σ) := match a with
      | .int n =>
        if t == .bool then cmp .eq a
        else if nan && a == top then cmp .eq a
        else if ms.contains (t, a) || (constOf t (before a)).isNone then cmp .ge a
        else if ms.contains (t, before a) || dense t then cmp .gt (.int (n - 1))
        else cmp .ge a
      | .str s => match chopNul s with
        | some s' => cmp .gt (.str s')
        | none => cmp .ge a
    let down (b : Pt) : List (Pred σ) := match b with
      | .int _ =>
        if t == .bool then cmp .eq (before b)
        else if nan && b == top then cmp .ne top
        else if ms.contains (t, before b) then cmp .le (before b)
        else if ms.contains (t, b) || dense t then cmp .lt b
        else cmp .le (before b)
      | .str s => match chopNul s with
        | some s' => cmp .le (.str s')
        | none => cmp .lt b
    let one : Option Pt := match z.from_, z.to with
      | some (.int a), some (.int b) => if a + 1 = b then some (.int a) else none
      | some (.str a), some (.str b) => if b = addNul a 1 then some (.str a) else none
      | _, _ => none
    let body := match one with
      | some p => cmp .eq p
      | none => (z.from_.map up).getD [] ++ (z.to.map down).getD [] ++ (z.ne.map (cmp .ne)).getD []
    (if z.notNull then [Expr.not (.isNull e)] else []) ++ body

/-- The unknown `i`, if it has type `t`. -/
def at? (u : Table σ) (i : Nat) (t : DType) : Option (Expr σ t) := match u[i]? with
  | some ⟨t', e⟩ => if h : t' = t then some (h ▸ e) else none
  | none => none

def Link.preds (u : Table σ) : Link → List (Pred σ)
  | .int i k j => match u[i]? with
    | some ⟨t, a⟩ => match at? u j t with
      | some b => if k = 0 then [mkCmp .le a b] else if k = 1 then [mkCmp .lt a b] else []
      | none => []
    | none => []
  | .str i strict j => match at? u i .utf8, at? u j .utf8 with
    | some a, some b => [mkCmp (if strict then .lt else .le) a b]
    | _, _ => []

def Shape.preds (T : Terms σ) (ms : List (DType × Pt)) (s : Shape) : List (Pred σ) :=
  s.zones.flatMap (fun (i, z) => match T.table[i]?, T.diff? i with
    | some ⟨_, e⟩, _ | none, some (⟨_, e⟩, _) => z.preds ms e
    | none, none => []) ++ s.links.flatMap (·.preds T.table) ++ s.pairs.filterMap fun i => T.pairs[i]?.map (·.1)

/-- The zone as a formula over the unknowns. The search for regions works on it, and `mkGap` then checks the `Expr`. -/
def Zone.form (text : Bool) (i : Nat) (z : Zone) : Form2 :=
  let null := if text then nullS i else nullI i
  let ge : Pt → Form2
    | .int n => .atom (.inl (.le (.const n) 0 (.var i)))
    | .str s => .atom (.inr (.le (.const s) false (.var i)))
  let lt : Pt → Form2
    | .int n => .atom (.inl (.le (.var i) 1 (.const n)))
    | .str s => .atom (.inr (.le (.var i) true (.const s)))
  let gt : Pt → Form2
    | .int n => .atom (.inl (.le (.const n) 1 (.var i)))
    | .str s => .atom (.inr (.le (.const s) true (.var i)))
  if z.isNull then null else
    .all [if z.notNull then .mkNot null else .tt, (z.from_.map ge).getD .tt, (z.to.map lt).getD .tt,
      (z.ne.map fun c => .mkOr (lt c) (gt c)).getD .tt]

def Link.form : Link → Form2
  | .int i k j => .atom (.inl (.le (.var i) k (.var j)))
  | .str i s j => .atom (.inr (.le (.var i) s (.var j)))

/-- The same for a difference. What cannot be said becomes "true", which only makes the region harder to prove. -/
def Zone.formOf (C : Cases) (z : Zone) : Form2 :=
  let ge (p : Pt) (strict : Bool) : Form2 := (Cases.le strict [(.tt, .ofPt (some p))] C).getD .tt
  let lt (p : Pt) : Form2 := (Cases.le true C [(.tt, .ofPt (some p))]).getD .tt
  .all [if z.notNull then C.hasVal else .tt, (z.from_.map (ge · false)).getD .tt, (z.to.map lt).getD .tt,
    (z.ne.map fun c => .mkOr (lt c) (ge c true)).getD .tt]

def Shape.form (T : Terms σ) (s : Shape) : Form2 :=
  .mkAnd (.all (s.zones.map fun (i, z) => match T.diff? i with
    | some (_, C, _) => z.formOf C
    | none => z.form (typeAt T.table i == .utf8) i))
    (.mkAnd (.all (s.links.map Link.form)) (.all (s.pairs.filterMap fun i => T.pairs[i]?.map (·.2))))

/-- The shape as facts, so that the search starts from them. Returns what is not a plain fact too. -/
def Shape.facts (T : Terms σ) (s : Shape) : (Facts Int Int × Facts String Nat) × Form2 :=
  let start : (Facts Int Int × Facts String Nat) × Form2 := (({}, {}), .tt)
  let addI (c : Con Int Int) (x : (Facts Int Int × Facts String Nat) × Form2) := ((x.1.1.addCon c, x.1.2), x.2)
  let addS (c : Con String Nat) (x : (Facts Int Int × Facts String Nat) × Form2) := ((x.1.1, x.1.2.addCon c), x.2)
  let x := s.zones.foldl (init := start) fun x (i, z) =>
    let text := typeAt T.table i == .utf8
    if let some (_, C, _) := T.diff? i then (x.1, .mkAnd x.2 (z.formOf C))
    else if z.isNull then
      if text then ((x.1.1, { x.1.2 with nulls := i :: x.1.2.nulls }), x.2) else (({ x.1.1 with nulls := i :: x.1.1.nulls }, x.1.2), x.2)
    else
      let x := if !z.notNull then x else
        if text then ((x.1.1, { x.1.2 with vals := i :: x.1.2.vals }), x.2) else (({ x.1.1 with vals := i :: x.1.1.vals }, x.1.2), x.2)
      let x := match z.from_ with
        | some (.int n) => addI (posCon (O := Int) (.const n) 0 (.var i)) x
        | some (.str c) => addS (posCon (O := Bool) (.const c) false (.var i)) x
        | none => x
      let x := match z.to with
        | some (.int n) => addI (posCon (O := Int) (.var i) 1 (.const n)) x
        | some (.str c) => addS (posCon (O := Bool) (.var i) true (.const c)) x
        | none => x
      match z.ne with
        | some c => (x.1, .mkAnd x.2 (Zone.form text i { notNull := false, ne := some c }))
        | none => x
  let x := (x.1, .mkAnd x.2 (.all (s.pairs.filterMap fun i => T.pairs[i]?.map (·.2))))
  s.links.foldl (init := x) fun x l => match l with
    | .int i k j => addI (posCon (O := Int) (.var i) k (.var j)) x
    | .str i b j => addS (posCon (O := Bool) (.var i) b (.var j)) x

def Form.atoms {A : Type} : Form A → List A
  | .tt | .ff => []
  | .atom a => [a]
  | .and f g | .or f g => f.atoms ++ g.atoms
  | .not f => f.atoms

/-- Where an atom cuts the values of the unknown `i`. -/
def cutOf (i : Nat) : Atom2 → Option Pt
  | .inl (.le (.const c) k (.var j)) => if i = j then some (.int (c + k)) else none
  | .inl (.le (.var j) k (.const c)) => if i = j then some (.int (c - k + 1)) else none
  | .inr (.le (.const c) strict (.var j)) => if i = j then some (.str (if strict then addNul c 1 else c)) else none
  | .inr (.le (.var j) strict (.const c)) => if i = j then some (.str (if strict then c else addNul c 1)) else none
  | _ => none

def leCut (a b : Pt) : Bool := lePt false (some a) (some b)

def dedupe {α : Type} [BEq α] (l : List α) : List α := l.eraseDups

/-- The cuts of an unknown, in order. -/
def cutsOf (atoms : List Atom2) (i : Nat) : List Pt := (dedupe (atoms.filterMap (cutOf i))).mergeSort leCut

/-- The value among the possible ones, for the values `ρ` of the unknowns. -/
def Cases.value (C : Cases) (ρ : Env2) : Option Pt := (C.find? fun c => c.1.ev ρ).bind fun c => c.2.eval ρ

/-- Does the value come from two unknowns at once? -/
def Cases.isDiff (C : Cases) : Bool := C.any fun c => match c.2 with
  | .days _ => true
  | .int l => l.pos.isSome && l.neg.isSome
  | _ => false

/-- The comparisons in a condition, wherever they are: the two sides, and the limits of the right one if it is a constant. -/
inductive Compared (σ : Schema) where
  | const (e : (t : DType) × Expr σ t) (cuts : List Pt)
  | two (t : DType) (op : CmpOp) (a b : Expr σ t)

/-- The cuts of a comparison with `c`: before it and after it. -/
def after : Pt → Pt
  | .int n => .int (n + 1)
  | .str s => .str (addNul s 1)

def cutsAt (op : CmpOp) (constLeft : Bool) (c : Pt) : List Pt := match op, constLeft with
  | .eq, _ | .ne, _ => [c, after c]
  | .lt, false | .ge, false | .gt, true | .le, true => [c]
  | _, _ => [after c]

def compared : {t : DType} → Expr σ t → List (Compared σ)
  | _, .cmp (t := t) _ op _ _ a b => (match a, b with
      | .lit _, .lit _ => []
      | a, .lit (some v) => [.const ⟨t, a⟩ (cutsAt op false (point t v))]
      | .lit (some v), b => [.const ⟨t, b⟩ (cutsAt op true (point t v))]
      | a, b => [.two t op a b]) ++ compared a ++ compared b
  | _, .and a b | _, .or a b | _, .fillNull a b | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b => compared a ++ compared b
  | _, .mapK (t := t) _ _ K a => (match K.tag with
      | some (.isIn vs) => [.const ⟨t, a⟩ (vs.flatMap fun v => [point t v, after (point t v)])]
      | _ => []) ++ compared a
  | _, .isNull a | _, .map _ _ a => compared a
  | _, .cond c a b => compared c ++ compared a ++ compared b
  | _, _ => []

/-- The opposite comparison. -/
def opposite : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt

/-- The differences and the pairs that the conditions mention. The table must already have all the unknowns. -/
def termsOf (es : List (Pred σ)) (u : Table σ) : Terms σ :=
  (es.flatMap compared).foldl (init := { table := u }) fun T c => match c with
    | .const ⟨t, e⟩ cuts =>
      match T.diffs.findIdx? fun d => same d.1.2 e with
      | some i => { T with diffs := T.diffs.modify i fun (e, C, cs) => (e, C, (cs ++ cuts).eraseDups.mergeSort leCut) }
      | none =>
        let (C, u') := comp e u
        if C.isDiff && u'.length == u.length then
          { T with diffs := T.diffs ++ [(⟨t, e⟩, C, cuts.eraseDups.mergeSort leCut)] } else T
    | .two _ op a b =>
      let (f, u') := truth (mkCmp op a b) u
      let (g, _) := truth (mkCmp (opposite op) a b) u
      let far : Atom2 → Bool
        | .inl (.le (.var _) k (.var _)) => k != 0 && k != 1
        | _ => false
      if u'.length == u.length && (f.atoms ++ g.atoms).any far then
        { T with pairs := T.pairs ++ [(mkCmp op a b, f), (mkCmp (opposite op) a b, g)] } else T

/-- Everything the conditions can tell about the values `ρ`. -/
def cell (T : Terms σ) (atoms : List Atom2) (ρ : Env2) : Shape :=
  let u := T.table
  let links := atoms.filterMap fun
    | .inl (.le (.var i) k (.var j)) =>
      if ρ.1.null i || ρ.1.null j || (k != 0 && k != 1) then none
      else some (if ρ.1.val i + k ≤ ρ.1.val j then Link.int i k j else .int j (1 - k) i)
    | .inr (.le (.var i) s (.var j)) =>
      if ρ.2.null i || ρ.2.null j then none
      else some (if lePt s (some (.str (ρ.2.val i))) (some (.str (ρ.2.val j))) then Link.str i s j else .str j (!s) i)
    | _ => none
  { zones := ((List.range u.length).map fun i =>
      match (unk (typeAt u i) i).eval ρ with
      | none => (i, { isNull := true })
      | some v =>
        let cs := cutsOf atoms i
        (i, { from_ := (cs.filter (leCut · v)).getLast?, to := cs.find? fun c => !leCut c v })) ++
      (List.range T.diffs.length).filterMap fun i => do
        let (_, C, cs) ← T.diffs[i]?
        let v ← C.value ρ
        some (u.length + i, { from_ := (cs.filter (leCut · v)).getLast?, to := cs.find? fun c => !leCut c v })
    links := dedupe links
    pairs := (List.range T.pairs.length).filter fun i => match T.pairs[i]? with
      | some (_, f) => f.ev ρ
      | none => false }

/-! ## Making a region larger -/

/-- Every row that meets `as` and all of `es` is out of the cases. -/
def allGaps (as cs es : List (Pred σ)) : Bool :=
  let A := truths (es ++ as) []
  let C := truths cs A.2
  -- one case at a time: each one is a small problem
  C.1.all fun c => (find C.2 (fun _ => some ()) (.mkAnd (.all A.1) c)).isClosed

theorem allGaps_ok {as cs es : List (Pred σ)} (h : allGaps as cs es = true) (r : Row σ) (m : Meets as r) (m' : Meets es r) : ¬ Covered cs r := by
  have hc := truths_ok cs _ (agree_envOf (truths cs (truths (es ++ as) []).2).2 r)
  have ha := truths_ok (es ++ as) [] ((agree_envOf (truths cs (truths (es ++ as) []).2).2 r).mono (truths_sub cs _))
  rintro ⟨c, hm, hr⟩
  have : true ∈ cs.map (·.holds r) := List.mem_map.mpr ⟨c, hm, hr⟩
  rw [← hc] at this
  obtain ⟨f, hf, hv⟩ := List.mem_map.mp this
  have := find_closed (Found.eq_closed (List.all_eq_true.mp h f hf)) r
  rw [← Bool.not_eq_true] at this
  apply this
  simp only [Form2.ev, Form.eval_mkAnd, Form.eval_all, Bool.and_eq_true]
  refine ⟨?_, hv⟩
  have k := congrArg (·.all id) ha
  simp only [List.all_map, Function.comp_def, id] at k
  refine k.trans ?_
  rw [List.all_eq_true]
  exact fun e he => (List.mem_append.mp he).elim (m' e) (m e)

/-- Tries each change in turn and keeps the ones that pass. `β` is what `ok` remembers from the last one that passed. -/
def improve {α β : Type} (ok : β → α → Option β) (changes : List (α → Option α)) (s : β × α) : β × α :=
  changes.foldl (fun (m, s) f => match f s with
    | some s' => match ok m s' with
      | some m' => (m', s')
      | none => (m, s)
    | none => (m, s)) s

def Shape.setZone (s : Shape) (i : Nat) (f : Zone → Option Zone) : Option Shape := do
  let z ← s.zones.lookup i
  let z' ← f z
  if z' = z then none else some { s with zones := s.zones.map fun (j, y) => if j = i then (j, z') else (j, y) }

/-- The largest region found around the shape. `same s s'`: with the assumptions, do both have the same rows? -/
def widen {β : Type} (ok : β → Shape → Option β) (start : β) (same : Shape → Shape → Bool) (cuts : Nat → List Pt) (s : Shape) : Shape :=
  let is := s.zones.map (·.1)
  let dropZone := is.map fun i (s : Shape) => some { s with zones := s.zones.filter (·.1 != i) }
  let dropLink := s.links.map fun l (s : Shape) => some { s with links := s.links.filter (· != l) }
  let dropPair := s.pairs.map fun l (s : Shape) => some { s with pairs := s.pairs.filter (· != l) }
  let (m, s) := improve ok (dropLink ++ dropPair ++ dropZone) (start, s)
  let is := s.zones.map (·.1)
  let free := is.flatMap fun i => [
    fun (s : Shape) => s.setZone i fun z => some { z with from_ := none },
    fun (s : Shape) => s.setZone i fun z => some { z with to := none }]
  let (m, s) := improve ok free (m, s)
  -- a limit that cannot go away may still move to another cut, the farthest first
  let move := is.flatMap fun i => match s.zones.lookup i with
    | some z =>
      let low := match z.from_ with
        | some a => ((cuts i).filter fun c => leCut c a && c != a).map fun c (s : Shape) => s.setZone i fun z =>
            match z.from_ with | some a => if leCut a c then none else some { z with from_ := some c } | none => none
        | none => []
      let high := match z.to with
        | some b => ((cuts i).filter fun c => leCut b c && c != b).reverse.map fun c (s : Shape) => s.setZone i fun z =>
            match z.to with | some b => if leCut c b then none else some { z with to := some c } | none => none
        | none => []
      low ++ high
    | none => []
  let (m, s) := improve ok move (m, s)
  -- `x != c` instead of `x > c` or `x < c`; for numbers, only when nothing else is asked
  let alone := s.links.isEmpty && s.pairs.isEmpty && s.zones.length == 1
  let other := is.flatMap fun i => [
    fun (s : Shape) => s.setZone i fun z => if !alone && isInt z then none else match z.from_, z.to with
      | some (.int a), none => some { z with from_ := none, ne := some (.int (a - 1)) }
      | some (.str a), none => (chopNul a).map fun c => { z with from_ := none, ne := some (.str c) }
      | none, some b => some { z with to := none, ne := some b }
      | _, _ => none,
    fun (s : Shape) => s.setZone i fun z => if z.isNull then none else some { z with notNull := false }]
  let (_, s) := improve ok other (m, s)
  -- `x = c` instead of `x ≤ c` when the assumptions leave no other value
  is.foldl (fun s i => match s.setZone i single with | some s' => if same s s' then s' else s | none => s) s
where
  isInt (z : Zone) : Bool := match z.from_, z.to with
    | some (.int _), _ | _, some (.int _) => true
    | _, _ => false
  single (z : Zone) : Option Zone := match z.from_, z.to with
    | none, some (.int b) => some { z with from_ := some (.int (b - 1)) }
    | none, some (.str b) => (chopNul b).map fun c => { z with from_ := some (.str c) }
    | some (.int a), none => some { z with to := some (.int (a + 1)) }
    | _, _ => none

/-! ## The report -/

structure Gap (σ : Schema) where
  region : List (Pred σ)
  /-- A real row of the region, met by the search. `none`: the engine could not tell whether the region has one. -/
  example_ : Option (Row σ)
  /-- Is it proved that every row of the region is a gap? -/
  whole : Bool

def Gap.text (g : Gap σ) : String :=
  -- "is not null" is clear from the other conditions
  if g.region.isEmpty then "every row" else " and ".intercalate (g.region.map text1)
where
  text1 (e : Pred σ) : String := match e with
    | .mapK _ _ _ (.isNull a) => s!"{pretty a 4} is not null"
    | .cmp (t := .bool) _ .eq _ _ a (.lit (some b)) => if b then pretty a 3 else s!"not {pretty a 3}"
    | .cmp (t := .float64) _ op _ _ a (.lit (some x)) => float op a (Float.isNaN x) (pretty e 2)
    | .cmp (t := .float32) _ op _ _ a (.lit (some x)) => float op a (Float32.isNaN x) (pretty e 2)
    | e => pretty e 2
  float {t : DType} (op : CmpOp) (a : Expr σ t) (nan : Bool) (s : String) : String := match op, nan with
    | .eq, true => s!"{pretty a 4} is NaN"
    | .ne, true => s!"{pretty a 4} is not NaN"
    | _, _ => s

/-- The regions, with what was proved about them. -/
structure Report {σ : Schema} (as cs : List (Pred σ)) where
  gaps : List (Gap σ)
  /-- Is it proved that nothing is left out of the cases and the regions? -/
  all : Bool
  /-- The examples meet the assumptions, fall in no case, and belong to their region. -/
  real : ∀ g ∈ gaps, ∀ r, g.example_ = some r → Meets as r ∧ ¬ Covered cs r ∧ Meets g.region r
  /-- In a whole region, every row that meets the assumptions is a gap. -/
  sound : ∀ g ∈ gaps, g.whole = true → ∀ r, Meets as r → Meets g.region r → ¬ Covered cs r
  /-- If `all`, every row that meets the assumptions falls in a case or in a region. -/
  covers : all = true → ∀ r, Meets as r → Covered cs r ∨ ∃ g ∈ gaps, Meets g.region r

/-- All of them, as one condition. -/
def allOf : List (Pred σ) → Pred σ
  | [] => .lit (some true)
  | [e] => e
  | e :: es => .and e (allOf es)

theorem holds_allOf {es : List (Pred σ)} {r : Row σ} : (allOf es).holds r = true ↔ Meets es r := by
  induction es with
  | nil => simp [allOf, Meets, Expr.holds, Expr.eval]
  | cons e es ih =>
    cases es with
    | nil => simp [allOf, Meets]
    | cons e' es =>
      have : (allOf (e :: e' :: es)).holds r = (e.holds r && (allOf (e' :: es)).holds r) := by
        simp only [allOf, Expr.holds, Expr.eval]
        rcases e.eval r with _ | _ | _ <;> rcases Expr.eval (allOf (e' :: es)) r with _ | _ | _ <;> rfl
      rw [this, Bool.and_eq_true, ih]
      simp only [Meets, List.mem_cons, forall_eq_or_imp]

/-- Numbers of a common size, so that an example does not come from a sum that goes around. -/
def common (u : Table σ) : Form2 :=
  .all ((List.range u.length).map fun i => match typeAt u i with
    | .int64 => near i 0 1000000000000
    | .int32 => near i 0 1000000000
    | .timestamp => near i (preferred .timestamp) (100 * 365 * dayLen)
    | .timestampMs => near i (preferred .timestampMs) (100 * 365 * 86400000)
    | .timestampNs => near i (preferred .timestampNs) (100 * 365 * 86400000000000)
    | .time => between i 0 86399999999999
    | .decimal p _ _ => between i (1 - 10 ^ p) (10 ^ p - 1)
    | .date => near i (preferred .date) (100 * 365)
    | _ => .tt)
where
  near (i : Nat) (c d : Int) : Form2 := between i (c - d) (c + d)
  between (i : Nat) (lo hi : Int) : Form2 :=
    .mkOr (.atom (.inl (.null i))) (.mkAnd (.atom (.inl (.le (.const lo) 0 (.var i)))) (.atom (.inl (.le (.var i) 0 (.const hi)))))

/-- Values for the unknowns that the engine cannot refute, and a real row if it found one. -/
def seek (as cs : List (Pred σ)) : Option (Env2 × Option (Row σ)) :=
  let G := gapForm as cs []
  let real (ρ : Env2) := (acceptGap as cs G.2 ρ).map fun r => (envOf G.2 r, r)
  match find G.2 real G.1 with
  | .closed => none
  | .hit (ρ, r) =>
    if (common G.2).ev ρ then some (ρ, some r) else
      match find G.2 real (.mkAnd (common G.2) G.1) with
      | .hit (ρ, r) => some (ρ, some r)
      | _ => some (ρ, some r)
  | .maybe _ => match find G.2 some G.1 with
    | .hit ρ => some (ρ, none)
    | _ => some (envOf G.2 (rowOf G.2 ⟨⟨fun _ => false, fun _ => 0⟩, ⟨fun _ => false, fun _ => ""⟩⟩), none)

/-- Is the formula impossible? Returns the steps left, or `none` if it is possible or the steps ran out. It only guides the
choice of a region, so it needs no proof. -/
def Theory.refute (T : Theory) : (depth : Nat) → T.Store → Form T.Atom → (steps : Nat) → Option Nat
  | depth, s, f, steps =>
    let f := f.reduce (T.known s)
    match f.pick true with
    | none => if f.eval (fun _ => false) && (T.solve s).isSome then none else some steps
    | some (a, _) => match depth with
      | 0 => none
      | depth + 1 => (T.split s a).foldlM (init := steps) fun steps s' =>
        if steps == 0 then none else if (T.solve s').isNone then some (steps - 1) else T.refute depth s' f (steps - 1)

/-- Steps for each question about a region. -/
def effort : Nat := 300

def isNullAtom : Atom2 → Bool
  | .inl (.null _) | .inr (.null _) => true
  | _ => false

def Atom2.uses (i : Nat) : Atom2 → Bool
  | .inl (.null j) | .inr (.null j) => i == j
  | .inl (.le a _ b) => a.isVar i || b.isVar i
  | .inr (.le a _ b) => a.isVar i || b.isVar i

/-- The parts of a shape about what a formula with these atoms mentions. -/
def Shape.about (T : Terms σ) (atoms : List Atom2) (s : Shape) : Shape :=
  let shares (f : Form2) := f.atoms.any fun a => !isNullAtom a && atoms.contains a
  { zones := s.zones.filter fun (i, _) => match T.diff? i with
      | some (_, C, _) => C.any fun c => shares c.1
      | none => atoms.any (Atom2.uses i)
    links := s.links.filter fun l => shares l.form
    pairs := s.pairs.filter fun i => (T.pairs[i]?.map fun p => shares p.2).getD false }

/-- The region around some values, outside the regions `done`. -/
def regionOf (as cs done : List (Pred σ)) (ms : List (DType × Pt)) (ρ : Env2) : List (Pred σ) :=
  -- `seek` numbers the unknowns of the assumptions and of the cases first, so `ρ` fits this table too
  let A := truths as []
  let C := truths (cs ++ done) A.2
  let u := C.2
  let given := Form.all A.1
  let T := termsOf (as ++ cs ++ done) u
  let never (s : Shape) (f : Form2) : Bool :=
    let (facts, more) := s.facts T
    let f : Form2 := .mkAnd (.mkAnd more given) f
    ((theory u).refute f.size facts f effort).isSome
  let atoms := dedupe (given.atoms ++ C.1.flatMap (·.atoms))
  let cuts (i : Nat) := match T.diff? i with
    | some (_, _, cs) => cs
    | none => cutsOf atoms i
  let cases := C.1.map fun f => (f.atoms, f)
  -- most of the time, what is said about the terms of the case is enough
  let ok (old : List (Shape × Bool)) (s : Shape) : Option (List (Shape × Bool)) :=
    (cases.zip (old.map some ++ List.replicate (cases.length - old.length) none)).mapM fun ((atoms, f), m) =>
      let a := s.about T atoms
      let enough := match m with
        | some (b, e) => if a = b then e else never a f
        | none => never a f
      if enough || never s f then some (a, enough) else none
  let same (s s' : Shape) := never s (.mkNot (s'.form T))
  (widen ok [] same cuts (cell T atoms ρ)).preds T ms

/-- One gap, with each claim checked. -/
def mkGap (as cs : List (Pred σ)) (region : List (Pred σ)) (r : Option (Row σ)) : Gap σ where
  region := region
  example_ := r.filter fun r => isGap as cs r && region.all (·.holds r)
  whole := allGaps as cs region

/-- Regions until nothing is left. They may overlap. A region without proof ends the search: it comes from something the
engine does not look into, so leaving it out may not lead anywhere new. -/
def spread (as cs : List (Pred σ)) (ms : List (DType × Pt)) : (limit : Nat) → List (List (Pred σ)) → List (List (Pred σ))
  | 0, gs => gs
  | n + 1, gs => match seek as (cs ++ gs.map allOf) with
    | none => gs
    | some (ρ, _) =>
      let g := regionOf as cs [] ms ρ
      if allGaps as cs g then spread as cs ms n (gs ++ [g]) else gs

/-- What is left between the regions. -/
def fill (as cs : List (Pred σ)) (ms : List (DType × Pt)) : (limit : Nat) → List (Gap σ) → List (Gap σ)
  | 0, gs => gs
  | n + 1, gs =>
    let done := gs.map fun g => allOf g.region
    match seek as (cs ++ done) with
    | none => gs
    | some (ρ, r) =>
      let g := mkGap as cs (regionOf as cs done ms ρ) r
      if g.whole then fill as cs ms n (gs ++ [g]) else gs ++ [g]

/-- The same gaps in regions that do not overlap, the simplest ones first. `seeds` says where to look first. -/
def carve (as cs : List (Pred σ)) (ms : List (DType × Pt)) : (seeds : List (List (Pred σ))) → List (Gap σ) → List (Gap σ)
  | [], gs => gs
  | g :: seeds, gs =>
    let done := gs.map fun g => allOf g.region
    match seek as (cs ++ done ++ [.not (allOf g)]) with
    | some (ρ, some r) =>
      let g := mkGap as cs (regionOf as cs done ms ρ) (some r)
      carve as cs ms seeds (if g.whole then gs ++ [g] else gs)
    | _ => carve as cs ms seeds gs

/-- **What was forgotten, in regions**, at most `limit` of them. -/
def report (as cs : List (Pred σ)) (limit : Nat := 20) : Report as cs :=
  let ms := (as ++ cs).flatMap mentions
  let seeds := (spread as cs ms limit []).mergeSort fun a b => a.length ≤ b.length
  let gs := carve as cs ms seeds []
  let gs := (fill as cs ms (limit - gs.length) gs).map fun g => mkGap as cs g.region g.example_
  { gaps := gs
    all := allCovered as (cs ++ gs.map fun g => allOf g.region)
    real := fun g hg r hr => by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      have := (Option.filter_eq_some_iff.mp hr).2
      rw [Bool.and_eq_true] at this
      have k := isGap_iff.mp this.1
      exact ⟨k.1, k.2, List.all_eq_true.mp this.2⟩
    sound := fun g hg hw r m m' => by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      exact allGaps_ok hw r m m'
    covers := fun h r m => by
      obtain ⟨c, hc, k⟩ := allCovered_ok h r m
      rcases List.mem_append.mp hc with hc | hc
      · exact .inl ⟨c, hc, k⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact .inr ⟨g, hg, holds_allOf.mp k⟩ }

/-- The assumption, cut at each `and`. -/
def conjuncts : Pred σ → List (Pred σ)
  | .and a b => conjuncts a ++ conjuncts b
  | e => [e]

/-- Why a case never happens: the assumptions that rule it out, and whether the earlier cases are needed too. -/
structure Unreachable (σ : Schema) where
  position : Nat
  because : List (Pred σ)
  /-- Earlier cases that take its rows. -/
  earlier : List Nat

/-- Leaves out what is not needed. -/
def minimal {α : Type} (ok : List α → Bool) (l : List α) : List α :=
  go l []
where
  go : List α → List α → List α
    | [], keep => keep.reverse
    | a :: l, keep => if ok (keep.reverse ++ l) then go l keep else go l (a :: keep)

/-- The cases that never happen, given the earlier ones. -/
def unreachables (as cs : List (Pred σ)) : List (Unreachable σ) :=
  (List.range cs.length).filterMap fun k => match cs[k]? with
    | none => none
    | some c =>
      let before := (List.range k).filterMap fun i => cs[i]?.map (i, ·)
      if unreachable as (before.map (·.2)) c then
        let earlier := minimal (fun b => unreachable as (b.map (·.2)) c) before
        let because := minimal (fun a => unreachable a (earlier.map (·.2)) c) (as.flatMap conjuncts)
        some { position := k, because, earlier := earlier.map (·.1) }
      else none

theorem unreachables_ok {as cs : List (Pred σ)} {x : Unreachable σ} (hx : x ∈ unreachables as cs) {c : Pred σ}
    (hc : cs[x.position]? = some c) (r : Row σ) (m : Meets as r) (n : ¬ Covered (cs.take x.position) r) : c.holds r = false := by
  unfold unreachables at hx
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hx
  split at hk
  · cases hk
  · next c' hc' =>
    dsimp only at hk
    split at hk
    · next hu =>
      injection hk with hk
      subst hk
      dsimp only at hc n
      rw [hc'] at hc; injection hc with hc; subst hc
      refine unreachable_ok hu r m ?_
      rintro ⟨d, hd, hr⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      obtain ⟨i, hi, hp⟩ := List.mem_filterMap.mp hp
      obtain ⟨d, he, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact n ⟨d, List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt (List.mem_range.mp hi)]; exact he⟩, hr⟩
    · cases hk

/-- The engine, with the region of the first gap it cannot show. -/
def caseEngine : CaseEngine := caseEngineWith fun _ as cs =>
  match seek as cs with
  | some (ρ, _) => (mkGap as cs (regionOf as cs [] ((as ++ cs).flatMap mentions) ρ) none).text
  | none => ""

/-! ## The whole answer, as text -/

def plural (n : Nat) (one many : String) : String := if n == 1 then s!"1 {one}" else s!"{n} {many}"

/-- **The whole answer.** `contradictory`: no row meets the assumptions, and `why` are the ones that clash. Otherwise, what is left out
of the cases (`all`: is it proved that there is nothing else?) and the cases that never happen. -/
inductive Answer (σ : Schema) where
  | contradictory (why : List (Pred σ))
  | cases (gaps : List (Gap σ)) (all : Bool) (dead : List (Unreachable σ))

def answer (as cs : List (Pred σ)) : Answer σ :=
  if contradictory as then .contradictory (minimal contradictory (as.flatMap conjuncts))
  else let R := report as cs; .cases R.gaps R.all (unreachables as cs)

/-- With no gap and `all`, every row that meets the assumptions falls in a case. -/
theorem answer_complete {as cs : List (Pred σ)} {dead : List (Unreachable σ)} (h : answer as cs = .cases [] true dead) (r : Row σ)
    (m : Meets as r) : Covered cs r := by
  unfold answer at h; split at h
  · cases h
  · injection h with hg ha
    rcases (report as cs).covers ha r m with k | ⟨g, hm, _⟩
    · exact k
    · rw [hg] at hm; cases hm

/-- The example of a gap is a real one. -/
theorem answer_missing {as cs : List (Pred σ)} {gaps : List (Gap σ)} {all : Bool} {dead : List (Unreachable σ)}
    (h : answer as cs = .cases gaps all dead) {g : Gap σ} (hg : g ∈ gaps) {r : Row σ} (hr : g.example_ = some r) :
    Meets as r ∧ ¬ Covered cs r := by
  unfold answer at h; split at h
  · cases h
  · injection h with h1
    rw [← h1] at hg
    have := (report as cs).real g hg r hr
    exact ⟨this.1, this.2.1⟩

/-- A case in `dead` takes no row: the assumptions or the earlier cases rule it out. -/
theorem answer_unreachable {as cs : List (Pred σ)} {gaps : List (Gap σ)} {all : Bool} {dead : List (Unreachable σ)}
    (h : answer as cs = .cases gaps all dead) {x : Unreachable σ} (hx : x ∈ dead) {c : Pred σ} (hc : cs[x.position]? = some c)
    (r : Row σ) (m : Meets as r) (n : ¬ Covered (cs.take x.position) r) : c.holds r = false := by
  unfold answer at h; split at h
  · cases h
  · injection h with _ _ h3
    rw [← h3] at hx
    exact unreachables_ok hx hc r m n

/-- Contradictory assumptions: no row meets them. -/
theorem answer_contradictory {as cs : List (Pred σ)} {why : List (Pred σ)} (h : answer as cs = .contradictory why) (r : Row σ) :
    ¬ Meets as r := by
  unfold answer at h; split at h
  · next k => exact contradictory_ok k r
  · cases h

def reasons (es : List (Pred σ)) : List String := es.map (pretty · 2)

/-- The answer as text. `names` are the ones of the cases. -/
def Answer.text (names : List String) : Answer σ → String
  | .contradictory why => s!"✘ contradictory assumptions: no row can meet {" and ".intercalate (reasons why)}"
  | .cases gaps all dead =>
    let sure := gaps.filter (·.example_.isSome)
    let maybe := gaps.filter (·.example_.isNone)
    let numbered (gs : List (Gap σ)) (line : Gap σ → String) := (List.range gs.length).zip gs |>.map fun (i, g) => s!"  {i + 1}. {line g}"
    let eg (g : Gap σ) := match g.example_ with | some r => s!"    e.g. {rowText r}" | none => ""
    let first := if gaps.isEmpty && all then ["✔ complete: every row that meets the assumptions falls in a case"] else []
    let missing := if sure.isEmpty then [] else
      (s!"✘ {plural sure.length "missing case" "missing cases"}{if all then "" else ", and there may be more"}") ::
        numbered sure fun g => (if g.whole then g.text else s!"near {g.text}") ++ eg g
    let suspect := if maybe.isEmpty then [] else
      s!"? possibly missing, neither proved nor refuted" :: numbered maybe Gap.text
    let dead := dead.map fun x =>
      let why := (if x.because.isEmpty then [] else [s!"the assumptions require {" and ".intercalate (reasons x.because)}"]) ++
        (if x.earlier.isEmpty then [] else [s!"its rows fall in {", ".intercalate (x.earlier.map fun i => (names[i]?).getD "")}"])
      s!"⚠ {(names[x.position]?).getD ""} is unreachable: {if why.isEmpty then "it is never true" else " and ".intercalate why}"
    "\n".intercalate (first ++ missing ++ suspect ++ dead)

/-- The answer for cases with names. -/
def explainCases (as : List (Pred σ)) (cases : List (String × Pred σ)) : String := (answer as (cases.map (·.2))).text (cases.map (·.1))

end Tabulean.Guarantees
