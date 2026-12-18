import Tabulean

/-! # Tests of the missing cases

The theorems say that the answers are right; here the **compiled code** is compared with trying every combination of a
small domain. The domain has a value in each interval the conditions can tell apart, so it has a gap exactly when the
engine must find one.

`missing-cases` runs the tests; `missing-cases --bench` measures. -/

open Tabulean Guarantees

/-! ## Random conditions -/

abbrev Gen := StateM StdGen

def below (n : Nat) : Gen Nat := modifyGet fun g => let (k, g) := randNat g 0 (n - 1); (k, g)
def choose {α : Type} [Inhabited α] (l : List α) : Gen α := return l[← below l.length]!

/-- The columns of a schema, the constants to compare them with, and the values to try. -/
structure Field (σ : Schema) where
  t : DType
  e : Expr σ t
  consts : List t.Val

instance : Inhabited CmpOp := ⟨.eq⟩

instance : (t : DType) → Inhabited t.Val
  | .bool => ⟨false⟩ | .int8 => ⟨(0 : Int8)⟩ | .int16 => ⟨(0 : Int16)⟩ | .uint8 => ⟨(0 : UInt8)⟩ | .uint16 => ⟨(0 : UInt16)⟩ | .uint32 => ⟨(0 : UInt32)⟩ | .uint64 => ⟨(0 : UInt64)⟩ | .int32 => ⟨(0 : Int32)⟩ | .int64 => ⟨(0 : Int64)⟩ | .float64 => ⟨(0.0 : Float)⟩
  | .float32 => ⟨(0.0 : Float32)⟩ | .utf8 => ⟨""⟩ | .timestamp => ⟨(⟨0⟩ : Timestamp)⟩
  | .date => ⟨(⟨0⟩ : Date)⟩ | .timestampMs => ⟨(⟨0⟩ : TimestampMs)⟩ | .timestampNs => ⟨(⟨0⟩ : TimestampNs)⟩ | .time => ⟨(⟨0⟩ : Time)⟩ | .decimal p s ok => ⟨(⟨0⟩ : Decimal p s ok)⟩
  | .decimal128 p s ok => ⟨(⟨I128.ofInt 0⟩ : Decimal128 p s ok)⟩

def ops : List CmpOp := [.eq, .ne, .lt, .le, .gt, .ge]

def operand {σ : Schema} (f : Field σ) : Gen (Expr σ f.t) := do
  let c ← choose f.consts
  match ← below 12 with
  | 0 => return f.e.fillNull (.lit (some c))
  | 1 => return .cond (.isNull f.e) (.lit (some c)) f.e
  | 2 => return .cond (mkCmp .gt f.e (.lit (some c))) (.lit (some c)) f.e
  | _ => return f.e

def atom {σ : Schema} (fs : List (Field σ)) : Gen (Pred σ) := do
  let some f := fs[← below fs.length]? | return .lit (some true)
  let a ← operand f
  match ← below 12 with
  | 0 | 1 => return .isNull a
  | 2 => return .not (.isNull a)
  | 3 | 4 => return a.isIn [← choose f.consts, ← choose f.consts]
  | 5 => return .and (mkCmp .ge a (.lit (some (← choose f.consts)))) (mkCmp .le a (.lit (some (← choose f.consts))))
  | 6 => match f with
    | ⟨.float64, e, _⟩ => if (← below 2) == 0 then return e.isNan else return e.isNotNan
    | ⟨.bool, e, _⟩ => return e
    | _ => return .isNull a
  | 7 | 8 =>
    -- two columns of the same type, or a column and itself
    let some g := fs[← below fs.length]? | return .isNull a
    if h : g.t = f.t then return mkCmp (← choose ops) a (h ▸ (← operand g)) else return mkCmp (← choose ops) a (.lit (some (← choose f.consts)))
  | _ => return mkCmp (← choose ops) a (.lit (some (← choose f.consts)))

def condition {σ : Schema} (fs : List (Field σ)) (atom : List (Field σ) → Gen (Pred σ) := atom) : Nat → Gen (Pred σ)
  | 0 => atom fs
  | n + 1 => do match ← below 7 with
    | 0 | 1 => return .and (← condition fs atom n) (← condition fs atom n)
    | 2 | 3 => return .or (← condition fs atom n) (← condition fs atom n)
    | 4 => return .not (← condition fs atom n)
    | 5 => return .cond (← condition fs atom n) (← condition fs atom n) (← condition fs atom n)
    | _ => atom fs

/-- `a - b`, `a + 1` and the like against a constant or a column. -/
def diffAtom {σ : Schema} (plus minus : {t : DType} → Expr σ t → Expr σ t → Option (Expr σ t)) (fs : List (Field σ)) : Gen (Pred σ) := do
  if (← below 3) == 0 then return ← atom fs
  let some f := fs[← below fs.length]? | return .lit none
  let some g := fs[← below fs.length]? | return .lit none
  let c := Expr.lit (some (← choose f.consts))
  if h : g.t = f.t then
    let e := h ▸ g.e
    let some x := (match ← below 5 with
      | 0 | 1 => (minus f.e e).map fun d => (d, c)
      | 2 => (plus e c).map fun s => (f.e, s)
      | 3 => (minus e c).map fun s => (s, f.e)
      | _ => (minus c e).map fun d => (d, c)) | atom fs
    return mkCmp (← choose ops) x.1 x.2
  else atom fs

/-! ## Comparison with every combination -/

def rowsOf : (σ : Schema) → ((t : DType) → List (Option t.Val)) → List (Row σ)
  | [], _ => [()]
  | (_, t) :: σ, d => (d t).flatMap fun v => (rowsOf σ d).map fun r => (v, r)

def domain : (t : DType) → List (Option t.Val)
  | .bool => [none, some false, some true]
  | .int64 => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map some
  | .int32 => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int32).map some
  | .int8 => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int8).map some
  | .int16 => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int16).map some
  | .uint8 => none :: ([0, 1, 2, 3, 4] : List UInt8).map some
  | .uint16 => none :: ([0, 1, 2, 3, 4] : List UInt16).map some
  | .uint32 => none :: ([0, 1, 2, 3, 4] : List UInt32).map some
  | .uint64 => none :: ([0, 1, 2, 3, 4] : List UInt64).map some
  | .utf8 => none :: ["", "A", "a", "aa", "b", "c"].map some
  | .float64 => none :: ([-1.0, 0.0, 0.5, 1.0, 2.0, 0.0 / 0.0] : List Float).map some
  | .float32 => none :: ([-1.0, 0.0, 0.5, 1.0, 2.0, 0.0 / 0.0] : List Float32).map some
  | .timestamp => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map (some ⟨·⟩)
  | .timestampMs => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map (some ⟨·⟩)
  | .timestampNs => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map (some ⟨·⟩)
  | .time => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map (some ⟨·⟩)
  | .decimal .. => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int64).map (some ⟨·⟩)
  | .decimal128 .. => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int).map (some ⟨I128.ofInt ·⟩)
  | .date => none :: ([-2, -1, 0, 1, 2, 3, 4] : List Int32).map (some ⟨·⟩)

def constants : (t : DType) → List t.Val
  | .bool => [false, true]
  | .int64 => ([0, 1, 2] : List Int64)
  | .int32 => ([0, 1, 2] : List Int32)
  | .int8 => ([0, 1, 2] : List Int8)
  | .int16 => ([0, 1, 2] : List Int16)
  | .uint8 => ([0, 1, 2] : List UInt8)
  | .uint16 => ([0, 1, 2] : List UInt16)
  | .uint32 => ([0, 1, 2] : List UInt32)
  | .uint64 => ([0, 1, 2] : List UInt64)
  | .utf8 => ["", "a", "b"]
  | .float64 => ([0.0, -0.0, 1.0, 0.0 / 0.0] : List Float)
  | .float32 => ([0.0, 1.0] : List Float32)
  | .timestamp => ([0, 1, 2] : List Int64).map (⟨·⟩)
  | .timestampMs => ([0, 1, 2] : List Int64).map (⟨·⟩)
  | .timestampNs => ([0, 1, 2] : List Int64).map (⟨·⟩)
  | .time => ([0, 1, 2] : List Int64).map (⟨·⟩)
  | .decimal .. => ([0, 1, 2] : List Int64).map (⟨·⟩)
  | .decimal128 .. => ([0, 1, 2] : List Int).map (⟨I128.ofInt ·⟩)
  | .date => ([0, 1, 2] : List Int32).map (⟨·⟩)

def columnsOf : (σ : Schema) → List ((t : DType) × Idx σ t)
  | [] => []
  | (_, t) :: σ => ⟨t, .here⟩ :: (columnsOf σ).map fun c => ⟨c.1, .there c.2⟩

def fieldsOf (σ : Schema) : List (Field σ) := (columnsOf σ).map fun c => ⟨c.1, .col c.2, constants c.1⟩

/-- The answer is the one found by trying every row. `exact`: a doubt is an error too. -/
def verdict {σ : Schema} (rows : List (Row σ)) (as cs : List (Pred σ)) (exact : Bool) : Option String := Id.run do
  let gap (r : Row σ) := isGap as cs r
  let some_ := rows.any gap
  match caseEngine.check as cs with
  | .complete => if some_ then return some "complete, but there is a gap"
  | .missing r =>
    if !gap r then return some "the example is not a gap"
    if exact && !some_ then return some "the domain of the test is too small"
  | .possiblyMissing _ => if exact then return some "no answer"
  let R := report as cs 200
  for r in rows do
    let n := R.gaps.countP fun g => g.region.all (·.holds r)
    if as.all (·.holds r) then
      if R.all && gap r && n == 0 then return some "a gap out of the regions"
      if exact && n > 1 then return some "two regions with the same row"
      if !gap r && R.gaps.any fun g => g.whole && g.region.all (·.holds r) then return some "a region with a row that is in a case"
  if exact && !(R.all && R.gaps.all fun g => g.whole && g.example_.isSome) then return some "a region without proof"
  for k in List.range cs.length do
    if let some c := cs[k]? then
      let reached := rows.any fun r => c.holds r && isGap as (cs.take k) r
      let u := caseEngine.unreachable as (cs.take k) c
      if u && reached then return some s!"case {k} is reachable"
      if exact && !u && !reached then return some s!"case {k} is unreachable"
  let none_ := !rows.any fun r => as.all (·.holds r)
  let c := caseEngine.contradictory as
  if c && !none_ then return some "the assumptions are not contradictory"
  if exact && none_ && !c then return some "the assumptions are contradictory"
  return none

def showAll {σ : Schema} (as cs : List (Pred σ)) : String :=
  s!"assumptions: {as.map (pretty · 0)}\ncases: {cs.map (pretty · 0)}"

def randomTests (σ : Schema) (n seed : Nat) (extra : List (Pred σ)) (atom : List (Field σ) → Gen (Pred σ) := atom)
    (domain : (t : DType) → List (Option t.Val) := domain) : IO Bool := do
  let rows := rowsOf σ domain
  let fs := fieldsOf σ
  let mut g := mkStdGen seed
  let mut full := 0
  for i in List.range n do
    let gen : Gen (List (Pred σ) × List (Pred σ)) := do
      let as ← (List.range (← below 3)).mapM fun _ => do condition fs atom (← below 2)
      let cs ← (List.range (1 + (← below 4))).mapM fun _ => do condition fs atom (← below 3)
      -- a condition the engine does not look into
      let cs ← if extra.isEmpty then pure cs else return (as, (.or (← pick' extra) (.and (← pick' extra) (← atom fs))) :: cs)
      return (as, cs)
    let ((as, cs), g') := gen.run g
    g := g'
    if let some e := verdict rows as cs extra.isEmpty then
      IO.eprintln s!"{σ.map (·.1)}, test {i}: {e}\n{showAll as cs}\n{explainCases as ((List.range cs.length).zip cs |>.map fun (k, c) => (s!"case {k}", c))}"
      return false
    unless rows.any (isGap as cs) do full := full + 1
  IO.println s!"ok  {n} random sets over {σ.map (·.1)}, {full} of them complete"
  return true
where
  pick' (l : List (Pred σ)) : Gen (Pred σ) := do return (l[← below l.length]?).getD (.lit none)

/-! ## The examples of the documentation, and the limits of the types -/

def same (name got want : String) : IO Bool := do
  if got == want then IO.println s!"ok  {name}"; return true
  IO.eprintln s!"{name}:\n{got}\nexpected:\n{want}"; return false

def day (n : Int) : Timestamp := ⟨Int64.ofInt ((20454 + n) * 86400000000)⟩

abbrev Entries : Schema := [("amount", .int64), ("description", .utf8), ("date", .timestamp)]
abbrev Counts : Schema := [("exact", .int64), ("near", .int64)]
abbrev Dates : Schema := [("date", .timestamp)]
abbrev Days : Schema := [("due", .date)]
abbrev Num : Schema := [("n", .int64)]
abbrev Txt : Schema := [("s", .utf8)]
abbrev Flt : Schema := [("x", .float64)]

def notNull {σ : Schema} {t : DType} (e : Expr σ t) : Pred σ := .not (.isNull e)

def examples : IO Bool := do
  let amount : Expr Entries .int64 := col "amount"
  let description : Expr Entries .utf8 := col "description"
  let date : Expr Entries .timestamp := col "date"
  let year := (date >=. lit (day 0)) &&& (date <=. lit (day 364))
  let text := (amount >. 0) &&& (description ==. lit "")
  let cases (nd : Pred Entries) := [("charge", (amount >. 0) &&& (description !=. lit "")), ("no_description", nd), ("refund", amount <. 0)]
  let old := [("old_rule", date <. lit (day 0))]
  let mut ok := true
  ok := (← same "example 1" (explainCases [notNull amount, year] (cases text ++ old))
    "✘ 2 missing cases
  1. amount = 0    e.g. amount=0, description=\"\", date=2026-01-01
  2. amount > 0 and description is null    e.g. amount=1, description=null, date=2026-01-01
⚠ old_rule is unreachable: the assumptions require date >= 2026-01-01") && ok
  ok := (← same "example 1, closed" (explainCases [notNull amount, year, amount !=. 0] (cases ((amount >. 0) &&& (.isNull description ||| (description ==. lit "")))))
    "✔ complete: every row that meets the assumptions falls in a case") && ok
  let d : Expr Dates .timestamp := col "date"
  ok := (← same "example 3" (explainCases [] [("old", d <. lit (day 151)), ("new", d >. lit (day 151))])
    "✘ 2 missing cases
  1. date = 2026-06-01    e.g. date=2026-06-01
  2. date is null    e.g. date=null") && ok
  let due : Expr Days .date := col "due"
  let june (n : Int32) : Expr Days .date := lit (⟨20605 + n⟩ : Date)
  ok := (← same "example 3 with days" (explainCases [] [("old", due <. june 0), ("new", due >. june 0)])
    "✘ 2 missing cases
  1. due = 2026-06-01    e.g. due=2026-06-01
  2. due is null    e.g. due=null") && ok
  ok := (← same "days are whole" (explainCases [notNull due] [("until", due <=. june 0), ("after", due >=. june 1)])
    "✔ complete: every row that meets the assumptions falls in a case") && ok
  let exact : Expr Counts .int64 := col "exact"
  let near : Expr Counts .int64 := col "near"
  ok := (← same "example 6" (explainCases [notNull exact, notNull near, exact >=. 0, exact <=. near]
      [("matched", exact ==. 1), ("similar", (exact ==. 0) &&& (near ==. 1)), ("unmatched", near ==. 0)])
    "✘ 2 missing cases
  1. exact >= 2    e.g. exact=2, near=2
  2. exact = 0 and near >= 2    e.g. exact=0, near=2") && ok
  return ok

abbrev Payments : Schema := [("issue", .timestamp), ("payment", .timestamp)]

/-- `total_days(a - b)`. -/
def totalDays {σ : Schema} (a b : Expr σ .timestamp) : Expr σ .int64 := (a - b).dt.totalDays

abbrev Payers : Schema := [("payer", .utf8), ("client", .utf8)]

def differences : IO Bool := do
  let issue : Expr Payments .timestamp := col "issue"
  let payment : Expr Payments .timestamp := col "payment"
  let late := totalDays payment issue
  let known := [notNull issue, notNull payment]
  let mut ok := true
  ok := (← same "days late" (explainCases (known ++ [issue <=. payment]) [("on_time", late <=. 30), ("late", (late >. 30) &&& (late <. 90))])
    "✘ 1 missing case
  1. total_days(payment - issue) >= 90    e.g. issue=2025-10-03, payment=2026-01-01") && ok
  ok := (← same "days late, complete" (explainCases known [("on_time", late <=. 30), ("late", late >. 30)])
    "✔ complete: every row that meets the assumptions falls in a case") && ok
  let p : Expr Payers .utf8 := col "payer"
  let c : Expr Payers .utf8 := col "client"
  ok := (← same "an unknown function" (explainCases [notNull p, notNull c] [("same", (p.str.levenshtein c) ==. 0)])
    "? possibly missing, neither proved nor refuted
  1. str.levenshtein(payer, client) != 0") && ok
  let exact : Expr Counts .int64 := col "exact"
  let near : Expr Counts .int64 := col "near"
  ok := (← same "difference" (explainCases [notNull exact, notNull near] [("a", exact - near <. 2), ("b", exact - near >. 2)])
    "✘ 1 missing case
  1. exact - near = 2    e.g. exact=2, near=0") && ok
  ok := (← same "two sides" (explainCases [notNull exact, notNull near, exact >=. 0, near >=. 0, near <=. 100] [("a", exact <=. near + 5)])
    "✘ 1 missing case
  1. exact > near + 5    e.g. exact=6, near=0") && ok
  -- the sum goes around: `exact + 1 > exact` is false for the highest value
  ok := (← same "overflow" (explainCases [notNull exact] [("a", exact + 1 >. exact)])
    "✘ 1 missing case
  1. exact = 9223372036854775807    e.g. exact=9223372036854775807, near=0") && ok
  return ok

/-- Small integers and the two ends of the type. -/
def ends : (t : DType) → List (Option t.Val)
  | .int64 => none :: ((List.range 17).map fun (i : Nat) => some (Int64.ofInt (i - 7))) ++
      (List.range 5).flatMap fun i => [some (Int64.maxValue - Int64.ofNat i), some (Int64.minValue + Int64.ofNat i)]
  | .int32 => none :: ((List.range 17).map fun (i : Nat) => some (Int32.ofInt (i - 7))) ++
      (List.range 5).flatMap fun i => [some (Int32.maxValue - Int32.ofNat i), some (Int32.minValue + Int32.ofNat i)]
  | .int8 => none :: ([-128, -127, -126, -2, -1, 0, 1, 2, 3, 4, 5, 8, 124, 125, 126, 127] : List Int8).map some
  | .int16 => none :: ([-32768, -32767, -2, -1, 0, 1, 2, 3, 4, 5, 8, 32764, 32765, 32766, 32767] : List Int16).map some
  | .uint8 => none :: ([0, 1, 2, 3, 4, 5, 8, 252, 253, 254, 255] : List UInt8).map some
  | .uint16 => none :: ([0, 1, 2, 3, 4, 5, 8, 65532, 65533, 65534, 65535] : List UInt16).map some
  | .uint32 => none :: ([0, 1, 2, 3, 2147483647, 2147483648, 4294967292, 4294967293, 4294967294, 4294967295] : List UInt32).map some
  | .uint64 => none :: ([0, 1, 2, 3, 9223372036854775807, 9223372036854775808, 18446744073709551612, 18446744073709551613, 18446744073709551614, 18446744073709551615] : List UInt64).map some
  | t => domain t

def plusOf {σ : Schema} : {t : DType} → Expr σ t → Expr σ t → Option (Expr σ t)
  | .int64, a, b => some (a + b) | .int32, a, b => some (a + b) | _, _, _ => none
def minusOf {σ : Schema} : {t : DType} → Expr σ t → Expr σ t → Option (Expr σ t)
  | .int64, a, b => some (a - b) | .int32, a, b => some (a - b) | _, _, _ => none

def limits : IO Bool := do
  let n : Expr Num .int64 := col "n"
  let top := lit (σ := Num) Int64.maxValue
  let low := lit (σ := Num) Int64.minValue
  let mut ok := true
  ok := (← same "highest int64" (explainCases [notNull n] [("a", n <. top)]) "✘ 1 missing case\n  1. n = 9223372036854775807    e.g. n=9223372036854775807") && ok
  ok := (← same "lowest int64" (explainCases [notNull n] [("a", n >. low)]) "✘ 1 missing case\n  1. n = -9223372036854775808    e.g. n=-9223372036854775808") && ok
  ok := (← same "above the highest" (explainCases [notNull n] [("a", n <=. top), ("b", n >. top)])
    "✔ complete: every row that meets the assumptions falls in a case\n⚠ b is unreachable: it is never true") && ok
  let s : Expr Txt .utf8 := col "s"
  ok := (← same "between two texts" (explainCases [notNull s] [("a", s <=. lit "a"), ("b", s >=. lit "a\x00")])
    "✔ complete: every row that meets the assumptions falls in a case") && ok
  ok := (← same "from a to b" (explainCases [notNull s] [("a", s <=. lit "a"), ("b", s >=. lit "b")])
    "✘ 1 missing case\n  1. s > \"a\" and s < \"b\"    e.g. s=\"a\\x00\"") && ok
  ok := (← same "any other text" (explainCases [] [("a", s ==. lit "a")])
    "✘ 2 missing cases\n  1. s != \"a\"    e.g. s=\"\"\n  2. s is null    e.g. s=null") && ok
  let x : Expr Flt .float64 := col "x"
  ok := (← same "NaN" (explainCases [notNull x] [("small", x <. lit 1.0), ("large", (x >=. lit 1.0) &&& ~~~x.isNan)])
    "✘ 1 missing case\n  1. x is NaN    e.g. x=NaN") && ok
  ok := (← same "contradiction" (explainCases [notNull n, (n >. 3) &&& (n <. 10), n <. 2] [("a", n ==. 1)])
    "✘ contradictory assumptions: no row can meet n > 3 and n < 2") && ok
  return ok

/-! ## Times -/

def wide : Schema := (List.range 12).map fun i => (s!"c{i}", if i % 4 == 3 then .utf8 else .int64)

/-- `n` cases that leave nothing out: the branches of a tree of random yes-or-no questions. -/
def tree {σ : Schema} (fs : List (Field σ)) (atom : List (Field σ) → Gen (Pred σ)) : (fuel n : Nat) → List (Pred σ) → Gen (List (Pred σ))
  | 0, _, path => return [allOf path]
  | fuel + 1, n, path => do
    if n ≤ 1 then return [allOf path]
    let a ← atom fs
    let k := 1 + (← below (n - 1))
    let yes ← tree fs atom fuel k (path ++ [a])
    let no ← tree fs atom fuel (n - k) (path ++ [.or (.not a) (.isNull a)])
    return yes ++ no

def bench (regions : Bool) (atom : List (Field wide) → Gen (Pred wide)) : IO Unit := do
  let fs := fieldsOf wide
  for n in [10, 20, 40] do
    let mut worst := 0
    let mut total := 0
    let mut worstR := 0
    let mut totalR := 0
    let mut g := mkStdGen 7
    for _ in List.range 20 do
      let gen : Gen (List (Pred wide)) := (List.range n).mapM fun _ => do
        let parts ← (List.range (1 + (← below 3))).mapM fun _ => atom fs
        return allOf parts
      let (cs, g') := gen.run g
      g := g'
      let t0 ← IO.monoNanosNow
      let r := match caseEngine.check [] cs with | .complete => 0 | .missing _ => 1 | .possiblyMissing _ => 2
      if r == 2 then IO.println "no answer"
      let t1 ← IO.monoNanosNow
      worst := max worst (t1 - t0); total := total + (t1 - t0)
      if regions then
        if (report [] cs 10).gaps.length == 1000 then IO.println ""
        let t2 ← IO.monoNanosNow
        worstR := max worstR (t2 - t1); totalR := totalR + (t2 - t1)
    let mut worstC := 0
    let mut totalC := 0
    for _ in List.range 20 do
      let (cs, g') := (tree fs atom n n []).run g
      g := g'
      let t0 ← IO.monoNanosNow
      match caseEngine.check [] cs with | .complete => pure () | _ => IO.println "wrong answer"
      let t1 ← IO.monoNanosNow
      worstC := max worstC (t1 - t0); totalC := totalC + (t1 - t0)
    IO.println s!"{n} complete cases: {totalC / 20000} µs on average, {worstC / 1000} µs at most"
    IO.println s!"{n} cases: check {total / 20000} µs on average, {worst / 1000} µs at most; 10 regions {totalR / 20000} µs, {worstR / 1000} µs at most"
    (← IO.getStdout).flush

/-! ## Several tables -/

abbrev Invoices : Schema := [("client", .int64), ("date", .date)]
abbrev Contracts : Schema := [("client", .int64), ("start", .date), ("end", .date)]
abbrev Billing : Fin 2 → Schema := fun | 0 => Invoices | 1 => Contracts

namespace Example8
abbrev Pair : Schema := [("client", .int64), ("date", .date), ("client", .int64), ("start", .date), ("end", .date)]

def client : Expr Pair .int64 := .col .here
def date : Expr Pair .date := .col (.there .here)
def client' : Expr Pair .int64 := .col (.there (.there .here))
def start : Expr Pair .date := .col (.there (.there (.there .here)))
def end_ : Expr Pair .date := .col (.there (.there (.there (.there .here))))

def ofClient : Pred Pair := mkCmp .eq client' client
def inForce : Pred Pair := allOf [ofClient, mkCmp .le start date, mkCmp .le date end_]
def ended : Pred Pair := allOf [ofClient, mkCmp .lt end_ date]

def related (n : Nat) (e : Pred Pair) : Cond Billing 0 := .atLeast n 1 (joinCols Invoices Contracts) e

def cases : List (String × Cond Billing 0) := [
  ("active", .and (related 1 inForce) (.not (related 2 inForce))),
  ("expired", .and (.not (related 1 inForce)) (related 1 ended))]

def given : List ((b : Fin 2) × Cond Billing b) :=
  let i : Pred Invoices := allOf [notNull (col "client" : Expr Invoices .int64), notNull (col "date" : Expr Invoices .date)]
  let c : Pred Contracts := allOf [notNull (col "client" : Expr Contracts .int64), notNull (col "start" : Expr Contracts .date),
    notNull (col "end" : Expr Contracts .date)]
  let order : Pred Contracts := (col "start" : Expr Contracts .date) <=. col "end"
  [⟨0, .row i⟩, ⟨1, .row c⟩, ⟨1, .row order⟩]

def names : Names Billing 0 where
  table := fun | 0 => "invoices" | 1 => "contracts"
  sets := [⟨1, inForce, "contracts in force"⟩, ⟨1, ofClient, "contracts of the client"⟩]

def run : IO Bool := do
  let has : (b : Fin 2) × Cond Billing b := ⟨0, related 1 ofClient⟩
  let mut ok := true
  ok := (← same "example 8" (explainWorld names (given ++ [has]) cases)
    "✘ 2 missing cases
  1. all contracts of the client have start > invoices.date
     invoices:    client=0, date=2025-12-31
     contracts:   client=0, start=2026-01-01, end=2026-01-01
  2. two or more contracts in force
     invoices:    client=0, date=2026-01-01
     contracts:   client=0, start=2026-01-01, end=2026-01-01
                  client=0, start=2026-01-01, end=2026-01-01") && ok
  ok := (← same "example 8, without `has`" (explainWorld names given cases)
    "✘ 3 missing cases
  1. no contracts of the client
     invoices:    client=0, date=2026-01-01
  2. all contracts of the client have start > invoices.date
     invoices:    client=0, date=2025-12-31
     contracts:   client=0, start=2026-01-01, end=2026-01-01
  3. two or more contracts in force
     invoices:    client=0, date=2026-01-01
     contracts:   client=0, start=2026-01-01, end=2026-01-01
                  client=0, start=2026-01-01, end=2026-01-01") && ok
  let rest : List (String × Cond Billing 0) := [("overlap", related 2 inForce), ("future", .and (.not (related 1 inForce)) (.not (related 1 ended)))]
  ok := (← same "example 8, closed" (explainWorld names (given ++ [has]) (cases ++ rest))
    "✔ complete: every row that meets the assumptions falls in a case") && ok
  -- every contract needs an invoice and every invoice a contract: the links go around, so "complete" is out of reach
  let back : (b : Fin 2) × Cond Billing b := ⟨1, .atLeast 1 0 (joinCols Contracts Invoices) (mkCmp .eq (.col .here) (.col (.there (.there (.there .here)))))⟩
  let around := worldEngine.check (given ++ [has, back]) (cases ++ rest |>.map (·.2))
  ok := (← same "links that go around" (match around with | .possiblyMissing s => s | .complete => "complete" | .missing .. => "missing")
    "the assumptions lead from one table to another and back, or need too many rows") && ok
  return ok
end Example8

abbrev Three : Fin 3 → Schema := fun | 0 => [("k", .int64), ("x", .int64)] | 1 => [("k", .int64), ("y", .int64)] | 2 => [("k", .int64), ("z", .int64)]

def counted (i j : Fin 3) : Gen (Cond Three i) := do
  let fs := fieldsOf (Three i ++ Three j)
  let es ← (List.range (1 + (← below 2))).mapM fun _ => atom fs
  return .atLeast (1 + (← below 2)) j (joinCols _ _) (allOf es)

/-- A condition about table `i` that counts rows of the tables after it. -/
def worldCond (i : Fin 3) : Nat → Gen (Cond Three i)
  | 0 => do
    let later := (List.finRange 3).filter (i < ·)
    match later[← below (later.length + 1)]? with
    | some j => counted i j
    | none => return .row (← atom (fieldsOf (Three i)))
  | n + 1 => do match ← below 4 with
    | 0 => return .not (← worldCond i n)
    | 1 => return .and (← worldCond i n) (← worldCond i n)
    | 2 => return .or (← worldCond i n) (← worldCond i n)
    | _ => worldCond i n

def worldTests (n seed : Nat) : IO Bool := do
  let values : (t : DType) → List (Option t.Val) := fun | .int64 => [none, some 0, some 1] | _ => [none]
  let rows (i : Fin 3) := rowsOf (Three i) values
  let upTo2 {α : Type} (l : List α) : List (List α) := [] :: l.map ([·]) ++ (List.range l.length).flatMap fun i => (l[i]?).toList.flatMap fun a => (l.drop i).map ([a, ·])
  let bs := upTo2 (rows 1)
  let cs' := [] :: (rows 2).map ([·])
  let mut g := mkStdGen seed
  let mut full := 0
  let mut partly := 0
  let mut many := 0
  for i in List.range n do
    let gen : Gen (List ((b : Fin 3) × Cond Three b) × List (Cond Three 0)) := do
      let as ← (List.range (← below 3)).mapM fun _ => do
        let b : Fin 3 := if (← below 2) == 0 then 0 else 1
        return (⟨b, ← worldCond b (← below 2)⟩ : (b : Fin 3) × Cond Three b)
      let cs ← (List.range (1 + (← below 3))).mapM fun _ => do worldCond 0 (← below 3)
      return (as, cs)
    let ((as, cs), g') := gen.run g
    g := g'
    let gap (w : World Three) (r : Row (Three 0)) : Bool := as.all (fun a => (w a.1).all fun r => a.2.holds w r) && !cs.any (·.holds w r)
    let found := (rows 0).any fun r => bs.any fun b => cs'.any fun c => gap (fun | 0 => [r] | 1 => b | 2 => c) r
    let bad ← match worldEngine.check as cs with
      | .complete => do full := full + 1; pure (if found then some "complete, with a gap" else none)
      | .missing w r => pure (if gap w r then none else some "not a gap")
      | .possiblyMissing s => if (toTry as [] cs).2 then pure (some s) else do many := many + 1; pure none
    if let some e := bad then IO.eprintln s!"several tables, test {i}: {e}"; return false
    if i < n / 10 then
      let R := worldReport as cs
      unless R.all && R.gaps.all (·.whole) do partly := partly + 1
  IO.println s!"ok  {n} random sets over three tables, {full} of them complete, {many} with too many rows; {partly} of {n / 10} reports not whole"
  return true

/-- `n` cases that leave nothing out, about invoices and their contracts. -/
def worldTree : (fuel n : Nat) → List (Cond Billing 0) → Gen (List (Cond Billing 0))
  | 0, _, path => return [allOfC path]
  | fuel + 1, n, path => do
    if n ≤ 1 then return [allOfC path]
    let pool := [Example8.related 1 Example8.inForce, Example8.related 2 Example8.inForce, Example8.related 1 Example8.ended, Example8.related 1 Example8.ofClient]
    let (yes, no) : Cond Billing 0 × Cond Billing 0 ← match pool[← below 8]? with
      | some c => pure (c, .not c)
      | none => do
        let a : Pred Invoices ← atom (fieldsOf Invoices)
        pure (.row a, .row (.or (.not a) (.isNull a)))
    let k := 1 + (← below (n - 1))
    return (← worldTree fuel k (path ++ [yes])) ++ (← worldTree fuel (n - k) (path ++ [no]))

def benchWorld : IO Unit := do
  for n in [10, 20, 40] do
    let mut g := mkStdGen 7
    let mut worst := (0, 0)
    let mut total := (0, 0)
    let mut open_ := 0
    for _ in List.range 10 do
      let (cs, g') := (worldTree n n []).run g
      g := g'
      let t0 ← IO.monoNanosNow
      match worldEngine.check Example8.given cs with | .complete => pure () | _ => IO.println "wrong answer"
      let t1 ← IO.monoNanosNow
      match worldEngine.check Example8.given (cs.drop 1) with | .missing .. => open_ := open_ + 1 | _ => pure ()
      let t2 ← IO.monoNanosNow
      worst := (max worst.1 (t1 - t0), max worst.2 (t2 - t1)); total := (total.1 + (t1 - t0), total.2 + (t2 - t1))
    IO.println s!"{n} cases, two tables: complete {total.1 / 10000} µs on average, {worst.1 / 1000} µs at most; without the first case {total.2 / 10000} µs, {worst.2 / 1000} µs at most ({open_} of 10 with a gap)"
    (← IO.getStdout).flush
  let t0 ← IO.monoNanosNow
  let s := explainWorld Example8.names Example8.given Example8.cases
  if s.isEmpty then IO.println ""
  IO.println s!"example 8, the whole report: {((← IO.monoNanosNow) - t0) / 1000} µs"

def main (args : List String) : IO UInt32 := do
  if args.contains "--tables" then return if (← worldTests 300 11) then 0 else 1
  if args.contains "--bench-tables" then benchWorld; return 0
  if args.contains "--bench" then 
    unless args.contains "--diff" do bench (!args.contains "--check") atom
    IO.println "with differences:"
    bench (!args.contains "--check") (diffAtom plusOf minusOf)
    return 0
  let mut ok ← examples
  ok := (← limits) && ok
  ok := (← differences) && ok
  ok := (← Example8.run) && ok
  ok := (← worldTests 300 11) && ok
  ok := (← randomTests [("a", .int64), ("b", .int64)] 1500 1 []) && ok
  ok := (← randomTests [("a", .int32), ("s", .utf8), ("f", .bool)] 1500 2 []) && ok
  ok := (← randomTests [("x", .float64), ("t", .timestamp)] 1500 3 []) && ok
  ok := (← randomTests [("d", .date), ("e", .date)] 1000 8 []) && ok
  ok := (← randomTests [("m", .timestampMs), ("n", .timestampNs)] 1000 9 []) && ok
  ok := (← randomTests [("h", .time), ("t", .time)] 1000 10 []) && ok
  ok := (← randomTests [("a", .decimal 1 0), ("b", .decimal 1 0)] 1000 11 []) && ok
  ok := (← randomTests [("a", .decimal 10 2), ("i", .int64)] 1000 12 []) && ok
  ok := (← randomTests [("a", .decimal128 38 2), ("i", .int64)] 1000 13 []) && ok
  ok := (← randomTests [("a", .int64), ("b", .int64)] 1000 5 [] (diffAtom plusOf minusOf) ends) && ok
  ok := (← randomTests [("a", .int32), ("b", .int32)] 1000 6 [] (diffAtom plusOf minusOf) ends) && ok
  ok := (← randomTests [("a", .int8), ("b", .int8)] 500 20 [] (domain := ends)) && ok
  ok := (← randomTests [("a", .int16), ("b", .int16)] 500 21 [] (domain := ends)) && ok
  ok := (← randomTests [("a", .uint8), ("b", .uint8)] 500 22 [] (domain := ends)) && ok
  ok := (← randomTests [("a", .uint16), ("b", .uint16)] 500 23 [] (domain := ends)) && ok
  ok := (← randomTests [("a", .uint32), ("b", .uint32)] 500 24 [] (domain := ends)) && ok
  ok := (← randomTests [("a", .uint64), ("b", .uint64)] 500 25 [] (domain := ends)) && ok
  let p : Expr Payments .timestamp := col "payment"
  let i : Expr Payments .timestamp := col "issue"
  let day (n : Int) : Timestamp := ⟨Int64.ofInt (n * 86400000000)⟩
  ok := (← randomTests Payments 500 7 [totalDays p i <=. 1, totalDays p i >. 1, totalDays p i ==. 0, totalDays i p <. -1, .isNull (totalDays p i),
    totalDays p i >=. -106751991, totalDays i p <. 106751991] (domain := fun t => match t with
      | .timestamp => none :: [day (-2), day (-1), day 0, day 1, day 2, day 3, ⟨-1⟩, ⟨1⟩, ⟨Int64.maxValue⟩, ⟨Int64.minValue⟩, day 106751991].map some
      | t => domain t)) && ok
  let a : Expr [("a", .int64), ("b", .int64)] .int64 := col "a"
  let b : Expr [("a", .int64), ("b", .int64)] .int64 := col "b"
  ok := (← randomTests _ 500 4 [a * b >. 1, a * a ==. 4, a + b * b <. 2, b * a !=. 0]) && ok
  return if ok then 0 else 1
