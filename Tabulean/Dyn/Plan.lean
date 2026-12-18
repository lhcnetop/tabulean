import Tabulean.Dyn.Expr
import Tabulean.Api.Concat

/-! # Planos que chegam em JSON

Um plano é uma lista de passos; cada um usa os resultados de passos anteriores, pelo número:

```json
[{"op": "scan", "source": 0},
 {"op": "filter", "input": 0, "predicate": [">", ["col", "fare"], ["lit", "int", "10"]]},
 {"op": "group_by", "input": 1, "keys": ["zone"], "aggs": [["total", ["sum", ["col", "fare"]]]]}]
```

`unary` e `binary` conferem um passo contra os schemas e devolvem o schema do resultado e a função que o calcula. `check`
usa só o schema; `run` aplica a função. Assim a conferência, feita antes de ler dados, e a execução não podem divergir.

`needed` acha as colunas que cada passo precisa, para ler só essas do arquivo. Isso é testado, não provado. -/

set_option linter.unusedVariables false

namespace Tabulean.Dyn

/-- Um verbo de uma tabela, já com os tipos conferidos. Ele pode falhar ao rodar: um decimal que passa de 38 dígitos (`overflows`). -/
abbrev Unary (σ : Schema) := (ρ : Schema) × (DataFrame σ → Res (DataFrame ρ))

/-! ## Estouro dos decimais

Em Lean, uma conta de decimais que passa de 38 dígitos dá nulo (`Api/DecimalOps.lean`). O polars dá erro, e o pacote Python também:
`overflows` acha, numa expressão, as contas e os `cast` estritos com decimais, e diz em que linhas o resultado é nulo sem que os
valores de entrada sejam. Antes de devolver o resultado, o verbo confere que não há linha assim. -/

/-- "A linha tem valor": `some none` se sempre tem (um número literal), `none` se nunca tem (o nulo literal). -/
def present? {σ : Schema} : Term σ → Option (Option (Expr σ .bool))
  | .typed e => some (some e.isNotNull)
  | .int _ | .float _ => some none
  | .null => none

def allOf {σ : Schema} (r : Expr σ .bool) : List (Option (Expr σ .bool)) → Expr σ .bool
  | [] => r
  | none :: xs => allOf r xs
  | some x :: xs => .and x (allOf r xs)

/-- As linhas em que uma conta ou um `cast` estrito com decimais deu nulo sem que a entrada fosse nula. `true` marca os `cast`. -/
partial def overflows (σ : Schema) (j : Json) : List (Bool × Expr σ .bool) :=
  match j with
  | .arr xs =>
    let head := xs[0]?.getD .null
    let inner := (if head matches .str _ then xs.toList.drop 1 else xs.toList).flatMap (overflows σ)
    let arg (i : Nat) : Json := xs[i]?.getD .null
    let here : List (Bool × Expr σ .bool) := match head with
      | .str "+" | .str "-" | .str "*" => match compile σ j, compile σ (arg 1), compile σ (arg 2) with
        | .ok (.typed (t := t) r), .ok a, .ok b =>
          if isDecType t then match present? a, present? b with
            | some pa, some pb => [(false, allOf r.isNull [pa, pb])]
            | _, _ => []
          else []
        | _, _, _ => []
      | .str "cast" => if arg 3 matches .bool true then match compile σ j, compile σ (arg 1) with
          | .ok (.typed (t := u) r), .ok a =>
            if isDecType u || (a matches .typed (t := .decimal ..) _) || (a matches .typed (t := .decimal128 ..) _) then
              match present? a with
              | some pa => [(true, allOf r.isNull [pa])]
              | none => []
            else []
          | _, _ => []
        else []
      | _ => []
    here ++ inner
  | _ => []

def anyRow {σ : Schema} (df : DataFrame σ) : List (Expr σ .bool) → Bool
  | [] => false
  | g :: rest => (df.filterE (rest.foldl .or g)).nrows ≠ 0

/-- Erro se alguma linha de `df` satisfaz alguma das condições: primeiro as contas, depois os `cast`. -/
def failIfAny {σ : Schema} (df : DataFrame σ) (gs : List (Bool × Expr σ .bool)) : Res Unit :=
  if anyRow df (gs.filterMap fun (c, g) => if c then none else some g) then
    fail "compute_error" "decimal overflow: the result has more than 38 digits; cast to float64 first, or to a decimal with a smaller scale"
  else if anyRow df (gs.filterMap fun (c, g) => if c then some g else none) then
    fail "cast_error" "strict cast failed: a value does not fit in the decimal or integer type, or is NaN or infinite; use strict=False to get null"
  else .ok ()

/-- As expressões de uma lista de pares. -/
def overflowsIn (σ : Schema) (es : List (String × Json)) : List (Bool × Expr σ .bool) := es.flatMap fun e => overflows σ e.2

/-- As somas de decimais entre as agregações: o resultado nulo é estouro. As colunas são as de `aggName`, em `κ`. -/
def sumOverflows (σ κ : Schema) (inner : List (String × Json)) : List (Bool × Expr κ .bool) :=
  inner.filterMap fun (nm, j) => match j with
    | .arr #[.str "sum", e] => match compile σ e with
      | .ok (.typed (t := t) _) => if isDecType t then
          match compile κ (.arr #[.str "is_null", .arr #[.str "col", .str nm]]) with
          | .ok (.typed (t := .bool) g) => some (false, g)
          | _ => none
        else none
      | _ => none
    | _ => none

def field (op : String) (j : Json) (k : String) : Res Json :=
  match j.get? k with
  | some v => .ok v
  | none => fail "invalid_request" s!"{op}: missing field {k.quote}"

def fieldOr (j : Json) (k : String) (d : Json) : Json := (j.get? k).getD d

def strings (op : String) (j : Json) : Res (List String) := do (← arrArg op j).toList.mapM (strArg op)

/-- Só os campos conhecidos: um campo a mais seria uma opção ignorada. -/
def fields (op : String) (j : Json) (known : List String) : Res Unit :=
  match j with
  | .obj kvs => match kvs.find? fun (k, _) => k != "op" && !known.contains k with
    | some (k, _) => fail "invalid_request" s!"{op}: unknown field {k.quote}"
    | none => .ok ()
  | _ => badArg op "an object" j

/-- `select` e `agg`: as agregações são calculadas primeiro, e as contas entre elas depois. `keys` são as colunas que
podem aparecer fora de uma agregação. -/
def splitAggs (what : String) (keys : List String) (es : List (String × Json)) : Res (List (String × Json) × List (String × Json)) := do
  let (outer, acc) := es.foldl (fun (out, acc) (nm, j) => let (j, acc) := extract j acc; ((nm, j) :: out, acc)) ([], #[])
  let inner := acc.toList.map (·.1)
  for (nm, j) in outer do
    if let some c := (cited j).find? fun c => !inner.contains c && !keys.contains c then
      fail "not_aggregated" s!"{what}: column {c.quote} is used outside an aggregation in {nm.quote}; use for example .sum(), .first() or .len()"
  .ok (outer.reverse, acc.toList)

def groupBy (σ : Schema) (ks : List String) (es : List (String × Json)) : Res (Unary σ) := do
  if ks.isEmpty then fail "invalid_argument" "group_by needs at least one key column"
  let ⟨κ, P⟩ ← project σ ks
  let _ ← distinct (κ ++ es.map fun e => (e.1, .bool))
  let (outer, inner) ← splitAggs "agg" ks es
  let ⟨α, as⟩ ← aggs σ inner
  let A := append κ α
  let ⟨ρ, sel⟩ ← exprs (κ ++ α) ((ks.map fun k => (k, .arr #[.str "col", .str k])) ++ outer)
  let pre := overflowsIn σ inner
  let post := sumOverflows σ (κ ++ α) inner
  let after := overflowsIn (κ ++ α) outer
  .ok ⟨ρ, fun df => do
    failIfAny df pre
    let g := (df.groupBy ks).agg as
    failIfAny g post
    failIfAny g after
    .ok (g.select sel)⟩

def selectOp (σ : Schema) (es : List (String × Json)) : Res (Unary σ) := do
  let _ ← distinct (es.map fun e => (e.1, .bool))
  if es.any fun e => !(extract e.2 #[]).2.isEmpty then
    let (outer, inner) ← splitAggs "select" [] es
    let ⟨α, as⟩ ← aggs σ inner
    let ⟨ρ, sel⟩ ← exprs α outer
    let pre := overflowsIn σ inner
    let post := sumOverflows σ α inner
    let after := overflowsIn α outer
    .ok ⟨ρ, fun df => do
      failIfAny df pre
      let g := df.agg as
      failIfAny g post
      failIfAny g after
      .ok (g.select sel)⟩
  else
    if es.all fun e => (cited e.2).isEmpty then
      fail "unsupported" "select needs at least one column or aggregation"
    let gs := overflowsIn σ es
    let ⟨ρ, sel⟩ ← exprs σ es
    .ok ⟨ρ, fun df => do failIfAny df gs; .ok (df.select sel)⟩

/-- `unique(subset)`: a primeira linha de cada valor das colunas `ks`, na ordem em que aparecem. -/
def uniqueOn (σ : Schema) (ks : List String) : Res (Unary σ) := do
  if ks.isEmpty then fail "invalid_argument" "unique: subset is empty"
  let ks := ks.eraseDups
  let ⟨κ, P⟩ ← project σ ks
  let rest := (σ.map Prod.fst).filter fun c => !ks.contains c
  let ⟨α, as⟩ ← aggs σ (rest.map fun c => (c, .arr #[.str "first", .arr #[.str "col", .str c]]))
  let A := append κ α
  let ⟨ρ, Q⟩ ← project (κ ++ α) (σ.map Prod.fst)
  .ok ⟨ρ, fun df => .ok (((df.groupBy ks).agg as).selectCols (σ.map Prod.fst))⟩

def sortKey (σ : Schema) (j : Json) : Res (DataFrame.SortKey σ) := do
  fields "sort" j ["expr", "descending", "nulls_last"]
  let ⟨t, e⟩ ← (← compile σ (← field "sort" j "expr")).typed'
  let _ := ord t
  .ok { e, descending := ← boolArg "sort" (fieldOr j "descending" (.bool false)), nullsLast := ← boolArg "sort" (fieldOr j "nulls_last" (.bool false)) }

/-- Os passos de uma tabela. -/
def unary (σ : Schema) (op : String) (j : Json) : Res (Unary σ) := do
  let get (k : String) : Res Json := field op j k
  match op with
  | "filter" =>
    fields op j ["input", "predicate"]
    let gs := overflows σ (← get "predicate")
    let p ← compile σ (← get "predicate")
    if let .typed (t := t) _ := p then
      if t ≠ .bool then mismatch s!"filter needs a boolean expression, got {typeName t}"
    let e ← p.to .bool
    .ok ⟨σ, fun df => do failIfAny df gs; .ok (df.filterE e)⟩
  | "select" => fields op j ["input", "exprs"]; selectOp σ (← named op (← get "exprs"))
  | "with_columns" =>
    fields op j ["input", "exprs"]
    let es ← named op (← get "exprs")
    let _ ← distinct (es.map fun e => (e.1, .bool))
    let gs := overflowsIn σ es
    let ⟨τ, es⟩ ← exprs σ es
    let ⟨ρ, U⟩ := upsert σ τ
    .ok ⟨ρ, fun df => do failIfAny df gs; .ok (df.withColumns es)⟩
  | "sort" =>
    fields op j ["input", "by"]
    let by_ ← arrArg op (← get "by")
    let gs := by_.toList.flatMap fun k => overflows σ (fieldOr k "expr" .null)
    let ks ← by_.toList.mapM (sortKey σ)
    if ks.isEmpty then fail "invalid_argument" "sort needs at least one key"
    .ok ⟨σ, fun df => do failIfAny df gs; .ok (df.sort ks)⟩
  | "slice" =>
    fields op j ["input", "offset", "length"]
    let o ← natArg op (← get "offset")
    let n ← optArg (natArg op) (← get "length")
    .ok ⟨σ, fun df => .ok (df.slice o (n.getD df.nrows))⟩
  | "tail" => fields op j ["input", "n"]; let n ← natArg op (← get "n"); .ok ⟨σ, fun df => .ok (df.tail n)⟩
  | "group_by" => fields op j ["input", "keys", "aggs"]; groupBy σ (← strings op (← get "keys")) (← named op (← get "aggs"))
  | "unique" =>
    fields op j ["input", "subset"]
    match ← optArg (strings op) (← get "subset") with
    | none => .ok ⟨σ, fun df => .ok df.unique⟩
    | some ks => uniqueOn σ ks
  | "drop_nulls" =>
    fields op j ["input", "subset"]
    match ← optArg (strings op) (← get "subset") with
    | none => .ok ⟨σ, fun df => .ok df.dropNulls⟩
    | some ks => let ⟨κ, P⟩ ← project σ ks; .ok ⟨σ, fun df => .ok (df.dropNullsIn ks)⟩
  | "drop" =>
    fields op j ["input", "columns"]
    let ks ← strings op (← get "columns")
    let ⟨ρ, D⟩ ← dropCols σ ks.eraseDups
    .ok ⟨ρ, fun df => .ok (df.dropMany ks.eraseDups)⟩
  | "rename" =>
    fields op j ["input", "mapping"]
    let m ← (← arrArg op (← get "mapping")).toList.mapM fun p => do
      match ← strings op p with
      | [a, b] => let _ ← find σ a; pure (a, b)
      | _ => fail "invalid_request" "rename: expected pairs of names"
    let f := fun c => (m.lookup c).getD c
    let _ ← distinct (renamed f σ)
    .ok ⟨_, fun df => .ok (rename df f)⟩
  | "with_row_index" =>
    fields op j ["input", "name", "offset"]
    let nm ← strArg op (← get "name")
    let o ← natArg op (← get "offset")
    let ⟨h⟩ ← distinct ((nm, .int64) :: σ)
    .ok ⟨_, fun df => .ok (df.withRowIndex nm o h)⟩
  | _ => fail "unknown_operator" s!"unknown operation: {op}"

/-- O passo `join`. -/
def binary (σ τ : Schema) (j : Json) : Res (Binary σ τ) := do
  let op := "join"
  fields op j ["left", "right", "how", "left_on", "right_on", "suffix", "nulls_equal", "coalesce"]
  join σ τ (← strArg op (← field op j "how")) (← strings op (← field op j "left_on")) (← strings op (← field op j "right_on"))
    (← strArg op (fieldOr j "suffix" (.str "_right"))) (← boolArg op (fieldOr j "nulls_equal" (.bool false)))
    (← optArg (boolArg op) (fieldOr j "coalesce" .null))

/-- Os schemas de `concat` têm de ser iguais. A mensagem mostra a primeira diferença. -/
def sameSchema (σ τ : Schema) (k : Nat) : Res (PLift (τ = σ)) :=
  if h : τ = σ then .ok ⟨h⟩
  else if τ.map Prod.fst ≠ σ.map Prod.fst then
    fail "schema_mismatch" s!"concat: dataframe {k} has columns {names τ}, expected {names σ}"
  else match (σ.zip τ).find? fun p => p.1.2 ≠ p.2.2 with
    | some ((c, t), (_, u)) => fail "schema_mismatch" s!"concat: column {c.quote} is {typeName u} in dataframe {k}, expected {typeName t}"
    | none => fail "schema_mismatch" s!"concat: dataframe {k} has a different schema"

/-! ## O plano -/

inductive Kind where
  | scan (source : Nat)
  | unary (op : String) (input : Nat)
  | join (left right : Nat)
  | concat (inputs : List Nat)

structure Step where
  kind : Kind
  j : Json

def Kind.inputs : Kind → List Nat
  | .scan _ => [] | .unary _ i => [i] | .join l r => [l, r] | .concat is => is

/-- Confere a forma do plano: cada passo só usa passos anteriores. -/
def parseSteps (sources : Nat) (j : Json) : Res (Array Step) := do
  let xs ← arrArg "plan" j
  if xs.isEmpty then fail "invalid_request" "plan: no steps"
  let mut out : Array Step := #[]
  for s in xs do
    let op ← strArg "plan" (← field "plan" s "op")
    let kind ← match op with
      | "scan" => do fields op s ["source"]; pure (Kind.scan (← natArg op (← field op s "source")))
      | "join" => do pure (Kind.join (← natArg op (← field op s "left")) (← natArg op (← field op s "right")))
      | "concat" => do
        fields op s ["inputs"]
        pure (Kind.concat (← (← arrArg op (← field op s "inputs")).toList.mapM (natArg op)))
      | _ => do pure (Kind.unary op (← natArg op (← field op s "input")))
    if let .scan k := kind then
      if k ≥ sources then fail "invalid_request" s!"plan: source {k} does not exist"
    if let .concat [] := kind then fail "invalid_argument" "concat needs at least one dataframe"
    if let some i := kind.inputs.find? (· ≥ out.size) then fail "invalid_request" s!"plan: step {out.size} uses step {i}, which is not before it"
    out := out.push ⟨kind, s⟩
  .ok out

/-- O schema de cada passo, sem dados. -/
def check (sources : Array Schema) (steps : Array Step) : Res (Array Schema) := do
  let mut out : Array Schema := #[]
  for s in steps do
    let at' (i : Nat) : Schema := out.getD i []
    let ρ ← match s.kind with
      | .scan k => do let σ := sources.getD k []; let _ ← distinct σ; pure σ
      | .unary op i => do pure (← unary (at' i) op s.j).1
      | .join l r => do pure (← binary (at' l) (at' r) s.j).1
      | .concat is => do
        let σ := at' (is.headD 0)
        for (i, k) in is.zipIdx do let _ ← sameSchema σ (at' i) k
        pure σ
    out := out.push ρ
  .ok out

/-! ## Que colunas ler -/

/-- As colunas pedidas a um passo; `none` são todas. -/
abbrev Need := Option (List String)

def bothNeed : Need → Need → Need
  | some a, some b => some (a ++ b.filter fun c => !a.contains c)
  | _, _ => none

def Need.has : Need → String → Bool
  | none, _ => true
  | some cs, c => cs.contains c

/-- O que cada passo pede aos anteriores, dado o que pedem dele. Na dúvida, pede tudo. -/
def needsOf (schemas : Array Schema) (s : Step) (need : Need) : List (Nat × Need) :=
  let j := s.j
  let list (k : String) : List String := match strings "" (fieldOr j k (.arr #[])) with | .ok xs => xs | .error _ => []
  let pairs (k : String) : List (String × Json) := match named "" (fieldOr j k (.arr #[])) with | .ok xs => xs | .error _ => []
  let uses (es : List (String × Json)) : List String := es.foldl (fun acc e => cited e.2 acc) []
  match s.kind with
  | .scan _ => []
  | .unary op i =>
    let n : Need := match op with
      | "filter" => bothNeed need (some (cited (fieldOr j "predicate" .null)))
      | "select" => some (uses (pairs "exprs"))
      | "with_columns" =>
        let es := pairs "exprs"
        bothNeed (need.map fun cs => cs.filter fun c => !es.any (·.1 == c)) (some (uses es))
      | "sort" => bothNeed need (some (cited (.arr (((j.get? "by").bind Json.arr?).getD #[] |>.map fun k => fieldOr k "expr" .null))))
      | "slice" | "tail" => need
      | "group_by" => some (list "keys" ++ uses (pairs "aggs"))
      | "drop_nulls" => if (fieldOr j "subset" .null) matches Json.null then none else bothNeed need (some (list "subset"))
      | "unique" => if (fieldOr j "subset" .null) matches Json.null then none else bothNeed need (some (list "subset"))
      | "drop" => need.map fun cs => cs ++ list "columns"
      | "rename" =>
        let m := (((j.get? "mapping").bind Json.arr?).getD #[]).toList.filterMap fun p =>
          match strings "" p with | .ok [a, b] => some (a, b) | _ => none
        need.map fun cs => (m.map Prod.fst) ++ cs.filterMap fun c => if m.any (·.2 == c) then none else some c
      | "with_row_index" => need.map fun cs => cs.filter (· != ((fieldOr j "name" .null).str?.getD ""))
      | _ => none
    [(i, n)]
  | .join l r =>
    let σ := (schemas.getD l []).map Prod.fst
    let τ := (schemas.getD r []).map Prod.fst
    match need with
    | none => [(l, none), (r, none)]
    | some cs =>
      -- uma coluna que existe dos dois lados fica nos dois, porque decide os sufixos
      let both := σ.filter τ.contains
      [(l, some (list "left_on" ++ σ.filter fun c => cs.contains c || both.contains c)),
       (r, some (list "right_on" ++ τ.filter fun c => cs.contains c || both.contains c))]
  | .concat is => is.map fun i => (i, none)

/-- As colunas pedidas a cada passo. `outputs` são os passos gravados inteiros. -/
def needed (schemas : Array Schema) (steps : Array Step) (outputs : List Nat) : Array Need :=
  (List.range steps.size).foldr (fun i acc =>
    match steps[i]? with
    | none => acc
    | some s => (needsOf schemas s (acc.getD i none)).foldl (fun acc (k, n) => acc.modify k (bothNeed · n)) acc)
    ((Array.range steps.size).map fun i => if outputs.contains i then none else some [])

/-! ## Execução -/

/-- Um passo, dados os resultados dos anteriores. -/
def exec (load : Nat → Need → IO (Res Frame)) (s : Step) (need : Need) (get : Nat → Frame) : IO (Res Frame) := do
  match s.kind with
  | .scan k => load k need
  | .unary op i =>
    let ⟨σ, df⟩ := get i
    return do let ⟨ρ, f⟩ ← unary σ op s.j; .ok ⟨ρ, ← f df⟩
  | .join l r =>
    let ⟨σ, a⟩ := get l
    let ⟨τ, b⟩ := get r
    return do let ⟨ρ, f⟩ ← binary σ τ s.j; .ok ⟨ρ, f a b⟩
  | .concat is =>
    let ⟨σ, _⟩ := get (is.headD 0)
    return do
      let dfs ← is.zipIdx.mapM fun (i, k) => do
        let ⟨τ, df⟩ := get i
        let ⟨h⟩ ← sameSchema σ τ k
        .ok (h ▸ df : DataFrame σ)
      .ok ⟨σ, DataFrame.concat dfs⟩

def emptyFrame : Frame := ⟨[], { nrows := 0, cols := .nil, small := by frame_small }⟩

/-- Roda os passos e entrega a `emit` os de `outputs`. Um resultado é solto depois do último uso. -/
def run (load : Nat → Need → IO (Res Frame)) (emit : Nat → Frame → IO (Res Unit)) (schemas : Array Schema) (steps : Array Step)
    (outputs : List Nat) : IO (Res Unit) := do
  let needs := needed schemas steps outputs
  let mut left := steps.foldl (fun (acc : Array Nat) s => s.kind.inputs.foldl (fun acc i => acc.modify i (· + 1)) acc)
    (Array.replicate steps.size 0)
  let mut done : Array Frame := #[]
  for i in List.range steps.size, s in steps do
    -- um passo que ninguém usa não roda
    if left.getD i 0 == 0 && !outputs.contains i then
      done := done.push emptyFrame
      continue
    let r ← exec load s (needs.getD i none) fun k => done.getD k emptyFrame
    for k in s.kind.inputs do
      left := left.modify k (· - 1)
      if left.getD k 0 == 0 then done := done.set! k emptyFrame
    match r with
    | .error e => return .error e
    | .ok f =>
      if outputs.contains i then
        if let .error e ← emit i f then return .error e
      done := done.push (if left.getD i 0 == 0 then emptyFrame else f)
  return .ok ()

end Tabulean.Dyn
