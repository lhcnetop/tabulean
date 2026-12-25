import Tabulean.Dyn.Plan
import Tabulean.Dyn.Wire
import Tabulean.Guarantees.Regions

/-! # Casos esquecidos, com as condições em JSON

```json
{"schema": [["amount", "int64"]],
 "assumptions": [["is_not_null", ["col", "amount"]]],
 "cases": [["refund", ["<", ["col", "amount"], ["lit", "int", "0"]]]]}
```

As condições passam por `predicate`, a mesma função do passo `filter`: a `Expr` analisada é a que roda (`unary_filter`). A resposta é a de
`Guarantees.answer`, com os teoremas `answer_*`; aqui ela só é escrita em JSON. -/

namespace Tabulean.Dyn

open Guarantees

/-- **O que se analisa é o que roda.** O passo `filter` com a condição `j` é o `filterE` da mesma `Expr` que `predicate` dá aos casos e às
hipóteses. -/
theorem unary_filter {σ : Schema} {j : Json} {e : Expr σ .bool} (h : predicate "filter" σ j = .ok e) (i : Json) :
    unary σ "filter" (.obj [("op", .str "filter"), ("input", i), ("predicate", j)]) = .ok ⟨σ, fun df => df.filterE e⟩ := by
  simp only [unary, fields, field, Json.get?, List.find?, List.lookup]
  simp [h, bind, Except.bind]

namespace Cases

structure Input (σ : Schema) where
  assumptions : List (Pred σ)
  names : List String
  cases : List (Pred σ)

/-- O erro diz de que condição veio. -/
def within {α : Type} (what : String) (r : Res α) : Res α := r.mapError fun e => { e with message := s!"{what}: {e.message}" }

def parse (σ : Schema) (j : Json) : Res (Input σ) := do
  fields "cases" j ["command", "schema", "assumptions", "cases"]
  let _ ← distinct σ
  let assumptions ← (← arrArg "assumptions" (← field "cases" j "assumptions")).toList.zipIdx.mapM fun (a, i) =>
    within s!"assumption {i + 1}" (predicate "an assumption" σ a)
  let cs ← named "cases" (← field "cases" j "cases")
  if cs.isEmpty then fail "invalid_argument" "at least one case is needed"
  if let some c := (cs.map (·.1)).find? fun c => (cs.filter (·.1 == c)).length > 1 then
    fail "invalid_argument" s!"two cases have the name {c.quote}"
  let cases ← cs.mapM fun (nm, c) => within s!"case {nm.quote}" (predicate "a case" σ c)
  .ok { assumptions, names := cs.map (·.1), cases }

def texts (l : List String) : Json := .arr (l.map Json.str).toArray

/-- O nome da resposta. `possibly missing`: nada foi provado, nem achado. -/
def verdict {σ : Schema} : Answer σ → String
  | .contradictory _ => "contradictory assumptions"
  | .cases gaps all _ =>
    if gaps.any (·.example_.isSome) then "missing" else if gaps.isEmpty && all then "complete" else "possibly missing"

/-- **`complete` só é dito com prova.** -/
theorem verdict_complete {σ : Schema} {as cs : List (Pred σ)} (h : verdict (answer as cs) = "complete") (r : Row σ) (m : Meets as r) :
    Covered cs r := by
  generalize ha : answer as cs = a at h
  unfold verdict at h
  split at h
  · simp at h
  · next gaps all dead =>
    split at h
    · simp at h
    · split at h
      · next k =>
        rw [Bool.and_eq_true, List.isEmpty_iff] at k
        obtain ⟨rfl, rfl⟩ := k
        exact answer_complete ha r m
      · simp at h

/-- A resposta em JSON, e os buffers das linhas de exemplo: uma tabela de uma linha para cada lacuna que tem exemplo, na ordem delas. -/
def toJson {σ : Schema} (x : Input σ) (a : Answer σ) : List (String × Json) × Array ByteArray :=
  let head := [("answer", .str (verdict a)), ("text", .str (a.text x.names))]
  match a with
  | .contradictory why => (head ++ [("contradiction", texts (reasons why))], #[])
  | .cases gaps all dead =>
    let (gs, bufs) := gaps.foldl (init := ((#[] : Array Json), (#[] : Array ByteArray))) fun (gs, bufs) g =>
      let base := [("region", .str g.text), ("whole", .bool g.whole)]
      match g.example_ with
      | none => (gs.push (.obj base), bufs)
      | some r =>
        let (cols, bs) := Wire.send ⟨σ, DataFrame.ofRows σ [r]⟩
        (gs.push (.obj (base ++ [("example", .obj [("rows", .int 1), ("columns", cols), ("buffers", .int bs.size)])])), bufs ++ bs)
    let name (i : Nat) : String := (x.names[i]?).getD ""
    let dead := dead.map fun u => Json.obj [("case", .str (name u.position)), ("because", texts (reasons u.because)), ("earlier", texts (u.earlier.map name))]
    (head ++ [("gaps", .arr gs), ("all", .bool all), ("unreachable", .arr dead.toArray)], bufs)

def check (σ : Schema) (j : Json) : Res (List (String × Json) × Array ByteArray) := do
  let x ← parse σ j
  .ok (toJson x (answer x.assumptions x.cases))

end Tabulean.Dyn.Cases
