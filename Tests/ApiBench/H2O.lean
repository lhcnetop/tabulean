import Tests.ApiBench.Comum
open Tabulean DataFrame

/-! As consultas do H2O db-benchmark, sobre os arquivos de `scripts/gen_h2o.py`:
`api-bench h2o PASTA 1e7 [reps]`. As de `join` e a q8 só têm o modo `eager`: o plano não tem `join` nem janela. -/

namespace H2O

abbrev G1 : Schema :=
  [("id1", .utf8), ("id2", .utf8), ("id3", .utf8), ("id4", .int32), ("id5", .int32), ("id6", .int32),
   ("v1", .int32), ("v2", .int32), ("v3", .float64)]

abbrev Esq : Schema :=
  [("id1", .int32), ("id2", .int32), ("id3", .int32), ("id4", .utf8), ("id5", .utf8), ("id6", .utf8), ("v1", .float64)]
abbrev Pequena : Schema := [("id1", .int32), ("id4", .utf8), ("v2", .float64)]
abbrev Media : Schema := [("id1", .int32), ("id2", .int32), ("id4", .utf8), ("id5", .utf8), ("v2", .float64)]
abbrev Grande : Schema :=
  [("id1", .int32), ("id2", .int32), ("id3", .int32), ("id4", .utf8), ("id5", .utf8), ("id6", .utf8), ("v2", .float64)]

/-- Os dois maiores `v3` de cada `id6`. Falta `top_k` dentro do `agg`: posto por grupo e filtro. -/
def q8 (df : DataFrame G1) :=
  (((df.selectCols ["id6", "v3"]).dropNullsIn ["v3"]).withWindows sel![r := (col "v3").rank .ordinal (descending := true) |>.over ["id6"]]
    |>.filterE (col "r" <=. 2)).selectCols ["id6", "v3"]

/-- O quadrado da correlação de `v1` e `v2`, por `id2` e `id4`. Falta `corr` no `agg`: sai das somas. -/
def q9 (df : DataFrame G1) : List (String × (Nat → DataFrame [("id2", .utf8), ("id4", .int32), ("r2", .float64)])) := os_dois! df p (
  let pares := p.select sel![col "id2", col "id4",
    x := when (col "v2").isNotNull then (col "v1").cast .float64 otherwise Expr.null,
    y := when (col "v1").isNotNull then (col "v2").cast .float64 otherwise Expr.null]
  let s := (pares.groupBy ["id2", "id4"]).agg aggs![n := (col "x" * col "y").count, sx := (col "x").sum, sy := (col "y").sum,
    sxx := (col "x" * col "x").sum, syy := (col "y" * col "y").sum, sxy := (col "x" * col "y").sum]
  let t := s.select sel![col "id2", col "id4",
    cov := (col "n").cast .float64 * col "sxy" - col "sx" * col "sy",
    vx := (col "n").cast .float64 * col "sxx" - col "sx" * col "sx",
    vy := (col "n").cast .float64 * col "syy" - col "sy" * col "sy"]
  t.select sel![col "id2", col "id4", r2 := (col "cov" * col "cov") / (col "vx" * col "vy")])

def groupBys (nome : String) (df : DataFrame G1) (reps : Nat) : IO Unit := do
  medirModosDF s!"{nome}_q1" reps (os_dois! df p ((p.groupBy ["id1"]).agg aggs![v1_sum := (col "v1").sum])) (somaI32 "v1_sum")
  medirModosDF s!"{nome}_q2" reps (os_dois! df p ((p.groupBy ["id1", "id2"]).agg aggs![v1_sum := (col "v1").sum])) (somaI32 "v1_sum")
  medirModosDF s!"{nome}_q3" reps (os_dois! df p ((p.groupBy ["id3"]).agg
    aggs![v1_sum := (col "v1").sum, v3_mean := (col "v3").mean])) (somaF "v3_mean")
  medirModosDF s!"{nome}_q4" reps (os_dois! df p ((p.groupBy ["id4"]).agg
    aggs![v1_mean := (col "v1").mean, v2_mean := (col "v2").mean, v3_mean := (col "v3").mean])) (somaF "v3_mean")
  medirModosDF s!"{nome}_q5" reps (os_dois! df p ((p.groupBy ["id6"]).agg
    aggs![v1_sum := (col "v1").sum, v2_sum := (col "v2").sum, v3_sum := (col "v3").sum])) (somaF "v3_sum")
  medirModosDF s!"{nome}_q6" reps (os_dois! df p ((p.groupBy ["id4", "id5"]).agg
    aggs![v3_median := (col "v3").median, v3_std := (col "v3").std])) (somaF "v3_median")
  medirModosDF s!"{nome}_q7" reps (os_dois! df p (((p.groupBy ["id3"]).agg aggs![mx := (col "v1").max, mn := (col "v2").min]).select
    sel![col "id3", range_v1_v2 := col "mx" - col "mn"])) (somaI32 "range_v1_v2")
  medirDF s!"{nome}_q8" reps (fun _ => q8 df) (somaF "v3")
  medirModosDF s!"{nome}_q9" reps (q9 df)
    (fun d => (d.nrows, (somaF "r2" (d.select sel![r2 := (col "r2").fillNan 0.0])).2))
  medirModosDF s!"{nome}_q10" reps (os_dois! df p ((p.groupBy ["id1", "id2", "id3", "id4", "id5", "id6"]).agg
    aggs![v3 := (col "v3").sum, count := len])) (somaF "v3")

def joins (pasta n : String) (reps : Nat) : IO Unit := do
  let arq := fun (lado : String) => s!"{pasta}/J1_{n}_{lado}_0_0.parquet"
  let e := (n.drop 2).toNat!
  let x ← Parquet.read Esq (arq "NA")
  let pequena ← Parquet.read Pequena (arq s!"1e{e - 6}")
  let media ← Parquet.read Media (arq s!"1e{e - 3}")
  medirDF "join_q1" reps (fun _ => x.join pequena "id1") (somaF "v2")
  medirDF "join_q2" reps (fun _ => x.join media "id2") (somaF "v2")
  medirDF "join_q3" reps (fun _ => x.join media "id2" (how := .left)) (somaF "v2")
  medirDF "join_q4" reps (fun _ => x.join media "id5") (somaF "v2")
  if ← pedida "join_q5" then
    let grande ← Parquet.read Grande (arq n)
    medirDF "join_q5" reps (fun _ => x.join grande "id3") (somaF "v2")

/-- Lê cada tabela só se alguma consulta dela foi pedida, e a solta antes da seguinte. -/
def main (args : List String) : IO UInt32 := do
  let pasta :: n :: resto := args | IO.eprintln "uso: api-bench h2o PASTA 1e7 [reps]"; return 2
  let reps := (resto.head?.bind String.toNat?).getD 5
  let alguma := fun (nome : String) (k : Nat) => (List.range k).anyM fun i => pedida s!"{nome}_q{i + 1}"
  for (nome, arq) in [("k100", "1e2_0"), ("k10000", "1e4_0"), ("k100_nulos", "1e2_5")] do
    if ← alguma nome 10 then
      groupBys nome (← Parquet.read G1 s!"{pasta}/G1_{n}_{arq}_0.parquet") reps
  if ← alguma "join" 5 then joins pasta n reps
  return 0

end H2O
