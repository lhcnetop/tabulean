import Tabulean
open Tabulean

/-! Benchmark NY taxi: mesmas consultas de `../bench/ref_bench.py` (polars/pyarrow/duckdb/pandas).

Uso: `taxi-bench <threads> <arquivo.parquet> [reps]`.
`threads = 1`: leitura sem tarefas e kernels com `T = 1`; `threads > 1`: leitura paralela e `T = threads`.
Saída: uma linha JSON por consulta, `{engine, threads, query, ms, check}` (melhor de `reps`).

Consultas (ver bench/README.md). `Q0s` lê só as 7 colunas usadas por Q1–Q6, porque o leitor
ainda não decodifica todas as 19 colunas do arquivo (string/timestamp chegam com a frente de disco). -/

abbrev S : Schema :=
  [("VendorID", .int64), ("passenger_count", .float64), ("trip_distance", .float64),
   ("PULocationID", .int64), ("fare_amount", .float64), ("tip_amount", .float64),
   ("total_amount", .float64)]

/-- Schema completo (19 colunas) do yellow taxi 2023-01 (e do arquivo Q1 normalizado). -/
abbrev Full : Schema :=
  [("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("tpep_dropoff_datetime", .timestamp),
   ("passenger_count", .float64), ("trip_distance", .float64), ("RatecodeID", .float64),
   ("store_and_fwd_flag", .utf8), ("PULocationID", .int64), ("DOLocationID", .int64),
   ("payment_type", .int64), ("fare_amount", .float64), ("extra", .float64), ("mta_tax", .float64),
   ("tip_amount", .float64), ("tolls_amount", .float64), ("improvement_surcharge", .float64),
   ("total_amount", .float64), ("congestion_surcharge", .float64), ("airport_fee", .float64)]

/-- Mede `f ()` (melhor de `reps`). `f` é uma closure opaca para impedir que o compilador
tire o cálculo de dentro da região cronometrada. -/
@[noinline, nospecialize] def bench {α : Type} (reps : Nat) (f : Nat → α) (use : α → Nat) : IO (Float × α) := do
  let mut best : Nat := 1000000000000000
  let a ← IO.monoNanosNow
  let mut out := f 0
  if use out == 123456789 then IO.println ""
  let b ← IO.monoNanosNow
  best := b - a
  for k in [1:reps] do
    let a ← IO.monoNanosNow
    let r := f k
    if use r == 123456789 then IO.println ""   -- força a avaliação
    let b ← IO.monoNanosNow
    best := min best (b - a)
    out := r
  return (best.toFloat / 1e6, out)

def jf (x : Float) : String := if x.isNaN then "null" else toString x
def jo (x : Option Float) : String := match x with | some v => jf v | none => "null"
def jl (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def emit (T : Nat) (q : String) (ms : Float) (check : String) : IO Unit :=
  IO.println s!"\{\"engine\": \"lean\", \"threads\": {T}, \"query\": \"{q}\", \"ms\": {ms}, \"check\": {check}}"

def rdU32 (b : ByteArray) (j : Nat) : Nat :=
  (b.get! (4*j)).toNat ||| ((b.get! (4*j+1)).toNat <<< 8) ||| ((b.get! (4*j+2)).toNat <<< 16) |||
    ((b.get! (4*j+3)).toNat <<< 24)

def colList {t : DType} {n : Nat} (c : Column t n) : List (Option t.Val) := List.ofFn c.get

def main (args : List String) : IO UInt32 := do
  let T := (args.getD 0 "1").toNat!
  let path := args.getD 1 "../bench/data/taxi_2023_01_snappy.parquet"
  let reps := (args.getD 2 "5").toNat!
  let par := T > 1
  let bs ← IO.FS.readBinFile path
  -- Q0: leitura das 19 colunas, em pedaços (um DataFrame por row group, como o Table do pyarrow)
  let rowsOf (r : Except String (Array (DataFrame Full))) : Nat := match r with
    | .ok ds => ds.foldl (· + ·.nrows) 0 | .error _ => 0
  let (ms, r0) ← bench reps (fun _ => Parquet.readChunksBytes Full bs (parallel := par)) rowsOf
  if let .error e := r0 then throw (IO.userError e)
  emit T "Q0" ms s!"{rowsOf r0}"
  -- Q0s: leitura das colunas usadas, em pedaços
  let (ms, r) ← bench reps (fun _ => Parquet.readChunksBytes S bs (parallel := par))
    (fun r => match r with | .ok ds => ds.foldl (· + ·.nrows) 0 | .error _ => 0)
  if let .error e := r then throw (IO.userError e)
  -- Q1–Q6 rodam sobre a tabela contígua (leitura fora da medição)
  let df ← match Parquet.readBytes S bs (parallel := par) with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  emit T "Q0s" ms s!"{df.nrows}"
  -- Q1: group by VendorID: count
  let (ms, g) ← bench reps (fun _ => do
      let g ← df.groupLen "VendorID" T   -- agregação parcial por bloco
      let ks := g.keys (df.col "VendorID")
      let ns := g.size
      pure ((colList ks).zip (colList ns)))
    (fun o => o.map (·.length) |>.getD 0)
  let rows := (g.getD []).map (fun (k, n) => (k.getD 0, n.getD 0))
  let rows := rows.mergeSort (fun a b => a.1 ≤ b.1)
  emit T "Q1" ms (jl (rows.map fun (k, n) => s!"[{k}, {n}]"))
  -- Q2: group by passenger_count: mean(total_amount)
  let (ms, g) ← bench reps (fun _ => do
      let g ← df.groupAgg "passenger_count" (df.col "total_amount") T
      pure ((colList (g.keys (df.col "passenger_count"))).zip (colList g.mean)))
    (fun o => o.map (·.length) |>.getD 0)
  let rows := (g.getD []).mergeSort (fun a b => match a.1, b.1 with
    | some x, some y => x ≤ y | some _, none => true | none, _ => false)
  emit T "Q2" ms (jl (rows.map fun (k, m) => s!"[{jo k}, {jo m}]"))
  -- Q3: filtro trip_distance > 5 ∧ fare_amount > 0: count, sum(tip_amount)
  -- kernel fundido: filtro e agregado numa passada, sem materializar as linhas filtradas
  let (ms, r3) ← bench reps (fun _ =>
      let td := df.col "trip_distance"
      let fa := df.col "fare_amount"
      let tp := df.col "tip_amount"
      cntSumWhere (fun i => td.validAt i && fa.validAt i &&
          DType.load .float64 td.data i > 5 && DType.load .float64 fa.data i > 0)
        (fun i => if tp.validAt i then DType.load .float64 tp.data i else 0) T)
    (fun p => p.cnt)
  emit T "Q3" ms s!"[{r3.cnt}, {jf r3.sum}]"
  -- Q4: group by PULocationID: sum(total_amount), count; top 10 pela soma
  let (ms, top) ← bench reps (fun _ => Id.run do
      let some g := df.groupAgg "PULocationID" (df.col "total_amount") T | return []
      let ks := colList (g.keys (df.col "PULocationID"))
      let ss := colList g.sum
      let ns := colList g.size
      let rows := (ks.zip (ss.zip ns)).map fun (k, s, n) => (k.getD 0, s.getD 0, n.getD 0)
      return (rows.mergeSort (fun a b => a.2.1 ≥ b.2.1)).take 10)
    (·.length)
  emit T "Q4" ms (jl (top.map fun (k, s, n) => s!"[{k}, {jf s}, {n}]"))
  -- Q5: ordena por total_amount desc (nulos no fim): soma dos 1000 primeiros
  -- `topK` da API: os 1000 maiores sem ordenar a coluna (nulos ficariam no fim e somam 0)
  let (ms, s5) ← bench reps (fun _ =>
      let r := (df.selectCols ["total_amount"]).topK 1000 [DataFrame.key (col "total_amount")] T
      r.col "total_amount" |>.sumF64)
    (fun s => s.toUInt64.toNat)
  emit T "Q5" ms (jf s5)
  -- Q6: mean(tip_amount / fare_amount) onde fare_amount > 0
  -- fundido: média de tip/fare nas linhas com fare > 0 e tip não nulo
  let (ms, m6) ← bench reps (fun _ =>
      let fa := df.col "fare_amount"
      let tp := df.col "tip_amount"
      let r := cntSumWhere (fun i => fa.validAt i && tp.validAt i && DType.load .float64 fa.data i > 0)
        (fun i => DType.load .float64 tp.data i / DType.load .float64 fa.data i) T
      if r.cnt == 0 then none else some (r.sum / r.cnt.toFloat))
    (fun o => if o.isSome then 1 else 0)
  emit T "Q6" ms (jo m6)
  return 0
