import Tabulean
open Tabulean DataFrame

/-! Testes diferenciais da API contra o polars.

`api-tests testdata/taxi.parquet testdata/zones.parquet` imprime o resultado de cada consulta
num formato canônico (`## nome`, cabeçalho, linhas com `i:`/`f:<bits>`/`b:`/`null`);
`scripts/api_diff.py` roda as mesmas consultas no polars e compara. -/

abbrev Taxi : Schema :=
  [("VendorID", .int64), ("passenger_count", .int64), ("fare_amount", .float64),
   ("tip_amount", .float64), ("PULocationID", .int64), ("store_and_fwd", .bool)]

abbrev Zones : Schema := [("PULocationID", .int64), ("borough", .int64)]

class DumpVal (t : DType) where
  dump : t.Val → String
instance : DumpVal .int64 := ⟨fun x => s!"i:{x.toInt}"⟩
instance : DumpVal .int32 := ⟨fun x => s!"i:{x.toInt}"⟩
instance : DumpVal .float64 := ⟨fun x => s!"f:{x.toBits}"⟩
instance : DumpVal .bool := ⟨fun x => s!"b:{x}"⟩

class DumpRow (σ : Schema) where
  dump : Row σ → List String
instance : DumpRow [] := ⟨fun _ => []⟩
instance {nm : String} {t : DType} {σ : Schema} [DumpVal t] [d : DumpRow σ] : DumpRow ((nm, t) :: σ) :=
  ⟨fun r => (match r.1 with | some x => DumpVal.dump x | none => "null") :: d.dump r.2⟩

def dumpDF {σ : Schema} [DumpRow σ] (name : String) (df : DataFrame σ) : IO Unit := do
  IO.println s!"## {name}"
  IO.println ("|".intercalate df.columnNames)
  for r in df.toRows do IO.println ("|".intercalate (DumpRow.dump r))

def medir {α : Type} (label : String) (f : Unit → α) (sz : α → Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let n := sz r
  let t1 ← IO.monoNanosNow
  IO.println s!"{label}: {(t1 - t0) / 1000000} ms ({n})"

/-- Medições grosseiras das versões de referência (1M linhas). -/
def bench : IO Unit := do
  let n := 1000000
  let xs : Array (Option Int64) := Array.ofFn (n := n) fun i => some (Int64.ofNat ((i.val * 7919) % 1000003))
  let gs : Array (Option Int64) := Array.ofFn (n := n) fun i => some (Int64.ofNat (i.val % 50))
  let fs : Array (Option Float) := Array.ofFn (n := n) fun i => some (Float.ofNat ((i.val * 31) % 997) / 7.0)
  let .ok d1 := (DataFrame.empty n).withArray "k" .int64 xs | return
  let .ok d2 := d1.withArray "g" .int64 gs | return
  let .ok df := d2.withArray "x" .float64 fs | return
  -- `withArray` produz `[] ++ [...] ++ ...`; normaliza para uma lista literal:
  let df := df.as [("k", .int64), ("g", .int64), ("x", .float64)]
  medir "filterE (k % 2 == 0)" (fun _ => df.filterE ((col "k" % 2) ==. 0)) (·.nrows)
  medir "filterMask equivalente" (fun _ =>
    df.filterMask (Column.map (df.col "k") (u := .bool) (fun x => x % 2 == 0) df.small)) (·.nrows)
  medir "withColumns y := x * 2.0 + 1" (fun _ => df.withColumns sel![y := col "x" * 2.0 + 1.0]) (·.nrows)
  medir "sort [asc k]" (fun _ => df.sort [asc (col "k")]) (·.nrows)
  medir "sortBy k (existente)" (fun _ => df.sortBy "k") (·.nrows)
  let small := df.head' 100000
  medir "groupBy g (50 grupos) agg sum/mean, 100k linhas" (fun _ =>
    (small.groupBy ["g"]).agg aggs![s := (col "x").sum, m := (col "k").mean]) (·.nrows)

def main (args : List String) : IO UInt32 := do
  if args == ["--bench"] then bench; return 0
  let [taxiPath, zonesPath] := args | IO.eprintln "uso: api-tests taxi.parquet zones.parquet"; return 2
  let df ← Parquet.read Taxi taxiPath
  let zones ← Parquet.read Zones zonesPath

  -- q1: filtro com E de Kleene, sort multi-chave estável, select por nomes, head
  dumpDF "q1" <| df.filterE (col "fare_amount" >. 10.0 &&& col "passenger_count" >=. 2)
    |>.sort [desc (col "fare_amount"), asc (col "VendorID")]
    |>.selectCols ["VendorID", "fare_amount", "passenger_count"]
    |>.head' 20

  -- q2: with_columns com aritmética, divisão, cast, when/then, fill_null, is_null
  let d2 := df.withColumns sel![
    total := col "fare_amount" + col "tip_amount",
    tip_pct := col "tip_amount" / col "fare_amount",
    pcf := (col "passenger_count").cast .float64 * 1.5,
    cat := when col "fare_amount" >. 50.0 then lit (2 : Int64)
           when col "fare_amount" >. 20.0 then lit (1 : Int64) otherwise lit (0 : Int64),
    fare_filled := (col "fare_amount").fillNull 0.0,
    pc_null := (col "passenger_count").isNull,
    VendorID := col "VendorID" * 10]
  dumpDF "q2a" (d2.head' 30)
  dumpDF "q2b" <| d2.agg aggs![
    total := (col "total").sum, pcf := (col "pcf").sum, cat := (col "cat").sum,
    fare_filled := (col "fare_filled").sum, pc_null := (col "pc_null").cast .int64 |>.sum,
    VendorID := (col "VendorID").sum]

  -- q3: group_by + agg (ordem da 1ª ocorrência), depois sort pela chave
  dumpDF "q3" <| (df.groupBy ["PULocationID"]).agg aggs![
      s_fare := (col "fare_amount").sum, m_tip := (col "tip_amount").mean,
      c_pc := (col "passenger_count").count, n := len, nv := (col "VendorID").nUnique,
      mn := (col "fare_amount").min, mx := (col "fare_amount").max,
      sd := (col "fare_amount").std, f := (col "passenger_count").first]
    |>.sort [asc (col "PULocationID")]

  -- q4: joins
  let j := df.join zones "PULocationID" (how := .left)
  dumpDF "q4a" <| j.agg aggs![n := len, b := (col "borough").sum, f := (col "fare_amount").sum]
  let z2 := zones.filterE (col "borough" <=. 2)
  dumpDF "q4b" <| (df.join z2 "PULocationID").agg aggs![n := len, b := (col "borough").sum]
  dumpDF "q4c" <| (df.semiJoin z2 "PULocationID").agg aggs![n := len]
  dumpDF "q4d" <| (df.antiJoin z2 "PULocationID").agg aggs![n := len]

  -- q5: unique
  dumpDF "q5" <| (df.selectCols ["VendorID", "PULocationID"]).unique
    |>.sort [asc (col "VendorID"), asc (col "PULocationID")]

  -- q6: value_counts (ordem não especificada no polars: comparado como multiconjunto)
  dumpDF "q6" (df.valueCounts "passenger_count")

  -- q7: lazy, com e sem otimização
  let plan := df.lazy
    |>.withColumns sel![total := col "fare_amount" + col "tip_amount"]
    |>.filter (col "fare_amount" >. 30.0)
    |>.select sel![col "PULocationID", col "total", col "VendorID"]
    |>.filter (col "PULocationID" <. 5)
    |>.sort [desc (col "total"), asc (col "VendorID")]
    |>.head 10
  IO.eprintln "plano original:"
  IO.eprintln plan.explain
  IO.eprintln "plano otimizado:"
  IO.eprintln plan.optimize.explain
  dumpDF "q7a" (plan.run (opt := false))
  dumpDF "q7b" (plan.run)

  -- q8: describe (fare_amount)
  match df.describeStats.find? (·.name == "fare_amount") with
  | some s =>
    IO.println "## q8"
    IO.println "count|null_count|mean|std|min|max"
    let f (o : Option Float) := match o with | some x => s!"f:{x.toBits}" | none => "null"
    IO.println s!"i:{s.count}|i:{s.nullCount}|{f s.mean}|{f s.std}|{f s.min}|{f s.max}"
  | none => pure ()
  IO.eprintln (df.describe)

  -- q9: lógica de Kleene com nulos
  dumpDF "q9a" <| (df.filterE ((col "fare_amount" >. 10.0) ||| (col "passenger_count" >. 3))).agg aggs![n := len]
  dumpDF "q9b" <| (df.filterE (~~~(col "store_and_fwd"))).agg aggs![n := len]
  dumpDF "q9c" <| (df.filterE ((col "passenger_count").isBetween 2 4 &&& (col "PULocationID").isIn [1, 3, 5])).agg aggs![n := len]

  -- q10: tail / slice
  dumpDF "q10a" (df.tail 5)
  dumpDF "q10b" (df.slice 100 7)

  -- q11: null_count
  IO.println "## q11"
  IO.println ("|".intercalate (df.nullCounts.map (·.1)))
  IO.println ("|".intercalate (df.nullCounts.map (fun p => s!"i:{p.2}")))

  -- q12: rename/drop
  dumpDF "q12" <| ((df.rename "fare_amount" "fare").drop "store_and_fwd").head' 3
  return 0
