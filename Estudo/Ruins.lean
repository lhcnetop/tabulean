import Tests.ApiBench.Comum
open Tabulean DataFrame
abbrev Trips : Schema :=
  [("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("passenger_count", .float64),
   ("trip_distance", .float64), ("store_and_fwd_flag", .utf8), ("PULocationID", .int64),
   ("DOLocationID", .int64), ("fare_amount", .float64), ("tip_amount", .float64), ("total_amount", .float64)]
def mede (nome : String) (reps vezes : Nat) (fs : List (String × (Nat → DataFrame Trips))) : IO Unit := do
  let mut linha := nome
  for (m, f) in fs do
    let mut best := 1e18
    let mut s := 0.0
    for _ in [0:reps] do
      let t0 ← IO.monoNanosNow
      let mut k := 0
      for i in [0:vezes] do
        let d ← (fun _ => pure (f i) : Unit → IO (DataFrame Trips)) ()
        k := k + d.nrows
        s := (somaF "tip_amount" d).2
      let t1 ← IO.monoNanosNow
      if k == 123456789 then IO.println "x"
      best := min best ((t1 - t0).toFloat / 1e3 / vezes.toFloat)
    linha := linha ++ s!"; {m} {best} us ({s})"
  IO.println linha
def main (args : List String) : IO Unit := do
  let df ← Parquet.read Trips args[0]!
  for (n, vezes) in [(100, 2000), (1000, 1000), (50000, 40), (df.nrows, 1)] do
    let d := df.slice 0 n
    for (nome, e) in [("0,1%", (col "trip_distance" >. 25.0 : Expr Trips .bool)), ("20%", col "trip_distance" >. 4.0), ("tudo", col "trip_distance" >. -1.0)] do
      let v (i : Nat) := (if i == 99999999 then Picked.of df else Picked.of d).filter e
      for (kn, ks) in [("float", ([desc (col "total_amount")] : List (SortKey Trips))), ("texto+int", [asc (col "store_and_fwd_flag"), asc (col "PULocationID")]), ("conta", [asc ((col "total_amount" - col "tip_amount" : Expr Trips .float64))])] do
        mede s!"{n} linhas, passam {nome}, chave {kn}: sort" 3 vezes [("antes", fun i => (v i).force.sort ks), ("agora", fun i => (v i).sort ks)]
      mede s!"{n} linhas, passam {nome}: slice 10" 3 vezes [("antes", fun i => (v i).force.slice 5 10), ("agora", fun i => (v i).slice 5 10)]
    let ks : List (SortKey Trips) := [desc (col "total_amount")]
    let v (i : Nat) := if i == 99999999 then Picked.of df else Picked.of d
    for k in [10, n / 9] do
      mede s!"{n} linhas: sort e head {k}" 3 vezes [("antes", fun i => ((v i).force.sort ks).slice 0 k), ("agora", fun i => (v i).sortSlice ks 0 k)]
