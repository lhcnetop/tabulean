import Tests.ApiBench.Comum
import Estudo.Meio

/-! `estudo-meio viagens.parquet zonas.parquet [reps]`: a versão com a tabela do meio e a sem ela, só com a API e `Estudo/Meio.lean`. -/
open Tabulean DataFrame Tabulean.Estudo

abbrev Trips : Schema :=
  [("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("passenger_count", .float64),
   ("trip_distance", .float64), ("store_and_fwd_flag", .utf8), ("PULocationID", .int64),
   ("DOLocationID", .int64), ("fare_amount", .float64), ("tip_amount", .float64), ("total_amount", .float64)]

abbrev Zones : Schema := [("PULocationID", .int64), ("borough", .int64)]

def soma {σ : Schema} (nm : String) [HasCol σ nm .float64] (d : DataFrame σ) : Nat × Float := somaF nm (d.head' 100000)

def mede {β : Type} (nome : String) (reps : Nat) (f : Unit → β) (r : β → Nat × Float) : IO Unit := do
  let mut best := 1e18
  let mut s := (0, 0.0)
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let x ← (fun _ => pure (f ()) : Unit → IO β) ()
    let t1 ← IO.monoNanosNow
    s := r x
    best := min best ((t1 - t0).toFloat / 1e6)
  IO.println s!"{nome};{best};{s.1};{s.2}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let reps := (args[2]?.bind String.toNat?).getD 5
  let df ← Parquet.read Trips args[0]!
  let zs ← Parquet.read Zones args[1]!
  let h := df.nrows / 2
  let a := (df.slice 0 h).sort [desc (col "total_amount")]
  let b := (df.slice h h).sort [desc (col "total_amount")]
  let ks : List (SortKey Trips) := [desc (col "total_amount")]
  mede "concat" reps (fun _ => concat [a, b]) (soma "tip_amount")
  mede "concat_sort;simples" reps (fun _ => (concat [a, b]).sort ks) (soma "tip_amount")
  mede "concat_sort;intercala" reps (fun _ => intercala? a b ks) (fun r => (r.map (soma "tip_amount")).getD (0, 0))
  -- as fases de `intercala?`
  if hn : (a.nrows + b.nrows) * 8 < USize.size ∧ 0 < a.nrows + b.nrows then
    let cs := ks.map (chave2 a b hn.1)
    if let [k] := cs then
      mede "fase;chaves" reps (fun _ => ks.map (chave2 a b hn.1)) (fun r => (r.length, 0))
      mede "fase;codigos" reps (fun _ => codigos k 16) (fun r => (if r.isSome then 1 else 0, 0))
      if let some cod := codigos k 16 then
        mede "fase;ordem" reps (fun _ => ordemPor hn.2 cod 16) (fun r => (if r.isSome then 1 else 0, 0))
        if let some perm := ordemPor hn.2 cod 16 then
          mede "fase;confere" reps (fun _ => checkPerm cs perm.bytes 16) (fun r => (if r then 1 else 0, 0))
          mede "fase;copia" reps (fun _ => cols2 a.cols b.cols hn.1 (permAt perm.bytes) hn.1 16) (fun _ => (0, 0))
          mede "fase;copia_sem_texto" reps (fun _ => cols2 (a.selectCols ["VendorID", "fare_amount", "tip_amount", "total_amount"]).cols (b.selectCols ["VendorID", "fare_amount", "tip_amount", "total_amount"]).cols hn.1 (permAt perm.bytes) hn.1 16) (fun _ => (0, 0))
  let q := df.nrows / 8
  let ds := (List.range 8).map fun i => df.slice (i * q) q
  mede "concat_groupby;simples" reps (fun _ => ((concat ds).groupBy ["PULocationID"]).agg aggs![s := (col "total_amount").sum, n := len]) (soma "s")
  mede "concat_groupby;so_as_colunas" reps (fun _ => ((concat (ds.map (·.selectCols ["PULocationID", "total_amount"]))).groupBy ["PULocationID"]).agg aggs![s := (col "total_amount").sum, n := len]) (soma "s")
  mede "concat_groupby;um_estado" reps (fun _ => agrupa? ds (sel![PULocationID := col "PULocationID"] : Exprs Trips [("PULocationID", .int64)])
    (aggs![s := (col "total_amount").sum, n := len] : Aggs Trips [("s", .float64), ("n", .int64)]) inferInstance) (fun r => (r.map (soma "s" ·.1)).getD (0, 0))
  mede "join_groupby;simples" reps (fun _ => ((df.join zs ["PULocationID"]).groupBy ["borough"]).agg aggs![s := (col "total_amount").sum, n := len]) (soma "s")
  mede "join_groupby;so_as_colunas" reps (fun _ => (((df.selectCols ["PULocationID", "total_amount"]).join zs ["PULocationID"]).groupBy ["borough"]).agg aggs![s := (col "total_amount").sum, n := len]) (soma "s")
  mede "sort_groupby;simples" reps (fun _ => ((df.sort [asc (col "PULocationID")]).groupBy ["PULocationID"]).agg aggs![n := len, m := (col "total_amount").max]) (soma "m")
  mede "sort_groupby;agrupa_e_ordena" reps (fun _ => ((df.groupBy ["PULocationID"]).agg aggs![n := len, m := (col "total_amount").max]).sort [asc (col "PULocationID")]) (soma "m")
  mede "sort_head;simples" reps (fun _ => (df.sort ks).head' 100) (soma "tip_amount")
  mede "sort_head;topK" reps (fun _ => df.sortHead ks 100) (soma "tip_amount")
