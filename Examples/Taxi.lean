import Tabulean
open Tabulean DataFrame

/-! # New York taxi trips, from Parquet to Parquet

Reads one or more months of trips, stacks them, keeps the valid ones, looks up the pickup zone,
aggregates per zone, sorts, and writes the result to Parquet. Only the public API is used.

```text
lake build taxi-example
.lake/build/bin/taxi-example out.parquet zones.parquet month1.parquet [month2.parquet ...]
```

## Data

The data belongs to the NYC Taxi and Limousine Commission and is not in this repository.
From <https://www.nyc.gov/site/tlc/about/tlc-trip-record-data.page>, get:

* one or more "Yellow Taxi Trip Records" (Parquet);
* the "Taxi Zone Lookup Table" (CSV), under "Taxi Zone Maps and Lookup Tables". Tabulean does not read CSV, so convert it once, e.g. with polars:
  `pl.read_csv("taxi_zone_lookup.csv").write_parquet("zones.parquet")`.

To try it without downloading anything, `python -I scripts/taxi_example.py gen DIR` makes small
synthetic files with the same columns and types.

## What is proved

`no_trip_lost`: the trip counts in the summary add up to the number of valid trips in the input
months. Stacking, filtering, the join, grouping and sorting lose nothing and count nothing twice.

It assumes two things about the data, and `main` checks both before using them:
1. no zone id appears twice in the zones table (otherwise the join would duplicate trips);
2. the months together fit in one dataframe (`maxRows`, about 2^61 rows on a 64-bit machine, so the `Int64` counts cannot overflow).

It speaks about dataframes in memory. That the Parquet files are read and written correctly is
tested, not proved. -/

/-! ## Schemas -/

/-- The columns used here. Only these are read from the files. -/
abbrev Trips : Schema :=
  [("PULocationID", .int64), ("trip_distance", .float64), ("fare_amount", .float64), ("total_amount", .float64)]

/-- The same columns as published in some months, with a 32-bit zone id. -/
abbrev Trips32 : Schema :=
  [("PULocationID", .int32), ("trip_distance", .float64), ("fare_amount", .float64), ("total_amount", .float64)]

/-- The zone lookup table, as published. -/
abbrev ZoneFile : Schema := [("LocationID", .int64), ("Borough", .utf8), ("Zone", .utf8)]

/-- The same table with the trips' name for the zone id. -/
abbrev Zones : Schema := [("PULocationID", .int64), ("Borough", .utf8), ("Zone", .utf8)]

abbrev Summary : Schema :=
  [("PULocationID", .int64), ("Borough", .utf8), ("Zone", .utf8),
   ("trips", .int64), ("mean_miles", .float64), ("revenue", .float64)]

/-! ## The pipeline -/

/-- Refunds have a negative fare, and some trips have no distance. A null counts as "no". -/
def valid : Expr Trips .bool := col "fare_amount" >. 0.0 &&& col "trip_distance" >. 0.0

/-- The valid trips of all months, with the borough and name of the pickup zone. It is a left join:
a trip whose zone is not in the table stays, with a null borough and zone. -/
def withZone (months : List (DataFrame Trips)) (zones : DataFrame Zones) :=
  ((concat months).filterE valid).join zones "PULocationID" (how := .left)

/-- Trips, mean distance and revenue per pickup zone, busiest zones first. -/
def summary (months : List (DataFrame Trips)) (zones : DataFrame Zones) : DataFrame Summary :=
  (withZone months zones).groupBy ["PULocationID", "Borough", "Zone"]
    |>.agg aggs![trips := len, mean_miles := (col "trip_distance").mean, revenue := (col "total_amount").sum]
    |>.sort [desc (col "trips"), asc (col "PULocationID")]

/-! ## The theorem -/

/-- The `trips` column of a row of the summary. -/
def tripsOf (r : Row Summary) : Int64 := r.2.2.2.1.getD 0

/-- The group sizes add up to the number of rows, for `len` followed by any other aggregates. -/
theorem sum_len {σ κ α ρ : Schema} (g : GroupBy σ κ) (nm : String) (rest : Aggs σ α)
    [A : SAppend κ ((nm, .int64) :: α) ρ] :
    ((g.agg (.cons nm len rest)).toRows.map (fun r => (A.right r).first.getD 0)).foldr (· + ·) 0
      = Int64.ofNat g.df.nrows := by
  rw [show (fun r => (A.right r).first.getD 0) = (fun v => v.getD 0) ∘ Row.first ∘ A.right from rfl,
    ← List.map_map, ← List.map_map, GroupBy.toRows_agg_right, List.map_map, List.map_map,
    ← length_toRows, ← GroupBy.length_rowsIdx, ← sum_len_groupList (g.key ·.1) g.rowsIdx]
  generalize groupList (g.key ·.1) g.rowsIdx = groups
  induction groups with
  | nil => rfl
  | cons kr groups ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, Int64.ofNat_add, ih]
    congr 1; simp [len, AggExpr.eval, Aggs.eval, Row.canon, DType.canon]; rfl

/-- **No trip is lost or counted twice.** -/
theorem no_trip_lost (months : List (DataFrame Trips)) (zones : DataFrame Zones)
    (unique : zones.KeyUnique "PULocationID") (fits : (months.map nrows).sum ≤ maxRows) :
    ((summary months zones).toRows.map tripsOf).foldr (· + ·) 0
      = Int64.ofNat ((months.flatMap toRows).countP valid.holds) := by
  -- sorting only reorders the groups, and the group sizes add up to the joined rows
  rw [summary, toRows_sort, ((List.mergeSort_perm _ _).map tripsOf).foldr_eq'
    (fun a _ b _ c => by rw [← Int64.add_assoc, Int64.add_comm b a, Int64.add_assoc]) 0]
  refine (sum_len ((withZone months zones).groupBy ["PULocationID", "Borough", "Zone"]) "trips"
    aggs![mean_miles := (col "trip_distance").mean, revenue := (col "total_amount").sum]).trans ?_
  -- the left join keeps the number of rows; `filterE` and `concat` are `filter` and `++` on rows
  show Int64.ofNat (withZone months zones).nrows = _
  rw [withZone, nrows_join_left _ _ _ unique, ← length_toRows, toRows_filterE, toRows_concat _ fits,
    List.countP_eq_length_filter]

-- The proof uses only Lean's standard axioms. This line fails to compile if that changes.
/-- info: 'no_trip_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_trip_lost

/-! ## The program -/

/-- Reads a month, whatever the width of its zone id, so that `concat` gets one schema. -/
def readMonth (path : String) : IO (DataFrame Trips) := do
  try Parquet.read Trips path
  catch _ => return (← Parquet.read Trips32 path).withColumns sel![PULocationID := (col "PULocationID").cast .int64]

def main (args : List String) : IO UInt32 := do
  let out :: zonesPath :: monthPaths@(_ :: _) := args
    | IO.eprintln "usage: taxi-example out.parquet zones.parquet month1.parquet [month2.parquet ...]"; return 2
  let months ← monthPaths.mapM readMonth
  let zones := (← Parquet.read ZoneFile zonesPath).rename "LocationID" "PULocationID"
  -- The two assumptions of the theorem. Each check returns a proof, not just `true`.
  let some ⟨zones, unique⟩ := Checked.keyUnique? zones "PULocationID"
    | IO.eprintln "the zones table repeats a LocationID: the join would duplicate trips"; return 1
  if fits : (months.map nrows).sum ≤ maxRows then
    let result := summary months zones
    have _noTripLost := no_trip_lost months zones unique fits
    result.writeParquet out
    IO.println s!"{(months.map nrows).sum} trips in {months.length} file(s), {result.nrows} rows written to {out}"
    IO.println (result.head' 10).show'
    return 0
  else
    IO.eprintln "too many rows for one dataframe"; return 1
