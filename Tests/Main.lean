import Tabulean
open Tabulean

def mkDemo : Except String (DataFrame [("id", .int64), ("price", .float64), ("qty", .int32)]) := do
  let df0 := DataFrame.empty 6
  let df1 ← df0.withArray "id" .int64 #[some 1, some 2, some 3, some 4, some 5, some 6]
  let df2 ← df1.withArray "price" .float64 #[some 9.5, some 3.25, none, some 12.0, some 0.5, some 7.75]
  df2.withArray "qty" .int32 #[some 3, some 10, some 1, none, some 7, some 2]

def main : IO UInt32 := do
  let .ok df := mkDemo | IO.eprintln "erro"; return 1
  IO.println (df.show' 10)
  let caro := df.filter fun r => match r.get "price" with
    | some p => p > 5.0 | none => false
  IO.println "price > 5:"
  IO.println (caro.show' 10)
  IO.println "ordenado por qty desc:"
  IO.println ((df.sortBy "qty" (descending := true)).show' 10)
  -- coluna derivada: total = price * qty
  let total := Column.zipWith (v := .float64) (df.col "price") (df.col "qty")
    (fun p q => p * (Float.ofInt q.toInt)) df.small
  IO.println ((df.withColumn "total" total).show' 10)
  -- benchmark: 1M linhas, filter + sort
  let n := 1000000
  let ids : Array (Option Int64) := Array.ofFn (n := n) fun i => some (Int64.ofNat ((i.val * 7919) % 1000003))
  let t0 ← IO.monoNanosNow
  let .ok big := (DataFrame.empty n).withArray "k" .int64 ids | return 1
  let t1 ← IO.monoNanosNow
  let f := big.filterMask (Column.map (big.col "k") (u := .bool) (fun x => x % 2 == 0) big.small)
  let t2 ← IO.monoNanosNow
  IO.println s!"1M linhas: construir {(t1-t0)/1000000} ms; filter (k par) {(t2-t1)/1000000} ms → {f.nrows} linhas"
  let t3 ← IO.monoNanosNow
  let s := big.sortBy "k"
  let t4 ← IO.monoNanosNow
  IO.println s!"sortBy 1M: {(t4-t3)/1000000} ms; primeiro = {(s.head 1).toRows.map Row.toStrings}"
  return 0
