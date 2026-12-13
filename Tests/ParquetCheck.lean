import Tabulean
open Tabulean

abbrev S : Schema := [("id", .int64), ("price", .float64), ("qty", .int32), ("flag", .bool)]

/-- (nulos, soma, soma ponderada pela posição (i % 7 + 1)) -/
def colStats {t : DType} {n : Nat} (c : Column t n) (f : t.Val → Float) : Nat × Float × Float := Id.run do
  let mut nulls := 0
  let mut s : Float := 0
  let mut w : Float := 0
  for h : i in [0:n] do
    match c.get ⟨i, h.upper⟩ with
    | some v => s := s + f v; w := w + f v * (Float.ofNat (i % 7 + 1))
    | none => nulls := nulls + 1
  return (nulls, s, w)

def main (args : List String) : IO UInt32 := do
  let fails : UInt32 := 0
  for path in args do
    let bs ← IO.FS.readBinFile path
    let mut best1 := 1000000000000
    let mut bestP := 1000000000000
    for _ in [0:5] do
      let a ← IO.monoNanosNow
      let .ok d := Parquet.readBytes S bs (parallel := false) | throw (IO.userError "erro")
      let b ← IO.monoNanosNow
      let .ok d2 := Parquet.readBytes S bs (parallel := true) | throw (IO.userError "erro")
      let c ← IO.monoNanosNow
      if d.nrows + d2.nrows == 0 then IO.println "vazio"
      best1 := min best1 (b - a); bestP := min bestP (c - b)
    let df ← Parquet.read S path
    let (n1, s1) := colStats (df.col "id") (fun v => Float.ofInt v.toInt)
    let (n2, s2) := colStats (df.col "price") id
    let (n3, s3) := colStats (df.col "qty") (fun v => Float.ofInt v.toInt)
    let (n4, s4) := colStats (df.col "flag") (fun b => if b then 1 else 0)
    IO.println s!"{path}: rows={df.nrows} 1thread={best1/100000}e-1ms paralelo={bestP/100000}e-1ms id=({n1},{s1}) price=({n2},{s2}) qty=({n3},{s3}) flag=({n4},{s4})"
  return fails
