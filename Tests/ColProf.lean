import Tabulean
open Tabulean
def timeIt (label : String) (σ : Schema) (bs : ByteArray) : IO Unit := do
  let mut best := 1000000000000
  for _ in [0:7] do
    let a ← IO.monoNanosNow
    let .ok d := Parquet.readBytes σ bs false | throw (IO.userError "erro")
    let b ← IO.monoNanosNow
    if d.nrows == 0 then IO.println "vazio"
    best := min best (b - a)
  IO.println s!"  {label}: {best / 1000} µs"
def main (args : List String) : IO Unit := do
  for p in args do
    IO.println p
    let bs ← IO.FS.readBinFile p
    timeIt "footer" [] bs
    timeIt "id" [("id", .int64)] bs
    timeIt "price" [("price", .float64)] bs
    timeIt "qty" [("qty", .int32)] bs
    timeIt "flag" [("flag", .bool)] bs
