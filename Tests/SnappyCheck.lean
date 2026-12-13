import Tabulean.IO.Snappy
/-! Compressor/descompressor snappy: ida e volta, vazão, e grava `<arq>.sz` para checar no pyarrow. -/
open Tabulean.IO

def bestNs (reps : Nat) (f : Nat → IO Unit) : IO Nat := do
  let mut best := 1000000000000
  for _ in [0:reps] do
    let a ← IO.monoNanosNow
    f (a % 1)
    let b ← IO.monoNanosNow
    best := min best (b - a)
  return best

def mbs (n ns : Nat) : Nat := if ns == 0 then 0 else n * 1000 / ns

def main (args : List String) : IO UInt32 := do
  let mut fails := 0
  for path in args do
    let raw ← IO.FS.readBinFile path
    let c := Snappy.compress raw
    IO.FS.writeBinFile (path ++ ".sz") c
    match Snappy.decompress c 0 c.size (some raw.size) with
    | .error e => IO.println s!"{path}: FALHA {e}"; fails := fails + 1
    | .ok d =>
      if d != raw then IO.println s!"{path}: FALHA ida-e-volta difere"; fails := fails + 1
      else
        let nc ← bestNs 5 fun z => do
          let c := Snappy.compress (if z == 0 then raw else .empty)
          if c.size == 0 then IO.println "?"
        let nd ← bestNs 5 fun z => do
          match Snappy.decompress c z c.size (some raw.size) with
          | .ok d => if d.size == 0 && raw.size != 0 then IO.println "?"
          | .error _ => IO.println "?"
        IO.println s!"{path}: OK {raw.size} → {c.size} B; comprime {mbs raw.size nc} MB/s, descomprime {mbs raw.size nd} MB/s"
  return if fails == 0 then 0 else 1
