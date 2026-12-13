import Tabulean.IO.Encode
import Tabulean.IO.Snappy
import Tabulean.IO.Kernels
open Tabulean.IO

def timeIt {α : Type} (label : String) (f : Nat → α) (sz : α → Nat) : IO Unit := do
  let mut best := 1000000000000
  for _ in [0:5] do
    let a ← IO.monoNanosNow
    let r := f (a % 1)
    if sz r == 12345678 then IO.println "x"
    let b ← IO.monoNanosNow
    best := min best (b - a)
  IO.println s!"{label}: {best / 1000} µs"

def main1 : IO Unit := do
  let n := 3000000 + (← IO.monoNanosNow) % 1
  -- bit-packed bw=3: header (groups << 1) | 1
  let groups := n / 8
  let mut bb := ByteArray.empty
  let mut h := groups * 2 + 1
  for _ in [0:10] do
    if h < 128 then bb := bb.push h.toUInt8; break
    bb := bb.push ((h % 128) + 128).toUInt8; h := h / 128
  let hdr := bb.size
  for i in [0:groups * 3] do bb := bb.push ((i * 37) % 256).toUInt8
  let b := bb
  timeIt "replicate 24MB" (fun z => ByteArray.replicate (8 * n + z) 0) (·.size)
  let big := ByteArray.replicate (8 * n) 1
  timeIt "copySlice 24MB" (fun _ => big.copySlice 0 (ByteArray.replicate (8 * n) 0) 0 (8 * n) false) (·.size)
  timeIt "indices bw=3" (fun _ => K.indices b 0 b.size 3 n) (fun r => match r with | .ok x => x.size | _ => 0)
  let .ok idx := K.indices b 0 b.size 3 n | return
  let d := ByteArray.replicate 64 7
  timeIt "gatherDict bw3" (fun _ => K.gatherDict b 0 b.size 3 d 8 8 (ByteArray.replicate (8 * n) 0) 0 n) (fun r => match r with | .ok x => x.size | _ => 0)

  let v := ByteArray.replicate (n / 8) 0xAB
  timeIt "popcount" (fun _ => K.popcount v n) id
  timeIt "expand8" (fun _ => K.expand 8 big 0 v (ByteArray.replicate (8 * n) 0) 0 0 0 n.toUSize n) (·.size)
  timeIt "gatherSparse8" (fun _ => K.gatherSparse 8 d 8 idx v (ByteArray.replicate (8 * n) 0) 0 0 0 n.toUSize n) (fun r => match r with | .ok x => x.size | _ => 0)
  timeIt "setRange" (fun _ => K.setRange (ByteArray.replicate (n / 8) 0) 3 (n - 5)) (·.size)
  timeIt "orBits shift 3" (fun _ => K.orBits v 0 (ByteArray.replicate (n / 8 + 1) 0) 3 (n - 8)) (·.size)

def touch (a : ByteArray) (i stop : USize) : Nat → ByteArray
  | 0 => a
  | f + 1 => if i < stop then touch (wru64 a i 1) (i + 4096) stop f else a

def main2 : IO Unit := do
  let n := 3000000 + (← IO.monoNanosNow) % 1
  timeIt "replicate 24MB + tocar cada página" (fun z => touch (ByteArray.replicate (8 * n + z) 0) 0 (8 * n).toUSize (8 * n)) (·.size)
  timeIt "replicate 24MB + 1 escrita" (fun z => wru64 (ByteArray.replicate (8 * n + z) 0) 0 1) (·.size)

def main3 : IO Unit := do
  let n := 3000000 + (← IO.monoNanosNow) % 1
  let src := Id.run do
    let mut b := ByteArray.replicate (8 * n) 0
    for i in [0:n] do b := wr64 b (8 * i) ((i * 7 / 13) % 10).toUInt64
    return b
  timeIt "dictFixed 3M (10 distintos)" (fun z => (E.dictFixed 8 src none z n n 131072).map (·.n)) (fun o => o.getD 0)
  let d := (E.dictFixed 8 src none 0 n n 131072).get!
  timeIt "hybrid bw=4" (fun z => E.hybrid d.idx z n 4) (·.size)
  timeIt "compactFixed sem nulos" (fun z => E.compactFixed 8 src none z n n) (·.size)
  timeIt "statsFixed f64" (fun z => E.statsFixed 3 src (n - z)) (fun o => if o.isSome then 1 else 0)
  timeIt "snappy 24MB" (fun z => Snappy.compress (if z == 0 then src else .empty)) (·.size)
def main : IO Unit := do main1; main2; main3
