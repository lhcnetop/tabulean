import Tabulean.IO.Zstd
open Tabulean.IO Tabulean.IO.Zstd

/-! Diagnóstico do zstd: tempo dos literais (Huffman) × bloco inteiro, por arquivo.
Uso: `zstd-prof A.zst…` (frame único, sem dicionário). -/

def walk (src : ByteArray) (p stop : Nat) (out : ByteArray) (o : Nat) (fs : FrameSt)
    (tl tb : Nat) (nb litB rawLit : Nat) : Nat → IO (Nat × Nat × Nat × Nat × Nat)
  | 0 => pure (tl, tb, nb, litB, rawLit)
  | fuel + 1 => do
    let h := (gb src p).toNat ||| ((gb src (p + 1)).toNat <<< 8) ||| ((gb src (p + 2)).toNat <<< 16)
    let last := h &&& 1 == 1
    let ty := (h >>> 1) &&& 3
    let size := h >>> 3
    let p := p + 3
    if ty != 2 then
      let out := if ty == 0 then src.copySlice p out o size false else out
      if last then return (tl, tb, nb, litB, rawLit) else walk src (p + (if ty == 0 then size else 1)) stop out (o + size) fs tl tb nb litB rawLit fuel
    else
      let a ← IO.monoNanosNow
      let r := literals src p (p + size) fs
      let (n, pl) := match r with | .ok (l, pl, _) => (l.size, pl) | .error _ => (0, p)
      let b0 := (gb src pl).toNat
      let ns := if b0 < 128 then b0 else if b0 < 255 then ((b0 - 128) <<< 8) + (gb src (pl + 1)).toNat
        else (gb src (pl + 1)).toNat + ((gb src (pl + 2)).toNat <<< 8) + 0x7F00
      let b ← IO.monoNanosNow
      let isRaw := (gb src p).toNat &&& 3 ≤ 1
      let r2 := compressedBlock src p (p + size) out o fs
      let (out, o', fs') ← match r2 with | .ok v => pure v | .error e => throw (IO.userError e)
      let c ← IO.monoNanosNow
      if last then return (tl + (b - a), tb + (c - b), nb + 1, litB + n, rawLit + ns)
      else walk src (p + size) stop out o' fs' (tl + (b - a)) (tb + (c - b)) (nb + 1) (litB + n) (rawLit + ns) fuel

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let raw ← IO.FS.readBinFile (path.dropEnd 4).toString
    -- cabeçalho: magic(4) fhd(1) [wd] fcs
    let fhd := (gb src 4).toNat
    let single := (fhd >>> 5) &&& 1 == 1
    let fcsSize := match fhd >>> 6 with | 0 => if single then 1 else 0 | 1 => 2 | 2 => 4 | _ => 8
    let q := 5 + (if single then 0 else 1) + fcsSize
    let mut best := (0, 0, 0, 0, 0)
    let mut bt := 1000000000000
    for _ in [0:5] do
      let r@(tl, tb, _, _, _) ← walk src q src.size (ByteArray.replicate raw.size 0) 0 {} 0 0 0 0 0 100000
      if tl + tb < bt then bt := tl + tb; best := r
    let (tl, tb, nb, litB, rawLit) := best
    IO.println s!"{path}: blocos={nb} literais={litB} B seqs={rawLit} ns/seq={if rawLit == 0 then 0 else (tb - min tb tl) / rawLit} | literais {tl / 1000} µs, bloco inteiro {tb / 1000} µs → sequências ≈ {(tb - min tb tl) / 1000} µs"
