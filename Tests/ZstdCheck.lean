import Tabulean.IO.ZstdSafe
open Tabulean.IO

/-! Compressor ZSTD: comprime, descomprime e compara.

`zstd-check [--fuzz N] [--out DIR] ARQUIVO…`: com `--out`, grava `DIR/K.raw` e `DIR/K.zst` de cada caso, para conferir
com outra implementação (`Tests/zstd_confere.py`). `Zstd.compress` só recorre ao frame sem compressão se o compressor
errar; aqui isso conta como falha. -/

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.s ^^^ (r.s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  (s, ⟨s⟩)

/-- Página de tamanho e estrutura variados: bytes de um alfabeto pequeno ou grande, repetições perto e longe, rampas. -/
def genPage (seed : UInt64) : ByteArray := Id.run do
  let mut r : Rng := ⟨seed * 0x9E3779B97F4A7C15 + 1⟩
  let (a, r1) := r.next
  let (b, r2) := r1.next
  r := r2
  let sizes := #[1, 2, 3, 4, 8, 17, 31, 64, 255, 256, 300, 1000, 1023, 1024, 5000, 16383, 16384, 70000, 131071, 131072, 131073, 300000]
  let cap := sizes[a.toNat % sizes.size]!
  let n := if a >>> 60 == 0 then cap else cap - (b.toNat % (cap / 4 + 1))
  let alpha := (#[1, 2, 3, 5, 16, 40, 128, 200, 256] : Array UInt64)[(b >>> 32).toNat % 9]!
  let reps := (a >>> 40).toNat % 5
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    if out.size ≥ n then break
    let (x, r') := r.next
    r := r'
    let kind := (x >>> 50).toNat % 6
    if kind < reps && out.size > 0 then
      -- repete um trecho anterior
      let off := 1 + (x &&& 0xffffff).toNat % (if kind == 0 then min 16 out.size else out.size)
      let len := 1 + (x >>> 24).toNat % (if (x >>> 60) == 0 then 3000 else 40)
      for _ in [0:len] do
        if out.size < n then out := out.push (out.get! (out.size - off))
    else if kind == 5 then
      for k in [0:8] do
        if out.size < n then out := out.push ((x >>> (8 * (k.toUInt64 % 2))) &&& 15).toUInt8
    else
      for k in [0:1 + (x >>> 56).toNat % 20] do
        if out.size < n then
          let y := ((x >>> (k.toUInt64 * 3)) * 0x9E3779B97F4A7C15) >>> 32
          -- distribuição desigual: o mínimo de dois sorteios
          out := out.push (min (y % alpha) ((y >>> 8) % alpha)).toUInt8
  return out

def confere (src z : ByteArray) : Bool :=
  match Zstd.decompress z 0 z.size src.size with | .ok t => t == src | .error _ => false

def main (args : List String) : IO UInt32 := do
  let num (k : String) : Nat := ((args.dropWhile (· != k)).drop 1).head?.bind String.toNat? |>.getD 0
  let dir := ((args.dropWhile (· != "--out")).drop 1).head?
  let mut fails := 0
  let mut raw := 0
  let mut comp := 0
  let save (k : String) (src z : ByteArray) : IO Unit := do
    if let some d := dir then
      IO.FS.writeBinFile s!"{d}/{k}.raw" src
      IO.FS.writeBinFile s!"{d}/{k}.zst" z
  for i in [0:num "--fuzz"] do
    let src := genPage (i + 1).toUInt64
    for tail in [0, src.size / 60] do
      let z := Zstd.Enc.encode src tail
      raw := raw + src.size; comp := comp + z.size
      if !confere src z then
        fails := fails + 1
        let e := match Zstd.decompress z 0 z.size src.size with | .ok _ => "conteúdo diferente" | .error e => e
        if fails ≤ 10 then IO.println s!"FALHOU caso {i} ({src.size} B, cauda {tail}): {e}"
      if tail == 0 then save s!"{i}" src z
    -- o frame sem compressão, e o que `compress` escolhe
    let z := Zstd.stored src
    if !confere src z then fails := fails + 1; IO.println s!"FALHOU caso {i}: sem compressão"
    save s!"{i}s" src z
    let c := Zstd.compress src
    if !Zstd.checked src c || c == z then fails := fails + 1; IO.println s!"FALHOU caso {i}: compress"
  if raw > 0 then IO.println s!"{num "--fuzz"} páginas sorteadas: {raw} B -> {comp} B, {fails} falhas"
  let mut k := num "--fuzz"
  for path in args.filter (·.endsWith ".bin") do
    let src ← IO.FS.readBinFile path
    let mut best := 1000000000000
    let mut z := ByteArray.empty
    for _ in [0:5] do
      let a ← IO.monoNanosNow
      z := Zstd.Enc.encode src
      let sz := z.size
      let b ← IO.monoNanosNow
      if sz > 0 then best := min best (b - a)
    let a ← IO.monoNanosNow
    let s := Snappy.compress src
    let ss := s.size
    let b ← IO.monoNanosNow
    let c ← IO.monoNanosNow
    let ok := confere src z
    let d ← IO.monoNanosNow
    if !ok then fails := fails + 1
    let mbs (t : Nat) := src.size * 1000 / max t 1
    IO.println s!"{path}: {if ok then "OK" else "FALHOU"} {src.size} B; zstd {z.size} B a {mbs best} MB/s, volta a {mbs (d - c)} MB/s; snappy {ss} B a {mbs (b - a)} MB/s"
    save s!"{k}" src z
    k := k + 1
  return if fails == 0 then 0 else 1
