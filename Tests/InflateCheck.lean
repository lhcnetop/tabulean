import Frame.IO.Inflate
open Frame.IO

/-- uso: inflate-check A.gz… (compara com A sem `.gz`); `--corrupt N` também testa N mutações aleatórias. -/
def main (args : List String) : IO UInt32 := do
  let mut fails : UInt32 := 0
  let corrupt := (args.dropWhile (· != "--corrupt")).drop 1 |>.head? |>.bind String.toNat? |>.getD 0
  for path in args.filter (·.endsWith ".gz") do
    let gz ← IO.FS.readBinFile path
    let raw ← IO.FS.readBinFile (path.dropEnd 3).toString
    let mut best := 1000000000000
    let mut ok := true
    for _ in [0:5] do
      let a ← IO.monoNanosNow
      let r := Inflate.gunzip gz 0 gz.size raw.size
      let b ← IO.monoNanosNow
      best := min best (b - a)
      match r with
      | .ok out => if out != raw then ok := false
      | .error e => IO.println s!"  erro: {e}"; ok := false
    let a ← IO.monoNanosNow
    let r := Inflate.gunzip gz 0 gz.size raw.size (checkCrc := false)
    let b ← IO.monoNanosNow
    if let .error e := r then IO.println s!"  erro sem crc: {e}"
    let mbs := if best == 0 then 0 else raw.size * 1000 / best
    IO.println s!"{path}: {if ok then "OK" else "FALHOU"} {raw.size} B em {best / 1000} µs = {mbs} MB/s (sem CRC: {(b - a) / 1000} µs)"
    if !ok then fails := fails + 1
    -- mutações: não pode haver pânico nem saída errada aceita
    let mut seed := 12345
    let mut accepted := 0
    for _ in [0:corrupt] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      let i := seed % gz.size
      seed := (seed * 1103515245 + 12345) % 2147483648
      let g2 := gz.set! i (gz.get! i ^^^ (1 + (seed % 255).toUInt8))
      match Inflate.gunzip g2 0 g2.size raw.size with
      | .ok out => if out != raw then IO.println s!"  MUTAÇÃO ACEITA COM SAÍDA ERRADA em {i}"; fails := fails + 1
                   else accepted := accepted + 1
      | .error _ => pure ()
    if corrupt > 0 then IO.println s!"  {corrupt} mutações: {accepted} aceitas com saída idêntica (ex.: bytes de cabeçalho ignorados)"
  return fails
