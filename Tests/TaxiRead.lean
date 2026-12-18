import Tabulean
open Tabulean

/-! Verificação + benchmark de leitura do NY taxi (yellow_tripdata, schema de 2023-01).

uso: taxi-read arquivo.parquet [--reps N] [--cols]
Checksums iguais aos de `scripts/taxi_ref.py`. -/

abbrev Taxi : Schema := [
  ("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("tpep_dropoff_datetime", .timestamp),
  ("passenger_count", .float64), ("trip_distance", .float64), ("RatecodeID", .float64),
  ("store_and_fwd_flag", .utf8), ("PULocationID", .int64), ("DOLocationID", .int64),
  ("payment_type", .int64), ("fare_amount", .float64), ("extra", .float64), ("mta_tax", .float64),
  ("tip_amount", .float64), ("tolls_amount", .float64), ("improvement_surcharge", .float64),
  ("total_amount", .float64), ("congestion_surcharge", .float64), ("airport_fee", .float64)]

/-- Schema dos arquivos da TLC a partir de 2023-02 (int32/int64 trocados, `Airport_fee`). -/
abbrev Taxi2 : Schema := [
  ("VendorID", .int32), ("tpep_pickup_datetime", .timestamp), ("tpep_dropoff_datetime", .timestamp),
  ("passenger_count", .int64), ("trip_distance", .float64), ("RatecodeID", .int64),
  ("store_and_fwd_flag", .utf8), ("PULocationID", .int32), ("DOLocationID", .int32),
  ("payment_type", .int64), ("fare_amount", .float64), ("extra", .float64), ("mta_tax", .float64),
  ("tip_amount", .float64), ("tolls_amount", .float64), ("improvement_surcharge", .float64),
  ("total_amount", .float64), ("congestion_surcharge", .float64), ("Airport_fee", .float64)]

def fnv (b : ByteArray) (a z : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [a:z] do h := (h ^^^ (b.get! i).toUInt64) * 0x100000001b3
  return h

/-- Representação de 64 bits usada no checksum. -/
def u64 : (t : DType) → t.Val → UInt64
  | .bool, b => if b then 1 else 0
  | .int32, x => x.toInt64.toUInt64
  | .int8, x => x.toInt64.toUInt64
  | .int16, x => x.toInt64.toUInt64
  | .uint8, x => x.toUInt64
  | .uint16, x => x.toUInt64
  | .uint32, x => x.toUInt64
  | .uint64, x => x
  | .int64, x => x.toUInt64
  | .float64, x => x.toBits
  | .float32, x => x.toBits.toUInt64
  | .timestamp, x => x.micros.toUInt64
  | .timestampMs, x => x.ticks.toUInt64
  | .timestampNs, x => x.ticks.toUInt64
  | .time, x => x.nanos.toUInt64
  | .decimal .., x => x.units.toUInt64
  | .decimal128 .., x => x.units.lo ^^^ x.units.hi.toUInt64
  | .date, x => x.days.toInt64.toUInt64
  | .utf8, s => fnv s.toUTF8 0 s.utf8ByteSize

/-- (nulos, Σu, Σ(i+1)·u, bytes) com a linha `i` contada a partir de `base`. -/
def statsRaw {t : DType} {n : Nat} (c : Column t n) (base : Nat) : Nat × UInt64 × UInt64 × Nat := Id.run do
  let mut nulls := 0
  let mut s : UInt64 := 0
  let mut w : UInt64 := 0
  let mut bytes := 0
  for h : i in [0:n] do
    match c.get ⟨i, h.upper⟩ with
    | some v =>
      let u := u64 t v
      s := s + u; w := w + u * (base + i + 1).toUInt64
      if t == .utf8 then bytes := bytes + (toString v).utf8ByteSize
    | none => nulls := nulls + 1
  return (nulls, s, w, bytes)

def fmtStats (t : DType) : Nat × UInt64 × UInt64 × Nat → String
  | (nulls, s, w, bytes) => s!"nulls={nulls} s={s} w={w}" ++ (if t == .utf8 then s!" bytes={bytes}" else "")

def statsRawAll : {σ : Schema} → {n : Nat} → Cols σ n → Nat → List (Nat × UInt64 × UInt64 × Nat)
  | [], _, .nil, _ => []
  | _ :: _, _, .cons _ c rest, b => statsRaw c b :: statsRawAll rest b

def fmtAll : (σ : Schema) → List (Nat × UInt64 × UInt64 × Nat) → List String
  | (nm, t) :: σ, x :: xs => s!"{nm}: {fmtStats t x}" :: fmtAll σ xs
  | _, _ => []

/-- Checksums de uma lista de pedaços, como se fossem uma tabela só. -/
def statsChunks (σ : Schema) (chs : Array (DataFrame σ)) : List String := Id.run do
  let mut acc : List (Nat × UInt64 × UInt64 × Nat) := σ.map fun _ => (0, 0, 0, 0)
  let mut base := 0
  for d in chs do
    acc := (acc.zip (statsRawAll d.cols base)).map fun ((a, b, c, e), (a', b', c', e')) => (a + a', b + b', c + c', e + e')
    base := base + d.nrows
  return fmtAll σ acc

def stats {t : DType} {n : Nat} (c : Column t n) : String := Id.run do
  let mut nulls := 0
  let mut s : UInt64 := 0
  let mut w : UInt64 := 0
  let mut bytes := 0
  for h : i in [0:n] do
    match c.get ⟨i, h.upper⟩ with
    | some v =>
      let u := u64 t v
      s := s + u; w := w + u * (i + 1).toUInt64
      if t == .utf8 then bytes := bytes + (toString v).utf8ByteSize
    | none => nulls := nulls + 1
  return s!"nulls={nulls} s={s} w={w}" ++ (if t == .utf8 then s!" bytes={bytes}" else "")

def statsAll : {σ : Schema} → {n : Nat} → Cols σ n → List String
  | [], _, .nil => []
  | _ :: _, _, .cons nm c rest => s!"{nm}: {stats c}" :: statsAll rest

def bestOf (reps : Nat) (f : Unit → IO Unit) : IO Nat := do
  let mut best := 1000000000000000
  for _ in [0:reps] do
    let a ← IO.monoNanosNow
    f ()
    let b ← IO.monoNanosNow
    best := min best (b - a)
  return best

def ms (ns : Nat) : String := s!"{ns / 1000000}.{(ns / 100000) % 10}"

/-- Diagnóstico: tempo de parede só da descompressão de todas as páginas (paralelo e sequencial). -/
def phases (bs : ByteArray) : IO Unit := do
  let .ok fm := Parquet.readFooter bs | return
  let mut pages := #[]
  let mut rowBase := 0
  for (rows, cms) in fm.rowGroups do
    for cm in cms do
      let .ok ch := Parquet.scanChunk bs cm rowBase rows | return
      for pg in ch.pages do pages := pages.push (ch.codec, pg)
    rowBase := rowBase + rows
  IO.println s!"páginas de dados: {pages.size}"
  let nsScan ← bestOf 3 fun _ => do
    let .ok fm := Parquet.readFooter bs | return
    let mut k := 0
    let mut rowBase := 0
    for (rows, cms) in fm.rowGroups do
      for cm in cms do
        let .ok ch := Parquet.scanChunk bs cm rowBase rows | return
        k := k + ch.pages.size
      rowBase := rowBase + rows
    if k == 0 then IO.println "0"
  IO.println s!"  footer + varredura dos cabeçalhos de página: {ms nsScan} ms"
  for par in [true, false] do
    let ns ← bestOf 3 fun _ => do
      let ts := pages.map fun (c, pg) => Parquet.spawnIf par fun _ => (Parquet.pageBuf true bs c pg).map (fun (b : Parquet.PageBuf) => b.ve)
      let tot := ts.foldl (fun a t => a + (match t.get with | .ok v => v | .error _ => 0)) 0
      if tot == 0 then IO.println "0"
    IO.println s!"  só descompressão ({if par then "paralelo" else "1 thread"}): {ms ns} ms"

def runWith (σ : Schema) (args : List String) (bs : ByteArray) (t0 t1 : Nat) : IO UInt32 := do
  let reps := ((args.dropWhile (· != "--reps")).drop 1).head?.bind String.toNat? |>.getD 5
  let df ← match Parquet.readBytes σ bs with
    | .ok d => pure d
    | .error e => IO.eprintln s!"erro: {e}"; return 1
  IO.println s!"rows={df.nrows}"
  for l in statsAll df.cols do IO.println l
  IO.println s!"leitura do arquivo (disco → ByteArray): {ms (t1 - t0)} ms"
  let run (par : Bool) : Unit → IO Unit := fun _ => do
    match Parquet.readBytes σ bs par with
    | .ok d => if d.nrows == 0 then IO.println "vazio"
    | .error e => throw (IO.userError e)
  let p ← bestOf reps (run true)
  let s ← bestOf reps (run false)
  IO.println s!"Lean 1 thread: {ms s} ms; Lean paralelo: {ms p} ms (melhor de {reps}, decodificação a partir do ByteArray)"
  -- leitura em pedaços (um DataFrame por row group)
  match Parquet.readChunksBytes σ bs with
  | .error e => IO.eprintln s!"erro (pedaços): {e}"; return 1
  | .ok chs =>
    let ok := statsChunks σ chs == statsAll df.cols
    IO.println s!"pedaços: {chs.size}, checksums {if ok then "iguais" else "DIFERENTES"} aos da leitura contínua"
    if !ok then return 1
  let runC (par : Bool) : Unit → IO Unit := fun _ => do
    match Parquet.readChunksBytes σ bs par with
    | .ok d => if d.size == 0 then IO.println "vazio"
    | .error e => throw (IO.userError e)
  let pc ← bestOf reps (runC true)
  let sc ← bestOf reps (runC false)
  IO.println s!"Lean em pedaços 1 thread: {ms sc} ms; paralelo: {ms pc} ms"
  if args.contains "--phases" then phases bs
  -- escrita: --write saida.parquet [--v2] [--plain] [--codec 0|1|6] [--rg N]
  if let some out := ((args.dropWhile (· != "--write")).drop 1).head? then
    let some codec := Parquet.Codec.ofId? (((args.dropWhile (· != "--codec")).drop 1).head?.bind String.toNat? |>.getD 1)
      | IO.eprintln "--codec: só 0 (sem compressão), 1 (snappy) e 6 (zstd)"; return 2
    let rg := ((args.dropWhile (· != "--rg")).drop 1).head?.bind String.toNat? |>.getD 1048576
    let o : Parquet.WriteOpts := { codec, pageV2 := args.contains "--v2", dictionary := !args.contains "--plain",
                                   rowGroupRows := rg }
    let wb ← IO.ofExcept (Parquet.writeBytes df o)
    let wp ← bestOf reps fun _ => do
      let z ← IO.monoNanosNow   -- impede que o termo seja içado para fora do laço
      let b ← IO.ofExcept <| Parquet.writeBytes df { o with maxDictBytes := o.maxDictBytes + z % 1 }
      if b.size == 0 then IO.println "vazio"
    let ws ← bestOf reps fun _ => do
      let z ← IO.monoNanosNow
      let b ← IO.ofExcept <| Parquet.writeBytes df { o with parallel := false, maxDictBytes := o.maxDictBytes + z % 1 }
      if b.size == 0 then IO.println "vazio"
    let t2 ← IO.monoNanosNow
    IO.FS.writeBinFile out wb
    let t3 ← IO.monoNanosNow
    IO.println s!"escrita Lean (codec={codec.id} v2={o.pageV2} dict={o.dictionary}): {wb.size} B; 1 thread: {ms ws} ms; paralelo: {ms wp} ms; gravação em disco: {ms (t3 - t2)} ms"
    if args.contains "--wcols" then
      let raws := Parquet.rawCols df.cols #[]
      for c in raws do
        let tc ← bestOf reps fun _ => do
          let z ← IO.monoNanosNow
          let ch := Parquet.encodeChunk { o with maxDictBytes := o.maxDictBytes + z % 1 } c 0 df.nrows
          if ch.size == 0 then IO.println "vazio"
        let tn ← bestOf reps fun _ => do
          let z ← IO.monoNanosNow
          let ch := Parquet.encodeChunk { o with codec := .uncompressed, maxDictBytes := o.maxDictBytes + z % 1 } c 0 df.nrows
          if ch.size == 0 then IO.println "vazio"
        let ch := Parquet.encodeChunk o c 0 df.nrows
        IO.println s!"  {c.name}: {ms tc} ms (sem compressão {ms tn} ms) dict={ch.dictLen.isSome} {ch.size} B"
    -- ida e volta Lean → Lean
    match Parquet.readBytes σ wb with
    | .error e => IO.println s!"ida-e-volta: ERRO {e}"; return 1
    | .ok d2 =>
      let a := statsAll df.cols
      let b := statsAll d2.cols
      IO.println (if a == b && d2.nrows == df.nrows then "ida-e-volta Lean→Lean: CHECKSUMS OK" else "ida-e-volta Lean→Lean: DIFEREM")
  if args.contains "--cols" then
    for (nm, t) in σ do
      let ns ← bestOf reps fun _ => do
        match Parquet.readBytes [(nm, t)] bs false with
        | .ok d => if d.nrows == 0 then IO.println "vazio"
        | .error e => throw (IO.userError e)
      -- só descompressão das páginas desta coluna
      let .ok fm := Parquet.readFooter bs | return 1
      let mut pages := #[]
      let mut rowBase := 0
      for (rows, cms) in fm.rowGroups do
        for cm in cms do
          if cm.name == nm then
            let .ok ch := Parquet.scanChunk bs cm rowBase rows | return 1
            for pg in ch.pages do pages := pages.push (ch.codec, pg)
        rowBase := rowBase + rows
      let nd ← bestOf reps fun _ => do
        let tot := pages.foldl (fun a (c, pg) => a + (match Parquet.pageBuf true bs c pg with | .ok v => v.ve | .error _ => 0)) 0
        if tot == 0 then IO.println "0"
      IO.println s!"  {nm}: {ms ns} ms (descompressão {ms nd} ms, {pages.size} páginas)"
  return 0


def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "uso: taxi-read arquivo.parquet [--reps N] [--cols] [--phases]"; return 2
  let t0 ← IO.monoNanosNow
  let bs ← IO.FS.readBinFile path
  let t1 ← IO.monoNanosNow
  -- schema de 2023-01 ou o de 2023-02 em diante
  let isNew := match Parquet.readFooter bs with
    | .ok fm => fm.leaves.any (·.name == "Airport_fee")
    | .error _ => false
  if isNew then runWith Taxi2 args bs t0 t1 else runWith Taxi args bs t0 t1
