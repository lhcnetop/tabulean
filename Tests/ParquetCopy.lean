import Tabulean
open Tabulean

/-! Copia um Parquet plano qualquer (tipos suportados) lendo e reescrevendo em Lean.
O schema vem do próprio arquivo (é um valor `List (String × DType)` comum).

uso: parquet-copy entrada.parquet saida.parquet [--v2] [--plain] [--codec 0|1|6] [--rg N] [--page N] [--dict-bytes N] -/

def opt (args : List String) (k : String) : Option Nat :=
  ((args.dropWhile (· != k)).drop 1).head?.bind String.toNat?

def main (args : List String) : IO UInt32 := do
  let [inp, out] := args.take 2 | IO.eprintln "uso: parquet-copy entrada saida [opções]"; return 2
  let bs ← IO.FS.readBinFile inp
  let fm ← match Parquet.readFooter bs with
    | .ok f => pure f
    | .error e => IO.eprintln e; return 1
  let σ : Schema := fm.leaves.toList.filterMap fun l => l.dtype?.map (l.name, ·)
  let df ← match Parquet.readBytes σ bs with
    | .ok d => pure d
    | .error e => IO.eprintln s!"leitura: {e}"; return 1
  let some codec := Parquet.Codec.ofId? ((opt args "--codec").getD 1)
    | IO.eprintln "--codec: só 0 (sem compressão), 1 (snappy) e 6 (zstd)"; return 2
  let o : Parquet.WriteOpts := {
    codec, pageV2 := args.contains "--v2", dictionary := !args.contains "--plain",
    rowGroupRows := (opt args "--rg").getD 1048576, pageRows := (opt args "--page").getD 131072,
    maxDictBytes := (opt args "--dict-bytes").getD 1048576 }
  let wb ← IO.ofExcept (Parquet.writeBytes df o)
  IO.FS.writeBinFile out wb
  -- ida e volta Lean
  match Parquet.readBytes σ wb with
  | .error e => IO.eprintln s!"releitura: {e}"; return 1
  | .ok d2 =>
    let same := d2.nrows == df.nrows && (List.range df.nrows).all fun i =>
      if h1 : i < df.nrows then if h2 : i < d2.nrows then
        rowEq df d2 i h1 h2 else false else false
    IO.println s!"{out}: {df.nrows} linhas, {σ.length} colunas, {wb.size} B; Lean→Lean {if same then "OK" else "DIFERE"}"
    return if same then 0 else 1
where
  rowEq {σ} (a b : DataFrame σ) (i : Nat) (h1 : i < a.nrows) (h2 : i < b.nrows) : Bool :=
    colsEq a.cols b.cols ⟨i, h1⟩ ⟨i, h2⟩
  colsEq : {σ : Schema} → {n m : Nat} → Cols σ n → Cols σ m → Fin n → Fin m → Bool
    | [], _, _, .nil, .nil, _, _ => true
    | (_, t) :: _, _, _, .cons _ c r, .cons _ c' r', i, j =>
      let x := c.get i
      let y := c'.get j
      -- igualdade bit a bit (NaN == NaN): compara via canon/ToString seria frágil; usamos repr do valor físico
      (match x, y with
       | none, none => true
       | some u, some v => bitsEq t u v
       | _, _ => false) && colsEq r r' i j
  bitsEq : (t : DType) → t.Val → t.Val → Bool
    | .float64, u, v => u.toBits == v.toBits
    | .float32, u, v => u.toBits == v.toBits
    | .bool, u, v => u == v
    | .int32, u, v => u == v
    | .int8, u, v => u == v
    | .int16, u, v => u == v
    | .uint8, u, v => u == v
    | .uint16, u, v => u == v
    | .uint32, u, v => u == v
    | .uint64, u, v => u == v
    | .int64, u, v => u == v
    | .utf8, u, v => u == v
    | .timestamp, u, v => u == v
    | .timestampMs, u, v => u == v
    | .timestampNs, u, v => u == v
    | .time, u, v => u == v
    | .decimal .., u, v => u == v
    | .decimal128 .., u, v => u == v
    | .date, u, v => u == v
