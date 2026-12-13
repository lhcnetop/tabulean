import Tabulean
open Tabulean

/-! `parquet_schema%`: o schema vem do arquivo, em tempo de compilação.
Precisa de `testdata/taxi.parquet` (gerado por `scripts/gen_taxi.py`) na hora de compilar. -/

abbrev Taxi := parquet_schema% "testdata/taxi.parquet"

/-- O schema lido é o que o gerador escreve (conferido pelo kernel, por `rfl`). -/
example : Taxi = [("VendorID", .int64), ("passenger_count", .int64), ("fare_amount", .float64),
    ("tip_amount", .float64), ("PULocationID", .int64), ("store_and_fwd", .bool)] := rfl

def main : IO UInt32 := do
  let df ← Parquet.read Taxi "testdata/taxi.parquet"
  -- nomes checados pelo compilador: um erro de digitação aqui não compila
  let fare := df.col "fare_amount"
  IO.println s!"parquet_schema% ok: {df.nrows} linhas, {fare.count} tarifas não nulas"
  return 0
