import Lean
import Tabulean.IO.ParquetSchemaOf

/-! `parquet_schema% "arquivo.parquet"`: o `Schema` de um arquivo Parquet, lido **em tempo de
compilação**.

```lean
abbrev Taxi := parquet_schema% "testdata/taxi.parquet"
def main : IO Unit := do
  let df ← Parquet.read Taxi "testdata/taxi.parquet"
  IO.println (df.col "fare_amount").count     -- nome checado pelo compilador
```

* O caminho é relativo ao diretório onde o Lean roda (a raiz do pacote, com `lake build`).
* Colunas de tipo ainda não suportado (DECIMAL de mais de 18 dígitos, TIME em milissegundos, INT96, aninhadas…) ficam de fora, com um aviso de compilação que diz o nome e o
  tipo de cada uma. Usá-las depois não compila, porque não estão no schema.
* O arquivo é lido de novo a cada elaboração; se ele mudar, recompile o módulo.
* Em runtime, `Parquet.read` confere nomes e tipos contra o schema, como sempre. -/

namespace Tabulean
open Lean Elab Term Meta

instance : ToExpr DType where
  toExpr
    | .bool => mkConst ``DType.bool
    | .int32 => mkConst ``DType.int32
    | .int8 => mkConst ``DType.int8
    | .int16 => mkConst ``DType.int16
    | .uint8 => mkConst ``DType.uint8
    | .uint16 => mkConst ``DType.uint16
    | .uint32 => mkConst ``DType.uint32
    | .uint64 => mkConst ``DType.uint64
    | .int64 => mkConst ``DType.int64
    | .float64 => mkConst ``DType.float64
    | .utf8 => mkConst ``DType.utf8
    | .float32 => mkConst ``DType.float32
    | .timestamp => mkConst ``DType.timestamp
    | .date => mkConst ``DType.date
    | .timestampMs => mkConst ``DType.timestampMs
    | .timestampNs => mkConst ``DType.timestampNs
    | .time => mkConst ``DType.time
    | .decimal p s _ => mkApp3 (mkConst ``DType.decimal) (toExpr p) (toExpr s)
      (mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``Decimal.Ok) (toExpr p) (toExpr s))
        (mkApp2 (mkConst ``Decimal.okDecidable) (toExpr p) (toExpr s)) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
    | .decimal128 p s _ => mkApp3 (mkConst ``DType.decimal128) (toExpr p) (toExpr s)
      (mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``Decimal128.Ok) (toExpr p) (toExpr s))
        (mkApp2 (mkConst ``Decimal128.okDecidable) (toExpr p) (toExpr s)) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
  toTypeExpr := mkConst ``DType

/-- `parquet_schema% "caminho"`: schema do arquivo, lido em tempo de compilação. -/
elab "parquet_schema% " path:str : term => do
  let p := path.getString
  let bs ← match ← (IO.FS.readBinFile p).toBaseIO with
    | .ok b => pure b
    | .error e => throwError "parquet_schema%: não consegui ler '{p}': {toString e}"
  match Parquet.readFooter bs with
  | .error e => throwError "parquet_schema%: '{p}' não parece Parquet válido: {e}"
  | .ok fm =>
    let (σ, _) := Parquet.schemaOfMeta fm
    let skip := Parquet.skippedColumns fm
    unless skip.isEmpty do
      logWarning m!"parquet_schema%: colunas ignoradas (tipo ainda não suportado): {skip}"
    return toExpr σ

end Tabulean
