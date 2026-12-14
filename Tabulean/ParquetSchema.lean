import Lean
import Tabulean.Parquet

/-! `parquet_schema% "arquivo.parquet"`: o `Schema` de um arquivo Parquet, lido **em tempo de
compilação**.

```lean
abbrev Taxi := parquet_schema% "testdata/taxi.parquet"
def main : IO Unit := do
  let df ← Parquet.read Taxi "testdata/taxi.parquet"
  IO.println (df.col "fare_amount").count     -- nome checado pelo compilador
```

* O caminho é relativo ao diretório onde o Lean roda (a raiz do pacote, com `lake build`).
* Colunas de tipo ainda não suportado (DECIMAL, DATE, `uint32`, TIMESTAMP que não seja em
  microssegundos, INT96, aninhadas…) ficam de fora, com um aviso de compilação que diz o nome e o
  tipo de cada uma. Usá-las depois não compila, porque não estão no schema.
* O arquivo é lido de novo a cada elaboração; se ele mudar, recompile o módulo.
* Em runtime, `Parquet.read` confere nomes e tipos contra o schema, como sempre. -/

namespace Tabulean
open Lean Elab Term Meta

instance : ToExpr DType where
  toExpr
    | .bool => mkConst ``DType.bool
    | .int32 => mkConst ``DType.int32
    | .int64 => mkConst ``DType.int64
    | .float64 => mkConst ``DType.float64
    | .utf8 => mkConst ``DType.utf8
    | .float32 => mkConst ``DType.float32
    | .timestamp => mkConst ``DType.timestamp
  toTypeExpr := mkConst ``DType

namespace Parquet

/-- Colunas suportadas (na ordem do arquivo) e nomes das que ficaram de fora. -/
def schemaOfMeta (fm : FileMeta) : Schema × List String :=
  fm.leaves.toList.foldr (fun l (σ, skip) =>
    match l.dtype? with
    | some t => if l.nested || l.rep == 2 then (σ, l.name :: skip) else ((l.name, t) :: σ, skip)
    | none => (σ, l.name :: skip)) ([], [])

/-- As colunas deixadas de fora, com o tipo que têm no arquivo. -/
def skippedColumns (fm : FileMeta) : List String :=
  fm.leaves.toList.filterMap fun l =>
    if l.dtype?.isSome && !l.nested && l.rep != 2 then none
    else some s!"{l.name} ({l.typeName}{if l.nested || l.rep == 2 then ", aninhada" else ""})"

end Parquet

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
