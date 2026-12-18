import Tabulean.Parquet

/-! # Schema de um arquivo Parquet, em execução

Separado de `Tabulean/ParquetSchema.lean`, que traz a macro `parquet_schema%` e importa o compilador do Lean. -/

namespace Tabulean.Parquet

/-- Colunas suportadas (na ordem do arquivo) e nomes das que ficaram de fora. -/
def schemaOfMeta (fm : FileMeta) : Schema × List String :=
  fm.leaves.toList.foldr (fun l (σ, skip) =>
    match l.readable? with
    | some t => if l.nested || l.rep == 2 then (σ, l.name :: skip) else ((l.name, t) :: σ, skip)
    | none => (σ, l.name :: skip)) ([], [])

/-- As colunas deixadas de fora, com o tipo que têm no arquivo. -/
def skippedColumns (fm : FileMeta) : List String :=
  fm.leaves.toList.filterMap fun l =>
    if l.readable?.isSome && !l.nested && l.rep != 2 then none
    else some s!"{l.name} ({l.typeName}{if l.nested || l.rep == 2 then ", aninhada" else ""})"

end Tabulean.Parquet
