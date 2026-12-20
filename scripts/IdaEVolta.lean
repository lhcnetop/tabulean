import Tabulean
import Lean

/-! # Guarda da ida e volta do Parquet

uso, na raiz do repositório e depois de `lake build`: `lake env lean scripts/IdaEVolta.lean`

`read_write_all` diz que gravar e ler um dataframe devolve as mesmas linhas, para todo tipo de coluna. Este script falha
(código de saída 1) se:
1. `read_write_all` ou a guarda `ColOK_of_ne_utf8` dependerem de um axioma além de `propext`, `Classical.choice` e `Quot.sound`;
2. o enunciado de um deles, ou do que eles supõem (`WriteLimits`, `ColOK`, `TextOK`, `PageText`), não for o que está em
   `scripts/ida-e-volta.txt`. Assim uma hipótese nova, ou um tipo tirado de `ColOK`, não passa sem que o arquivo de
   referência mude no mesmo PR, à vista de quem revisa.

Para atualizar a referência depois de mudar um enunciado de propósito:
`IDA_E_VOLTA_ATUALIZA=1 lake env lean scripts/IdaEVolta.lean` -/

open Lean Meta Elab Command

namespace IdaEVolta

def permitidos : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def teoremas : List Name := [``Tabulean.Parquet.read_write_all, ``Tabulean.Parquet.ColOK_of_ne_utf8]

/-- O que os teoremas supõem: definições (com o corpo) e estruturas (com os campos). -/
def suposicoes : List Name :=
  [``Tabulean.Parquet.WriteLimits, ``Tabulean.Parquet.ColOK, ``Tabulean.Parquet.TextOK, ``Tabulean.Parquet.PageText]

def referencia : System.FilePath := "scripts/ida-e-volta.txt"

/-- O enunciado de `c` como texto: o tipo, o corpo de uma definição e os campos de uma estrutura. -/
def enunciado (c : Name) : MetaM String := do
  let env ← getEnv
  let some info := env.find? c | throwError "{c} não existe"
  let mut s := s!"{c} : {← ppExpr info.type}\n"
  if let .defnInfo d := info then
    s := s ++ s!"  := {← ppExpr d.value}\n"
  if let some si := getStructureInfo? env c then
    let ctor := getStructureCtor env c
    s := s ++ s!"  campos {si.fieldNames.toList}\n  {ctor.name} : {← ppExpr ctor.type}\n"
  return s

def axiomas (c : Name) : MetaM (List Name) := do
  let a ← collectAxioms c
  return (a.toList.map toString |>.mergeSort (· ≤ ·)).map String.toName

run_cmd liftTermElabM do
  let mut texto := ""
  let mut erros : Array String := #[]
  for c in teoremas do
    let a ← axiomas c
    texto := texto ++ s!"axiomas de {c}: {a}\n"
    for x in a do
      unless permitidos.contains x do erros := erros.push s!"{c} depende de {x}"
  texto := texto ++ "\n"
  for c in teoremas ++ suposicoes do
    texto := texto ++ (← enunciado c) ++ "\n"
  if (← IO.getEnv "IDA_E_VOLTA_ATUALIZA").isSome then
    IO.FS.writeFile referencia texto
    logInfo m!"{referencia} atualizado"
  let guardado := (← IO.FS.readFile referencia).replace "\r\n" "\n"
  if guardado != texto then
    erros := erros.push s!"o enunciado mudou; confira e, se a mudança é de propósito, rode \
      `IDA_E_VOLTA_ATUALIZA=1 lake env lean scripts/IdaEVolta.lean`.\n--- {referencia}\n{guardado}\n--- agora\n{texto}"
  if erros.isEmpty then
    logInfo m!"ok: {teoremas} só dependem de {permitidos}, e os enunciados são os de {referencia}"
  else
    logError m!"{"\n".intercalate erros.toList}"

end IdaEVolta
