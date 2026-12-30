import Tabulean
import Tabulean.Dyn
import Lean

/-! # Inventário dos usos de tarefas

uso, na raiz do repositório e depois de `lake build`: `lake env lean scripts/Tarefas.lean`

A tabela `usos` diz, para cada função da biblioteca que cria tarefas, quantas criações ela tem no código, a forma dela no
modelo de `Proof/ConcShapes.lean` (sem corrida, e o mesmo resultado em qualquer escalonador) e o teorema que liga o
resultado ao de uma thread. Falha (código de saída 1) se:
1. uma função criar tarefas e não estiver na tabela, ou criar mais ou menos tarefas do que a tabela diz;
2. uma linha da tabela não tiver mais uso, ou um teorema dela não existir ou não depender da função;
3. a biblioteca usar outra forma de concorrência ou memória compartilhada alterável (`IO.asTask`, `IO.Promise`, `IO.mkRef`, …).

Quem acrescenta um uso escolhe a forma, prova o teorema do resultado e põe a linha na tabela. -/

open Lean

namespace Tarefas

/-- O que se sabe do resultado, comparado com o de uma thread. -/
inductive Resultado
  /-- O teorema diz o resultado da função sem falar no número de tarefas. -/
  | igual (teorema : Name)
  /-- A função só dá um palpite. Quem chama confere antes de usar, e o teorema é o da operação, que vale para todo número de tarefas. -/
  | conferido (teorema : Name)
  /-- Com o mesmo número de tarefas, sempre o mesmo resultado; não há teorema que o compare com o de uma thread. -/
  | semTeorema (motivo : String)

structure Uso where
  funcao : Name
  criacoes : Nat
  forma : Name
  resultado : Resultado

open Tabulean Conc in
def usos : List Uso := [
  -- a forma geral
  ⟨``parCombine, 1, ``parCombine_yields, .igual ``parCombine_eq⟩,
  ⟨``lanes, 2, ``lanes_yields, .igual ``lanes_get⟩,
  ⟨``Column.catT?, 2, ``Graph.spec, .igual ``Column.catT?_eq⟩,
  -- uma tarefa por coluna
  ⟨``Cols.gatherT, 1, ``gatherT_yields, .igual ``Cols.gatherT_eq⟩,
  ⟨``Cols.takeFn, 1, ``eachCol_yields, .igual ``Cols.row_takeFn⟩,
  ⟨``Cols.takeEach, 1, ``eachCol_yields, .igual ``Cols.row_takeEach⟩,
  ⟨``Cols.takeOpt, 1, ``eachCol_yields, .igual ``Cols.row_takeOpt⟩,
  ⟨``Cols.repeatEach, 1, ``eachCol_yields, .igual ``Cols.row_repeatEach⟩,
  ⟨``Cols.range, 1, ``eachCol_yields, .igual ``Cols.row_range⟩,
  ⟨``Cols.cat, 1, ``eachCol_yields, .igual ``Cols.rows_cat⟩,
  ⟨``Cols.unpivotCat, 2, ``eachCol_yields, .igual ``Cols.rows_unpivotCat⟩,
  -- n tarefas e junção em ordem
  ⟨``Parts.foldB, 1, ``forkJoin_yields, .igual ``Parts.get_foldB⟩,
  ⟨``Parts.sumP, 1, ``forkJoin_yields, .igual ``Parts.get_sumP⟩,
  ⟨``Chain.firsts, 1, ``forkJoin_yields, .igual ``Chain.firsts_spec⟩,
  ⟨``GAgg.partTabs, 1, ``forkJoin_yields, .igual ``GAggRep.build_spec⟩,
  ⟨``Parquet.encodeGroups, 1, ``forkJoin_yields, .igual ``Parquet.encodeGroups_eq⟩,
  ⟨``allT, 1, ``forkJoin_yields, .conferido ``DataFrame.toRows_sort⟩,
  ⟨``Parts.candidatos, 1, ``forkJoin_yields, .conferido ``GroupBy.toRows_agg⟩,
  ⟨``GroupFind.build, 2, ``forkJoin_yields, .conferido ``GroupBy.toRows_agg⟩,
  ⟨``Dyn.Wire.mapT, 1, ``forkJoin_yields, .igual ``Dyn.Wire.mapT_eq⟩,
  -- `group_by` durante a leitura: uma tarefa por pedaço ou por agregação, e a próxima janela enquanto a atual entra no estado
  ⟨``AggStream.partAll, 1, ``forkJoin_yields, .igual ``AggStream.streamAgg_spec⟩,
  ⟨``AggStream.pushAggs, 1, ``forkJoin_yields, .igual ``AggStream.streamAgg_spec⟩,
  ⟨``AggStream.prepare, 1, ``forkJoin_yields, .igual ``AggStream.streamAgg_spec⟩,
  ⟨``AggStream.streamGo, 1, ``Graph.spec, .igual ``AggStream.streamAgg_spec⟩,
  ⟨``AggStream.streamAgg, 1, ``Graph.spec, .igual ``AggStream.streamAgg_spec⟩,
  -- duas levas
  ⟨``Radix.sortPairs, 2, ``twoPhase_yields, .conferido ``DataFrame.toRows_sort⟩,
  ⟨``Split.plan, 1, ``twoPhase_yields, .conferido ``Split.run_ok⟩,
  -- leitura de Parquet
  ⟨``Parquet.spawnIf, 1, ``pages_yields, .igual ``Parquet.spawnIf_get⟩,
  ⟨``Parquet.fragTask, 2, ``pages_yields, .igual ``Parquet.fragTask_get⟩,
  ⟨``Parquet.columnTask, 4, ``pages_yields, .igual ``Parquet.columnTask_eq⟩]

/-- As formas de criar tarefas que o modelo cobre. -/
def criadoras : List Name := [``Task.spawn, ``Task.map, ``Task.bind, ``Task.mapList]

/-- Do tipo `Task`, o que não cria tarefa. -/
def inofensivas : List Name := [``Task, ``Task.pure, ``Task.get, ``Task.Priority, ``Task.Priority.default]

/-- Outra concorrência, ou memória alterável que duas tarefas podem dividir. Vale para a biblioteca, não para as macros. -/
def proibida (c : Name) : Bool :=
  ((`Task).isPrefixOf c && !criadoras.contains c && !inofensivas.contains c) ||
  ["asTask", "mapTask", "bindTask", "mapTasks", "Promise", "Mutex", "Condvar", "Channel", "mkRef", "ofRef", "toRef"].any fun s =>
    c.components.any fun p => (p.toString.splitOn s).length > 1

/-- As criações de tarefas em `e`. Termos iguais contam uma vez: o elaborador repete alguns, e o compilador os junta. -/
partial def criacoes (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if let .const d _ := e.getAppFn then
    if criadoras.contains d then modify (·.insert e)
  match e with
  | .app .. =>
    for a in e.getAppArgs do criacoes a
    unless e.getAppFn.isConst do criacoes e.getAppFn
  | .lam _ t b _ | .forallE _ t b _ => criacoes t; criacoes b
  | .letE _ _ v b _ => criacoes v; criacoes b
  | .mdata _ e | .proj _ _ e => criacoes e
  | _ => pure ()

def conta (e : Expr) : Nat := ((criacoes e).run {}).run.2.size

/-- A função do código: o compilador guarda a recursiva em auxiliares (`f._f`, `f._unsafe_rec`, …). -/
def doCodigo : Name → Name
  | .str p s => if s.startsWith "_" && !p.isAnonymous && p != `Tabulean then doCodigo p else .str p s
  | c => c

/-- A prova ou o enunciado de `t` passa por `alvo`? -/
partial def alcanca (env : Environment) (alvo : Name) (t : Name) : StateM NameSet Bool := do
  if t == alvo then return true
  if (← get).contains t then return false
  modify (·.insert t)
  let some i := env.find? t | return false
  let us := i.type.getUsedConstants ++ (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
  for u in us do
    if ← alcanca env alvo u then return true
  return false

run_cmd
  let env ← getEnv
  let mut erros : Array String := #[]
  let mut achados : Std.HashMap Name Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Tabulean).isPrefixOf m && !(`Tabulean.Proof).isPrefixOf m do continue
    for c in d.constNames do
      let some i := env.find? c | continue
      if i matches .thmInfo _ then continue
      let some v := i.value? (allowOpaque := true) | continue
      let us := v.getUsedConstants
      for u in us do
        if proibida u then erros := erros.push s!"{c} usa `{u}`: o modelo de Proof/ConcMachine.lean não cobre isso"
      if us.any criadoras.contains then
        let f := doCodigo c
        achados := achados.insert f (max (conta v) (achados.getD f 0))
  for (f, n) in achados do
    match usos.find? (·.funcao == f) with
    | none => erros := erros.push s!"{f} cria tarefas e não está em scripts/Tarefas.lean"
    | some u => unless u.criacoes == n do erros := erros.push s!"{f} tem {n} criações de tarefas; a tabela diz {u.criacoes}"
  for u in usos do
    unless achados.contains u.funcao do erros := erros.push s!"{u.funcao} está na tabela, mas não cria tarefas"
    unless env.find? u.forma matches some (.thmInfo _) do erros := erros.push s!"{u.forma} não é um teorema"
    match u.resultado with
    | .igual t | .conferido t =>
      if !(env.find? t matches some (.thmInfo _)) then erros := erros.push s!"{t} não é um teorema"
      else if !((alcanca env u.funcao t).run' {}).run then erros := erros.push s!"{t} não fala de {u.funcao}"
    | .semTeorema _ => pure ()
  if erros.isEmpty then
    let sem := usos.filter (·.resultado matches .semTeorema _)
    logInfo m!"ok: {usos.length} funções criam tarefas; sem teorema de igualdade com uma thread: {sem.map (·.funcao)}"
  else
    logError m!"{erros.size} problemas:\n{"\n".intercalate erros.toList}"

end Tarefas
