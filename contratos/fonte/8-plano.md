# Nível 8: plano lazy

@modulos Tabulean.Api.Lazy Tabulean.Api.Scan Tabulean.Api.ScanCols Tabulean.Api.ScanSkip Tabulean.Api.ScanStats Tabulean.Api.ScanStream Tabulean.Api.Narrow Tabulean.Api.Picked Tabulean.Api.PickedSort Tabulean.Api.PickPar

Um plano é uma árvore de operações que ainda não rodou. `denote` diz as linhas que ele deve dar, com as mesmas definições do [nível 7](7-operacoes.md).

**O que promete**: rodar o plano, otimizado ou não, dá exatamente as linhas de `denote`.

**Com uma hipótese**: num plano que lê Parquet, pular blocos pelas estatísticas só é certo se as estatísticas do arquivo são verdadeiras (`StatsCorrect`). A biblioteca não confere as de um arquivo alheio.

**Só testado**: `collectIO` (abre os arquivos e chama `exec`), a leitura em blocos dentro dele e o texto de `explain`.

## O que é

@def PlanOf Plan PlanOf.Grouped

## O que significa

@def PlanOf.denote

## O que promete

@contrato PlanOf.collect := PlanOf.toRows_collect
@contrato PlanOf.run := PlanOf.toRows_run
@contrato PlanOf.optimize := PlanOf.denote_optimize PlanOf.collect_optimize
@contrato PlanOf.pushFilter := PlanOf.denote_pushFilter
@contrato PlanOf.picked := PlanOf.toRows_picked

## Montar um plano

@def DataFrame.lazy PlanOf.withColumns PlanOf.head PlanOf.Grouped.agg
@contrato PlanOf.groupBy := PlanOf.denote_groupBy
@teorema PlanOf.denote_agg

## Planos que leem Parquet

`Files` faz o papel do disco: de um caminho, os bytes. `denote` lê os arquivos inteiros e aplica o plano.

@def ScanPlan scanParquet Files ScanPlan.denote ScanPlan.Implements

O que se executa: lê só as colunas usadas e pula os blocos que o filtro exclui.

@contrato ScanPlan.exec := ScanPlan.exec_spec
@contrato ScanPlan.runWith := ScanPlan.runWith_implements
@contrato ScanPlan.runCols := ScanPlan.runCols_implements
@contrato ScanPlan.prune := ScanPlan.denote_prune
@contrato ScanPlan.runSkip := ScanPlan.runSkip_spec
@contrato Expr.mayPass := Expr.safe_mayPass

## Definições de apoio

@apoio
