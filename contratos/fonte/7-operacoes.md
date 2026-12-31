# Nível 7: operações

@modulos Tabulean.Api

Cada operação de tabela tem um teorema da mesma forma: as linhas do resultado (`toRows`), escritas com funções de lista (`map`, `filter`, `take`…) sobre as linhas da entrada.

**O que promete**: o resultado exato, inclusive a ordem das linhas, a menos que o enunciado diga outra coisa. Uma hipótese no enunciado, como `h : … ≤ maxRows`, é um caso em que a promessa não vale.

**Só testado**: `describe` e `nullCounts`, e as funções antigas `head`, `sortBy`, `withColumn` e `withArray`. Veja [sem-contrato.md](sem-contrato.md).

## Escolher linhas

@contrato DataFrame.filterE := DataFrame.toRows_filterE DataFrame.toRows_filterE_filterE
@contrato DataFrame.slice := DataFrame.toRows_slice
@contrato DataFrame.head' := DataFrame.toRows_head'
@contrato DataFrame.tail := DataFrame.toRows_tail
@contrato DataFrame.dropNulls := DataFrame.toRows_dropNulls
@contrato DataFrame.dropNullsIn := DataFrame.toRows_dropNullsIn

## Escolher e criar colunas

@def Exprs Exprs.evalRow
@contrato DataFrame.select := DataFrame.toRows_select
@contrato DataFrame.withColumns := DataFrame.toRows_withColumns
@contrato DataFrame.selectCols := DataFrame.toRows_selectCols
@contrato DataFrame.drop := DataFrame.toRows_drop
@contrato DataFrame.dropMany := DataFrame.toRows_dropMany
@contrato DataFrame.rename := DataFrame.toRows_rename
@contrato DataFrame.withRowIndex := DataFrame.toRows_withRowIndex
@contrato DataFrame.castExact := DataFrame.castExact_ok
@contrato Expr.castLoses := Expr.holds_castLoses

## Ordenar

@def DataFrame.SortKey DataFrame.asc DataFrame.desc DataFrame.SortKey.leRows
@contrato DataFrame.sort := DataFrame.toRows_sort DataFrame.sort_perm DataFrame.sort_pairwise
@def DataFrame.TopKey DataFrame.key
@contrato DataFrame.topK := DataFrame.toRows_topK
@contrato DataFrame.bottomK := DataFrame.toRows_bottomK

## Agrupar

@def GroupBy Aggs Aggs.eval DataFrame.groupBy
@contrato GroupBy.agg := GroupBy.toRows_agg GroupBy.nrows_agg_le GroupBy.agg_len_total GroupBy.agg_sum_total
@contrato DataFrame.agg := DataFrame.toRows_agg'
@contrato DataFrame.groupByE := DataFrame.toRows_groupByE
@contrato DataFrame.unique := DataFrame.toRows_unique
@contrato DataFrame.valueCounts := DataFrame.toRows_valueCounts
@contrato DataFrame.countFrame := DataFrame.toRows_countFrame

## Juntar tabelas

Chave nula não casa, a não ser quando se pede.

@def JoinHow JoinOn DataFrame.joinListOn
@contrato DataFrame.join := DataFrame.toRows_joinOn DataFrame.nrows_joinOn_left DataFrame.nrows_join_left DataFrame.nrows_join_inner
@contrato DataFrame.semiJoin := DataFrame.toRows_semiJoinOn DataFrame.toRows_semiJoinNulls
@contrato DataFrame.antiJoin := DataFrame.toRows_antiJoinOn DataFrame.toRows_antiJoinNulls
@def DataFrame.fullJoinList DataFrame.crossJoinList JoinStrategy DataFrame.joinWithList
@contrato DataFrame.fullJoin := DataFrame.toRows_fullJoin
@contrato DataFrame.crossJoin := DataFrame.toRows_crossJoin DataFrame.nrows_crossJoin
@contrato DataFrame.joinWith := DataFrame.toRows_joinWith

## Empilhar e virar

@contrato DataFrame.vstack := DataFrame.toRows_vstack
@contrato DataFrame.concat := DataFrame.toRows_concat DataFrame.toRows_concat'
@contrato DataFrame.unpivot := DataFrame.toRows_unpivot

## Janelas

@def Wins Wins.evalAt
@contrato DataFrame.withWindows := DataFrame.toRows_withWindows

## Regras sobre os dados

Uma tabela conferida uma vez carrega a prova: `Checked σ P` é um frame com a prova de `P`.

@def Checked AllRows Checked.allRows? Checked.expr? Checked.keyUnique? Checked.filterE Checked.sort Checked.head'
@teorema AllRows.filterE AllRows.sort AllRows.slice AllRows.tail allRows_filterE
@def Rule Rule.expr Rule.notNull Rule.between Rule.unique Rule.subset DataFrame.KeyUnique
@def Contract Contract.Holds Violation
@contrato Contract.violations := Contract.violations_eq_nil
@contrato Contract.check := Contract.check_isOk

## Definições de apoio

@apoio
