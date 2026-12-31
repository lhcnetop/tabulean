# Nível 5: tabela

@modulos Tabulean.DataFrame Tabulean.Api.Core Tabulean.Api.Schema Tabulean.Api.Syntax Tabulean.Api.Take Tabulean.Api.TakeFrame Tabulean.Api.TakeRange

Um `DataFrame σ` são colunas com o mesmo número de linhas. O esquema `σ`, com nomes e tipos, faz parte do tipo: pedir uma coluna que não existe não compila.

**O que significa**: `df.toRows`, a lista das linhas. Todos os contratos de operação do [nível 7](7-operacoes.md) são igualdades entre listas de linhas.

**Garantido pelo tipo**: nomes e tipos das colunas; todas com `nrows` linhas; o número de linhas cabe na memória (`small`).

**Não garantido pelo tipo**: nomes diferentes. `Schema.Distinct` é exigido só onde faz falta, como ao gravar.

## O que é

@def Schema Schema.Distinct Row Cols DataFrame

## O que significa

@def Cols.row DataFrame.row DataFrame.toRows DataFrame.col
@teorema DataFrame.length_toRows DataFrame.row_get

## Criar a partir de linhas

@def DataFrame.maxRows Row.canon
@contrato DataFrame.ofRowFn := DataFrame.toRows_ofRowFn
@contrato DataFrame.ofRows := DataFrame.toRows_ofRows
@def DataFrame.as DataFrame.empty DataFrame.shape DataFrame.columnNames DataFrame.eval

## Escolher linhas

@contrato DataFrame.take := DataFrame.row_take DataFrame.toRows_take
@contrato DataFrame.filter := DataFrame.toRows_filter
@contrato DataFrame.filterMask := DataFrame.filterMask_spec

## Achar uma coluna pelo nome

@def Idx Row.getIdx Cols.getIdx HasIdx HasCol

## Igualdade de linhas

Nulo é igual a nulo, `NaN` é igual a `NaN`, e `-0.0` é igual a `0.0`. Agrupamentos e `unique` usam esta igualdade.

@def Row.beq

## Definições de apoio

@apoio
