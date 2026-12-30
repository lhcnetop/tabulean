# Nível 4: coluna

@modulos Tabulean.Column Tabulean.StrBuf Tabulean.Ops Tabulean.Proof.ParquetTextWF Tabulean.Proof.ParquetTextExpr

Uma coluna são duas coisas: os valores (`data`) e, se ela pode ter nulos, um bit por linha dizendo quais valem (`valid`).

**Garantido pelo tipo**: a coluna tem `n` valores do seu tipo e, se há bits de validade, um por linha.

**Provado à parte**: que uma coluna de texto é bem formada (`TextWF`). O tipo `Column .utf8` não promete posições em ordem nem UTF-8 válido. A biblioteca prova isso para as colunas que ela cria e o exige na ida e volta do Parquet.

**Não garantido por nenhum dos dois**: num dicionário, um código pode estar fora do dicionário (a linha vale `""`), e uma coluna `boxed` pode ter menos textos que linhas (as que faltam valem `""`). Ler continua seguro.

**Só testado**: `Column.nullCount`.

## Um contrato por tipo de coluna

A regra do nulo é a mesma em todos os tipos, por isso não está na tabela: a linha é nula se `valid` existe e o bit dela é 0; o valor que está em `data` nessa linha não é lido por `get`. Sem `valid`, nenhuma linha é nula. `canon` nunca muda o valor (`DType.canon_id`, no [nível 3](3-tipos.md)): em `float32` e `float64` ele é a passagem pelos bits.

@tipos

## O que é

@def Column StrBuf TextBuf.AllDistinct

## O que significa

`c.get i` é o valor da linha `i`, ou `none` se ela é nula. É só por ele que os níveis de cima falam de uma coluna.

@def Column.get Column.validAt StrBuf.load

## O que promete

Criar uma coluna e ler a linha `i` dá o valor `i`:

@contrato Column.ofFn := Column.get_ofFn
@contrato Column.ofFnDense := Column.get_ofFnDense

Escolher linhas, repetidas ou não, em qualquer ordem:

@contrato Column.gather := Column.get_gather

Aplicar uma função a cada valor não nulo:

@contrato Column.map := Column.get_map

@def Column.zipWith Column.toList Column.ofArray Column.ofArrayDense

O bit de um filtro: nulo conta como falso.

@contrato Column.maskAt := Column.maskAt_eq

### Texto com dicionário

Trocar o dicionário pelos textos, ou montar o layout Arrow, não muda nenhuma linha:

@contrato StrBuf.toPlain := StrBuf.load_toPlain
@contrato StrBuf.text? := StrBuf.load_text?

## Provado à parte: textos bem formados

@def Parquet.TextWF Parquet.UsedOK Parquet.ColWF
@teorema Parquet.colWF_ofFn Parquet.colWF_ofFnDense Parquet.colWF_gather

As operações de tabela conservam a boa formação: os teoremas `dfWF_…`, em [porta-parquet.md](porta-parquet.md).

## Definições de apoio

@apoio
