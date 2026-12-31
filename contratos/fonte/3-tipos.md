# Nível 3: tipos

@modulos Tabulean.Timestamp Tabulean.Decimal Tabulean.Api.Calendar Tabulean.Compute.DateInt Tabulean.Proof.FloatKey

Os tipos de coluna (`DType`), o valor em Lean de cada um e como ele vira bytes.

**O que promete**: guardar um valor e lê-lo de volta dá o mesmo valor, em todos os tipos, inclusive `NaN` e `-0.0`.

**Não garantido pelo tipo**: um `Time` pode estar fora do dia (`Time.InDay`) e um `Decimal p s` pode ter mais de `p` dígitos (`Decimal.Fits`). São predicados à parte: as funções que criam esses valores os conferem, mas o construtor não.

## Os tipos

@def DType Prim Layout
@def DType.Val DType.prim Prim.layout DType.layout Layout.Store DType.Store

## Datas, horas e decimais

@def Timestamp TimeUnit Instant TimestampMs TimestampNs Date Time Time.InDay Decimal.Ok Decimal Decimal.Fits
@contrato Decimal.of := Decimal.of_spec
@contrato Decimal.ofUnits? := Decimal.ofUnits?_eq_some

O calendário: de um dia, contado de 1970, para ano, mês e dia, e de volta.

@def Timestamp.civil
@teorema Timestamp.civil_spec

## Valores e bytes

@def DType.load DType.canon
@contrato DType.build := DType.load_build
@contrato DType.gather := DType.load_gather

`canon` aparece nos enunciados dos níveis de baixo. Ele não muda nada:

@teorema DType.canon_id

## Definições de apoio

@apoio
