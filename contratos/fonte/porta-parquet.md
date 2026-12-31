# Porta: Parquet

@modulos Tabulean.Parquet Tabulean.ParquetSchema Tabulean.IO Tabulean.Thrift Tabulean.Api.Write Tabulean.Proof

**O que promete**: gravar um frame e ler os bytes de volta dá as mesmas linhas, com qualquer tipo de coluna, qualquer compressão e com ou sem dicionário. Precisa dos limites de tamanho de `WriteLimits` e de textos que cabem (`ColOK`).

**Provado à parte**: que os frames da biblioteca cumprem a parte dos textos (`DfWF`). Há um teorema por operação.

**Só testado**: que outros programas leem o que gravamos e que lemos o que eles gravam; `read`, `write` e as outras funções que tocam o disco, que só abrem o arquivo e chamam as versões sobre bytes.

A ida e volta tem uma guarda própria e mais rígida: `scripts/IdaEVolta.lean`.

## O que se pede do frame

@def Parquet.WriteOpts Parquet.WriteLimits

Os dois tamanhos são os do arquivo que o escritor de fato produz. Por isso dependem de todo o escritor, e o corpo deles não é mostrado nem congelado: uma compressão melhor muda o número, não a promessa.

@fronteira Parquet.footerSize Parquet.fileSize

@def Parquet.EachCol Parquet.ColOK
@teorema Parquet.ColOK_of_ne_utf8
@def Parquet.TextFits Parquet.DfWF

## Ida e volta

@contrato Parquet.writeBytes Parquet.readBytes := Parquet.read_write_all Parquet.read_write_wf Parquet.read_write_read
@contrato DataFrame.toParquetBytes := DataFrame.writeBytes_eq
@def Parquet.RoundTrips

## O que se lê é bem formado

@teorema Parquet.readBytes_wf

## Ler parte do arquivo

Só algumas colunas:

@teorema Parquet.readBytes_sub

Só os blocos que podem interessar a um filtro. A hipótese `StatsCorrect` é sobre o arquivo: as estatísticas dele são verdadeiras. Ela fala do rodapé como o leitor o entende:

@def Parquet.StatsCorrect
@fronteira Parquet.readFooter

@contrato Parquet.readWhereBytes := Parquet.readWhereBytes_filter
@contrato Parquet.readChunksBytes := Parquet.readBytes_chunks
@contrato Parquet.readChunksWhereBytes := Parquet.readWhereBytes_chunks

## As operações conservam os textos bem formados

@teorema Parquet.dfWF_ofRows Parquet.dfWF_select Parquet.dfWF_withColumns Parquet.dfWF_filterE Parquet.dfWF_slice Parquet.dfWF_head' Parquet.dfWF_tail Parquet.dfWF_dropNulls Parquet.dfWF_dropNullsIn Parquet.dfWF_sort Parquet.dfWF_topK Parquet.dfWF_bottomK Parquet.dfWF_rename Parquet.dfWF_drop Parquet.dfWF_dropMany Parquet.dfWF_selectCols Parquet.dfWF_withRowIndex Parquet.dfWF_unique Parquet.dfWF_unpivot Parquet.dfWF_vstack Parquet.dfWF_concat Parquet.dfWF_join Parquet.dfWF_joinWith Parquet.dfWF_fullJoin Parquet.dfWF_crossJoin Parquet.dfWF_semiJoin Parquet.dfWF_antiJoin Parquet.dfWF_agg Parquet.dfWF_aggAll Parquet.dfWF_valueCounts Parquet.dfWF_withWindows Parquet.dfWF_collect Parquet.dfWF_run

## Definições de apoio

@apoio
