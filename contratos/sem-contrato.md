# Operações sem contrato

Funções públicas que não têm teorema dizendo o que fazem, com o motivo. Uma operação nova sem contrato só passa no CI se for escrita à mão em [fonte/sem-contrato.txt](fonte/sem-contrato.txt), e isso aparece no PR. Quando ganha contrato, a linha tem de sair.

**Só mostra texto: não há o que provar além do formato** (10)

`Expr.toStr`, `Expr.instToString`, `AggExpr.instToString`, `WinExpr.instToString`, `DataFrame.schemaString`, `DataFrame.show'`, `PlanOf.explain`, `PlanOf.explainAux`, `PlanOf.path`, `instExplainSrcDataFrame`

**Toca o disco: abre ou grava o arquivo e chama a versão sobre bytes, que tem contrato. Só testado** (8)

`Parquet.read`, `Parquet.readChunks`, `Parquet.readWhere`, `Parquet.readChunksWhere`, `Parquet.schemaOf`, `Parquet.write`, `DataFrame.writeParquet`, `PlanOf.collectIO`

**Transforma a falha de `Contract.check`, que tem contrato, em erro de `IO`** (1)

`Contract.checkIO`

**Falta o teorema: a função é pública e nenhum enunciado diz o que ela dá. Só testado, ou nem isso** (11)

`DataFrame.head`, `DataFrame.sortBy`, `DataFrame.withColumn`, `DataFrame.withArray`, `DataFrame.describe`, `DataFrame.describeStats`, `DataFrame.nullCounts`, `Column.nullCount`, `Parquet.schemaOfMeta`, `Parquet.skippedColumns`, `Expr.columns`

**Peça interna com teorema próprio, que diz que ela dá o mesmo que a operação pública ou o que a prova desta usa** (52)

`DataFrame.takeT`, `DataFrame.selIdxF`, `DataFrame.sortByF`, `Column.mapF`, `Column.zipWithF`, `DataFrame.selIdxT`, `DataFrame.filterIdxT`, `DataFrame.filterMaskT`, `DataFrame.filterBy`, `DataFrame.filterSel`, `DataFrame.takeFn`, `DataFrame.takeArr`, `DataFrame.keepBits`, `DataFrame.takePicked`, `DataFrame.takeRange`, `DataFrame.takeSel`, `DataFrame.takeRows`, `Expr.evalP`, `Expr.evalAll`, `Expr.evalO`, `Expr.evalBlock`, `Expr.evalV`, `Expr.lower`, `Expr.isTrue`, `DataFrame.sortMerge`, `DataFrame.sortHead`, `DataFrame.sortTop`, `DataFrame.sortPicked?`, `DataFrame.SortKey.col`, `DataFrame.SortKey.upTo`, `DataFrame.SortKey.lower`, `DataFrame.uniqueT`, `selRows`, `DataFrame.joinT`, `DataFrame.joinOne`, `DataFrame.joinList`, `DataFrame.semiAntiT`, `DataFrame.semiAntiRows`, `DataFrame.crossJoinT`, `DataFrame.fullJoinT`, `DataFrame.joinWithT`, `StrExpr.sliceStr`, `Timestamp.marchDay`, `Timestamp.ofMarchDay`, `Timestamp.yearStart`, `WinExpr.whole`, `WinExpr.fast`, `WinExpr.evalArr`, `ScanPlan.pruneE`, `ScanPlan.loadSkip`, `Parquet.readGroups`, `Parquet.statsCheck`

**Peça interna sem teorema próprio: ou carrega a prova no tipo, ou a prova está na da operação pública que a usa** (35)

`DataFrame.sortLe`, `DataFrame.groupLen`, `DataFrame.groupAgg`, `DataFrame.topCut`, `DataFrame.SortKey.plain`, `Expr.isNanK`, `Expr.floatK`, `Expr.truncF`, `Expr.wide`, `Expr.textBytes`, `Expr.uses`, `readTab`, `findTab`, `readLen`, `grpRows`, `ColsReader`, `Pass`, `findPass`, `AggExpr.fast`, `AggExpr.whole`, `AggExpr.perGroup`, `AggExpr.cut`, `AggExpr.winKern`, `GroupBy.minParRows`, `GroupBy.aggHash`, `GroupBy.aggKernel`, `GroupBy.aggCoded`, `GroupBy.aggWith`, `GroupBy.aggBy`, `GroupBy.Output`, `DataFrame.innerOne`, `DataFrame.partner`, `DataFrame.joinTasks`, `Timestamp.marchYear`, `Parquet.finishGroup`

