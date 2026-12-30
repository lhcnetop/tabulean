import Tests.ApiBench.Calibra
import Tests.ApiBench.Comum
import Tests.ApiBench.H2O
import Tests.ApiBench.ParquetSint
import Tests.ApiBench.Tpch
open Tabulean DataFrame

/-! Tempos da API pública, para `scripts/bench.py` comparar com o polars.

`api-bench trips.parquet zones.parquet f32.parquet [reps]` imprime uma linha `consulta;modo;ms;linhas;soma` por
consulta e modo da API (`medirModos`, em `Tests/ApiBench/Comum.lean`): o melhor tempo de até `reps` repetições (para antes se passar de 4 s) e duas medidas do
resultado, que o script confere com as do polars. `LEAN_NUM_THREADS` limita as tarefas, e
`API_BENCH_SO=rank,sort` mede só essas consultas.

`api-bench --text short.parquet long.parquet [reps]` mede as funções de dois textos, com os arquivos de `scripts/bench_text.py`.

Só entra aqui o que um usuário chamaria. A exceção é o modo `teto`: um kernel de `Tabulean/Compute` que já faz a consulta
numa passada, para mostrar quanto falta ligar na API. Ele não conta como tempo do Tabulean.

`api-bench h2o PASTA 1e7 [reps]` mede as consultas de `Tests/ApiBench/H2O.lean`, `api-bench parquet PASTA -
[reps]`, as de `Tests/ApiBench/ParquetSint.lean`, e `api-bench tpch PASTA sf1 [reps]`, as de `Tests/ApiBench/Tpch.lean`.

Com `API_BENCH_MEM`, cada consulta roda uma vez e espera o processo que mede a memória: veja `scripts/bench_mem.py`. -/

abbrev Trips : Schema :=
  [("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("passenger_count", .float64),
   ("trip_distance", .float64), ("store_and_fwd_flag", .utf8), ("PULocationID", .int64),
   ("DOLocationID", .int64), ("fare_amount", .float64), ("tip_amount", .float64), ("total_amount", .float64)]

abbrev Zones : Schema := [("PULocationID", .int64), ("borough", .int64)]

/-- A mesma tabela, com o nome da zona: saída de texto no `join`. -/
abbrev Nomes : Schema := [("PULocationID", .int64), ("zone", .utf8)]

/-- Começo e fim de cada viagem. -/
abbrev Horas : Schema := [("tpep_pickup_datetime", .timestamp), ("tpep_dropoff_datetime", .timestamp)]

abbrev Regioes : Schema := [("PULocationID", .int64), ("regiao", .utf8)]

/-- Linhas, e em quantas delas `mx` é igual a `v`. -/
def contaMx {σ : Schema} (v : String) [HasIdx σ "mx" .utf8] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (df.filterE (col "mx" ==. lit v)).nrows.toFloat)

/-- Linhas, e em quantas delas `k` é verdadeiro, 64 por vez. Só para colunas sem nulos: o valor guardado num nulo também conta. -/
def contaB {σ : Schema} [HasCol σ "k" .bool] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (Tabulean.IO.K.popcount (df.col "k").data.bytes df.nrows).toFloat)

/-- Linhas, e em quantas das cem mil primeiras `k` é igual a `v`: barato, para o tempo ser só o da consulta. -/
def contaK {σ : Schema} (v : String) [HasIdx σ "k" .utf8] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, ((df.head' 100000).filterE (col "k" ==. lit v)).nrows.toFloat)

/-- As colunas que `scan_filter` e `scan_group_by` usam. -/
abbrev Lidas : Schema := [("PULocationID", .int64), ("trip_distance", .float64), ("total_amount", .float64)]

/-- As de `filter_group_by_few` e `filter_group_by_most`. -/
abbrev DeGrupo : Schema := [("PULocationID", .int64), ("trip_distance", .float64), ("fare_amount", .float64), ("total_amount", .float64)]
/-- As de `filter_agg` e as de `filter_mean`. -/
abbrev Usadas : Schema := [("trip_distance", .float64), ("fare_amount", .float64), ("tip_amount", .float64)]
/-- As de `filter_select`. -/
abbrev Quatro : Schema := [("trip_distance", .float64), ("fare_amount", .float64), ("tip_amount", .float64), ("total_amount", .float64), ("PULocationID", .int64)]
abbrev Pagas : Schema := [("fare_amount", .float64), ("tip_amount", .float64)]

/-- Os kernels que fazem numa passada o que a API faz em duas ou três. Não são API: servem de teto. -/
def tetoFiltroAgg (df : DataFrame Trips) (T : Nat) : CntSum :=
  let km := df.col "trip_distance"; let preco := df.col "fare_amount"; let gorjeta := df.col "tip_amount"
  cntSumWhere (fun i => km.validAt i && preco.validAt i && DType.load .float64 km.data i > 5 && DType.load .float64 preco.data i > 0)
    (fun i => if gorjeta.validAt i then DType.load .float64 gorjeta.data i else 0) T

def tetoFiltroMedia (df : DataFrame Trips) (T : Nat) : CntSum :=
  let preco := df.col "fare_amount"; let gorjeta := df.col "tip_amount"
  cntSumWhere (fun i => preco.validAt i && gorjeta.validAt i && DType.load .float64 preco.data i > 0)
    (fun i => DType.load .float64 gorjeta.data i / DType.load .float64 preco.data i) T

/-- Linhas de cada zona. -/
def tetoContagem (df : DataFrame Trips) (T : Nat) : Array Int64 :=
  match df.groupLen "PULocationID" T with
  | none => #[]
  | some g => Array.ofFn fun j => (g.word j 2).toInt64

/-- Os dez maiores totais por zona. -/
def tetoTop10 (df : DataFrame Trips) (T : Nat) : Array Float :=
  match df.groupAgg "PULocationID" (df.col "total_amount") T with
  | none => #[]
  | some g => ((Array.ofFn fun j => Float.ofBits (g.word j 3)).qsort (· > ·)).take 10

/-- Linhas e total de cada zona, só das viagens de mais de 5 milhas. -/
def tetoFiltroGrupo (df : DataFrame Trips) (T : Nat) : Array (Int64 × Float) :=
  let km := df.col "trip_distance"; let total := df.col "total_amount"
  match (df.col "PULocationID").groupAggWith .sumF (fun i => km.validAt i && DType.load .float64 km.data i > 5 && total.validAt i)
      (fun i => Buf.get total.data i) T with
  | none => #[]
  | some g => Array.ofFn (fun j => ((g.word j 4).toInt64, Float.ofBits (g.word j 3))) |>.filter (·.1 != 0)

/-- Pares de textos, sem e com acentos (`scripts/bench_text.py` grava os arquivos). -/
abbrev Pairs : Schema := [("a", .utf8), ("b", .utf8), ("ua", .utf8), ("ub", .utf8)]

/-- `api-bench --text short.parquet long.parquet [reps]`: funções de dois textos, e as que deixam o texto uniforme. -/
def text (shortPath longPath : String) (reps : Nat) : IO Unit := do
  for (size, path) in [("short", shortPath), ("long", longPath)] do
    let df ← Parquet.read Pairs path
    for (kind, a, b) in [("ascii", (col "a" : Expr Pairs .utf8), (col "b" : Expr Pairs .utf8)), ("accents", col "ua", col "ub")] do
      let nm := fun q => s!"{q}_{size}_{kind}"
      medir (nm "levenshtein") reps (fun _ => df.select sel![k := a.str.levenshtein b]) (somaI "k")
      medir (nm "levenshtein_at_most_2") reps (fun _ => df.select sel![k := (a.str.levenshteinAtMost b 2).cast .int64]) (somaI "k")
      medir (nm "levenshtein_at_most_10") reps (fun _ => df.select sel![k := (a.str.levenshteinAtMost b 10).cast .int64]) (somaI "k")
      if size == "short" then
        medir (nm "levenshtein_lit") reps (fun _ => df.select sel![k := a.str.levenshtein (lit "MARIA APARECIDA DA SILVA")]) (somaI "k")
      medir (nm "cosine") reps (fun _ => df.select sel![k := a.str.cosine b]) (somaF "k")
      medir (nm "cosine_at_least_0.8") reps (fun _ => df.select sel![k := (a.str.cosineAtLeast b 8 10).cast .int64]) (somaI "k")
      medir (nm "jaccard_at_least_0.5") reps (fun _ => df.select sel![k := (a.str.jaccardAtLeast b 1 2).cast .int64]) (somaI "k")
      if size == "short" then
        medir (nm "cosine_lit") reps (fun _ => df.select sel![k := a.str.cosine (lit "MARIA APARECIDA DA SILVA")]) (somaF "k")
      medir (nm "jaro_winkler") reps (fun _ => df.select sel![k := a.str.jaroWinkler b]) (somaF "k")
      medir (nm "lcs_len") reps (fun _ => df.select sel![k := a.str.lcsLen b]) (somaI "k")
      medir (nm "common_prefix_len") reps (fun _ => df.select sel![k := a.str.commonPrefixLen b]) (somaI "k")
      medir (nm "hamming") reps (fun _ => df.select sel![k := (a.str.hamming b).fillNull 0]) (somaI "k")
      medir (nm "normalize") reps (fun _ => df.select sel![mx := a.str.normalize]) (contaMx "maria silva")
      medir (nm "strip_accents") reps (fun _ => df.select sel![mx := a.str.stripAccents]) (contaMx "MARIA SILVA")
      medir (nm "collapse_spaces") reps (fun _ => df.select sel![mx := a.str.collapseSpaces]) (contaMx "MARIA SILVA")

def main (args : List String) : IO UInt32 := do
  if args.head? == some "calibra" then return ← Calibra.main args.tail
  if args.head? == some "h2o" then return ← H2O.main args.tail
  if args.head? == some "parquet" then return ← ParquetSint.main args.tail
  if args.head? == some "tpch" then return ← Tpch.main args.tail
  if let "--text" :: shortPath :: longPath :: resto := args then
    text shortPath longPath ((resto.head?.bind String.toNat?).getD 5)
    return 0
  let trips :: zonesPath :: f32Path :: resto := args
    | IO.eprintln "uso: api-bench trips.parquet zones.parquet f32.parquet [reps]"; return 2
  let reps := (resto.head?.bind String.toNat?).getD 5
  let bs ← IO.FS.readBinFile trips
  let df ← ok (Parquet.readBytes Trips bs)
  let zones ← Parquet.read Zones zonesPath
  let nomes ← Parquet.read Nomes zonesPath
  -- viagens com o nome da zona, para as consultas com chave de texto
  let porNome := (df.selectCols ["PULocationID", "total_amount"]).join nomes "PULocationID"
  -- uma linha por par de zonas, para o join de duas chaves
  let pares := (df.groupBy ["PULocationID", "DOLocationID"]).agg aggs![n := len]
  let regioes := (df.selectCols ["PULocationID"]).join (← Parquet.read Regioes zonesPath) "PULocationID"
  let tres := ofRows [("k", .int64)] [(some 1, ()), (some 2, ()), (some 3, ())]
  let minusculas := regioes.select sel![regiao := (col "regiao").str.toLowercase]
  let seis := ofRows [("PULocationID", .int64)] ([132, 138, 161, 162, 230, 237].map fun z => (some z, ()))
  let marcas := ofRows [("store_and_fwd_flag", .utf8)] [(some "Y", ()), (none, ())]
  let f32 ← Parquet.read [("x", .float32)] f32Path
  -- começo e fim de cada viagem, e os nomes das duas zonas, para as contas entre duas colunas
  let horas ← ok (Parquet.readBytes Horas bs)
  let destinos := nomes.select sel![DOLocationID := col "PULocationID", destino := col "zone"]
  let origemDestino := ((df.selectCols ["PULocationID", "DOLocationID"]).join nomes "PULocationID").join destinos "DOLocationID"
  medirModos "read_parquet" reps (doArquivo bs none id id id) (seLeu (somaF (σ := Trips) "total_amount"))
  let longas : Expr Lidas .bool := col "trip_distance" >. 20.0
  medirModos "scan_filter" reps (doArquivo bs (some longas.mayPass) (·.filterE longas) (·.filter longas) id) (seLeu (somaF "total_amount"))
  medirModos "scan_group_by" reps (doArquivo (σ := Lidas) bs none
    (fun d => (d.groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum, m := (col "trip_distance").mean])
    (fun p => (p.groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum, m := (col "trip_distance").mean]) id)
    (seLeu (somaF "m"))
  medir "write_parquet" reps (fun _ => df.toParquetBytes) (fun b => (if b.size > 0 then df.nrows else 0, 0))
  medirModos "filter" reps (filtra! df (col "trip_distance" >. 5.0 &&& col "fare_amount" >. 0.0)) (somaF "tip_amount")
  medirModos "with_columns" reps (os_dois! df p (p.withColumns sel![net := col "total_amount" - col "tip_amount" * 0.5])) (somaF "net")
  let longe : Expr Usadas .bool := col "trip_distance" >. 5.0 &&& col "fare_amount" >. 0.0
  let usadas := ["trip_distance", "fare_amount", "tip_amount"]
  medirModos "filter_agg" reps [
    ("eager", fun _ => ((df.selectCols usadas).filterE longe).agg aggs![n := len, s := (col "tip_amount").sum]),
    ("lazy", fun _ => (((df.selectCols usadas).lazy.filter longe).agg aggs![n := len, s := (col "tip_amount").sum]).run)] (somaF "s")
  medirTeto "filter_agg" reps (fun _ => tetoFiltroAgg df 16) (fun r => (1, r.sum))
  let paga : Expr Pagas .bool := col "fare_amount" >. 0.0
  let gorjeta : Expr Pagas .float64 := col "tip_amount" / col "fare_amount"
  medirModos "filter_mean" reps [
    ("eager", fun _ => ((df.selectCols ["fare_amount", "tip_amount"]).filterE paga).agg aggs![m := gorjeta.mean]),
    ("lazy", fun _ => ((df.selectCols ["fare_amount", "tip_amount"]).lazy.filter paga).agg aggs![m := gorjeta.mean] |>.run)] (somaF "m")
  medirTeto "filter_mean" reps (fun _ => tetoFiltroMedia df 16) (fun r => (1, r.sum / r.cnt.toFloat))
  -- poucas, algumas e quase todas as linhas passam; o `eager` escolhe antes as colunas, e o plano faz isso sozinho
  let poucas : Expr Trips .bool := col "trip_distance" >. 20.0
  let algumas : Expr Trips .bool := col "trip_distance" >. 5.0
  let quaseTodas : Expr Trips .bool := col "fare_amount" >. 0.0
  let escolhe (d : DataFrame Trips) (e : Expr Trips .bool) (e' : Expr Quatro .bool) := [
    ("eager", fun (_ : Nat) => ((d.selectCols ["trip_distance", "fare_amount", "tip_amount", "total_amount", "PULocationID"]).filterE e').select
      sel![PULocationID := col "PULocationID", total_amount := col "total_amount", net := col "total_amount" - col "tip_amount" * 0.5]),
    ("lazy", fun _ => ((d.lazy.filter e).select
      sel![PULocationID := col "PULocationID", total_amount := col "total_amount", net := col "total_amount" - col "tip_amount" * 0.5]).run)]
  medirModos "filter_select_few" reps (escolhe df poucas (col "trip_distance" >. 20.0)) (somaF "net")
  medirModos "filter_select" reps (escolhe df algumas (col "trip_distance" >. 5.0)) (somaF "net")
  medirModos "filter_select_most" reps (escolhe df quaseTodas (col "fare_amount" >. 0.0)) (somaF "net")
  let soma (d : DataFrame Trips) (e : Expr Trips .bool) (e' : Expr Usadas .bool) := [
    ("eager", fun (_ : Nat) => ((d.selectCols usadas).filterE e').agg aggs![n := len, s := (col "tip_amount").sum]),
    ("lazy", fun _ => ((d.lazy.filter e).agg aggs![n := len, s := (col "tip_amount").sum]).run)]
  medirModos "filter_agg_few" reps (soma df poucas (col "trip_distance" >. 20.0)) (somaF "s")
  medirModos "filter_agg_most" reps (soma df quaseTodas (col "fare_amount" >. 0.0)) (somaF "s")
  let duasVezes (d : DataFrame Trips) (e : Expr Trips .bool) := [
    ("eager", fun (_ : Nat) => ((d.filterE e).withColumns sel![rate := col "tip_amount" / col "fare_amount"]).filterE (col "rate" >. 0.25)),
    ("lazy", fun _ => ((d.lazy.filter e).withColumns sel![rate := col "tip_amount" / col "fare_amount"] |>.filter (col "rate" >. 0.25)).run)]
  medirModos "filter_twice_few" reps (duasVezes df poucas) (somaF "total_amount")
  medirModos "filter_twice" reps (duasVezes df quaseTodas) (somaF "total_amount")
  medirModos "filter_with_columns" reps [
    ("eager", fun _ => (df.filterE quaseTodas).withColumns sel![rate := col "tip_amount" / col "fare_amount"]),
    ("lazy", fun _ => ((df.lazy.filter quaseTodas).withColumns sel![rate := col "tip_amount" / col "fare_amount"]).run)] (somaF "rate")
  let comZona := ["PULocationID", "trip_distance", "total_amount"]
  let longa : Expr Lidas .bool := col "trip_distance" >. 5.0
  medirModos "filter_group_by" reps [
    ("eager", fun _ => (((df.selectCols comZona).filterE longa).groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum]),
    ("lazy", fun _ => (((df.selectCols comZona).lazy.filter longa).groupBy ["PULocationID"]).agg
      aggs![n := len, s := (col "total_amount").sum] |>.run)] (somaF "s")
  let grupo (d : DataFrame Trips) (e : Expr Trips .bool) (e' : Expr DeGrupo .bool) := [
    ("eager", fun (_ : Nat) => (((d.selectCols ["PULocationID", "trip_distance", "fare_amount", "total_amount"]).filterE e').groupBy ["PULocationID"]).agg
      aggs![n := len, s := (col "total_amount").sum]),
    ("lazy", fun _ => ((d.lazy.filter e).groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum] |>.run)]
  medirModos "filter_group_by_few" reps (grupo df poucas (col "trip_distance" >. 20.0)) (somaF "s")
  medirModos "filter_group_by_most" reps (grupo df quaseTodas (col "fare_amount" >. 0.0)) (somaF "s")
  let grupo2 (d : DataFrame Trips) (e : Expr Trips .bool) := [
    ("eager", fun (_ : Nat) => ((d.filterE e).groupBy ["PULocationID", "DOLocationID"]).agg aggs![n := len, s := (col "total_amount").sum]),
    ("lazy", fun _ => ((d.lazy.filter e).groupBy ["PULocationID", "DOLocationID"]).agg aggs![n := len, s := (col "total_amount").sum] |>.run)]
  medirModos "filter_group_by_2_keys" reps (grupo2 df quaseTodas) (somaF "s")
  medirTeto "filter_group_by" reps (fun _ => tetoFiltroGrupo df 16) (fun r => (r.size, r.foldl (· + ·.2) 0))
  medirModos "group_by_top_10" reps [
    ("eager", fun _ => ((df.groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum]).topK 10 [key (col "s")]),
    ("lazy", fun _ => ((df.lazy.groupBy ["PULocationID"]).agg aggs![n := len, s := (col "total_amount").sum] |>.sort
      [desc (col "s")] |>.head 10).run)] (somaF "s")
  medirTeto "group_by_top_10" reps (fun _ => tetoTop10 df 16) (fun r => (r.size, r.foldl (· + ·) 0))
  medir "agg" reps (fun _ => df.agg aggs![s := (col "total_amount").sum, m := (col "trip_distance").mean]) (somaF "s")
  medirModos "group_by_int" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![n := len, s := (col "total_amount").sum, m := (col "trip_distance").mean])) (somaF "m")
  medirModos "group_by_min_max" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![mn := (col "fare_amount").min, mx := (col "fare_amount").max])) (somaF "mx")
  medirModos "group_by_2_keys" reps (os_dois! df p ((p.groupBy ["PULocationID", "DOLocationID"]).agg
    aggs![n := len, s := (col "total_amount").sum])) (somaF "s")
  medirModos "group_by_str" reps (os_dois! df p ((p.groupBy ["store_and_fwd_flag"]).agg
    aggs![n := len, s := (col "total_amount").sum])) (somaF "s")
  medirModos "group_by_nunique" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![k := (col "DOLocationID").nUnique])) (somaI "k")
  medirModos "group_by_quantile" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![q := (col "fare_amount").quantile 0.9])) (somaF "q")
  medirModos "group_by_std" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![d := (col "fare_amount").std])) (somaF "d")
  medirModos "group_by_min_max_str" reps (os_dois! df p ((p.groupBy ["PULocationID"]).agg
    aggs![mn := (col "store_and_fwd_flag").min, mx := (col "store_and_fwd_flag").max])) (contaMx "Y")
  medir "agg_min_max_str" reps (fun _ => porNome.agg aggs![mn := (col "zone").min, mx := (col "zone").max])
    (contaMx "Zone 265")
  medir "join_left" reps (fun _ => df.join zones "PULocationID" (how := .left)) (somaI "borough")
  medir "join_text" reps (fun _ => df.join nomes "PULocationID" (how := .left)) (somaF "total_amount")
  medir "join_2_keys" reps (fun _ => df.join pares ["PULocationID", "DOLocationID"] (how := .left)) (somaI "n")
  medir "cross_join" reps (fun _ => df.crossJoin tres) (somaI "k")
  medir "unique" reps (fun _ => (df.selectCols ["PULocationID", "DOLocationID"]).unique) (somaI "DOLocationID")
  medirModos "value_counts" reps [("eager", fun _ => df.valueCounts "PULocationID"),
    ("lazy", fun _ => ((df.lazy.groupBy ["PULocationID"]).agg aggs![count := len]).run)] (somaI "count")
  medirTeto "value_counts" reps (fun _ => tetoContagem df 16) (fun r => (r.size, r.foldl (fun a x => a + Float.ofInt x.toInt) 0))
  medirModos "sort" reps (os_dois! df p (p.sort [desc (col "total_amount")]))
    (fun d => (d.nrows, (somaF "total_amount" (d.head' 1000)).2))
  -- a soma é a da chave: não depende da ordem entre linhas empatadas
  medirModos "sort_text" reps (os_dois! porNome p (p.sort [asc (col "zone")]))
    (fun d => (d.nrows, (somaI "PULocationID" (d.head' 1000000)).2))
  medirModos "filter_text" reps (filtra! porNome (col "zone" ==. lit "Zone 132")) (somaF "total_amount")
  medir "concat" reps (fun _ => concat [df, df]) (somaF "total_amount")
  medirModos "slice" reps (os_dois! df p (p.slice 1000 (df.nrows / 2))) (somaF "total_amount")
  medirModos "filter_slice" reps [("eager", fun _ => (df.filterE (col "fare_amount" >. 0.0)).slice 1000 1000),
    ("lazy", fun _ => ((df.lazy.filter (col "fare_amount" >. 0.0)).slice 1000 1000).run)] (somaF "total_amount")
  medirModos "filter_sort" reps [("eager", fun _ => (df.filterE (col "fare_amount" >. 10.0)).sort [desc (col "total_amount")]),
    ("lazy", fun _ => ((df.lazy.filter (col "fare_amount" >. 10.0)).sort [desc (col "total_amount")]).run)] (somaF "total_amount")
  medirModos "str_len" reps (os_dois! df p (p.select sel![k := (col "store_and_fwd_flag").str.lenChars])) (somaI "k")
  medirModos "str_contains" reps (os_dois! porNome p (p.select sel![k := (col "zone").str.contains "13"])) contaB
  medirModos "str_lower_acento" reps (os_dois! regioes p (p.select sel![k := (col "regiao").str.toLowercase]))
    (fun d => (d.nrows, (d.filterE (col "k" ==. lit "região 132")).nrows.toFloat))
  -- no plano, o Lean não descobre sozinho o tipo destas colunas a tempo de achar o `.dt`
  let inicio : Expr Trips .timestamp := col "tpep_pickup_datetime"
  medirModos "dt_hour" reps (os_dois! df p (p.select sel![h := inicio.dt.hour])) (somaI32 "h")
  medirModos "dt_truncate" reps (os_dois! df p (p.select sel![h := inicio.dt.truncate (.h 1)]))
    (fun d => (d.nrows, (d.filterE (col "h" ==. lit (Timestamp.datetime 2023 1 18 18))).nrows.toFloat))
  medir "cum_sum_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").cumSum.over ["PULocationID"]]) (somaF "c")
  medir "shift_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").shift 1 |>.over ["PULocationID"]]) (somaF "c")
  medir "nunique_over" reps (fun _ => df.withWindows sel![c := (col "DOLocationID").nUnique.over ["PULocationID"]]) (somaI "c")
  medir "median_over" reps (fun _ => df.withWindows sel![c := (col "fare_amount").median.over ["PULocationID"]]) (somaF "c")
  medir "rank" reps (fun _ => df.withWindows sel![c := (col "total_amount").rank .min]) (somaI "c")
  medir "rank_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").rank .min |>.over ["PULocationID"]]) (somaI "c")
  medirModos "round" reps (os_dois! df p (p.select sel![k := (col "trip_distance").round (decimals := 1)])) (somaF "k")
  medirModos "abs" reps (os_dois! df p (p.select sel![k := (col "total_amount").abs])) (somaF "k")
  medirModos "clip" reps (os_dois! df p (p.select sel![k := (col "total_amount").clip 0.0 100.0])) (somaF "k")
  medirModos "ceil" reps (os_dois! df p (p.select sel![k := (col "trip_distance").ceil])) (somaF "k")
  medirModos "filter_is_in" reps (filtra! df ((col "PULocationID").isIn [132, 138, 161, 162, 230, 237])) (somaF "tip_amount")
  medir "agg_min_max_f32" reps (fun _ => f32.agg aggs![mn := (col "x").min, mx := (col "x").max])
    (fun d => (d.nrows, match d.toRows with | [(some a, some b, ())] => a.toFloat + b.toFloat | _ => 0))
  medirModos "top_k" reps [("eager", fun _ => df.topK 1000 [key (col "total_amount")]),
    ("lazy", fun _ => ((df.lazy.sort [desc (col "total_amount")]).head 1000).run)] (somaF "total_amount")
  medir "unpivot" reps (fun _ => df.unpivot ["fare_amount", "tip_amount", "total_amount"] (index := ["PULocationID"])) (somaF "value")
  medir "semi_join" reps (fun _ => df.semiJoin seis "PULocationID") (somaF "tip_amount")
  medir "semi_join_nulls" reps (fun _ => df.semiJoin marcas "store_and_fwd_flag" (nullsEqual := true)) (somaF "tip_amount")
  medirModos "str_upper" reps (os_dois! porNome p (p.select sel![k := (col "zone").str.toUppercase])) (contaK "ZONE 132")
  medirModos "str_upper_acento" reps (os_dois! minusculas p (p.select sel![k := (col "regiao").str.toUppercase])) (contaK "REGIÃO 132")
  medirModos "str_replace_all" reps (os_dois! porNome p (p.select sel![k := (col "zone").str.replaceAll "Zone" "Z"])) (contaK "Z 132")
  medirModos "str_strip" reps (os_dois! porNome p (p.select sel![k := (col "zone").str.stripChars "Z2"])) (contaK "one 13")
  medirModos "str_head_acento" reps (os_dois! regioes p (p.select sel![k := (col "regiao").str.head 5])) (contaK "REGIÃ")
  medirModos "dt_second" reps (os_dois! df p (p.select sel![h := inicio.dt.second])) (somaI32 "h")
  medirModos "dt_ordinal_day" reps (os_dois! df p (p.select sel![h := inicio.dt.ordinalDay])) (somaI32 "h")
  medir "shift" reps (fun _ => df.withWindows sel![c := (col "total_amount").shift 1]) (somaF "c")
  medir "diff" reps (fun _ => df.withWindows sel![c := (col "PULocationID").diff]) (somaI "c")
  medir "cum_max" reps (fun _ => df.withWindows sel![c := (col "total_amount").cumMax]) (somaF "c")
  medir "forward_fill" reps (fun _ => df.withWindows sel![c := (col "passenger_count").forwardFill]) (somaF "c")
  medir "rolling_sum_7" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingSum 7]) (somaF "c")
  medir "rolling_sum_100" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingSum 100]) (somaF "c")
  medir "rolling_max_7" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingMax 7]) (somaF "c")
  medir "rolling_max_100" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingMax 100]) (somaF "c")
  medirModos "sub_2_cols" reps (os_dois! df p (p.select sel![k := col "PULocationID" - col "DOLocationID"])) (somaI "k")
  medirModos "mod_2_cols" reps (os_dois! df p (p.select sel![k := (col "PULocationID").floorMod (col "DOLocationID")])) (somaI "k")
  medirModos "mod_const" reps (os_dois! df p (p.select sel![k := (col "PULocationID").floorMod 7])) (somaI "k")
  medirModos "floordiv_2_cols" reps (os_dois! df p (p.select sel![k := (col "PULocationID").floorDiv (col "DOLocationID")])) (somaI "k")
  medirModos "floordiv_const" reps (os_dois! df p (p.select sel![k := (col "PULocationID").floorDiv 7])) (somaI "k")
  medirModos "lt_2_cols" reps (os_dois! df p (p.select sel![k := col "PULocationID" <. col "DOLocationID"])) contaB
  medirModos "lt_2_cols_f64" reps (os_dois! df p (p.select sel![k := col "tip_amount" <. col "trip_distance"])) contaB
  medirModos "lt_2_cols_ts" reps (os_dois! horas p (p.select sel![k := col "tpep_pickup_datetime" <. col "tpep_dropoff_datetime"])) contaB
  medirModos "eq_2_cols_str" reps (os_dois! origemDestino p (p.select sel![k := col "zone" ==. col "destino"])) contaB
  medirModos "abs_diff_le" reps (os_dois! df p (p.select sel![k := (col "PULocationID" - col "DOLocationID").abs <=. 30])) contaB
  medirModos "min_horizontal" reps (os_dois! df p (p.select sel![k := minHorizontal [col "PULocationID", col "DOLocationID"]])) (somaI "k")
  let (comeco, fim) : Expr Horas .timestamp × Expr Horas .timestamp := (col "tpep_pickup_datetime", col "tpep_dropoff_datetime")
  medirModos "total_days" reps (os_dois! horas p (p.select sel![k := (fim - comeco).dt.totalDays])) (somaI "k")
  vivoAteAqui (bs, df, zones, nomes, porNome, pares, regioes, minusculas, f32, horas, origemDestino)
  return 0
