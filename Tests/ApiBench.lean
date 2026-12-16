import Tests.ApiBench.Calibra
import Tests.ApiBench.Comum
import Tests.ApiBench.H2O
import Tests.ApiBench.ParquetSint
import Tests.ApiBench.Tpch
open Tabulean DataFrame

/-! Tempos da API pública, para `scripts/bench.py` comparar com o polars.

`api-bench trips.parquet zones.parquet f32.parquet [reps]` imprime uma linha `consulta;ms;linhas;soma` por
consulta: o melhor tempo de até `reps` repetições (para antes se passar de 4 s) e duas medidas do
resultado, que o script confere com as do polars. `LEAN_NUM_THREADS` limita as tarefas, e
`API_BENCH_SO=rank,sort` mede só essas consultas.

`api-bench --text short.parquet long.parquet [reps]` mede as funções de dois textos, com os arquivos de `scripts/bench_text.py`.

Só entra aqui o que um usuário chamaria; os kernels de `Tabulean/Compute` são medidos em
`Tests/TaxiBench.lean`.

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

/-- Leitura que depende de `k`: sem isto o compilador reaproveita a leitura feita fora da medição. -/
@[noinline] def le (k : Nat) (bs : ByteArray) : Except String (DataFrame Trips) :=
  if k == 123456789 then .error "" else Parquet.readBytes Trips bs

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
  let df ← ok (le 0 bs)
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
  let horas ← ok (Parquet.readBytes [("tpep_pickup_datetime", .timestamp), ("tpep_dropoff_datetime", .timestamp)] bs)
  let destinos := nomes.select sel![DOLocationID := col "PULocationID", destino := col "zone"]
  let origemDestino := ((df.selectCols ["PULocationID", "DOLocationID"]).join nomes "PULocationID").join destinos "DOLocationID"
  let nada : Nat × Float := (0, 0)
  medir "read_parquet" reps (fun k => le k bs)
    (fun r => match r with | .ok d => somaF "total_amount" d | .error _ => nada)
  medir "write_parquet" reps (fun _ => df.toParquetBytes) (fun b => (if b.size > 0 then df.nrows else 0, 0))
  medir "filter" reps (fun _ => df.filterE (col "trip_distance" >. 5.0 &&& col "fare_amount" >. 0.0)) (somaF "tip_amount")
  medir "with_columns" reps (fun _ => df.withColumns sel![net := col "total_amount" - col "tip_amount" * 0.5]) (somaF "net")
  medir "agg" reps (fun _ => df.agg aggs![s := (col "total_amount").sum, m := (col "trip_distance").mean]) (somaF "s")
  medir "group_by_int" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![n := len, s := (col "total_amount").sum, m := (col "trip_distance").mean]) (somaF "m")
  medir "group_by_min_max" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![mn := (col "fare_amount").min, mx := (col "fare_amount").max]) (somaF "mx")
  medir "group_by_2_keys" reps (fun _ => (df.groupBy ["PULocationID", "DOLocationID"]).agg
    aggs![n := len, s := (col "total_amount").sum]) (somaF "s")
  medir "group_by_str" reps (fun _ => (df.groupBy ["store_and_fwd_flag"]).agg
    aggs![n := len, s := (col "total_amount").sum]) (somaF "s")
  medir "group_by_nunique" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![k := (col "DOLocationID").nUnique]) (somaI "k")
  medir "group_by_quantile" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![q := (col "fare_amount").quantile 0.9]) (somaF "q")
  medir "group_by_std" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![d := (col "fare_amount").std]) (somaF "d")
  medir "group_by_min_max_str" reps (fun _ => (df.groupBy ["PULocationID"]).agg
    aggs![mn := (col "store_and_fwd_flag").min, mx := (col "store_and_fwd_flag").max]) (contaMx "Y")
  medir "agg_min_max_str" reps (fun _ => porNome.agg aggs![mn := (col "zone").min, mx := (col "zone").max])
    (contaMx "Zone 265")
  medir "join_left" reps (fun _ => df.join zones "PULocationID" (how := .left)) (somaI "borough")
  medir "join_text" reps (fun _ => df.join nomes "PULocationID" (how := .left)) (somaF "total_amount")
  medir "join_2_keys" reps (fun _ => df.join pares ["PULocationID", "DOLocationID"] (how := .left)) (somaI "n")
  medir "cross_join" reps (fun _ => df.crossJoin tres) (somaI "k")
  medir "unique" reps (fun _ => (df.selectCols ["PULocationID", "DOLocationID"]).unique) (somaI "DOLocationID")
  medir "value_counts" reps (fun _ => df.valueCounts "PULocationID") (somaI "count")
  medir "sort" reps (fun _ => df.sort [desc (col "total_amount")])
    (fun d => (d.nrows, (somaF "total_amount" (d.head' 1000)).2))
  -- a soma é a da chave: não depende da ordem entre linhas empatadas
  medir "sort_text" reps (fun _ => porNome.sort [asc (col "zone")])
    (fun d => (d.nrows, (somaI "PULocationID" (d.head' 1000000)).2))
  medir "filter_text" reps (fun _ => porNome.filterE (col "zone" ==. lit "Zone 132")) (somaF "total_amount")
  medir "concat" reps (fun _ => concat [df, df]) (somaF "total_amount")
  medir "str_len" reps (fun _ => df.select sel![k := (col "store_and_fwd_flag").str.lenChars]) (somaI "k")
  medir "str_contains" reps (fun _ => porNome.select sel![k := (col "zone").str.contains "13" |>.cast .int64]) (somaI "k")
  medir "str_lower_acento" reps (fun _ => regioes.select sel![k := (col "regiao").str.toLowercase])
    (fun d => (d.nrows, (d.filterE (col "k" ==. lit "região 132")).nrows.toFloat))
  medir "dt_hour" reps (fun _ => df.select sel![h := (col "tpep_pickup_datetime").dt.hour |>.cast .int64]) (somaI "h")
  medir "dt_truncate" reps (fun _ => df.select sel![h := (col "tpep_pickup_datetime").dt.truncate (.h 1)])
    (fun d => (d.nrows, (d.filterE (col "h" ==. lit (Timestamp.datetime 2023 1 18 18))).nrows.toFloat))
  medir "cum_sum_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").cumSum.over ["PULocationID"]]) (somaF "c")
  medir "shift_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").shift 1 |>.over ["PULocationID"]]) (somaF "c")
  medir "nunique_over" reps (fun _ => df.withWindows sel![c := (col "DOLocationID").nUnique.over ["PULocationID"]]) (somaI "c")
  medir "median_over" reps (fun _ => df.withWindows sel![c := (col "fare_amount").median.over ["PULocationID"]]) (somaF "c")
  medir "rank" reps (fun _ => df.withWindows sel![c := (col "total_amount").rank .min]) (somaI "c")
  medir "rank_over" reps (fun _ => df.withWindows sel![c := (col "total_amount").rank .min |>.over ["PULocationID"]]) (somaI "c")
  medir "round" reps (fun _ => df.select sel![k := (col "trip_distance").round (decimals := 1)]) (somaF "k")
  medir "abs" reps (fun _ => df.select sel![k := (col "total_amount").abs]) (somaF "k")
  medir "clip" reps (fun _ => df.select sel![k := (col "total_amount").clip 0.0 100.0]) (somaF "k")
  medir "ceil" reps (fun _ => df.select sel![k := (col "trip_distance").ceil]) (somaF "k")
  medir "filter_is_in" reps (fun _ => df.filterE ((col "PULocationID").isIn [132, 138, 161, 162, 230, 237])) (somaF "tip_amount")
  medir "agg_min_max_f32" reps (fun _ => f32.agg aggs![mn := (col "x").min, mx := (col "x").max])
    (fun d => (d.nrows, match d.toRows with | [(some a, some b, ())] => a.toFloat + b.toFloat | _ => 0))
  medir "top_k" reps (fun _ => df.topK 1000 [key (col "total_amount")]) (somaF "total_amount")
  medir "unpivot" reps (fun _ => df.unpivot ["fare_amount", "tip_amount", "total_amount"] (index := ["PULocationID"])) (somaF "value")
  medir "semi_join" reps (fun _ => df.semiJoin seis "PULocationID") (somaF "tip_amount")
  medir "semi_join_nulls" reps (fun _ => df.semiJoin marcas "store_and_fwd_flag" (nullsEqual := true)) (somaF "tip_amount")
  medir "str_upper" reps (fun _ => porNome.select sel![k := (col "zone").str.toUppercase]) (contaK "ZONE 132")
  medir "str_upper_acento" reps (fun _ => minusculas.select sel![k := (col "regiao").str.toUppercase]) (contaK "REGIÃO 132")
  medir "str_replace_all" reps (fun _ => porNome.select sel![k := (col "zone").str.replaceAll "Zone" "Z"]) (contaK "Z 132")
  medir "str_strip" reps (fun _ => porNome.select sel![k := (col "zone").str.stripChars "Z2"]) (contaK "one 13")
  medir "str_head_acento" reps (fun _ => regioes.select sel![k := (col "regiao").str.head 5]) (contaK "REGIÃ")
  medir "dt_second" reps (fun _ => df.select sel![h := (col "tpep_pickup_datetime").dt.second |>.cast .int64]) (somaI "h")
  medir "dt_ordinal_day" reps (fun _ => df.select sel![h := (col "tpep_pickup_datetime").dt.ordinalDay |>.cast .int64]) (somaI "h")
  medir "shift" reps (fun _ => df.withWindows sel![c := (col "total_amount").shift 1]) (somaF "c")
  medir "diff" reps (fun _ => df.withWindows sel![c := (col "PULocationID").diff]) (somaI "c")
  medir "cum_max" reps (fun _ => df.withWindows sel![c := (col "total_amount").cumMax]) (somaF "c")
  medir "forward_fill" reps (fun _ => df.withWindows sel![c := (col "passenger_count").forwardFill]) (somaF "c")
  medir "rolling_sum_7" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingSum 7]) (somaF "c")
  medir "rolling_sum_100" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingSum 100]) (somaF "c")
  medir "rolling_max_7" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingMax 7]) (somaF "c")
  medir "rolling_max_100" reps (fun _ => df.withWindows sel![c := (col "total_amount").rollingMax 100]) (somaF "c")
  medir "sub_2_cols" reps (fun _ => df.select sel![k := col "PULocationID" - col "DOLocationID"]) (somaI "k")
  medir "mod_2_cols" reps (fun _ => df.select sel![k := (col "PULocationID").floorMod (col "DOLocationID")]) (somaI "k")
  medir "mod_const" reps (fun _ => df.select sel![k := (col "PULocationID").floorMod 7]) (somaI "k")
  medir "floordiv_2_cols" reps (fun _ => df.select sel![k := (col "PULocationID").floorDiv (col "DOLocationID")]) (somaI "k")
  medir "floordiv_const" reps (fun _ => df.select sel![k := (col "PULocationID").floorDiv 7]) (somaI "k")
  medir "lt_2_cols" reps (fun _ => df.select sel![k := col "PULocationID" <. col "DOLocationID"]) contaB
  medir "lt_2_cols_f64" reps (fun _ => df.select sel![k := col "tip_amount" <. col "trip_distance"]) contaB
  medir "lt_2_cols_ts" reps (fun _ => horas.select sel![k := col "tpep_pickup_datetime" <. col "tpep_dropoff_datetime"]) contaB
  medir "eq_2_cols_str" reps (fun _ => origemDestino.select sel![k := col "zone" ==. col "destino"]) contaB
  medir "abs_diff_le" reps (fun _ => df.select sel![k := (col "PULocationID" - col "DOLocationID").abs <=. 30]) contaB
  medir "min_horizontal" reps (fun _ => df.select sel![k := minHorizontal [col "PULocationID", col "DOLocationID"]]) (somaI "k")
  medir "total_days" reps (fun _ => horas.select sel![k := (col "tpep_dropoff_datetime" - col "tpep_pickup_datetime").dt.totalDays]) (somaI "k")
  vivoAteAqui (bs, df, zones, nomes, porNome, pares, regioes, minusculas, f32, horas, origemDestino)
  return 0
