<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-escuro.svg">
    <img alt="Tabulean" src="assets/wordmark-claro.svg" height="72">
  </picture>
</p>

<p align="center"><b>Typed dataframes for Lean 4, with machine-checked proofs.</b></p>

<p align="center"><a href="https://github.com/lhcnetop/tabulean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/lhcnetop/tabulean/actions/workflows/ci.yml/badge.svg?branch=main"></a></p>

Tabulean is a dataframe library written entirely in Lean 4, with no FFI and no C. The schema is part of the type, so a missing column is a compile error. Columns use the Apache Arrow memory layout, Parquet is read and written in pure Lean, and the API follows the style of polars.

> **Status: version 0.1.0, early work.** The API is unstable, and most design notes are in Portuguese. This page follows `main`, which has changes [made after 0.1.0](CHANGELOG.md#unreleased), such as writing Parquet in ZSTD. First commit 2026-12-10, published 2026-12-13.

```lean
(df.filterE (col "fare_amount" >. 10.0 &&& col "passenger_count" >=. 2)).sort [desc (col "fare_amount")]
(df.groupBy ["PULocationID"]).agg aggs![s := (col "fare_amount").sum, n := len]
```

## Getting started

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. In an empty folder:

1. Copy [`lean-toolchain`](https://github.com/lhcnetop/tabulean/blob/v0.1.0/lean-toolchain) from this repository. Tabulean 0.1.0 needs this exact Lean version, a nightly.
2. Create `lakefile.toml`:

   ```toml
   name = "trips"
   defaultTargets = ["trips"]

   [[require]]
   name = "tabulean"
   git = "https://github.com/lhcnetop/tabulean"
   rev = "v0.1.0"

   [[lean_exe]]
   name = "trips"
   root = "Main"
   ```

3. Create `Main.lean`:

   ```lean
   import Tabulean
   open Tabulean DataFrame

   abbrev Trips : Schema := [("zone", .int64), ("fare", .float64), ("passengers", .int64)]

   def trips : DataFrame Trips := ofRows Trips [
     (some 1, some 12.5, some 2, ()),
     (some 2, some 8.0, some 1, ()),
     (some 1, some 30.0, some 3, ()),
     (some 2, none, some 2, ())]

   def main : IO Unit := do
     Parquet.write "trips.parquet" trips
     let df ← Parquet.read Trips "trips.parquet"
     IO.println ((df.filterE (col "fare" >. 10.0 &&& col "passengers" >=. 2)).sort [desc (col "fare")]).show'
     IO.println ((df.groupBy ["zone"]).agg aggs![total := (col "fare").sum, n := len]).show'
   ```

4. Run `lake exe trips`. The first run downloads Lean and compiles the library. The second table should be:

   ```text
   │ zone │ total     │ n │
   ├──────┼───────────┼───┤
   │ 1    │ 42.500000 │ 2 │
   │ 2    │ 8.000000  │ 2 │
   ```

Write `col "fair"` instead of `col "fare"` and the program does not compile; the error lists the columns and suggests the right one.

[`Examples/Taxi.lean`](Examples/Taxi.lean) is a complete program on the NYC taxi data: it reads several months of Parquet, joins them with the zone table, aggregates, sorts and writes Parquet. It also proves that no trip is lost on the way, given a zone table without repeated ids, which it checks when it runs. The file says where to get the data.

On Windows, keep the project in a folder with a short path: the build writes deeply nested files, and paths over 260 characters fail with `no such file or directory` or `Filename too long`.

## What is here

- **Columns and dataframes.** `DataFrame σ` carries its schema in the type, so column names and types are checked at compile time. Buffers follow the Arrow layout (values, validity bitmap, string offsets).
- **Parquet.** Reader and writer for flat tables. It reads Snappy, GZIP and ZSTD, and writes Snappy (the default), ZSTD or no compression. The codecs are written in Lean, with no FFI and no C. `parquet_schema%` reads a file's schema at compile time, and `Parquet.readWhere` skips row groups that the footer statistics rule out.
- **Polars-style API.** Expressions with a denotation, `select`, `filterE`, `sort`, `topK`, `groupBy`/`agg`, `join`, `unique`, `concat`, `unpivot`, `dropNulls` and `withRowIndex`; text (`.str`) and date (`.dt`) expressions; a `date` type; windows, with or without `over` (`shift`, `diff`, `cumSum`, `rank`, `rollingMean`, `forwardFill` and others); and a small lazy plan with a proved optimizer.
- **Text comparison.** Levenshtein, Jaro-Winkler, cosine and Jaccard on trigrams, and others, plus `normalize` and `stripAccents`, to match names written in different ways.
- **Missing cases in rules, at an early stage.** Given a list of conditions and what is assumed about the data, `Tabulean.Guarantees` proves that every row falls in some case, shows one that does not, or says that it could not decide. Conditions can relate rows of several tables.
- **Parallel kernels.** Filter, aggregation, radix sort, hash group-by and hash join.
- **A Python package, at an early stage,** with the names of polars and no need to know Lean: see [python/README.md](python/README.md). It is not on PyPI.

## What is proved, and what is only tested

There is no `sorry`, `native_decide`, `implemented_by` or `unsafe` in the library, and the proofs use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [`scripts/Axiomas.lean`](scripts/Axiomas.lean) checks this on every pull request.

**Proved**
- Read-after-write laws for the byte buffers, and the meaning of `filter`, `take` and the API verbs on rows.
- Parallel sums, counts and filters give the same result as their specification, whatever the number of tasks.
- The lazy optimizer preserves the meaning of a plan.
- The fast group-by kernel (`groupAgg`: hash table, direct addressing, parallel merge) computes its list-level specification for any number of tasks: same groups, same order, same counts, and bit-identical sums. See `build_spec` in [`Tabulean/Proof/MergeAgg.lean`](Tabulean/Proof/MergeAgg.lean). It assumes fewer than 2^31 rows and buffers that fit in the address space.
- The API's `groupBy(...).agg(...)` returns exactly the rows of its row-by-row definition on every execution path (parallel kernel or hash grouping), for every key type and any number of threads. Float keys follow polars: all `NaN`s are one group and `-0.0 = 0.0`. See `toRows_agg` in [`Tabulean/Api/Agg.lean`](Tabulean/Api/Agg.lean).
- The API's `join` (inner and left), `joinWith` (also right and full, with the `suffix`, `nullsEqual` and `coalesce` options), `fullJoin`, `semiJoin` and `antiJoin` (also with `nullsEqual`) run on a parallel hash table and return exactly the rows of their definition, by one key or several, for every key type and any number of threads, as long as the result fits in a dataframe. See `toRows_joinOn` in [`Tabulean/Api/Join.lean`](Tabulean/Api/Join.lean), and [`Tabulean/Api/JoinFull.lean`](Tabulean/Api/JoinFull.lean) for `fullJoin` and `crossJoin`, and `toRows_joinWith` in [`Tabulean/Api/JoinWith.lean`](Tabulean/Api/JoinWith.lean).
- `unique` and `valueCounts` also run on hash tables and return exactly the rows of their definition (`toRows_unique`, `toRows_valueCounts`). `concat` returns the rows of its inputs in order, as long as the total fits in a dataframe (`toRows_concat`), and so does `unpivot` (`toRows_unpivot`).
- `sort` gives the same rows, sorted: each row is at or before all the later ones, for any list of keys. Floats are ordered as in polars, with NaN above every other value (`sort_pairwise`, `sort_perm`). It runs on a radix sort whose result is checked at run time, and it is exactly the stable merge sort of the rows, for any number of threads (`toRows_sort`). `topK` and `bottomK` give the first `k` rows of that full sort, without sorting everything (`toRows_topK`, `toRows_bottomK`).
- `dropNulls`, `withRowIndex` and the window expressions give the rows of their definition (`toRows_dropNulls`, `toRows_withRowIndex`, `toRows_withWindows`). Rolling windows look at exactly the last `w` rows of the group (`getElem?_rollList`). Each text and date function, and `round`, `isBetween`, `ceil`, `sign` and others, has a theorem that says what it computes (`eval_*`): `str.lenChars` counts characters, `str.contains` means "is a contiguous piece of the text", and `dt.hour` and `dt.truncate` up to weeks are exact (`eval_lenChars`, `eval_contains`, `hour_spec`, `truncate_fixed`).
- Skipping row groups by their statistics loses no row that the filter keeps, if the statistics in the file are correct. See `readChunksWhere_filter` in [`Tabulean/Proof/ParquetSkip.lean`](Tabulean/Proof/ParquetSkip.lean). Under the same assumption, a `scanParquet` plan gives the rows of reading everything first. See `ScanPlan.exec_spec` in [`Tabulean/Api/ScanSkip.lean`](Tabulean/Api/ScanSkip.lean).
- Parquet metadata: page headers and the file footer, as written here, are read back unchanged by the Thrift decoder, within the format's size limits. See [`Tabulean/Proof/ParquetHeaders.lean`](Tabulean/Proof/ParquetHeaders.lean).
- Parquet round trip: writing a dataframe and reading it back returns the same rows, for every column type, with or without nulls, with the default write options or any other, within size limits (for strings: valid UTF-8, less than 2 GiB per column and at most 512 MiB per page of rows). This covers Snappy, ZSTD and no compression. See `read_write_all` in [`Tabulean/Proof/ParquetAll.lean`](Tabulean/Proof/ParquetAll.lean).
- Text stays well formed: strings read from any file and those of `ofRows` have valid offsets and valid UTF-8 (`readBytes_wf`, `dfWF_ofRows`), and every verb that returns a dataframe keeps them so, the `.str` functions and lazy plans over dataframes included (`dfWF_join`, `dfWF_agg`, `dfWF_run` and others). So the result can be written to Parquet and read back with up to 512 MiB of text per column (`read_write_wf`). Only an expression with a text kernel written by hand needs its own proof. See [`Tabulean/Proof/ParquetTextVerbs.lean`](Tabulean/Proof/ParquetTextVerbs.lean).
- Concurrency, in a model with shared memory and any scheduler: task graphs of the shapes the library uses have no data race and always end with the one-thread result. That the code follows its graph, and the Lean runtime itself, are trusted, not proved. See [docs/concorrencia.md](docs/concorrencia.md) (in Portuguese).

**Tested only**
- Parquet files from other tools, including the `DELTA_BINARY_PACKED`, `DELTA_LENGTH_BYTE_ARRAY`, `DELTA_BYTE_ARRAY` and `BYTE_STREAM_SPLIT` encodings, and files written here when read by other tools; and reading GZIP and ZSTD data compressed by other tools: checked against pyarrow, with edge cases and fuzzing.
- `dt.truncate` by month, quarter and year.
- That the results are those of polars, including how `round` treats halves and the Unicode tables of `toLowercase` and `toUppercase`: compared with polars 2.2.0.

## Known limitations

- **Most API operations are slower than polars.** The comparison is between the fastest public mode of each side: eager, lazy or streaming in polars; eager, lazy plan or `Parquet.readWhere` here. Tables from before 2026-12-23 compared with eager polars only, and claimed more wins. On 3 million rows, from the [full table](docs/desempenho.md) of 78 operations measured on 2026-12-23, the median operation takes 1.6 times as long as in polars with 16 threads, and 2.2 times with one thread. With 16 threads:
  - Faster, in 14 of the 78: `min` and `max` of text on a whole dataframe, `valueCounts`, `dt.hour`, `dt.second`, `cumSum` and `nUnique` over groups, `abs(a - b) <= 30`, writing Parquet, and the top 10 groups by total. In five of them the difference is under 10%: `sort` by a number, `join` on two keys, `quantile` per group, `totalDays` and `rollingSum` over 7 rows.
  - 3 to 7 times as long: `filterE` followed by a sum or a mean, `forwardFill`, filtering while reading a file, `std` per group, `min` and `max` of text per group, and `str.head` on text with accents.
  - `concat` and `shift` without `over` copy the data, and polars does not: 20 ms and 1 ms, against less than 0.1 ms.
- **Other datasets show larger gaps,** also against the fastest mode of polars, with 16 threads:
  - [H2O db-benchmark](docs/desempenho-h2o.md), 10 million rows: slower in all 35 queries, 1.4 to 10 times as long.
  - [TPC-H](docs/desempenho-tpch.md), 20 of the 22 queries, after converting `DECIMAL` and `DATE` columns: slower in all, 1.2 to 8 times as long.
  - [Synthetic Parquet files](docs/desempenho-parquet.md): reading takes 0.8 to 3.8 times as long, writing 0.4 to 3.4 times, and queries that start from a file with 300 row groups 5 to 9 times.
- **With one thread, the gap is usually larger:** 10 to 15 times for `rollingMax` over 7 rows, `forwardFill`, `ceil`, `sum` and `mean` on a whole dataframe, comparing two `float64` columns, and `filterE` followed by a sum or a mean. Computing expressions in parallel blocks also has a cost there: with `LEAN_NUM_THREADS=1`, simple arithmetic took 5% to 15% longer than in a single pass when that was measured. `(threads := 1)` avoids it.
- **The lazy plan covers few operations.** It has no `join`, `topK`, windows or `unique`, and `sort` and `head` in a plan sort everything: use `topK`. On data in memory it is faster than the eager methods mainly when a `filter` comes before a `select`, a `withColumns`, another `filter`, a `groupBy` or an `agg`, because the kept rows are not copied in between; elsewhere it runs the same steps. It also helps when it skips row groups of a Parquet file, or groups while reading a large one.
- There are no regular expressions, CSV files or `pivot`. The [list of what is missing](docs/interfaces.md#o-que-falta-do-polars) is in Portuguese.
- Nested columns, INT96, codecs other than Snappy, GZIP and ZSTD, and page CRC checks are not supported. Writing has no GZIP.
- **Some Parquet types are refused, with an error that names the column and its type:** decimals with more than 18 digits and times in milliseconds. The other columns of the same file can still be read. A Parquet `DATE` (`date32`) is read as `date`.
- The time zone of a Parquet timestamp is dropped, without a warning. The values stay in UTC, and so do `.dt.hour` and the other date expressions.
- **Adding more than about 20 columns at once to a wide dataframe may not compile:** the error names the type class `Upsert`. In one `withColumns` or `withWindows`, the most that compiled was 23 new columns on a dataframe with 19, 16 on one with 60, and 10 on one with 100. Split the call in two, or put `set_option synthInstance.maxSize 1000` before the definition.
- Error messages are in Portuguese.

## Build and test

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (a Lean 4 nightly). There are no Lake dependencies.

```bash
git clone https://github.com/lhcnetop/tabulean
cd tabulean
lake build                              # compiles the library and checks every proof
lake env lean scripts/Axiomas.lean      # fails on any axiom beyond Lean's three standard ones
lake build tabulean-tests mem-check
.lake/build/bin/tabulean-tests
.lake/build/bin/mem-check               # differential tests of the kernels, a few seconds
```

The full suite also compares results with pyarrow, polars and duckdb. It needs Python 3.12:

```bash
pip install -r scripts/requirements.txt
bash scripts/check.sh --sem-taxi        # what CI runs
```

Without `--sem-taxi`, it also uses NYC TLC yellow taxi files from the folder in `BENCH_DATA` (not included here).

`scripts/bench.py` times every public mode of the API against polars in eager, lazy and streaming mode, with 1 and 16 threads, and compares the fastest of each side. The results are in [docs/desempenho.md](docs/desempenho.md) (in Portuguese).

On Linux and macOS, `lake check` replays all proofs in a separate process. CI runs it on every pull request.

## Contributing

Changes go through pull requests. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Notes (in Portuguese)

[API](NOTAS-api.md) · [I/O and codecs](NOTAS-io.md) · [Kernels](NOTAS-mem.md) · [API decision](docs/API-decisao.md)

## Authorship and license

By [lhcnetop](https://github.com/lhcnetop), developed with Claude Code. Licensed under [Apache-2.0](LICENSE).
