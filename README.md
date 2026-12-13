<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-escuro.svg">
    <img alt="Tabulean" src="assets/wordmark-claro.svg" height="72">
  </picture>
</p>

<p align="center"><b>Typed dataframes for Lean 4, with machine-checked proofs.</b></p>

<p align="center"><a href="https://github.com/lhcnetop/tabulean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/lhcnetop/tabulean/actions/workflows/ci.yml/badge.svg?branch=main"></a></p>

Tabulean is a dataframe library written entirely in Lean 4, with no FFI and no C. The schema is part of the type, so a missing column is a compile error. Columns use the Apache Arrow memory layout, Parquet is read and written in pure Lean, and the API follows the style of polars.

> **Status: early work in progress.** The API is unstable, and most design notes are in Portuguese. First commit 2026-12-10, published 2026-12-13.

```lean
(df.filterE (col "fare_amount" >. 10.0 &&& col "passenger_count" >=. 2)).sort [desc (col "fare_amount")]
(df.groupBy ["PULocationID"]).agg aggs![s := (col "fare_amount").sum, n := len]
```

## Getting started

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. In an empty folder:

1. Copy [`lean-toolchain`](lean-toolchain) from this repository. Tabulean needs this exact Lean version, a nightly.
2. Create `lakefile.toml`:

   ```toml
   name = "trips"
   defaultTargets = ["trips"]

   [[require]]
   name = "tabulean"
   git = "https://github.com/lhcnetop/tabulean"
   rev = "main"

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
- **Parquet.** Reader and writer for flat tables, with Snappy, GZIP and ZSTD decompression written in Lean. There is no FFI and no C. `parquet_schema%` reads a file's schema at compile time.
- **Polars-style API.** Expressions with a denotation, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, `unique`, `concat`, and a small lazy plan with a proved optimizer.
- **Parallel kernels.** Filter, aggregation, radix sort, hash group-by and hash join.

## What is proved, and what is only tested

There is no `sorry`, `native_decide`, `implemented_by` or `unsafe` in the library, and the proofs use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [`scripts/Axiomas.lean`](scripts/Axiomas.lean) checks this on every pull request.

**Proved**
- Read-after-write laws for the byte buffers, and the meaning of `filter`, `take` and the API verbs on rows.
- Parallel sums, counts and filters give the same result as their specification, whatever the number of tasks.
- The lazy optimizer preserves the meaning of a plan.
- The fast group-by kernel (`groupAgg`: hash table, direct addressing, parallel merge) computes its list-level specification for any number of tasks: same groups, same order, same counts, and bit-identical sums. See `build_spec` in [`Tabulean/Proof/MergeAgg.lean`](Tabulean/Proof/MergeAgg.lean). It assumes fewer than 2^31 rows and buffers that fit in the address space.
- The API's `groupBy(...).agg(...)` returns exactly the rows of its row-by-row definition on every execution path (parallel kernel or hash grouping), for every key type and any number of threads. Float keys follow polars: all `NaN`s are one group and `-0.0 = 0.0`. See `toRows_agg` in [`Tabulean/Api/Agg.lean`](Tabulean/Api/Agg.lean).
- The API's `join` (inner and left), `semiJoin` and `antiJoin` run on a parallel hash table and return exactly the rows of their definition, for every key type and any number of threads, as long as the result fits in a dataframe. See `toRows_join` in [`Tabulean/Api/Join.lean`](Tabulean/Api/Join.lean).
- `unique` and `valueCounts` also run on hash tables and return exactly the rows of their definition (`toRows_unique`, `toRows_valueCounts`). `concat` returns the rows of its inputs in order, as long as the total fits in a dataframe (`toRows_concat`).
- Parquet metadata: page headers and the file footer, as written here, are read back unchanged by the Thrift decoder, within the format's size limits. See [`Tabulean/Proof/ParquetHeaders.lean`](Tabulean/Proof/ParquetHeaders.lean).

**Tested only**
- The rest of the Parquet reader and writer, and the codecs: checked against pyarrow, with edge cases and fuzzing.
- Radix sort, top-k, the older `groupIdx` kernel and the low-level joins `innerJoin` and `leftJoin`: differential tests against simple list specifications.

## Known limitations

- `groupBy` uses the parallel kernel only for one fixed-width key with `len`, `count`, `nullCount`, and `sum`/`mean` of `float64`. Other keys and aggregations use single-threaded hash grouping, several times slower.
- The `nUnique` aggregation still runs its simple reference version, which compares each row with every distinct value found so far in the group.
- `concat` is not optimized: it copies the columns row by row, two dataframes at a time.
- `sort` is a single-threaded merge sort. The faster radix sort kernel is not proved, so the API does not use it.
- Reading Parquet is still slower than polars.
- Nested columns, `DELTA_*` encodings, decimals, INT96 and page CRC checks are not supported.
- NaN follows polars in equality (`NaN == NaN`), but not yet in `<` and `>`.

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

On Linux and macOS, `lake check` replays all proofs in a separate process. CI runs it on every pull request.

## Contributing

Changes go through pull requests. See [CONTRIBUTING.md](CONTRIBUTING.md).

## Related work

- [lean-columnar](https://github.com/tripp-smith/lean-columnar): Parquet reader and writer for Lean 4, with optional native codecs, plus Avro, ORC and Arrow IPC readers.
- [lean-arrow](https://github.com/co-dh/lean-arrow): Arrow columns and tables in Lean 4, with C++ code.
- [arrow-lean](https://github.com/proofinity-it/arrow-lean): Arrow for Lean 4 implemented in C, with IPC and a Parquet writer.
- [sqlemma](https://github.com/lgingerich/sqlemma): verified SQL relational algebra laws and a query normalizer.
- [lean-zip](https://github.com/kim-em/lean-zip) and [lean-zstd](https://github.com/kim-em/lean-zstd): DEFLATE and Zstandard in Lean with formal correctness proofs. The codecs here are separate code and are not verified.

## Notes (in Portuguese)

[API](NOTAS-api.md) · [I/O and codecs](NOTAS-io.md) · [Kernels](NOTAS-mem.md) · [API decision](docs/API-decisao.md) · [Positioning and gaps](docs/posicionamento.md)

## Authorship and license

By [lhcnetop](https://github.com/lhcnetop), developed with Claude Code. Licensed under [Apache-2.0](LICENSE).
