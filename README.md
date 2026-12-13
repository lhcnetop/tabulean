# Narvalean

Typed dataframes in pure Lean 4: Arrow memory layout, Parquet reader and writer, a polars-style API, and theorems about the data and the pipelines.

> **Status: early work in progress.** The API is unstable, the Lean namespace is still `Frame`, and most design notes are in Portuguese. First commit 2026-12-10, published 2026-12-13.

```lean
(df.filterE (col "fare_amount" >. 10.0 &&& col "passenger_count" >=. 2)).sort [desc (col "fare_amount")]
(df.groupBy ["PULocationID"]).agg aggs![s := (col "fare_amount").sum, n := len]
```

## What is here

- **Columns and dataframes.** `DataFrame σ` carries its schema in the type, so column names and types are checked at compile time. Buffers follow the Arrow layout (values, validity bitmap, string offsets).
- **Parquet.** Reader and writer for flat tables, with Snappy, GZIP and ZSTD decompression written in Lean. There is no FFI and no C. `parquet_schema%` reads a file's schema at compile time.
- **Polars-style API.** Expressions with a denotation, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, and a small lazy plan with a proved optimizer.
- **Parallel kernels.** Filter, aggregation, radix sort, hash group-by and hash join.

## What is proved, and what is only tested

There is no `sorry`, `native_decide`, `implemented_by` or `unsafe` in the library.

**Proved**
- Read-after-write laws for the byte buffers, and the meaning of `filter`, `take` and the API verbs on rows.
- Parallel sums, counts and filters give the same result as their specification, whatever the number of tasks.
- The lazy optimizer preserves the meaning of a plan.

**Tested only**
- The Parquet reader and writer and the codecs: checked against pyarrow, with edge cases and fuzzing.
- Radix sort, hash join and the hash group-by kernels: differential tests against simple list specifications.

**Proof in progress:** that the fast group-by kernel (`groupAgg`) equals the API specification. The list-level model, float bit round trip and linear-probing invariant are done, in [`Frame/Proof`](Frame/Proof) and [`Frame/Api/GroupSpec.lean`](Frame/Api/GroupSpec.lean). The link to the actual `ByteArray` code is not done yet.

## Known limitations

- The API's `groupBy` still runs the reference version, which is quadratic. The fast kernels exist but must be called directly.
- Reading Parquet is still slower than polars.
- Nested columns, `DELTA_*` encodings, decimals, INT96 and page CRC checks are not supported.
- NaN follows polars in equality (`NaN == NaN`), but not yet in `<` and `>`.

## Build and test

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (a Lean 4 nightly). There are no Lake dependencies.

```bash
lake build
lake build frame-tests mem-check
.lake/build/bin/frame-tests
.lake/build/bin/mem-check      # differential tests, takes a few minutes
```

`scripts/check.sh` runs the full suite, including the comparisons with pyarrow and polars. It needs Python with `pyarrow` and `polars`, and the NYC TLC yellow taxi files in the folder given by `BENCH_DATA` (not included here).

## Related work

- [lean-columnar](https://github.com/tripp-smith/lean-columnar): Parquet reader and writer for Lean 4, with optional native codecs, plus Avro, ORC and Arrow IPC readers.
- [lean-arrow](https://github.com/co-dh/lean-arrow): Arrow columns and tables in Lean 4, with C++ code.
- [lean-zip](https://github.com/kim-em/lean-zip) and [lean-zstd](https://github.com/kim-em/lean-zstd): DEFLATE and Zstandard in Lean with formal correctness proofs. The codecs here are separate code and are not verified.

## Notes (in Portuguese)

[API](NOTAS-api.md) · [I/O and codecs](NOTAS-io.md) · [Kernels](NOTAS-mem.md) · [API decision](docs/API-decisao.md)

## Authorship and license

By [lhcnetop](https://github.com/lhcnetop), developed with Claude Code. Licensed under [Apache-2.0](LICENSE).
