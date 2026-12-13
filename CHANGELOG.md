# Changelog

Tabulean is in the `0.x` series: a minor version may break code, and the entry says what changed. Each entry separates what is **proved** from what is only **tested**.

## Unreleased (will become 0.1.0)

First public version.

### Library

- `DataFrame σ` with the schema in the type, over Arrow-layout columns: `bool`, `int32`, `int64`, `float32`, `float64`, `utf8` and `timestamp`, all nullable.
- Polars-style API: expressions, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, `unique`, and a lazy plan with an optimizer.
- Parquet reader and writer for flat tables. Snappy, GZIP and ZSTD decompression in Lean.
- `parquet_schema%` reads a file's schema at compile time.
- Parallel kernels for filter, aggregation, radix sort, hash group-by and hash join.

### Proved

- API verbs compute their row-level definition (`toRows_*`).
- `groupBy(...).agg(...)` gives the rows of its definition on every execution path, for every key type and number of threads (`toRows_agg`).
- The parallel group-by kernel computes its list-level specification, with bit-identical sums (`build_spec`). It assumes fewer than 2^31 rows.
- Parallel sums, counts and filters do not depend on the number of tasks. The lazy optimizer preserves the meaning of a plan.

### Tested only

- Parquet reader, writer and codecs; radix sort, hash join, top-k and the `groupIdx` kernel.

### Verification

- CI compiles the library, runs the test suite, follows the README in an empty project and replays the proofs with `lake check`.
- `scripts/Axiomas.lean` fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` and `unsafe`.
- The quick test suite went from 6.5 minutes to about 30 seconds. The parallel top-k kernel is now tested with values spread over all blocks; before, a defect in merging blocks would have gone unnoticed.
