**Typed dataframes for Lean 4, with machine-checked proofs.**

Tabulean is a dataframe library written entirely in Lean 4, with no FFI and no C. The schema is part of the type, so a misspelled column is a compile error. Columns use the Apache Arrow layout, Parquet is read and written in pure Lean, and the API follows the style of polars. This is the first version.

```toml
[[require]]
name = "tabulean"
git = "https://github.com/lhcnetop/tabulean"
rev = "v0.1.0"
```

Use the exact Lean version in [`lean-toolchain`](https://github.com/lhcnetop/tabulean/blob/v0.1.0/lean-toolchain), a nightly. The [README](https://github.com/lhcnetop/tabulean/blob/v0.1.0/README.md#getting-started) has a complete first program.

## What is in it

- `select`, `withColumns`, `filterE`, `sort`, `topK`, `groupBy`/`agg`, `unique`, `concat`, `unpivot`, and inner, left, right, full, cross, semi and anti joins.
- Number, text (`.str`) and date (`.dt`) expressions, and windows with or without `over`.
- Parquet for flat tables, and a lazy plan over a file that reads only the columns and row groups it needs.
- Data contracts: a check at run time gives a proof that later theorems can use.

## What is proved

Fast code is tied to its meaning by theorems. `groupBy(...).agg(...)` runs a parallel hash kernel, and a proof says that it returns exactly the rows of a simple row-by-row definition, for any number of threads. The same holds for `sort`, `topK`, `unique`, `valueCounts` and, as long as the result fits in a dataframe, the joins, `concat` and `unpivot`.

Writing a dataframe to Parquet and reading it back gives the same rows, for every column type and every write option (`read_write_all`). Text must be valid UTF-8, with less than 2 GiB per column and at most 512 MiB per page of rows.

You can check all of this yourself:

```bash
git clone --branch v0.1.0 https://github.com/lhcnetop/tabulean && cd tabulean
lake build                           # checks every proof
lake env lean scripts/Axiomas.lean   # only Lean's three standard axioms
```

## What is only tested

- Reading Parquet files from other tools, and other tools reading ours. GZIP and ZSTD decompression, and Snappy data compressed by other tools.
- That results match polars. The theorems are about our own definitions; the match with polars 2.2.0 is checked by tests.
- `dt.truncate` by month, quarter and year.

The proofs trust the Lean kernel, and running the code also trusts the Lean compiler and runtime.

## Limits

- **The API will change.** In the `0.x` series, a minor version may break code; the changelog says how.
- **It is often slower than polars.** The comparisons below are with polars in eager mode; its lazy and streaming modes are faster in many operations, so the real gap is larger. On 3 million rows with 16 threads, some operations are as fast or faster, such as `groupBy` with one integer key, `valueCounts`, `topK`, writing Parquet and the `.dt` functions. Most of the others take up to 6 times as long. The worst cases are `shift` without `over` (46 times), `rollingMax` over 100 rows (24), `diff` (17), `min` and `max` of `float32` on a whole dataframe (9) and `semiJoin` on text with `nullsEqual` (8). With one thread the gap is often larger: `rollingMax` over 100 rows takes 190 times as long. See the [full table](https://github.com/lhcnetop/tabulean/blob/v0.1.0/docs/desempenho.md).
- **Parquet:** no nested columns, decimals, dates, times, `uint32`, `uint64`, or timestamps other than microseconds. Such columns give an error that names them. The time zone of a timestamp is dropped without a warning. Writing uses Snappy or no compression. Skipping row groups trusts the statistics in the file; `scanParquet σ path (useStatistics := false)` does not skip any.
- **Not there yet:** CSV, regular expressions, `pivot`, and converting between text and dates.
- Adding many columns in one call to a wide dataframe may need `set_option synthInstance.maxSize 1000`.
- Error messages and most design notes are in Portuguese.
- On Windows, keep the project in a folder with a short path.

## Same as polars, but easy to miss

- `round` sends a value halfway between two to the even one: `2.5` becomes `2`, not `3`. `round 0 .halfAwayFromZero` gives `3`.
- `abs` of `-0.0` is `0.0`.
- `NaN` is equal to itself and above every other number, in comparisons, `sort`, `min` and `max`.
- A null key has no match in a join, unless you pass `(nullsEqual := true)` to `joinWith`, `semiJoin` or `antiJoin`.

## Different from polars

- `str.contains`, `replace` and `replaceAll` always take literal text.
- `toLowercase` turns a final `Σ` into `σ`, not `ς`, and `İ` into `i`.
- Counts and row indexes are `int64`, not `UInt32`.
- A `quantile` outside 0 to 1 gives null, and so does a rolling window whose `minSamples` is larger than the window. In polars both are errors.

If you used `main` before this version, the [changelog](https://github.com/lhcnetop/tabulean/blob/v0.1.0/CHANGELOG.md#changed) lists what changed, `round` and `abs` included.
