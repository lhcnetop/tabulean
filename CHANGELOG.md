# Changelog

Tabulean is in the `0.x` series: a minor version may break code, and the entry says what changed. Each entry separates what is **proved** from what is only **tested**.

## Unreleased

### Removed

- The low-level joins `DataFrame.innerJoin` and `DataFrame.leftJoin`, and the per-group aggregations of `GroupIdx` (`size`, `sumI64`, `sumF64`, `meanF64` and the others), which had tests but no proofs. Use `join`, or `joinWith` with `(coalesce := false)` to keep the key columns of both sides, and `groupBy` with `agg`. Unlike the old joins, these add the suffix `_right` to repeated column names. ([#127](https://github.com/lhcnetop/tabulean/pull/127))
- The low-level kernels `DataFrame.sortByFast`, `Column.argsortFast`, `DataFrame.takePerm`, `Column.topKF64` and `DataFrame.groupIdx` (with `GroupIdx`), which had tests but no proofs. Use `sort`, `topK` and `groupBy` with `agg`. `sort` puts nulls first unless the key has `(nullsLast := true)`. `topK` returns rows, and counts NaN as the largest value, while `topKF64` dropped it. ([#185](https://github.com/lhcnetop/tabulean/pull/185), [#186](https://github.com/lhcnetop/tabulean/pull/186))

### Deprecated

- `Expr.floordiv` is now `Expr.tdiv`, because it rounds toward zero. The old name still works, with a warning. ([#178](https://github.com/lhcnetop/tabulean/pull/178))

### Library

#### Dataframes

- Lazy plans accept `groupBy … agg`, over dataframes and over `scanParquet`: `((scanParquet σ path).groupBy ["k"]).agg aggs![n := len]`. A plan over a file reads only the columns that the keys and the aggregations use. The rows are those of `DataFrame.groupBy` (`PlanOf.denote_groupBy`), and `ScanPlan.exec_spec` covers the new node.
- A lazy `groupBy … agg` over a Parquet file aggregates while it reads, a few row groups at a time, instead of loading the table first. The result is the same bit for bit, `float64` sums included, wherever the row groups are cut (`AggStream.streamAgg_spec`). It falls back to loading everything when the file has few row groups, when an aggregation needs all the values of a group (such as `median`) or is the `mean` of an integer column, or when there are too many groups for the memory to shrink.
- `withColumns` and `withWindows` accept many more new columns at once on wide dataframes, without `set_option synthInstance.maxSize`: 23 instead of 5 on a dataframe with 19 columns, and 10 instead of 1 on one with 100. ([#136](https://github.com/lhcnetop/tabulean/pull/136))
- New column type `date`, days since 1970-01-01, like `Date` in polars. It works in filters, `sort`, `groupBy`, joins and windows, and `.dt` has `year`, `month`, `day`, `weekday`, `quarter`, `ordinalDay` and `truncate`. Parquet `DATE` columns, refused before, can be read and written. The difference between two `date` columns is still missing. ([#167](https://github.com/lhcnetop/tabulean/pull/167))
- `minHorizontal` and `maxHorizontal`, the minimum and maximum of several columns row by row, and the whole days between two timestamps, `(a - b).dt.totalDays`. ([#162](https://github.com/lhcnetop/tabulean/pull/162))
- `Expr.floorDiv` and `Expr.floorMod` for `int32` and `int64` round down, like `//` and `%` in Python and polars. They are proved equal to `Int.fdiv` and `Int.fmod`. ([#178](https://github.com/lhcnetop/tabulean/pull/178))

#### Text comparison

Each function has a theorem (`eval_*`) that ties the result of each row to its definition on characters.

- `.str.levenshtein` and `.str.levenshteinAtMost`, between two columns or a column and a fixed text. The distance is proved to be zero only for equal texts, symmetric, and to follow the triangle inequality. ([#164](https://github.com/lhcnetop/tabulean/pull/164), [#168](https://github.com/lhcnetop/tabulean/pull/168))
- `.str.cosine` and `.str.jaccard` on character trigrams, `.str.cosineAtLeast` and `.str.jaccardAtLeast` without rounding, `.str.jaroWinkler`, `.str.hamming`, `.str.commonPrefixLen` and `.str.lcsLen`. `cosine` and `jaccard` give null when a text has fewer than 3 characters. ([#172](https://github.com/lhcnetop/tabulean/pull/172))
- `.str.normalize`, `.str.stripAccents` and `.str.collapseSpaces`, to compare names written in different ways. **Tested only:** the table of accents, against Unicode 15.0. `ø`, `ł`, `ß` and `æ` do not change. ([#166](https://github.com/lhcnetop/tabulean/pull/166))

#### Guarantees about rules

- `Tabulean.Guarantees` takes a list of cases, as conditions on the columns, and the assumptions about the data, and looks for rows that fall in no case. It answers that the cases are complete, shows a row that is missing, or says that it could not decide. Both answers are proved: "complete" holds for any data that meets the assumptions, and the row it shows falls in no case. There is no Python API yet. ([#174](https://github.com/lhcnetop/tabulean/pull/174))
- Conditions can compare sums and differences of columns, such as `total_days(payment - issue) <= 30`, and take integer overflow into account. ([#175](https://github.com/lhcnetop/tabulean/pull/175))
- Conditions can count related rows of other tables, such as "exactly one contract in force on the date of the invoice". The example then shows the rows of each table. ([#176](https://github.com/lhcnetop/tabulean/pull/176))

#### Python package

An early package in [`python/`](python/README.md), with the names of polars and no need to know Lean. It is not on PyPI, and installing it with `pip` is not tested.

- Read and write Parquet, filter, select, sort, group and join, and convert from and to polars, pandas and pyarrow. The work runs in `tabulean-engine`, a separate process written in Lean, with the same operations as the library. **Tested only:** how the engine reads a plan, against polars. ([#163](https://github.com/lhcnetop/tabulean/pull/163), [#170](https://github.com/lhcnetop/tabulean/pull/170))
- Data goes to the engine and back in memory, as Arrow buffers through a pipe, without temporary files. The engine checks the sizes, offsets and UTF-8 of every buffer (**tested only**). A dataframe made in memory stays in the engine until nothing uses it; if the engine stops, using that data raises `DataLostError`. The same is meant to happen in the child of a `fork`, which is **not tested**. ([#191](https://github.com/lhcnetop/tabulean/pull/191))
- The engine is in `Tabulean.Dyn`, which `import Tabulean` does not bring. ([#177](https://github.com/lhcnetop/tabulean/pull/177))

#### Parquet

- Parquet files can be written in ZSTD: `df.writeParquet path { codec := .zstd }`. In one measurement, a month of NYC taxi trips took 28% less space than in Snappy, and about twice as long to write. Snappy is still the default. The round-trip theorems (`read_write_all` and the others) cover the new option. **Tested only:** that pyarrow reads these files. ([#122](https://github.com/lhcnetop/tabulean/pull/122))
- `IO.Zstd.compress`: ZSTD compression in Lean, with results about as small as those of `libzstd` at levels 1 to 3. Each result is decompressed and compared before it is returned; if they differ, the data goes in a ZSTD frame without compression. So decompressing it always gives the original bytes (`IO.Zstd.decompress_compress`). ([#121](https://github.com/lhcnetop/tabulean/pull/121))

#### Performance

"Faster" compares with 0.1.0. The numbers are provisional, measured one change at a time, and `docs/desempenho.md` has a new table of 60 operations against polars, with the times of 0.1.0 in the last column. With one thread, `filterE` with `isIn` is 5% to 6% slower than in 0.1.0.

- `rank` and `rankAverage` with `over` sort each group of partitions by itself, in pieces that fit in the cache: about 3 times faster on 3 million rows, with 1 and with 16 threads. `rank_f` and `rankAverage_f` did not change. ([#116](https://github.com/lhcnetop/tabulean/pull/116))
- `rank` and `rankAverage` check the order and find the ties in a single pass that reads each value once: about 4 times faster than in 0.1.0 without `over`, and 4 to 6 times with it, on 3 million rows. ([#150](https://github.com/lhcnetop/tabulean/pull/150))
- Comparing a text column with a literal (`==.`, `!=.`, and `isIn` with up to 3 texts) checks the length and the first 8 bytes of each row in one step, and no longer validates the UTF-8 of the column (`textEqLitK`, `lossyGo_exact`). ([#117](https://github.com/lhcnetop/tabulean/pull/117))
- Integer `+`, `-` and `*`, between columns and with literals, is about twice as fast on one thread; unary `-`, `abs`, `sign` and `clip` are 20% to 30% faster. The loops read and write through a machine-word index, proved equal to the previous ones (`DType.buildIx`, `DType.loadOff`). ([#118](https://github.com/lhcnetop/tabulean/pull/118))
- `sort`, `filterE` and `dropNulls` copy the chosen rows of each column in parallel blocks, text included, when the result has more than 262,144 rows. On 3 million rows, 10 columns and 16 threads, `sort` takes about a third less time. With `LEAN_NUM_THREADS=1` and the default `threads`, `sort` is 5% to 20% **slower**; `(threads := 1)` avoids it. ([#119](https://github.com/lhcnetop/tabulean/pull/119))
- `shift`, `diff` and `pctChange` without `over` no longer number partitions: `shift` of a fixed-width column copies its bytes, and `diff` is a single loop. On 3 million rows they take about a quarter of the time with 16 threads, and about a third with one. ([#128](https://github.com/lhcnetop/tabulean/pull/128))
- `rollingMax` and `rollingMin` without `over` take linear time, whatever the window size. Over 100 rows, `rollingMax` on 3 million `float64` goes from 79 to 5 ms with 16 threads, and from 629 to 26 ms with one. With `over` they still take longer as the window grows. ([#129](https://github.com/lhcnetop/tabulean/pull/129))
- `rollingSum` and `rollingMean` without `over` are faster on long windows. The sum of integers takes linear time, whatever the window size; with `float64` the time still grows with the window, so that the result does not change. ([#131](https://github.com/lhcnetop/tabulean/pull/131))
- `min` and `max` of a `float32` column over the whole frame take about a fifth of the time with one thread, and about a ninth with 16, when the column has no nulls. A column with only `NaN` is slower than before. ([#132](https://github.com/lhcnetop/tabulean/pull/132))
- `semiJoin` and `antiJoin` on one text key compare bytes instead of building a string per row. On 3 million rows, `semiJoin` is 2 to 5 times faster and `antiJoin` 1.4 to 2.4 times. ([#133](https://github.com/lhcnetop/tabulean/pull/133))
- `abs` of `float64`, and `clip` of `float64` and `float32`, work on the stored bits. With `float64`, they take about 40% less time with one thread, and about the same with 16. ([#134](https://github.com/lhcnetop/tabulean/pull/134))
- `unpivot` builds each output column once, at its final size. With 3 columns of 3 million rows, it takes about a third of the time, with 1 and with 16 threads. ([#137](https://github.com/lhcnetop/tabulean/pull/137))
- `min` and `max` of a text column over the whole frame compare the first 8 bytes of each row, and the rest only in ties. On short ASCII text they are 4 to 8 times faster; on text with accents the gain is small. ([#138](https://github.com/lhcnetop/tabulean/pull/138))
- `groupBy` with one key of short texts takes about half the time, with 1 and with 16 threads. Texts of up to 3 bytes become 32-bit codes, and a sum stays in registers while the key repeats. ([#140](https://github.com/lhcnetop/tabulean/pull/140))
- `cumMax`, `cumMin`, `forwardFill` and `backwardFill` without `over` run in parallel, except on text columns. On 3 million rows, `cumMax` and `forwardFill` are about 4 times faster with 16 threads, and take 35% and 45% less time with one. ([#141](https://github.com/lhcnetop/tabulean/pull/141))
- `quantile` and `median`, per group and over groups, are 5 to 6 times as fast with one thread, and about 3 times with 16, on 3 million rows in 265 groups. Window functions over one integer key in a small range are faster too: `cumSum` takes about a third less time, and `shift` about a quarter less with one thread and a fifth less with 16. ([#143](https://github.com/lhcnetop/tabulean/pull/143))
- `nUnique` of integers in a small range, per group and over groups, is 7 to 8 times as fast with one thread, and about 4 times with 16, on the same data. With 150,000 groups, it takes 3% to 4% longer per group than before. ([#144](https://github.com/lhcnetop/tabulean/pull/144), [#146](https://github.com/lhcnetop/tabulean/pull/146))
- `unique` on integer columns in a small range is 7 to 8 times as fast with one thread, and 2.5 times with 16, on 3 million rows. Other columns with many repeated rows also gain: 3 to 4 times with one thread, and about a third less time with 16. ([#146](https://github.com/lhcnetop/tabulean/pull/146), [#149](https://github.com/lhcnetop/tabulean/pull/149))
- `sort` checks the order of the radix sort on the value of each row, read once as an integer with the same order. It takes 25% to 60% less time with one thread, depending on the keys, and up to a third less with 16. By a `float64` column it is no longer slower than 0.1.0 with one thread: about 10% faster, and about 40% faster with 16. ([#152](https://github.com/lhcnetop/tabulean/pull/152))
- `shift` with `over` is 2.6 times as fast as in 0.1.0 with one thread and 4 times with 16, on 3 million rows in 265 groups. `diff` with `over` takes about half the time it took before this change with one thread, and 60% less with 16. ([#153](https://github.com/lhcnetop/tabulean/pull/153))
- `slice`, `head'` and `tail` copy text as bytes instead of rebuilding each value: on one million rows with text, 4.7 ms instead of 180. In exchange, `dfWF_slice`, `dfWF_head'` and `dfWF_tail` now need the input to be well formed, like the theorems of the other verbs. ([#155](https://github.com/lhcnetop/tabulean/pull/155))
- `std` per group and over groups is about 2.5 times as fast with one thread, and takes about a quarter less time with 16. `mean` of integers per group is about twice as fast with one thread, and takes about 10% less time with 16. Both still give, bit for bit, the sum in row order. With 20,000 groups and 16 threads, they take 3% to 4% longer. ([#147](https://github.com/lhcnetop/tabulean/pull/147))
- `groupBy` with two or more integer keys in a small range takes about a third less time with one thread, and about 40% less with 16. Windows over such keys gain about as much. With almost one group per row, on up to 20,000 rows, it takes up to 9% longer. ([#149](https://github.com/lhcnetop/tabulean/pull/149))
- `groupBy` on several keys with many groups is up to 24 times as fast with 16 threads, on 10 million rows. With one thread, some group-bys on text keys are 15% to 25% **slower**. ([#165](https://github.com/lhcnetop/tabulean/pull/165))
- `nUnique` per group is up to twice as fast when there are many small groups and neither the keys nor the values are text. In the worst case measured, with one thread, it is 5% **slower**. ([#190](https://github.com/lhcnetop/tabulean/pull/190))
- `mean` of integer columns by group is 2.5 to 4 times as fast, with the same result as before. ([#169](https://github.com/lhcnetop/tabulean/pull/169))
- Inner `join` is up to twice as fast when some rows have no match and the key is unique on the right. ([#171](https://github.com/lhcnetop/tabulean/pull/171))
- Dividing `int32` and `int64` columns by a constant (`tdiv`, `%`, `floorDiv`, `floorMod`) is 2.5 to 4.8 times as fast with one thread when the values fit in ±2³¹. With 16 threads, `int32` is 1.5 to 1.9 times as fast and `int64` 1% to 6% **slower**. ([#189](https://github.com/lhcnetop/tabulean/pull/189))
- Integer division, remainder and text equality between two columns have their own loop for each type. ([#162](https://github.com/lhcnetop/tabulean/pull/162))
- Checking the UTF-8 of text with accents is about 4 times as fast, which speeds up the cheap `.str` functions. Text with mostly 3- and 4-byte characters, such as Chinese or emojis, does not gain. `Utf8.validate_eq` proves that the answer is that of `ByteArray.validateUTF8`. ([#180](https://github.com/lhcnetop/tabulean/pull/180))
- `levenshteinAtMost` on long texts depends on the limit and not on the length: with a limit of 10 edits, 3 to 11 times as fast with one thread. ([#173](https://github.com/lhcnetop/tabulean/pull/173))
- Each column type now declares its representation and memory layout once, which makes new types cheaper to add. Whole-column `min` and `max` of integers, dates, timestamps and booleans take about a quarter less time with one thread. ([#187](https://github.com/lhcnetop/tabulean/pull/187))

### Proved

- Every verb that returns a dataframe keeps its text columns well formed, with valid offsets and valid UTF-8, if those of its inputs are: `select`, `withColumns`, `sort`, `topK`, `unique`, `unpivot`, the joins, `groupBy`, the windows and the others, and lazy plans over dataframes (`dfWF_run`). This includes the `.str` functions that write new text, such as `replace`, `stripChars` and `toUppercase`. So the result can be written to Parquet and read back with the same rows, within the size limits (`read_write_wf`). An expression with a text kernel written by hand (`mapK`, `zipK`) needs its own proof. ([#120](https://github.com/lhcnetop/tabulean/pull/120))
- Concurrency, in a step-by-step model with shared memory and any scheduler: task graphs in which each task writes only its own result, and reads another's only after waiting for it, have no data race, and every schedule ends in the same state (`Conc.Graph.not_race`, `Conc.Graph.spec`). The Lean runtime is trusted, not proved. ([#123](https://github.com/lhcnetop/tabulean/pull/123))
- The graphs that model the parallel shapes of the library end, whatever the schedule, with the value of the library function, which is the one-thread value (`parCombine_yields`, `lanes_yields`, `gatherT_yields`, `forkJoin_yields`, `twoPhase_yields`, `pages_yields`). That the code divides the work and waits as its graph does was checked by reading, not proved. ([#124](https://github.com/lhcnetop/tabulean/pull/124))
- In a cost model with a free processor for each task, `parCombine` is strictly faster than one thread when creating, starting and awaiting the tasks, plus the blocks of the busiest task, cost less than all the blocks (`Conc.faster`, `Conc.faster_const`). The minimum gain (`gain`, `speedup`) and the limits (`serial_le`, `speedup_le`) are stated too. Memory bandwidth is not in the model, and measured gains are smaller. ([#125](https://github.com/lhcnetop/tabulean/pull/125))

### Verification and studies

- `scripts/Tarefas.lean` lists every function that creates tasks, with the theorem that covers it, and fails when a new use is not in the list. `scripts/check.sh` runs it. ([#124](https://github.com/lhcnetop/tabulean/pull/124))
- `docs/concorrencia.md` explains what is proved about tasks, what is trusted, and how the cost model compares with measurements (`conc-bench`). ([#125](https://github.com/lhcnetop/tabulean/pull/125))
- `docs/gpu.md` studies whether a GPU would help, with measurements (`scripts/gpu/medir.py`, `gpu-perfil`) and a cost model proved in `Tests/GpuCusto.lean`. The answer is not now: the library does not use the GPU, and the study is not part of it. ([#126](https://github.com/lhcnetop/tabulean/pull/126))
- `scripts/bench.py` groups its queries by dataset and tag. `--conjunto rapido` runs at least one query of each family in about 25 seconds, and `--etiqueta` adds those with a given tag. ([#157](https://github.com/lhcnetop/tabulean/pull/157))
- New benchmarks against polars: the H2O db-benchmark with 10 and 100 million rows ([#158](https://github.com/lhcnetop/tabulean/pull/158)), reading and writing synthetic Parquet files ([#159](https://github.com/lhcnetop/tabulean/pull/159)), and 20 of the 22 TPC-H queries, with a list of what the API lacks for the others ([#160](https://github.com/lhcnetop/tabulean/pull/160)). They show gaps that the taxi data did not, above all in grouping by several keys with many groups.
- `scripts/bench.py run … --memoria` measures the memory of each query against polars, and `docs/desempenho-memoria.md` has the results. In total, Tabulean usually takes about as much as polars or less; some group-bys with many groups take much more on top of the data. ([#179](https://github.com/lhcnetop/tabulean/pull/179))
- `docs/ineficiencias.md` explains, by cause, where the extra time against polars goes in the H2O and TPC-H queries. ([#188](https://github.com/lhcnetop/tabulean/pull/188))

## 0.1.0 (2026-12-14)

First public version.

### Library

#### Dataframes and verbs

- `DataFrame σ` with the schema in the type, over Arrow-layout columns: `bool`, `int32`, `int64`, `float32`, `float64`, `utf8` and `timestamp`, all nullable.
- Polars-style API: expressions, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, `semiJoin`, `antiJoin`, `unique`, `valueCounts`, `vstack`, `concat`, windows with `over`, and a lazy plan with an optimizer.
- `concat` and `vstack` join dataframes of the same schema, and `writeParquet` and `toParquetBytes` write one. Different schemas, or repeated column names when writing, do not compile. ([#9](https://github.com/lhcnetop/tabulean/pull/9))
- `dropNulls` removes rows with a null, `dropNullsIn` looks only at the chosen columns, and `withRowIndex` adds a row-number column (`int64`). A name that is already taken does not compile. ([#11](https://github.com/lhcnetop/tabulean/pull/11))
- `df.topK k [key (col "x")]` and `df.bottomK k [key (col "x")]`, with `(reverse := true)` per key as in polars. They sort only the rows that pass a cutoff taken from a sample. The result is always the first `k` rows of the full sort (`toRows_topK`, `toRows_bottomK`). ([#100](https://github.com/lhcnetop/tabulean/pull/100))
- `df.unpivot ["b", "c"] (index := ["a"])` turns columns into rows, with `variableName` and `valueName` as in polars. The columns must have the same type, checked at compile time (`toRows_unpivot`). ([#105](https://github.com/lhcnetop/tabulean/pull/105))
- `Examples/Taxi.lean`: a complete program on the NYC taxi data, from Parquet to Parquet, with a theorem that no trip is lost. ([#25](https://github.com/lhcnetop/tabulean/pull/25))

#### Joins

- `join`, `semiJoin` and `antiJoin` take several keys, as in polars: `df.join other ["a", "b"]`. A row with a null in any key has no match. `toRows_joinOn` covers one key or many; code with one key works as before. ([#72](https://github.com/lhcnetop/tabulean/pull/72))
- Join keys can have different names on each side, the `left_on` and `right_on` of polars: `df.join other (leftRight (leftOn := "a") (rightOn := "k"))`. There are two new joins, `fullJoin` and `crossJoin`, for `how="full"` and `how="cross"`, with `toRows_fullJoin` and `toRows_crossJoin`. As in polars, `fullJoin` keeps the key columns of both sides. ([#75](https://github.com/lhcnetop/tabulean/pull/75))
- `joinWith` takes the other options of the polars `join`, with the same names and defaults: `how` (`.inner`, `.left`, `.right` or `.full`), `suffix`, `nullsEqual` and `coalesce`. For example, `df.joinWith other "id" (how := .right) (suffix := "_r")`. The right join is new. `toRows_joinWith` states the result for every combination. ([#87](https://github.com/lhcnetop/tabulean/pull/87))
- `semiJoin` and `antiJoin` take `(nullsEqual := true)`, like `nulls_equal` in polars: a null key matches a null key (`toRows_semiJoinNulls`, `toRows_antiJoinNulls`). ([#103](https://github.com/lhcnetop/tabulean/pull/103))

#### Expressions

- `Expr` has `ceil`, `truncate`, `sign`, `cbrt`, `isFinite`, `isInfinite`, `isNotNan` and `fillNan`, with the results of polars. ([#107](https://github.com/lhcnetop/tabulean/pull/107))
- `round` takes `decimals` and `mode`, as in polars, and sends a value halfway between two to the even one: `2.5` becomes `2`. `(mode := .halfAwayFromZero)` gives `3` (`eval_round`). ([#111](https://github.com/lhcnetop/tabulean/pull/111))
- `isBetween` takes `closed`, as in polars: `.both` (the default), `.left`, `.right` or `.none` (`eval_isBetween`). `scanParquet` skips blocks with all four. ([#112](https://github.com/lhcnetop/tabulean/pull/112))
- Text expressions: `(col "s").str.lenChars` and `(col "s").str.contains "x"`. `contains` is always literal; there are no regular expressions. `utf8`, `float32` and `timestamp` columns can now be ordered, compared and used with `lit`. ([#12](https://github.com/lhcnetop/tabulean/pull/12))
- `(col "s").str.startsWith "x"`, `.str.endsWith "x"`, `.str.lenBytes` and `.str.slice offset length`. `slice` counts characters, and a negative offset counts from the end, as in polars. ([#38](https://github.com/lhcnetop/tabulean/pull/38))
- `(col "s").str.replace "a" "b"` and `.str.replaceAll "a" "b"`. The pattern is literal text, as in `contains`; `replace` takes the number of replacements as a third argument, 1 by default. ([#98](https://github.com/lhcnetop/tabulean/pull/98))
- `(col "s").str.stripChars`, `.str.stripCharsStart`, `.str.stripCharsEnd`, `.str.stripPrefix`, `.str.stripSuffix`, `.str.head` and `.str.tail`. Without an argument, `stripChars` removes Unicode white space. `stripList_spec` proves what is removed and what is left. ([#95](https://github.com/lhcnetop/tabulean/pull/95))
- `(col "s").str.toLowercase` follows Unicode 17, one character to one character. It differs from polars in two cases: a final `Σ` becomes `σ` instead of `ς`, and `İ` becomes `i`. ([#33](https://github.com/lhcnetop/tabulean/pull/33))
- `(col "s").str.toUppercase` follows Unicode 17, as in polars. One character may become two or three: `ß` becomes `SS` (`eval_toUppercase`). ([#108](https://github.com/lhcnetop/tabulean/pull/108))
- Date expressions on `timestamp` columns, without time zones: `(col "t").dt.year`, `.dt.hour` and `.dt.truncate (.h 1)`. `Timestamp.datetime 2023 1 31` builds a literal. ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- `(col "t").dt.month`, `.dt.day` and `.dt.weekday` (1 is Monday, 7 is Sunday). ([#35](https://github.com/lhcnetop/tabulean/pull/35))
- `(col "t").dt.minute`, `.dt.second`, `.dt.millisecond`, `.dt.microsecond`, `.dt.quarter` and `.dt.ordinalDay`. Milliseconds and microseconds count from the start of the second, and `time_spec` proves that day, hour, minute, second and microsecond add up to the instant. ([#94](https://github.com/lhcnetop/tabulean/pull/94))
- `Timestamp.datetime` takes only dates and times that exist: `Timestamp.datetime 2023 13 1` does not compile. For values known only at run time, test `Timestamp.ValidDatetime` first. ([#31](https://github.com/lhcnetop/tabulean/pull/31))

#### Aggregations and windows

- `(col "x").median` and `(col "x").quantile 0.9` inside `agg`, with the six interpolation methods of polars and the same default (`.nearest`). A quantile outside 0 to 1 gives null; in polars it is an error. ([#78](https://github.com/lhcnetop/tabulean/pull/78))
- Window expressions, with their own verb: `df.withWindows sel![prev := (col "x").shift 1, total := (col "x").sum.over ["g"]]`. There are `shift`, `cumSum`, any aggregation as a window, and `over`. Windows do not mix with arithmetic in the same expression. ([#14](https://github.com/lhcnetop/tabulean/pull/14))
- More window functions for `withWindows`: `diff`, `pctChange`, `cumMax`, `cumMin`, `cumCount`, `forwardFill` and `backwardFill`. The `cum…` ones take `(reverse := true)`, and all of them work with `over`. `shift` without `over` is about 3 times faster. ([#99](https://github.com/lhcnetop/tabulean/pull/99))
- Rolling windows for `withWindows`: `rollingSum`, `rollingMean`, `rollingMin` and `rollingMax`, with the window size and `(minSamples := k)`. They work with `over`. ([#102](https://github.com/lhcnetop/tabulean/pull/102))
- `rank`, as a window: `(col "x").rank .min`, with `.min`, `.max`, `.dense` or `.ordinal`, gives `int64`. `rankAverage`, the default method in polars, gives `float64`. Both take `(descending := true)` and work with `over`. ([#40](https://github.com/lhcnetop/tabulean/pull/40))

#### Lazy plans and data contracts

- A lazy plan can start from a file: `(scanParquet σ "x.parquet" |>.filter …).collectIO`. ([#15](https://github.com/lhcnetop/tabulean/pull/15))
- `collectIO` decompresses and decodes only the columns the plan uses. The whole file still comes from disk, and every declared column is still checked against the file. ([#42](https://github.com/lhcnetop/tabulean/pull/42))
- `collectIO` also skips the row groups that the filter rules out by the footer statistics. `scanParquet σ path (useStatistics := false)` turns this off, as `use_statistics` does in polars. ([#68](https://github.com/lhcnetop/tabulean/pull/68))
- Data contracts: `Contract σ` is a list of rules (`notNull`, `between`, `unique`, `subset`, `expr`). `check` returns the rows that break them, or the dataframe with a proof that it follows them. ([#16](https://github.com/lhcnetop/tabulean/pull/16))

#### Parquet

- Parquet reader and writer for flat tables. Snappy, GZIP and ZSTD decompression in Lean.
- `Parquet.readWhere` and `readChunksWhere` read only the columns of the schema and skip row groups rejected by a test on the footer statistics. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- The Parquet reader accepts `DELTA_BINARY_PACKED` integer and timestamp columns, written by other tools. Truncated data gives an error. **Tested only:** against pyarrow, with fuzzing. ([#81](https://github.com/lhcnetop/tabulean/pull/81))
- The Parquet reader accepts text columns in `DELTA_LENGTH_BYTE_ARRAY` and `DELTA_BYTE_ARRAY`. Every text it returns is valid UTF-8, with a proof (`decodeStrPage_utf8`); that the values are those of the file is **tested only**, against pyarrow, with fuzzing. ([#93](https://github.com/lhcnetop/tabulean/pull/93))
- The Parquet reader accepts `BYTE_STREAM_SPLIT` for `float32`, `float64`, `int32`, `int64` and `timestamp` columns. **Tested only:** against pyarrow, with fuzzing. ([#83](https://github.com/lhcnetop/tabulean/pull/83))
- `parquet_schema%` reads a file's schema at compile time.

#### Performance

"Faster" compares with earlier commits of `main`. Most of these numbers were measured on a busy computer, one change at a time, so take them as rough; `docs/desempenho.md` has the final comparison with polars.

- Parallel kernels for filter, aggregation, radix sort, hash group-by and hash join.
- Expressions in `select`, `withColumns` and `filterE` are computed one column at a time, with a typed loop for each operation, instead of one row at a time. About 10 to 100 times faster on 3 million rows, with the same theorems. `filterE` takes an optional number of threads. ([#64](https://github.com/lhcnetop/tabulean/pull/64))
- `select`, `withColumns` and `filterE` compute their expressions in parallel blocks of rows. With 16 threads, on 3 million taxi rows, `str.lenChars` and `dt.hour` are about 5 times faster, filtering by text about 4 times, and arithmetic about 2.5 times. With `LEAN_NUM_THREADS=1`, simple arithmetic still takes 5% to 15% longer than in a single pass; `(threads := 1)` avoids it. `select` and `withColumns` take an optional number of threads, which does not change the result (`Expr.get_evalColT`). ([#80](https://github.com/lhcnetop/tabulean/pull/80), [#96](https://github.com/lhcnetop/tabulean/pull/96))
- Expressions read their blocks of rows straight from the input columns, and each block is released as soon as it is copied to the result. On 3 million taxi rows, arithmetic in `withColumns` is about 25% faster with 16 threads and 12% faster with one. ([#96](https://github.com/lhcnetop/tabulean/pull/96))
- `filterE`, `dropNulls` and `dropNullsIn` keep the selected row numbers in a 32-bit buffer when they use more than one thread. With 16 threads, a filter that keeps most of 3 million rows takes about 30% less time. Filters that keep few rows take the same time. ([#82](https://github.com/lhcnetop/tabulean/pull/82))
- Comparing text columns (`==`, `!=`, `<`, `<=`, `>`, `>=`) reads the UTF-8 bytes in place instead of building one string per row. Bytes that are not valid UTF-8 still compare as their decoded text. ([#73](https://github.com/lhcnetop/tabulean/pull/73))
- The `.str` functions (`lenChars`, `lenBytes`, `startsWith`, `endsWith`, `contains`, `slice` and `toLowercase`) also read the UTF-8 bytes in place. On 3 million rows of ASCII text they are about 11 to 50 times faster on one thread. ([#84](https://github.com/lhcnetop/tabulean/pull/84))
- `toLowercase` on text with accents also works on the UTF-8 bytes. On 3 million rows it is about 15 times faster on one thread. `eval_toLowercase` is unchanged. ([#106](https://github.com/lhcnetop/tabulean/pull/106))
- `isIn`, `abs` and `clip` now run on columns instead of value by value (`isInK`, `clipK`). ([#113](https://github.com/lhcnetop/tabulean/pull/113))
- The `.dt` functions (`year`, `month`, `day`, `weekday`, `hour` and `truncate`) use 64-bit integers, with a proof that the result is the one of the definition over `Int`. About 20 to 90 times faster on 3 million rows. ([#86](https://github.com/lhcnetop/tabulean/pull/86))
- `sort`, `filterE`, `dropNulls`, `dropNullsIn` and `unique` also copy text as bytes. On 3 million taxi rows with one text column, `filterE` and `sort` are about 4 times faster, and `sort` about 10 times with 16 threads. ([#69](https://github.com/lhcnetop/tabulean/pull/69))
- `sort` with text keys also runs on the radix sort, 8 bytes of text at a time, about 6 times faster on one million rows. Same run-time check and same theorem (`toRows_sort`). ([#67](https://github.com/lhcnetop/tabulean/pull/67))
- `sort` runs its radix sort in parallel, copies text columns at the same time as the others, and checks the order of text keys on their bytes. On 3 million rows with 16 threads it takes about half the time with a text key and 25% less with a `float64` key. Same run-time check and same theorem (`toRows_sort`). ([#89](https://github.com/lhcnetop/tabulean/pull/89))
- The parallel radix of `sort` splits the keys into ranges without branches. With one thread it no longer costs more than the serial radix; with 16 the permutation is about 12% faster. ([#101](https://github.com/lhcnetop/tabulean/pull/101))
- `join`, `semiJoin` and `antiJoin` run on a hash table, with up to 16 tasks, instead of comparing every pair of rows. Signatures did not change. ([#18](https://github.com/lhcnetop/tabulean/pull/18))
- Building the result of `join`, `semiJoin` and `antiJoin` is faster: text columns are copied as bytes instead of one string per row, and when every row of the left side comes out exactly once its columns are not copied. Signatures did not change. ([#57](https://github.com/lhcnetop/tabulean/pull/57))
- `join` (inner and left) no longer builds a list of row pairs when the right side has at most a quarter as many rows as the left and no left row has two matches. The left columns then come out without a copy. On 3 million taxi rows joined with the zone table it is about 4 to 6 times faster with 16 threads, and 1.3 to 1.6 times with one. `toRows_joinOn` and `toRows_join` did not change. ([#109](https://github.com/lhcnetop/tabulean/pull/109))
- `crossJoin` repeats the columns of both sides in blocks, without a list of row indices. On 3 million taxi rows times 3 rows it takes about 40% less time with one thread, and 55% less with 16. `toRows_crossJoin` did not change. ([#88](https://github.com/lhcnetop/tabulean/pull/88))
- `sum` of `int32` and `int64` inside `groupBy(...).agg(...)` runs in the parallel kernel, with its proof (`toRows_agg`), instead of single-threaded hash grouping. ([#29](https://github.com/lhcnetop/tabulean/pull/29))
- `agg` on a whole dataframe reduces each column in parallel blocks instead of building rows, with the same theorem (`toRows_agg'`). `agg` takes an optional number of threads. ([#59](https://github.com/lhcnetop/tabulean/pull/59))
- `first`, `last`, `nUnique`, `std` and `mean` of integers inside `groupBy(...).agg(...)` no longer build one list per group, nor do `first`, `last` and `nUnique` in `agg` on a whole dataframe. `nUnique` was quadratic in the number of distinct values. On one million rows and one thread they are 1.3 (`nUnique` of text) to 40 times faster per group; on a whole dataframe, `nUnique` is 10 to 400 times faster, with the same theorems (`toRows_agg`, `toRows_agg'`). ([#77](https://github.com/lhcnetop/tabulean/pull/77))
- `groupBy(...).agg(...)` with several keys, or with a text key, also runs in the parallel kernel, 2 to 16 times faster on one million rows. Each row gets a group number, which is checked at run time, so the result is proved equal to the definition as before (`toRows_agg`). ([#46](https://github.com/lhcnetop/tabulean/pull/46))
- `groupBy` with one text key is faster when every text has at most 7 bytes: each text becomes a 64-bit integer, which is proved to separate the texts (`StrBuf.codeAt_inj`). On 3 million taxi rows it takes 40% less time with one thread and 65% less with 16. For longer texts, the hashes of the rows are computed in parallel, which takes about a third off the time with 16 threads. ([#85](https://github.com/lhcnetop/tabulean/pull/85))
- `groupBy` with a text key longer than 7 bytes is faster: the check that each row equals the first row of its group compares 8 bytes at a time instead of one. On 3 million taxi rows grouped by zone name it takes about 20% less time with one thread and 15% less with 16. `toRows_agg` did not change. ([#110](https://github.com/lhcnetop/tabulean/pull/110))
- `groupBy` with many groups uses the threads better: the block tables are merged by several tasks. Same result, bit for bit, and `build_spec` still covers it. ([#48](https://github.com/lhcnetop/tabulean/pull/48))
- `min` and `max` inside `groupBy(...).agg(...)` also run in the parallel kernel, with their proof. ([#30](https://github.com/lhcnetop/tabulean/pull/30))
- `min` and `max` of text, `float32` and `timestamp` columns no longer build one list per group or run the whole `agg` on one thread. On 3 million rows, 257 groups and 16 threads they are 15 to 140 times faster per group; on a whole dataframe, 10 times or more. Same theorems (`toRows_agg`, `toRows_agg'`). ([#90](https://github.com/lhcnetop/tabulean/pull/90))
- On a whole dataframe, `min` and `max` of text and `float32` columns also run on several threads, about 4 times faster with 16. `float32` values are compared through an integer key, proved to follow the same order. ([#104](https://github.com/lhcnetop/tabulean/pull/104))
- `unique` and `valueCounts` also run by hash instead of comparing each row with every distinct value. Signatures did not change. ([#22](https://github.com/lhcnetop/tabulean/pull/22))
- `concat` and `vstack` copy whole buffers, in one pass over all the inputs and with one task per column, instead of value by value and two dataframes at a time. Signatures and theorems did not change. ([#58](https://github.com/lhcnetop/tabulean/pull/58))
- `shift`, `cumSum` and the aggregations with a kernel (`sum`, `mean`, `min`, `max`, `count`, `nullCount`, `len`) run on buffers when used as windows, 10 to 90 times faster on 3 million rows. Each row gets the number of its group, which is checked at run time. `toRows_withWindows` did not change. ([#61](https://github.com/lhcnetop/tabulean/pull/61))
- `first`, `last`, `nUnique`, `std`, `median`, `quantile` and `mean` of integers run on buffers when used as windows, instead of one list per group: 5 to 50 times faster on 3 million rows. `toRows_withWindows` did not change. ([#79](https://github.com/lhcnetop/tabulean/pull/79))
- `rank` and `rankAverage` sort each column once with the checked radix sort and read every rank off the sorted order, 7 to 60 times faster on 3 million rows with 16 threads. ([#66](https://github.com/lhcnetop/tabulean/pull/66))
- Reading dictionary-encoded Parquet columns decodes eight values at a time, with a proof that the result is the same as one by one (`bpRun_eq`). On one thread, reading a month of NYC taxi trips takes about 15% less time. ([#63](https://github.com/lhcnetop/tabulean/pull/63))
- Snappy decompression is about a third faster, with a proof that the result is the same (`Snappy.run_eq`). On one thread, reading ten columns of a month of NYC taxi trips takes about 10% less time. ([#97](https://github.com/lhcnetop/tabulean/pull/97))
- With parallel reading, the pages of a Parquet text column are decoded in parallel instead of one after the other. On 16 threads, reading ten columns of a month of NYC taxi trips takes about 20% less time. ([#65](https://github.com/lhcnetop/tabulean/pull/65))
- Reading Parquet text columns with many repeated values, such as flags and codes, takes less than half the time on one thread, with a proof that the result is the same as one row at a time (`dictStrsF_eq`). ([#70](https://github.com/lhcnetop/tabulean/pull/70))

### Changed

For those who used `main` before 0.1.0:

- **Renamed:** `Plan σ` is now `PlanOf DataFrame σ`, so `Plan.run p` no longer exists: write `PlanOf.run p`. The same goes for the other functions of `Plan`. `p.run`, `p.filter` and the theorems named `Plan.*` work as before. ([#15](https://github.com/lhcnetop/tabulean/pull/15))
- `round` now gives the results of polars: a value halfway between two goes to the even one, so `2.5` becomes `2` and `0.5` becomes `0`. **This changes results**: before, it went away from zero. `(mode := .halfAwayFromZero)` gives the old result. ([#111](https://github.com/lhcnetop/tabulean/pull/111))
- `abs` of `-0.0` is now `0.0`, as in polars. **This changes results**: before, it stayed `-0.0`. ([#113](https://github.com/lhcnetop/tabulean/pull/113))
- `filterE_eq_filter` says that `filterE` and `filter` have the same rows (`toRows`), not that the two dataframes are equal. `toRows_filterE` and `toRows_sort` are unchanged. ([#69](https://github.com/lhcnetop/tabulean/pull/69))

### Fixed

- Reading Parquet could return wrong `bool` values, with no error, when a page or row group had a number of rows that is not a multiple of 8. Files written by Tabulean were not affected. ([#4](https://github.com/lhcnetop/tabulean/pull/4))
- On 32-bit platforms, reading a Snappy block with an uncompressed stretch of more than 64 KiB would fail with an error. 64-bit platforms were not affected. ([#47](https://github.com/lhcnetop/tabulean/pull/47))
- Reading a Parquet file whose footer declares more rows than its row groups hold returned zeros for the missing rows, with no error. It is now an error. ([#54](https://github.com/lhcnetop/tabulean/pull/54))
- Parquet columns whose type the library cannot represent were read as raw numbers, with no error: the decimal `1.50` came back as `150` and the `uint32` 4000000000 as `-294967296`. They are now refused, with the column and its type in the message: decimals, `uint32`, `uint64`, dates, times, and timestamps not in microseconds. `parquet_schema%` leaves them out with a warning. ([#39](https://github.com/lhcnetop/tabulean/pull/39))
- Float order now follows polars: NaN is equal to itself and above every other value in `<`, `<=`, `>`, `>=`, `isBetween` and `sort`, and `min` and `max` return NaN only when there is no other value. Before, `sort` gave a wrong order for a column with NaN, and `min` and `max` depended on the order of the rows. ([#36](https://github.com/lhcnetop/tabulean/pull/36))
- Selective Parquet reading follows the same order. Filters with `>` and `>=` on float columns no longer skip row groups: NaN passes them, and Parquet statistics do not say whether a column has NaN. `<`, `<=` and `==`, and all filters on other types, still skip. ([#36](https://github.com/lhcnetop/tabulean/pull/36))
- Reading Parquet could return empty or wrong strings, with no error, when a single page held 4 GiB of text or more. With a dictionary, a file of a few KB can do that. It is now an error, like any text column over 2 GiB. ([#53](https://github.com/lhcnetop/tabulean/pull/53))

### Proved

- API verbs compute their row-level definition (`toRows_*`).
- `groupBy(...).agg(...)` gives the rows of its definition on every execution path, for every key type and number of threads (`toRows_agg`).
- The parallel group-by kernel computes its list-level specification, with bit-identical sums (`build_spec`). It assumes fewer than 2^31 rows.
- `sort` gives the same rows, sorted, for any list of keys, NaN included (`sort_pairwise`, `sort_perm`). ([#36](https://github.com/lhcnetop/tabulean/pull/36))
- `sort` now runs on a radix sort for every key type, 30 to 80 times faster on one million rows, and about 6 times with text keys. The permutation is checked at run time, and the result is proved equal to the stable merge sort, for any number of threads (`checkPerm_spec`, `toRows_sort`). ([#45](https://github.com/lhcnetop/tabulean/pull/45), [#67](https://github.com/lhcnetop/tabulean/pull/67))
- `join`, `semiJoin` and `antiJoin` by hash give the rows of their definition, for every key type and number of threads (`toRows_join`, `toRows_semiJoin`, `toRows_antiJoin`). ([#18](https://github.com/lhcnetop/tabulean/pull/18))
- `unique` and `valueCounts` by hash give the rows of their definition (`toRows_unique`, `toRows_valueCounts`). ([#22](https://github.com/lhcnetop/tabulean/pull/22))
- `concat` gives the rows of its inputs in order, as long as the total fits in a dataframe (`toRows_concat`). Writing does not fail when column names are distinct (`writeBytes_eq`). ([#9](https://github.com/lhcnetop/tabulean/pull/9))
- `dropNulls`, `dropNullsIn` and `withRowIndex` give the rows of their definition (`toRows_dropNulls`, `toRows_dropNullsIn`, `toRows_withRowIndex`). ([#11](https://github.com/lhcnetop/tabulean/pull/11))
- `Timestamp.datetime` is exact: the result is the calendar day number (`daysOf`) plus the time of day, without overflow (`toInt_datetime`, `days_hour_datetime`). ([#31](https://github.com/lhcnetop/tabulean/pull/31))
- `str.startsWith` and `str.endsWith` mean "is the beginning" and "is the end" of the text (`eval_startsWith`, `eval_endsWith`). `str.slice` gives the characters in its range (`eval_slice`, `getElem?_sliceList`). ([#38](https://github.com/lhcnetop/tabulean/pull/38))
- `str.lenChars` counts characters, not bytes, and `str.contains` is true exactly when the pattern is a contiguous piece of the text (`eval_lenChars`, `eval_contains`). ([#12](https://github.com/lhcnetop/tabulean/pull/12))
- `str.toLowercase` replaces each character by its entry in the Unicode table (`eval_toLowercase`), and the fast lookup agrees with the table (`lowerChar_eq`). ([#33](https://github.com/lhcnetop/tabulean/pull/33))
- `dt.hour` and the day number split the instant exactly, with the hour from 0 to 23 (`hour_spec`). `dt.truncate`, for intervals from microseconds to weeks, gives the start of the interval that contains the instant (`truncate_fixed`). ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- The calendar: going from the day number to the date and back gives the same date, for every year, and the dates always exist (`civil_spec`, `civil_daysOf`). The year, month, day and hour of `Timestamp.datetime` are the given ones (`date_datetime`). ([#35](https://github.com/lhcnetop/tabulean/pull/35))
- `withWindows` gives each row the value of its window, computed over the rows with the same key, in dataframe order (`toRows_withWindows`). `shift` and `cumSum` have their value at each position (`getElem?_shiftList`, `getElem?_cumGo`), and an aggregation with `over` gives the value of the aggregation on the group (`AggExpr.evalAt_over`). ([#14](https://github.com/lhcnetop/tabulean/pull/14))
- Running a plan over a file gives the rows of its meaning, and fails only when reading the file does (`ScanPlan.toRows_runWith`). The optimizer does not change the meaning (`ScanPlan.denote_optimize`). The contents of the file are an input of the proof; the file system is not covered. ([#15](https://github.com/lhcnetop/tabulean/pull/15))
- Reading only the columns a plan uses gives the same rows as reading the whole file, whenever the whole file can be read (`ScanPlan.runCols_implements`). ([#42](https://github.com/lhcnetop/tabulean/pull/42))
- `collectIO` gives the rows of reading the whole file and then running the plan (`ScanPlan.exec_spec`). When it skips row groups, this assumes that the statistics in the file are correct (`Parquet.StatsCorrect`). ([#68](https://github.com/lhcnetop/tabulean/pull/68))
- `rank` and `rankAverage` give the rank defined by counting the smaller values in the group, including ties and `NaN` (`rank_f`, `rankAverage_f`). ([#40](https://github.com/lhcnetop/tabulean/pull/40))
- A contract check accepts exactly the dataframes that follow the contract (`check_isOk`). With a required key that always has one match, an inner join keeps the number of rows (`nrows_join_inner`). ([#16](https://github.com/lhcnetop/tabulean/pull/16))
- Parallel sums, counts and filters do not depend on the number of tasks. The lazy optimizer preserves the meaning of a plan.
- Writing a dataframe to Parquet and reading it back gives the same rows, for every column type, with or without nulls, and for every write option, the default ones included (`read_write_all`). Strings must be valid UTF-8, with less than 2 GiB per column and at most 512 MiB per page of rows; the other size limits are in the statement. It is about files written by Tabulean. ([#60](https://github.com/lhcnetop/tabulean/pull/60))
- The steps of that proof are theorems of their own: the page headers and the footer (`pageHeader_roundtrip`, `fileMeta_roundtrip`, `readFooter_writeRaw`), the exact bytes of the file (`writeRaw_eq`), the pages of a column chunk (`scanChunk_pages`), their values and nulls (`decodePage_plain`, `decodeInto_page`), the dictionary and its indexes (`dictFixed_spec`, `decodeInto_dict`, `indices_hybrid`), and `bool` columns (`read_write_notext`). ([#6](https://github.com/lhcnetop/tabulean/pull/6), [#20](https://github.com/lhcnetop/tabulean/pull/20), [#21](https://github.com/lhcnetop/tabulean/pull/21), [#24](https://github.com/lhcnetop/tabulean/pull/24), [#26](https://github.com/lhcnetop/tabulean/pull/26), [#43](https://github.com/lhcnetop/tabulean/pull/43), [#44](https://github.com/lhcnetop/tabulean/pull/44), [#49](https://github.com/lhcnetop/tabulean/pull/49), [#50](https://github.com/lhcnetop/tabulean/pull/50), [#51](https://github.com/lhcnetop/tabulean/pull/51), [#52](https://github.com/lhcnetop/tabulean/pull/52), [#56](https://github.com/lhcnetop/tabulean/pull/56))
- Snappy: decompressing what Tabulean compressed gives the original bytes, for blocks of up to 2 GiB (`decompress_compress`). Files compressed by other tools are only tested. ([#47](https://github.com/lhcnetop/tabulean/pull/47))
- Reading a whole Parquet file gives the rows of its row groups, in order (`readBytes_chunks`), and the same holds when row groups are skipped (`readWhereBytes_chunks`). This covers every column type and any file that `readBytes` accepts, whoever wrote it. ([#55](https://github.com/lhcnetop/tabulean/pull/55))
- Skipping row groups with a safe test, such as `mayLt` or `mayEq` for the matching filter, loses no row that the filter keeps (`readChunksWhere_filter`). This assumes that the statistics in the file are correct; it does not check them against the data. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- String columns read from any Parquet file have valid offsets and valid UTF-8 in every row (`readBytes_wf`), so a dataframe read from a file can be written and read back with the same rows (`read_write_read`), within the size limits. ([#74](https://github.com/lhcnetop/tabulean/pull/74))
- String columns created by `withArray`, `filter`, `sortBy`, `head` and others always have valid offsets and valid UTF-8, so their Parquet round trip needs only a size limit: up to 512 MiB of text per column (`read_write_wf`). ([#71](https://github.com/lhcnetop/tabulean/pull/71))
- `ofRows`, `vstack` and `concat` also give string columns with valid offsets and valid UTF-8 (`dfWF_concat`), so their result can be written to Parquet and read back under the same size limit. ([#76](https://github.com/lhcnetop/tabulean/pull/76))
- Choosing rows keeps string columns well formed too: `sort`, `filterE`, `dropNulls`, `unique` and the joins all copy rows with functions that keep valid offsets and valid UTF-8 (`dfWF_takeArr`, `colsWF_takeOpt`). ([#92](https://github.com/lhcnetop/tabulean/pull/92))

### Tested only

- Parquet files from other tools, and files written here when read by other tools: checked against pyarrow, polars and duckdb, with edge cases and fuzzing. GZIP and ZSTD decompression too.
- The low-level radix sort `sortByFast`, the `topKF64` and `groupIdx` kernels, and the low-level joins `innerJoin` and `leftJoin`. The API does not depend on them for its results: it uses other code, or checks what they return.
- `dt.truncate` by month, quarter and year. ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- The tables of `str.toLowercase` and `str.toUppercase`, checked against polars 2.2.0 for every Unicode character. ([#33](https://github.com/lhcnetop/tabulean/pull/33), [#108](https://github.com/lhcnetop/tabulean/pull/108))
- That `round`, `abs`, `sign` and the other numeric functions, the windows, `topK` and `unpivot` give the results of polars 2.2.0: compared on small tables with nulls, `NaN` and edge cases.

### Verification

- `scripts/bench.py` times the public API against polars, with 1 and 16 threads, and checks that both give the same totals. With `--so`, it measures only the chosen operations and replaces only their rows. The results for this version, with 59 operations, are in `docs/desempenho.md`.
- CI compiles the library, runs the test suite, follows the README in an empty project and replays the proofs with `lake check`. Pull requests that only change documentation skip these jobs.
- `scripts/Axiomas.lean` fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` and `unsafe`.
- The test suite compares selective reading with pyarrow: rows, skipped row groups, and the same result when the unneeded bytes of the file are destroyed. ([#23](https://github.com/lhcnetop/tabulean/pull/23))
- The quick test suite went from 6.5 minutes to about 30 seconds. The parallel top-k kernel is now tested with values spread over all blocks; before, a defect in merging blocks would have gone unnoticed.
