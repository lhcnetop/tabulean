# Changelog

Tabulean is in the `0.x` series: a minor version may break code, and the entry says what changed. Each entry separates what is **proved** from what is only **tested**.

## Unreleased (will become 0.1.0)

First public version.

### Library

- `DataFrame σ` with the schema in the type, over Arrow-layout columns: `bool`, `int32`, `int64`, `float32`, `float64`, `utf8` and `timestamp`, all nullable.
- Polars-style API: expressions, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, `semiJoin`, `antiJoin`, `unique`, `valueCounts`, `vstack`, `concat`, and a lazy plan with an optimizer.
- `concat` and `vstack` join dataframes of the same schema, and `writeParquet` and `toParquetBytes` write one. Different schemas, or repeated column names when writing, do not compile. ([#9](https://github.com/lhcnetop/tabulean/pull/9))
- `dropNulls` removes rows with a null, `dropNullsIn` looks only at the chosen columns, and `withRowIndex` adds a row-number column (`int64`). A name that is already taken does not compile. ([#11](https://github.com/lhcnetop/tabulean/pull/11))
- `Timestamp.datetime` takes only dates and times that exist: `Timestamp.datetime 2023 13 1` does not compile. For values known only at run time, test `Timestamp.ValidDatetime` first. ([#31](https://github.com/lhcnetop/tabulean/pull/31))
- Text expressions: `(col "s").str.lenChars` and `(col "s").str.contains "x"`. `contains` is always literal; there are no regular expressions. `utf8`, `float32` and `timestamp` columns can now be ordered, compared and used with `lit`. ([#12](https://github.com/lhcnetop/tabulean/pull/12))
- Date expressions on `timestamp` columns, without time zones: `(col "t").dt.year`, `.dt.hour` and `.dt.truncate (.h 1)`. `Timestamp.datetime 2023 1 31` builds a literal. ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- Window expressions, with their own verb: `df.withWindows sel![prev := (col "x").shift 1, total := (col "x").sum.over ["g"]]`. There are `shift`, `cumSum`, any aggregation as a window, and `over`. Windows do not mix with arithmetic in the same expression. ([#14](https://github.com/lhcnetop/tabulean/pull/14))
- Parquet reader and writer for flat tables. Snappy, GZIP and ZSTD decompression in Lean.
- Reading dictionary-encoded Parquet columns decodes eight values at a time, with a proof that the result is the same as one by one (`bpRun_eq`). On one thread, reading a month of NYC taxi trips takes about 15% less time. ([#63](https://github.com/lhcnetop/tabulean/pull/63))
- With parallel reading, the pages of a Parquet text column are decoded in parallel instead of one after the other. On 16 threads, reading ten columns of a month of NYC taxi trips takes about 20% less time. ([#65](https://github.com/lhcnetop/tabulean/pull/65))
- Reading Parquet text columns with many repeated values, such as flags and codes, takes less than half the time on one thread, with a proof that the result is the same as one row at a time (`dictStrsF_eq`). ([#70](https://github.com/lhcnetop/tabulean/pull/70))
- `Parquet.readWhere` and `readChunksWhere` read only the columns of the schema and skip row groups rejected by a test on the footer statistics. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- `parquet_schema%` reads a file's schema at compile time.
- Parallel kernels for filter, aggregation, radix sort, hash group-by and hash join.
- `join`, `semiJoin` and `antiJoin` run on a hash table, with up to 16 tasks, instead of comparing every pair of rows. Signatures did not change. ([#18](https://github.com/lhcnetop/tabulean/pull/18))
- `unique` and `valueCounts` also run by hash instead of comparing each row with every distinct value. Signatures did not change. ([#22](https://github.com/lhcnetop/tabulean/pull/22))
- `sum` of `int32` and `int64` inside `groupBy(...).agg(...)` runs in the parallel kernel, with its proof (`toRows_agg`), instead of single-threaded hash grouping. ([#29](https://github.com/lhcnetop/tabulean/pull/29))
- `min` and `max` inside `groupBy(...).agg(...)` also run in the parallel kernel, with their proof. `NaN`, `-0.0` and nulls give the same result as before. ([#30](https://github.com/lhcnetop/tabulean/pull/30))
- `Examples/Taxi.lean`: a complete program on the NYC taxi data, from Parquet to Parquet, with a theorem that no trip is lost. ([#25](https://github.com/lhcnetop/tabulean/pull/25))

### Fixed

- Reading Parquet could return wrong `bool` values, with no error, when a page or row group had a number of rows that is not a multiple of 8. Files written by Tabulean were not affected. ([#4](https://github.com/lhcnetop/tabulean/pull/4))
- On 32-bit platforms, reading a Snappy block with an uncompressed stretch of more than 64 KiB would fail with an error. 64-bit platforms were not affected. ([#47](https://github.com/lhcnetop/tabulean/pull/47))
- Reading a Parquet file whose footer declares more rows than its row groups hold returned zeros for the missing rows, with no error. It is now an error. ([#54](https://github.com/lhcnetop/tabulean/pull/54))
- Reading Parquet could return empty or wrong strings, with no error, when a single page held 4 GiB of text or more. With a dictionary, a file of a few KB can do that. It is now an error, like any text column over 2 GiB. ([#53](https://github.com/lhcnetop/tabulean/pull/53))

### Proved

- API verbs compute their row-level definition (`toRows_*`).
- `groupBy(...).agg(...)` gives the rows of its definition on every execution path, for every key type and number of threads (`toRows_agg`).
- The parallel group-by kernel computes its list-level specification, with bit-identical sums (`build_spec`). It assumes fewer than 2^31 rows.
- `join`, `semiJoin` and `antiJoin` by hash give the rows of their definition, for every key type and number of threads (`toRows_join`, `toRows_semiJoin`, `toRows_antiJoin`). ([#18](https://github.com/lhcnetop/tabulean/pull/18))
- `unique` and `valueCounts` by hash give the rows of their definition (`toRows_unique`, `toRows_valueCounts`). ([#22](https://github.com/lhcnetop/tabulean/pull/22))
- `concat` gives the rows of its inputs in order, as long as the total fits in a dataframe (`toRows_concat`). Writing does not fail when column names are distinct (`writeBytes_eq`). ([#9](https://github.com/lhcnetop/tabulean/pull/9))
- `dropNulls`, `dropNullsIn` and `withRowIndex` give the rows of their definition (`toRows_dropNulls`, `toRows_dropNullsIn`, `toRows_withRowIndex`). ([#11](https://github.com/lhcnetop/tabulean/pull/11))
- `Timestamp.datetime` is exact: the result is the calendar day number (`daysOf`) plus the time of day, without overflow (`toInt_datetime`, `days_hour_datetime`). ([#31](https://github.com/lhcnetop/tabulean/pull/31))
- `str.lenChars` counts characters, not bytes, and `str.contains` is true exactly when the pattern is a contiguous piece of the text (`eval_lenChars`, `eval_contains`). ([#12](https://github.com/lhcnetop/tabulean/pull/12))
- `dt.hour` and the day number split the instant exactly, with the hour from 0 to 23 (`hour_spec`). `dt.truncate`, for intervals from microseconds to weeks, gives the start of the interval that contains the instant (`truncate_fixed`). ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- `withWindows` gives each row the value of its window, computed over the rows with the same key, in dataframe order (`toRows_withWindows`). `shift` and `cumSum` have their value at each position (`getElem?_shiftList`, `getElem?_cumGo`), and an aggregation with `over` gives the value of the aggregation on the group (`AggExpr.evalAt_over`). ([#14](https://github.com/lhcnetop/tabulean/pull/14))
- Parquet page headers and the file footer are read back as written by the Thrift decoder (`pageHeader_roundtrip`, `fileMeta_roundtrip`). This does not yet cover the column data or how the reader uses the fields. ([#6](https://github.com/lhcnetop/tabulean/pull/6))
- Skipping row groups with a safe test, such as `mayLt` or `mayEq` for the matching filter, loses no row that the filter keeps (`readChunksWhere_filter`). This assumes that the statistics in the file are correct; it does not check them against the data. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- Parallel sums, counts and filters do not depend on the number of tasks. The lazy optimizer preserves the meaning of a plan.
- The exact bytes of a written Parquet file (`writeRaw_eq`), and that the reader gets from its footer the row count, the columns, and the position and statistics of each column chunk (`readFooter_writeRaw`), within size limits. It does not yet cover the values. ([#20](https://github.com/lhcnetop/tabulean/pull/20))
- The reader finds every page of a written column chunk, with the right position, size and first row (`scanChunk_pages`); for chunks written without a dictionary, whatever the type and codec, this follows from size limits (`scanChunk_encodeChunk`). ([#21](https://github.com/lhcnetop/tabulean/pull/21))
- The reader copies a written page back to the right rows, byte for byte (`decodePage_plain`), for fixed-width columns without nulls, dictionary or compression. ([#24](https://github.com/lhcnetop/tabulean/pull/24))
- Writing a dataframe to Parquet and reading it back gives the same dataframe (`readBytes_writeBytes`, `read_write`), for `int32`, `int64`, `float32`, `float64` and `timestamp` columns without nulls, written with no dictionary and no compression. The default write options use both, so they are not covered yet. ([#26](https://github.com/lhcnetop/tabulean/pull/26))
- The reader puts the values of a written page with nulls back on their rows, with the same validity and null count (`decodeInto_page`), for fixed-width columns without dictionary or compression. ([#43](https://github.com/lhcnetop/tabulean/pull/43))
- Fixed-width columns with nulls also come back from Parquet with the same rows (`read_write_fixed`), again with no dictionary and no compression. ([#44](https://github.com/lhcnetop/tabulean/pull/44))
- Snappy: decompressing what Tabulean compressed gives the original bytes, for blocks of up to 2 GiB (`decompress_compress`). Files compressed by other tools are only tested. ([#47](https://github.com/lhcnetop/tabulean/pull/47))
- The same Parquet round trip now also covers files written with Snappy (`read_write_codec`), still with no dictionary. ([#49](https://github.com/lhcnetop/tabulean/pull/49))
- Dictionary indexes written to Parquet are read back unchanged (`indices_hybrid`). The dictionary itself is not proved yet. ([#50](https://github.com/lhcnetop/tabulean/pull/50))
- The dictionary the Parquet writer builds for a fixed-width column holds the value of every non-null row (`dictFixed_spec`), and a page written with it decodes to those rows (`decodeInto_dict`). ([#51](https://github.com/lhcnetop/tabulean/pull/51))
- The same Parquet round trip now covers every write option, the default ones included: dictionary or not, Snappy or not, page format V1 or V2 (`read_write_default`, `read_write_opts`). It is still only for fixed-width columns: not `bool` or strings. ([#52](https://github.com/lhcnetop/tabulean/pull/52))
- `bool` columns are now covered by the Parquet round trip too, with every write option (`read_write_notext`). Only strings are left. ([#56](https://github.com/lhcnetop/tabulean/pull/56))
- String columns complete the Parquet round trip: for every column type and every write option, writing a dataframe and reading it back gives the same rows (`read_write_all`). Strings must be valid UTF-8, with less than 2 GiB per column and at most 512 MiB per page of rows. ([#60](https://github.com/lhcnetop/tabulean/pull/60))
- String columns created by the API (`withArray`, `filter`, `sortBy`, `head` and others) always have valid offsets and valid UTF-8, so their Parquet round trip needs only a size limit: up to 512 MiB of text per column (`read_write_wf`). ([#71](https://github.com/lhcnetop/tabulean/pull/71))
- `ofRows`, `vstack` and `concat` also give string columns with valid offsets and valid UTF-8 (`dfWF_concat`), so their result can be written to Parquet and read back under the same size limit. ([#NN](https://github.com/lhcnetop/tabulean/pull/NN))
- String columns read from any Parquet file have valid offsets and valid UTF-8 in every row (`readBytes_wf`), so a dataframe read from a file can be written and read back with the same rows (`read_write_read`), within the size limits. ([#74](https://github.com/lhcnetop/tabulean/pull/74))
- Reading a whole Parquet file gives the rows of its row groups, in order (`readBytes_chunks`), and the same holds when row groups are skipped (`readWhereBytes_chunks`). This covers every column type and any file that `readBytes` accepts, whoever wrote it. ([#55](https://github.com/lhcnetop/tabulean/pull/55))

### Tested only

- The rest of the Parquet reader and writer, and the codecs; radix sort, top-k, the `groupIdx` kernel and the low-level joins `innerJoin` and `leftJoin`.
- The calendar behind `dt.year` and `Timestamp.datetime`, checked day by day from year 1 to 4000, and `dt.truncate` by month, quarter and year. ([#13](https://github.com/lhcnetop/tabulean/pull/13))

### Verification

- CI compiles the library, runs the test suite, follows the README in an empty project and replays the proofs with `lake check`. Pull requests that only change documentation skip these jobs.
- `scripts/Axiomas.lean` fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` and `unsafe`.
- The test suite compares selective reading with pyarrow: rows, skipped row groups, and the same result when the unneeded bytes of the file are destroyed. ([#23](https://github.com/lhcnetop/tabulean/pull/23))
- The quick test suite went from 6.5 minutes to about 30 seconds. The parallel top-k kernel is now tested with values spread over all blocks; before, a defect in merging blocks would have gone unnoticed.
