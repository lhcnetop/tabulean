# Changelog

Tabulean is in the `0.x` series: a minor version may break code, and the entry says what changed. Each entry separates what is **proved** from what is only **tested**.

## Unreleased (will become 0.1.0)

First public version.

### Library

- `DataFrame σ` with the schema in the type, over Arrow-layout columns: `bool`, `int32`, `int64`, `float32`, `float64`, `utf8` and `timestamp`, all nullable.
- Polars-style API: expressions, `select`, `filterE`, `sort`, `groupBy`/`agg`, `join`, `semiJoin`, `antiJoin`, `unique`, `valueCounts`, `vstack`, `concat`, and a lazy plan with an optimizer.
- Join keys can have different names on each side, the `left_on` and `right_on` of Polars: `df.join other (leftRight (leftOn := "a") (rightOn := "k"))`. There are two new joins, `fullJoin` and `crossJoin`, for `how="full"` and `how="cross"`, with `toRows_fullJoin` and `toRows_crossJoin`. As in Polars, `fullJoin` keeps the key columns of both sides. ([#75](https://github.com/lhcnetop/tabulean/pull/75))
- `concat` and `vstack` join dataframes of the same schema, and `writeParquet` and `toParquetBytes` write one. Different schemas, or repeated column names when writing, do not compile. ([#9](https://github.com/lhcnetop/tabulean/pull/9))
- `join`, `semiJoin` and `antiJoin` take several keys, as in Polars: `df.join other ["a", "b"]`. A row with a null in any key has no match. `toRows_joinOn` covers one key or many; code with one key works as before. ([#72](https://github.com/lhcnetop/tabulean/pull/72))
- `dropNulls` removes rows with a null, `dropNullsIn` looks only at the chosen columns, and `withRowIndex` adds a row-number column (`int64`). A name that is already taken does not compile. ([#11](https://github.com/lhcnetop/tabulean/pull/11))
- `Timestamp.datetime` takes only dates and times that exist: `Timestamp.datetime 2023 13 1` does not compile. For values known only at run time, test `Timestamp.ValidDatetime` first. ([#31](https://github.com/lhcnetop/tabulean/pull/31))
- `(col "s").str.startsWith "x"`, `.str.endsWith "x"`, `.str.lenBytes` and `.str.slice offset length`. `slice` counts characters, and a negative offset counts from the end, as in Polars. ([#38](https://github.com/lhcnetop/tabulean/pull/38))
- Text expressions: `(col "s").str.lenChars` and `(col "s").str.contains "x"`. `contains` is always literal; there are no regular expressions. `utf8`, `float32` and `timestamp` columns can now be ordered, compared and used with `lit`. ([#12](https://github.com/lhcnetop/tabulean/pull/12))
- `(col "x").median` and `(col "x").quantile 0.9` inside `agg`, with the six interpolation methods of Polars and the same default (`.nearest`). A quantile outside 0 to 1 gives null; in Polars it is an error. ([#78](https://github.com/lhcnetop/tabulean/pull/78))
- `(col "s").str.toLowercase` follows Unicode 17, one character to one character. It differs from Polars in two cases: a final `Σ` becomes `σ` instead of `ς`, and `İ` becomes `i`. ([#33](https://github.com/lhcnetop/tabulean/pull/33))
- Date expressions on `timestamp` columns, without time zones: `(col "t").dt.year`, `.dt.hour` and `.dt.truncate (.h 1)`. `Timestamp.datetime 2023 1 31` builds a literal. ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- `(col "t").dt.month`, `.dt.day` and `.dt.weekday` (1 is Monday, 7 is Sunday). ([#35](https://github.com/lhcnetop/tabulean/pull/35))
- Window expressions, with their own verb: `df.withWindows sel![prev := (col "x").shift 1, total := (col "x").sum.over ["g"]]`. There are `shift`, `cumSum`, any aggregation as a window, and `over`. Windows do not mix with arithmetic in the same expression. ([#14](https://github.com/lhcnetop/tabulean/pull/14))
- A lazy plan can start from a file: `(scanParquet σ "x.parquet" |>.filter …).collectIO`. ([#15](https://github.com/lhcnetop/tabulean/pull/15))
- `collectIO` decompresses and decodes only the columns the plan uses. The whole file still comes from disk, and every declared column is still checked against the file. ([#42](https://github.com/lhcnetop/tabulean/pull/42))
- `collectIO` also skips the row groups that the filter rules out by the footer statistics. `scanParquet σ path (useStatistics := false)` turns this off, as `use_statistics` does in polars. ([#68](https://github.com/lhcnetop/tabulean/pull/68))
- `rank`, as a window: `(col "x").rank .min`, with `.min`, `.max`, `.dense` or `.ordinal`, gives `int64`. `rankAverage`, the default method in Polars, gives `float64`. Both take `(descending := true)` and work with `over`. ([#40](https://github.com/lhcnetop/tabulean/pull/40))
- **Renamed:** `Plan σ` is now `PlanOf DataFrame σ`, so `Plan.run p` no longer exists: write `PlanOf.run p`. The same goes for the other functions of `Plan`. `p.run`, `p.filter` and the theorems named `Plan.*` work as before. ([#15](https://github.com/lhcnetop/tabulean/pull/15))
- Parquet reader and writer for flat tables. Snappy, GZIP and ZSTD decompression in Lean.
- Reading dictionary-encoded Parquet columns decodes eight values at a time, with a proof that the result is the same as one by one (`bpRun_eq`). On one thread, reading a month of NYC taxi trips takes about 15% less time. ([#63](https://github.com/lhcnetop/tabulean/pull/63))
- `Parquet.readWhere` and `readChunksWhere` read only the columns of the schema and skip row groups rejected by a test on the footer statistics. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- `parquet_schema%` reads a file's schema at compile time.
- With parallel reading, the pages of a Parquet text column are decoded in parallel instead of one after the other. On 16 threads, reading ten columns of a month of NYC taxi trips takes about 20% less time. ([#65](https://github.com/lhcnetop/tabulean/pull/65))
- Data contracts: `Contract σ` is a list of rules (`notNull`, `between`, `unique`, `subset`, `expr`). `check` returns the rows that break them, or the dataframe with a proof that it follows them. ([#16](https://github.com/lhcnetop/tabulean/pull/16))
- Parallel kernels for filter, aggregation, radix sort, hash group-by and hash join.
- `sort`, `filterE`, `dropNulls`, `dropNullsIn` and `unique` also copy text as bytes. On 3 million taxi rows with one text column, `filterE` and `sort` are about 4 times faster, and `sort` about 10 times with 16 threads. **Changed:** `filterE_eq_filter` now says that `filterE` and `filter` have the same rows (`toRows`), not that the two dataframes are equal. `toRows_filterE` and `toRows_sort` are unchanged. ([#69](https://github.com/lhcnetop/tabulean/pull/69))
- Expressions in `select`, `withColumns` and `filterE` are computed one column at a time, with a typed loop for each operation, instead of one row at a time. About 10 to 100 times faster on 3 million rows, with the same theorems. `filterE` takes an optional number of threads. ([#64](https://github.com/lhcnetop/tabulean/pull/64))
- `join`, `semiJoin` and `antiJoin` run on a hash table, with up to 16 tasks, instead of comparing every pair of rows. Signatures did not change. ([#18](https://github.com/lhcnetop/tabulean/pull/18))
- Comparing text columns (`==`, `!=`, `<`, `<=`, `>`, `>=`) reads the UTF-8 bytes in place instead of building one string per row. Bytes that are not valid UTF-8 still compare as their decoded text. ([#73](https://github.com/lhcnetop/tabulean/pull/73))
- Building the result of `join`, `semiJoin` and `antiJoin` is faster: text columns are copied as bytes instead of one string per row, and when every row of the left side comes out exactly once its columns are not copied. Signatures did not change. ([#57](https://github.com/lhcnetop/tabulean/pull/57))
- `agg` on a whole dataframe reduces each column in parallel blocks instead of building rows, with the same theorem (`toRows_agg'`). `agg` takes an optional number of threads. ([#59](https://github.com/lhcnetop/tabulean/pull/59))
- `first`, `last`, `nUnique`, `std` and `mean` of integers inside `groupBy(...).agg(...)` no longer build one list per group, nor do `first`, `last` and `nUnique` in `agg` on a whole dataframe. `nUnique` was quadratic in the number of distinct values. On one million rows and one thread they are 1.3 (`nUnique` of text) to 40 times faster per group; on a whole dataframe, `nUnique` is 10 to 400 times faster, with the same theorems (`toRows_agg`, `toRows_agg'`). ([#77](https://github.com/lhcnetop/tabulean/pull/77))
- `unique` and `valueCounts` also run by hash instead of comparing each row with every distinct value. Signatures did not change. ([#22](https://github.com/lhcnetop/tabulean/pull/22))
- `concat` and `vstack` copy whole buffers, in one pass over all the inputs and with one task per column, instead of value by value and two dataframes at a time. Signatures and theorems did not change. ([#58](https://github.com/lhcnetop/tabulean/pull/58))
- `sum` of `int32` and `int64` inside `groupBy(...).agg(...)` runs in the parallel kernel, with its proof (`toRows_agg`), instead of single-threaded hash grouping. ([#29](https://github.com/lhcnetop/tabulean/pull/29))
- `shift`, `cumSum` and the aggregations with a kernel (`sum`, `mean`, `min`, `max`, `count`, `nullCount`, `len`) run on buffers when used as windows, 10 to 90 times faster on 3 million rows. Each row gets the number of its group, which is checked at run time. `toRows_withWindows` did not change. ([#61](https://github.com/lhcnetop/tabulean/pull/61))
- `rank` and `rankAverage` sort each column once with the checked radix sort and read every rank off the sorted order, 7 to 60 times faster on 3 million rows with 16 threads. ([#66](https://github.com/lhcnetop/tabulean/pull/66))
- `groupBy` with many groups uses the threads better: the block tables are merged by several tasks. Same result, bit for bit, and `build_spec` still covers it. ([#48](https://github.com/lhcnetop/tabulean/pull/48))
- Reading Parquet text columns with many repeated values, such as flags and codes, takes less than half the time on one thread, with a proof that the result is the same as one row at a time (`dictStrsF_eq`). ([#70](https://github.com/lhcnetop/tabulean/pull/70))
- `groupBy(...).agg(...)` with several keys, or with a text key, also runs in the parallel kernel, 2 to 16 times faster on one million rows. Each row gets a group number, which is checked at run time, so the result is proved equal to the definition as before (`toRows_agg`). ([#46](https://github.com/lhcnetop/tabulean/pull/46))
- `min` and `max` inside `groupBy(...).agg(...)` also run in the parallel kernel, with their proof. ([#30](https://github.com/lhcnetop/tabulean/pull/30))
- `sort` with text keys also runs on the radix sort, 8 bytes of text at a time, about 6 times faster on one million rows. Same run-time check and same theorem (`toRows_sort`). ([#67](https://github.com/lhcnetop/tabulean/pull/67))
- `Examples/Taxi.lean`: a complete program on the NYC taxi data, from Parquet to Parquet, with a theorem that no trip is lost. ([#25](https://github.com/lhcnetop/tabulean/pull/25))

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
- `sort` now runs on a radix sort for every key type except text, 30 to 80 times faster on one million rows. The permutation is checked at run time, and the result is proved equal to the stable merge sort, for any number of threads (`checkPerm_spec`, `toRows_sort`). ([#45](https://github.com/lhcnetop/tabulean/pull/45))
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
- Parquet page headers and the file footer are read back as written by the Thrift decoder (`pageHeader_roundtrip`, `fileMeta_roundtrip`). This does not yet cover the column data or how the reader uses the fields. ([#6](https://github.com/lhcnetop/tabulean/pull/6))
- Skipping row groups with a safe test, such as `mayLt` or `mayEq` for the matching filter, loses no row that the filter keeps (`readChunksWhere_filter`). This assumes that the statistics in the file are correct; it does not check them against the data. ([#5](https://github.com/lhcnetop/tabulean/pull/5))
- Parallel sums, counts and filters do not depend on the number of tasks. The lazy optimizer preserves the meaning of a plan.
- String columns complete the Parquet round trip: for every column type and every write option, writing a dataframe and reading it back gives the same rows (`read_write_all`). Strings must be valid UTF-8, with less than 2 GiB per column and at most 512 MiB per page of rows. ([#60](https://github.com/lhcnetop/tabulean/pull/60))
- The exact bytes of a written Parquet file (`writeRaw_eq`), and that the reader gets from its footer the row count, the columns, and the position and statistics of each column chunk (`readFooter_writeRaw`), within size limits. It does not yet cover the values. ([#20](https://github.com/lhcnetop/tabulean/pull/20))
- String columns created by the API (`withArray`, `filter`, `sortBy`, `head` and others) always have valid offsets and valid UTF-8, so their Parquet round trip needs only a size limit: up to 512 MiB of text per column (`read_write_wf`). ([#71](https://github.com/lhcnetop/tabulean/pull/71))
- The reader finds every page of a written column chunk, with the right position, size and first row (`scanChunk_pages`); for chunks written without a dictionary, whatever the type and codec, this follows from size limits (`scanChunk_encodeChunk`). ([#21](https://github.com/lhcnetop/tabulean/pull/21))
- String columns read from any Parquet file have valid offsets and valid UTF-8 in every row (`readBytes_wf`), so a dataframe read from a file can be written and read back with the same rows (`read_write_read`), within the size limits. ([#74](https://github.com/lhcnetop/tabulean/pull/74))
- The reader copies a written page back to the right rows, byte for byte (`decodePage_plain`), for fixed-width columns without nulls, dictionary or compression. ([#24](https://github.com/lhcnetop/tabulean/pull/24))
- Writing a dataframe to Parquet and reading it back gives the same dataframe (`readBytes_writeBytes`, `read_write`), for `int32`, `int64`, `float32`, `float64` and `timestamp` columns without nulls, written with no dictionary and no compression. The default write options use both, so they are not covered yet. ([#26](https://github.com/lhcnetop/tabulean/pull/26))
- The reader puts the values of a written page with nulls back on their rows, with the same validity and null count (`decodeInto_page`), for fixed-width columns without dictionary or compression. ([#43](https://github.com/lhcnetop/tabulean/pull/43))
- Fixed-width columns with nulls also come back from Parquet with the same rows (`read_write_fixed`), again with no dictionary and no compression. ([#44](https://github.com/lhcnetop/tabulean/pull/44))
- Snappy: decompressing what Tabulean compressed gives the original bytes, for blocks of up to 2 GiB (`decompress_compress`). Files compressed by other tools are only tested. ([#47](https://github.com/lhcnetop/tabulean/pull/47))
- The same Parquet round trip now also covers files written with Snappy (`read_write_codec`), still with no dictionary. ([#49](https://github.com/lhcnetop/tabulean/pull/49))
- `bool` columns are now covered by the Parquet round trip too, with every write option (`read_write_notext`). Only strings are left. ([#56](https://github.com/lhcnetop/tabulean/pull/56))
- Dictionary indexes written to Parquet are read back unchanged (`indices_hybrid`). The dictionary itself is not proved yet. ([#50](https://github.com/lhcnetop/tabulean/pull/50))
- The dictionary the Parquet writer builds for a fixed-width column holds the value of every non-null row (`dictFixed_spec`), and a page written with it decodes to those rows (`decodeInto_dict`). ([#51](https://github.com/lhcnetop/tabulean/pull/51))
- The same Parquet round trip now covers every write option, the default ones included: dictionary or not, Snappy or not, page format V1 or V2 (`read_write_default`, `read_write_opts`). It is still only for fixed-width columns: not `bool` or strings. ([#52](https://github.com/lhcnetop/tabulean/pull/52))
- Reading a whole Parquet file gives the rows of its row groups, in order (`readBytes_chunks`), and the same holds when row groups are skipped (`readWhereBytes_chunks`). This covers every column type and any file that `readBytes` accepts, whoever wrote it. ([#55](https://github.com/lhcnetop/tabulean/pull/55))

### Tested only

- The rest of the Parquet reader and writer, and the codecs; radix sort, top-k, the `groupIdx` kernel and the low-level joins `innerJoin` and `leftJoin`.
- `dt.truncate` by month, quarter and year. ([#13](https://github.com/lhcnetop/tabulean/pull/13))
- The table of `str.toLowercase`, checked against Polars 2.2.0 for every Unicode character. ([#33](https://github.com/lhcnetop/tabulean/pull/33))

### Verification

- `scripts/bench.py` times the public API against polars, with 1 and 16 threads, and checks that both give the same totals. Provisional results are in `docs/desempenho.md`.
- CI compiles the library, runs the test suite, follows the README in an empty project and replays the proofs with `lake check`. Pull requests that only change documentation skip these jobs.
- `scripts/Axiomas.lean` fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `sorry`, `native_decide`, `bv_decide`, `implemented_by`, `extern` and `unsafe`.
- The test suite compares selective reading with pyarrow: rows, skipped row groups, and the same result when the unneeded bytes of the file are destroyed. ([#23](https://github.com/lhcnetop/tabulean/pull/23))
- The quick test suite went from 6.5 minutes to about 30 seconds. The parallel top-k kernel is now tested with values spread over all blocks; before, a defect in merging blocks would have gone unnoticed.
