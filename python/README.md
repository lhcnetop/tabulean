# tabulean for Python

Dataframes with the names and arguments of [polars](https://pola.rs), and an engine written in [Lean](https://lean-lang.org): the operations are the ones of [Tabulean](../README.md), with their theorems. You do not need to know Lean.

```python
import tabulean as tb

trips = tb.read_parquet("trips.parquet")
zones = tb.read_parquet("zones.parquet")

(trips
    .filter(tb.col("fare") > 0, tb.col("pickup").dt.year() == 2023)
    .join(zones, on="zone_id", how="left")
    .group_by("borough")
    .agg(trips=tb.len(), mean_fare=tb.col("fare").mean())
    .sort("trips", descending=True)
    .write_parquet("summary.parquet"))
```

## Status

Early, and not on PyPI. From a checkout of the repository, with Lean installed by [elan](https://github.com/leanprover/elan):

```sh
lake build tabulean-engine
pip install -e ./python
```

The package looks for the executable in `$TABULEAN_ENGINE`, inside the package (`tabulean/bin/`), in `.lake/build/bin` of the checkout (which is why the command above has `-e`), and in `PATH`. It needs Python 3.9 or newer (tested on 3.12) and nothing else. polars, pandas and pyarrow are used only by `from_polars`, `to_polars` and the like, if you have them.

## How it works

- **Every dataframe is a plan.** Methods add steps to it. It runs when you ask for a result: `to_dict`, `rows`, `item`, `height`, `len(df)`, `print(df)`, `write_parquet`, `to_polars`, `to_arrow`, `to_pandas` or `collect`.
- **No operation loops over a column in Python.** Every expression is a step of the plan and runs in the engine, over whole columns. There is no `map_elements`, nor any other way to call a Python function for each value.
- **Python lists are the exception:** `from_dict` and `DataFrame({...})` convert value by value, and so do `to_dict`, `to_dicts`, `rows` and `item`. Use them for small data. For large data, use `read_parquet` and `write_parquet`, or go through Arrow, where the columns are never turned into Python objects: `from_arrow`, `from_polars`, `to_arrow`, `to_polars`, `to_pandas`.
- **`collect()` keeps the result.** Without it, a plan used twice runs twice.
- **Errors come early.** A missing column or a wrong type is an error on the line that has it, before any data is read. `read_parquet` reads only the footer of the file.
- **The engine is a separate process** that stays open. Data goes back and forth in temporary Parquet files, removed when nothing uses them. Only the needed columns of a file are read.
- **A file that changes after `read_parquet` is an error** (`SourceChangedError`), and not a result with mixed data.
- **`write_parquet` writes to a temporary name and then renames it,** so a failure leaves the old file as it was.

**Cost of the bridge**, measured on one computer with a file of 9.4 million rows: starting the engine takes about 30 ms, once. After that, a small query (1,000 rows, with the result as a Python dict) takes 2.5 ms, against 0.8 ms in polars. Filtering and grouping the large file takes 156 ms, against 91 ms. The bridge costs more when the result is large, because all of it goes through a file: bringing three whole columns to polars takes 0.4 s, against 0.03 s when polars reads them itself.

## What is there

| | |
|---|---|
| Input and output | `read_parquet`, `scan_parquet`, `write_parquet`, `from_dict` / `DataFrame`, `to_dict`, `to_dicts`, `rows`, `from_` and `to_` for `polars`, `arrow` and `pandas` |
| Dataframes | `select`, `with_columns`, `filter`, `sort`, `group_by().agg()`, `join` (inner, left, right, full, semi, anti, cross), `unique`, `concat`, `drop_nulls`, `drop`, `rename`, `head`, `tail`, `slice`, `with_row_index`, `schema`, `columns`, `height` |
| Expressions | arithmetic, comparisons, `&`, `\|`, `~`, `when().then().otherwise()`, `is_in`, `is_between`, `is_null`, `fill_null`, `fill_nan`, `coalesce`, `clip`, `cast`, `abs`, `sign`, `round`, `floor`, `ceil`, `truncate`, `sqrt`, `exp`, `log` and others |
| Aggregations | `sum`, `mean`, `min`, `max`, `count`, `null_count`, `n_unique`, `first`, `last`, `std`, `median`, `quantile`, `len` |
| `.str` | `len_chars`, `len_bytes`, `to_lowercase`, `to_uppercase`, `contains`, `starts_with`, `ends_with`, `slice`, `head`, `tail`, `replace`, `replace_all`, `strip_chars`, `strip_prefix`, `strip_suffix` |
| `.dt` | `year`, `quarter`, `month`, `day`, `ordinal_day`, `weekday`, `hour`, `minute`, `second`, `millisecond`, `microsecond`, `truncate`, `date` |
| Types | `Boolean`, `Int32`, `Int64`, `Float32`, `Float64`, `String`, `Date`, `Datetime` (microseconds) |

The tests run the same code on polars and on tabulean and compare the results, with nulls, accents and empty dataframes.

## What is missing

Most of these raise `UnsupportedError`, which is also a `NotImplementedError`. A method that is not in the table above does not exist.

- Window expressions (`over`, `shift`, `rolling_*`, `cum_*`), `pivot`, `unpivot`, `join_asof`, `group_by_dynamic`. The Lean library has some of them.
- Regular expressions: `contains`, `replace` and `replace_all` take plain text. A pattern with special characters is refused, unless you pass `literal=True`.
- Python functions over values (`map_elements`, `map_batches`): see above.
- Aggregations inside `filter` and `with_columns`, such as `col("x") - col("x").mean()`.
- Strict casts that may fail, such as `Float64` to `Int64`: pass `strict=False` to get null where the value does not fit. There are no casts from text, or from dates to text.
- Arithmetic on `Float32` (cast to `Float64` first), and `//` and `%` on floats.
- `unique(keep="last")` and `keep="none"`, `join(validate=...)`, `fill_null(strategy=...)`, `log(base)`, negative numbers in `head`, `tail` and `slice`.
- Time zones, decimals, times, categories, lists, structs and unsigned integers. `read_parquet` refuses a file with such columns and names them; choose the others with `columns=[...]`.
- `Series`, CSV and SQL.

## Differences from polars

- `group_by`, `unique` and `join` always give the rows in a fixed order: groups and distinct rows by first appearance, and joins in the order of the left side (of the right side in a right join).
- Counts are `Int64`, and the parts of a date are `Int32`.
- A `Date` column is not compared with a `Datetime` column: cast one of them. A Python `date` can be compared with both.
- Casting a `Date` beyond the years ±290,000 to `Datetime` gives null, because it does not fit.
- The time zone of a Parquet timestamp is dropped when the file is read; the values stay in UTC.
- Names of errors are similar, but not all equal. They all derive from `tabulean.TabuleanError`.

## Adding a function

A function that exists in the Lean library takes two lines:

1. One in the table of [`Tabulean/Dyn/Functions.lean`](../Tabulean/Dyn/Functions.lean), with its name, the types of its arguments, the type of its result and the Lean expression. The checks, the conversions and the error messages come from it.
2. One in [`tabulean/expr.py`](tabulean/expr.py), with the method: `def to_lowercase(self): return self._e._op("str.to_lowercase")`. An argument that is another column goes through `_node` or `_column`.

Then add it to `tests/test_polars.py`, if polars has it. A test fails when a function is only on one side.

## Tests

```sh
python -I python/tests/test_package.py
python -I python/tests/test_polars.py    # needs polars
```
