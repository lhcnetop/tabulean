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
- **`collect()` keeps the result** in the memory of the engine, and so do `to_dict`, `to_polars` and the like. A plan that was not collected runs again each time another plan uses it.
- **Errors come early.** A missing column or a wrong type is an error on the line that has it, before any data is read. `read_parquet` reads only the footer of the file.
- **The engine is a separate process** that stays open. Data goes back and forth through a pipe, as Arrow buffers, and never through a file. A table made from Python lists, polars, pyarrow or pandas is sent once and stays in the memory of the engine until no dataframe uses it. So that data is in memory twice, unless you delete the original. Only the needed columns of a Parquet file are read.
- **The engine checks every buffer that it gets:** sizes, offsets and UTF-8. Wrong data is an error with the name of the column.
- **If the engine stops, the data in its memory is lost.** The next use of such a dataframe is a `DataLostError`; dataframes over files keep working. The same happens in the child of a `fork`, which starts its own engine.
- **Ctrl+C** stops the wait. If the engine has tables in memory, it finishes the interrupted work in the background, so as not to lose them, and the next operation waits for it; a second Ctrl+C then stops the engine.
- **A file that changes after `read_parquet` is an error** (`SourceChangedError`), and not a result with mixed data.
- **`write_parquet` writes to a temporary name and then renames it,** so a failure leaves the old file as it was.

**Cost of the bridge**, measured on one computer with a file of 9.4 million rows: starting the engine takes about 30 ms, once. After that, a small query (1,000 rows, with the result as a Python dict) takes 1.1 ms, against 0.7 ms in polars. Filtering and grouping the large file takes 126 ms, against 75 ms. Reading three whole columns and bringing them to polars takes 0.17 s, against 0.02 s when polars reads them itself. The pipe copies about 4 GB per second: `from_arrow` takes 40 ms with 10 million rows of three numbers (190 MB) and 70 ms with 10 million texts (236 MB), and `to_arrow` takes 40 ms with each. The one case that got slower when the temporary files went away is `from_polars` with text: from 47 to 86 ms with 10 million texts. The engine now checks the UTF-8 and joins the pieces of the column when the data comes in, and not at the first use. With the first use included, the time went from 96 to 89 ms.

## What is there

| | |
|---|---|
| Input and output | `read_parquet`, `scan_parquet`, `write_parquet`, `from_dict` / `DataFrame`, `to_dict`, `to_dicts`, `rows`, `from_` and `to_` for `polars`, `arrow` and `pandas` |
| Dataframes | `select`, `with_columns`, `filter`, `sort`, `group_by().agg()`, `join` (inner, left, right, full, semi, anti, cross), `unique`, `concat`, `drop_nulls`, `drop`, `rename`, `head`, `tail`, `slice`, `with_row_index`, `schema`, `columns`, `height` |
| Expressions | arithmetic, comparisons, `&`, `\|`, `~`, `when().then().otherwise()`, `is_in`, `is_between`, `is_null`, `fill_null`, `fill_nan`, `coalesce`, `clip`, `cast`, `abs`, `sign`, `round`, `floor`, `ceil`, `truncate`, `sqrt`, `exp`, `log` and others |
| Aggregations | `sum`, `mean`, `min`, `max`, `count`, `null_count`, `n_unique`, `first`, `last`, `std`, `median`, `quantile`, `len` |
| `.str` | `len_chars`, `len_bytes`, `to_lowercase`, `to_uppercase`, `contains`, `starts_with`, `ends_with`, `slice`, `head`, `tail`, `replace`, `replace_all`, `strip_chars`, `strip_prefix`, `strip_suffix` |
| `.dt` | `year`, `quarter`, `month`, `day`, `ordinal_day`, `weekday`, `hour`, `minute`, `second`, `millisecond`, `microsecond`, `nanosecond`, `truncate`, `date` |
| Types | `Boolean`, `Int8`, `Int16`, `Int32`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32`, `Float64`, `String`, `Date`, `Time`, `Datetime` (microseconds), `Datetime("ms")`, `Datetime("ns")`, `Decimal(precision, scale)` up to 18 digits |

The tests run the same code on polars and on tabulean and compare the results, with nulls, accents and empty dataframes.

## Find the cases you forgot

Name the cases that your pipeline handles and say what you assume about the data. `check` tells which rows fall in no case, from the names and types of the columns alone, **before any data arrives**.

```python
from datetime import date

entries = tb.schema(amount=tb.Int64, description=tb.String, date=tb.Date)   # or the `schema` of a dataframe

assumptions = [
    tb.col("amount").is_not_null(),
    tb.col("date").is_between(date(2026, 1, 1), date(2026, 12, 31)),
]

cases = tb.cases(
    charge         = (tb.col("amount") > 0) & (tb.col("description") != ""),
    no_description = (tb.col("amount") > 0) & (tb.col("description") == ""),
    refund         = tb.col("amount") < 0,
    old_rule       = tb.col("date") < date(2026, 1, 1),
)

print(cases.check(entries, assuming=assumptions))
```

```text
✘ 2 missing cases
  1. amount = 0    e.g. amount=0, description="", date=2026-01-01
  2. amount > 0 and description is null    e.g. amount=1, description=null, date=2026-01-01
⚠ old_rule is unreachable: the assumptions require date >= 2026-01-01
```

To close a gap, add a case for it or declare it impossible with one more assumption. The first case that is true wins, and a null condition is not true.

| `report.answer` | Meaning | Backed by |
|---|---|---|
| `"complete"` | Every row that meets the assumptions falls in a case. `report.complete` is `True` | Theorem |
| `"missing"` | `report.missing` has the gaps, each with a `region` in words and an `example` as a dict | Theorem: the example meets the assumptions and falls in no case |
| `"possibly missing"` | Neither proved nor refuted. `report.possibly_missing` has the suspicious regions | Nothing: read it as a warning |
| `"contradictory assumptions"` | No row can meet them all. `report.contradiction` has the ones that clash | Theorem |

`report.unreachable` has the cases that take no row, because of the assumptions or of the earlier cases. That is a theorem too.

- **The conditions are the expressions of the package,** read by the same code that runs `filter`. A missing column, a wrong type or an unknown function is an error.
- **Always decided:** comparisons with constants and between columns of the same type, nulls, `is_in`, `is_between`, `fill_null`, `when/then`, and differences of two `Int32` or `Int64` columns, such as `a - b <= 30`.
- **May end in `"possibly missing"`:** the other functions (`str.contains`, `dt.year`, `cast`, products). The engine takes them as unknown values, and does not even see that `dt.year()` in two conditions is the same value. Compare dates with dates instead: `date < date(2026, 1, 1)`. A `cast` can also be implicit, when an integer column is compared with a float or with a column of another type, or a `Datetime("ns")` with a Python `datetime`.
- **Not proved, only tested:** the way from the Python expression to the engine and back.

## What is missing

Most of these raise `UnsupportedError`, which is also a `NotImplementedError`. A method that is not in the table above does not exist.

- Window expressions (`over`, `shift`, `rolling_*`, `cum_*`), `pivot`, `unpivot`, `join_asof`, `group_by_dynamic`. The Lean library has some of them.
- Regular expressions: `contains`, `replace` and `replace_all` take plain text. A pattern with special characters is refused, unless you pass `literal=True`.
- Python functions over values (`map_elements`, `map_batches`): see above.
- Aggregations inside `filter` and `with_columns`, such as `col("x") - col("x").mean()`.
- Strict casts that may fail, such as `Float64` to `Int64`: pass `strict=False` to get null where the value does not fit. There are no casts from text, or from dates to text.
- Arithmetic on `Float32` (cast to `Float64` first), and `//` and `%` on floats.
- `unique(keep="last")` and `keep="none"`, `join(validate=...)`, `fill_null(strategy=...)`, `log(base)`, negative numbers in `head`, `tail` and `slice`.
- Arithmetic, `sum`, `mean` and casts of `Decimal`, comparing two `Decimal` columns of different types, and more than 18 digits.
- Time zones, times in milliseconds in a Parquet file, categories, lists and structs. `read_parquet`, `from_polars` and `from_arrow` refuse such columns and name them. Categories become text in `from_polars`, `from_arrow` and `from_pandas`.
- `Series`, CSV and SQL.

## Differences from polars

- `group_by`, `unique` and `join` always give the rows in a fixed order: groups and distinct rows by first appearance, and joins in the order of the left side (of the right side in a right join).
- Counts are `Int64`, and the parts of a date are `Int32`.
- `UInt64` does not mix with signed integers, columns or negative literals: cast one of them. polars gives `Int128`, or wraps the values into `Int64`.
- A `Date` column is not compared with a `Datetime` column: cast one of them. A Python `date` can be compared with both.
- `Datetime` columns keep the unit that they have in the file or in memory. Mixed units follow polars: a comparison, a subtraction or a `fill_null` rounds both sides down to the less precise unit, `is_in` compares the exact instants, and `join` and `concat` need a `cast`.
- A strict cast to `Datetime("ns")`, which only holds the years 1677 to 2262, is refused: pass `strict=False` to get null where the value does not fit.
- `to_dict` and `rows` round `Datetime("ns")` down to microseconds, the most that a Python `datetime` holds, as polars does. `to_polars`, `to_arrow` and `write_parquet` keep the nanoseconds.
- `Time` has no arithmetic: `a - b` gives a duration in polars, and here it is refused; cast to `Int64` to subtract nanoseconds. A strict cast from `Int64` to `Time` is refused too.
- `to_dict` and `rows` round `Time` down to microseconds, like `Datetime("ns")`.
- A `decimal.Decimal` next to a `Decimal` column has to fit its type: `col("a") > Decimal("0.001")` with two digits after the point is an error here. `fill_null` keeps the type of the column, and polars goes to 38 digits.
- Casting a `Date` beyond the years ±290,000 to `Datetime` gives null, because it does not fit.
- The time zone of a timestamp is dropped when it comes in, from a file or from memory; the values stay in UTC.
- Names of errors are similar, but not all equal. They all derive from `tabulean.TabuleanError`.

## Adding a function

A function that exists in the Lean library takes two lines:

1. One in the table of [`Tabulean/Dyn/Functions.lean`](../Tabulean/Dyn/Functions.lean), with its name, the types of its arguments, the type of its result and the Lean expression. The checks, the conversions and the error messages come from it.
2. One in [`tabulean/expr.py`](tabulean/expr.py), with the method: `def to_lowercase(self): return self._e._op("str.to_lowercase")`. An argument that is another column goes through `_node` or `_column`.

Then add it to `tests/test_polars.py`, if polars has it. A test fails when a function is only on one side.

## Adding a type

A type of fixed width that the Lean library has takes one line in each of these: `typeName` and `allTypes` in `Tabulean/Dyn`, the types in [`tabulean/datatypes.py`](tabulean/datatypes.py), the two tables at the top of [`tabulean/_arrow.py`](tabulean/_arrow.py), and the Python values in `tabulean/_values.py`. The buffers of [`Tabulean/Dyn/Wire.lean`](../Tabulean/Dyn/Wire.lean) need no change.

## Tests

```sh
python -I python/tests/test_package.py
python -I python/tests/test_cases.py     # polars for the whole of it
python -I python/tests/test_memory.py    # polars and pyarrow for the whole of it
python -I python/tests/test_polars.py    # needs polars
```
