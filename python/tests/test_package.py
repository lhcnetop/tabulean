"""What polars cannot check: errors before reading data, files, the engine process and conversions.

Run from anywhere: python -I python/tests/test_package.py"""

import datetime as dt
import decimal
from decimal import Decimal as D
import pickle
import gc
import math
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

import tabulean as tb
from tabulean import _engine, _values, expr as _expr

try:
    import polars as pl
    import pyarrow as pa
    import pyarrow.parquet as pq
except ImportError:
    pl = pa = pq = None
try:
    import pandas as pd
except ImportError:
    pd = None


def frame():
    return tb.DataFrame({"a": [1, 2, None], "s": ["x", "ação", None], "f": [1.5, None, -2.0]})


class Errors(unittest.TestCase):
    """Every error here appears when the plan is written. `run` is blocked to prove that no data is read."""

    def setUp(self):
        self.df = frame()
        self.ask = _engine.engine.ask

        def ask(command, **request):
            self.assertNotEqual(command, "run", "the plan ran")
            return self.ask(command, **request)
        _engine.engine.ask = ask

    def tearDown(self):
        del _engine.engine.ask

    def test_missing_column(self):
        df = self.df
        for f in (lambda: df.select("nope"), lambda: df.filter(tb.col("nope") > 1), lambda: df.sort("nope"),
                  lambda: df.with_columns(x=tb.col("nope") + 1), lambda: df.group_by("nope").agg(tb.len()), lambda: df.unique("nope"),
                  lambda: df.group_by("a").agg(tb.col("nope").sum()), lambda: df.join(df, on="nope"), lambda: df.drop("nope"),
                  lambda: df.rename({"nope": "x"}), lambda: df.drop_nulls("nope")):
            with self.assertRaises(tb.ColumnNotFoundError) as e:
                f()
            self.assertIn("nope", str(e.exception))
            self.assertIn("available columns", str(e.exception))

    def test_wrong_type(self):
        df = self.df
        for f in (lambda: df.filter("a"), lambda: df.filter(tb.col("s") > 1), lambda: df.select(tb.col("s") + 1),
                  lambda: df.select(tb.col("a").str.len_chars()), lambda: df.select(tb.col("a").dt.year()), lambda: df.select(tb.col("s").sum()),
                  lambda: df.join(df, left_on="a", right_on="s"), lambda: tb.concat([df, df.select("a")]),
                  lambda: df.select(tb.col("a") & tb.col("a")), lambda: df.select(tb.col("a").fill_null("x"))):
            self.assertRaises(tb.SchemaError, f)
        days = tb.DataFrame({"d": [dt.date(2020, 1, 1)], "t": [dt.datetime(2020, 1, 1)]})
        for f in (lambda: days.select(tb.col("d").dt.hour()), lambda: days.filter(tb.col("d") == tb.col("t")), lambda: days.filter(tb.col("d") > 1)):
            self.assertRaises(tb.SchemaError, f)

    def test_other(self):
        df = self.df
        self.assertRaises(tb.DuplicateError, lambda: df.select("a", "a"))
        self.assertRaises(tb.DuplicateError, lambda: df.rename({"a": "s"}))
        self.assertRaises(tb.InvalidOperationError, lambda: df.group_by("s").agg("a"))
        self.assertRaises(tb.InvalidOperationError, lambda: df.select(tb.col("a").sum(), "s"))
        for f in (lambda: df.select(tb.col("s").str.contains("a.*")), lambda: df.select(tb.col("a").sum().over("s")),
                  lambda: df.unique(keep="last"), lambda: df.head(-1), lambda: df.select(tb.col("f").cast(tb.Int64)),
                  lambda: df.select(tb.col("a").fill_null(strategy="forward")), lambda: df.join(df, on="a", validate="1:1")):
            self.assertRaises(NotImplementedError, f)
        self.assertRaises(tb.InvalidArgumentError, lambda: df.join(df, on="a", how="outer"))
        self.assertRaises(TypeError, lambda: 0 < tb.col("a") < 2)
        self.assertRaises(TypeError, lambda: bool(df))
        self.assertRaises(TypeError, lambda: tb.concat([1]))


class Values(unittest.TestCase):
    def test_round_trip(self):
        data = {
            "b": [True, None, False], "i": [2**63 - 1, None, -2**63], "i32": [2**31 - 1, -2**31, None], "f": [math.inf, None, -0.0],
            "g": [0.5, 1.25, None], "s": ["", None, "ação 日本 🎉\n\0\"\\"], "t": [dt.datetime(1, 1, 1), None, dt.datetime(9999, 12, 31, 23, 59, 59, 999999)],
            "d": [dt.date(1, 1, 1), None, dt.date(9999, 12, 31)], "n": [None, None, None], "ação \"x\"": [1, 2, 3]}
        df = tb.from_dict(data, schema={"i32": tb.Int32, "g": tb.Float32, "n": tb.String})
        self.assertEqual(df.to_dict(), data)
        self.assertEqual(df.collect().with_row_index().drop("index").to_dict(), data)
        self.assertEqual([t.name for t in df.dtypes], ["Boolean", "Int64", "Int32", "Float64", "Float32", "String", "Datetime", "Date", "String", "Int64"])
        self.assertTrue(math.isnan(tb.DataFrame({"x": [math.nan]}).head().item()))

    def test_sizes(self):
        # sizes around the limits of bytes, pages and row groups
        for n in (1, 7, 8, 9, 64, 65, 504, 131071, 131073, (1 << 20) + 3):
            for step in (0, 3):
                x = [None if step and i % step == 0 else i for i in range(n)]
                b = [None if step and i % step == 0 else i % 5 == 0 for i in range(n)]
                df = tb.DataFrame({"x": x, "b": b}, schema={"x": tb.Int64, "b": tb.Boolean})
                got = df.filter(tb.lit(True)).to_dict()
                self.assertTrue(got == {"x": x, "b": b}, (n, step))
                self.assertEqual(len(df.drop_nulls()), sum(v is not None for v in x))

    def test_bad_values(self):
        for data, error in (({"a": [1, "x"]}, TypeError), ({"a": [None]}, TypeError), ({"a": []}, TypeError), ({"a": [1], "b": [1, 2]}, ValueError),
                            ({"a": [2**63]}, OverflowError), ({"a": ["\ud800"]}, ValueError), ({"a": [[1]]}, TypeError), ({}, ValueError),
                            ({"a": "abc"}, TypeError), ({1: [1]}, TypeError), ({"a": [dt.datetime(2020, 1, 1, tzinfo=dt.timezone.utc)]}, ValueError)):
            self.assertRaises(error, lambda: tb.from_dict(data))
        self.assertRaises(TypeError, lambda: tb.from_dict({"a": [1.5]}, schema={"a": tb.Int64}))
        self.assertRaises(OverflowError, lambda: tb.from_dict({"a": [2**31]}, schema={"a": tb.Int32}))
        self.assertEqual(tb.from_dict({"a": [1, 2.5]}).to_dict(), {"a": [1.0, 2.5]})

    def test_results(self):
        df = frame()
        self.assertEqual(df.rows(), [(1, "x", 1.5), (2, "ação", None), (None, None, -2.0)])
        self.assertEqual(df.to_dicts()[0], {"a": 1, "s": "x", "f": 1.5})
        self.assertEqual(df.select(tb.col("a").sum()).item(), 3)
        self.assertEqual((df.height, df.width, len(df), df.columns), (3, 3, 3, ["a", "s", "f"]))
        self.assertEqual(repr(df), 'shape: (3, 3)\n' 'a     | s      | f\n' 'Int64 | String | Float64\n' '------+--------+--------\n'
                                   '1     | "x"    | 1.5\n' '2     | "ação" | null\n' 'null  | null   | -2')
        self.assertIn("shape: (30, 12)", repr(tb.DataFrame({f"c{i}": range(30) for i in range(12)})))
        self.assertEqual(repr((tb.col("a") + 1).alias("x")), '(col("a") + 1).alias("x")')

    def test_deep_plan(self):
        df = tb.DataFrame({"a": [0]})
        for _ in range(1500):
            df = df.with_columns(tb.col("a") + 1)
        self.assertEqual(df.item(), 1500)


class Types(unittest.TestCase):
    def test_datetime_units(self):
        for u in ("ms", "us", "ns"):
            t = tb.Datetime(u)
            self.assertIs(t, tb.Datetime(u))
            self.assertIs(pickle.loads(pickle.dumps(t)), t)
        self.assertIs(tb.Datetime(), tb.Datetime)
        self.assertEqual(repr(tb.Datetime("ms")), "Datetime('ms')")
        self.assertEqual(len({tb.Datetime("ms"), tb.Datetime, tb.Datetime("ns")}), 3)
        self.assertRaises(ValueError, tb.Datetime, "s")
        self.assertRaises(tb.UnsupportedError, tb.Datetime, "us", "UTC")


class Decimals(unittest.TestCase):
    XS = [D("12.34"), None, D("-0.50"), D("0.00"), D("99999999.99")]

    def test_types(self):
        self.assertIs(tb.Decimal(10, 2), tb.Decimal(10, 2))
        self.assertNotEqual(tb.Decimal(10, 2), tb.Decimal(10, 3))
        self.assertIs(pickle.loads(pickle.dumps(tb.Decimal(10, 2))), tb.Decimal(10, 2))
        self.assertEqual((repr(tb.Decimal(10, 2)), tb.Decimal(10, 2).precision, tb.Decimal(10, 2).scale), ("Decimal(10, 2)", 10, 2))
        self.assertEqual((tb.Decimal(38, 2).precision, tb.Decimal(38, 2).scale), (38, 2))
        for p, s in ((0, 0), (4, 5), (4, -1), (39, 2)):
            self.assertRaises(ValueError, tb.Decimal, p, s)
        self.assertRaises(TypeError, tb.Decimal, "10", 2)

    def test_values(self):
        df = tb.DataFrame({"a": self.XS}, schema={"a": tb.Decimal(10, 2)})
        self.assertEqual((df.schema, df.to_dict()), ({"a": tb.Decimal(10, 2)}, {"a": self.XS}))
        self.assertEqual([str(x) for x in df.to_dict()["a"]], ["12.34", "None", "-0.50", "0.00", "99999999.99"])
        # the scale is the largest one of the values
        self.assertEqual(tb.DataFrame({"a": [D("1.5"), D("2.125"), D("1E+2")]}).schema, {"a": tb.Decimal(38, 3)})
        # more than 18 digits: 16 bytes for each value, both ways
        for t, xs in ((tb.Decimal(38, 8), [D("9" * 30 + ".12345678"), None, D("-1.00000000"), D("0E-8")]),
                      (tb.Decimal(38, 0), [D("9" * 38), None, D("-" + "9" * 38), D(0)]), (tb.Decimal(19, 19), [D("-0." + "9" * 19), D("1E-19")])):
            self.assertEqual(tb.DataFrame({"a": xs}, schema={"a": t}).to_dict(), {"a": xs})
        self.assertEqual(tb.DataFrame({"a": [1, D("2.5")]}, schema={"a": tb.Decimal(3, 1)}).to_dict(), {"a": [D("1.0"), D("2.5")]})
        with decimal.localcontext() as c:
            c.prec = 3
            self.assertEqual(df.to_dict(), {"a": self.XS})
        for bad, error in ((D("0.001"), OverflowError), (D("100000000"), OverflowError), (D("1e999999"), OverflowError), (D("NaN"), ValueError),
                           (1.5, TypeError), ("1.5", TypeError), (True, TypeError)):
            with self.subTest(bad=bad):
                self.assertRaises(error, tb.DataFrame, {"a": [bad]}, {"a": tb.Decimal(10, 2)})
        self.assertRaises(TypeError, tb.DataFrame, {"a": [1, D("2.5")]})
        self.assertRaises(ValueError, tb.DataFrame, {"a": [D("inf")]})

    def test_expressions(self):
        df = tb.DataFrame({"a": self.XS, "b": self.XS[::-1]}, schema={"a": tb.Decimal(10, 2), "b": tb.Decimal(10, 2)})
        a, b = tb.col("a"), tb.col("b")
        got = df.select(x=a > D("0.5"), y=a == D("12.340"), z=a < 0, w=a < b, f=a.fill_null(1), i=a.is_in([D("12.34"), D("0.001")]))
        self.assertEqual(got.to_dict(), {
            "x": [True, None, False, False, True], "y": [True, None, False, False, False], "z": [False, None, True, False, False],
            "w": [True, None, False, None, False], "f": [D("12.34"), D(1), D("-0.50"), D(0), D("99999999.99")], "i": [True, None, False, False, False]})
        # a value that the type of the column does not hold is compared exactly
        for v, n in ((D("0.001"), 2), (D("1e8"), 0), (10 ** 8, 0), (D("12.339"), 2), (1.5, 2), (D("1234567890.1234567890"), 0)):
            self.assertEqual(df.filter(a > v).height, n)
        # `+`, `-`, `*` and `sum` give `Decimal(38, s)`, with the largest scale; the product is rounded to it, half to even
        twice = [D("24.68"), None, D("-1.00"), D("0.00"), D("199999999.98")]
        got = df.select(x=a + a, y=a * 2, z=a - b, w=a * D("0.5"), v=a + 1.5, f=a.cast(tb.Float64))
        self.assertEqual(got.schema, {"x": tb.Decimal(38, 2), "y": tb.Decimal(38, 2), "z": tb.Decimal(38, 2), "w": tb.Decimal(38, 2),
                                      "v": tb.Float64, "f": tb.Float64})
        self.assertEqual(df.select(s=a.sum(), m=a.mean()).to_dict(), {"s": [D("100000011.83")], "m": [25000002.9575]})
        self.assertEqual(got.to_dict()["x"], twice)
        self.assertEqual(got.to_dict()["y"], twice)
        self.assertEqual(got.to_dict()["z"], [D("-99999987.65"), None, D("0.00"), None, D("99999987.65")])
        self.assertEqual(got.to_dict()["w"], [D("6.17"), None, D("-0.25"), D("0.00"), D("50000000.00")])
        self.assertEqual(df.select(x=tb.col("a") * D("0.05"), y=tb.col("a") * D("0.15")).to_dict(),
                         {"x": [D("0.62"), None, D("-0.02"), D("0.00"), D("5000000.00")], "y": [D("1.85"), None, D("-0.08"), D("0.00"), D("15000000.00")]})
        # more than 38 digits is an error, as in polars; in Lean it is null
        big = tb.DataFrame({"a": [D("9" * 37), None]}, schema={"a": tb.Decimal(38, 0)})
        for e in (tb.col("a") * 100, tb.col("a") + tb.col("a") * 10, (tb.col("a") * 11).sum()):
            self.assertRaises(tb.ComputeError, lambda: big.select(e).to_dict())
        many = tb.DataFrame({"a": [D("9" * 37)] * 11}, schema={"a": tb.Decimal(38, 0)})
        self.assertRaises(tb.ComputeError, lambda: many.select(tb.col("a").sum()).to_dict())
        self.assertRaises(tb.InvalidOperationError, lambda: big.select(tb.col("a").cast(tb.Decimal(10, 0))).to_dict())
        self.assertEqual(big.select(tb.col("a").cast(tb.Decimal(10, 0), strict=False)).to_dict(), {"a": [None, None]})
        self.assertRaises(tb.UnsupportedError, df.select, a / b)
        self.assertRaises(ValueError, lambda: a > D("NaN"))


class Times(unittest.TestCase):
    AT = [dt.time(23, 59, 59, 999999), None, dt.time(0), dt.time(9, 30)]

    def test_values(self):
        for schema in (None, {"t": tb.Time}, {"t": dt.time}):
            df = tb.DataFrame({"t": self.AT}, schema=schema)
            self.assertEqual((df.schema, df.to_dict()), ({"t": tb.Time}, {"t": self.AT}))
        self.assertRaises(ValueError, tb.DataFrame, {"t": [dt.time(1, tzinfo=dt.timezone.utc)]})
        self.assertRaises(tb.UnsupportedError, lambda: tb.col("t") == dt.time(1, tzinfo=dt.timezone.utc))
        for bad in (1, "09:30", dt.datetime(2020, 1, 1)):
            self.assertRaises(TypeError, tb.DataFrame, {"t": [bad]}, {"t": tb.Time})

    def test_expressions(self):
        df = tb.DataFrame({"t": self.AT, "d": [dt.date(2024, 2, 29), dt.date(2020, 1, 1), None, dt.date(1969, 12, 31)]})
        t, d = tb.col("t"), tb.col("d")
        got = df.select(h=t.dt.hour(), us=t.dt.microsecond(), late=t > dt.time(9), n=t.cast(tb.Int64), back=t.cast(tb.Int64).cast(tb.Time, strict=False),
                        at=d.dt.combine(t), ms=d.dt.combine(dt.time(1, 2, 3, 4567), "ms"))
        self.assertEqual(got.to_dict(), {
            "h": [23, None, 0, 9], "us": [999999, None, 0, 0], "late": [True, None, False, True],
            "n": [86399999999000, None, 0, 34200000000000], "back": self.AT,
            "at": [dt.datetime(2024, 2, 29, 23, 59, 59, 999999), None, None, dt.datetime(1969, 12, 31, 9, 30)],
            "ms": [dt.datetime(2024, 2, 29, 1, 2, 3, 4000), dt.datetime(2020, 1, 1, 1, 2, 3, 4000), None, dt.datetime(1969, 12, 31, 1, 2, 3, 4000)]})
        self.assertEqual(got.select(x=tb.col("at").dt.time()).to_dict(), {"x": [self.AT[0], None, None, self.AT[3]]})
        ints = tb.DataFrame({"i": [-1, 0, 86399999999999, 86400000000000]})
        self.assertEqual(ints.select(tb.col("i").cast(tb.Time, strict=False)).to_dict(), {"i": [None, dt.time(0), dt.time(23, 59, 59, 999999), None]})
        self.assertRaises(ValueError, d.dt.combine, t, "s")
        for f in (lambda: ints.select(tb.col("i").cast(tb.Time)), lambda: df.select(t.dt.year()), lambda: df.select(t + t), lambda: df.select(t - t),
                  lambda: df.filter(t == "09:30"), lambda: df.filter(t == dt.datetime(2020, 1, 1)), lambda: df.select(t.sum())):
            self.assertRaises(tb.TabuleanError, f)

    def test_verbs_and_files(self):
        df = tb.DataFrame({"t": [*self.AT, dt.time(0)], "i": range(5)})
        t = tb.col("t")
        self.assertEqual(df.sort("t", descending=True).to_dict()["i"], [1, 0, 3, 2, 4])
        self.assertEqual(df.group_by("t").agg(tb.col("i").sum()).rows(), [(self.AT[0], 0), (None, 1), (dt.time(0), 6), (self.AT[3], 3)])
        self.assertEqual(df.select(a=t.min(), b=t.max()).rows(), [(dt.time(0), self.AT[0])])
        self.assertEqual(len(df.join(df, on="t")), 6)
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "t.parquet")
            df.write_parquet(p)
            back = tb.read_parquet(p)
            self.assertEqual((back.schema, back.to_dict()), (df.schema, df.to_dict()))
            self.assertEqual(back.filter(t >= dt.time(9, 30)).to_dict()["i"], [0, 3])


class Files(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory(prefix="tabulean ação ")
        self.path = os.path.join(self.dir.name, "dados é.parquet")

    def tearDown(self):
        self.dir.cleanup()

    def test_write_and_read(self):
        for compression in ("zstd", "snappy", "uncompressed"):
            frame().write_parquet(self.path, compression=compression)
            df = tb.read_parquet(pathlib.Path(self.path))
            self.assertEqual(df.to_dict(), frame().to_dict())
            if pl:
                self.assertEqual(pl.read_parquet(self.path).to_dict(as_series=False), frame().to_dict())
        self.assertEqual(os.listdir(self.dir.name), ["dados é.parquet"])
        self.assertEqual(tb.read_parquet(self.path, columns=["s"], n_rows=1).rows(), [("x",)])
        self.assertEqual(len(tb.read_parquet([self.path, self.path])), 6)
        self.assertRaises(tb.ColumnNotFoundError, lambda: tb.read_parquet(self.path, columns=["zz"]))

    def test_write_over_the_source(self):
        frame().write_parquet(self.path)
        df = tb.read_parquet(self.path)
        df.filter(tb.col("a") == 2).write_parquet(self.path)
        self.assertEqual(tb.read_parquet(self.path).rows(), [(2, "ação", None)])
        self.assertRaises(tb.SourceChangedError, df.to_dict)

    def test_failed_write_keeps_the_old_file(self):
        frame().write_parquet(self.path)
        self.assertRaises(NotImplementedError, lambda: frame().write_parquet(self.path, compression="lz4"))
        self.assertEqual(tb.read_parquet(self.path).rows(), frame().rows())
        self.assertEqual(os.listdir(self.dir.name), ["dados é.parquet"])
        self.assertRaises(FileNotFoundError, lambda: frame().write_parquet(os.path.join(self.dir.name, "no", "x.parquet")))

    def test_bad_files(self):
        self.assertRaises(FileNotFoundError, lambda: tb.read_parquet(self.path))
        self.assertRaises(IsADirectoryError, lambda: tb.read_parquet(self.dir.name))
        for content in (b"", b"abc", b"PAR1" + b"x" * 50, b"PAR1" + b"\xff" * 20 + b"\x14\0\0\0PAR1"):
            with open(self.path, "wb") as f:
                f.write(content)
            with self.assertRaises(tb.ParquetError) as e:
                tb.read_parquet(self.path)
            self.assertIn("dados é.parquet", str(e.exception))

    def test_long_path(self):
        top = os.path.join(self.dir.name, "x" * 60)
        folder = os.path.join(top, *["y" * 60] * 4)
        os.makedirs(_engine.engine_path(folder))
        try:
            path = os.path.join(folder, "a.parquet")
            frame().write_parquet(path)
            self.assertEqual(tb.read_parquet(path).rows(), frame().rows())
        finally:
            shutil.rmtree(("\\\\?\\" if os.name == "nt" else "") + top)

    @unittest.skipUnless(pa, "needs pyarrow")
    def test_unsupported_columns(self):
        pq.write_table(pa.table({"a": [1], "l": [[1, 2]], "z": pa.array([1], pa.decimal128(20, 2))}), self.path)
        with self.assertRaises(NotImplementedError) as e:
            tb.read_parquet(self.path)
        self.assertIn("z", str(e.exception))
        self.assertEqual(tb.read_parquet(self.path, columns=["a"]).rows(), [(1,)])

    @unittest.skipUnless(pa, "needs pyarrow")
    def test_only_needed_columns(self):
        # the bytes of column `b` are destroyed: the plan only works if it does not read them
        pq.write_table(pa.table({"a": [1, 2], "b": ["x", "y"]}), self.path, use_dictionary=False)
        c = pq.read_metadata(self.path).row_group(0).column(1)
        with open(self.path, "r+b") as f:
            f.seek(c.data_page_offset)
            f.write(b"\xff" * c.total_compressed_size)
        df = tb.read_parquet(self.path)
        self.assertEqual(df.filter(tb.col("a") > 1).select("a").rows(), [(2,)])
        self.assertEqual(len(df), 2)
        self.assertRaises(tb.ParquetError, df.to_dict)


class Expressions(unittest.TestCase):
    def test_functions_of_the_engine(self):
        # the table of the engine (Tabulean/Dyn/Functions.lean) and the methods here have the same functions
        table = set(_engine.engine.ask("functions")["functions"])
        for name in table:
            space, _, method = name.rpartition(".")
            # one row per unit of the result; here the unit is an argument
            method = "combine" if method.startswith("combine_") else method
            self.assertTrue(hasattr({"": tb.Expr, "str": _expr._Str, "dt": _expr._Dt}[space], method), name)
        for space, cls in (("str", _expr._Str), ("dt", _expr._Dt)):
            for method in vars(cls):
                if method == "combine":
                    self.assertLessEqual({f"dt.combine_{u}" for u in ("ms", "us", "ns")}, table)
                elif not method.startswith("_"):
                    self.assertIn(f"{space}.{method}", table)

    def test_nested_calls(self):
        e = tb.col("s")
        for _ in range(200):
            e = e.str.strip_chars()
        self.assertEqual(frame().select(e).rows(), [("x",), ("ação",), (None,)])

    def test_no_loops_over_columns(self):
        # columns become Python values only in from_dict and in to_dict and the like: the only value read here is the number of rows
        n = 1000
        df = tb.DataFrame({"k": [str(i % 7) for i in range(n)], "x": range(n), "d": [dt.date(2020, 1, 1)] * n})
        read, made = _values._values, _values.column

        def few(t, count, offsets, data):
            self.assertEqual(count, 1)
            return read(t, count, offsets, data)

        def none(*args):
            self.fail("a column was built from Python values")
        _values._values, _values.column = few, none
        try:
            with tempfile.TemporaryDirectory() as d:
                path = os.path.join(d, "x.parquet")
                (df.with_columns(y=tb.col("x") * 2, u=tb.col("k").str.to_uppercase(), m=tb.col("d").dt.month())
                 .filter(tb.col("y") > 10).join(df, on="x").sort("y", descending=True).write_parquet(path))
                got = tb.read_parquet(path)
                self.assertEqual(len(got), n - 6)
                got.collect()
                if pl:
                    self.assertEqual(tb.from_polars(got.to_polars()).to_arrow().num_rows, n - 6)
        finally:
            _values._values, _values.column = read, made
        self.assertFalse(any(hasattr(tb.Expr, f) for f in ("map_elements", "map_batches", "apply")))


class Process(unittest.TestCase):
    def test_restart(self):
        df = frame()
        len(df.filter(tb.lit(True)))
        _engine.engine._proc.kill()
        _engine.engine._proc.wait()
        # checking a plan needs no data; running it does
        plan = df.select("a")
        self.assertRaises(tb.DataLostError, plan.rows)
        self.assertEqual(frame().select("a").rows(), [(1,), (2,), (None,)])

    def test_threads(self):
        out = []

        def work(k):
            df = tb.DataFrame({"x": list(range(k + 1))})
            out.append(df.select(tb.col("x").sum()).item() == k * (k + 1) // 2)
        ts = [threading.Thread(target=work, args=(k,)) for k in range(24)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        self.assertEqual(out, [True] * 24)

    def test_no_dependencies(self):
        code = "import sys; sys.path.insert(0, sys.argv[1]); import tabulean as tb; tb.DataFrame({'a': [1]}).head().rows(); " \
               "sys.exit(bool({'numpy', 'polars', 'pandas', 'pyarrow'} & set(sys.modules)))"
        root = str(pathlib.Path(__file__).resolve().parents[1])
        self.assertEqual(subprocess.run([sys.executable, "-I", "-c", code, root]).returncode, 0)

    def test_missing_engine(self):
        env = {**os.environ, "TABULEAN_ENGINE": "nothing here"}
        code = "import sys; sys.path.insert(0, sys.argv[1]); import tabulean as tb\n" \
               "try: tb.DataFrame({'a': [1]}).head()\nexcept tb.EngineError as e: print(e)"
        root = str(pathlib.Path(__file__).resolve().parents[1])
        self.assertIn("nothing here", subprocess.run([sys.executable, "-c", code, root], env=env, capture_output=True, text=True).stdout)


class Conversions(unittest.TestCase):
    DATA = {"a": [1, None], "s": ["é", None], "t": [dt.datetime(2020, 1, 1, 5), None], "d": [dt.date(2020, 1, 1), None]}

    @unittest.skipUnless(pl, "needs polars")
    def test_polars(self):
        df = tb.from_polars(pl.DataFrame(self.DATA))
        self.assertEqual(df.to_dict(), self.DATA)
        self.assertEqual(df.to_polars().to_dict(as_series=False), self.DATA)

    @unittest.skipUnless(pa, "needs pyarrow")
    def test_arrow(self):
        df = tb.from_arrow(pa.table(self.DATA))
        self.assertEqual(df.to_dict(), self.DATA)
        self.assertEqual(df.to_arrow().to_pydict(), self.DATA)

    @unittest.skipUnless(pa and pd is not None, "needs pandas and pyarrow")
    def test_pandas(self):
        df = tb.from_pandas(pd.DataFrame({"a": [1, 2], "s": ["é", None], "t": pd.to_datetime(["2020-01-01", None])}))
        self.assertEqual(df.to_dict(), {"a": [1, 2], "s": ["é", None], "t": [dt.datetime(2020, 1, 1), None]})
        self.assertEqual(list(df.to_pandas()["a"]), [1, 2])


if __name__ == "__main__":
    unittest.main()
