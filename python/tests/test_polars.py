"""The same code runs on polars and on tabulean, and the results have to be equal.

Run from anywhere: python -I python/tests/test_polars.py"""

import datetime as dt
from decimal import Decimal as Dec, Context
import tempfile
import os
import math
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

import polars as pl
from polars.testing import assert_frame_equal

import tabulean as tb

D = dt.datetime
nan, inf = math.nan, math.inf

DATA = {
    "k": ["b", "a", None, "b", "ação", "a", "", "b"],
    "i": [3, -7, None, 0, 5, 5, -2, 9],
    "j": [2, -2, 4, None, 3, -3, 5, 7],
    "f": [1.5, nan, None, -0.0, 2.5, -inf, 0.5, 1e10],
    "s": [" São Paulo ", "rio", None, "", "ÁGUA água", "xxaxx", "日本語 text 🎉", "rio"],
    "b": [True, False, None, True, False, True, None, False],
    "t": [D(2024, 2, 29, 23, 59, 59, 123456), D(1969, 12, 31, 1, 2, 3), None, D(2023, 1, 1), D(2000, 12, 31, 12),
          D(2024, 2, 1), D(1900, 3, 1), D(2023, 1, 2, 5)],
    "d": [dt.date(2024, 2, 29), dt.date(1969, 12, 31), None, dt.date(2023, 1, 1), dt.date(2000, 12, 31),
          dt.date(1, 1, 1), dt.date(9999, 12, 31), dt.date(2023, 1, 2)],
}
OTHER = {
    "k": ["a", "b", None, "zzz", "a"],
    "i": [5, 3, None, 1, -7],
    "w": [10, 20, 30, 40, None],
    "d": [dt.date(2023, 1, 1), dt.date(1969, 12, 31), None, dt.date(2023, 1, 1), dt.date(2022, 1, 1)],
}


def types(m, names):
    all_types = {"k": m.String, "i": m.Int64, "j": m.Int32, "f": m.Float64, "s": m.String, "b": m.Boolean, "t": m.Datetime("us"),
                 "d": m.Date, "w": m.Int64}
    return {n: all_types[n] for n in names}


def make(m, data, rows=None):
    data = {k: v[:rows] for k, v in data.items()}
    return m.DataFrame(data, schema=types(m, data))


# enough digits for 38 (the default context has 28)
WIDE = Context(prec=60)


def narrow(df):
    """Integer types that tabulean does not have: counts are Int64 and parts of dates are Int32."""
    to = {pl.UInt32: pl.Int64, pl.Int8: pl.Int32, pl.Int16: pl.Int32}
    return df.with_columns([pl.col(n).cast(to[t]) for n, t in df.schema.items() if t in to])


class Case(unittest.TestCase):
    maxDiff = None

    def check(self, f, columns_only=False):
        """`f(module, df, other)` on both libraries, with data, with one side empty and with both."""
        for rows, rows2 in ((None, None), (0, None), (None, 0), (0, 0)):
            with self.subTest(rows=rows, rows2=rows2):
                want = narrow(f(pl, make(pl, DATA, rows), make(pl, OTHER, rows2)))
                got = f(tb, make(tb, DATA, rows), make(tb, OTHER, rows2))
                self.assertEqual(got.columns, want.columns)
                back = pl.DataFrame(got.to_dict(), schema={n: getattr(pl, t.name) if t.unit is None else pl.Datetime(t.unit)
                                                           for n, t in got.schema.items()})
                # literals and int32 sums may have another integer width; every other type has to be the same
                ints = (pl.Int32, pl.Int64)
                want = want.with_columns([pl.col(n).cast(back[n].dtype) for n in want.columns
                                          if want[n].dtype in ints and back[n].dtype in ints])
                assert_frame_equal(back, want, rel_tol=1e-12, abs_tol=0)
                self.assertEqual(got.shape, want.shape)
                assert_frame_equal(got.to_polars(), back)


class Expressions(Case):
    def test_arithmetic(self):
        self.check(lambda m, a, b: a.select(
            m.col("i") + 1, (m.col("i") - m.col("j")).alias("b"), (m.col("i") * m.col("f")).alias("c"), (2 * m.col("i") + 1).alias("d"),
            (m.col("i") / m.col("j")).alias("e"), (m.col("i") // 3).alias("f"), (m.col("i") % -3).alias("g"), (7 // m.col("i")).alias("h"),
            (-m.col("i")).alias("n"), (1.5 - m.col("i")).alias("o"), (10 / m.col("f")).alias("p"), x=m.col("i").abs(), y=m.col("i").sign()))

    def test_names(self):
        self.check(lambda m, a, b: a.select((m.col("i").alias("z") + 1), 1 + m.col("i"), m.col("j").cast(m.Float64) * m.col("f")))
        self.check(lambda m, a, b: a.select("k", "i", z="s"))
        self.check(lambda m, a, b: a.select(["k", m.col("i")], o=m.col("j")))

    def test_several_columns(self):
        self.check(lambda m, a, b: a.select(m.col("i", "j") * 2))
        self.check(lambda m, a, b: a.select(m.all()))
        self.check(lambda m, a, b: a.select(m.col("*").is_null()))
        self.check(lambda m, a, b: a.select(m.col(m.Int64, m.Int32).sum()))
        self.check(lambda m, a, b: a.with_columns(m.exclude("s", "t").is_null()))

    def test_comparisons(self):
        self.check(lambda m, a, b: a.select(
            m.col("i") > 1, (m.col("i") == m.col("j")).alias("b"), (m.col("s") == "rio").alias("c"), (m.col("k") < m.col("s")).alias("d"),
            (m.col("f") >= 1.5).alias("e"), (m.col("f") != m.col("f")).alias("f"), (m.col("b") == True).alias("g"),  # noqa: E712
            (m.col("t") > D(2000, 1, 1)).alias("h"), (1 < m.col("i")).alias("i2"), (m.col("d") <= dt.date(2023, 1, 1)).alias("l"),
            m.col("i").is_between(0, 5).alias("m"), m.col("i").is_between("j", 9, closed="left").alias("n"),
            (m.col("t") >= dt.date(2023, 1, 1)).alias("q"), m.col("k").is_in(["a", "ação"]).alias("o"), m.col("d").is_in([dt.date(2023, 1, 1)]).alias("p")))

    def test_logic(self):
        self.check(lambda m, a, b: a.select((m.col("b") & (m.col("i") > 0)), (m.col("b") | (m.col("i") > 0)).alias("o"), (~m.col("b")).alias("n")))

    def test_nulls(self):
        self.check(lambda m, a, b: a.select(
            m.col("i").fill_null(0), m.col("s").fill_null(m.col("k")), m.col("k").fill_null("?"), m.col("f").fill_nan(0.0),
            c=m.coalesce("k", "s", m.lit("x")), d=m.col("d").fill_null(dt.date(2000, 1, 1)), e=m.col("i").is_null(), g=m.col("i").is_not_null()))

    def test_when(self):
        self.check(lambda m, a, b: a.select(
            m.when(m.col("i") > 3).then(m.lit("big")).when(m.col("i") > 0).then(m.lit("small")).otherwise(m.lit("no")),
            x=m.when(m.col("b")).then("i"), y=m.when(m.col("b"), m.col("i") > 1).then(m.col("i")).otherwise(m.col("f"))))
        self.check(lambda m, a, b: a.select(m.when(k="a").then("i").otherwise(0)))

    def test_floats(self):
        self.check(lambda m, a, b: a.select(
            m.col("f").floor(), m.col("f").truncate().alias("tr"), m.col("i").floor().alias("fi"), m.col("f").ceil().alias("b"), m.col("f").round(1).alias("c"), m.col("i").cast(m.Float64).sqrt(),
            m.col("f").is_nan().alias("e"), m.col("f").is_finite().alias("g"), m.col("f").exp().alias("h"), m.col("f").log().alias("l")))

    def test_cast(self):
        self.check(lambda m, a, b: a.select(
            m.col("i").cast(m.Float64), m.col("i").cast(m.Int32, strict=False).alias("b"), m.col("b").cast(m.Int64).alias("c"),
            m.col("i").cast(m.String).alias("d"), m.lit(None).cast(m.String).alias("e"), m.col("j").clip(0, 4)))

    def test_str(self):
        self.check(lambda m, a, b: a.select(
            m.col("s").str.len_chars(), m.col("s").str.len_bytes().alias("b"), m.col("s").str.to_lowercase().alias("c"),
            m.col("s").str.to_uppercase().alias("d"), m.col("s").str.contains("ã").alias("e"), m.col("s").str.contains("a.", literal=True).alias("f"),
            m.col("s").str.starts_with("r").alias("g"), m.col("s").str.ends_with("o").alias("h"), m.col("s").str.slice(1, 3).alias("i"),
            m.col("s").str.slice(-3).alias("j"), m.col("s").str.head(2).alias("k"), m.col("s").str.tail(2).alias("l"),
            m.col("s").str.replace("x", "é").alias("m"), m.col("s").str.replace_all("x", "").alias("n"), m.col("s").str.strip_chars().alias("o"),
            m.col("s").str.strip_chars("x").alias("p"), m.col("s").str.strip_chars_start("x").alias("q"), m.col("s").str.strip_chars_end().alias("r"),
            m.col("s").str.strip_prefix("xx").alias("t"), m.col("s").str.strip_suffix("io").alias("u")))

    def test_dt(self):
        parts = ("year", "quarter", "month", "day", "ordinal_day", "weekday")
        self.check(lambda m, a, b: a.select([getattr(m.col("t").dt, p)().alias(p) for p in (*parts, "hour", "minute", "second", "millisecond", "microsecond", "nanosecond")]))
        self.check(lambda m, a, b: a.select([m.col("t").dt.truncate(e).alias(e) for e in ("15m", "1h", "1d", "1w", "1mo", "1y")]))
        self.check(lambda m, a, b: a.select([getattr(m.col("d").dt, p)().alias(p) for p in parts]))
        self.check(lambda m, a, b: a.select(m.col("t").dt.date(), x=m.col("d").cast(m.Datetime("us")), y=m.col("t").cast(m.Date)))
        self.check(lambda m, a, b: a.filter(m.col("d") > dt.date(1000, 1, 1), m.col("d") < dt.date(9000, 1, 1)).select(
            [m.col("d").dt.truncate(e).alias(e) for e in ("1d", "1w", "1mo", "1q", "1y")]))


class Units(unittest.TestCase):
    """`Datetime("ms")` and `Datetime("ns")`, with the values in memory: a Python `datetime` has no nanoseconds."""
    SEC = {"ms": 10 ** 3, "us": 10 ** 6, "ns": 10 ** 9}

    def frame(self, rows=None):
        sec = [0, -1, 1, 951782400, 1709251199, -62135596800 // 8, 4102444800, 1672531200, None, 1672531200]
        sub = [0, 999_999_999, 1, 123_456_789, 999_999_999, 5, 0, 1000, 0, 1_000_000]
        cols = {"k": list("abcabcabca"), "i": list(range(10))}
        for u, p in self.SEC.items():
            x = [None if s is None else s * p + n * p // 10 ** 9 for s, n in zip(sec, sub)]
            cols[u] = pl.Series(x, dtype=pl.Int64).cast(pl.Datetime(u))
            cols[u + "2"] = cols[u].reverse()
        return pl.DataFrame(cols)[:rows]

    def check(self, f, two=False):
        for rows in (None, 0):
            with self.subTest(rows=rows):
                a = self.frame(rows)
                want = narrow(f(pl, a, *[a[2:7]] * two))
                got = f(tb, tb.from_polars(a), *[tb.from_polars(a[2:7])] * two).to_polars()
                assert_frame_equal(got, want)

    def test_parts(self):
        parts = ("year", "quarter", "month", "day", "ordinal_day", "weekday", "hour", "minute", "second", "millisecond", "microsecond", "nanosecond", "date")
        every = ("1us", "1500us", "1ms", "7s", "15m", "1h", "1d", "1w", "1mo", "1q", "1y")
        for u in self.SEC:
            self.check(lambda m, a: a.select([getattr(m.col(u).dt, p)().alias(p) for p in parts]))
            self.check(lambda m, a: a.select([m.col(u).dt.truncate(e).alias(e) for e in every]))

    def test_cast(self):
        for u in self.SEC:
            for v in self.SEC:
                self.check(lambda m, a: a.select(m.col(u).cast(m.Datetime(v), strict=False)))
            self.check(lambda m, a: a.select(m.col(u).cast(m.Date), x=m.col(u).cast(m.Date).cast(m.Datetime(u), strict=False)))
        self.check(lambda m, a: a.select(m.col("ns").cast(m.Datetime("us")), x=m.col("us").cast(m.Datetime("ms")), y=m.col("ms").cast(m.Datetime("us"))))
        # out of range: null, as in polars with strict=False; a strict cast is refused before it runs
        far = pl.DataFrame({"t": [D(1, 1, 1), D(2020, 1, 1), D(9999, 1, 1)]})
        for u in ("us", "ms"):
            a = far.cast(pl.Datetime(u))
            f = lambda m, a: a.select(m.col("t").cast(m.Datetime("ns"), strict=False))
            assert_frame_equal(f(tb, tb.from_polars(a)).to_polars(), f(pl, a))
            self.assertRaises(tb.UnsupportedError, lambda: tb.from_polars(a).select(tb.col("t").cast(tb.Datetime("ns"))))

    def test_mixed(self):
        day, at = dt.date(2023, 1, 1), D(2023, 1, 1, 0, 0, 0, 1)
        for u in self.SEC:
            for v in self.SEC:
                x, y = u, v + "2"
                self.check(lambda m, a: a.select(
                    (m.col(x) == m.col(y)).alias("eq"), (m.col(x) != m.col(y)).alias("ne"), (m.col(x) < m.col(y)).alias("lt"),
                    (m.col(x) >= m.col(y)).alias("ge"), m.col(x).fill_null(m.col(y)).alias("f"), m.coalesce(x, y).alias("c"),
                    m.when(m.col("i") > 4).then(m.col(x)).otherwise(m.col(y)).alias("w")))
            self.check(lambda m, a: a.select(
                (m.col(u) == at).alias("a"), (m.col(u) > at).alias("b"), (m.col(u) <= day).alias("c"), m.col(u).fill_null(at).alias("d"),
                m.col(u).fill_null(day).alias("e"), m.col(u).clip(day, at).alias("f"), m.col(u).is_between(day, at).alias("g")))
            self.check(lambda m, a: a.select(m.col(u).is_in([at, D(1970, 1, 1), D(2000, 2, 29, 0, 0, 0, 123456), D(1, 1, 1)])))

    def test_verbs(self):
        for u in self.SEC:
            for desc in (False, True):
                self.check(lambda m, a: a.sort(u, descending=desc, maintain_order=True))
            self.check(lambda m, a: a.group_by(u, maintain_order=True).agg(m.col("i").sum()))
            self.check(lambda m, a: a.group_by("k", maintain_order=True).agg(
                m.col(u).min(), m.col(u).max().alias("x"), m.col(u).first().alias("f"), m.col(u).last().alias("l"), m.col(u).n_unique().alias("n"),
                m.col(u).count().alias("c")))
            self.check(lambda m, a: a.select(m.col(u).min(), x=m.col(u).max(), n=m.col(u).null_count()))
            self.check(lambda m, a: a.unique(u, maintain_order=True, keep="first"))
            for how in ("inner", "left", "semi", "anti"):
                self.check(lambda m, a, b: a.join(b, on=u, how=how, maintain_order="left") if m is pl else a.join(b, on=u, how=how), two=True)
            self.check(lambda m, a, b: m.concat([a, b]), two=True)
        a = tb.from_polars(self.frame())
        self.assertRaises(tb.TabuleanError, lambda: a.join(a, left_on="ms", right_on="us"))
        self.assertRaises(tb.TabuleanError, lambda: tb.concat([a.select("ms"), a.select(ms="us")]))

    def test_python_values(self):
        at = [D(1969, 12, 31, 23, 59, 59, 999999), None, D(2020, 1, 1, 1, 1, 1, 123456)]
        for u in self.SEC:
            want = pl.DataFrame({"t": at}, schema={"t": pl.Datetime(u)})
            got = tb.DataFrame({"t": at}, schema={"t": tb.Datetime(u)})
            self.assertEqual(got.schema, {"t": tb.Datetime(u)})
            assert_frame_equal(got.to_polars(), want)
            self.assertEqual(got.to_dict(), want.to_dict(as_series=False))
            self.assertEqual(self.frame()[u].to_list(), tb.from_polars(self.frame()).to_dict()[u])
        for x in (D(1600, 1, 1), D(2300, 1, 1)):
            with self.assertRaisesRegex(ValueError, "does not fit in Datetime"):
                tb.DataFrame({"t": [x]}, schema={"t": tb.Datetime("ns")})

    def test_files(self):
        import pyarrow as pa
        import pyarrow.parquet as pq
        a = self.frame()
        with tempfile.TemporaryDirectory() as d:
            for k, write in enumerate((a.write_parquet, lambda p: pq.write_table(a.to_arrow(), p), tb.from_polars(a).write_parquet)):
                p = os.path.join(d, f"{k}.parquet")
                write(p)
                self.assertEqual([tb.read_parquet(p).schema[u] for u in self.SEC], [tb.Datetime(u) for u in self.SEC])
                assert_frame_equal(tb.read_parquet(p).to_polars(), a)
                assert_frame_equal(pl.read_parquet(p), a)
                t = pq.read_table(p)
                for u in self.SEC:
                    # the type says the unit and that there is no time zone
                    self.assertEqual(t[u].type, pa.timestamp(u))
                    self.assertEqual(t[u].cast(pa.int64()).to_pylist(), a[u].to_physical().to_list())


class Times(unittest.TestCase):
    """`Time`, with nanoseconds in memory."""
    DAY = 86400 * 10 ** 9

    def frame(self, rows=None):
        ns = [0, self.DAY - 1, None, 34200000000000, 1, 45296123456789, 34200000000000, None]
        at = [D(1969, 12, 31, 23, 59, 59, 999999), D(2024, 2, 29, 1, 2, 3, 456789), None, D(1900, 1, 1), D(2262, 1, 1), D(2000, 2, 29), D(1970, 1, 1), D(1677, 12, 31, 5)]
        t = pl.Series(ns, dtype=pl.Int64).cast(pl.Time)
        return pl.DataFrame({"k": list("abcabcab"), "i": list(range(8)), "t": t, "u": t.reverse(), "d": pl.Series(at).dt.date(),
                             **{x: pl.Series(at).cast(pl.Datetime(x)) for x in ("ms", "us", "ns")}})[:rows]

    def check(self, f, two=False):
        for rows in (None, 0):
            with self.subTest(rows=rows):
                a = self.frame(rows)
                want = narrow(f(pl, a, *[a[2:7]] * two))
                got = f(tb, tb.from_polars(a), *[tb.from_polars(a[2:7])] * two).to_polars()
                assert_frame_equal(got, want)

    def test_parts_and_casts(self):
        parts = ("hour", "minute", "second", "millisecond", "microsecond", "nanosecond")
        self.check(lambda m, a: a.select([getattr(m.col("t").dt, p)().alias(p) for p in parts]))
        self.check(lambda m, a: a.select([m.col(u).dt.time().alias(u) for u in ("ms", "us", "ns")]))
        self.check(lambda m, a: a.select([m.col(u).cast(m.Time) for u in ("ms", "us", "ns")]))
        self.check(lambda m, a: a.select([m.col("d").dt.combine(m.col("t"), u).alias(u) for u in ("ms", "us", "ns")]))
        self.check(lambda m, a: a.select(m.col("d").dt.combine(m.col("t")), x=m.col("d").dt.combine(dt.time(1, 2, 3, 4567))))
        self.check(lambda m, a: a.select(m.col("t").cast(m.Int64), x=m.col("t").cast(m.Int64).cast(m.Time, strict=False)))
        self.check(lambda m, a: a.select(((m.col("i") - 1) * 43200000000000).cast(m.Time, strict=False)))

    def test_operations(self):
        at = dt.time(9, 30)
        self.check(lambda m, a: a.select(
            (m.col("t") == m.col("u")).alias("a"), (m.col("t") < m.col("u")).alias("b"), (m.col("t") >= at).alias("c"), (m.col("t") != at).alias("d"),
            m.col("t").fill_null(m.col("u")).alias("e"), m.col("t").fill_null(at).alias("f"), m.col("t").is_in([at, dt.time(0)]).alias("g"),
            m.col("t").is_between(dt.time(1), at).alias("h"), m.col("t").clip(dt.time(1), at).alias("j"), m.coalesce("t", "u").alias("l"),
            m.when(m.col("i") > 3).then(m.col("t")).otherwise(m.col("u")).alias("n"), m.lit(at).alias("o")))
        self.check(lambda m, a: a.filter(m.col("t") > dt.time(1)))

    def test_verbs(self):
        for desc in (False, True):
            self.check(lambda m, a: a.sort("t", descending=desc, maintain_order=True))
        self.check(lambda m, a: a.group_by("t", maintain_order=True).agg(m.col("i").sum()))
        self.check(lambda m, a: a.group_by("k", maintain_order=True).agg(
            m.col("t").min(), m.col("t").max().alias("x"), m.col("t").first().alias("f"), m.col("t").last().alias("l"), m.col("t").n_unique().alias("n")))
        self.check(lambda m, a: a.select(m.col("t").min(), x=m.col("t").max(), n=m.col("t").null_count()))
        self.check(lambda m, a: a.unique("t", maintain_order=True, keep="first"))
        for how in ("inner", "left", "semi", "anti"):
            self.check(lambda m, a, b: a.join(b, on="t", how=how, maintain_order="left") if m is pl else a.join(b, on="t", how=how), two=True)
        self.check(lambda m, a, b: m.concat([a, b]), two=True)

    def test_files(self):
        a = self.frame().select("i", "t", "u")
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "t.parquet")
            a.write_parquet(p)
            assert_frame_equal(tb.read_parquet(p).to_polars(), a)
            tb.from_polars(a).write_parquet(p)
            assert_frame_equal(pl.read_parquet(p), a)

    def test_files_of_pyarrow(self):
        import pyarrow as pa
        import pyarrow.parquet as pq
        at = [1, None, 86399999999, 34200000000, 0]
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "t.parquet")
            for kw in ({}, {"use_dictionary": False}, {"data_page_version": "2.0"}, {"row_group_size": 2}):
                # microseconds, as pandas writes them
                pq.write_table(pa.table({"t": pa.array(at, pa.time64("us"))}), p, **kw)
                want = pl.DataFrame({"t": pl.Series([None if x is None else x * 1000 for x in at], dtype=pl.Int64).cast(pl.Time)})
                assert_frame_equal(tb.read_parquet(p).to_polars(), want)
                assert_frame_equal(tb.read_parquet(p).filter(tb.col("t") >= dt.time(9, 30)).to_polars(), want.filter(pl.col("t") >= dt.time(9, 30)))
            pq.write_table(pa.table({"t": pa.array([1], pa.time32("ms"))}), p)
            self.assertRaisesRegex(tb.TabuleanError, "TIME", tb.read_parquet, p)


class Decimals(unittest.TestCase):
    """Decimals with up to 38 digits: 8 bytes for each value up to 18, 16 above that."""

    # the files are read with up to 18 digits
    FILES = [(1, 0), (4, 4), (9, 2), (10, 2), (18, 0), (18, 6), (18, 18)]
    TYPES = FILES + [(19, 0), (20, 5), (38, 0), (38, 10), (38, 38)]

    def frame(self, p, s, rows=None):
        top = 10 ** p - 1
        units = [top, -top, None, 0, 1, -1, 1, None, top // 3, 0]
        a = pl.Series([None if x is None else Dec(x).scaleb(-s, WIDE) for x in units], dtype=pl.Decimal(p, s))
        return pl.DataFrame({"k": list("abcabcabca"), "i": list(range(10)), "a": a, "b": a.reverse()})[:rows]

    def check(self, f, two=False):
        for p, s in self.TYPES:
            for rows in (None, 0):
                with self.subTest(p=p, s=s, rows=rows):
                    a, one = self.frame(p, s, rows), Dec(1).scaleb(-s)
                    want = narrow(f(pl, one, a, *[a[2:7]] * two))
                    got = f(tb, one, tb.from_polars(a), *[tb.from_polars(a[2:7])] * two).to_polars()
                    assert_frame_equal(got, want)

    def test_operations(self):
        self.check(lambda m, one, t: t.select(
            (m.col("a") == m.col("b")).alias("a"), (m.col("a") < m.col("b")).alias("b"), (m.col("a") >= one).alias("c"), (m.col("a") != one).alias("d"),
            m.col("a").fill_null(m.col("b")).alias("e"), m.col("a").is_in([one, -one]).alias("g"),
            m.col("a").is_between(-one, one).alias("h"), m.col("a").clip(-one, one).alias("j"), m.coalesce("a", "b").alias("l"),
            m.when(m.col("i") > 3).then(m.col("a")).otherwise(m.col("b")).alias("n")))
        self.check(lambda m, one, t: t.filter(m.col("a") > one))
        # here the column keeps its type; polars goes to 38 digits
        self.check(lambda m, one, t: t.select(m.col("a").fill_null(one)) if m is tb else t.select(m.col("a").fill_null(one).cast(t.schema["a"])))

    def test_verbs(self):
        for desc in (False, True):
            self.check(lambda m, one, t: t.sort("a", descending=desc, maintain_order=True))
        self.check(lambda m, one, t: t.group_by("a", maintain_order=True).agg(m.col("i").sum()))
        self.check(lambda m, one, t: t.group_by("k", maintain_order=True).agg(
            m.col("a").min(), m.col("a").max().alias("x"), m.col("a").first().alias("f"), m.col("a").last().alias("l"), m.col("a").n_unique().alias("n")))
        self.check(lambda m, one, t: t.select(m.col("a").min(), x=m.col("a").max(), n=m.col("a").null_count()))
        self.check(lambda m, one, t: t.unique("a", maintain_order=True, keep="first"))
        for how in ("inner", "left", "semi", "anti"):
            self.check(lambda m, one, t, u: t.join(u, on="a", how=how, maintain_order="left") if m is pl else t.join(u, on="a", how=how), two=True)
        self.check(lambda m, one, t, u: m.concat([t, u]), two=True)

    def test_files(self):
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, "t.parquet")
            for p, s in self.TYPES[len(self.FILES):]:
                # written, but not read yet
                a, one = self.frame(p, s), Dec(1).scaleb(-s)
                tb.from_polars(a).write_parquet(f)
                assert_frame_equal(pl.read_parquet(f), a)
                self.assertRaises(tb.UnsupportedError, tb.read_parquet, f)
                assert_frame_equal(tb.read_parquet(f, columns=["k", "i"]).to_polars(), a.select("k", "i"))
            for p, s in self.FILES:
                a, one = self.frame(p, s), Dec(1).scaleb(-s)
                for kw in ({}, {"compression": "uncompressed"}, {"row_group_size": 2}, {"data_page_size": 8}):
                    a.write_parquet(f, **kw)
                    assert_frame_equal(tb.read_parquet(f).to_polars(), a)
                    for op in ("__lt__", "__eq__", "__gt__"):
                        assert_frame_equal(tb.scan_parquet(f).filter(getattr(tb.col("a"), op)(one)).collect().to_polars(), a.filter(getattr(pl.col("a"), op)(one)))
                tb.from_polars(a).write_parquet(f)
                assert_frame_equal(pl.read_parquet(f), a)
                assert_frame_equal(pl.scan_parquet(f).filter(pl.col("a") > one).collect(), a.filter(pl.col("a") > one))

    def test_files_of_pyarrow(self):
        import pyarrow as pa
        import pyarrow.parquet as pq
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, "t.parquet")
            for p, s in self.FILES:
                a, one = self.frame(p, s), Dec(1).scaleb(-s)
                t = pa.table({"a": pa.array(a["a"].to_list(), pa.decimal128(p, s))})
                for kw in ({}, {"use_dictionary": False}, {"data_page_version": "2.0"}, {"row_group_size": 2}, {"store_decimal_as_integer": True},
                           {"use_dictionary": False, "column_encoding": {"a": "BYTE_STREAM_SPLIT"}}):
                    pq.write_table(t, f, **kw)
                    assert_frame_equal(tb.read_parquet(f).to_polars(), a.select("a"))
                    assert_frame_equal(tb.scan_parquet(f).filter(tb.col("a") > one).collect().to_polars(), a.select("a").filter(pl.col("a") > one))
                tb.from_polars(a).write_parquet(f)
                self.assertEqual(pq.read_table(f)["a"].to_pylist(), a["a"].to_list())


class DecimalArithmetic(unittest.TestCase):
    """`+`, `-`, `*`, `sum` and `cast` of decimals give what polars gives, errors included."""

    PAIRS = [((10, 2), (10, 2)), ((10, 2), (18, 5)), ((4, 4), (9, 0)), ((18, 6), (20, 5)), ((19, 0), (38, 10)), ((38, 0), (38, 0)),
             ((38, 38), (1, 0)), ((30, 4), (12, 3))]

    def column(self, p, s, units):
        return pl.Series([None if x is None else Dec(x).scaleb(-s, WIDE) for x in units], dtype=pl.Decimal(p, s))

    def frame(self, x, y):
        (p, s), (q, r) = x, y
        top, low = 10 ** p - 1, 10 ** q - 1
        a = [top, -top, None, 0, 1, -1, 5, 15, -25, top // 3, 10 ** (p // 2)]
        b = [0, low, 1, None, -low, 3, 5, -5, 5, -1, low // 7]
        return pl.DataFrame({"a": self.column(p, s, a), "b": self.column(q, r, b), "i": [None, 7, -3, 2, 0, 1, 10 ** 12, -1, 4, 9, 2],
                             "f": [1.5, None, -0.25, 2.0, float("nan"), 1e10, 0.125, -7.0, 3.0, 0.0, 1e-3], "k": list("abcabcabcab")})

    def same(self, f, x, y):
        a = self.frame(x, y)
        try:
            want = narrow(f(pl, a))
        except (pl.exceptions.ComputeError, pl.exceptions.InvalidOperationError) as e:
            error = tb.ComputeError if isinstance(e, pl.exceptions.ComputeError) else tb.InvalidOperationError
            self.assertRaises(error, lambda: f(tb, tb.from_polars(a)).to_polars())
            return
        assert_frame_equal(f(tb, tb.from_polars(a)).to_polars(), want)

    def check(self, f, below=39):
        for x, y in self.PAIRS:
            if max(x[0], y[0]) >= below:
                continue
            with self.subTest(a=x, b=y):
                self.same(f, x, y)

    def test_arithmetic(self):
        for e in (lambda m: m.col("a") + m.col("b"), lambda m: m.col("a") - m.col("b"), lambda m: m.col("b") - m.col("a"),
                  lambda m: m.col("a") * m.col("b"), lambda m: m.col("b") * m.col("b"), lambda m: m.col("a") * 2, lambda m: 3 - m.col("b"),
                  lambda m: m.col("a") + m.col("i"), lambda m: m.col("i") * m.col("b"), lambda m: m.col("a") * Dec("0.5"),
                  lambda m: m.col("b") + Dec("1.25"), lambda m: -m.col("a"), lambda m: m.col("b").abs(), lambda m: m.col("a") + 1.5,
                  lambda m: m.col("f") * m.col("b"), lambda m: (m.col("a") - m.col("b")) * m.col("b") + m.col("a")):
            self.check(lambda m, t: t.select(x=e(m)))

    def test_comparisons(self):
        for op in ("__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__"):
            self.check(lambda m, t: t.select(x=getattr(m.col("a"), op)(m.col("b")), y=getattr(m.col("b"), op)(m.col("i")),
                                             z=getattr(m.col("a"), op)(Dec("0.05")), w=getattr(m.col("b"), op)(m.col("f"))))
        self.check(lambda m, t: t.filter(m.col("a") > m.col("b")))
        self.check(lambda m, t: t.select(x=m.col("b").is_in([Dec(5), -5])) if m is tb else
                   t.select(x=m.col("b").is_in(pl.Series([Dec(5), Dec(-5)], dtype=t.schema["b"]).implode())))

    def test_aggregations(self):
        self.check(lambda m, t: t.select(s=m.col("a").sum(), u=m.col("b").sum(), n=m.col("b").mean(), d=m.col("b").median(),
                                         x=m.col("b").max(), y=m.col("a").min(), c=m.col("b").n_unique()))
        self.check(lambda m, t: t.select(s=(m.col("a") * 2).sum()))
        # polars 2.2.0 does not check the sums of group_by: with 38 digits they can overflow and give a value that does not fit
        self.check(lambda m, t: t.group_by("k", maintain_order=True).agg(s=m.col("b").sum(), m=m.col("a").mean(), t=(m.col("a") + m.col("b")).sum()), below=38)
        self.check(lambda m, t: t.with_columns(c=m.col("b").cast(m.Decimal(38, 2), strict=False)).group_by("c", maintain_order=True).agg(m.col("i").sum()))
        # a key of 38 digits: group_by, join, unique and sort
        self.check(lambda m, t: t.with_columns(c=m.col("a").cast(m.Decimal(38, 4), strict=False)).group_by("c", maintain_order=True).agg(m.col("i").sum()))

    def test_casts(self):
        targets = [(10, 0), (18, 2), (19, 3), (38, 0), (38, 20)]
        for strict in (True, False):
            for p, s in targets:
                self.check(lambda m, t: t.select(x=m.col("a").cast(m.Decimal(p, s), strict=strict), y=m.col("b").cast(m.Decimal(p, s), strict=strict)))
                self.check(lambda m, t: t.select(x=m.col("i").cast(m.Decimal(p, s), strict=strict)))
                self.check(lambda m, t: t.select(x=m.col("f").cast(m.Decimal(p, s), strict=strict)))
            for to in ("Int32", "Int64", "UInt16", "UInt64", "Float64", "Float32"):
                self.check(lambda m, t: t.select(x=m.col("a").cast(getattr(m, to), strict=strict), y=m.col("b").cast(getattr(m, to), strict=strict)))


class Verbs(Case):
    def test_filter(self):
        self.check(lambda m, a, b: a.filter(m.col("i") > 0))
        self.check(lambda m, a, b: a.filter(m.col("i") > 0, m.col("b"), k="b"))
        self.check(lambda m, a, b: a.filter(m.col("b")))

    def test_with_columns(self):
        self.check(lambda m, a, b: a.with_columns(m.col("i") * 2, x=m.col("k").str.len_chars(), y=m.lit("é"), z=1.5))

    def test_select_aggregations(self):
        self.check(lambda m, a, b: a.select(
            m.col("i").sum(), m.len(), m.col("k").max(), (m.col("i").sum() / m.col("i").count()).alias("r"), m.col("f").first().alias("ff"),
            m.col("j").mean(), m.col("d").min(), m.col("i").std().alias("sd"), m.col("i").quantile(0.3).alias("q"), m.col("s").n_unique(),
            m.col("i").median().alias("md"), m.col("i").null_count().alias("nc"), m.col("b").sum(), m.col("t").last(), m.col("i").len().alias("ln")))
        self.check(lambda m, a, b: a.select(m.sum("i"), m.max("j"), m.count("k")))

    def test_sort(self):
        for by in ("k", "i", "f", "b", "t", "s", "d"):
            for desc in (False, True):
                for last in (False, True):
                    self.check(lambda m, a, b: a.sort(by, "j", descending=[desc, False], nulls_last=last))
        self.check(lambda m, a, b: a.sort(m.col("i").abs(), maintain_order=True))

    def test_group_by(self):
        aggs = ("sum", "mean", "min", "max", "count", "first", "last", "n_unique", "median", "std", "null_count", "len")
        self.check(lambda m, a, b: a.group_by("k", maintain_order=True).agg([getattr(m.col("i"), x)().alias(x) for x in aggs]))
        self.check(lambda m, a, b: a.group_by("k", "b", maintain_order=True).agg(m.len(), m.col("i", "j").sum(), r=m.col("f").min() * 2, d=m.col("d").max()))
        self.check(lambda m, a, b: a.group_by("d", maintain_order=True).agg(m.col("i").sum()))
        self.check(lambda m, a, b: a.group_by(m.col("t").dt.year(), up=m.col("k").str.to_uppercase(), maintain_order=True).agg(m.len(), m.col("k").first().alias("x")))
        self.check(lambda m, a, b: a.group_by("k", maintain_order=True).len())
        self.check(lambda m, a, b: a.select("k", "i", "j").group_by("k", maintain_order=True).sum())

    def test_join(self):
        for how in ("inner", "left", "full", "semi", "anti", "right"):
            order = "right_left" if how == "right" else "left_right"
            kw = {} if how in ("semi", "anti") else {"maintain_order": order}
            for on in ("k", ["k", "i"], "d"):
                for ne in (False, True):
                    def f(m, a, b):
                        # polars takes maintain_order in every join; for semi and anti the order is already the one of the left
                        return a.join(b, on=on, how=how, nulls_equal=ne, **kw)
                    self.check(f)
        self.check(lambda m, a, b: a.join(b, on="k", how="full", coalesce=True, maintain_order="left_right"))
        self.check(lambda m, a, b: a.join(b, left_on="i", right_on="w", suffix="_b", maintain_order="left_right"))
        self.check(lambda m, a, b: a.join(b, how="cross"))

    def test_unique(self):
        self.check(lambda m, a, b: a.select("k", "b").unique(maintain_order=True))
        self.check(lambda m, a, b: a.unique("k", keep="first", maintain_order=True))
        self.check(lambda m, a, b: a.unique(["b", "k"], keep="first", maintain_order=True))

    def test_concat(self):
        self.check(lambda m, a, b: m.concat([a, a.filter(m.col("i") > 0), a]))

    def test_drop_nulls(self):
        self.check(lambda m, a, b: a.drop_nulls())
        self.check(lambda m, a, b: a.drop_nulls("i"))
        self.check(lambda m, a, b: a.drop_nulls(["i", "d"]))

    def test_rows_and_names(self):
        self.check(lambda m, a, b: a.head(3))
        self.check(lambda m, a, b: a.head(100))
        self.check(lambda m, a, b: a.tail(2))
        self.check(lambda m, a, b: a.slice(2, 3))
        self.check(lambda m, a, b: a.slice(6))
        self.check(lambda m, a, b: a.drop("i", "s"))
        self.check(lambda m, a, b: a.rename({"i": "j", "j": "i"}))
        self.check(lambda m, a, b: a.rename(str.upper))
        self.check(lambda m, a, b: a.with_row_index())

    def test_pipeline(self):
        # a dataframe used twice, and columns that are read from the file only when something needs them
        def f(m, a, b):
            big = a.with_columns(x=m.col("i") * 10).filter(m.col("x") > -100)
            total = big.group_by("k", maintain_order=True).agg(total=m.col("x").sum())
            return (big.join(total, on="k", how="left", maintain_order="left_right").with_columns(share=m.col("x") / m.col("total"))
                    .sort("share", descending=True, nulls_last=True).select("k", "share", "i").head(4))
        self.check(f)


class SmallIntegers(unittest.TestCase):
    """Integers of 8 and 16 bits and without sign: the same values and the same types as in polars."""
    LIMITS = {"Int8": (-128, 127), "Int16": (-32768, 32767), "UInt8": (0, 255), "UInt16": (0, 65535),
              "UInt32": (0, 2**32 - 1), "UInt64": (0, 2**64 - 1)}
    WIDE = {"Int32": (-2**31, 2**31 - 1), "Int64": (-2**63, 2**63 - 1)}

    def frames(self, a, b):
        """Columns `a` and `b` with the ends of their types, zeros and nulls."""
        every = {**self.LIMITS, **self.WIDE, "Float32": (-1.5, 2.5), "Float64": (-1.5, 1e300)}
        (a0, a1), (b0, b1) = every[a], every[b]
        data = {"k": [1, 2, 1, 2, 1, 1, 2, 3], "a": [a0, a1, a1, 7, 7, 0, None, None], "b": [b1, b1, b0, 2, 3, 1, 4, None]}
        for rows in (None, 0):
            yield [m.DataFrame({n: v[:rows] for n, v in data.items()}, schema={"k": m.Int64, "a": getattr(m, a), "b": getattr(m, b)})
                   for m in (pl, tb)]

    def same(self, a, b, f):
        for p, t in self.frames(a, b):
            with self.subTest(a=a, b=b, rows=p.height):
                want, got = f(pl, p), f(tb, t).to_polars()
                # counts are Int64
                want = want.with_columns(pl.col(n).cast(pl.Int64) for n in want.columns if n in ("count", "nulls", "unique", "len"))
                assert_frame_equal(got, want, rel_tol=1e-12, abs_tol=0)

    def test_unsigned_64_with_signed(self):
        # no type of the engine holds both: polars gives Int128, or wraps the values into Int64
        for b in ("Int8", "Int16", "Int32", "Int64"):
            _, t = next(self.frames("UInt64", b))
            for f in (lambda a, b: a + b, lambda a, b: a < b, lambda a, b: a == b, lambda a, b: a.fill_null(b), lambda a, b: tb.when(b > 1).then(a).otherwise(b)):
                self.assertRaises(tb.TabuleanError, t.select, f(tb.col("a"), tb.col("b")))
        for n in (-1, 2**64):
            self.assertRaises(tb.TabuleanError, t.select, tb.col("a") + n)

    def test_two_columns(self):
        types = [*self.LIMITS, *self.WIDE]
        for a in types:
            for b in types:
                if "UInt64" in (a, b) and not (a + b).count("UInt") == 2:
                    continue
                if a in self.LIMITS or b in self.LIMITS:
                    self.same(a, b, lambda m, d: d.select(
                        (m.col("a") + m.col("b")).alias("add"), (m.col("a") - m.col("b")).alias("sub"), (m.col("a") * m.col("b")).alias("mul"),
                        (m.col("a") / m.col("b")).alias("div"), (m.col("a") < m.col("b")).alias("lt"), (m.col("a") == m.col("b")).alias("eq"),
                        (m.col("a") >= m.col("b")).alias("ge"), m.col("a").fill_null(m.col("b")).alias("fill"),
                        m.when(m.col("b") > 1).then(m.col("a")).otherwise(m.col("b")).alias("when")))
            for b in ("Float32", "Float64"):
                if a in self.LIMITS:
                    self.same(a, b, lambda m, d: d.select((m.col("a") < m.col("b")).alias("lt"), m.col("a").fill_null(m.col("b")).alias("fill")))

    def test_literals(self):
        for a, (lo, hi) in self.LIMITS.items():
            for n in (0, 1, -1, lo, hi, lo - 1, hi + 1, 200, 300, -300, 40000, 65535, 70000, -70000, 3 * 10**9, 2**40):
                if a == "UInt64" and not 0 <= n <= hi:
                    continue
                self.same(a, "Int64", lambda m, d: d.select(
                    (m.col("a") + n).alias("add"), (n - m.col("a")).alias("sub"), (m.col("a") == n).alias("eq"), (m.col("a") < n).alias("lt"),
                    m.col("a").fill_null(n).alias("fill")))
            self.same(a, "Int64", lambda m, d: d.select(
                (m.col("a") * 1.5).alias("f"), m.col("a").is_in([7, lo]).alias("in"), m.col("a").is_between(1, hi).alias("between"),
                m.col("a").clip(1, 100).alias("clip")))

    def test_division(self):
        # the remainder of the smallest value by a negative one is left out: polars overflows there
        for a, (lo, hi) in self.LIMITS.items():
            for n in (1, 2, 7, hi) + ((-3, -7) if lo else ()):
                self.same(a, "Int64", lambda m, d: d.select((m.col("a") // n).alias("q"), (m.col("a") % n).alias("r")))

    def test_one_column(self):
        for a, (lo, _) in self.LIMITS.items():
            self.same(a, "Int64", lambda m, d: d.select(
                m.col("a").sign().alias("sign"), m.col("a").floor().alias("floor"), m.col("a").ceil().alias("ceil"), m.col("a").round(1).alias("round"),
                m.col("a").is_null().alias("null"), m.col("a").cast(m.String).alias("text"), m.col("a").cast(m.Boolean).alias("bool"),
                m.col("a").cast(m.Float64).alias("f")))
            if lo:
                self.same(a, "Int64", lambda m, d: d.filter(m.col("a") != lo).select((-m.col("a")).alias("neg"), m.col("a").abs().alias("abs")))
            else:
                self.assertRaises(tb.TabuleanError, lambda: tb.DataFrame({"a": [1]}, schema={"a": getattr(tb, a)}).select(-tb.col("a")))

    def test_casts(self):
        types = [*self.LIMITS, *self.WIDE, "Float64", "Boolean"]
        for a in self.LIMITS:
            for b in types:
                self.same(a, "Int64", lambda m, d: d.select(m.col("a").cast(getattr(m, b), strict=False)))
                if b != "Boolean":
                    self.same("Int64", b, lambda m, d: d.select(m.col("b").cast(getattr(m, a), strict=False)))
        x = {"a": [200.7, -0.5, -1.0, 255.9, 256.0, nan, inf, None, -128.9, -129.0, 65535.5, 65536.0, 4294967295.5, 4294967296.0,
                   18446744073709549568.0, 18446744073709551616.0, 1e30]}
        for a in self.LIMITS:
            for f in ("Float32", "Float64"):
                want, got = [m.DataFrame(x, schema={"a": getattr(m, f)}).select(m.col("a").cast(getattr(m, a), strict=False)) for m in (pl, tb)]
                assert_frame_equal(got.to_polars(), want)

    def test_aggregations(self):
        def every(m):
            c = m.col("a")
            return [c.sum().alias("sum"), c.mean().alias("mean"), c.min().alias("min"), c.max().alias("max"), c.std().alias("std"),
                    c.median().alias("median"), c.quantile(0.3, "linear").alias("q"), c.count().alias("count"), c.null_count().alias("nulls"),
                    c.n_unique().alias("unique"), c.first().alias("first"), c.last().alias("last")]
        for a in self.LIMITS:
            self.same(a, "Int64", lambda m, d: d.select(*every(m)))
            self.same(a, "Int64", lambda m, d: d.group_by("k", maintain_order=True).agg(*every(m)))
            self.same(a, "Int64", lambda m, d: d.group_by("a", maintain_order=True).agg(m.col("b").sum(), m.len()))
            self.same(a, "Int64", lambda m, d: d.group_by("a", "k", maintain_order=True).agg(m.len()))

    def test_keys(self):
        for a in self.LIMITS:
            for down in (False, True):
                for last in (False, True):
                    self.same(a, "Int64", lambda m, d: d.sort("a", descending=down, nulls_last=last, maintain_order=True))
            self.same(a, "Int64", lambda m, d: d.sort("k", "a", descending=[True, False], maintain_order=True))
            self.same(a, "Int64", lambda m, d: d.unique("a", keep="first", maintain_order=True))
            for how in ("inner", "left", "semi", "anti"):
                self.same(a, "Int64", lambda m, d: d.join(d.select(m.col("a"), m.col("k").alias("z")).unique("a", keep="first", maintain_order=True),
                                                          on="a", how=how, maintain_order="left"))
            self.same(a, "Int64", lambda m, d: m.concat([d, d.filter(m.col("a") > 3), d]))

    def test_parquet(self):
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            path = str(pathlib.Path(folder) / "small.parquet")
            for a in self.LIMITS:
                for p, t in self.frames(a, "Int64"):
                    t.write_parquet(path)
                    assert_frame_equal(pl.read_parquet(path), p)
                    p.write_parquet(path)
                    assert_frame_equal(tb.read_parquet(path).to_polars(), p)
                    assert_frame_equal(tb.scan_parquet(path).filter(tb.col("a") > 5).collect().to_polars(), p.filter(pl.col("a") > 5))

    def test_python_values(self):
        for a, (lo, hi) in self.LIMITS.items():
            t = getattr(tb, a)
            self.assertEqual(tb.DataFrame({"a": [lo, None, hi]}, schema={"a": t}).to_dict(), {"a": [lo, None, hi]})
            for n in (lo - 1, hi + 1):
                self.assertRaises(OverflowError, tb.DataFrame, {"a": [n]}, schema={"a": t})


if __name__ == "__main__":
    unittest.main()
