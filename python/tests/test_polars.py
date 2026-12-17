"""The same code runs on polars and on tabulean, and the results have to be equal.

Run from anywhere: python -I python/tests/test_polars.py"""

import datetime as dt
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
                back = pl.DataFrame(got.to_dict(), schema={n: getattr(pl, t.name) if t.name != "Datetime" else pl.Datetime("us")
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
        self.check(lambda m, a, b: a.select([getattr(m.col("t").dt, p)().alias(p) for p in (*parts, "hour", "minute", "second", "millisecond", "microsecond")]))
        self.check(lambda m, a, b: a.select([m.col("t").dt.truncate(e).alias(e) for e in ("15m", "1h", "1d", "1w", "1mo", "1y")]))
        self.check(lambda m, a, b: a.select([getattr(m.col("d").dt, p)().alias(p) for p in parts]))
        self.check(lambda m, a, b: a.select(m.col("t").dt.date(), x=m.col("d").cast(m.Datetime("us")), y=m.col("t").cast(m.Date)))
        self.check(lambda m, a, b: a.filter(m.col("d") > dt.date(1000, 1, 1), m.col("d") < dt.date(9000, 1, 1)).select(
            [m.col("d").dt.truncate(e).alias(e) for e in ("1d", "1w", "1mo", "1q", "1y")]))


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
