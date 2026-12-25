"""Tables that go to the engine and come back as Arrow buffers, without files.

Run from anywhere: python -I python/tests/test_memory.py"""

import array
import datetime as dt
import decimal
import gc
import os
import pathlib
import random
import sys
import tempfile
import threading
import time
import unittest
import _thread
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

import tabulean as tb
from tabulean import _arrow, _engine, frame as _frame

try:
    import polars as pl
    import pyarrow as pa
except ImportError:
    pl = pa = None
try:
    import pandas as pd
except ImportError:
    pd = None

engine = _engine.engine


def tables():
    """How many tables the engine has."""
    gc.collect()
    return engine.ask("version")["tables"]


def i32(*xs):
    return array.array("i", xs).tobytes()


def put(rows, kind, layout, parts, values, pieces):
    """One column, with the request written by hand. A part is (rows, bit, valid, buffers)."""
    parts = [dict(zip(("rows", "bit", "valid", "buffers"), p)) for p in parts]
    column = {"name": "a", "type": kind, "layout": layout, "parts": parts, "values": values}
    return _frame._put({"rows": rows, "columns": [column], "buffers": [len(b) for b in pieces]}, pieces)


def values(df):
    return df.to_dict()["a"]


class Buffers(unittest.TestCase):
    """The engine does not trust the buffers."""

    def bad(self, message, *args):
        with self.assertRaises(tb.InvalidArgumentError) as e:
            put(*args)
        self.assertIn(message, str(e.exception))
        self.assertIn('"a"', str(e.exception))
        # the conversation goes on
        self.assertEqual(tb.DataFrame({"x": [1]}).head().rows(), [(1,)])

    def test_good(self):
        self.assertEqual(values(put(3, "utf8", "text", [(3, 0, 0, [1])], 2, [b"\5", i32(0, 1, 1, 3), "xé".encode()])), ["x", None, "é"])
        self.assertEqual(values(put(3, "int32", "fixed", [(3, 6, 0, [])], 1, [b"\x40\1", i32(1, 2, 3)])), [1, None, 3])
        self.assertEqual(values(put(3, "bool", "bits", [(1, 7, None, [0]), (2, 0, None, [1])], None, [b"\x80", b"\2"])), [True, False, True])
        # bits after the last row and values under nulls can be anything
        df = put(2, "int32", "fixed", [(2, 0, 0, [])], 1, [b"\xfd", i32(7, -1)])
        self.assertEqual((values(df), df.select(tb.col("a").null_count()).item(), len(df.drop_nulls())), ([7, None], 1, 1))

    def test_fixed(self):
        self.bad("values have the wrong size", 3, "int32", "fixed", [(3, 0, None, [])], 0, [i32(1, 2)])
        self.bad("values have the wrong size", 2, "int32", "fixed", [(2, 0, None, [])], 0, [i32(1, 2, 3)])
        self.bad("values have the wrong size", 2, "int64", "fixed", [(2, 0, None, [])], 0, [i32(1, 2)])
        self.bad("too few", 9, "date", "fixed", [(9, 0, 0, [])], 1, [b"\xff", i32(*range(9))])
        self.bad("too few", 2, "int32", "fixed", [(2, 7, 0, [])], 1, [b"\xff", i32(1, 2)])
        self.bad("first bit", 1, "int32", "fixed", [(1, 8, 0, [])], 1, [b"\xff\xff", i32(1)])
        self.bad("add up", 3, "int32", "fixed", [(2, 0, None, [])], 0, [i32(1, 2)])
        self.bad("too few", 9, "bool", "bits", [(9, 0, None, [0])], None, [b"\xff"])
        self.bad("too few", 1, "bool", "bits", [(1, 0, None, [])], None, [])

    def test_text(self):
        one = [(2, 0, None, [0])]
        for offsets in ((0, 3, 2), (0, 1, 9), (0, 1, 1), (0, -1, 2), (0, 2), (0, 1, 2, 2), (1, 2, 4)):
            self.bad("offsets", 2, "utf8", "text", one, 1, [i32(*offsets), b"ab"])
        self.bad("split a character", 2, "utf8", "text", one, 1, [i32(0, 1, 2), "é".encode()])
        for data in (b"\xff\xff", b"\xc3a", b"a\xc3", b"\xed\xa0\x80", b"\xf5\x80\x80\x80"):
            self.bad("UTF-8", 1, "utf8", "text", [(1, 0, None, [0])], 1, [i32(0, len(data)), data])
        wide = array.array("q", [0, 1 << 32, 2]).tobytes()
        self.bad("offsets", 2, "utf8", "large_text", one, 1, [wide, b"ab"])
        self.bad("offsets", 2, "utf8", "large_text", one, 1, [array.array("q", [0, -1, 2]).tobytes(), b"ab"])
        two = [(1, 0, None, [0]), (1, 0, None, [1])]
        self.bad("offsets", 2, "utf8", "text", two, 2, [i32(0, 2), i32(5, 6), b"ab"])
        # "é" in two parts: each one is wrong, although the text of both is right
        self.bad("split a character", 2, "utf8", "text", two, 2, [i32(0, 1), i32(0, 1), "é".encode()])

    def test_views(self):
        part, long = [(1, 0, None, [0, 1])], b"twenty characters ok"
        self.assertEqual(values(put(1, "utf8", "view", part, None, [i32(20, 0, 0, 0), long])), [long.decode()])
        self.assertEqual(values(put(1, "utf8", "view", part, None, [i32(3) + b"abc".ljust(12, b"\xff"), b""])), ["abc"])
        for view in ((20, 0, 1, 0), (20, 0, 0, 1), (21, 0, 0, 0), (-1, 0, 0, 0), (20, 0, -1, 0), (20, 0, 0, -1)):
            self.bad("view goes past", 1, "utf8", "view", part, None, [i32(*view), long])
        self.bad("views have the wrong size", 1, "utf8", "view", part, None, [i32(1, 0, 0), long])
        self.bad("UTF-8", 1, "utf8", "view", part, None, [i32(1) + b"\xff" + bytes(11), b""])
        # a null view is not read
        self.assertEqual(values(put(1, "utf8", "view", [(1, 0, 2, [0, 1])], None, [i32(99, 9, 9, 9), b"", b"\0"])), [None])

    def test_request(self):
        for args in ((1, "int32", "text", [(1, 0, None, [0])], 0, [i32(0, 0)]), (1, "utf8", "fixed", [(1, 0, None, [])], 0, [i32(0)]),
                     (1, "int32", "bits", [(1, 0, None, [0])], 0, [i32(0)]), (1, "utf8", "other", [(1, 0, None, [])], 0, [i32(0)])):
            self.bad("layout", *args)
        self.assertRaises(tb.EngineError, put, 1, "int32", "fixed", [(1, 0, None, [])], 5, [i32(1)])
        self.assertRaises(tb.UnsupportedError, put, 1, "other", "fixed", [(1, 0, None, [])], 0, [i32(1)])

    def test_noise(self):
        # changed bytes and numbers: an error or a table that can be read, and never a dead engine
        rnd, good, home = random.Random(7), 0, engine._home
        for _ in range(600):
            kind, layout = rnd.choice([("int32", "fixed"), ("bool", "bits"), ("utf8", "text"), ("utf8", "large_text"), ("utf8", "view")])
            n = rnd.randrange(1, 6)
            words = [rnd.choice("aé") * rnd.randrange(16) for _ in range(n)]
            data, at = "".join(words).encode(), [0]
            for w in words:
                at.append(at[-1] + len(w.encode()))
            own = {"fixed": [], "bits": [1], "text": [1], "large_text": [1], "view": [1, 2]}[layout]
            if layout == "view":
                body = b"".join(i32(b - a) + (data[a:b].ljust(12, b"\0") if b - a <= 12 else i32(0, 0, a)) for a, b in zip(at, at[1:]))
            else:
                body = {"fixed": b"", "bits": b"\xaa", "text": i32(*at), "large_text": array.array("q", at).tobytes()}[layout]
            pieces = [bytearray(b"\x55\x55"), bytearray(body), bytearray(i32(*range(n)) if layout == "fixed" else data)]
            for _ in range(rnd.randrange(3)):
                p = rnd.choice(pieces)
                if p:
                    p[rnd.randrange(len(p))] = rnd.randrange(256)
                if rnd.random() < 0.2:
                    del p[rnd.randrange(len(p) + 1):]
            part = [n, rnd.randrange(10) if rnd.random() < 0.1 else rnd.randrange(8), rnd.choice([0, None]), own]
            try:
                df = put(n + (rnd.random() < 0.03), kind, layout, [part], 2, pieces)
            except tb.InvalidArgumentError:
                continue
            good += 1
            self.assertEqual(len(values(df)), n)
        self.assertGreater(good, 100)
        self.assertIs(engine._home, home)


@unittest.skipUnless(pl, "needs polars and pyarrow")
class Exchange(unittest.TestCase):
    N = 3000

    @classmethod
    def setUpClass(cls):
        rnd, n = random.Random(3), cls.N
        words = ["", "a", "ação", "x" * 12, "y" * 13, "日本語 e um texto longo", "\n\r\x1a\0", "z" * 300]
        day = dt.datetime(2020, 1, 1)
        data = {
            "b": (pa.bool_(), lambda: rnd.random() < 0.5), "i": (pa.int32(), lambda: rnd.randrange(-9, 9)),
            "l": (pa.int64(), lambda: rnd.randrange(-1 << 62, 1 << 62)), "f": (pa.float32(), lambda: rnd.randrange(99) / 4),
            "g": (pa.float64(), rnd.random), "s": (pa.string(), lambda: rnd.choice(words)), "u": (pa.large_string(), lambda: rnd.choice(words)),
            "v": (pa.string_view(), lambda: rnd.choice(words)), "d": (pa.date32(), lambda: dt.date(1960, 1, 1) + dt.timedelta(rnd.randrange(40000))),
            "t": (pa.timestamp("us"), lambda: day + dt.timedelta(microseconds=rnd.randrange(1 << 50))),
            "tm": (pa.timestamp("ms"), lambda: rnd.randrange(1 << 45)), "tn": (pa.timestamp("ns"), lambda: rnd.randrange(1 << 62)),
            "h": (pa.time64("ns"), lambda: rnd.randrange(86400 * 10 ** 9))}
        cols = {}
        for k, (t, f) in data.items():
            cols[k] = pa.array([f() for _ in range(n)], t)
            cols[k + "0"] = pa.array([None if rnd.random() < 0.3 else f() for _ in range(n)], t)
        cols["none"] = pa.array([None] * n, pa.string())
        cls.table = pa.table(cols)

    @staticmethod
    def nanos(table):
        """The columns in nanoseconds as integers: pyarrow without pandas refuses to make a `datetime` that loses some."""
        return {f.name: table[f.name].cast(pa.int64()).to_pylist() for f in table.schema if getattr(f.type, "unit", None) == "ns"}

    @staticmethod
    def python(table):
        """The columns as Python values, with the nanoseconds cut to microseconds as `to_dict` does."""
        cols = [c.cast(pa.time64("us") if pa.types.is_time64(c.type) else pa.timestamp("us"), safe=False) if getattr(c.type, "unit", None) == "ns" else c for c in table.columns]
        return dict(zip(table.column_names, (c.to_pylist() for c in cols)))

    def same(self, df, table):
        want, exact = self.python(table), self.nanos(table)
        self.assertEqual(df.to_dict(), want)
        got = df.to_arrow()
        got.validate(full=True)
        self.assertEqual((self.python(got), self.nanos(got)), (want, exact))
        self.assertEqual(df.to_polars().to_dict(as_series=False), want)
        self.assertEqual(self.nanos(df.to_polars().to_arrow()), exact)
        self.assertEqual(len(df), table.num_rows)

    def test_slices(self):
        for start, n in ((0, self.N), (1, 2000), (7, 64), (8, 65), (63, 1), (64, 7), (1001, 999), (5, 0), (0, 0)):
            t = self.table.slice(start, n)
            self.same(tb.from_arrow(t), t)
            self.same(tb.from_polars(pl.from_arrow(self.table).slice(start, n)), t)

    def test_blocks(self):
        rnd, t = random.Random(5), self.table
        for sizes in ([1] * 20, [8, 8, 8], [3, 0, 64, 65, 1, 700], [1000, 1000, 1000], [0, 0], []):
            parts = [t.slice(rnd.randrange(self.N - k + 1), k) for k in sizes]
            both = pa.concat_tables(parts) if parts else t.slice(0, 0)
            self.same(tb.from_arrow(both), both)
            if parts:
                df = pl.concat([pl.from_arrow(p) for p in parts], rechunk=False)
                self.same(tb.from_polars(df), both)

    def test_struct_offset(self):
        # here the offset is in the table itself, and not in the columns
        batch = self.table.select(["b0", "i0", "s0", "v0"]).combine_chunks().to_batches()[0]
        cut = batch.to_struct_array().slice(13, 100)

        class Table:
            def __arrow_c_stream__(self, schema=None):
                return pa.RecordBatchReader.from_batches(batch.schema, [pa.RecordBatch.from_struct_array(cut)]).__arrow_c_stream__()
        self.same(tb.from_arrow(Table()), self.table.select(["b0", "i0", "s0", "v0"]).slice(13, 100))

    def test_results(self):
        # what the verbs make from a slice, with its offsets, goes back right
        t = self.table.slice(3, 2500)
        df, want = tb.from_arrow(t), pl.from_arrow(t)
        for f in (lambda m, d: d.filter(m.col("i") > 3), lambda m, d: d.slice(101, 777), lambda m, d: d.tail(9), lambda m, d: d.select("s0", "b0").head(0),
                  lambda m, d: d.sort("l"), lambda m, d: d.group_by("s0", maintain_order=True).agg(m.col("l").max(), m.col("u0").first())):
            self.assertTrue(f(tb, df).to_polars().equals(f(pl, want)))

    def test_many_rows(self):
        n = 300_000
        d = pl.DataFrame({"i": pl.int_range(n, eager=True)}).with_columns(
            s=pl.when(pl.col("i") % 7 > 0).then(pl.lit("value ") + pl.col("i").cast(pl.String)), e=pl.lit("é"), b=pl.col("i") % 3 == 0)
        df = tb.from_polars(d)
        self.assertTrue(df.to_polars().equals(d))
        self.assertTrue(pl.from_arrow(df.to_arrow()).equals(d))
        self.assertTrue(tb.from_arrow(d.to_arrow(compat_level=pl.CompatLevel.oldest())).to_polars().equals(d))
        self.assertTrue(tb.from_polars(d[5:]).filter(tb.col("b")).to_polars().equals(d[5:].filter("b")))

    def test_types(self):
        for s, want in ((pl.Series([200, None], dtype=pl.UInt8), tb.UInt8), (pl.Series([1], dtype=pl.Int16), tb.Int16),
                        (pl.Series(["x", None, "y"], dtype=pl.Categorical), tb.String), (pl.Series(["x"], dtype=pl.Enum(["y", "x"])), tb.String),
                        (pl.Series([None, None]), tb.Int32)):
            df = tb.from_polars(pl.DataFrame({"a": s}))
            self.assertEqual((df.dtypes, values(df)), ([want], s.to_list()))
        one = dt.datetime(2020, 1, 2, 3, 4, 5)
        for a, want in ((pa.array(["x", None, "x"]).dictionary_encode(), tb.String), (pa.array([5, None, 5]).dictionary_encode(), tb.Int64),
                        (pa.array([one], pa.timestamp("s")), tb.Datetime), (pa.array([one, None], pa.timestamp("ns")), tb.Datetime("ns")),
                        (pa.array([one.date()], pa.date64()), tb.Date), (pa.array([one.time(), None], pa.time32("s")), tb.Time),
                        (pa.array([one.time(), None], pa.time64("us")), tb.Time), (pa.array([1], pa.uint16()), tb.UInt16),
                        (pa.array([1, 2**32 - 1], pa.uint32()), tb.UInt32), (pa.array([2**64 - 1, None], pa.uint64()), tb.UInt64)):
            df = tb.from_arrow(pa.table({"a": a}))
            self.assertEqual((df.dtypes, values(df)), ([want], a.to_pylist()))
        # with a time zone, the value is the instant in UTC
        df = tb.from_arrow(pa.table({"a": pa.array([one, None], pa.timestamp("ms")).cast(pa.int64()).cast(pa.timestamp("ms", "UTC"))}))
        self.assertEqual((df.dtypes, values(df)), ([tb.Datetime("ms")], [one, None]))
        self.assertEqual(tb.from_arrow(pa.record_batch({"a": [1]})).rows(), [(1,)])
        self.assertEqual(tb.from_arrow(pl.DataFrame({"a": [1]})).rows(), [(1,)])

    def test_decimals(self):
        D = decimal.Decimal
        for p, s in ((1, 0), (9, 2), (10, 2), (18, 0), (18, 18)):
            top = D(10 ** p - 1).scaleb(-s)
            xs = [top, None, -top, D(0).scaleb(-s), D(1).scaleb(-s), D(-1).scaleb(-s)] * 3
            for a in (pa.array(xs, pa.decimal128(p, s)), pa.chunked_array([xs[:5], xs[5:]], pa.decimal128(p, s)), pa.array([None, *xs], pa.decimal128(p, s))[1:]):
                df = tb.from_arrow(pa.table({"a": a}))
                self.assertEqual((df.dtypes, values(df)), ([tb.Decimal(p, s)], xs))
                self.assertEqual((df.to_arrow().schema.field("a").type, df.to_arrow()["a"].to_pylist()), (pa.decimal128(p, s), xs))

    def test_refused(self):
        for t in (pl.Decimal(19, 2), pl.List(pl.Int64), pl.Struct({"x": pl.Int64})):
            with self.assertRaises(tb.UnsupportedError) as e:
                tb.from_polars(pl.DataFrame({"ok": [1], "wrong": pl.Series([None], dtype=t)}))
            self.assertIn("wrong (", str(e.exception))
            self.assertNotIn("ok", str(e.exception))
        for t in (pa.float16(), pa.decimal128(19, 2), pa.decimal256(5, 2), pa.list_(pa.int64()), pa.binary(4)):
            with self.assertRaises(tb.UnsupportedError) as e:
                tb.from_arrow(pa.table({"ok": [1], "wrong": pa.array([None], t)}))
            self.assertIn("wrong (", str(e.exception))
        self.assertRaises(tb.InvalidArgumentError, tb.from_arrow, pa.table({"a": pa.array([b"\xff"])}))
        self.assertRaises(tb.DuplicateError, tb.from_arrow, pa.table([pa.array([1]), pa.array([2])], names=["a", "a"]))
        self.assertRaises(tb.UnsupportedError, tb.from_arrow, pa.table({}))
        for x in (pa.array([1]), pa.chunked_array([[1]]), [1], "x"):
            self.assertRaises(TypeError, tb.from_arrow, x)
        self.assertRaises(TypeError, tb.from_polars, pl.Series([1]))
        # the engine has the last word on an object of any other library
        class Table:
            def __init__(self, t):
                self.t = t

            def __arrow_c_stream__(self, schema=None):
                return self.t.__arrow_c_stream__()
        self.assertRaises(tb.UnsupportedError, tb.from_arrow, Table(pa.table({"a": pa.array(["x"]).dictionary_encode()})))
        self.assertEqual(tb.from_arrow(Table(pa.table({"a": ["x"]}))).rows(), [("x",)])

    @unittest.skipUnless(pd, "needs pandas")
    def test_pandas(self):
        d = pd.DataFrame({"a": ["x", None], "c": pd.Categorical(["p", "q"]), "n": [1.5, float("nan")]}, index=[5, 6])
        df = tb.from_pandas(d)
        self.assertEqual(df.to_dict(), {"a": ["x", None], "c": ["p", "q"], "n": [1.5, None]})
        self.assertEqual(df.to_pandas()["c"].tolist(), ["p", "q"])


class Life(unittest.TestCase):
    """The tables in the engine live as long as the dataframes that use them."""

    def test_no_files(self):
        with tempfile.TemporaryDirectory() as d:
            old, tempfile.tempdir = tempfile.tempdir, d
            try:
                df = tb.DataFrame({"a": list(range(100)), "s": ["x"] * 100}).filter(tb.col("a") > 50).collect()
                repr(df), df.rows(), len(df)
                if pl:
                    tb.from_polars(df.to_polars()).to_arrow()
                self.assertEqual(os.listdir(d), [])
            finally:
                tempfile.tempdir = old

    def test_dropped(self):
        before = tables()
        df = tb.DataFrame({"a": [1, 2, 3]})
        self.assertEqual(tables(), before + 1)
        big = df.filter(tb.col("a") > 1).collect()
        self.assertEqual(tables(), before + 2)
        plan = df.select("a")
        del df
        self.assertEqual(tables(), before + 2)  # the plan still needs it
        self.assertEqual(plan.rows(), [(1,), (2,), (3,)])
        self.assertEqual(tables(), before + 2)  # the plan became its result, and its input went away
        del plan, big
        self.assertEqual(tables(), before)

    def test_sent_once(self):
        df, sent = tb.DataFrame({"a": list(range(1000))}), []
        real = engine._send

        def send(request, pieces=(), head=None):
            sent.append(sum(map(len, pieces)))
            return real(request, pieces, head)
        engine._send = send
        try:
            for k in range(5):
                self.assertEqual(len(df.filter(tb.col("a") >= k)), 1000 - k)
        finally:
            del engine._send
        self.assertEqual(sum(sent), 0)

    def test_lost(self):
        df = tb.DataFrame({"a": [1]})
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "x.parquet")
            df.write_parquet(path)
            file = tb.read_parquet(path)
            engine._proc.kill()
            engine._proc.wait()
            with self.assertRaises(tb.DataLostError) as e:
                df.rows()
            self.assertIn("create the dataframe again", str(e.exception))
            self.assertEqual(file.rows(), [(1,)])
            self.assertEqual(tb.DataFrame({"a": [2]}).rows(), [(2,)])
            self.assertRaises(tb.DataLostError, df.rows)

    def test_broken_pipe(self):
        # a write that fails while the engine is alive must not wait for it
        df, p = tb.DataFrame({"a": [1]}), engine._proc

        class Pipe:
            def write(self, b):
                raise OSError("no resources")

            def close(self):
                pass
        real, p.stdin = p.stdin, Pipe()
        start = time.time()
        with self.assertRaises(tb.EngineError) as e:
            df.filter(tb.lit(True))
        real.close()
        self.assertIn("no resources", str(e.exception))
        self.assertLess(time.time() - start, 10)
        self.assertEqual(tb.DataFrame({"a": [2]}).rows(), [(2,)])

    def interrupted(self, f):
        t = threading.Timer(0.4, _thread.interrupt_main)
        t.start()
        with self.assertRaises(KeyboardInterrupt):
            f()
            time.sleep(5)
        t.join()

    def test_interrupt(self):
        df = tb.DataFrame({"a": list(range(3000))})
        slow = df.join(df, how="cross").select((tb.col("a") * tb.col("a_right")).sum())
        home = engine._home
        started = time.time()
        self.interrupted(lambda: [slow.select(tb.all()).rows() for _ in range(1000)])
        self.assertLess(time.time() - started, 4)
        # the tables are still there
        self.assertEqual(df.select(tb.col("a").max()).item(), 2999)
        self.assertIs(engine._home, home)

    def test_interrupt_with_nothing_to_lose(self):
        engine.close()
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "x.parquet")
            tb.DataFrame({"a": list(range(20000))}).write_parquet(path)
            gc.collect()
            df = tb.read_parquet(path)
            slow = df.join(df, how="cross").select((tb.col("a") * tb.col("a_right")).sum())
            self.interrupted(lambda: slow.rows())
            self.assertEqual(len(df.filter(tb.col("a") < 5)), 5)

    def test_interrupt_while_starting(self):
        """An interrupt inside `Thread.start()`, before or after the thread exists: the next request waits for its turn."""
        start = threading.Thread.start
        for exists in (False, True):
            with self.subTest(exists=exists):
                e = _engine.Engine()  # without a process: `work` answers
                running, most, errors = [], [], []

                def work(request, *_):
                    running.append(request)
                    most.append(len(running))
                    time.sleep(0.3)
                    running.remove(request)
                    return ({"ok": True, "is": request["command"]}, None, [])

                def interrupted(thread):
                    if exists:
                        start(thread)
                    raise KeyboardInterrupt

                def ask(name):
                    got.append(e.ask(name)["is"])

                e._work, got = work, []
                with mock.patch.object(threading, "excepthook", lambda a: errors.append(a.exc_value)):
                    with mock.patch.object(threading.Thread, "start", interrupted), self.assertRaises(KeyboardInterrupt):
                        e.ask("first")
                    # in threads, because a lost answer would block this one forever
                    ts = [threading.Thread(target=ask, args=(name,), daemon=True) for name in ("second", "third")]
                    for t in ts:
                        t.start()
                    for t in ts:
                        t.join(5)
                self.assertEqual(sorted(got), ["second", "third"])
                self.assertEqual(max(most), 1)
                self.assertEqual(errors, [])

    def test_interrupt_while_dropping(self):
        """An interrupt at any point of `drop` leaves the lock free."""
        e, hits, end = _engine.Engine(), 0, time.time() + 2
        while time.time() < end:
            t = threading.Timer(0.001, _thread.interrupt_main)
            try:
                t.start()
                while True:
                    e.drop(1)
            except KeyboardInterrupt:
                hits += 1
            t.join()
            self.assertFalse(e._lock.locked(), f"after {hits} interrupts")
        self.assertGreater(hits, 0)

    def test_interrupt_while_waiting(self):
        """A request interrupted before its turn never runs."""
        e, go, ran = _engine.Engine(), threading.Event(), []

        def work(request, *_):
            ran.append(request["command"])
            go.wait(10)
            return ({"ok": True}, None, [])

        e._work = work
        first = threading.Thread(target=e.ask, args=("first",), daemon=True)
        first.start()
        while not ran:
            time.sleep(0.01)
        self.interrupted(lambda: e.ask("second"))
        go.set()
        first.join(5)
        e.ask("third")
        self.assertEqual(ran, ["first", "third"])

    @unittest.skipUnless(hasattr(os, "fork"), "needs fork")
    def test_fork(self):
        df = tb.DataFrame({"a": [1]})
        pid = os.fork()
        if pid == 0:
            code = 1
            try:
                try:
                    df.rows()
                except tb.DataLostError as e:
                    code = 0 if "fork" in str(e) and tb.DataFrame({"a": [2]}).rows() == [(2,)] else 2
            finally:
                os._exit(code)
        self.assertEqual(os.waitpid(pid, 0)[1], 0)
        self.assertEqual(df.rows(), [(1,)])

    def test_threads(self):
        wrong = []

        def work(k):
            for _ in range(20):
                df = tb.DataFrame({"a": list(range(k * 50))})
                if df.filter(tb.col("a") >= 10).collect().to_dict()["a"] != list(range(10, k * 50)):
                    wrong.append(k)
        ts = [threading.Thread(target=work, args=(k,)) for k in range(1, 9)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        self.assertEqual(wrong, [])


class Stream(unittest.TestCase):
    @unittest.skipUnless(pa, "needs pyarrow")
    def test_released(self):
        before = pa.total_allocated_bytes()
        t = pa.table({"a": pa.array(range(100_000)), "s": pa.array([str(i) for i in range(100_000)], pa.string_view())})
        df = tb.from_arrow(t)
        with _arrow.Stream(t):
            pass
        del t
        gc.collect()
        self.assertEqual(pa.total_allocated_bytes(), before)
        self.assertEqual(len(df), 100_000)

    @unittest.skipUnless(pa, "needs pyarrow")
    def test_failing_stream(self):
        def batches():
            yield pa.record_batch({"a": [1]})
            raise ValueError("the source failed")
        with self.assertRaises(tb.InvalidArgumentError) as e:
            tb.from_arrow(pa.RecordBatchReader.from_batches(pa.schema({"a": pa.int64()}), batches()))
        self.assertIn("the source failed", str(e.exception))


if __name__ == "__main__":
    unittest.main()
