"""Missing cases: the examples of the documentation, the errors, and random conditions against polars on every combination of values.

Run from anywhere: python -I python/tests/test_cases.py"""

import datetime as dt
import itertools
import math
import pathlib
import random
import sys
import unittest
from decimal import Decimal as D

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

import tabulean as tb
from tabulean import _engine

try:
    import polars as pl
except ImportError:
    pl = None

date = dt.date
c = tb.col
ENTRIES = tb.schema(amount=tb.Int64, description=tb.String, date=tb.Date)
KNOWN = [c("amount").is_not_null(), c("date").is_between(date(2026, 1, 1), date(2026, 12, 31))]
CASES = dict(
    charge=(c("amount") > 0) & (c("description") != ""),
    no_description=(c("amount") > 0) & (c("description") == ""),
    refund=c("amount") < 0,
    old_rule=c("date") < date(2026, 1, 1),
)
COMPLETE = "✔ complete: every row that meets the assumptions falls in a case"


class Specification(unittest.TestCase):
    """The examples of the specification. No data is read: only `cases` goes to the engine."""

    def setUp(self):
        exchange = _engine.engine.exchange

        def only_cases(command, **request):
            self.assertEqual(command, "cases")
            return exchange(command, **request)
        _engine.engine.exchange = only_cases
        self.addCleanup(lambda: _engine.engine.__dict__.pop("exchange"))

    def test_forgotten(self):
        r = tb.cases(**CASES).check(ENTRIES, assuming=KNOWN)
        self.assertEqual(str(r), """\
✘ 2 missing cases
  1. amount = 0    e.g. amount=0, description="", date=2026-01-01
  2. amount > 0 and description is null    e.g. amount=1, description=null, date=2026-01-01
⚠ old_rule is unreachable: the assumptions require date >= 2026-01-01""")
        self.assertEqual(r.answer, "missing")
        self.assertFalse(r.complete)
        self.assertEqual([(g.region, g.whole, g.example) for g in r.missing], [
            ("amount = 0", True, {"amount": 0, "description": "", "date": date(2026, 1, 1)}),
            ("amount > 0 and description is null", True, {"amount": 1, "description": None, "date": date(2026, 1, 1)})])
        self.assertEqual([(u.case, u.because, u.earlier) for u in r.unreachable], [("old_rule", ["date >= 2026-01-01"], [])])
        self.assertEqual((r.possibly_missing, r.contradiction), ([], []))

    def test_closed(self):
        cases = {k: v for k, v in CASES.items() if k != "old_rule"}
        cases["no_description"] = (c("amount") > 0) & (c("description").is_null() | (c("description") == ""))
        r = tb.cases(**cases).check(ENTRIES, assuming=[*KNOWN, c("amount") != 0])
        self.assertEqual((str(r), r.answer, r.complete, r.missing), (COMPLETE, "complete", True, []))

    def test_edge_of_a_range(self):
        cases = tb.cases(old=c("date") < date(2026, 6, 1), new=c("date") > date(2026, 6, 1))
        r = cases.check(tb.schema(date=tb.Date))
        self.assertEqual(str(r), """\
✘ 2 missing cases
  1. date = 2026-06-01    e.g. date=2026-06-01
  2. date is null    e.g. date=null""")
        r = cases.check(tb.schema(date=tb.Date), assuming=c("date").is_not_null())
        self.assertEqual([g.example for g in r.missing], [{"date": date(2026, 6, 1)}])

    def test_other_answers(self):
        n = tb.schema(n=tb.Int64)
        r = tb.cases(a=c("n") == 1).check(n, assuming=[c("n") > 3, c("n") < 2])
        self.assertEqual((r.answer, r.contradiction, r.missing), ("contradictory assumptions", ["n > 3", "n < 2"], []))
        self.assertEqual(str(r), "✘ contradictory assumptions: no row can meet n > 3 and n < 2")
        # an earlier case takes every row
        r = tb.cases(big=c("n") > 10, huge=c("n") > 100, other=True).check(n)
        self.assertEqual((r.answer, [(u.case, u.because, u.earlier) for u in r.unreachable]), ("complete", [("huge", [], ["big"])]))
        # a condition that the engine does not look into never gives "complete"
        s = tb.schema(s=tb.String)
        r = tb.cases(a=c("s").str.contains("x"), b=~c("s").str.contains("x")).check(s, assuming=c("s").is_not_null())
        self.assertEqual((r.answer, r.complete, r.missing, len(r.possibly_missing)), ("possibly missing", False, [], 1))
        self.assertIsNone(r.possibly_missing[0].example)
        self.assertIn("? possibly missing, neither proved nor refuted", str(r))


class Interface(unittest.TestCase):
    def test_types_of_the_examples(self):
        values = {"b": (tb.Boolean, True), "i": (tb.Int8, -3), "u": (tb.UInt64, 2 ** 64 - 1), "f": (tb.Float64, 1.5), "g": (tb.Float32, 0.25),
                  "s": (tb.String, "ação"), "d": (tb.Date, date(1999, 12, 31)), "t": (tb.Datetime, dt.datetime(2020, 2, 29, 1, 2, 3, 4)),
                  "m": (tb.Datetime("ms"), dt.datetime(2020, 2, 29, 1, 2, 3)),
                  "h": (tb.Time, dt.time(23, 59)), "x": (tb.Decimal(10, 2), D("12.34"))}
        for name, (t, v) in values.items():
            with self.subTest(name):
                r = tb.cases(other=c(name) != v).check({name: t}, assuming=c(name).is_not_null())
                self.assertEqual([g.example for g in r.missing], [{name: v}])
        # all together, with nulls: each example has its own buffers
        r = tb.cases(a=tb.lit(False)).check({k: t for k, (t, _) in values.items()}, assuming=[
            c(k).is_null() if k in "sd" else c(k) == v for k, (_, v) in values.items()])
        self.assertEqual([g.example for g in r.missing], [{k: None if k in "sd" else v for k, (_, v) in values.items()}])
        r = tb.cases(a=c("f") >= 0, b=c("f") < 0).check({"f": float}, assuming=c("f").is_not_null())
        # NaN is the largest value, as in polars
        self.assertEqual((r.answer, r.missing), ("complete", []))

    def test_years_that_python_does_not_have(self):
        r = tb.cases(a=c("d") <= date(9999, 12, 31)).check(tb.schema(d=tb.Date, n=tb.Int64))
        self.assertIn("e.g. d=10000-01-01", str(r))
        null, after = r.missing
        self.assertIsNone(null.example["d"])
        self.assertRaises(OverflowError, lambda: after.example)

    def test_what_the_engine_does_not_look_into(self):
        def check(t, a, b):
            return tb.cases(a=a, b=b).check({"x": t}, assuming=c("x").is_not_null())
        x = c("x")
        for t, a, b in [(tb.Date, x.dt.year() < 2024, x.dt.year() >= 2024), (tb.Int64, x > 0.5, x <= 0.5),
                        (tb.Datetime("ns"), x < dt.datetime(2020, 1, 1), x >= dt.datetime(2020, 1, 1)), (tb.Int64, x * 2 > 1, x * 2 <= 1)]:
            r = check(t, a, b)
            self.assertEqual((r.answer, r.missing), ("possibly missing", []), str(r))
            self.assertNotIn("Tabulean", str(r))

    def test_schema(self):
        self.assertEqual(ENTRIES, {"amount": tb.Int64, "description": tb.String, "date": tb.Date})
        self.assertEqual(tb.schema(a=int), {"a": tb.Int64})
        df = tb.DataFrame({"a": [1]}, schema=tb.schema(a=tb.Int32))
        self.assertTrue(tb.cases(a=c("a").is_null(), b=c("a").is_not_null()).check(df.schema).complete)
        self.assertRaises(TypeError, lambda: tb.schema(a="int"))
        self.assertRaises(TypeError, lambda: tb.cases(a=c("a") > 0).check(df))

    def test_errors(self):
        def check(when=c("amount") > 0, assuming=(), schema=ENTRIES):
            return lambda: tb.cases(first=c("amount") > 0, second=when).check(schema, assuming=assuming)
        for error, text, f in [
                (tb.ColumnNotFoundError, "second", check(c("nope") > 0)),
                (tb.ColumnNotFoundError, "assumption 2", check(assuming=[c("amount") > 0, c("nope").is_null()])),
                (tb.SchemaError, "second", check(c("description") > 1)),
                (tb.SchemaError, "a case needs a boolean expression, got int64", check(c("amount") + 1)),
                (tb.SchemaError, "an assumption needs a boolean expression, got utf8", check(assuming=c("description"))),
                (tb.SchemaError, "integer", check(1)),
                (tb.UnsupportedError, "aggregation", check(c("amount").sum() > 0)),
                (tb.UnsupportedError, "unknown operator: nope", check(tb.Expr(["nope", ["col", "amount"]]))),
                (tb.InvalidArgumentError, "does not fit", check(c("amount") > 2 ** 70))]:
            with self.subTest(text), self.assertRaises(error) as e:
                f()
            self.assertIn(text, str(e.exception))
        self.assertRaises(TypeError, lambda: tb.cases())
        self.assertRaises(TypeError, lambda: bool(check()()))
        self.assertRaises(TypeError, lambda: tb.cases(a=c("amount") > 0).check(ENTRIES, KNOWN))


@unittest.skipIf(pl is None, "needs polars")
class Random(unittest.TestCase):
    """The same Python conditions in both: polars decides on every combination of a few values which rows are gaps."""

    VALUES = {"n": [None, -2, -1, 0, 1, 2, 3, 4], "m": [None, -2, -1, 0, 1, 2, 3, 4], "s": [None, "", "a", "b", "c"], "x": [None, -1.0, 0.0, 0.5, 1.0, 2.0, math.nan]}
    TYPES = {"n": (tb.Int64, pl and pl.Int64), "m": (tb.Int64, pl and pl.Int64), "s": (tb.String, pl and pl.String), "x": (tb.Float64, pl and pl.Float64)}
    CONSTANTS = {"n": [0, 1, 2], "m": [0, 1, 2], "s": ["", "a", "b"], "x": [0.0, 1.0]}

    def atom(self, rnd):
        k = rnd.choice("nmsx")
        a, b, kind = rnd.choice(self.CONSTANTS[k]), rnd.choice(self.CONSTANTS[k]), rnd.randrange(8)
        op = rnd.choice(["eq", "ne", "lt", "le", "gt", "ge"])
        if kind == 0:
            return lambda L: L.col(k).is_null()
        if kind == 1:
            return lambda L: L.col(k).is_not_null()
        if kind == 2:
            return lambda L: L.col(k).is_in([a, b])
        if kind == 3:
            return lambda L: L.col(k).is_between(L.lit(a), L.lit(b))
        if kind == 4:
            return lambda L: getattr(L.col("n"), op)(L.col("m"))
        if kind == 5:
            return lambda L: getattr(L.col(k).fill_null(L.lit(a)), op)(L.lit(b))
        return lambda L: getattr(L.col(k), op)(L.lit(a))

    def condition(self, rnd, depth):
        if depth == 0:
            return self.atom(rnd)
        a, b, kind = self.condition(rnd, depth - 1), self.condition(rnd, depth - 1), rnd.randrange(4)
        return [lambda L: a(L) & b(L), lambda L: a(L) | b(L), lambda L: ~a(L), a][kind]

    def test_random(self):
        rnd = random.Random(7)
        rows = list(itertools.product(*self.VALUES.values()))
        table = pl.DataFrame(rows, schema={k: t for k, (_, t) in self.TYPES.items()}, orient="row", nan_to_null=False)
        types = {k: t for k, (t, _) in self.TYPES.items()}
        seen = dict.fromkeys(["complete", "missing", "contradictory assumptions"], 0)
        for i in range(300):
            known = [self.condition(rnd, rnd.randrange(2)) for _ in range(rnd.randrange(3))]
            cases = [self.condition(rnd, rnd.randrange(3)) for _ in range(rnd.randrange(1, 4))]
            r = tb.cases(**{f"c{k}": f(tb) for k, f in enumerate(cases)}).check(types, assuming=[f(tb) for f in known])
            with self.subTest(i, report=str(r)):
                meets = table.filter(*[f(pl) for f in known]) if known else table
                left = meets
                for k, f in enumerate(cases):
                    hit = left.filter(f(pl)).height
                    left = left.filter(~f(pl).fill_null(False))
                    if any(u.case == f"c{k}" for u in r.unreachable):
                        self.assertEqual(hit, 0)
                # the values have one in each interval, so the answer is exact
                want = "contradictory assumptions" if meets.is_empty() else "complete" if left.is_empty() else "missing"
                self.assertEqual(r.answer, want)
                seen[want] += 1
                # polars says that each example is a gap
                for g in r.missing:
                    one = pl.DataFrame({k: [v] for k, v in g.example.items()}, schema=table.schema, nan_to_null=False)
                    for f in known:
                        self.assertEqual(one.filter(f(pl)).height, 1)
                    for f in cases:
                        self.assertEqual(one.filter(f(pl)).height, 0)
        self.assertGreater(min(seen.values()), 10, seen)


if __name__ == "__main__":
    unittest.main()
