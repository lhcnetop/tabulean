"""Compara o `tabulean-engine` com o polars: cada plano roda nos dois, com dados e com a tabela vazia.

Uso: python -I Tests/engine_diff.py .lake/build/bin/tabulean-engine
Confere também os erros (código de cada um), a leitura só das colunas usadas e caminhos com acento."""

import datetime as dt
import json
import math
import os
import subprocess
import sys
import tempfile
from decimal import Decimal as Dec

import polars as pl
from polars.testing import assert_frame_equal

TYPES = {"bool": pl.Boolean, "int32": pl.Int32, "int64": pl.Int64, "float32": pl.Float32, "float64": pl.Float64,
         "utf8": pl.String, "timestamp": pl.Datetime("us"), "date": pl.Date,
         "timestamp_ms": pl.Datetime("ms"), "timestamp_ns": pl.Datetime("ns"), "time": pl.Time, "decimal(10,2)": pl.Decimal(10, 2)}


class Engine:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, **req):
        self.p.stdin.write(json.dumps(req).encode() + b"\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise SystemExit(f"o motor parou (código {self.p.wait()}) em {json.dumps(req)[:400]}")
        return json.loads(line)


def c(name):
    return ["col", name]


def i(n):
    return ["lit", "int", str(n)]


def s(x):
    return ["lit", "utf8", x]


def scan(k=0):
    return {"op": "scan", "source": k}


def un(op, **kw):
    return [{"op": op, "input": 0, **kw}]


NULL = ["lit", "null"]
DAY = ["lit", "date", "19724"]   # 2024-01-02
D = dt.datetime
nan, inf = math.nan, math.inf

A = pl.DataFrame({
    "k": ["b", "a", None, "b", "ação", "a", "", "b"],
    "i": [3, -7, None, 0, 5, 5, -2, 9],
    "j": pl.Series([2, -2, 4, None, 3, -3, 5, 7], dtype=pl.Int32),
    "f": [1.5, nan, None, -0.0, 2.5, -inf, 0.5, 1e10],
    "g": pl.Series([1.5, None, 2.25, 0.0, -3.5, 8.0, 0.5, 1.0], dtype=pl.Float32),
    "s": [" São Paulo ", "rio", None, "", "ÁGUA água", "xxaxx", "日本語 text", "rio"],
    "b": [True, False, None, True, False, True, None, False],
    "t": [D(2024, 2, 29, 23, 59, 59, 123456), D(1969, 12, 31, 1, 2, 3), None, D(2023, 1, 1), D(2000, 12, 31, 12),
          D(2024, 2, 1), D(1900, 3, 1), D(2023, 1, 2, 5)],
    "d": [dt.date(2024, 2, 29), dt.date(1969, 12, 31), None, dt.date(1, 1, 1), dt.date(9999, 12, 31), dt.date(2023, 1, 2), dt.date(2023, 1, 1), dt.date(1900, 3, 1)],
    "m": pl.Series([Dec("12.34"), None, Dec("-0.50"), Dec("99999999.99"), Dec("0.00"), Dec("12.34"), None, Dec("-99999999.99")], dtype=pl.Decimal(10, 2)),
}, schema_overrides={"t": pl.Datetime("us")})
B = pl.DataFrame({
    "k": ["a", "b", None, "zzz", "a"],
    "i": [5, 3, None, 1, -7],
    "w": [10, 20, 30, 40, None],
})

p = pl.col


def sel(*pairs):
    """Vários pares (expressão em JSON, expressão do polars) num só `select`."""
    return (un("select", exprs=[[f"c{n}", e] for n, (e, _) in enumerate(pairs)]),
            lambda a, b: a.select([e.alias(f"c{n}") for n, (_, e) in enumerate(pairs)]))


def cases():
    yield "col", *sel((c("i"), p("i")), (c("s"), p("s")), (c("t"), p("t")), (c("g"), p("g")), (c("b"), p("b")))
    for op, f in {"+": lambda x, y: x + y, "-": lambda x, y: x - y, "*": lambda x, y: x * y, "/": lambda x, y: x / y,
                  "//": lambda x, y: x // y, "%": lambda x, y: x % y}.items():
        yield f"arith {op}", *sel(([op, c("i"), c("j")], f(p("i"), p("j"))), ([op, c("j"), c("j")], f(p("j"), p("j"))),
                                  ([op, c("i"), i(3)], f(p("i"), 3)), ([op, c("i"), i(-3)], f(p("i"), -3)),
                                  ([op, c("j"), i(2)], f(p("j"), 2)), ([op, i(7), c("i")], f(7, p("i"))))
        if op not in ("//", "%"):
            yield f"arith float {op}", *sel(([op, c("f"), c("i")], f(p("f"), p("i"))), ([op, c("f"), i(2)], f(p("f"), 2)))
    for op, f in {"==": lambda x, y: x == y, "!=": lambda x, y: x != y, "<": lambda x, y: x < y, "<=": lambda x, y: x <= y,
                  ">": lambda x, y: x > y, ">=": lambda x, y: x >= y}.items():
        yield f"compare {op}", *sel(([op, c("i"), c("j")], f(p("i"), p("j"))), ([op, c("f"), i(1)], f(p("f"), 1)),
                                    ([op, c("f"), c("f")], f(p("f"), p("f"))), ([op, c("s"), s("rio")], f(p("s"), "rio")),
                                    ([op, c("k"), c("s")], f(p("k"), p("s"))), ([op, c("b"), ["lit", "bool", True]], f(p("b"), True)),
                                    ([op, c("j"), i(10**12)], f(p("j"), 10**12)), ([op, c("g"), i(1)], f(p("g"), 1)))
    yield "bool", *sel((["and", c("b"), [">", c("i"), i(0)]], p("b") & (p("i") > 0)), (["or", c("b"), [">", c("i"), i(0)]], p("b") | (p("i") > 0)),
                       (["not", c("b")], ~p("b")))
    yield "unary", *sel((["neg", c("i")], -p("i")), (["abs", c("i")], p("i").abs()), (["sign", c("i")], p("i").sign()),
                        (["is_null", c("s")], p("s").is_null()), (["is_not_null", c("s")], p("s").is_not_null()),
                        (["abs", c("f")], p("f").abs()), (["neg", c("j")], -p("j")))
    yield "float", *sel(*[([o, c("f")], getattr(p("f"), o)()) for o in
                          ("is_nan", "is_not_nan", "is_finite", "is_infinite", "floor", "ceil", "sqrt", "cbrt", "exp", "log")],
                        *[(["round", c("f"), d], p("f").round(d)) for d in (0, 1)])
    yield "null", *sel((["fill_null", c("i"), i(0)], p("i").fill_null(0)), (["fill_null", c("s"), c("k")], p("s").fill_null(p("k"))),
                       (["fill_nan", c("f"), i(0)], p("f").fill_nan(0)), (["fill_null", c("f"), i(1)], p("f").fill_null(1)))
    yield "cond", *sel((["cond", c("b"), c("i"), i(1)], pl.when(p("b")).then(p("i")).otherwise(1)),
                       (["cond", [">", c("i"), i(0)], s("pos"), NULL], pl.when(p("i") > 0).then(pl.lit("pos"))),
                       (["cond", c("b"), c("i"), c("f")], pl.when(p("b")).then(p("i")).otherwise(p("f"))))
    yield "between", *sel(*[(["is_between", c("i"), i(0), i(5), m], p("i").is_between(0, 5, closed=m)) for m in ("both", "left", "right", "none")])
    yield "in", *sel((["is_in", c("k"), [s("a"), s("ação")]], p("k").is_in(["a", "ação"])), (["is_in", c("i"), [i(5), i(0)]], p("i").is_in([5, 0])),
                     (["is_in", c("i"), []], p("i").is_in([])))
    yield "clip", *sel((["clip", c("i"), i(0), i(4)], p("i").clip(0, 4)), (["clip", c("i"), i(1), None], p("i").clip(1)),
                       (["clip", c("i"), None, i(1)], p("i").clip(None, 1)))
    yield "cast", *sel((["cast", c("i"), "float64", True], p("i").cast(pl.Float64)), (["cast", c("i"), "int32", False], p("i").cast(pl.Int32, strict=False)),
                       (["cast", c("b"), "int64", True], p("b").cast(pl.Int64)), (["cast", c("j"), "int64", True], p("j").cast(pl.Int64)))
    ss = p("s").str
    yield "str", *sel(
        (["str.len_chars", c("s")], ss.len_chars()), (["str.len_bytes", c("s")], ss.len_bytes()), (["str.to_lowercase", c("s")], ss.to_lowercase()),
        (["str.to_uppercase", c("s")], ss.to_uppercase()), (["str.contains", c("s"), "ã"], ss.contains("ã", literal=True)),
        (["str.starts_with", c("s"), "r"], ss.starts_with("r")), (["str.ends_with", c("s"), "o"], ss.ends_with("o")),
        (["str.slice", c("s"), 1, 3], ss.slice(1, 3)), (["str.slice", c("s"), -4, 2], ss.slice(-4, 2)), (["str.slice", c("s"), 2, None], ss.slice(2)),
        (["str.head", c("s"), 2], ss.head(2)), (["str.head", c("s"), -2], ss.head(-2)), (["str.tail", c("s"), 3], ss.tail(3)), (["str.tail", c("s"), -3], ss.tail(-3)),
        (["str.replace", c("s"), "x", "é", 1], ss.replace("x", "é", literal=True)), (["str.replace_all", c("s"), "x", ""], ss.replace_all("x", "", literal=True)),
        (["str.strip_chars", c("s"), None], ss.strip_chars()), (["str.strip_chars", c("s"), "x "], ss.strip_chars("x ")),
        (["str.strip_chars_start", c("s"), None], ss.strip_chars_start()), (["str.strip_chars_end", c("s"), "x"], ss.strip_chars_end("x")),
        (["str.strip_prefix", c("s"), "xx"], ss.strip_prefix("xx")), (["str.strip_suffix", c("s"), "io"], ss.strip_suffix("io")))
    yield "dt", *sel(*[([f"dt.{o}", c("t")], getattr(p("t").dt, o)()) for o in
                       ("year", "month", "day", "weekday", "hour", "minute", "second", "millisecond", "microsecond", "quarter", "ordinal_day")],
                     *[(["dt.truncate", c("t"), e], p("t").dt.truncate(e)) for e in ("1h", "1d", "1w", "1mo", "15m")])
    day = dt.date(2024, 1, 2)
    yield "date", *sel(*[([f"dt.{o}", c("d")], getattr(p("d").dt, o)()) for o in ("year", "month", "day", "weekday", "quarter", "ordinal_day")],
                       *[(["dt.truncate", c("d"), e], p("d").dt.truncate(e)) for e in ("1d", "1w", "1mo", "1q", "1y")],
                       (["dt.date", c("t")], p("t").dt.date()), (["cast", c("t"), "date", True], p("t").cast(pl.Date)),
                       (["cast", c("d"), "timestamp", True], p("d").cast(pl.Datetime("us"))))
    yield "date ops", *sel((["<", c("d"), DAY], p("d") < day), (["==", c("d"), c("d")], p("d") == p("d")), ([">=", c("t"), DAY], p("t") >= day),
                           (["is_between", c("d"), DAY, DAY, "both"], p("d").is_between(day, day)), (["is_in", c("d"), [DAY, ["lit", "date", "-1"]]], p("d").is_in([day, dt.date(1969, 12, 31)])),
                           (["fill_null", c("d"), DAY], p("d").fill_null(day)), (["cond", c("b"), c("d"), DAY], pl.when(p("b")).then(p("d")).otherwise(day)),
                           (["clip", c("d"), DAY, None], p("d").clip(day)), (["lit", "date", "19724"], pl.lit(day)))
    at, NOON = dt.time(12), ["lit", "time", "43200000000000"]
    h = p("t").dt.time()
    H = ["dt.time", c("t")]
    yield "time", *sel((H, h), (["cast", c("t"), "time", True], p("t").cast(pl.Time)), (["cast", H, "int64", True], h.cast(pl.Int64)),
                       (["cast", c("i"), "time", False], p("i").cast(pl.Time, strict=False)), (["lit", "time", "1000"], pl.lit(dt.time(0, 0, 0, 1))),
                       *[([f"dt.{o}", H], getattr(h.dt, o)()) for o in ("hour", "minute", "second", "millisecond", "microsecond", "nanosecond")],
                       (["dt.combine_us", ["dt.date", c("t")], H], p("t").dt.date().dt.combine(h)),
                       (["dt.combine_ms", ["dt.date", c("t")], H], p("t").dt.date().dt.combine(h, "ms")),
                       (["<", H, NOON], h < at), (["fill_null", H, NOON], h.fill_null(at)), (["is_in", H, [NOON]], h.is_in([at])), (["clip", H, NOON, None], h.clip(at)))
    m, V = Dec("12.34"), ["lit", "decimal(10,2)", "1234"]
    yield "decimal", *sel(*[([op, c("m"), V], f(p("m"), m)) for op, f in
                            {"==": lambda x, y: x == y, "!=": lambda x, y: x != y, "<": lambda x, y: x < y, ">=": lambda x, y: x >= y}.items()],
                          ([">", c("m"), ["lit", "decimal(2,1)", "5"]], p("m") > Dec("0.5")), (["==", c("m"), i(0)], p("m") == 0),
                          (["is_in", c("m"), [V, ["lit", "decimal(3,3)", "1"]]], p("m").is_in([m])), (["clip", c("m"), i(0), V], p("m").clip(Dec("0.00"), m)),
                          (["cond", c("b"), c("m"), NULL], pl.when(p("b")).then(p("m"))), (["is_null", c("m")], p("m").is_null()))
    # contas: 38 dígitos, na maior escala; com float, float
    yield "decimal arithmetic", *sel((["+", c("m"), c("m")], p("m") + p("m")), (["*", c("m"), c("m")], p("m") * p("m")),
                                     (["-", c("m"), ["lit", "decimal(5,3)", "1"]], p("m") - Dec("0.001")), (["*", c("m"), c("i")], p("m") * p("i")),
                                     (["==", c("m"), c("f")], p("m") == p("f")), (["==", c("m"), ["lit", "decimal(5,3)", "1"]], p("m") == Dec("0.001")),
                                     (["cast", c("i"), "decimal(19,0)", True], p("i").cast(pl.Decimal(19, 0))), (["neg", c("m")], -p("m")))
    yield "decimal sum", *sel((["sum", c("m")], p("m").sum()), (["sum", ["*", c("m"), c("m")]], (p("m") * p("m")).sum()))
    yield "filter", un("filter", predicate=["and", c("b"), [">", c("i"), i(-5)]]), lambda a, b: a.filter(p("b") & (p("i") > -5))
    yield "filter none", un("filter", predicate=["is_in", c("k"), []]), lambda a, b: a.filter(pl.lit(False))
    yield "with_columns", un("with_columns", exprs=[["i", ["*", c("i"), i(2)]], ["n", c("k")], ["x", i(1)]]), \
        lambda a, b: a.with_columns(i=p("i") * 2, n=p("k"), x=pl.lit(1, pl.Int64))
    for desc in (False, True):
        for last in (False, True):
            for key in ("k", "i", "f", "g", "b", "t", "s", "d", "m"):
                yield f"sort {key} {desc} {last}", un("sort", by=[{"expr": c(key), "descending": desc, "nulls_last": last}, {"expr": c("j")}]), \
                    lambda a, b, key=key, desc=desc, last=last: a.sort(key, "j", descending=[desc, False], nulls_last=[last, False])
    yield "slice", un("slice", offset=2, length=3), lambda a, b: a.slice(2, 3)
    yield "slice open", un("slice", offset=3, length=None), lambda a, b: a.slice(3)
    yield "tail", un("tail", n=3), lambda a, b: a.tail(3)
    aggs = [[f"a_{o}", [o, c("i")]] for o in ("sum", "mean", "min", "max", "count", "n_unique", "first", "last", "std", "median", "null_count")]
    pa = [getattr(p("i"), o)().alias(f"a_{o}") for o in ("sum", "mean", "min", "max", "count", "n_unique", "first", "last", "std", "median", "null_count")]
    more = [["n", ["len"]], ["r", ["/", ["sum", c("i")], ["len"]]], ["m", ["max", c("s")]], ["fm", ["min", c("f")]], ["fs", ["sum", ["*", c("g"), i(2)]]],
            ["q", ["quantile", c("i"), "4598175219545276416", "linear"]], ["bs", ["sum", c("b")]], *[["d_" + o, [o, c("d")]] for o in ("min", "max", "first", "last", "count", "n_unique")]]
    pm = [pl.len().alias("n"), (p("i").sum() / pl.len()).alias("r"), p("s").max().alias("m"), p("f").min().alias("fm"), (p("g") * 2).sum().alias("fs"),
          p("i").quantile(0.25, "linear").alias("q"), p("b").sum().alias("bs"), *[getattr(p("d"), o)().alias("d_" + o) for o in ("min", "max", "first", "last", "count", "n_unique")]]
    more[4][1][1] = ["*", ["cast", c("g"), "float64", True], i(2)]
    pm[4] = (p("g").cast(pl.Float64) * 2).sum().alias("fs")
    yield "group_by", un("group_by", keys=["k"], aggs=aggs + more), lambda a, b: a.group_by("k", maintain_order=True).agg(pa + pm)
    yield "group_by 2", un("group_by", keys=["b", "k"], aggs=aggs), lambda a, b: a.group_by("b", "k", maintain_order=True).agg(pa)
    yield "select agg", un("select", exprs=aggs + more), lambda a, b: a.select(pa + pm)
    yield "group_by date", un("group_by", keys=["d"], aggs=aggs), lambda a, b: a.group_by("d", maintain_order=True).agg(pa)
    yield "group_by decimal", un("group_by", keys=["m"], aggs=aggs), lambda a, b: a.group_by("m", maintain_order=True).agg(pa)
    yield "decimal aggregations", un("group_by", keys=["b"], aggs=[["m_" + o, [o, c("m")]] for o in ("min", "max", "first", "last", "count", "n_unique")]), \
        lambda a, b: a.group_by("b", maintain_order=True).agg([getattr(p("m"), o)().alias("m_" + o) for o in ("min", "max", "first", "last", "count", "n_unique")])
    yield "unique", un("select", exprs=[["k", c("k")], ["b", c("b")]]) + [{"op": "unique", "input": 2, "subset": None}], \
        lambda a, b: a.select("k", "b").unique(maintain_order=True)
    yield "unique subset", un("unique", subset=["k"]), lambda a, b: a.unique("k", keep="first", maintain_order=True)
    yield "drop_nulls", un("drop_nulls", subset=None), lambda a, b: a.drop_nulls()
    yield "drop_nulls subset", un("drop_nulls", subset=["i", "k"]), lambda a, b: a.drop_nulls(["i", "k"])
    yield "drop", un("drop", columns=["i", "s"]), lambda a, b: a.drop("i", "s")
    yield "rename", un("rename", mapping=[["i", "j"], ["j", "i"]]), lambda a, b: a.rename({"i": "j", "j": "i"})
    yield "row index", un("with_row_index", name="n", offset=5), lambda a, b: a.with_row_index("n", 5)
    yield "concat", [scan(), {"op": "concat", "inputs": [0, 2, 0]}], lambda a, b: pl.concat([a, a, a])
    order = {"semi": "left", "anti": "left"}
    for how in ("inner", "left", "right", "full", "semi", "anti"):
        for keys in (["k"], ["i"], ["k", "i"]):
            for ne in (False, True):
                for co in (None, False, True):
                    if how in ("semi", "anti") and co is not None:
                        continue
                    yield f"join {how} {keys} {ne} {co}", [{"op": "join", "left": 0, "right": 1, "how": how, "left_on": keys, "right_on": keys, "nulls_equal": ne, "coalesce": co}], \
                        lambda a, b, how=how, keys=keys, ne=ne, co=co: a.join(b, on=keys, how=how, nulls_equal=ne, coalesce=co, maintain_order=order.get(how, "right_left" if how == "right" else "left_right"))
    yield "join names", [{"op": "join", "left": 0, "right": 1, "how": "inner", "left_on": ["i"], "right_on": ["w"], "suffix": "_b"}], \
        lambda a, b: a.join(b, left_on="i", right_on="w", suffix="_b", maintain_order="left_right")
    yield "join cross", [{"op": "join", "left": 0, "right": 1, "how": "cross", "left_on": [], "right_on": []}], lambda a, b: a.join(b, how="cross")
    # só algumas colunas pedidas: o motor lê menos, e o resultado tem de ser o mesmo
    yield "pruned", [{"op": "with_columns", "input": 0, "exprs": [["i", ["+", c("i"), c("j")]], ["z", c("f")]]},
                     {"op": "join", "left": 2, "right": 1, "how": "left", "left_on": ["k"], "right_on": ["k"]},
                     {"op": "rename", "input": 3, "mapping": [["i_right", "r"], ["s", "i_right"]]},
                     {"op": "drop", "input": 4, "columns": ["t"]},
                     {"op": "sort", "input": 5, "by": [{"expr": c("b")}]},
                     {"op": "with_row_index", "input": 6, "name": "n", "offset": 0},
                     {"op": "select", "input": 7, "exprs": [["r", c("r")], ["i", c("i")], ["n", c("n")]]}], \
        lambda a, b: a.with_columns(i=p("i") + p("j"), z=p("f")).join(b, on="k", how="left", maintain_order="left_right")
    yield "count rows", un("select", exprs=[["n", ["len"]]]), lambda a, b: a.select(n=pl.len())


ERRORS = [
    ("column_not_found", un("filter", predicate=["==", c("nope"), i(1)])),
    ("column_not_found", un("sort", by=[{"expr": c("nope")}])),
    ("column_not_found", un("group_by", keys=["nope"], aggs=[])),
    ("column_not_found", un("drop", columns=["nope"])),
    ("column_not_found", un("rename", mapping=[["nope", "x"]])),
    ("column_not_found", [{"op": "join", "left": 0, "right": 1, "how": "left", "left_on": ["w"], "right_on": ["w"]}]),
    ("type_mismatch", un("filter", predicate=c("i"))),
    ("type_mismatch", un("filter", predicate=["==", c("s"), i(1)])),
    ("type_mismatch", un("select", exprs=[["x", ["+", c("s"), i(1)]]])),
    ("type_mismatch", un("select", exprs=[["x", ["str.len_chars", c("i")]]])),
    ("type_mismatch", un("select", exprs=[["x", ["dt.year", c("i")]]])),
    ("type_mismatch", un("select", exprs=[["x", ["sum", c("s")]]])),
    ("type_mismatch", un("select", exprs=[["x", ["dt.hour", c("d")]]])),
    ("type_mismatch", un("select", exprs=[["x", ["==", c("d"), i(1)]]])),
    ("unsupported", un("select", exprs=[["x", ["/", c("m"), c("m")]]])),
    ("unsupported_type", un("select", exprs=[["x", ["cast", c("i"), "decimal(39,0)", True]]])),
    ("type_mismatch", un("select", exprs=[["x", ["==", c("d"), c("t")]]])),
    ("type_mismatch", [{"op": "join", "left": 0, "right": 1, "how": "left", "left_on": ["k"], "right_on": ["i"]}]),
    ("duplicate_column", un("select", exprs=[["x", c("i")], ["x", c("j")]])),
    ("duplicate_column", un("rename", mapping=[["i", "j"]])),
    ("duplicate_column", un("with_row_index", name="i", offset=0)),
    ("not_aggregated", un("group_by", keys=["k"], aggs=[["x", c("i")]])),
    ("not_aggregated", un("select", exprs=[["x", ["sum", c("i")]], ["y", c("i")]])),
    ("schema_mismatch", [{"op": "concat", "inputs": [0, 1]}]),
    ("unknown_operator", un("pivot")),
    ("unknown_operator", un("select", exprs=[["x", ["tan", c("f")]]])),
    ("unknown_operator", un("select", exprs=[["x", ["str.reverse", c("s")]]])),
    ("unsupported", un("filter", predicate=[">", ["sum", c("i")], i(1)])),
    ("invalid_request", un("head", n=1, extra=2)[:0]),
    ("invalid_request", un("tail", n=1, extra=2)),
    ("invalid_request", un("tail", n=-1)),
    ("invalid_request", [{"op": "tail", "input": 7, "n": 1}]),
    ("invalid_argument", un("sort", by=[])),
]


def widen(df):
    """Tipos que a biblioteca não tem: contagens são int64 e partes de data são int32."""
    to = {pl.UInt32: pl.Int64, pl.UInt64: pl.Int64, pl.Int8: pl.Int32, pl.Int16: pl.Int32}
    return df.with_columns([p(n).cast(to[t]) for n, t in df.schema.items() if t in to])


def same(got, want):
    want = widen(want)
    # as larguras dos inteiros que diferem ficam de fora; o resto do tipo tem de ser igual
    for n in got.columns:
        if n in want.columns and got[n].dtype in (pl.Int32, pl.Int64) and want[n].dtype in (pl.Int32, pl.Int64):
            want = want.with_columns(p(n).cast(got[n].dtype))
    assert_frame_equal(got, want, check_exact=False, rel_tol=1e-12, abs_tol=0)


def main():
    e = Engine(os.path.abspath(sys.argv[1]))
    n = bad = 0
    with tempfile.TemporaryDirectory(prefix="motor ação ") as d:
        def file(name):
            return os.path.join(d, name + ".parquet")
        schemas = {}
        for name, df in {"a": A, "b": B, "a0": A.head(0), "b0": B.head(0)}.items():
            df.write_parquet(file(name))
            r = e.ask(command="schema", path=file(name))
            assert r["ok"], r
            schemas[name] = r["schema"]
            assert {c: TYPES[t] for c, t in r["schema"]} == dict(df.schema), r
        for name, steps, ref in cases():
            for a, b in (("a", "b"), ("a0", "b"), ("a", "b0"), ("a0", "b0")):
                frames = {"a": A, "b": B, "a0": A.head(0), "b0": B.head(0)}
                for optimize in (True, False):
                    n += 1
                    all_steps = [scan(0), scan(1)] + steps
                    if name == "concat":
                        all_steps = [scan(0), scan(1)] + steps
                        all_steps[2] = scan(0)
                    ins = [{"path": file(x), "schema": schemas[x]} for x in (a, b)]
                    ck = e.ask(command="check", inputs=ins, steps=all_steps)
                    r = e.ask(command="run", inputs=ins, steps=all_steps, outputs=[{"step": len(all_steps) - 1, "path": file("out")}], optimize=optimize)
                    try:
                        assert ck["ok"] and r["ok"], (ck.get("error"), r.get("error"))
                        assert ck["schemas"][-1] == r["outputs"][0]["schema"], "check e run dão schemas diferentes"
                        got = pl.read_parquet(file("out"))
                        want = ref(frames[a], frames[b])
                        if name == "pruned":
                            want = want.rename({"i_right": "r", "s": "i_right"}).sort("b", maintain_order=True).with_row_index("n").select("r", "i", "n")
                        same(got, want)
                    except Exception as ex:
                        bad += 1
                        print(f"--- {name} [{a}, {b}, optimize={optimize}]: {type(ex).__name__}: {str(ex)[:900]}")
                        break
        # `//` e `%` com todos os sinais, zero, nulo e os extremos de cada tipo: duas colunas, e uma constante de cada lado
        for t, bits in ((pl.Int64, 64), (pl.Int32, 32)):
            top = 2 ** (bits - 1)
            vs = [-top, 1 - top, -8, -7, -2, -1, 0, 1, 2, 3, 7, 8, top - 2, top - 1, None]
            df = pl.DataFrame({"x": [x for x in vs for _ in vs], "y": vs * len(vs)}, schema={"x": t, "y": t})
            df.write_parquet(file("div"))
            ins = [{"path": file("div"), "schema": [["x", f"int{bits}"], ["y", f"int{bits}"]]}]
            for op, f in (("//", lambda x, y: x // y), ("%", lambda x, y: x % y)):
                lit = [(["lit", f"int{bits}", str(v)], pl.lit(v, t)) for v in vs if v is not None]
                pairs = [([op, c("x"), c("y")], f(p("x"), p("y")))]
                pairs += [([op, c("x"), a], f(p("x"), b)) for a, b in lit] + [([op, a, c("y")], f(b, p("y"))) for a, b in lit]
                for k, (a, b) in enumerate(pairs):
                    n += 1
                    r = e.ask(command="run", inputs=ins, steps=[scan(0), {"op": "select", "input": 0, "exprs": [["r", a]]}],
                              outputs=[{"step": 1, "path": file("out")}])
                    try:
                        assert r["ok"], r.get("error")
                        assert_frame_equal(pl.read_parquet(file("out")), df.select(r=b), check_exact=True)
                    except Exception as ex:
                        bad += 1
                        print(f"--- {op} int{bits} {json.dumps(a)}: {type(ex).__name__}: {str(ex)[:900]}")
        ins = [{"path": file(x), "schema": schemas[x]} for x in ("a", "b")]
        for code, steps in ERRORS:
            n += 1
            r = e.ask(command="check", inputs=ins, steps=([scan(0), scan(1)] if steps else []) + steps)
            if r["ok"] or r["error"]["code"] != code:
                bad += 1
                print(f"--- esperado {code} em {json.dumps(steps)}: {json.dumps(r)[:300]}")
        # um resultado que não existe, um arquivo que falta e um que não é Parquet
        for code, req in [("io_error", dict(command="schema", path=file("nada"))), ("invalid_request", dict(command="x")),
                          ("io_error", dict(command="run", inputs=ins, steps=[scan()], outputs=[{"step": 0, "path": os.path.join(d, "nada", "x")}]))]:
            n += 1
            r = e.ask(**req)
            if r["ok"] or r["error"]["code"] != code:
                bad += 1
                print(f"--- esperado {code}: {r}")
        with open(file("lixo"), "wb") as f:
            f.write(b"nao e parquet")
        n += 1
        r = e.ask(command="schema", path=file("lixo"))
        if r["ok"] or r["error"]["code"] != "parquet_error":
            bad += 1
            print("--- lixo:", r)
    e.p.stdin.close()
    e.p.wait()
    print(f"casos={n} falhas={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
