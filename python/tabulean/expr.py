"""Expressions: `col("fare") * 2`. They hold the JSON that the engine reads; nothing is computed here."""

import builtins as _py
import datetime as _dt
import decimal as _decimal
import struct as _struct

from . import datatypes as T
from ._values import EPOCH, EPOCH_DAY, digits, nanos, units
from .exceptions import InvalidArgumentError, UnsupportedError

_US = _dt.timedelta(microseconds=1)
_REGEX = set("\\.^$|?*+()[]{}")


def _literal(v):
    if v is None:
        return ["lit", "null"]
    if isinstance(v, bool) or type(v).__module__ == "numpy" and type(v).__name__ in ("bool", "bool_"):
        return ["lit", "bool", bool(v)]
    if isinstance(v, str):
        try:
            v.encode("utf-8")
        except UnicodeEncodeError:
            raise ValueError(f"{v!r} is not valid Unicode text") from None
        return ["lit", "utf8", str(v)]
    if isinstance(v, float):
        return ["lit", "float", str(_struct.unpack("<Q", _struct.pack("<d", v))[0])]
    if isinstance(v, _dt.datetime):
        if v.tzinfo is not None:
            raise UnsupportedError("datetimes with a time zone are not supported")
        return ["lit", "timestamp", str((v - EPOCH) // _US)]
    if isinstance(v, _dt.date):
        return ["lit", "date", str(v.toordinal() - EPOCH_DAY)]
    if isinstance(v, _dt.time):
        if v.tzinfo is not None:
            raise UnsupportedError("times with a time zone are not supported")
        return ["lit", "time", str(nanos(v))]
    if isinstance(v, _decimal.Decimal):
        precision, scale = digits(v)
        if precision > 38:
            raise UnsupportedError(f"{v}: decimals with more than 38 digits are not supported")
        # `Decimal(38, scale)`, as in polars
        return ["lit", f"decimal(38,{scale})", str(units(v, scale))]
    if hasattr(v, "__index__"):
        return ["lit", "int", str(v.__index__())]
    raise TypeError(f"cannot use a value of type {type(v).__name__} in an expression")


def _node(v):
    """An operand: an expression, or a value that becomes a literal."""
    return v._node if isinstance(v, Expr) else _literal(v)


def _column(v):
    """An argument where a string is the name of a column."""
    return col(v) if isinstance(v, str) else v if isinstance(v, Expr) else lit(v)


def _leaf(node):
    """The name of the result: the one of the leftmost column, as in polars."""
    while True:
        op = node[0]
        if op == "col":
            return node[1]
        if op == "lit":
            return "literal"
        if op == "len":
            return "len"
        node = node[2] if op == "cond" else node[1]


class Expr:
    """An expression over columns. Build them with `col`, `lit` and `when`."""

    __slots__ = ("_node", "_name")
    __array_priority__ = 1000  # numpy scalars leave the operation to us

    def __init__(self, node, name=None):
        self._node = node
        self._name = name

    def _op(self, op, *args):
        return Expr([op, self._node, *args], self._name)

    def _bin(self, op, other):
        return Expr([op, self._node, _node(other)], self._name)

    def _rbin(self, op, other):
        return Expr([op, _node(other), self._node])

    def __bool__(self):
        raise TypeError("the truth value of an expression is ambiguous; use & | ~ instead of and, or, not, "
                        "and is_between instead of a < x < b")

    def __repr__(self):
        return _show(self._node) + (f'.alias("{self._name}")' if self._name else "")

    def alias(self, name):
        if not isinstance(name, str):
            raise TypeError("alias takes a string")
        return Expr(self._node, name)

    # ---- operators

    def __add__(self, o): return self._bin("+", o)
    def __radd__(self, o): return self._rbin("+", o)
    def __sub__(self, o): return self._bin("-", o)
    def __rsub__(self, o): return self._rbin("-", o)
    def __mul__(self, o): return self._bin("*", o)
    def __rmul__(self, o): return self._rbin("*", o)
    def __truediv__(self, o): return self._bin("/", o)
    def __rtruediv__(self, o): return self._rbin("/", o)
    def __floordiv__(self, o): return self._bin("//", o)
    def __rfloordiv__(self, o): return self._rbin("//", o)
    def __mod__(self, o): return self._bin("%", o)
    def __rmod__(self, o): return self._rbin("%", o)
    def __eq__(self, o): return self._bin("==", o)
    def __ne__(self, o): return self._bin("!=", o)
    def __lt__(self, o): return self._bin("<", o)
    def __le__(self, o): return self._bin("<=", o)
    def __gt__(self, o): return self._bin(">", o)
    def __ge__(self, o): return self._bin(">=", o)
    def __and__(self, o): return self._bin("and", o)
    def __rand__(self, o): return self._rbin("and", o)
    def __or__(self, o): return self._bin("or", o)
    def __ror__(self, o): return self._rbin("or", o)
    def __invert__(self): return self._op("not")
    def __neg__(self): return self._op("neg")
    def __pos__(self): return self
    def __abs__(self): return self.abs()

    __hash__ = None

    def add(self, other): return self + other
    def sub(self, other): return self - other
    def mul(self, other): return self * other
    def truediv(self, other): return self / other
    def floordiv(self, other): return self // other
    def mod(self, other): return self % other
    def eq(self, other): return self == other
    def ne(self, other): return self != other
    def lt(self, other): return self < other
    def le(self, other): return self <= other
    def gt(self, other): return self > other
    def ge(self, other): return self >= other
    def not_(self): return ~self
    def neg(self): return -self

    def and_(self, *others):
        e = self
        for o in others:
            e = e & o
        return e

    def or_(self, *others):
        e = self
        for o in others:
            e = e | o
        return e

    # ---- one value at a time

    def abs(self): return self._op("abs")
    def sign(self): return self._op("sign")
    def floor(self): return self._op("floor")
    def ceil(self): return self._op("ceil")

    def truncate(self, decimals=0):
        if decimals != 0:
            raise UnsupportedError("truncate is only available with decimals=0")
        return self._op("truncate")

    def sqrt(self): return self._op("sqrt")
    def cbrt(self): return self._op("cbrt")
    def exp(self): return self._op("exp")
    def is_null(self): return self._op("is_null")
    def is_not_null(self): return self._op("is_not_null")
    def is_nan(self): return self._op("is_nan")
    def is_not_nan(self): return self._op("is_not_nan")
    def is_finite(self): return self._op("is_finite")
    def is_infinite(self): return self._op("is_infinite")

    def log(self, base=None):
        if base is not None:
            raise UnsupportedError("only the natural logarithm is available; divide by the logarithm of the base")
        return self._op("log")

    def round(self, decimals=0, mode="half_to_even"):
        return self._op("round", decimals, mode)

    def fill_null(self, value=None, strategy=None, limit=None):
        if strategy is not None or limit is not None:
            raise UnsupportedError("fill_null with strategy or limit is not available yet")
        if value is None:
            raise InvalidArgumentError("fill_null needs a value")
        return self._bin("fill_null", value)

    def fill_nan(self, value):
        return self._bin("fill_nan", value)

    def is_between(self, lower_bound, upper_bound, closed="both"):
        return self._op("is_between", _column(lower_bound)._node, _column(upper_bound)._node, closed)

    def is_in(self, other, *, nulls_equal=False):
        if isinstance(other, (Expr, str)) or nulls_equal:
            raise UnsupportedError("is_in takes a list of values, and nulls_equal=True is not available yet")
        return self._op("is_in", [_literal(v) for v in other])

    def clip(self, lower_bound=None, upper_bound=None):
        return self._op("clip", *[None if b is None else _node(b) for b in (lower_bound, upper_bound)])

    def cast(self, dtype, *, strict=True):
        return self._op("cast", T.parse(dtype).engine, bool(strict))

    # ---- aggregations

    def sum(self): return self._op("sum")
    def mean(self): return self._op("mean")
    def min(self): return self._op("min")
    def max(self): return self._op("max")
    def count(self): return self._op("count")
    def null_count(self): return self._op("null_count")
    def n_unique(self): return self._op("n_unique")
    def first(self): return self._op("first")
    def last(self): return self._op("last")
    def median(self): return self._op("median")

    def len(self):
        """Number of rows, with nulls, under the name of the column."""
        # `is_null().count()` counts every row and keeps the column in the expression, which names the result
        return self.is_null().count()

    def std(self, ddof=1):
        if ddof != 1:
            raise UnsupportedError("std is only available with ddof=1")
        return self._op("std")

    def quantile(self, quantile, interpolation="nearest"):
        return self._op("quantile", _literal(float(quantile))[2], interpolation)

    def over(self, *args, **kwargs):
        raise UnsupportedError("window expressions (over) are not available yet")

    @property
    def str(self): return _Str(self)

    @property
    def dt(self): return _Dt(self)


def _pattern(pattern, literal, what):
    if not isinstance(pattern, str):
        raise UnsupportedError(f"{what} takes a string, not {type(pattern).__name__}")
    if not literal and _REGEX & set(pattern):
        raise UnsupportedError(f"regular expressions are not available yet; pass literal=True to look for {pattern!r} as it is")
    return pattern


class _Str:
    """`.str`: text functions."""

    __slots__ = ("_e",)

    def __init__(self, e): self._e = e

    def len_chars(self): return self._e._op("str.len_chars")
    def len_bytes(self): return self._e._op("str.len_bytes")
    def to_lowercase(self): return self._e._op("str.to_lowercase")
    def to_uppercase(self): return self._e._op("str.to_uppercase")
    def starts_with(self, prefix): return self._e._op("str.starts_with", _pattern(prefix, True, "starts_with"))
    def ends_with(self, suffix): return self._e._op("str.ends_with", _pattern(suffix, True, "ends_with"))
    def slice(self, offset, length=None): return self._e._op("str.slice", offset, length)
    def head(self, n): return self._e._op("str.head", n)
    def tail(self, n): return self._e._op("str.tail", n)
    def strip_chars(self, characters=None): return self._e._op("str.strip_chars", characters)
    def strip_chars_start(self, characters=None): return self._e._op("str.strip_chars_start", characters)
    def strip_chars_end(self, characters=None): return self._e._op("str.strip_chars_end", characters)
    def strip_prefix(self, prefix): return self._e._op("str.strip_prefix", _pattern(prefix, True, "strip_prefix"))
    def strip_suffix(self, suffix): return self._e._op("str.strip_suffix", _pattern(suffix, True, "strip_suffix"))

    def contains(self, pattern, *, literal=False, strict=True):
        return self._e._op("str.contains", _pattern(pattern, literal, "contains"))

    def replace(self, pattern, value, *, literal=False, n=1):
        return self._e._op("str.replace", *self._replace(pattern, value, literal, "replace"), n)

    def replace_all(self, pattern, value, *, literal=False):
        return self._e._op("str.replace_all", *self._replace(pattern, value, literal, "replace_all"))

    @staticmethod
    def _replace(pattern, value, literal, what):
        pattern = _pattern(pattern, literal, what)
        if not isinstance(value, str):
            raise UnsupportedError(f"{what} takes a string as value, not {type(value).__name__}")
        if not literal and "$" in value:
            raise UnsupportedError("groups such as $1 are not available yet; pass literal=True to use the value as it is")
        return pattern, value


class _Dt:
    """`.dt`: parts of a date, a datetime or a time."""

    __slots__ = ("_e",)

    def __init__(self, e): self._e = e

    def truncate(self, every): return self._e._op("dt.truncate", every)
    def date(self): return self._e._op("dt.date")
    def time(self): return self._e._op("dt.time")

    def combine(self, time, time_unit="us"):
        """A `Datetime(time_unit)` with the days of this column and the time, rounded down to the unit."""
        if time_unit not in ("ms", "us", "ns"):
            raise ValueError(f"unknown time unit: {time_unit!r}; units: 'ms', 'us', 'ns'")
        return Expr([f"dt.combine_{time_unit}", self._e._node, _node(time)])

    def year(self): return self._e._op("dt.year")
    def quarter(self): return self._e._op("dt.quarter")
    def month(self): return self._e._op("dt.month")
    def day(self): return self._e._op("dt.day")
    def ordinal_day(self): return self._e._op("dt.ordinal_day")
    def weekday(self): return self._e._op("dt.weekday")
    def hour(self): return self._e._op("dt.hour")
    def minute(self): return self._e._op("dt.minute")
    def second(self): return self._e._op("dt.second")
    def millisecond(self): return self._e._op("dt.millisecond")
    def microsecond(self): return self._e._op("dt.microsecond")
    def nanosecond(self): return self._e._op("dt.nanosecond")


# ---- functions. From here on `len`, `all`, `min`, `max` and `sum` are ours; the ones of Python are in `_py`

def lit(value, dtype=None):
    """A constant."""
    if isinstance(value, Expr):
        return value
    e = Expr(_literal(value))
    return e if dtype is None else e.cast(dtype)


def col(name, *more):
    """A column by name. Several names, types, or `"*"` give one expression per column."""
    names = [*name, *more] if isinstance(name, (list, tuple)) else [name, *more]
    if _py.len(names) == 1 and isinstance(names[0], str):
        return all() if names[0] == "*" else Expr(["col", names[0]])
    if _py.all(isinstance(n, str) for n in names):
        return Expr(["many", "names", [[n] for n in names]])
    return Expr(["many", "types", [[T.parse(t).engine] for t in names]])


def all():
    """Every column."""
    return Expr(["many", "except", []])


def exclude(*names):
    """Every column except these."""
    return Expr(["many", "except", [[n] for x in names for n in ([x] if isinstance(x, str) else x)]])


def len():
    """Number of rows."""
    return Expr(["len"])


def _agg(op):
    def f(*names): return getattr(col(*names), op)()
    f.__name__ = f.__qualname__ = op
    f.__doc__ = f"Same as `col(...).{op}()`."
    return f


sum = _agg("sum")
mean = _agg("mean")
min = _agg("min")
max = _agg("max")
first = _agg("first")
last = _agg("last")
count = _agg("count")
n_unique = _agg("n_unique")
median = _agg("median")


def coalesce(exprs, *more):
    """The first value that is not null. Strings are names of columns."""
    xs = [_column(x) for x in [*(exprs if isinstance(exprs, (list, tuple)) else [exprs]), *more]]
    e = xs[0]
    for x in xs[1:]:
        e = Expr(["fill_null", e._node, x._node], e._name)
    return e


def conditions(predicates, constraints):
    """The arguments of `filter` and `when` as one expression."""
    flat = [p for x in predicates for p in (x if isinstance(x, (list, tuple)) else [x])]
    es = [_column(p) for p in flat] + [col(k) == v for k, v in constraints.items()]
    if not es:
        raise TypeError("at least one condition is needed")
    return es[0].and_(*es[1:])


class When:
    """`when(...)`, waiting for `.then(...)`."""

    def __init__(self, done, condition):
        self._done, self._condition = done, condition

    def then(self, statement):
        """The value where the condition is true. A string is the name of a column; use `lit` for text."""
        return Then([*self._done, (self._condition, _column(statement))])


class Then(Expr):
    """`when(...).then(...)`: null where no condition is true, until `otherwise`."""

    __slots__ = ("_cases",)

    def __init__(self, cases):
        self._cases = cases
        e = self._build(Expr(["lit", "null"]))
        super().__init__(e._node, e._name)

    def _build(self, last):
        node = last._node
        for c, v in reversed(self._cases):
            node = ["cond", c._node, v._node, node]
        return Expr(node, self._cases[0][1]._name)

    def when(self, *predicates, **constraints):
        return When(self._cases, conditions(predicates, constraints))

    def otherwise(self, statement):
        return self._build(_column(statement))


def when(*predicates, **constraints):
    """`when(condition).then(value).otherwise(other)`."""
    return When([], conditions(predicates, constraints))


# ---- from expressions to named columns

def _find_many(node):
    if isinstance(node, list) and node:
        if node[0] == "many":
            return node
        if node[0] not in ("col", "lit"):
            for x in node[1:]:
                found = _find_many(x)
                if found:
                    return found
    return None


def _replace(node, many, name):
    if node == many:
        return ["col", name]
    if isinstance(node, list) and node and node[0] not in ("col", "lit"):
        return [_replace(x, many, name) for x in node]
    return node


def _expand(e, schema, skip):
    many = _find_many(e._node)
    if many is None:
        return [[e._name or _leaf(e._node), e._node]]
    names = [x[0] for x in many[2]]
    if many[1] == "except":
        names = [c for c in schema if c not in names and c not in skip]
    elif many[1] == "types":
        names = [c for c, t in schema.items() if t.engine in names and c not in skip]
    return [pair for n in names for pair in _expand(Expr(_replace(e._node, many, n), e._name), schema, skip)]


def named(exprs, more, schema, skip=()):
    """The arguments of `select`, `with_columns` and `agg` as pairs of name and JSON."""
    out = []
    for x in exprs:
        for y in x if isinstance(x, (list, tuple)) or hasattr(x, "__next__") else [x]:
            out += _expand(_column(y), schema, skip)
    return out + [[k, _column(v)._node] for k, v in more.items()]


# ---- text form

_INFIX = {"+", "-", "*", "/", "//", "%", "==", "!=", "<", "<=", ">", ">=", "and", "or"}


def _show(n):
    if not isinstance(n, list):
        return repr(n)
    if not n or isinstance(n[0], list):
        return "[" + ", ".join(map(_show, n)) + "]"
    op = n[0]
    if op == "col":
        return f'col("{n[1]}")'
    if op == "many":
        return f"columns({n[1]}: {', '.join(x[0] for x in n[2])})"
    if op == "lit":
        if n[1] == "null":
            return "null"
        if n[1] == "float":
            return repr(_struct.unpack("<d", _struct.pack("<Q", int(n[2])))[0])
        return repr(n[2]) if n[1] == "utf8" else str(n[2]) if n[1] in ("int", "bool") else f"{n[1]}({n[2]})"
    if op in _INFIX:
        return f"({_show(n[1])} {op} {_show(n[2])})"
    if op == "not":
        return f"~{_show(n[1])}"
    if op == "cond":
        return f"when({_show(n[1])}).then({_show(n[2])}).otherwise({_show(n[3])})"
    if op == "len":
        return "len()"
    return f"{_show(n[1])}.{op}({', '.join(map(_show, n[2:]))})"
