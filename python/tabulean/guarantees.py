"""Cases and assumptions: which rows fall in no case, known before any data arrives.

Nothing is decided here. The engine reads the conditions with the same code that runs `filter`, and answers with what it proved."""

from . import _values, expr as E
from ._engine import engine
from .datatypes import parse


def schema(**columns):
    """Names and types of columns, as in `DataFrame.schema`: `schema(amount=tb.Int64, date=tb.Date)`."""
    return {name: parse(t) for name, t in columns.items()}


def _types(schema):
    if not hasattr(schema, "items"):
        raise TypeError(f"expected a schema, such as tb.schema(amount=tb.Int64) or df.schema, got {type(schema).__name__}")
    return {name: parse(t) for name, t in schema.items()}


def _conditions(xs):
    """The assumptions, given as one expression or as a list."""
    xs = [xs] if isinstance(xs, (E.Expr, str)) else [] if xs is None else xs
    return [E._column(x)._node for x in xs]


class Cases:
    """Named conditions, in order: a row belongs to the first one that is true. A null condition is not true."""

    __slots__ = ("_cases",)

    def __init__(self, conditions):
        if not conditions:
            raise TypeError("at least one case is needed")
        self._cases = {name: E._column(c) for name, c in conditions.items()}

    @property
    def names(self):
        return list(self._cases)

    def __repr__(self):
        return "cases(" + "".join(f"\n    {name} = {c!r}," for name, c in self._cases.items()) + "\n)"

    def check(self, schema, *, assuming=()):
        """Looks for rows that meet the assumptions and fall in no case. It uses only the names and types of the columns."""
        types = _types(schema)
        r, data, places = engine.exchange(
            "cases", schema=[[name, t.engine] for name, t in types.items()], assumptions=_conditions(assuming),
            cases=[[name, c._node] for name, c in self._cases.items()])
        return CaseReport(r, types, data, places)


def cases(**conditions):
    """Names each case of a pipeline: `cases(charge=tb.col("amount") > 0, refund=tb.col("amount") < 0)`."""
    return Cases(conditions)


class Gap:
    """Rows that fall in no case. `region` describes them. If `whole`, every row of the region that meets the assumptions is a gap."""

    __slots__ = ("region", "whole", "_example")

    def __init__(self, region, whole, example):
        self.region, self.whole, self._example = region, whole, example

    @property
    def example(self):
        """A row of the region as a dict, or None if the engine found none. An example with a date that Python cannot represent is an
        `OverflowError`; `print` the report to see it."""
        if self._example is None:
            return None
        schema, result, buffers = self._example
        return {name: values[0] for name, values in _values.read(schema, result, iter(buffers)).items()}

    def __repr__(self):
        return self.region


class Unreachable:
    """A case that takes no row. `because` has the assumptions that rule it out, and `earlier` the cases before it that take its rows."""

    __slots__ = ("case", "because", "earlier")

    def __init__(self, case, because, earlier):
        self.case, self.because, self.earlier = case, because, earlier

    def __repr__(self):
        return self.case


class CaseReport:
    """The answer of `Cases.check`. `print` it to read it.

    `answer` is `"complete"`, `"missing"`, `"possibly missing"` or `"contradictory assumptions"`."""

    __slots__ = ("answer", "missing", "possibly_missing", "unreachable", "contradiction", "_text")

    def __init__(self, r, schema, data, places):
        self.answer, self._text = r["answer"], r["text"]
        view, places = memoryview(data or b""), iter(places)
        gaps = []
        for g in r.get("gaps", ()):
            example = g.get("example")
            if example is not None:
                buffers = [view[at:at + size] for at, size in (next(places) for _ in range(example["buffers"]))]
                example = schema, example, buffers
            gaps.append(Gap(g["region"], g["whole"], example))
        self.missing = [g for g in gaps if g._example is not None]
        self.possibly_missing = [g for g in gaps if g._example is None]
        self.unreachable = [Unreachable(**u) for u in r.get("unreachable", ())]
        # the assumptions that no row meets together
        self.contradiction = r.get("contradiction", [])

    @property
    def complete(self):
        """Is it proved that every row that meets the assumptions falls in a case?"""
        return self.answer == "complete"

    def __bool__(self):
        raise TypeError("the truth value of a report is ambiguous; use report.complete")

    def __repr__(self):
        return self._text
