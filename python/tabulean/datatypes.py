"""Column types."""

import datetime as _dt

from .exceptions import UnsupportedError


class DataType:
    """A column type. The instances below and the ones that `Decimal` gives are the only ones."""

    __slots__ = ("name", "engine", "precision", "scale")

    def __init__(self, name, engine, precision=None, scale=None):
        self.name = name
        self.engine = engine
        # of a `Decimal`; None for the other types
        self.precision = precision
        self.scale = scale

    def __repr__(self):
        return self.name

    def __call__(self, time_unit="us", time_zone=None):
        # `Datetime("us")`, as in polars
        if self.engine != "timestamp":
            raise TypeError(f"{self.name} takes no arguments")
        if time_zone is not None:
            raise UnsupportedError("Datetime with a time zone is not supported")
        if time_unit not in _UNITS:
            raise ValueError(f"unknown time unit: {time_unit!r}; units: {', '.join(map(repr, _UNITS))}")
        return _UNITS[time_unit]

    def __reduce__(self):
        if self.precision is not None:
            return Decimal, (self.precision, self.scale)
        return (Datetime, (self.unit,)) if self.unit in ("ms", "ns") else self.name

    @property
    def unit(self):
        """The time unit of a `Datetime`; None for the other types."""
        return next((u for u, t in _UNITS.items() if t is self), None)


Boolean = DataType("Boolean", "bool")
Int8 = DataType("Int8", "int8")
Int16 = DataType("Int16", "int16")
Int32 = DataType("Int32", "int32")
Int64 = DataType("Int64", "int64")
UInt8 = DataType("UInt8", "uint8")
UInt16 = DataType("UInt16", "uint16")
UInt32 = DataType("UInt32", "uint32")
UInt64 = DataType("UInt64", "uint64")
Float32 = DataType("Float32", "float32")
Float64 = DataType("Float64", "float64")
String = DataType("String", "utf8")
Utf8 = String
Date = DataType("Date", "date")
Time = DataType("Time", "time")
Datetime = DataType("Datetime", "timestamp")
_UNITS = {"ms": DataType("Datetime('ms')", "timestamp_ms"), "us": Datetime, "ns": DataType("Datetime('ns')", "timestamp_ns")}

BY_ENGINE = {t.engine: t for t in (
    Boolean, Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64, Float32, Float64, String, Date, Time, *_UNITS.values())}
_DECIMALS = {}


def Decimal(precision=18, scale=0):
    """Exact decimals with `precision` digits, up to 38, `scale` of them after the point. Up to 18 digits a value takes 8 bytes,
    and 16 above that. `+`, `-`, `*` and `sum` give `Decimal(38, s)`, as in polars."""
    p, s = precision, scale
    if not all(isinstance(x, int) and not isinstance(x, bool) for x in (p, s)):
        raise TypeError(f"Decimal takes two integers, got {p!r} and {s!r}")
    if not (0 < p <= 38 and 0 <= s <= p):
        raise ValueError(f"Decimal({p}, {s}): the precision goes from 1 to 38, and the scale from 0 to the precision")
    # one object for each type, so that equal types are the same object
    return _DECIMALS.setdefault((p, s), DataType(f"Decimal({p}, {s})", f"decimal({p},{s})", p, s))


def by_engine(name):
    """The type that the engine calls `name`."""
    if name.startswith("decimal("):
        return Decimal(*map(int, name[8:-1].split(",")))
    return BY_ENGINE[name]


_PYTHON = {bool: Boolean, int: Int64, float: Float64, str: String, _dt.date: Date, _dt.datetime: Datetime, _dt.time: Time}


def parse(t):
    """A type given as `tabulean.Int64` or as a Python type."""
    if isinstance(t, DataType):
        return t
    if isinstance(t, type) and t in _PYTHON:
        return _PYTHON[t]
    raise TypeError(f"expected a tabulean type, got {t!r}; types: {', '.join(x.name for x in BY_ENGINE.values())}, Decimal(precision, scale)")
