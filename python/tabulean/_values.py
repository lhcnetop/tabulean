"""Python values to the buffers of a column and back, so that `from_dict` and `to_dict` need no other package."""

import array
import datetime as dt
import decimal
import itertools
import sys

from . import datatypes as T

EPOCH = dt.datetime(1970, 1, 1)
EPOCH_DAY = dt.date(1970, 1, 1).toordinal()
_US = dt.timedelta(microseconds=1)

# the code in `array` of the types with a fixed width
_CODE = {"int8": "b", "int16": "h", "uint8": "B", "uint16": "H", "uint32": "I", "uint64": "Q", "int32": "i", "int64": "q", "float32": "f", "float64": "d",
         "date": "i", "timestamp": "q", "timestamp_ms": "q", "timestamp_ns": "q", "time": "q"}

# a datetime in the unit of the column, rounded down, and back; Python has microseconds
_TICKS = {"timestamp": lambda v: (v - EPOCH) // _US, "timestamp_ms": lambda v: (v - EPOCH) // (1000 * _US),
          "timestamp_ns": lambda v: (v - EPOCH) // _US * 1000, "time": lambda v: nanos(v)}
_SHOW = {"timestamp": lambda v: EPOCH + dt.timedelta(microseconds=v), "timestamp_ms": lambda v: EPOCH + dt.timedelta(milliseconds=v),
         "timestamp_ns": lambda v: EPOCH + dt.timedelta(microseconds=v // 1000), "date": lambda v: dt.date.fromordinal(v + EPOCH_DAY),
         "time": lambda v: dt.time(v // 3600000000000, v // 60000000000 % 60, v // 1000000000 % 60, v // 1000 % 1000000)}


def nanos(t):
    """Nanoseconds since midnight of a `datetime.time`."""
    if t.tzinfo is not None:
        raise ValueError("times with a time zone are not supported")
    return ((t.hour * 60 + t.minute) * 60 + t.second) * 1000000000 + t.microsecond * 1000


# enough digits for any value that gets here, whatever the context of the caller
_EXACT = decimal.Context(prec=60, Emax=decimal.MAX_EMAX, Emin=decimal.MIN_EMIN, traps=[decimal.InvalidOperation])


def units(v, scale):
    """A `decimal.Decimal` or an integer as a number of units of 10**-scale; None if it has digits after that."""
    if isinstance(v, decimal.Decimal):
        sign, digits, exp = v.as_tuple()
        n = int("".join(map(str, digits)))
        if not isinstance(exp, int):
            raise ValueError(f"{v} is not a finite number")
        if not n:
            return 0
        if abs(exp) > 1000:
            return None if exp < 0 else 1 << 64
        n, exp = -n if sign else n, exp + scale
    else:
        n, exp = v, scale
    if exp >= 0:
        return n * 10 ** exp
    q, r = divmod(n, 10 ** -exp)
    return None if r else q


def digits(v):
    """Precision and scale of the smallest type that holds the `decimal.Decimal`, with the zeros that it was written with."""
    _, ds, exp = v.as_tuple()
    if not isinstance(exp, int):
        raise ValueError(f"{v} is not a finite number")
    scale = max(0, -exp)
    return max(1, scale, len(ds) + max(0, exp)), scale


def _bits(flags):
    """One bit per item, the first in the lowest bit."""
    if not flags:
        return b""
    return int("".join(["1" if f else "0" for f in flags])[::-1], 2).to_bytes((len(flags) + 7) // 8, "little")


def _unbits(data, n):
    # the extra bit on top keeps the zeros on the left
    return [c == "1" for c in reversed(bin(int.from_bytes(data, "little") | 1 << 8 * len(data))[3:])][:n]


def _pack(code, values):
    a = array.array(code, values)
    if sys.byteorder == "big":
        a.byteswap()
    return a.tobytes()


def _unpack(code, data):
    a = array.array(code)
    a.frombytes(data)
    if sys.byteorder == "big":
        a.byteswap()
    return a


def request(columns):
    """The request `put` and its buffers. `columns`: list of (name, type, values), where `column` has already checked the values."""
    rows, pieces, out = len(columns[0][2]), [], []

    def buffer(b):
        pieces.append(b)
        return len(pieces) - 1
    for name, t, values in columns:
        valid, kind = None, t.engine
        if None in values:
            valid = buffer(_bits([v is not None for v in values]))
        own, data = [], None
        if kind == "bool":
            layout, own = "bits", [buffer(_bits(values))]
        elif kind == "utf8":
            layout, texts = "large_text", [b"" if v is None else v.encode("utf-8") for v in values]
            own = [buffer(_pack("q", itertools.accumulate(map(len, texts), initial=0)))]
            data = buffer(b"".join(texts))
        else:
            layout = "fixed"
            if t.precision is not None:
                values = [0 if v is None else units(v, t.scale) for v in values]
            if t.precision is not None and t.precision > 18:
                # 16 bytes for each value, as in Arrow
                layout, data = "wide", buffer(b"".join(v.to_bytes(16, "little", signed=True) for v in values))
            elif kind in _TICKS:
                ticks = _TICKS[kind]
                values = [0 if v is None else ticks(v) for v in values]
            elif kind == "date":
                values = [0 if v is None else v.toordinal() - EPOCH_DAY for v in values]
            elif valid is not None:
                values = [0 if v is None else v for v in values]
            if layout == "fixed":
                data = buffer(_pack(_CODE.get(kind, "q"), values))
        out.append({"name": name, "type": kind, "layout": layout, "values": data,
                    "parts": [{"rows": rows, "bit": 0, "valid": valid, "buffers": own}]})
    return {"rows": rows, "columns": out, "buffers": [len(b) for b in pieces]}, pieces


def _values(t, n, offsets, data):
    """The `n` values of a column. Those of the null rows are any value."""
    if t.engine == "bool":
        return _unbits(data, n)
    if t.engine == "utf8":
        at = _unpack("i", offsets)
        data = bytes(data)
        return [str(data[a:b], "utf-8") for a, b in zip(at, at[1:])]
    if t.precision is not None and t.precision > 18:
        data = bytes(data)
        return [int.from_bytes(data[i:i + 16], "little", signed=True) for i in range(0, 16 * n, 16)]
    if t.precision is not None:
        # 16 bytes for each value, and it fits in the first 8
        return _unpack("q", data)[::2]
    return _unpack(_CODE[t.engine], data)


def read(schema, result, buffers):
    """The columns as lists. `result` is what the engine says of an output, and `buffers` an iterator over the data."""
    out, n = {}, result["rows"]
    for (name, t), (_, valid, offsets, _) in zip(schema.items(), result["columns"]):
        valid = None if valid is None else _unbits(next(buffers), n)
        offsets = None if offsets is None else next(buffers)
        values = _values(t, n, offsets, next(buffers))
        show = _SHOW.get(t.engine)
        if t.precision is not None:
            def show(v, exp=-t.scale):
                return decimal.Decimal(v).scaleb(exp, _EXACT)
        try:
            if show is not None:
                values = [show(v) if ok else None for v, ok in zip(values, itertools.repeat(True) if valid is None else valid)]
            elif valid is not None:
                values = [v if ok else None for v, ok in zip(values, valid)]
            else:
                values = list(values)
        except (OverflowError, ValueError):
            if t.engine == "time":
                raise OverflowError(f"column {name!r} has a time outside the day") from None
            raise OverflowError("a date is outside the years 1 to 9999, the ones that Python can represent") from None
        out[name] = values
    return out


# ---- Python values to a column

def infer(name, values):
    """The type of a list of Python values."""
    found = set()
    for k in set(map(type, values)):
        if k is type(None):
            continue
        if issubclass(k, bool) or k.__module__ == "numpy" and k.__name__ in ("bool_", "bool"):
            found.add(T.Boolean)
        elif issubclass(k, dt.datetime):
            found.add(T.Datetime)
        elif issubclass(k, dt.date):
            found.add(T.Date)
        elif issubclass(k, dt.time):
            found.add(T.Time)
        elif issubclass(k, decimal.Decimal):
            found.add("decimal")
        elif issubclass(k, str):
            found.add(T.String)
        elif issubclass(k, float) or k.__module__ == "numpy" and k.__name__.startswith("float"):
            found.add(T.Float64)
        elif hasattr(k, "__index__"):
            found.add(T.Int64)
        else:
            raise TypeError(f"column {name!r}: values of type {k.__name__} are not supported")
    if "decimal" in found:
        if len(found) > 1:
            raise TypeError(f"column {name!r} mixes decimals and other types; pass its type in schema")
        try:
            scale = max(digits(v)[1] for v in values if v is not None)
        except ValueError as e:
            raise ValueError(f"column {name!r}: {e}") from None
        if scale > 38:
            raise T.UnsupportedError(f"column {name!r} has {scale} digits after the point; decimals are limited to 38 digits")
        # as in polars
        return T.Decimal(38, scale)
    if found == {T.Int64, T.Float64}:
        return T.Float64
    if len(found) > 1:
        raise TypeError(f"column {name!r} mixes types: {', '.join(sorted(t.name for t in found))}")
    if not found:
        raise TypeError(f"column {name!r} has no values to infer a type from; pass it in schema, "
                        f"for example schema={{{name!r}: tabulean.Int64}}")
    return found.pop()


def _whole(v):
    if isinstance(v, bool):
        raise TypeError
    return v.__index__()


def _number(v):
    if isinstance(v, (str, bool)):
        raise TypeError
    return float(v)


def _flag(v):
    if isinstance(v, (int, float, str)) and not isinstance(v, bool):
        raise TypeError
    return bool(v)


def _text(v):
    if not isinstance(v, str):
        raise TypeError
    v.encode("utf-8")
    return v


def _day(v):
    if isinstance(v, dt.datetime) or not isinstance(v, dt.date):
        raise TypeError
    return v


def _instant(v):
    if not isinstance(v, dt.datetime):
        raise TypeError
    if v.tzinfo is not None:
        raise ValueError("datetimes with a time zone are not supported; convert them first, for example to UTC without tzinfo")
    return v


def _clock(v):
    if not isinstance(v, dt.time):
        raise TypeError
    nanos(v)
    return v


def _instant_ns(v):
    v = _instant(v)
    if not -1 << 63 <= _TICKS["timestamp_ns"](v) < 1 << 63:
        raise ValueError(f"{v} does not fit in Datetime('ns'), which goes from 1677-09-21 to 2262-04-11")
    return v


def _decimal(v):
    if not isinstance(v, decimal.Decimal):
        return _whole(v)
    if not v.is_finite():
        raise ValueError(f"{v} is not a finite number")
    return v


_CHECK = {"bool": _flag, "int8": _whole, "int16": _whole, "uint8": _whole, "uint16": _whole, "uint32": _whole, "uint64": _whole, "int32": _whole, "int64": _whole, "float32": _number, "float64": _number, "utf8": _text,
          "date": _day, "timestamp": _instant, "timestamp_ms": _instant, "timestamp_ns": _instant_ns, "time": _clock}
# the values that fit: from the first to the one before the second
_LIMIT = {"int8": (-1 << 7, 1 << 7), "int16": (-1 << 15, 1 << 15), "uint8": (0, 1 << 8), "uint16": (0, 1 << 16), "uint32": (0, 1 << 32), "uint64": (0, 1 << 64),
          "int32": (-1 << 31, 1 << 31), "int64": (-1 << 63, 1 << 63)}


def column(name, values, t):
    """The values with the Python type of the column, or an error that names the column and the value."""
    check, limit, out = _CHECK.get(t.engine, _decimal), _LIMIT.get(t.engine), []
    for v in values:
        if v is not None:
            try:
                w = check(v)
            except UnicodeEncodeError:
                raise ValueError(f"column {name!r}: {v!r} is not valid Unicode text") from None
            except (TypeError, AttributeError):
                raise TypeError(f"column {name!r} is {t.name} and got {v!r}, of type {type(v).__name__}") from None
            except ValueError as e:
                raise ValueError(f"column {name!r}: {e}") from None
            if t.precision is not None:
                n = units(w, t.scale)
                if n is None or abs(n) >= 10 ** t.precision:
                    raise OverflowError(f"column {name!r}: {v} does not fit in {t.name}")
            if limit is not None and not limit[0] <= w < limit[1]:
                raise OverflowError(f"column {name!r}: {v} does not fit in {t.name}")
            v = w
        out.append(v)
    return out
