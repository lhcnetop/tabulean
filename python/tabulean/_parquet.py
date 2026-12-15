"""A small Parquet writer and reader in pure Python, so that `from_dict` and `to_dict` need no other package.

It writes and reads only what travels between Python and the engine: flat columns, PLAIN, uncompressed, data pages V1.
The files of the user are always read and written by the engine."""

import array
import datetime as dt
import struct
import sys

from . import datatypes as T
from .exceptions import ParquetError

MAGIC = b"PAR1"
GROUP = 1 << 20  # rows per row group
EPOCH = dt.datetime(1970, 1, 1)
EPOCH_DAY = dt.date(1970, 1, 1).toordinal()
_US = dt.timedelta(microseconds=1)

# physical type, ConvertedType, array code
_PHYS = {"bool": (0, None, None), "int32": (1, None, "i"), "int64": (2, None, "q"), "float32": (4, None, "f"),
         "float64": (5, None, "d"), "utf8": (6, 0, None), "date": (1, 6, "i"), "timestamp": (2, 10, "q")}


# ---- Thrift, compact protocol. To write, a struct is a list of (field, type, value); read, a dict by field

I32, I64, BIN, LIST, STRUCT = 5, 6, 8, 9, 12


def _varint(n):
    out = bytearray()
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    out.append(n)
    return bytes(out)


def _value(kind, v):
    if kind in (I32, I64):
        return _varint(v << 1 if v >= 0 else (-v << 1) - 1)
    if kind == BIN:
        return _varint(len(v)) + v
    if kind == LIST:
        elem, xs = v
        head = bytes([len(xs) << 4 | elem]) if len(xs) < 15 else bytes([0xF0 | elem]) + _varint(len(xs))
        return head + b"".join([_value(elem, x) for x in xs])
    out, last = bytearray(), 0
    for field, k, x in v:
        if x is not None:
            out += bytes([field - last << 4 | k]) + _value(k, x)
            last = field
    return bytes(out) + b"\0"


class _Reader:
    def __init__(self, data, pos=0):
        self.data, self.pos = data, pos

    def varint(self):
        n = shift = 0
        while True:
            b = self.data[self.pos]
            self.pos += 1
            n |= (b & 127) << shift
            if b < 128:
                return n
            shift += 7

    def zigzag(self):
        n = self.varint()
        return n >> 1 ^ -(n & 1)

    def value(self, kind):
        if kind in (1, 2):
            return kind == 1
        if kind == 3:
            self.pos += 1
            return self.data[self.pos - 1]
        if kind in (4, I32, I64):
            return self.zigzag()
        if kind == 7:
            self.pos += 8
            return None
        if kind == BIN:
            n = self.varint()
            self.pos += n
            return bytes(self.data[self.pos - n:self.pos])
        if kind in (LIST, 10):
            b = self.data[self.pos]
            self.pos += 1
            n = b >> 4 if b >> 4 < 15 else self.varint()
            # a list of booleans has one byte each
            return [self.value(3 if b & 15 in (1, 2) else b & 15) for _ in range(n)]
        if kind == STRUCT:
            return self.struct()
        raise ParquetError(f"unexpected Thrift type {kind}")

    def struct(self):
        out, last = {}, 0
        while True:
            b = self.data[self.pos]
            self.pos += 1
            if b == 0:
                return out
            last = last + (b >> 4) if b >> 4 else self.zigzag()
            out[last] = self.value(b & 15)


# ---- writing

def _bits(flags):
    """One bit per item, the first in the lowest bit."""
    if not flags:
        return b""
    return int("".join(["1" if f else "0" for f in flags])[::-1], 2).to_bytes((len(flags) + 7) // 8, "little")


def _levels(valid, n):
    if valid is None:
        body = _varint(n << 1) + b"\1"
    else:
        body = _varint((n + 7) // 8 << 1 | 1) + _bits(valid)
    return struct.pack("<I", len(body)) + body


def _plain(values, t):
    if t.engine == "bool":
        return _bits(values)
    if t.engine == "utf8":
        out = []
        for s in values:
            b = s.encode("utf-8")
            out.append(len(b).to_bytes(4, "little"))
            out.append(b)
        return b"".join(out)
    if t.engine == "timestamp":
        values = [(v - EPOCH) // _US for v in values]
    elif t.engine == "date":
        values = [v.toordinal() - EPOCH_DAY for v in values]
    a = array.array(_PHYS[t.engine][2], values)
    if sys.byteorder == "big":
        a.byteswap()
    return a.tobytes()


def write(path, columns):
    """`columns`: list of (name, type, values), where `column` has already checked the values."""
    rows = len(columns[0][2])
    groups = []
    with open(path, "wb") as f:
        f.write(MAGIC)
        for start in range(0, rows, GROUP):
            n = min(GROUP, rows - start)
            chunks, size = [], 0
            for name, t, values in columns:
                part, valid = values[start:start + n], None
                if None in part:
                    valid = [v is not None for v in part]
                    part = [v for v in part if v is not None]
                body = _levels(valid, n) + _plain(part, t)
                if len(body) >= 1 << 31:
                    raise ValueError(f"column {name!r} has more than 2 GB in {n} rows")
                page = [(1, I32, n), (2, I32, 0), (3, I32, 3), (4, I32, 3)]
                header = _value(STRUCT, [(1, I32, 0), (2, I32, len(body)), (3, I32, len(body)), (5, STRUCT, page)])
                offset, total = f.tell(), len(header) + len(body)
                f.write(header)
                f.write(body)
                size += total
                chunks.append([(2, I64, offset), (3, STRUCT, [
                    (1, I32, _PHYS[t.engine][0]), (2, LIST, (I32, [0, 3])), (3, LIST, (BIN, [name.encode("utf-8")])), (4, I32, 0),
                    (5, I64, n), (6, I64, total), (7, I64, total), (9, I64, offset)])])
            groups.append([(1, LIST, (STRUCT, chunks)), (2, I64, size), (3, I64, n)])
        schema = [[(4, BIN, b"schema"), (5, I32, len(columns))]]
        for name, t, _ in columns:
            physical, converted, _ = _PHYS[t.engine]
            schema.append([(1, I32, physical), (3, I32, 1), (4, BIN, name.encode("utf-8")), (6, I32, converted)])
        footer = _value(STRUCT, [(1, I32, 1), (2, LIST, (STRUCT, schema)), (3, I64, rows), (4, LIST, (STRUCT, groups)),
                                 (6, BIN, b"tabulean")])
        f.write(footer + struct.pack("<I", len(footer)) + MAGIC)


# ---- reading

def footer_only(path):
    """A Parquet file with the footer of `path` and no data: enough to know the columns of a large file."""
    with open(path, "rb") as f:
        f.seek(0, 2)
        size = f.tell()
        f.seek(max(size - 8, 0))
        tail = f.read(8)
        n = int.from_bytes(tail[:4], "little")
        if size < 12 or tail[4:] != MAGIC or n > size - 12:
            raise ParquetError(f"{path} is not a Parquet file")
        f.seek(size - 8 - n)
        return MAGIC + f.read(n) + tail


def _unbits(data, n):
    # the extra bit on top keeps the zeros on the left
    return [c == "1" for c in reversed(bin(int.from_bytes(data, "little") | 1 << 8 * len(data))[3:])][:n]


def _read_levels(data, n):
    r, out = _Reader(data), []
    while len(out) < n:
        h = r.varint()
        if h & 1:
            out += _unbits(data[r.pos:r.pos + (h >> 1)], 8 * (h >> 1))
            r.pos += h >> 1
        else:
            out += [data[r.pos] == 1] * (h >> 1)
            r.pos += 1
    return out[:n]


def _values(data, pos, n, t):
    if t.engine == "bool":
        return _unbits(data[pos:pos + (n + 7) // 8], n)
    if t.engine == "utf8":
        out = []
        for _ in range(n):
            size = int.from_bytes(data[pos:pos + 4], "little")
            pos += 4 + size
            out.append(str(data[pos - size:pos], "utf-8"))
        return out
    a = array.array(_PHYS[t.engine][2])
    a.frombytes(data[pos:pos + n * a.itemsize])
    if sys.byteorder == "big":
        a.byteswap()
    try:
        if t.engine == "timestamp":
            return [EPOCH + dt.timedelta(microseconds=v) for v in a]
        if t.engine == "date":
            return [dt.date.fromordinal(v + EPOCH_DAY) for v in a]
    except (OverflowError, ValueError):
        raise OverflowError("a date is outside the years 1 to 9999, the ones that Python can represent") from None
    return a.tolist()


def read(path, schema):
    with open(path, "rb") as f:
        return parse(f.read(), schema)


def parse(data, schema):
    """The columns of a file written here, or by the engine with `"compression": "uncompressed"` and `"dictionary": false`."""
    data = memoryview(data)
    n = int.from_bytes(data[-8:-4], "little")
    meta = _Reader(data, len(data) - 8 - n).struct()
    types = list(schema.values())
    repetition = [e.get(3) for e in meta[2][1:]]
    out = [[] for _ in types]
    for group in meta.get(4, []):
        for k, chunk in enumerate(group[1]):
            info = chunk[3]
            if info[4] != 0:
                raise ParquetError("internal error: the engine wrote a compressed file")
            left, r = info[5], _Reader(data, info[9])
            while left > 0:
                head = r.struct()
                page = head[5]
                if page[2] != 0:
                    raise ParquetError(f"internal error: unexpected page encoding {page[2]}")
                count, pos, valid = page[1], r.pos, None
                if repetition[k] == 1:
                    size = int.from_bytes(data[pos:pos + 4], "little")
                    valid = _read_levels(data[pos + 4:pos + 4 + size], count)
                    pos += 4 + size
                if valid is None or all(valid):
                    out[k] += _values(data, pos, count, types[k])
                else:
                    values = iter(_values(data, pos, sum(valid), types[k]))
                    out[k] += [next(values) if v else None for v in valid]
                r.pos += head[3]
                left -= count
    return dict(zip(schema, out))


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
        elif issubclass(k, str):
            found.add(T.String)
        elif issubclass(k, float) or k.__module__ == "numpy" and k.__name__.startswith("float"):
            found.add(T.Float64)
        elif hasattr(k, "__index__"):
            found.add(T.Int64)
        else:
            raise TypeError(f"column {name!r}: values of type {k.__name__} are not supported")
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


_CHECK = {"bool": _flag, "int32": _whole, "int64": _whole, "float32": _number, "float64": _number, "utf8": _text,
          "date": _day, "timestamp": _instant}
_LIMIT = {"int32": 1 << 31, "int64": 1 << 63}


def column(name, values, t):
    """The values with the Python type of the column, or an error that names the column and the value."""
    check, limit, out = _CHECK[t.engine], _LIMIT.get(t.engine), []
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
            if limit is not None and not -limit <= w < limit:
                raise OverflowError(f"column {name!r}: {v} does not fit in {t.name}")
            v = w
        out.append(v)
    return out
