"""Tables of other libraries, as Arrow buffers in memory.

In: the Arrow C stream (`__arrow_c_stream__`), which polars, pyarrow and others have, read with ctypes. The buffers go to the
engine as they are, without a copy in Python. Out: the buffers of the engine inside an Arrow IPC stream, which polars and pyarrow
read. https://arrow.apache.org/docs/format/CStreamInterface.html and https://arrow.apache.org/docs/format/IPC.html"""

import array
import ctypes as C
import struct

from .exceptions import InvalidArgumentError, UnsupportedError

# ---- the types that travel, in one place: name in the engine -> bytes per value (None: bits or text), type in the IPC metadata.
# a type in the metadata is (number in `Schema.fbs`, its fields)
TYPES = {
    "bool": (None, (6, [])),
    "int8": (1, (2, [("i", 8), ("b", 1)])),
    "int16": (2, (2, [("i", 16), ("b", 1)])),
    "uint8": (1, (2, [("i", 8), ("b", 0)])),
    "uint16": (2, (2, [("i", 16), ("b", 0)])),
    "uint32": (4, (2, [("i", 32), ("b", 0)])),
    "uint64": (8, (2, [("i", 64), ("b", 0)])),
    "int32": (4, (2, [("i", 32), ("b", 1)])),
    "int64": (8, (2, [("i", 64), ("b", 1)])),
    "float32": (4, (3, [("h", 1)])),
    "float64": (8, (3, [("h", 2)])),
    "utf8": (None, (5, [])),
    "date": (4, (8, [("h", 0)])),
    "timestamp": (8, (10, [("h", 2)])),
    "timestamp_ms": (8, (10, [("h", 1)])),
    "timestamp_ns": (8, (10, [("h", 3)])),
    "time": (8, (9, [("h", 3), ("i", 64)])),
}


def type_of(name):
    """The entry of a type in `TYPES`. A decimal leaves the engine in 16 bytes, the form that every reader of Arrow has."""
    if name.startswith("decimal("):
        precision, scale = map(int, name[8:-1].split(","))
        return 16, (7, [("i", precision), ("i", scale), ("i", 128)])
    return TYPES[name]


# format in the C interface -> name in the engine, layout (see Tabulean/Dyn/Wire.lean)
FORMATS = {
    "b": ("bool", "bits"), "i": ("int32", "fixed"), "l": ("int64", "fixed"), "f": ("float32", "fixed"), "g": ("float64", "fixed"),
    "c": ("int8", "fixed"), "s": ("int16", "fixed"), "C": ("uint8", "fixed"), "S": ("uint16", "fixed"),
    "I": ("uint32", "fixed"), "L": ("uint64", "fixed"),
    "tdD": ("date", "fixed"), "tsu:": ("timestamp", "fixed"), "tsm:": ("timestamp_ms", "fixed"), "tsn:": ("timestamp_ns", "fixed"), "ttn": ("time", "fixed"),
    "u": ("utf8", "text"), "U": ("utf8", "large_text"), "vu": ("utf8", "view"),
    "z": ("utf8", "text"), "Z": ("utf8", "large_text"), "vz": ("utf8", "view"),
}


# ---- in: the C stream

class _Schema(C.Structure):
    pass


class _Array(C.Structure):
    pass


class _Stream(C.Structure):
    pass


_Schema._fields_ = [
    ("format", C.c_char_p), ("name", C.c_char_p), ("metadata", C.c_void_p), ("flags", C.c_int64), ("n_children", C.c_int64),
    ("children", C.POINTER(C.POINTER(_Schema))), ("dictionary", C.POINTER(_Schema)),
    ("release", C.CFUNCTYPE(None, C.POINTER(_Schema))), ("private_data", C.c_void_p)]
_Array._fields_ = [
    ("length", C.c_int64), ("null_count", C.c_int64), ("offset", C.c_int64), ("n_buffers", C.c_int64), ("n_children", C.c_int64),
    ("buffers", C.POINTER(C.c_void_p)), ("children", C.POINTER(C.POINTER(_Array))), ("dictionary", C.POINTER(_Array)),
    ("release", C.CFUNCTYPE(None, C.POINTER(_Array))), ("private_data", C.c_void_p)]
_Stream._fields_ = [
    ("get_schema", C.CFUNCTYPE(C.c_int, C.POINTER(_Stream), C.POINTER(_Schema))),
    ("get_next", C.CFUNCTYPE(C.c_int, C.POINTER(_Stream), C.POINTER(_Array))),
    ("get_last_error", C.CFUNCTYPE(C.c_char_p, C.POINTER(_Stream))),
    ("release", C.CFUNCTYPE(None, C.POINTER(_Stream))), ("private_data", C.c_void_p)]

_pointer = C.pythonapi.PyCapsule_GetPointer
_pointer.restype, _pointer.argtypes = C.c_void_p, [C.py_object, C.c_char_p]


def _view(address, start, size):
    if size == 0:
        return memoryview(b"")
    if not address:
        raise InvalidArgumentError("the Arrow data has a missing buffer")
    return memoryview((C.c_char * size).from_address(address + start)).cast("B")


class Stream:
    """The columns of an object with `__arrow_c_stream__`. The buffers are valid until `close`."""

    def __init__(self, data):
        self._arrays = []
        self._schema = _Schema()
        self._capsule = data.__arrow_c_stream__()  # it releases the stream when it goes away
        self._stream = C.cast(_pointer(self._capsule, b"arrow_array_stream"), C.POINTER(_Stream))
        try:
            self._call(self._stream.contents.get_schema, self._schema)
            while True:
                a = _Array()
                self._call(self._stream.contents.get_next, a)
                if not a.release:
                    break
                self._arrays.append(a)
        except BaseException:
            self.close()
            raise

    def _call(self, f, out):
        if f(self._stream, C.byref(out)):
            m = self._stream.contents.get_last_error(self._stream)
            raise InvalidArgumentError(f"cannot read the Arrow data: {(m or b'unknown error').decode('utf-8', 'replace')}")

    def close(self):
        for x in [*self._arrays, self._schema]:
            if x.release:
                x.release(C.byref(x))
        self._arrays = []
        self._capsule = self._stream = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def request(self):
        """The fields of the request `put` and the buffers that follow it."""
        s = self._schema
        if s.format != b"+s":
            raise TypeError("expected a table, with columns, and got a single array")
        fields = [s.children[k].contents for k in range(s.n_children)]
        names = [(f.name or b"").decode("utf-8") for f in fields]
        formats = [f.format.decode("utf-8") for f in fields]
        bad = [f"{n} ({x})" for n, x, f in zip(names, formats, fields) if f.dictionary or _known(x) is None]
        if bad:
            raise unsupported(bad)
        sizes, pieces, columns, rows = [], [], [], 0

        def buffer(*parts):
            sizes.append(sum(map(len, parts)))
            pieces.extend(parts)
            return len(sizes) - 1

        batches = [a for a in self._arrays if a.length > 0]
        for a in batches:
            if a.null_count != 0 and a.n_buffers > 0 and a.buffers[0]:
                raise UnsupportedError("a table with null rows, which are not rows with nulls, is not supported")
            rows += a.length
        for k, name in enumerate(names):
            kind, layout = _known(formats[k])
            parts, values = [], []
            for a in batches:
                c = a.children[k].contents
                n, o, b = a.length, a.offset + c.offset, c.buffers
                if c.length < a.offset + n:
                    raise InvalidArgumentError(f"column {name!r}: the Arrow data has a column that is too short")
                bits = o // 8, (o % 8 + n + 7) // 8
                # null_count is -1 when it was not computed
                valid = buffer(_view(b[0], *bits)) if c.null_count != 0 and b[0] else None
                if layout in ("fixed", "wide", "narrow"):
                    w = {"wide": 16, "narrow": 4}.get(layout) or (8 if kind.startswith("decimal(") else TYPES[kind][0])
                    v = _view(b[1], o * w, n * w)
                    values.append(v if layout != "narrow" else memoryview(array.array("q", v.cast("i"))).cast("B"))
                    own = []
                elif layout == "bits":
                    own = [buffer(_view(b[1], *bits))]
                elif layout == "view":
                    count = c.n_buffers - 3  # validity, views, data..., sizes of the data
                    size = C.cast(b[c.n_buffers - 1], C.POINTER(C.c_int64)) if count > 0 else None
                    own = [buffer(_view(b[1], o * 16, n * 16))] + [buffer(_view(b[2 + i], 0, size[i])) for i in range(count)]
                else:
                    w, code = (8, "<q") if layout == "large_text" else (4, "<i")
                    offsets = _view(b[1], o * w, (n + 1) * w)
                    first, last = struct.unpack(code, offsets[:w])[0], struct.unpack(code, offsets[-w:])[0]
                    if not 0 <= first <= last:
                        raise InvalidArgumentError(f"column {name!r}: the Arrow data has offsets out of order")
                    own = [buffer(offsets)]
                    values.append(_view(b[2], first, last - first))
                parts.append({"rows": n, "bit": o % 8, "valid": valid, "buffers": own})
            columns.append({"name": name, "type": kind, "layout": "fixed" if layout == "narrow" else layout, "parts": parts, "values": buffer(*values) if values else None})
        return {"rows": rows, "columns": columns, "buffers": sizes}, pieces


def _decimal(precision, scale):
    """Is it a decimal that the engine has?"""
    return precision is not None and 0 < precision <= 18 and 0 <= scale <= precision


def _known(fmt):
    if fmt.startswith("d:"):
        precision, scale, bits = (*map(int, fmt[2:].split(",")), 128)[:3]
        layout = {32: "narrow", 64: "fixed", 128: "wide"}.get(bits)
        return (f"decimal({precision},{scale})", layout) if layout and _decimal(precision, scale) else None
    # the time zone only says how to show an instant: the value is UTC
    return FORMATS.get(fmt[:4] if fmt[:4] in ("tsm:", "tsu:", "tsn:") else fmt)


def unsupported(columns):
    return UnsupportedError(f"columns with types that are not supported yet: {', '.join(columns)}; select the others first")


def plain_pyarrow(table):
    """The table with the types that the engine has: a column of nulls becomes int32, dictionaries
    their values, instants in seconds microseconds, and times of day nanoseconds."""
    import pyarrow as pa
    import pyarrow.types as t

    def target(x):
        if t.is_dictionary(x):
            return target(x.value_type)
        if t.is_null(x):
            return pa.int32()
        if t.is_date64(x):
            return pa.date32()
        if t.is_timestamp(x) and x.unit == "s":
            return pa.timestamp("us", x.tz)
        if t.is_time(x):
            return pa.time64("ns")
        return pa.int64() if t.is_duration(x) else x
    if isinstance(table, pa.RecordBatch):
        table = pa.Table.from_batches([table])
    fields = [pa.field(f.name, target(f.type)) for f in table.schema]
    bad = [f"{f.name} ({old.type})" for f, old in zip(fields, table.schema) if not _in_engine(f.type, t)]
    if bad:
        raise unsupported(bad)
    changed = [f.type != old.type for f, old in zip(fields, table.schema)]
    if not any(changed):
        return table
    return pa.Table.from_arrays([c.cast(f.type) if x else c for c, f, x in zip(table.columns, fields, changed)], schema=pa.schema(fields))


def _in_engine(x, t):
    return (t.is_boolean(x) or t.is_int8(x) or t.is_int16(x) or t.is_uint8(x) or t.is_uint16(x) or t.is_uint32(x) or t.is_uint64(x) or t.is_int32(x) or t.is_int64(x) or t.is_float32(x) or t.is_float64(x) or t.is_date32(x)
            or t.is_timestamp(x) or t.is_time64(x) or t.is_string(x) or t.is_large_string(x) or t.is_string_view(x)
            or t.is_decimal(x) and _decimal(x.precision, x.scale)
            or t.is_binary(x) or t.is_large_binary(x) or t.is_binary_view(x))


def plain_polars(df):
    """The same for polars."""
    import polars as pl
    to = {pl.Null: pl.Int32, pl.Categorical: pl.String, pl.Enum: pl.String, pl.Duration: pl.Int64}
    same = (pl.Int8, pl.Int16, pl.UInt8, pl.UInt16, pl.UInt32, pl.UInt64, pl.Int32, pl.Int64, pl.Float32, pl.Float64, pl.Boolean, pl.Date, pl.Datetime, pl.Time, pl.String, pl.Binary)
    casts, bad = [], []
    for name, t in df.schema.items():
        base = t.base_type()
        if base in to:
            casts.append(pl.col(name).cast(to[base]))
        elif base not in same and not (base == pl.Decimal and _decimal(t.precision, t.scale)):
            bad.append(f"{name} ({t})")
    if bad:
        raise unsupported(bad)
    return df.with_columns(casts) if casts else df


# ---- out: an IPC stream. The metadata is in FlatBuffers; a table here is a list of (kind, value) or None, by field number

def _pad(buf, to, more=0):
    buf += bytes(-(len(buf) + more) % to)


_SIZE = {"b": 1, "h": 2, "i": 4, "q": 8, "o": 4}


def _table(buf, fields):
    """Writes a table at the end of `buf` and returns its position."""
    at, end = [], 4
    for f in fields:
        if f is None:
            at.append(0)
            continue
        size = _SIZE[f[0]]
        end += -end % size
        at.append(end)
        end += size
    _pad(buf, 8, 4 + 2 * len(fields))
    vtable = len(buf)
    buf += struct.pack(f"<HH{len(fields)}H", 4 + 2 * len(fields), end, *at)
    pos = len(buf)
    buf += bytes(end)
    struct.pack_into("<i", buf, pos, pos - vtable)
    for f, a in zip(fields, at):
        if f is None:
            continue
        kind, v = f
        if kind == "o":
            struct.pack_into("<I", buf, pos + a, v(buf) - pos - a)
        else:
            struct.pack_into("<" + kind, buf, pos + a, v)
    return pos


def _string(s):
    def write(buf):
        _pad(buf, 4)
        pos, b = len(buf), s.encode("utf-8")
        buf.extend(struct.pack("<I", len(b)) + b + b"\0")
        return pos
    return "o", write


def _tables(xs):
    def write(buf):
        _pad(buf, 4)
        pos = len(buf)
        buf.extend(struct.pack("<I", len(xs)) + bytes(4 * len(xs)))
        for k, x in enumerate(xs):
            slot = pos + 4 + 4 * k
            struct.pack_into("<I", buf, slot, _table(buf, x) - slot)
        return pos
    return "o", write


def _pairs(xs):
    def write(buf):
        _pad(buf, 8, 4)
        pos = len(buf)
        buf.extend(struct.pack("<I", len(xs)) + b"".join([struct.pack("<qq", *x) for x in xs]))
        return pos
    return "o", write


def _nested(fields):
    return "o", lambda buf: _table(buf, fields)


def _message(kind, header, body, before):
    """An encapsulated message, whose end is a multiple of 64 after `before` bytes."""
    buf = bytearray(4)
    # version V5
    root = _table(buf, [("h", 4), ("b", kind), _nested(header), ("q", body)])
    struct.pack_into("<I", buf, 0, root)
    _pad(buf, 64, before + 8)
    return struct.pack("<Ii", 0xFFFFFFFF, len(buf)) + bytes(buf)


END = b"\xff\xff\xff\xff\0\0\0\0"


def stream_head(schema, rows, columns, places, body):
    """What comes before the buffers in an IPC stream with one table. `columns` is the answer of the engine, and `places` the
    position and the size of each buffer in the body."""
    fields = [[_string(name), ("b", 1), ("b", type_of(t)[1][0]), _nested(type_of(t)[1][1]), None, _tables([])] for name, t in schema]
    first = _message(1, [("h", 0), _tables(fields)], 0, 0)
    nodes, buffers, places = [], [], iter(places)
    for (_, t), (nulls, valid, _, _) in zip(schema, columns):
        nodes.append((rows, nulls))
        buffers.append((0, 0) if valid is None else next(places))
        if t == "utf8":
            buffers.append(next(places))
        buffers.append(next(places))
    return first + _message(3, [("q", rows), _pairs(nodes), _pairs(buffers)], body, len(first))
