"""`DataFrame`: a plan that runs when its result is needed."""

import io
import os

from . import _arrow, _values, expr as E
from ._engine import Table, engine, engine_path, remove, temp_name
from .datatypes import Int64, by_engine, parse
from .exceptions import ColumnNotFoundError, InvalidArgumentError, ParquetError, SourceChangedError, UnsupportedError


def _columns(schema_json):
    return {name: by_engine(t) for name, t in schema_json}


def _json(schema):
    return [[name, t.engine] for name, t in schema.items()]


def _lists(schemas, outputs, data, places):
    view = memoryview(data)
    buffers = iter([view[at:at + size] for at, size in places])
    return [_values.read(s, r, buffers) for s, r in zip(schemas, outputs)]


class _File:
    """A Parquet file of the user. `stamp` tells whether it changed since `read_parquet`."""

    __slots__ = ("path", "stamp")

    def __init__(self, path, stamp):
        self.path = path
        self.stamp = stamp

    def check(self):
        if _stamp(self.path) != self.stamp:
            raise SourceChangedError(f"{self.path} changed after it was read; call read_parquet again")


def _stamp(path):
    s = os.stat(path)
    return s.st_mtime_ns, s.st_size


def _names(xs, what):
    """Column names given as strings, plain `col` expressions, or lists of them."""
    out = []
    for x in xs:
        if isinstance(x, (list, tuple, set, frozenset)):
            out += _names(x, what)
        elif isinstance(x, str):
            out.append(x)
        elif isinstance(x, E.Expr) and x._node[0] == "col" and x._name is None:
            out.append(x._node[1])
        elif isinstance(x, E.Expr) and x._node[0] == "many" and x._node[1] == "names":
            out += [n[0] for n in x._node[2]]
        else:
            raise UnsupportedError(f"{what} takes names of columns; compute {x!r} with with_columns first")
    return out


def _whole(n, what):
    n = n.__index__()
    if n < 0:
        raise UnsupportedError(f"{what} does not take negative numbers yet")
    return n


_SEND = {"send": True}
_COUNT = {"op": "select", "exprs": [["n", ["len"]]]}


def _slice(offset, length):
    return {"op": "slice", "offset": offset, "length": length}


def _links(op, at):
    """The fields that say which steps a step uses."""
    at = list(at)
    if op == "join":
        return {"left": at[0], "right": at[1]}
    return {"inputs": at} if op == "concat" else {"input": at[0]}


def _then(step, *inputs):
    """The plan with one more step. The engine checks the step against the schemas, without any data."""
    step = {**step, **_links(step["op"], range(len(inputs)))}
    steps = [{"op": "scan", "source": k} for k in range(len(inputs))] + [step]
    r = engine.ask("check", inputs=[{"schema": _json(df._schema)} for df in inputs], steps=steps)
    return _make(step, inputs, None, _columns(r["schemas"][-1]))


def _make(step, inputs, source, schema, height=None):
    df = DataFrame.__new__(DataFrame)
    df._step, df._inputs, df._source, df._schema, df._height, df._preview = step, inputs, source, schema, height, None
    return df


class DataFrame:
    """A table. Methods return a new one; names and types are checked at once, and the data is read later."""

    __slots__ = ("_step", "_inputs", "_source", "_schema", "_height", "_preview", "__weakref__")

    def __init__(self, data, schema=None, *, schema_overrides=None, strict=True):
        made = from_dict(data, schema, schema_overrides=schema_overrides, strict=strict)
        for k in DataFrame.__slots__[:-1]:
            setattr(self, k, getattr(made, k))

    # ---- running

    def _plan(self):
        """The steps in order, each once, and the files and tables they read. A result already computed is not computed again."""
        steps, sources, where, todo = [], [], {}, [self]
        while todo:
            df = todo[-1]
            if id(df) in where:
                todo.pop()
                continue
            # in this order: `_keep`, in another thread, sets the source before it clears the step and the inputs
            inputs, step, source = df._inputs, df._step, df._source
            if source is not None:
                step = {"op": "scan", "source": len(sources)}
                sources.append((source, df._schema))
            else:
                missing = [x for x in inputs if id(x) not in where]
                if missing:
                    todo += missing
                    continue
                step = {**step, **_links(step["op"], [where[id(x)] for x in inputs])}
            where[id(df)] = len(steps)
            steps.append(step)
            todo.pop()
        return steps, sources

    def _run(self, *outputs, makes=(), head=None):
        """Runs the plan. Each output is (extra step or None, where it goes). Returns what the engine says of each one, the memory
        with the buffers that it sent, and their places."""
        steps, sources = self._plan()
        last, outs = len(steps) - 1, []
        for extra, target in outputs:
            if extra is not None:
                steps.append({**extra, "input": last})
            outs.append({"step": last if extra is None else len(steps) - 1, **target})
        inputs, uses = [], []
        for x, schema in sources:
            if isinstance(x, Table):
                inputs.append({"table": x.id})
                uses.append(x)
            else:
                x.check()
                inputs.append({"path": engine_path(x.path), "schema": _json(schema)})
        r, data, places = engine.exchange("run", inputs=inputs, steps=steps, outputs=outs, uses=uses, makes=makes, head=head)
        return r["outputs"], data, places

    def _keep(self, table, rows):
        self._height = rows
        self._source = table
        self._step = None
        self._inputs = ()

    def _fetch(self, head=None):
        """The result, sent by the engine. It also stays there, as in `collect`, unless it is the file of the user as it is."""
        if self._source is not None:
            return self._run((None, _SEND), head=head)
        t = Table()
        r, data, places = self._run((None, _SEND), (None, {"table": t.id}), makes=[t], head=head)
        self._keep(t, r[0]["rows"])
        return r, data, places

    def _read(self, *schemas_and_outputs):
        """Outputs as dicts of lists."""
        r, data, places = self._run(*[(step, _SEND) for step, _ in schemas_and_outputs])
        return _lists([s for _, s in schemas_and_outputs], r, data, places)

    def collect(self):
        """Runs the plan and keeps the result in the memory of the engine, so that later uses do not compute it again. Returns the
        same dataframe."""
        if self._source is None:
            t = Table()
            r, _, _ = self._run((None, {"table": t.id}), makes=[t])
            self._keep(t, r[0]["rows"])
        return self

    def lazy(self):
        """Every dataframe is lazy already: returns itself."""
        return self

    # ---- shape

    @property
    def schema(self):
        """Names and types, in order. It does not run the plan."""
        return dict(self._schema)

    def collect_schema(self):
        return self.schema

    @property
    def columns(self):
        return list(self._schema)

    @property
    def dtypes(self):
        return list(self._schema.values())

    @property
    def width(self):
        return len(self._schema)

    @property
    def height(self):
        """Number of rows. It runs the plan, unless the result is known."""
        if self._height is None:
            self._height = self._read((_COUNT, {"n": Int64}))[0]["n"][0]
        return self._height

    @property
    def shape(self):
        return self.height, self.width

    def __len__(self):
        return self.height

    def __bool__(self):
        raise TypeError("the truth value of a DataFrame is ambiguous; use len(df) > 0")

    def is_empty(self):
        return self.height == 0

    # ---- results in Python

    def _ipc(self):
        """The result as an Arrow IPC stream."""
        schema = _json(self._schema)

        def head(r, places, size):
            out = r["outputs"][0]
            return _arrow.stream_head(schema, out["rows"], out["columns"], places, size)
        data = self._fetch(head)[1]
        data[-len(_arrow.END):] = _arrow.END
        return data

    def to_dict(self, *, as_series=False):
        """The columns as lists of Python values."""
        if as_series:
            raise UnsupportedError("there are no Series; to_dict returns lists")
        return _lists([self._schema], *self._fetch())[0]

    def rows(self, *, named=False):
        """The rows as tuples, or as dicts with `named=True`."""
        rows = list(zip(*self.to_dict().values()))
        return [dict(zip(self._schema, r)) for r in rows] if named else rows

    def to_dicts(self):
        return self.rows(named=True)

    def item(self):
        """The only value of a dataframe with one row and one column."""
        if self.width != 1 or self.height != 1:
            raise InvalidArgumentError(f"item needs one row and one column, got {self.shape}")
        return self.rows()[0][0]

    def write_parquet(self, file, *, compression="zstd", row_group_size=None):
        """Writes the result. The file appears only when it is complete, so an error leaves an old file as it was."""
        path = engine_path(os.fsdecode(file))
        if os.path.isdir(path):
            raise IsADirectoryError(f"{path} is a folder")
        folder = os.path.dirname(path)
        if not os.path.isdir(folder):
            raise FileNotFoundError(f"the folder {folder} does not exist")
        options = {"compression": compression}
        if row_group_size is not None:
            options["row_group_size"] = row_group_size
        # next to the destination, because `os.replace` does not cross disks
        tmp = engine_path(os.path.join(folder, temp_name()))
        try:
            r, _, _ = self._run((None, {"path": tmp, **options}))
            os.replace(tmp, path)
        finally:
            remove(tmp, os.getpid())
        self._height = r[0]["rows"]

    def to_polars(self):
        """The result as a `polars.DataFrame`. Needs polars."""
        import polars
        return polars.read_ipc_stream(io.BytesIO(self._ipc()))

    def to_arrow(self):
        """The result as a `pyarrow.Table`. Needs pyarrow."""
        import pyarrow
        return pyarrow.ipc.open_stream(pyarrow.py_buffer(self._ipc())).read_all()

    def to_pandas(self):
        """The result as a `pandas.DataFrame`. Needs pandas and pyarrow."""
        return self.to_arrow().to_pandas()

    def __repr__(self):
        if self._preview is None:
            head, count = self._read((_slice(0, 10), self._schema), (_COUNT, {"n": Int64}))
            self._height = count["n"][0]
            self._preview = _table(head, self._schema, self._height)
        return self._preview

    # ---- verbs

    def select(self, *exprs, **named_exprs):
        """Only these columns, in this order. With aggregations, one row."""
        return _then({"op": "select", "exprs": E.named(exprs, named_exprs, self._schema)}, self)

    def with_columns(self, *exprs, **named_exprs):
        """Adds columns, or replaces those with the same name."""
        return _then({"op": "with_columns", "exprs": E.named(exprs, named_exprs, self._schema)}, self)

    def filter(self, *predicates, **constraints):
        """Keeps the rows where every condition is true. Null counts as false."""
        return _then({"op": "filter", "predicate": E.conditions(predicates, constraints)._node}, self)

    def sort(self, by, *more_by, descending=False, nulls_last=False, maintain_order=True):
        """Sorts by one or more columns. Ties always keep their order."""
        keys = [node for _, node in E.named([by, *more_by], {}, self._schema)]

        def each(v, what):
            v = [bool(x) for x in v] if isinstance(v, (list, tuple)) else [bool(v)] * len(keys)
            if len(v) != len(keys):
                raise InvalidArgumentError(f"{what} has {len(v)} values, and there are {len(keys)} sort keys")
            return v
        return _then({"op": "sort", "by": [
            {"expr": k, "descending": d, "nulls_last": n}
            for k, d, n in zip(keys, each(descending, "descending"), each(nulls_last, "nulls_last"))]}, self)

    def group_by(self, *by, maintain_order=False, **named_by):
        """Groups by columns or expressions; follow with `.agg(...)`. Groups always come in the order of their first row."""
        return GroupBy(self, E.named(by, named_by, self._schema))

    def join(self, other, on=None, how="inner", *, left_on=None, right_on=None, suffix="_right", validate="m:m",
             nulls_equal=False, coalesce=None, maintain_order=None):
        """Joins with another dataframe. Rows come in the order of the left one (of the right one in a right join)."""
        if not isinstance(other, DataFrame):
            raise TypeError(f"join needs a tabulean DataFrame, got {type(other).__name__}")
        if validate != "m:m":
            raise UnsupportedError("join with validate is not available yet")
        if maintain_order not in ((None, "none", "right", "right_left") if how == "right" else (None, "none", "left", "left_right")):
            raise UnsupportedError(f"a {how} join with maintain_order={maintain_order!r} is not available")
        if on is not None:
            if left_on is not None or right_on is not None:
                raise InvalidArgumentError("use on, or left_on and right_on, not both")
            left_on = right_on = on
        if how != "cross" and (left_on is None or right_on is None):
            raise InvalidArgumentError("join needs on, or left_on and right_on")
        left_on, right_on = ([] if k is None else _names([k], "join") for k in (left_on, right_on))
        return _then({"op": "join", "how": how, "left_on": left_on, "right_on": right_on, "suffix": suffix,
                      "nulls_equal": bool(nulls_equal), "coalesce": coalesce}, self, other)

    def unique(self, subset=None, *, keep="any", maintain_order=False):
        """Removes repeated rows, or rows with repeated values in `subset`. It keeps the first of each, in order."""
        if keep not in ("any", "first"):
            raise UnsupportedError(f"unique with keep={keep!r} is not available yet")
        return _then({"op": "unique", "subset": None if subset is None else _names([subset], "unique")}, self)

    def drop_nulls(self, subset=None):
        """Removes the rows with a null in any column, or in those of `subset`."""
        return _then({"op": "drop_nulls", "subset": None if subset is None else _names([subset], "drop_nulls")}, self)

    def drop(self, *columns, strict=True):
        """Removes columns."""
        names = _names(columns, "drop")
        return _then({"op": "drop", "columns": names if strict else [n for n in names if n in self._schema]}, self)

    def rename(self, mapping, *, strict=True):
        """Renames columns, with a dict of old to new names or a function."""
        if callable(mapping):
            mapping = {c: mapping(c) for c in self._schema}
        return _then({"op": "rename", "mapping": [[a, b] for a, b in mapping.items() if strict or a in self._schema]}, self)

    def with_row_index(self, name="index", offset=0):
        """Adds a first column with the number of each row."""
        return _then({"op": "with_row_index", "name": name, "offset": _whole(offset, "with_row_index")}, self)

    def head(self, n=5):
        return _then(_slice(0, _whole(n, "head")), self)

    def limit(self, n=5):
        return self.head(n)

    def tail(self, n=5):
        return _then({"op": "tail", "n": _whole(n, "tail")}, self)

    def slice(self, offset, length=None):
        return _then(_slice(_whole(offset, "slice"), None if length is None else _whole(length, "slice")), self)


class GroupBy:
    """`df.group_by(...)`, waiting for the aggregations."""

    def __init__(self, df, keys):
        self._df, self._keys = df, keys

    def agg(self, *aggs, **named_aggs):
        df, names = self._df, [n for n, _ in self._keys]
        aggs = E.named(aggs, named_aggs, df._schema, skip=names)
        if all(node == ["col", n] for n, node in self._keys):
            return _then({"op": "group_by", "keys": names, "aggs": aggs}, df)
        # computed keys get names that no column has, because the aggregations still see the original columns
        tmp = [f"\0key{i}" for i in range(len(names))]
        df = _then({"op": "with_columns", "exprs": [[t, node] for t, (_, node) in zip(tmp, self._keys)]}, df)
        df = _then({"op": "group_by", "keys": tmp, "aggs": aggs}, df)
        return _then({"op": "rename", "mapping": [[t, n] for t, n in zip(tmp, names)]}, df)

    def len(self, name="len"):
        return self.agg(E.len().alias(name))

    def _each(self, op):
        return self.agg(getattr(E.all(), op)())

    def sum(self): return self._each("sum")
    def mean(self): return self._each("mean")
    def min(self): return self._each("min")
    def max(self): return self._each("max")
    def first(self): return self._each("first")
    def last(self): return self._each("last")
    def median(self): return self._each("median")
    def n_unique(self): return self._each("n_unique")


# ---- making dataframes

def _footer_only(path):
    """A Parquet file with the footer of `path` and no data: enough to know the columns of a large file."""
    with open(path, "rb") as f:
        f.seek(0, 2)
        size = f.tell()
        f.seek(max(size - 8, 0))
        tail = f.read(8)
        n = int.from_bytes(tail[:4], "little")
        if size < 12 or tail[4:] != b"PAR1" or n > size - 12:
            raise ParquetError(f"{path} is not a Parquet file")
        f.seek(size - 8 - n)
        return b"PAR1" + f.read(n) + tail


def read_parquet(source, *, columns=None, n_rows=None):
    """A dataframe over a Parquet file, or over several with the same columns. Only the footer is read now."""
    if isinstance(source, (list, tuple)):
        df = concat([read_parquet(s, columns=columns) for s in source])
        return df if n_rows is None else df.head(n_rows)
    path = engine_path(os.fsdecode(source))
    if os.path.isdir(path):
        raise IsADirectoryError(f"{path} is a folder; pass the files as a list")
    stamp = _stamp(path)
    data = _footer_only(path)
    try:
        r = engine.ask("schema", buffers=[len(data)], pieces=[data])
    except ParquetError as e:
        e.args = (f"{path}: {str(e).removeprefix('footer: ')}",)
        raise
    schema, skipped = _columns(r["schema"]), r["unsupported"]
    if columns is not None:
        columns = _names([columns], "read_parquet")
        missing = [c for c in columns if c not in schema]
        if missing:
            why = "; columns with types that are not supported: " + ", ".join(skipped) if skipped else ""
            raise ColumnNotFoundError(f"column not found: {missing[0]!r}; available columns: {', '.join(map(repr, schema))}{why}")
        if len(set(columns)) != len(columns):
            raise InvalidArgumentError("columns has repeated names")
        schema = {c: schema[c] for c in columns}
    elif skipped:
        raise UnsupportedError(f"{path} has columns with types that are not supported yet: {', '.join(skipped)}; "
                               f"choose the others with columns=[...]")
    if not schema:
        raise UnsupportedError(f"{path} has no columns")
    df = _make(None, (), _File(path, stamp), schema)
    return df if n_rows is None else df.head(n_rows)


def scan_parquet(source, *, n_rows=None):
    """Same as `read_parquet`, which is lazy."""
    return read_parquet(source, n_rows=n_rows)


def from_dict(data, schema=None, *, schema_overrides=None, strict=True):
    """A dataframe from lists of Python values. `schema` gives the types of all or some of the columns."""
    if not strict:
        raise UnsupportedError("from_dict with strict=False is not available")
    if not hasattr(data, "items"):
        raise TypeError("expected a dict of column name to list of values")
    types = {k: parse(t) for k, t in {**(schema or {}), **(schema_overrides or {})}.items()}
    unknown = [k for k in types if k not in data]
    if unknown:
        raise ColumnNotFoundError(f"schema has the column {unknown[0]!r}, which is not in the data")
    if not data:
        raise InvalidArgumentError("a dataframe needs at least one column")
    columns = []
    for name, values in data.items():
        if not isinstance(name, str):
            raise TypeError(f"column names are strings, got {name!r}")
        if isinstance(values, (str, bytes)) or not hasattr(values, "__iter__"):
            raise TypeError(f"column {name!r}: expected a list of values, got {type(values).__name__}")
        numbers = type(values).__module__ == "numpy" and values.dtype.kind in "biuf"
        values = values.tolist() if numbers else list(values)
        t = types.get(name) or _values.infer(name, values)
        columns.append((name, t, _values.column(name, values, t)))
    rows = len(columns[0][2])
    for name, _, values in columns:
        if len(values) != rows:
            raise InvalidArgumentError(f"columns have different lengths: {columns[0][0]!r} has {rows} and {name!r} has {len(values)}")
    return _put(*_values.request(columns))


def _put(request, pieces):
    """A dataframe over a table that goes to the memory of the engine."""
    if not request["columns"]:
        raise UnsupportedError("a dataframe needs at least one column")
    t = Table()
    r = engine.ask("put", table=t.id, pieces=pieces, makes=[t], **request)
    return _make(None, (), t, _columns(r["schema"]), r["rows"])


def from_polars(df):
    """A dataframe with the data of a `polars.DataFrame`, copied in memory. Categories become text."""
    import polars
    if not isinstance(df, polars.DataFrame):
        raise TypeError(f"expected a polars.DataFrame, got {type(df).__name__}")
    with _arrow.Stream(_arrow.plain_polars(df)) as s:
        return _put(*s.request())


def from_arrow(table):
    """A dataframe with the data of a `pyarrow.Table`, or of any object with `__arrow_c_stream__`, copied in memory."""
    kind = type(table).__module__.partition(".")[0]
    if kind == "polars":
        return from_polars(table)
    if not hasattr(table, "__arrow_c_stream__"):
        raise TypeError(f"expected a pyarrow.Table or an object with __arrow_c_stream__, got {type(table).__name__}")
    if kind == "pyarrow" and hasattr(table, "schema"):
        table = _arrow.plain_pyarrow(table)
    with _arrow.Stream(table) as s:
        return _put(*s.request())


def from_pandas(df):
    """A dataframe with the data of a `pandas.DataFrame`, without its index. Needs pyarrow."""
    import pyarrow
    return from_arrow(pyarrow.Table.from_pandas(df, preserve_index=False))


def concat(items, *, how="vertical"):
    """Stacks dataframes with the same columns and types."""
    if how != "vertical":
        raise UnsupportedError(f"concat with how={how!r} is not available yet")
    items = list(items)
    if not items:
        raise InvalidArgumentError("concat needs at least one dataframe")
    for x in items:
        if not isinstance(x, DataFrame):
            raise TypeError(f"concat needs tabulean DataFrames, got {type(x).__name__}")
    return _then({"op": "concat"}, *items)


# ---- text form

def _table(data, schema, height):
    def short(s):
        s = s.replace("\n", "\\n")
        return s if len(s) <= 32 else s[:31] + "…"

    def cell(v):
        return short("null" if v is None else f'"{v}"' if isinstance(v, str) else f"{v:.6g}" if isinstance(v, float) else str(v))
    names = list(schema)
    wide = len(names) > 9
    if wide:
        names = names[:7] + names[-1:]
    cols = [[short(n), schema[n].name, *map(cell, data[n])] for n in names]
    if wide:
        cols.insert(7, ["…"] * len(cols[0]))
    if height > 10:
        for c in cols:
            c.append("…")
    widths = [max(map(len, c)) for c in cols]
    lines = [" | ".join(x.ljust(w) for x, w in zip(r, widths)).rstrip() for r in zip(*cols)]
    lines.insert(2, "-+-".join("-" * w for w in widths))
    return f"shape: ({height}, {len(schema)})\n" + "\n".join(lines)
