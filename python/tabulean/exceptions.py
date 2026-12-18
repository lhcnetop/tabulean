"""Errors raised by tabulean. The engine answers with a code; `from_code` turns it into one of these."""


class TabuleanError(Exception):
    """Base class of the errors of tabulean. `code` is the one of the engine, when the error came from it."""

    code = None


class ColumnNotFoundError(TabuleanError):
    """The plan uses a column that does not exist."""


class SchemaError(TabuleanError):
    """The types in an expression, a join or a concat do not match."""


class DuplicateError(TabuleanError):
    """The result would have two columns with the same name."""


class InvalidOperationError(TabuleanError):
    """The operation does not make sense, such as a column outside an aggregation in `agg`."""


class ComputeError(TabuleanError):
    """The computation failed on the data, such as a decimal with more than 38 digits."""


class InvalidArgumentError(TabuleanError, ValueError):
    """An argument has an invalid value."""


class UnsupportedError(TabuleanError, NotImplementedError):
    """polars can do this, and tabulean cannot yet."""


class ParquetError(TabuleanError):
    """The file is not a Parquet file that tabulean can read."""


class SourceChangedError(TabuleanError):
    """A file changed between `read_parquet` and the moment the plan ran."""


class EngineError(TabuleanError):
    """The engine is missing, has another version, or stopped."""


class DataLostError(EngineError):
    """The data of the dataframe was in the memory of an engine that is gone: it stopped, or it belongs to the parent of a fork."""


class EngineIOError(TabuleanError, OSError):
    """The engine could not read or write a file."""


_CODES = {
    "column_not_found": ColumnNotFoundError,
    "type_mismatch": SchemaError,
    "schema_mismatch": SchemaError,
    "duplicate_column": DuplicateError,
    "not_aggregated": InvalidOperationError,
    "compute_error": ComputeError,
    "cast_error": InvalidOperationError,
    "invalid_argument": InvalidArgumentError,
    "unsupported": UnsupportedError,
    "unsupported_type": UnsupportedError,
    "unknown_operator": UnsupportedError,
    "parquet_error": ParquetError,
    "io_error": EngineIOError,
}


def from_code(code, message):
    e = _CODES.get(code, EngineError)(message)
    e.code = code
    return e
