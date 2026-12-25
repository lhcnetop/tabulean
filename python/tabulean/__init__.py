"""Dataframes with the names of polars and an engine written in Lean."""

from .datatypes import Boolean, DataType, Date, Datetime, Decimal, Float32, Float64, Int8, Int16, Int32, Int64, String, Time, UInt8, UInt16, UInt32, UInt64, Utf8
from .exceptions import (ColumnNotFoundError, DataLostError, DuplicateError, EngineError, EngineIOError, InvalidArgumentError,
                         InvalidOperationError, ParquetError, SchemaError, SourceChangedError, TabuleanError,
                         UnsupportedError)
from .expr import (Expr, all, coalesce, col, count, exclude, first, last, len, lit, max, mean, median, min, n_unique,
                   sum, when)
from .frame import DataFrame, concat, from_arrow, from_dict, from_pandas, from_polars, read_parquet, scan_parquet
from .guarantees import CaseReport, Cases, cases, schema

__version__ = "0.1.0"
