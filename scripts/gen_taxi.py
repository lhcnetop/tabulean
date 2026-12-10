"""Gera testdata/taxi.parquet e testdata/zones.parquet (dados NY-taxi-like, determinísticos).

Uso: python -I scripts/gen_taxi.py [n]
"""
import sys
import pathlib
import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq

n = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
rng = np.random.default_rng(20261210)
out = pathlib.Path(__file__).resolve().parent.parent / "testdata"


def with_nulls(arr, p):
    mask = rng.random(len(arr)) < p
    return pa.array(arr, mask=mask)


vendor = rng.integers(1, 3, n).astype(np.int64)
pc = rng.integers(0, 7, n).astype(np.int64)
fare = np.round(rng.gamma(2.0, 8.0, n) - 2.0, 2)  # alguns negativos (estornos)
tip = np.round(np.maximum(0, rng.normal(2.5, 2.0, n)), 2)
pu = rng.integers(1, 21, n).astype(np.int64)
flag = rng.random(n) < 0.1

t = pa.table({
    "VendorID": pa.array(vendor),
    "passenger_count": with_nulls(pc, 0.05),
    "fare_amount": with_nulls(fare, 0.03),
    "tip_amount": pa.array(tip),
    "PULocationID": pa.array(pu),
    "store_and_fwd": with_nulls(flag, 0.02),
})
pq.write_table(t, out / "taxi.parquet", compression="snappy", use_dictionary=False)

zones = pa.table({
    "PULocationID": pa.array(np.arange(1, 21, dtype=np.int64)),
    "borough": pa.array((np.arange(1, 21) % 5 + 1).astype(np.int64)),
})
pq.write_table(zones, out / "zones.parquet", compression="none", use_dictionary=False)
print(f"ok: {n} linhas")
