"""Gera Parquets com casos de borda para testar o escritor Lean (via parquet-copy).

uso: python -I scripts/gen_edge.py pasta
"""
import sys, os, numpy as np, pyarrow as pa, pyarrow.parquet as pq
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
rng = np.random.default_rng(7)

def mask(n, p):
    return rng.random(n) < p

def decimals(v, p, s, nulls):
    """`v` em unidades de 10**-s, em 16 bytes."""
    return pa.Array.from_buffers(pa.decimal128(p, s), len(v), [pa.array(~nulls).buffers()[1], pa.py_buffer(np.stack([v, v >> 63], axis=1).tobytes())])

def table(n):
    nl = mask(n, 0.1)
    f64 = rng.normal(size=n); f64[::97] = np.nan; f64[1::101] = -0.0; f64[2::103] = np.inf; f64[3::107] = 0.0
    f32 = rng.normal(size=n).astype(np.float32); f32[::89] = np.nan; f32[5::91] = -np.inf
    words = ["", "a", "maçã", "日本語", "x" * 40, "N", "Y", "emoji 🚀"]
    s = [None if nl[i] else words[i % len(words)] + ("" if i % 3 else str(i)) for i in range(n)]
    return pa.table({
        "b": pa.array(rng.random(n) < 0.3, mask=mask(n, 0.2)),
        "b_dense": pa.array(rng.random(n) < 0.5),
        "i32": pa.array(rng.integers(-2**31, 2**31, n, dtype=np.int64).astype(np.int32), mask=nl),
        "i32_low": pa.array(rng.integers(0, 5, n).astype(np.int32)),
        "i8": pa.array(rng.integers(-128, 128, n).astype(np.int8), mask=nl),
        "i16": pa.array(rng.integers(-2**15, 2**15, n).astype(np.int16), mask=mask(n, 0.2)),
        "u8": pa.array(rng.integers(0, 256, n).astype(np.uint8), mask=mask(n, 0.5)),
        "u16": pa.array(rng.integers(0, 2**16, n).astype(np.uint16)),
        "u32": pa.array(rng.integers(0, 2**32, n, dtype=np.uint64).astype(np.uint32), mask=mask(n, 0.2)),
        "u64": pa.array(rng.integers(0, 2**64, n, dtype=np.uint64), mask=nl),
        "i64": pa.array(rng.integers(-2**63, 2**63 - 1, n, dtype=np.int64), mask=mask(n, 0.5)),
        "i64_const": pa.array(np.full(n, -7, dtype=np.int64)),
        "f32": pa.array(f32, mask=mask(n, 0.05)),
        "f64": pa.array(f64),
        "f64_allnull": pa.array([None] * n, type=pa.float64()),
        "s": pa.array(s, type=pa.string()),
        "s_hicard": pa.array([f"id-{i * 7919 % 1000003:08d}" for i in range(n)]),
        "s_allnull": pa.array([None] * n, type=pa.string()),
        "ts": pa.array(rng.integers(-10**15, 10**15, n), type=pa.timestamp("us"), mask=mask(n, 0.3)),
        "ts_ms": pa.array(rng.integers(-10**12, 10**12, n), type=pa.timestamp("ms"), mask=mask(n, 0.3)),
        "h_ns": pa.array(rng.integers(0, 86400 * 10**9, n), type=pa.time64("ns"), mask=mask(n, 0.3)),
        "ts_ns": pa.array(rng.integers(-10**18, 10**18, n), type=pa.timestamp("ns"), mask=mask(n, 0.3)),
        "d": pa.array(rng.integers(-719162, 2932897, n).astype(np.int32), mask=mask(n, 0.3)).cast(pa.date32()),
        "dec18": decimals(rng.integers(1 - 10**18, 10**18, n), 18, 6, mask(n, 0.3)),
        "dec5": decimals(rng.integers(-99999, 100000, n), 5, 5, mask(n, 0.1)),
    })

for n in [0, 1, 7, 8, 9, 1000, 200003]:
    pq.write_table(table(n), os.path.join(out, f"edge_{n}.parquet"), row_group_size=65536)
print("ok")
