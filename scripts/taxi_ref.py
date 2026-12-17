"""Referência para Tests/TaxiRead.lean: checksums exatos por coluna + tempos pyarrow/polars.

Checksums (iguais aos do exe Lean), por coluna, sobre a representação de 64 bits u(i)
(int64 → bits two's complement; double → bits IEEE; timestamp → micros int64; nulo → 0):
  nulls, s = Σ u(i) mod 2^64, w = Σ (i+1)·u(i) mod 2^64
Strings: u(i) = FNV-1a 64 dos bytes UTF-8 (nulo → 0), mais o total de bytes.

uso: python -I scripts/taxi_ref.py arquivo.parquet [--no-time] [--reps N]
"""
import sys, time
import numpy as np
import pyarrow as pa, pyarrow.parquet as pq

M = (1 << 64) - 1

def fnv1a(b: bytes) -> int:
    h = 0xcbf29ce484222325
    for x in b:
        h = ((h ^ x) * 0x100000001b3) & M
    return h

def checksums(t: pa.Table):
    out = []
    n = t.num_rows
    w = np.arange(1, n + 1, dtype=np.uint64)
    for name in t.column_names:
        col = t.column(name).combine_chunks()
        valid = col.is_valid().to_numpy(zero_copy_only=False)
        nulls = int((~valid).sum())
        ty = col.type
        extra = ""
        if pa.types.is_string(ty) or pa.types.is_large_string(ty) or pa.types.is_binary(ty):
            py = col.to_pylist()
            cache = {}
            u = np.zeros(n, dtype=np.uint64)
            tot = 0
            for i, s in enumerate(py):
                if s is None:
                    continue
                bs = s.encode() if isinstance(s, str) else s
                tot += len(bs)
                h = cache.get(bs)
                if h is None:
                    h = cache[bs] = fnv1a(bs)
                u[i] = h
            extra = f" bytes={tot}"
        elif n == 0:
            u = np.zeros(0, dtype=np.uint64)
        else:
            if pa.types.is_timestamp(ty) or pa.types.is_date64(ty):
                col = col.cast(pa.int64())
            elif pa.types.is_time64(ty):
                col = col.cast(pa.time64("ns")).cast(pa.int64())
            elif pa.types.is_decimal(ty):
                col = pa.array([None if v is None else int(v.scaleb(ty.scale)) for v in col.to_pylist()], pa.int64())
            elif pa.types.is_date32(ty):
                col = col.cast(pa.int32())
            if pa.types.is_boolean(ty):
                v = col.fill_null(False).to_numpy(zero_copy_only=False).astype(np.uint64)
            elif pa.types.is_float32(ty):
                v = col.fill_null(0).to_numpy(zero_copy_only=False).astype(np.float32).view(np.uint32).astype(np.uint64)
            elif pa.types.is_floating(ty):
                v = col.fill_null(0).to_numpy(zero_copy_only=False).astype(np.float64).view(np.uint64)
            elif pa.types.is_int32(ty) or pa.types.is_date32(ty):
                v = col.fill_null(0).to_numpy(zero_copy_only=False).astype(np.int64).view(np.uint64)
            else:
                v = col.fill_null(0).to_numpy(zero_copy_only=False).astype(np.int64).view(np.uint64)
            u = np.where(valid, v, np.uint64(0)).astype(np.uint64)
        with np.errstate(over="ignore"):
            s = int(u.sum(dtype=np.uint64))
            ws = int((u * w).sum(dtype=np.uint64))
        out.append(f"{name}: nulls={nulls} s={s} w={ws}{extra}")
    return out

def best(f, reps):
    b = 1e9
    for _ in range(reps):
        t0 = time.perf_counter(); f(); b = min(b, time.perf_counter() - t0)
    return b * 1000

def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    reps = 5
    if "--reps" in sys.argv:
        reps = int(sys.argv[sys.argv.index("--reps") + 1]); args = [a for a in args if a != str(reps)]
    path = args[0]
    data = open(path, "rb").read()
    t = pq.read_table(pa.BufferReader(data))
    print(f"rows={t.num_rows}")
    for line in checksums(t):
        print(line)
    if "--no-time" in sys.argv:
        return
    import polars as pl, io, os
    pa.set_cpu_count(os.cpu_count()); pa.set_io_thread_count(os.cpu_count())
    tm = best(lambda: pq.read_table(pa.BufferReader(data), use_threads=True), reps)
    t1 = best(lambda: pq.read_table(pa.BufferReader(data), use_threads=False), reps)
    pm = best(lambda: pl.read_parquet(io.BytesIO(data), parallel="columns"), reps)
    pr = best(lambda: pl.read_parquet(io.BytesIO(data), parallel="row_groups"), reps)
    print(f"pyarrow 1 thread: {t1:.1f} ms; pyarrow multi-thread: {tm:.1f} ms")
    print(f"polars parallel=columns: {pm:.1f} ms; polars parallel=row_groups: {pr:.1f} ms")
    # polars 1 thread: precisa de POLARS_MAX_THREADS=1 antes de importar; subprocesso
    import subprocess
    code = ("import polars as pl, io, time, sys; d=open(sys.argv[1],'rb').read(); b=1e9\n"
            f"for _ in range({reps}):\n t0=time.perf_counter(); pl.read_parquet(io.BytesIO(d)); b=min(b,time.perf_counter()-t0)\n"
            "print(f'{b*1000:.1f}')")
    env = dict(os.environ, POLARS_MAX_THREADS="1")
    r = subprocess.run([sys.executable, "-I", "-c", code, path], env=env, capture_output=True, text=True)
    print(f"polars 1 thread: {r.stdout.strip()} ms {r.stderr.strip()[-200:]}")

if __name__ == "__main__":
    main()
