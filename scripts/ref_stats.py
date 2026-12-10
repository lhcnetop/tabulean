import sys, time, json, numpy as np, pyarrow as pa, pyarrow.parquet as pq
pa.set_cpu_count(1); pa.set_io_thread_count(1)
for path in sys.argv[1:]:
    data = open(path, "rb").read()
    best = 1e9
    for _ in range(5):
        t0 = time.perf_counter(); t = pq.read_table(pa.BufferReader(data), use_threads=False); best = min(best, time.perf_counter() - t0)
    out = []
    for c in ["id", "price", "qty", "flag"]:
        col = t.column(c).combine_chunks()
        m = col.is_valid().to_numpy(zero_copy_only=False)
        v = col.to_numpy(zero_copy_only=False)
        v = np.where(m, v, 0).astype(np.float64)
        w = (np.arange(len(v)) % 7 + 1).astype(np.float64)
        out.append(f"{c}=({int((~m).sum())},{v.sum():.6f},{(v*w).sum():.6f})")
    print(f"{path}: pyarrow(1 thread) read={best*1000:.1f}ms " + " ".join(out))
