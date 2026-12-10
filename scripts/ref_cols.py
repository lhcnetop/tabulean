import sys, time, pyarrow as pa, pyarrow.parquet as pq
pa.set_cpu_count(1)
for path in sys.argv[1:]:
    data = open(path, "rb").read(); print(path)
    for c in ["id", "price", "qty", "flag"]:
        best = 1e9
        for _ in range(7):
            t0 = time.perf_counter(); pq.read_table(pa.BufferReader(data), columns=[c], use_threads=False); best = min(best, time.perf_counter()-t0)
        print(f"  {c}: {best*1e6:.0f} µs")
