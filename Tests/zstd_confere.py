"""Confere com a libzstd (pyarrow) os casos gravados por `zstd-check --out DIR`: python -I Tests/zstd_confere.py DIR"""
import sys, glob, pyarrow as pa
c = pa.Codec("zstd"); bad = n = 0
for z in sorted(glob.glob(sys.argv[1] + "/*.zst")):
    raw = open(z[:-4] + ".raw", "rb").read(); n += 1
    try: ok = c.decompress(open(z, "rb").read(), decompressed_size=len(raw), asbytes=True) == raw
    except Exception as e: ok = False; print(z, e)
    if not ok: bad += 1; print("FALHOU", z)
print(f"{n} casos, {bad} falhas na libzstd"); sys.exit(bad > 0)
