"""Gera casos de teste zstd (via pyarrow.compress): python -I scripts/gen_zst.py DIR"""
import sys, os, random, struct
import pyarrow as pa
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
rnd = random.Random(7)
words = [bytes(rnd.choice(b"abcdefghijklmnopqrstuvwxyz") for _ in range(rnd.randint(1, 9))) for _ in range(3000)]
text = b" ".join(rnd.choice(words) for _ in range(400000))
rb = bytes(rnd.getrandbits(8) for _ in range(300000))
skew = bytes(min(255, int(rnd.expovariate(0.02))) for _ in range(800000))
nums = b"".join(struct.pack("<d", round(rnd.random() * 50, 2)) for _ in range(200000))
ts = b"".join(struct.pack("<q", 1672531200000000 + i * 997 + rnd.randint(0, 50) * 1000000) for i in range(300000))
cases = {"text": text, "random": rb, "zeros": bytes(1000000), "skew": skew, "doubles": nums, "ts": ts,
         "tiny": b"a", "small": text[:100], "mid": text[:5000]}
for name, data in cases.items():
    for lvl in [1, 3, 9, 19]:
        if lvl == 19 and len(data) > 1000000: continue
        c = pa.Codec("zstd", compression_level=lvl).compress(data, asbytes=True)
        open(f"{out}/{name}_l{lvl}", "wb").write(data)
        open(f"{out}/{name}_l{lvl}.zst", "wb").write(c)
# dois frames concatenados
a = pa.Codec("zstd").compress(text[:70000], asbytes=True); b = pa.Codec("zstd").compress(skew[:50000], asbytes=True)
open(f"{out}/two", "wb").write(text[:70000] + skew[:50000]); open(f"{out}/two.zst", "wb").write(a + b)
