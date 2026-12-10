"""Gera casos de teste gzip variados: python -I scripts/gen_gz.py DIR [taxi.parquet]"""
import sys, os, zlib, gzip, random
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
rnd = random.Random(7)
def gz(data, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, wbits=31):
    c = zlib.compressobj(level, zlib.DEFLATED, wbits, 9, strategy)
    return c.compress(data) + c.flush()
words = [bytes(rnd.choice(b"abcdefghijklmnopqrstuvwxyz") for _ in range(rnd.randint(1, 9))) for _ in range(3000)]
text = b" ".join(rnd.choice(words) for _ in range(400000))
rb = bytes(rnd.getrandbits(8) for _ in range(300000))
zeros = bytes(1000000)
skew = bytes(min(255, int(rnd.expovariate(0.02))) for _ in range(800000))   # códigos longos
import struct
nums = b"".join(struct.pack("<d", round(rnd.random() * 50, 2)) for _ in range(200000))
cases = {
    "text6": (text, dict()), "text1": (text, dict(level=1)), "text9": (text, dict(level=9)),
    "stored": (text[:200000], dict(level=0)), "random": (rb, dict()), "zeros": (zeros, dict()),
    "fixed": (text[:300000], dict(strategy=zlib.Z_FIXED)), "huffonly": (skew, dict(strategy=zlib.Z_HUFFMAN_ONLY)),
    "rle": (skew, dict(strategy=zlib.Z_RLE)), "skew": (skew, dict(level=9)), "doubles": (nums, dict()),
    "tiny": (b"a", dict()), "empty1": (b"x" * 3, dict(level=0)),
}
for name, (data, kw) in cases.items():
    open(f"{out}/{name}", "wb").write(data)
    open(f"{out}/{name}.gz", "wb").write(gz(data, **kw))
# multi-membro + cabeçalho com FNAME
open(f"{out}/multi", "wb").write(text[:100000] + skew[:50000])
open(f"{out}/multi.gz", "wb").write(gzip.compress(text[:100000]) + gzip.compress(skew[:50000]))
import io
b = io.BytesIO(); g = gzip.GzipFile(filename="nome.txt", mode="wb", fileobj=b); g.write(text[:5000]); g.close()
open(f"{out}/fname", "wb").write(text[:5000]); open(f"{out}/fname.gz", "wb").write(b.getvalue())
