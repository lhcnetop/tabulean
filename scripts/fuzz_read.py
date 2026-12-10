"""Fuzz do leitor: muta bytes de Parquets e roda parquet-copy; o leitor tem de terminar com
sucesso ou com erro (código 1) — nunca pânico, crash ou travamento.

uso: python -I scripts/fuzz_read.py exe N arquivo.parquet...
"""
import sys, os, random, subprocess, tempfile
exe, n, files = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
rng = random.Random(1)
tmp = tempfile.mkdtemp()
stats = {"ok": 0, "erro": 0, "crash": 0, "timeout": 0}
for k in range(n):
    f = rng.choice(files)
    b = bytearray(open(f, "rb").read())
    for _ in range(rng.choice([1, 1, 2, 4, 16])):
        i = rng.randrange(len(b))
        b[i] = rng.randrange(256) if rng.random() < 0.7 else b[i] ^ (1 << rng.randrange(8))
    p = os.path.join(tmp, "m.parquet")
    open(p, "wb").write(b)
    try:
        r = subprocess.run([exe, p, os.path.join(tmp, "o.parquet")], capture_output=True, timeout=60)
        if r.returncode == 0: stats["ok"] += 1
        elif r.returncode == 1 and b"PANIC" not in r.stderr and b"INTERNAL" not in r.stderr: stats["erro"] += 1
        else:
            stats["crash"] += 1
            print("CRASH", k, f, r.returncode, r.stderr[-300:])
            open(os.path.join(tmp, f"crash{k}.parquet"), "wb").write(b)
    except subprocess.TimeoutExpired:
        stats["timeout"] += 1; print("TIMEOUT", k, f)
print(stats, "pasta:", tmp)
