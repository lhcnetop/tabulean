"""Encodings que outros escritores usam: grava com o pyarrow, copia com parquet-copy e compara; depois
corta e altera páginas. O leitor tem de dar os mesmos valores ou um erro, e nunca travar ou cair.

uso: python -I Tests/parquet_encodings.py parquet-copy PASTA [N]     (N arquivos alterados; padrão 400)
"""
import pathlib, random, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
import pyarrow as pa, pyarrow.parquet as pq

exe, d = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve()
N = int(sys.argv[3]) if len(sys.argv) > 3 else 400
d.mkdir(parents=True, exist_ok=True)
rng = random.Random(7)


def ints(bits, n):
    """Colunas inteiras que exercitam cada largura de diferença, com extremos que dão a volta."""
    lo, hi = -2 ** (bits - 1), 2 ** (bits - 1) - 1
    walk = [0]
    for _ in range(n):
        walk.append(max(lo, min(hi, walk[-1] + rng.randrange(-5, 60))))
    cols = {"zero": [0] * n, "seq": list(range(n)), "desc": [hi - 3 * i for i in range(n)], "walk": walk[:n],
            "ext": [rng.choice([lo, hi, 0, -1, 1]) for _ in range(n)], "full": [rng.randrange(lo, hi + 1) for _ in range(n)]}
    for w in range(1, bits, 7):
        cols[f"w{w}"] = [rng.randrange(0, 2 ** w) for _ in range(n)]
    return cols


def with_nulls(xs, p):
    return [None if rng.random() < p else x for x in xs]


def decimals(n, p, prec, scale):
    top = 10 ** prec - 1
    return pa.array([x if x is None else Decimal(x).scaleb(-scale) for x in with_nulls([rng.choice([top, -top, 0, rng.randrange(-top, top + 1)]) for _ in range(n)], p)],
                    pa.decimal128(prec, scale))


def case_delta(n, p):
    cols = {}
    for bits, t in ((32, pa.int32()), (64, pa.int64())):
        for k, xs in ints(bits, n).items():
            cols[f"{k}_{bits}"] = pa.array(with_nulls(xs, p), t)
    cols["ts"] = pa.array(with_nulls([1_700_000_000_000_000 + 1_000_003 * i for i in range(n)], p), pa.timestamp("us"))
    cols["ts_ms"] = pa.array(with_nulls([1_700_000_000_000 + 1_003 * i for i in range(n)], p), pa.timestamp("ms"))
    cols["h_us"] = pa.array(with_nulls([86_399_999_999 * i // max(n, 1) for i in range(n)], p), pa.time64("us"))
    cols["h_ns"] = pa.array(with_nulls([86_399_999_999_999 * i // max(n, 1) for i in range(n)], p), pa.time64("ns"))
    cols["ts_ns"] = pa.array(with_nulls([1_700_000_000_000_000_000 + 1_000_000_007 * i for i in range(n)], p), pa.timestamp("ns"))
    cols["d"] = pa.array(with_nulls(ints(32, n)["full"], p), pa.date32())
    cols["dec9"], cols["dec18"] = decimals(n, p, 9, 2), decimals(n, p, 18, 5)
    return pa.table(cols), "DELTA_BINARY_PACKED"


def case_split(n, p):
    cols = {"f32": pa.array(with_nulls([struct.unpack("f", struct.pack("f", rng.uniform(-1e6, 1e6)))[0] for _ in range(n)], p), pa.float32()),
            "f64": pa.array(with_nulls([rng.choice([rng.uniform(-1, 1), float("inf"), -0.0, 5e-324]) for _ in range(n)], p), pa.float64()),
            "i32": pa.array(with_nulls(ints(32, n)["full"], p), pa.int32()), "i64": pa.array(with_nulls(ints(64, n)["full"], p), pa.int64()),
            "i8": pa.array(with_nulls(ints(8, n)["full"], p), pa.int8()), "u16": pa.array(with_nulls([x + 2**15 for x in ints(16, n)["full"]], p), pa.uint16()),
            "u32": pa.array(with_nulls([x + 2**31 for x in ints(32, n)["full"]], p), pa.uint32()), "u64": pa.array(with_nulls([x + 2**63 for x in ints(64, n)["full"]], p), pa.uint64()),
            "ts": pa.array(with_nulls([rng.randrange(0, 2 ** 51) for _ in range(n)], p), pa.timestamp("us")),
            "ts_ms": pa.array(with_nulls([rng.randrange(0, 2 ** 41) for _ in range(n)], p), pa.timestamp("ms")),
            "h_us": pa.array(with_nulls([rng.randrange(0, 86_400_000_000) for _ in range(n)], p), pa.time64("us")),
            "h_ns": pa.array(with_nulls([rng.randrange(0, 86_400_000_000_000) for _ in range(n)], p), pa.time64("ns")),
            "ts_ns": pa.array(with_nulls([rng.randrange(0, 2 ** 61) for _ in range(n)], p), pa.timestamp("ns")),
            "d": pa.array(with_nulls(ints(32, n)["full"], p), pa.date32()),
            "dec4": decimals(n, p, 4, 4), "dec10": decimals(n, p, 10, 2), "dec18": decimals(n, p, 18, 0)}
    return pa.table(cols), "BYTE_STREAM_SPLIT"


def texts(n):
    """Textos que repetem ou não o começo do anterior, vazios, longos e com caracteres de vários bytes."""
    abc = "aé漢😀 z"
    return {"vazio": [""] * n, "curto": [rng.choice(["a", "bc", "", "Olá"]) for _ in range(n)], "ordenado": [f"cliente/{i:09}" for i in range(n)],
            "acento": ["é" * (i % 5) + "è" * (i % 3) for i in range(n)], "igual": ["o mesmo texto de sempre"] * n,
            "longo": ["x" * rng.randrange(0, 300) + str(i) for i in range(n)],
            "solto": ["".join(rng.choice(abc) for _ in range(rng.randrange(0, 20))) for _ in range(n)]}


def case_text(enc):
    return lambda n, p: (pa.table({k: pa.array(with_nulls(xs, p), pa.string()) for k, xs in texts(n).items()}), enc)


CASES = {"delta": case_delta, "bytes": case_split, "tamanhos": case_text("DELTA_LENGTH_BYTE_ARRAY"), "prefixos": case_text("DELTA_BYTE_ARRAY")}


def copy(src, out, *opts):
    return subprocess.run([exe, src, out, *opts], capture_output=True, text=True, encoding="utf-8", timeout=120)


def values(col):
    # o `date` do Python só vai do ano 1 ao 9999
    # e o `datetime` não tem nanossegundos
    if pa.types.is_time64(col.type):
        col = col.cast(pa.time64("ns")).cast(pa.int64())
    to = pa.int32() if pa.types.is_date32(col.type) else pa.int64() if pa.types.is_timestamp(col.type) else col.type
    return col.cast(to).to_pylist()


def main():
    files, bad = [], 0
    for name, make in CASES.items():
        for n in (0, 1, 2, 31, 32, 33, 128, 129, 1000, 5000):
            for p in (0.0, 0.3, 1.0):
                table, enc = make(n, p)
                for v in ("1.0", "2.0"):
                    for codec in ("none", "snappy"):
                        f = d / f"{name}_{n}_{p}_{v}_{codec}.parquet"
                        pq.write_table(table, f, use_dictionary=False, column_encoding={c: enc for c in table.column_names},
                                       data_page_version=v, compression=codec, data_page_size=rng.choice([200, 4096, 1 << 20]), write_batch_size=64,
                                       store_decimal_as_integer=name == "delta")
                        if n:
                            encs = pq.ParquetFile(f).metadata.row_group(0).column(0).encodings
                            assert enc in encs, (f, encs)
                        files.append((f, table))

    def one(job):
        f, table = job
        # regrava em Snappy e em ZSTD, e o pyarrow lê de volta
        for codec, opts in (("SNAPPY", []), ("ZSTD", ["--codec", "6", "--page", "1000"] + (["--v2"] if "2.0" in f.name else []))):
            out = f.with_suffix("." + codec)
            r = copy(f, out, *opts)
            if r.returncode != 0:
                return f"{f.name} {codec}: {r.stdout}{r.stderr}"
            got = pq.read_table(out)
            if table.num_rows and pq.ParquetFile(out).metadata.row_group(0).column(0).compression != codec:
                return f"{f.name}: não está em {codec}"
            for c in table.column_names:
                # o leitor traz TIME de microssegundos para nanossegundos
                want = pa.time64("ns") if pa.types.is_time64(table[c].type) else table[c].type
                if got[c].type != want or values(got[c]) != values(table[c]):
                    return f"{f.name} {codec}: coluna {c} difere"
        return None

    with ThreadPoolExecutor(8) as ex:
        for r in ex.map(one, files):
            if r:
                bad += 1
                print(r[:500])
    print(f"arquivos={len(files)} falhas={bad}")

    # dados estragados: bytes trocados, trechos zerados e trechos tirados do meio (o rodapé continua no lugar)
    plain = [f for f, t in files if "none" in f.name and t.num_rows >= 31]
    stats = {"ok": 0, "erro": 0, "queda": 0}

    def fuzz(k):
        r = random.Random(k)
        b = bytearray(r.choice(plain).read_bytes())
        foot = len(b) - 8 - int.from_bytes(b[-8:-4], "little")
        for _ in range(r.choice([1, 1, 2, 8])):
            i = r.randrange(4, foot)
            m = r.random()
            if m < 0.5:
                b[i] = r.randrange(256)
            elif m < 0.7:
                b[i] ^= 1 << r.randrange(8)
            elif m < 0.85:
                j = min(foot, i + r.randrange(1, 40)); b[i:j] = bytes(j - i)
            else:
                j = min(foot, i + r.randrange(1, 40)); b[i:j] = b"\xff" * (j - i)
        f = d / f"fuzz{k}.parquet"
        f.write_bytes(b)
        try:
            p = copy(f, f.with_suffix(".out"))
        except subprocess.TimeoutExpired:
            return "queda", f"{f.name}: travou"
        if p.returncode == 0:
            res = "ok", None
        elif p.returncode == 1 and "PANIC" not in p.stderr and "INTERNAL" not in p.stderr:
            res = "erro", None
        else:
            return "queda", f"{f.name}: {p.returncode} {p.stderr[-300:]}"
        f.unlink()
        return res

    with ThreadPoolExecutor(8) as ex:
        for kind, msg in ex.map(fuzz, range(N)):
            stats[kind] += 1
            if msg:
                print(msg)
    print("alterados:", stats)
    return 1 if bad or stats["queda"] or not files else 0


if __name__ == "__main__":
    sys.exit(main())
