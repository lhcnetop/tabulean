"""Confere a leitura seletiva (Tests/ParquetSeletivo.lean) contra o pyarrow.

uso: python -I Tests/parquet_seletivo.py caminho/parquet-seletivo[.exe] pasta-temporaria [arquivo.parquet coluna]...

Gera arquivos com vários row groups (nulos, blocos só de nulos, NaN, +-0, unicode, textos longos,
inteiros sem sinal), com, sem e com parte das estatísticas, gravados pelo pyarrow e pelo polars.
Para cada consulta (colunas, filtro) compara linhas e checksums com o pyarrow e o número de blocos
lidos com o que as estatísticas vistas pelo pyarrow permitem pular. Depois repete a consulta num
arquivo em que os bytes de tudo o que não era necessário (outras colunas e blocos pulados) foram
destruídos: o resultado tem de ser o mesmo.
No fim, confere que cada tipo do pyarrow e do polars é lido com o valor certo ou recusado.
"""
import os, subprocess, sys, random
import numpy as np, pyarrow as pa, pyarrow.parquet as pq

sys.stdout.reconfigure(encoding="utf-8")
M = (1 << 64) - 1
NAN = float("nan")
exe, out = os.path.abspath(sys.argv[1]), sys.argv[2]
os.makedirs(out, exist_ok=True)
rng = np.random.default_rng(11)
rnd = random.Random(11)

def mask(n, p): return rng.random(n) < p

def decimals(v, p, s, nulls):
    """`v` em unidades de 10**-s, em 16 bytes."""
    v = np.asarray(v, dtype=np.int64)
    return pa.Array.from_buffers(pa.decimal128(p, s), len(v), [pa.array(~nulls).buffers()[1], pa.py_buffer(np.stack([v, v >> 63], axis=1).tobytes())])

def units(v, ty): return v if v is None else int(v.scaleb(ty.scale))

def table(n, g):
    """Colunas com faixas diferentes em cada bloco de g linhas."""
    blk = np.arange(n) // g
    nulls = mask(n, 0.15) | (blk % 4 == 2)            # um bloco em cada quatro só de nulos
    f = blk * 10.0 + rng.random(n) * 5
    f[blk % 3 == 1] = np.where(mask(n, 0.2), NAN, f)[blk % 3 == 1]
    f[blk == 3] = NAN                                  # bloco só de NaN
    f[blk == 0] = np.where(mask(n, 0.5), -0.0, 0.0)[blk == 0]
    words = ["", "a", "maçã", "日本語", "z" * 100, "emoji 🚀", "é" * 70]
    s = [None if nulls[i] else words[int(blk[i]) % len(words)] + str(i % 5) for i in range(n)]
    i32 = (blk * 100 + rng.integers(0, 50, n)).astype(np.int32)
    return pa.table({
        "i64": pa.array(np.sort(rng.integers(-2**62, 2**62, n))),
        "i32": pa.array(i32 - 250, mask=nulls),
        "i8": pa.array((blk % 12 * 20 + rng.integers(0, 15, n) - 120).astype(np.int8), mask=nulls),
        "u8": pa.array((blk % 12 * 20 + rng.integers(0, 15, n)).astype(np.uint8), mask=mask(n, 0.1)),
        "i16": pa.array((blk % 60 * 1000 + rng.integers(0, 500, n) - 30000).astype(np.int16), mask=nulls),
        "u16": pa.array((blk % 60 * 1000 + rng.integers(0, 500, n) + 5000).astype(np.uint16)),
        "u32": pa.array((blk % 12 * 350_000_000 + rng.integers(0, 10**8, n)).astype(np.uint32), mask=nulls),
        "u64": pa.array((blk % 12).astype(np.uint64) * np.uint64(1_500_000_000_000_000_000) + rng.integers(0, 10**18, n).astype(np.uint64), mask=mask(n, 0.1)),
        "f64": pa.array(f, mask=mask(n, 0.1), from_pandas=False),
        "f32": pa.array(f.astype(np.float32), from_pandas=False),
        "s": pa.array(s, type=pa.string()),
        "b": pa.array(np.where(blk % 3 == 0, False, np.where(blk % 3 == 1, True, mask(n, 0.5))), mask=mask(n, 0.1)),
        "ts": pa.array(blk * 10**12 + rng.integers(0, 10**11, n) - 2 * 10**12, type=pa.timestamp("us"), mask=nulls),
        "d": pa.array((blk * 1000 + rng.integers(0, 500, n) - 2000).astype(np.int32), mask=nulls).cast(pa.date32()),
        "dec": decimals(blk * 10**9 + rng.integers(0, 10**8, n) - 3 * 10**9, 15, 4, nulls),
        "nulo": pa.array([None] * n, type=pa.int64()),
    })

def fnv(b):
    h = 0xcbf29ce484222325
    for x in b: h = ((h ^ x) * 0x100000001b3) & M
    return h

def u64(ty, v):
    if pa.types.is_string(ty) or pa.types.is_large_string(ty): return fnv(v.encode())
    if pa.types.is_float64(ty): return int(np.float64(v).view(np.uint64))
    if pa.types.is_float32(ty): return int(np.float32(v).view(np.uint32))
    return int(v) & M

def pylist(col):
    ty = col.type
    if pa.types.is_timestamp(ty) or pa.types.is_time64(ty): col = col.cast(pa.int64())
    if pa.types.is_date32(ty): col = col.cast(pa.int32())
    if pa.types.is_decimal(ty): return ty, [units(v, ty) for v in col.to_pylist()]
    return ty, col.to_pylist()

def sums(t, keep):
    out = []
    for nm in t.column_names:
        ty, vs = pylist(t.column(nm))
        a = s = w = 0
        k = 0
        for v, ok in zip(vs, keep):
            if not ok: continue
            k += 1
            if v is None: a += 1
            else:
                u = u64(ty, v); s = (s + u) & M; w = (w + u * k) & M
        out.append(f"{nm}:{a}:{s}:{w}")
    return out

def isnan(v): return isinstance(v, float) and v != v
def lt(a, b): return not isnan(a) and (isnan(b) or a < b)    # ordem do polars: NaN é o maior
OPS = {
    "all": lambda v, x: True,
    "isnull": lambda v, x: v is None,
    "notnull": lambda v, x: v is not None,
    "<": lambda v, x: v is not None and lt(v, x),
    "<=": lambda v, x: v is not None and not lt(x, v),
    ">": lambda v, x: v is not None and lt(x, v),
    ">=": lambda v, x: v is not None and not lt(v, x),
    "==": lambda v, x: v is not None and (v == x or (isnan(v) and isnan(x))),
}
key = lambda v: v.encode() if isinstance(v, str) else v    # ordem de bytes

def enc(ty, x):
    if x is None: return "-"
    if pa.types.is_floating(ty): return str(u64(ty, x))
    return str(int(x)) if not isinstance(x, str) else x

def asphys(ty, v):
    if pa.types.is_decimal(ty): return units(v, ty)
    if pa.types.is_timestamp(ty): return pa.scalar(v, ty).cast(pa.int64()).as_py()
    return pa.scalar(v, ty).cast(pa.int32()).as_py() if pa.types.is_date32(ty) else v

def may(op, x, st, rows, ty):
    """O bloco pode ter linha que passa, segundo as estatísticas que o pyarrow mostra?"""
    if op == ">" and isnan(x): return False        # nada é maior que NaN, com ou sem estatística
    if op == "all" or st is None: return True
    if op == "isnull": return not (st.has_null_count and st.null_count == 0)
    if op == "notnull": return not (st.has_null_count and st.null_count == rows)
    # float: pode haver NaN, maior que tudo, e a estatística não o mostra
    if pa.types.is_floating(ty) and op in (">", ">="): return True
    if not st.has_min_max: return True
    lo, hi = key(asphys(ty, st.min)), key(asphys(ty, st.max))
    x = key(x)
    if isnan(lo) or isnan(hi) or lo > hi: return True
    return {"<": lt(lo, x), "<=": not lt(x, lo), ">": x < hi, ">=": x <= hi, "==": isnan(x) or lo <= x <= hi}[op]

def queries(path, cols=None, nq=3):
    f = pq.ParquetFile(path); names = cols or f.schema_arrow.names
    for c in names:
        ty, vs = pylist(f.read([c]).column(c))
        nn = [v for v in vs if v is not None]
        yield c, "all", None
        yield c, "isnull", None
        yield c, "notnull", None
        cands = rnd.sample(nn, min(nq, len(nn)))
        if nn:
            fin = [v for v in nn if not isnan(v)]
            if fin: cands += [min(fin, key=key), max(fin, key=key)]
        if pa.types.is_floating(ty): cands += [NAN, 0.0, -0.0, float("inf")]
        if pa.types.is_string(ty) or pa.types.is_large_string(ty): cands += ["", "zzz", "é"]
        for x in cands:
            for op in ["<", "<=", ">", ">=", "=="]: yield c, op, x

def spoil(path, dst, cols, groups):
    """Destrói os bytes de dados que a consulta não deveria tocar."""
    md = pq.ParquetFile(path).metadata
    b = bytearray(open(path, "rb").read())
    for g in range(md.num_row_groups):
        for j in range(md.num_columns):
            c = md.row_group(g).column(j)
            if g in groups and c.path_in_schema in cols: continue
            a = c.data_page_offset
            if c.has_dictionary_page and c.dictionary_page_offset: a = min(a, c.dictionary_page_offset)
            b[a:a + c.total_compressed_size] = b"\xff" * c.total_compressed_size
    open(dst, "wb").write(b)

files = []      # (caminho, colunas com estatística utilizável ou None = todas)
def put(nm, t, g, **kw):
    p = os.path.join(out, nm + ".parquet"); pq.write_table(t, p, row_group_size=g, **kw); files.append(p)
t = table(1200, 100)
put("com_stats", t, 100)
put("sem_stats", t, 100, write_statistics=False)
put("stats_parciais", t, 100, write_statistics=["i64", "s"])
put("v2_zstd", t, 100, data_page_version="2.0", compression="zstd")
put("plain_gzip", t, 100, use_dictionary=False, compression="gzip")
put("um_bloco", t, 5000)
put("decimal_em_inteiro", t, 100, store_decimal_as_integer=True)
put("vazio", t.slice(0, 0), 100)
put("bloco_de_7", table(50, 7), 7, compression="none")
put("bloco_de_13_v2", table(120, 13), 13, data_page_version="2.0")
put("paginas_de_5", table(120, 37), 37, data_page_size=8, write_batch_size=5)
try:
    import polars as pl
    p = os.path.join(out, "polars.parquet")
    pl.from_arrow(t).write_parquet(p, row_group_size=100, statistics="full"); files.append(p)
    p = os.path.join(out, "polars_sem.parquet")
    pl.from_arrow(t).write_parquet(p, row_group_size=100, statistics=False); files.append(p)
except ImportError:
    print("polars ausente: arquivos do polars não testados")

work, info = [], []
def add(path, cols, c, op, x, full, md):
    ty = full.schema.field(c).type
    _, vs = pylist(full.column(c))
    keep = [OPS[op](key(v), key(x)) for v in vs]
    j = md.schema.names.index(c)
    groups = []
    for g in range(md.num_row_groups):
        cc = md.row_group(g).column(j)
        st = cc.statistics if cc.is_stats_set else None
        if may(op, x, st, md.row_group(g).num_rows, ty): groups.append(g)
    exp = (len(groups), md.num_row_groups, sum(keep), sums(full.select(cols), keep))
    line = "\t".join([",".join(cols), c, op, enc(ty, x)])
    work.append(path + "\t" + line); info.append((path, line, exp, "igual"))
    if groups != list(range(md.num_row_groups)) or len(cols) < len(md.schema.names):
        dst = os.path.join(out, f"estragado_{len(work)}.parquet")
        spoil(path, dst, cols, groups)
        work.append(dst + "\t" + line)
        # um bloco pulado sem linhas não tem o que estragar
        perdeu = any(md.row_group(g).num_rows for g in range(md.num_row_groups) if g not in groups)
        info.append((dst, line, exp, "ilegivel" if perdeu else "igual"))

for p in files:
    f = pq.ParquetFile(p); full = f.read(); md = f.metadata
    names = full.schema.names
    for c, op, x in queries(p):
        others = [n for n in names if n != c]
        add(p, [c] + rnd.sample(others, rnd.randint(0, 2)), c, op, x, full, md)

# inteiros sem sinal: gravados com estatística na ordem sem sinal
for bits, ty in (16, pa.uint16()), (32, pa.uint32()), (64, pa.uint64()):
    c = f"u{bits}"
    vs = [1, 2, 2**bits - 5, 7, 2**(bits - 1), 2**(bits - 1) + 9]
    u = pa.table({c: pa.array(vs, type=ty)})
    p = os.path.join(out, f"uint{bits}.parquet"); pq.write_table(u, p, row_group_size=2)
    for op, x, k in [("<", 1, 0), (">", 5, 2), ("==", 2**bits - 5, 1)]:
        keep = [OPS[op](v, x) for v in vs]
        line = f"{c}\t{c}\t{op}\t{x}"
        work.append(p + "\t" + line); info.append((p, line, (k, 3, sum(keep), sums(u, keep)), "igual"))

# arquivos grandes dados na linha de comando: três colunas, filtros na coluna indicada
big = sys.argv[3:]
for path, c in zip(big[::2], big[1::2]):
    f = pq.ParquetFile(path); md = f.metadata
    cols = [c] + [n for n in f.schema_arrow.names if n != c][:2]
    full = f.read(cols)
    ty, vs = pylist(full.column(c))
    nn = sorted(v for v in vs if v is not None)
    for op, x in [("<", nn[len(nn) // 50]), (">", nn[-len(nn) // 50]), ("==", nn[len(nn) // 2])]:
        add(path, cols, c, op, x, full, md)

qf = os.path.join(out, "consultas.txt")
open(qf, "w", encoding="utf-8", newline="\n").write("\n".join(work) + "\n")
r = subprocess.run([exe, "--consultas", qf], capture_output=True)
lines = r.stdout.decode("utf-8").splitlines()
print(lines[0])
bad = 0 if lines[0].endswith("falhas: 0") else 1
lines = lines[len(lines) - len(work):] if len(lines) >= len(work) else lines
skipped = spoiled = 0
if len(lines) != len(work):
    print(f"FALHOU: {len(lines)} respostas para {len(work)} consultas", r.stderr.decode("utf-8")[-500:]); sys.exit(1)
for got, (path, line, (k, tot, n, s), st) in zip(lines, info):
    want = f"{k}/{tot} {st} {n} " + " ".join(s)
    skipped += k < tot; spoiled += "estragado" in path
    # sem bloco pulado nem outra coluna, o arquivo estragado pode continuar legível: só importa o resultado
    if got != want:
        bad += 1
        if bad <= 10: print("DIFERE", os.path.basename(path), repr(line), "\n  lean:   ", got[:300], "\n  pyarrow:", want[:300])

# Tipos: cada coluna volta com os valores do pyarrow ou é recusada, com a coluna e o tipo na mensagem.
from decimal import Decimal
import datetime as dt
D = lambda *a: [None if x is None else Decimal(x) for x in a]
T0 = dt.datetime(2024, 2, 29, 23, 59, 59)
TIPOS = [  # nome, coluna, tipo lido ou trecho do erro
    ("bool", pa.array([True, None, False]), "bool"),
    ("i8", pa.array([-128, None, 127], pa.int8()), "int8"), ("i16", pa.array([-2**15, None, 2**15 - 1], pa.int16()), "int16"),
    ("u8", pa.array([0, None, 255], pa.uint8()), "uint8"), ("u16", pa.array([0, None, 65535], pa.uint16()), "uint16"),
    ("i32", pa.array([-2**31, None, 2**31 - 1], pa.int32()), "int32"), ("i64", pa.array([-2**63, None, 2**63 - 1]), "int64"),
    ("f32", pa.array([1.5, None, -0.0], pa.float32()), "float32"), ("f64", pa.array([1.5, None, -0.0]), "float64"),
    ("s", pa.array(["maçã", None, ""]), "utf8"), ("ls", pa.array(["maçã", None, ""], pa.large_string()), "utf8"),
    ("cat", pa.array(["a", None, "b"]).dictionary_encode(), "utf8"),
    ("us", pa.array([T0, None, T0], pa.timestamp("us")), "timestamp"),
    ("us_utc", pa.array([T0, None, T0], pa.timestamp("us", "UTC")), "timestamp"),
    ("so_nulos", pa.nulls(3), "int32"),
    ("bin_texto", pa.array([b"abc", None, b""]), "utf8"),
    ("u32", pa.array([0, None, 4000000000], pa.uint32()), "uint32"),
    ("u64", pa.array([0, None, 2**64 - 1], pa.uint64()), "uint64"),
    ("dec32", pa.array(D("1.50", None, "-2.25"), pa.decimal128(7, 2)), "decimal(7,2)"),
    ("dec64", pa.array(D("1.50", None, "-2.25"), pa.decimal128(15, 2)), "decimal(15,2)"),
    ("dec128", pa.array(D("1.50", None, "-2.25"), pa.decimal128(30, 2)), "decimal(30,2)"),
    ("ms", pa.array([T0, None, T0], pa.timestamp("ms")), "timestampMs"),
    ("ns", pa.array([T0, None, T0], pa.timestamp("ns")), "timestampNs"),
    ("date", pa.array([T0.date(), None, T0.date()]), "date"),
    ("t32", pa.array([1, None, 2], pa.time32("ms")), "INT32 com TIME em milissegundos"),
    ("t64", pa.array([1, None, 2], pa.time64("us")), "time"),
    ("t64n", pa.array([1, None, 2], pa.time64("ns")), "time"),
    ("f16", pa.array(np.array([1.5, 2, 3], np.float16)), "com FLOAT16"),
    ("fixo", pa.array([b"abcd", None, b"efgh"], pa.binary(4)), "FIXED_LEN_BYTE_ARRAY"),
]
def tipos(p, names):
    """(nome -> linha) da saída do programa para o arquivo p."""
    r = subprocess.run([exe, "--tipos", p], capture_output=True)
    ls = [l.split("\t") for l in r.stdout.decode("utf-8").splitlines()[1:]]
    if r.returncode != 0 or [l[0] for l in ls] != names: print("FALHOU --tipos", r.stdout.decode("utf-8")[-600:], r.stderr.decode("utf-8")[-600:])
    return {l[0]: l[1:] for l in ls}

ALVO = {"bool": pa.bool_(), "int8": pa.int8(), "int16": pa.int16(), "uint8": pa.uint8(), "uint16": pa.uint16(), "uint32": pa.uint32(), "uint64": pa.uint64(),
        "int32": pa.int32(), "int64": pa.int64(), "float32": pa.float32(), "float64": pa.float64(),
        "utf8": pa.string(), "timestamp": pa.timestamp("us"), "date": pa.date32(),
        "timestampMs": pa.timestamp("ms"), "timestampNs": pa.timestamp("ns"), "time": pa.time64("ns"),
        "decimal(7,2)": pa.decimal128(7, 2), "decimal(15,2)": pa.decimal128(15, 2), "decimal(30,2)": pa.decimal128(30, 2)}
def confere_tipos(p, cols):
    global bad
    got = tipos(p, [n for n, _, _ in cols])
    for n, a, want in cols:
        g = got.get(n, ["?", "?"])
        if want in ALVO: exp = [want, sums(pa.table({n: a.cast(pa.string()) if n == "cat" else a.cast(ALVO[want])}), [True] * len(a))[0]]
        else: exp = ["RECUSA", f"coluna '{n}': tipo do arquivo ainda não suportado: "]
        ok = g == exp if want in ALVO else g[0] == "RECUSA" and g[1].startswith(exp[1]) and want in g[1] and " / " not in g[1]
        if not ok: bad += 1; print("DIFERE tipo", os.path.basename(p), n, g, exp, want)

tab = pa.table({n: a for n, a, _ in TIPOS})
base = os.path.join(out, "tipos")
pq.write_table(tab, base + "_pa.parquet", store_decimal_as_integer=True); confere_tipos(base + "_pa.parquet", TIPOS)
pq.write_table(tab, base + "_pa2.parquet", use_dictionary=False, data_page_version="2.0"); confere_tipos(base + "_pa2.parquet", TIPOS)
# INT96 (timestamps antigos) e o que o polars grava
i96 = [("ns", pa.array([T0, None, T0], pa.timestamp("ns")), "INT96")]
pq.write_table(pa.table({"ns": i96[0][1]}), base + "_i96.parquet", use_deprecated_int96_timestamps=True); confere_tipos(base + "_i96.parquet", i96)
import polars as pl
fora = {"fixo", "f16", "t32"}   # o polars grava estes com outro tipo
ptab = [(n, a, w) for n, a, w in TIPOS if n not in fora]
pl.from_arrow(tab.select([n for n, _, _ in ptab])).write_parquet(base + "_pl.parquet")

confere_tipos(base + "_pl.parquet", ptab)
print(f"tipos: {len(TIPOS)} colunas em 2 arquivos do pyarrow, {len(ptab)} do polars, 1 INT96")

print(f"consultas={len(work)} com_blocos_pulados={skipped} em_arquivos_estragados={spoiled} falhas={bad}")
sys.exit(1 if bad else 0)
