"""Referência do benchmark em memória (polars e pyarrow.compute) e orquestrador.

Uso (orquestrador: roda o exe Lean e as referências, valida checksums e imprime a tabela):
    python -I scripts/mem_bench_ref.py run --lean .lake/build/bin/mem-bench --n 1000000 --reps 5 --threads 8

Uso (um motor só; imprime TSV no mesmo formato do `mem-bench`):
    python -I scripts/mem_bench_ref.py engine polars --n 1000000 --reps 5 --threads 1

Os dados são gerados pelas mesmas fórmulas de `Tests/MemBench.lean` e os checksums são os
mesmos (ver lá): `cs_int` e `cs_fbits` exatos (ponderados pela posição, mod 2^64) e `fsum`
aproximado (agregações de float).
"""
import argparse
import os
import subprocess
import sys
import time

M64 = (1 << 64) - 1
NULLC = 0x9E3779B97F4A7C15

# operações cuja parte float é comparada com tolerância (o resto é bit a bit)
APPROX = {"sum_x", "mean_y", "max_x", "groupby_g", "groupby_p"}
OPS = ["filter_gt", "filter_eq", "take", "sort_k", "sort_x_desc", "sort_y",
       "sum_k", "sum_x", "mean_y", "min_k", "max_x", "count_y",
       "groupby_g", "groupby_p", "join_inner", "join_left", "map_x", "zip_xy"]


def gen(n):
    import numpy as np
    i = np.arange(n, dtype=np.int64)
    q = max(1, n // 4)
    cols = {
        "id": (i, None),
        "k": ((i * 7919 + 13) % 1000003 - 500000, None),
        "g": ((i * 2654435761) % 1000003 % 265 + 1, None),
        "p": ((i * 31 + 7) % 97 % 7, (i % 13) != 0),
        "x": (((i * 2654435761) % 10007).astype(np.float64) / 100.0, None),
        "y": (((i * 40503) % 65521).astype(np.float64) / 7.0 - 4000.0, (i % 11) != 3),
        "jk": ((i * 97) % q, None),
    }
    m = n // 8
    r = np.arange(m, dtype=np.int64)
    q2 = max(1, n // 16)
    right = {"r": (r, None), "rk": ((r * 13) % q2, None), "rv": (r.astype(np.float64) / 4.0, None)}
    return cols, right


def col_cs(values, valid, is_float):
    """values: np.ndarray (int64/float64/bool), valid: np.ndarray[bool] ou None."""
    import numpy as np
    n = len(values)
    if is_float:
        bits = values.astype(np.float64).view(np.uint64)
    else:
        bits = values.astype(np.int64).view(np.uint64)
    if valid is not None:
        bits = np.where(valid, bits, np.uint64(NULLC))
    w = np.arange(1, n + 1, dtype=np.uint64)
    with np.errstate(over="ignore"):
        s = int((w * bits).sum(dtype=np.uint64))
    f = 0.0
    if is_float:
        v = values.astype(np.float64)
        if valid is not None:
            v = np.where(valid, v, 0.0)
        f = float((np.arange(1, n + 1, dtype=np.float64) * v).sum())
    return s, f


def arrow_col_cs(col):
    import numpy as np
    import pyarrow as pa
    import pyarrow.compute as pc
    col = col.combine_chunks() if isinstance(col, pa.ChunkedArray) else col
    t = col.type
    is_float = pa.types.is_floating(t)
    valid = None
    if col.null_count > 0:
        valid = col.is_valid().to_numpy(zero_copy_only=False)
        col = pc.fill_null(col, 0)
    if pa.types.is_boolean(t):
        vals = col.to_numpy(zero_copy_only=False).astype(np.int64)
    elif is_float:
        vals = col.to_numpy(zero_copy_only=False).astype(np.float64)
    else:
        vals = col.to_numpy(zero_copy_only=False).astype(np.int64)
    return col_cs(vals, valid, is_float), is_float


def table_cs(tbl):
    """tbl: pyarrow.Table (as colunas na ordem do schema Lean)."""
    ci = cf = 0
    fs = 0.0
    for name in tbl.column_names:
        (s, f), is_float = arrow_col_cs(tbl.column(name))
        if is_float:
            cf = (cf * 1000003 + s) & M64
            fs += f
        else:
            ci = (ci * 1000003 + s) & M64
    return ci, cf, fs


def fmt(op, T, sec, nrows, cs):
    ci, cf, fs = cs
    return f"{op}\t{T}\t{sec*1000:.3f}\t{nrows}\t{ci}\t{cf}\t{fs:.6f}"


def timeit(reps, f):
    best = 1e18
    r = f()
    for _ in range(reps):
        t0 = time.perf_counter()
        r = f()
        best = min(best, time.perf_counter() - t0)
    return best, r


def scalar_cs(v, is_float):
    if v is None:
        return (0, 0, float("nan")) if is_float else (0, 0, 0.0)
    if is_float:
        return (0, 0, float(v))
    return (int(v) & M64, 0, 0.0)


def run_polars(n, reps, T, ops):
    os.environ["POLARS_MAX_THREADS"] = str(T)
    import numpy as np
    import polars as pl
    cols, right = gen(n)

    def mk(d):
        s = {}
        for k, (v, m) in d.items():
            ser = pl.Series(k, v)
            if m is not None:
                ser = pl.Series(k, np.where(m, v, 0)).scatter(np.nonzero(~m)[0], None)
            s[k] = ser
        return pl.DataFrame(s)
    df = mk(cols)
    rt = mk(right)
    idx = (np.arange(n, dtype=np.int64) * 7919) % n
    out = []

    def frame(op, f, post=None):
        if op not in ops:
            return
        sec, r = timeit(reps, f)
        if post is not None:
            r = post(r)
        out.append(fmt(op, T, sec, r.height, table_cs(r.to_arrow())))

    def scal(op, f, is_float):
        if op not in ops:
            return
        sec, r = timeit(reps, f)
        out.append(fmt(op, T, sec, 1, scalar_cs(r, is_float)))

    frame("filter_gt", lambda: df.filter(pl.col("x") > 50.0))
    frame("filter_eq", lambda: df.filter(pl.col("g") == 42))
    frame("take", lambda: df[idx])
    frame("sort_k", lambda: df.sort("k", maintain_order=True, nulls_last=True))
    frame("sort_x_desc", lambda: df.sort("x", descending=True, maintain_order=True, nulls_last=True))
    frame("sort_y", lambda: df.sort("y", maintain_order=True, nulls_last=True))
    scal("sum_k", lambda: df["k"].sum(), False)
    scal("sum_x", lambda: df["x"].sum(), True)
    scal("mean_y", lambda: df["y"].mean(), True)
    scal("min_k", lambda: df["k"].min(), False)
    scal("max_x", lambda: df["x"].max(), True)
    scal("count_y", lambda: df["y"].count(), False)
    frame("groupby_g", lambda: df.group_by("g").agg(pl.col("x").sum().alias("sx"), pl.col("x").mean().alias("mx"),
                                                    pl.len().cast(pl.Int64).alias("n")),
          post=lambda r: r.sort("g"))
    frame("groupby_p", lambda: df.group_by("p").agg(pl.col("k").sum().alias("sk"), pl.col("y").mean().alias("my"),
                                                    pl.len().cast(pl.Int64).alias("n")),
          post=lambda r: r.sort("p", nulls_last=True))
    frame("join_inner", lambda: df.join(rt, left_on="jk", right_on="rk", how="inner", coalesce=False),
          post=lambda r: r.sort(["id", "r"]))
    frame("join_left", lambda: df.join(rt, left_on="jk", right_on="rk", how="left", coalesce=False),
          post=lambda r: r.sort(["id", "r"], nulls_last=True))
    frame("map_x", lambda: df.select((pl.col("x") * 1.1 + 3.0).alias("m")))
    frame("zip_xy", lambda: df.select((pl.col("x") + pl.col("y")).alias("m")))
    return out


def run_pyarrow(n, reps, T, ops):
    import numpy as np
    import pyarrow as pa
    import pyarrow.compute as pc
    pa.set_cpu_count(T)
    pa.set_io_thread_count(T)
    use_threads = T > 1
    cols, right = gen(n)

    def mk(d):
        arrs, names = [], []
        for k, (v, m) in d.items():
            arrs.append(pa.array(v, mask=None if m is None else ~m))
            names.append(k)
        return pa.table(arrs, names=names)
    t = mk(cols)
    rt = mk(right)
    idx = pa.array((np.arange(n, dtype=np.int64) * 7919) % n)
    out = []

    def frame(op, f, post=None):
        if op not in ops:
            return
        sec, r = timeit(reps, f)
        if post is not None:
            r = post(r)
        out.append(fmt(op, T, sec, r.num_rows, table_cs(r)))

    def scal(op, f, is_float):
        if op not in ops:
            return
        sec, r = timeit(reps, f)
        out.append(fmt(op, T, sec, 1, scalar_cs(r.as_py(), is_float)))

    frame("filter_gt", lambda: t.filter(pc.greater(t["x"], 50.0)))
    frame("filter_eq", lambda: t.filter(pc.equal(t["g"], 42)))
    frame("take", lambda: t.take(idx))
    frame("sort_k", lambda: t.take(pc.sort_indices(t, sort_keys=[("k", "ascending")])))
    frame("sort_x_desc", lambda: t.take(pc.sort_indices(t, sort_keys=[("x", "descending")])))
    frame("sort_y", lambda: t.take(pc.sort_indices(t, sort_keys=[("y", "ascending")], null_placement="at_end")))
    scal("sum_k", lambda: pc.sum(t["k"]), False)
    scal("sum_x", lambda: pc.sum(t["x"]), True)
    scal("mean_y", lambda: pc.mean(t["y"]), True)
    scal("min_k", lambda: pc.min(t["k"]), False)
    scal("max_x", lambda: pc.max(t["x"]), True)
    scal("count_y", lambda: pc.count(t["y"]), False)

    def gb(key, aggs, names):
        def f():
            return t.group_by(key, use_threads=use_threads).aggregate(aggs)
        def post(r):
            r = r.take(pc.sort_indices(r, sort_keys=[(key, "ascending")], null_placement="at_end"))
            return pa.table([r[key]] + [r[a] for a in names], names=[key] + names)
        return f, post
    f, post = gb("g", [("x", "sum"), ("x", "mean"), ([], "count_all")], ["x_sum", "x_mean", "count_all"])
    frame("groupby_g", f, post)
    f, post = gb("p", [("k", "sum"), ("y", "mean"), ([], "count_all")], ["k_sum", "y_mean", "count_all"])
    frame("groupby_p", f, post)

    def jpost(r):
        r = r.take(pc.sort_indices(r, sort_keys=[("id", "ascending"), ("r", "ascending")], null_placement="at_end"))
        return r.select(list(cols.keys()) + list(right.keys()))
    frame("join_inner", lambda: t.join(rt, keys="jk", right_keys="rk", join_type="inner", coalesce_keys=False,
                                       use_threads=use_threads), jpost)
    frame("join_left", lambda: t.join(rt, keys="jk", right_keys="rk", join_type="left outer", coalesce_keys=False,
                                      use_threads=use_threads), jpost)
    frame("map_x", lambda: pa.table([pc.add(pc.multiply(t["x"], 1.1), 3.0)], names=["m"]))
    frame("zip_xy", lambda: pa.table([pc.add(t["x"], t["y"])], names=["m"]))
    return out


def parse(lines):
    res = {}
    for ln in lines:
        p = ln.strip().split("\t")
        if len(p) != 7:
            continue
        op, T, ms, nrows, ci, cf, fs = p
        res[(op, int(T))] = (float(ms), int(nrows), int(ci), int(cf), float(fs))
    return res


def same(op, a, b):
    _, na, cia, cfa, fsa = a
    _, nb, cib, cfb, fsb = b
    if na != nb or cia != cib:
        return False
    if op in APPROX:
        if fsa != fsa and fsb != fsb:
            return True
        return abs(fsa - fsb) <= 1e-9 * max(1.0, abs(fsa), abs(fsb))
    return cfa == cfb


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["run", "engine"])
    ap.add_argument("engine", nargs="?", default=None)
    ap.add_argument("--n", type=int, default=1_000_000)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--ops", default="all")
    ap.add_argument("--lean", default=os.path.join(".lake", "build", "bin", "mem-bench" + (".exe" if os.name == "nt" else "")))
    a = ap.parse_args()
    ops = set(OPS) if a.ops == "all" else set(a.ops.split(","))
    if a.mode == "engine":
        f = run_polars if a.engine == "polars" else run_pyarrow
        print("\n".join(f(a.n, a.reps, a.threads, ops)), flush=True)
        return
    me = os.path.abspath(__file__)
    runs = {}
    lean = subprocess.run([a.lean, str(a.n), str(a.reps), str(a.threads), a.ops], capture_output=True, text=True)
    if lean.returncode != 0:
        print(lean.stderr)
    runs["lean"] = parse(lean.stdout.splitlines())
    for eng in ["polars", "pyarrow"]:
        for T in sorted({1, a.threads}):
            env = dict(os.environ, POLARS_MAX_THREADS=str(T))
            p = subprocess.run([sys.executable, "-I", me, "engine", eng, "--n", str(a.n), "--reps", str(a.reps),
                                "--threads", str(T), "--ops", a.ops], capture_output=True, text=True, env=env)
            if p.returncode != 0:
                print(p.stderr)
            runs[(eng, T)] = parse(p.stdout.splitlines())
    Tn = a.threads
    print(f"n = {a.n:,} linhas, melhor de {a.reps}; tempos em ms; Nt = {Tn} threads\n")
    print(f"| op | Lean 1t | Lean {Tn}t | polars 1t | polars {Tn}t | pyarrow 1t | pyarrow {Tn}t | checksum |")
    print("|---|---|---|---|---|---|---|---|")
    bad = 0
    for op in OPS:
        if op not in ops:
            continue
        L1 = runs["lean"].get((op, 1))
        LN = runs["lean"].get((op, Tn))
        refs = [runs[(e, T)].get((op, T)) for e in ["polars", "pyarrow"] for T in [1, Tn]]
        def ms(x):
            return f"{x[0]:.2f}" if x else "-"
        chk = "?"
        if L1 is not None:
            oks = [same(op, L1, r) for r in refs if r is not None]
            if LN is not None:
                oks.append(same(op, L1, LN))
            chk = "ok" if oks and all(oks) else "**DIFERE**"
            if chk != "ok":
                bad += 1
                print(f"<!-- {op}: lean={L1} refs={refs} LN={LN} -->", file=sys.stderr)
        print(f"| {op} | {ms(L1)} | {ms(LN) if LN and Tn != 1 else "-"} | {ms(refs[0])} | {ms(refs[1])} | "
              f"{ms(refs[2])} | {ms(refs[3])} | {chk} |")
    if bad:
        print(f"\n{bad} operação(ões) com checksum diferente!")
        sys.exit(1)


if __name__ == "__main__":
    main()
