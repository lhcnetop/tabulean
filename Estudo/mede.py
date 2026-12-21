"""Roda `estudo-bs` e o polars e grava tempo e memória em CSV.

  python -I Estudo/mede.py EXE PASTA_DADOS SAIDA.csv [--rodadas 2] [--reps 5] [--sem-tempo] [--sem-memoria]

**Tempo:** um processo por arquivo e número de threads, em rodadas intercaladas; fica o menor. Antes de cada processo, o uso de CPU do
computador inteiro em 0,3 s: as medidas feitas com mais de 15% vão para a saída de erro e devem ser repetidas.
**Memória:** um processo por operação, com `scripts/bench_mem.py`: `pico_mb` é o máximo durante a operação menos o que havia antes, e `fim_mb`,
o que sobra com o resultado vivo."""
import argparse
import csv
import ctypes
import importlib.util
import os
import pathlib
import subprocess
import sys
import time

POLARS = r'''
import importlib.util, io, os, sys, time, polars as pl
parte, arq, r, dim, dimc = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
so = os.environ.get("MEM")
if so:
    e = importlib.util.spec_from_file_location("bench_mem", sys.argv[6]); bm = importlib.util.module_from_spec(e); e.loader.exec_module(bm)
def m(nome, f, reps=r):
    if so:
        if so == nome:
            bm.faz(nome, f, lambda x: (x.height if hasattr(x, "height") else 1, 0)); sys.exit(0)
        return
    t = []
    for _ in range(reps):
        a = time.perf_counter(); x = f(); t.append(time.perf_counter() - a)
    print(f"{nome};{min(t) * 1e3};{x.height if hasattr(x, 'height') else 1};0", flush=True)
c = pl.col
if parte == "blocos":
    import datetime
    b = open(arq, "rb").read()
    m("p_le", lambda: pl.read_parquet(io.BytesIO(b), columns=["k", "v"]))
    df = pl.read_parquet(io.BytesIO(b), columns=["k", "v"])
    for nm, lo, hi in (("0.1", 49950000, 50050000), ("1", 49500000, 50500000), ("10", 45000000, 55000000), ("50", 25000000, 75000000)):
        m("p_filtro_" + nm, lambda: df.filter((c("k") >= lo) & (c("k") < hi)))
    x = df["k"][5000000]
    m("p_filtro_igual", lambda: df.filter(c("k") == x))
    m("p_minmax", lambda: df.select(c("k").min().alias("a"), c("k").max().alias("b")))
    m("p_sort", lambda: df.sort("k"), min(r, 3))
    if df["k"].is_sorted():
        ds = df.with_columns(c("k").set_sorted())
        m("ps_sort", lambda: ds.sort("k"), min(r, 3))
        m("ps_minmax", lambda: ds.select(c("k").min().alias("a"), c("k").max().alias("b")))
        m("ps_filtro_10", lambda: ds.filter((c("k") >= 45000000) & (c("k") < 55000000)))
    m("p_confere_ordem", lambda: df["k"].is_sorted())
else:
    df = pl.read_parquet(arq); dim = pl.read_parquet(dim); dimc = pl.read_parquet(dimc)
    kv, kw, cw = df.select("k", "v"), df.select("k", "w"), df.select("c", "w")
    ch = dim["k"].sort()
    m("p_soma", lambda: df.select(c("k").sum()))
    m("p_filtro_10", lambda: kv.filter(c("k") < ch[50])); m("p_filtro_50", lambda: kv.filter(c("k") < ch[250]))
    m("p_filtro_outra_10", lambda: kv.filter(c("v") > 0.9)); m("p_filtro_outra_50", lambda: kv.filter(c("v") > 0.5))
    m("p_group_k", lambda: kw.group_by("k").agg(c("w").sum())); m("p_group_c", lambda: cw.group_by("c").agg(c("w").sum()))
    q = df.select("k")
    import numpy as np
    ix = pl.Series(np.random.default_rng(1).integers(0, df.height, df.height).astype("uint32"))
    m("p_take", lambda: q.select(c("k").gather(ix)))
    m("p_join_k", lambda: kw.join(dim, on="k")); m("p_join_c", lambda: cw.join(dimc, on="c"))
    m("p_rle_k", lambda: df.select(c("k").rle()), min(r, 3))
'''

A = ["ordenado", "quase", "trechos", "fora", "embaralhado"]
B = [1, 4, 32, 1000]
MEM_A = {"ordenado": "t_le z_le_65536 z_calc_k_4096 z_calc_k_65536 t_filtro_10 z_filtro_10_65536 t_filtro_50 z_filtro_50_65536 t_minmax t_sort o_confere_ordem p_filtro_10 p_filtro_50 p_sort p_le".split(),
         "embaralhado": "t_filtro_10 z_filtro_10_65536 t_filtro_50 z_filtro_50_65536 t_sort p_filtro_10 p_filtro_50 p_sort".split()}
OPS = "soma filtro_10 filtro_50 filtro_outra_50 group_k group_c join_k join_c".split()
MEM_B = [q + "_" + o for o in OPS for q in "trp"] + "r_codifica_k r_codifica_c r_expande_k t_take r_take_atalho p_take p_rle_k".split()


def cpu(seg=0.3):
    def le():
        a = [ctypes.c_ulonglong() for _ in range(3)]
        ctypes.windll.kernel32.GetSystemTimes(*map(ctypes.byref, a))
        return a[0].value, a[1].value + a[2].value
    i0, t0 = le(); time.sleep(seg); i1, t1 = le()
    return 100 * (1 - (i1 - i0) / max(1, t1 - t0))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("dados"); ap.add_argument("saida")
    ap.add_argument("--rodadas", type=int, default=2); ap.add_argument("--reps", default="5")
    ap.add_argument("--sem-tempo", action="store_true"); ap.add_argument("--sem-memoria", action="store_true")
    a = ap.parse_args()
    d = pathlib.Path(a.dados).resolve()
    a.exe = str(pathlib.Path(a.exe).resolve())
    bmp = pathlib.Path(__file__).resolve().parent.parent / "scripts" / "bench_mem.py"
    e = importlib.util.spec_from_file_location("bench_mem", bmp)
    bm = importlib.util.module_from_spec(e); e.loader.exec_module(bm)
    dims = [str(d / "dim.parquet"), str(d / "dimc.parquet")]
    casos = [("blocos", o, d / f"a_{o}.parquet") for o in A] + [("seq", str(o), d / f"b_{o}.parquet") for o in B]

    def cmds(parte, arq):
        lean = [a.exe, parte, str(arq), *(dims if parte == "seq" else []), a.reps]
        return lean, [sys.executable, "-I", "-c", POLARS, parte, str(arq), a.reps, *dims, str(bmp)]

    def amb(t):
        return {"LEAN_NUM_THREADS": str(t), "POLARS_MAX_THREADS": str(t)}

    tempos, mems, extra = {}, {}, {}

    def grava():
        with open(a.saida, "w", newline="", encoding="utf8") as f:
            w = csv.writer(f)
            w.writerow(["parte", "caso", "threads", "medida", "ms", "linhas", "soma", "pico_mb", "fim_mb"])
            for k in dict.fromkeys([*tempos, *mems]):
                ms, li, so = tempos.get(k, ("", "", ""))
                w.writerow([*k, ms and round(ms, 4), li, so, *mems.get(k, ("", ""))])
            for k, v in extra.items():
                w.writerow([*k, *v])

    for rod in range(0 if a.sem_tempo else a.rodadas):
        for parte, caso, arq in casos:
            for t in (1, 16):
                for cmd in cmds(parte, arq):
                    for _ in range(20):   # espera o computador ficar livre
                        if (u := cpu()) <= 15:
                            break
                    if u > 15:
                        print(f"COMPUTADOR OCUPADO {u:.0f}%", parte, caso, t, rod, file=sys.stderr, flush=True)
                    p = subprocess.run(cmd, env={**os.environ, **amb(t)}, stdout=subprocess.PIPE, text=True, encoding="utf8")
                    if p.returncode:
                        sys.exit(f"falhou: {cmd}")
                    for l in p.stdout.splitlines():
                        nome, ms, li, so = l.split(";")
                        k = (parte, caso, t, nome)
                        if nome.startswith(("trechos_", "mem_")):
                            extra[(parte, caso, 0, nome)] = (ms, li, so)
                        elif k in tempos and tempos[k][1:] != (li, so):
                            sys.exit(f"RESULTADO MUDOU {k}")
                        elif k not in tempos or float(ms) < tempos[k][0]:
                            tempos[k] = (float(ms), li, so)
            grava(); print("tempo", rod, parte, caso, flush=True)
    for parte, caso, arq in casos if not a.sem_memoria else ():
        for op in (MEM_A.get(caso, []) if parte == "blocos" else MEM_B if caso != "4" else []):
            for t in (1, 16):
                _, m = bm.mede(cmds(parte, arq)[op.startswith("p")], {**amb(t), "MEM": op})
                mems[(parte, caso, t, op)] = (round((m.pico - m.antes) / 1e6, 1), round((m.depois - m.antes) / 1e6, 1))
        grava(); print("memória", parte, caso, flush=True)
    # o mesmo resultado com a biblioteca e com o protótipo
    ruins = 0
    for (parte, caso, t, nm), (_, li, so) in tempos.items():
        base = None
        if nm.startswith("z_filtro_"):
            base = "t_filtro_" + nm[9:].rsplit("_", 1)[0]
        elif nm.startswith("z_minmax_"):
            base = "t_minmax"
        elif nm.startswith("r_") and "t_" + nm[2:] in {k[3] for k in tempos}:
            base = "t_" + nm[2:]
        elif nm.startswith("r_take"):
            base = "t_take"
        if base:
            b = tempos[(parte, caso, t, base)]
            if (li, so) != b[1:]:
                ruins += 1; print("DIFERENTE", parte, caso, t, nm, li, so, b[1:])
    print("comparações diferentes da biblioteca:", ruins)


if __name__ == "__main__":
    main()
