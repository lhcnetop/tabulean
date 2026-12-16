"""Roda `estudo-colunas` (e o polars, como referência) e grava as medidas em CSV.

  python -I Estudo/mede.py EXE PASTA_DADOS SAIDA.csv [--rodadas 2] [--so dic ler acesso polars]

Cada combinação de caso e número de threads roda num processo próprio. Fica o menor tempo. Para cada processo de
leitura, também o pico de memória física, menos o do processo que só carrega o arquivo."""
import argparse
import csv
import ctypes
import os
import pathlib
import subprocess
import sys
from ctypes import wintypes


class Mem(ctypes.Structure):
    _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
        (n, ctypes.c_size_t) for n in ("Peak", "WS", "a", "b", "c", "d", "Pagefile", "PeakPagefile")]


def roda(cmd, threads, polars=False):
    amb = {**os.environ, "POLARS_MAX_THREADS" if polars else "LEAN_NUM_THREADS": str(threads)}
    p = subprocess.Popen(cmd, env=amb, stdout=subprocess.PIPE, text=True, encoding="utf8")
    saida = p.communicate()[0]
    m = Mem(); m.cb = ctypes.sizeof(m)
    f = ctypes.windll.psapi.GetProcessMemoryInfo
    f.argtypes = [wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD]
    f(int(p._handle), ctypes.byref(m), m.cb)
    if p.returncode:
        sys.exit(f"falhou: {cmd}")
    return saida, m.Peak / 1e6


POLARS = r'''
import sys, time, polars as pl
d, n, r = sys.argv[1], sys.argv[2], int(sys.argv[3])
def m(nome, f):
    t = []
    for _ in range(r):
        a = time.perf_counter(); x = f(); t.append(time.perf_counter() - a)
    print(f"{nome};{min(t) * 1e3};{x.height};0")
arq = f"{d}/s_{n}_dic.parquet"
m("p_le", lambda: pl.read_parquet(arq, columns=["s"]))
df = pl.read_parquet(arq); dim = pl.read_parquet(f"{d}/d_{n}.parquet")
alvo = df["s"][12345]
m("p_group_by", lambda: df.group_by("s").agg(pl.col("v").sum()))
m("p_filtro_igual", lambda: df.filter(pl.col("s") == alvo))
m("p_filtro_contains", lambda: df.filter(pl.col("s").str.contains("77", literal=True)))
m("p_filtro_num", lambda: df.filter(pl.col("v") > 0.5))
m("p_maiuscula", lambda: df.select(pl.col("s").str.to_uppercase()))
m("p_len", lambda: df.select(pl.col("s").str.len_chars()))
m("p_join", lambda: df.join(dim, on="s"))
m("p_sort", lambda: df.sort("s"))
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("dados"); ap.add_argument("saida")
    ap.add_argument("--rodadas", type=int, default=2)
    ap.add_argument("--reps", default="5")
    ap.add_argument("--so", nargs="*", default=["dic", "ler", "acesso", "polars"])
    a = ap.parse_args()
    res = {}

    def guarda(caso, t, nome, ms, linhas="", soma="", mem=""):
        k = (caso, t, nome)
        v = res.get(k)
        if v and (v[1], v[2]) != (linhas, soma):
            print("RESULTADO MUDOU", k, v, linhas, soma)
        if v is None or ms < v[0]:
            res[k] = (ms, linhas, soma, min(mem, v[3]) if v and mem != "" else mem)

    for rodada in range(a.rodadas):
        for t in (1, 16):
            if "dic" in a.so:
                for n in ("10", "1k", "1kcurto", "1klongo", "100k", "todos"):
                    s, _ = roda([a.exe, "dic", a.dados, n, a.reps], t)
                    for l in s.splitlines():
                        nome, ms, li, so = l.split(";")
                        guarda(n, t, nome, float(ms), li, so)
            if "polars" in a.so:
                for n in ("10", "1k", "1kcurto", "1klongo", "100k", "todos"):
                    for l in roda([sys.executable, "-I", "-c", POLARS, a.dados, n, a.reps], t, True)[0].splitlines():
                        nome, ms, li, _ = l.split(";")
                        guarda(n, t, nome, float(ms), li)
            if "acesso" in a.so:
                for l in roda([a.exe, "acesso", a.reps], t)[0].splitlines():
                    caso, nome, ms, li, so = l.split(";")
                    guarda(caso, t, nome, float(ms), li, so)
            if "ler" in a.so:
                for arq in ("largo_2", "largo_10", "largo_100", "s_1k_pa", "s_1k_sem", "s_todos_sem"):
                    c = str(pathlib.Path(a.dados) / f"{arq}.parquet")
                    _, base = roda([a.exe, "ler", c, "base", "1"], t)
                    for modo in ("contiguo", "blocos", "junta"):
                        _, mem = roda([a.exe, "ler", c, modo, "1"], t)
                        s, _ = roda([a.exe, "ler", c, modo, a.reps], t)
                        nome, ms, li, _ = s.strip().split(";")
                        guarda(arq, t, nome, float(ms), li, "", round(mem - base))
            print("rodada", rodada + 1, "threads", t, flush=True)
    with open(a.saida, "w", newline="", encoding="utf8") as f:
        w = csv.writer(f)
        w.writerow(["caso", "threads", "medida", "ms", "linhas", "soma", "pico_mb"])
        for (c, t, n), v in res.items():
            w.writerow([c, t, n, round(v[0], 3), *v[1:]])


main()
