"""Roda `estudo-textos` e o polars e grava tempo, memória e tamanho em CSV.

  python -I Estudo/mede_textos.py EXE PASTA_DADOS SAIDA.csv [--rodadas 2] [--reps 5] [--casos a,b] [--sem-tempo] [--sem-memoria] [--sem-tamanho]

O mesmo cuidado de `mede.py`: um processo por arquivo e número de threads, uso de CPU conferido antes, o menor tempo das rodadas e memória com
`scripts/bench_mem.py`. `huffman` (C3) é só o tamanho: bits de um código de Huffman por byte, com cada linha arredondada para bytes inteiros."""
import argparse
import csv
import heapq
import importlib.util
import os
import pathlib
import subprocess
import sys

import numpy as np
import pyarrow.parquet as pq

POLARS = r'''
import importlib.util, os, sys, time, numpy as np, polars as pl
arq, dir_, pad, r = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
so = os.environ.get("MEM")
if so:
    e = importlib.util.spec_from_file_location("bench_mem", sys.argv[5]); bm = importlib.util.module_from_spec(e); e.loader.exec_module(bm)
def m(nome, f, reps=r, res=lambda x: x.height):
    if so:
        if so == nome:
            bm.faz(nome, f, lambda x: (res(x), 0)); sys.exit(0)
        return
    t = []
    for _ in range(reps):
        x = None; a = time.perf_counter(); x = f(); t.append(time.perf_counter() - a)
    print(f"{nome};{min(t) * 1e3};{res(x)};0", flush=True)
c = pl.col
df, dim = pl.read_parquet(arq), pl.read_parquet(dir_)
n = df.height; q = df.select("s"); r3 = min(r, 3); alvo = df["s"][n // 2]
ix = pl.Series(np.random.default_rng(1).integers(0, n, n).astype("uint32"))
m("p_igual", lambda: df.filter(c("s") == alvo))
m("p_contem", lambda: q.select(c("s").str.contains(pad, literal=True)), res=lambda x: int(x["s"].sum()))
m("p_maiuscula", lambda: q.select(c("s").str.to_uppercase()))
m("p_take", lambda: q.select(c("s").gather(ix)))
m("p_group", lambda: df.group_by("s").agg(c("w").sum()), r3)
m("p_join", lambda: df.join(dim, on="s"), r3)
m("p_sort", lambda: df.sort("s"), r3)
m("p_arrow", lambda: q.to_arrow(compat_level=pl.CompatLevel.oldest()), r, lambda x: x.num_rows)
'''
PADRAO = {"doc11": "123", "doc14": "123", "docfora": "123", "cod10": "A7", "cod20": "A7", "nome": "ilva", "acento": "ção", "email": "silva", "url": "ref=a1", "urlmuda": "ref=a1", "frase": "quando"}
MEM = ("t_group c0_group c_group f_group p_group t_join c0_join c_join p_join t_sort c0_sort c_sort p_sort t_take c_take f_take p_take "
       "c_fecha f_fecha c_abre f_abre f_contem_abrindo t_maiuscula").split()
MEM_CASOS = ["doc11", "cod20", "url"]
SO_TAMANHO = ["acento", "urlmuda"]


def huffman(arq):
    """Bytes dos textos com um código de Huffman por byte, da coluna inteira."""
    f = pq.ParquetFile(arq)
    colunas = [f.read_row_group(i, columns=["s"])["s"].combine_chunks() for i in range(f.num_row_groups)]
    colunas = [c.chunk(0) if hasattr(c, "chunk") else c for c in colunas]
    pares = [(np.frombuffer(c.buffers()[1], "int32")[c.offset:c.offset + len(c) + 1], np.frombuffer(c.buffers()[2], "uint8")) for c in colunas]
    h = sum(np.bincount(d[o[0]:o[-1]], minlength=256) for o, d in pares)
    fila = [(int(x), b, (b,)) for b, x in enumerate(h) if x]
    tam = np.zeros(256, "int64")
    heapq.heapify(fila)
    while len(fila) > 1:
        a, b = heapq.heappop(fila), heapq.heappop(fila)
        for s in a[2] + b[2]:
            tam[s] += 1
        heapq.heappush(fila, (a[0] + b[0], min(a[1], b[1]), a[2] + b[2]))
    tot = 0
    for o, d in pares:
        ac = np.concatenate([[0], np.cumsum(tam[d[o[0]:o[-1]]])])
        bits = np.diff(ac[o - o[0]])
        tot += int(((bits + 7) // 8).sum())
    return tot, round(float((h * tam).sum() / h.sum()), 3)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("dados"); ap.add_argument("saida")
    ap.add_argument("--rodadas", type=int, default=2); ap.add_argument("--reps", default="5"); ap.add_argument("--casos", default=",".join(PADRAO))
    ap.add_argument("--sem-tempo", action="store_true"); ap.add_argument("--sem-memoria", action="store_true"); ap.add_argument("--sem-tamanho", action="store_true")
    a = ap.parse_args()
    aqui = pathlib.Path(__file__).resolve().parent

    def modulo(nome, p):
        e = importlib.util.spec_from_file_location(nome, p); m = importlib.util.module_from_spec(e); e.loader.exec_module(m)
        return m
    bmp = aqui.parent / "scripts" / "bench_mem.py"
    bm, cpu = modulo("bench_mem", bmp), modulo("mede", aqui / "mede.py").cpu
    d, exe = pathlib.Path(a.dados).resolve(), str(pathlib.Path(a.exe).resolve())
    casos = a.casos.split(",")

    def cmds(c):
        args = [str(d / f"t_{c}.parquet"), str(d / f"r_{c}.parquet"), PADRAO[c], a.reps]
        return [exe, "mede", *args], [sys.executable, "-X", "utf8", "-I", "-c", POLARS, *args, str(bmp)]

    def amb(t):
        return {"LEAN_NUM_THREADS": str(t), "POLARS_MAX_THREADS": str(t), "PYTHONUTF8": "1"}

    tempos, mems, extra = {}, {}, {}

    def grava():
        with open(a.saida, "w", newline="", encoding="utf8") as f:
            w = csv.writer(f)
            w.writerow(["caso", "threads", "medida", "ms", "linhas", "soma", "pico_mb", "fim_mb"])
            for k in dict.fromkeys([*tempos, *mems]):
                ms, li, so = tempos.get(k, ("", "", ""))
                w.writerow([*k, ms and round(ms, 4), li, so, *mems.get(k, ("", ""))])
            for k, v in extra.items():
                w.writerow([*k, *v])

    if not a.sem_tamanho:
        for c in casos:
            p = subprocess.run([exe, "amostras", str(d / f"t_{c}.parquet")], stdout=subprocess.PIPE, text=True, encoding="utf8", check=True)
            for l in p.stdout.splitlines():
                nome, *r = l.split(";")
                extra[(c, 0, nome)] = r
            extra[(c, 0, "tab_huffman")] = huffman(d / f"t_{c}.parquet")
            print("tamanho", c, flush=True)
        grava()
    for rod in range(0 if a.sem_tempo else a.rodadas):
        for c in (c for c in casos if c not in SO_TAMANHO):
            for t in (1, 16):
                for cmd in cmds(c):
                    for _ in range(20):
                        if (u := cpu()) <= 15:
                            break
                    if u > 15:
                        print(f"COMPUTADOR OCUPADO {u:.0f}%", c, t, rod, flush=True)
                    p = subprocess.run(cmd, env={**os.environ, **amb(t)}, stdout=subprocess.PIPE, text=True, encoding="utf8")
                    if p.returncode:
                        sys.exit(f"falhou: {cmd}")
                    for l in p.stdout.splitlines():
                        nome, ms, li, so = l.split(";")
                        k = (c, t, nome)
                        if nome.startswith(("mem_", "tab_")):
                            extra[(c, 0, nome)] = (ms, li, so)
                        elif k in tempos and tempos[k][1:] != (li, so):
                            sys.exit(f"RESULTADO MUDOU {k}")
                        elif k not in tempos or float(ms) < tempos[k][0]:
                            tempos[k] = (float(ms), li, so)
            grava(); print("tempo", rod, c, flush=True)
    for c in casos if not a.sem_memoria else ():
        for op in MEM if c in MEM_CASOS else ():
            if op.startswith(("c_", "c0_")) and c == "url":
                continue
            for t in (1, 16):
                _, m = bm.mede(cmds(c)[op.startswith("p")], {**amb(t), "MEM": op})
                mems[(c, t, op)] = (round((m.pico - m.antes) / 1e6, 1), round((m.depois - m.antes) / 1e6, 1))
        grava(); print("memória", c, flush=True)
    # o mesmo resultado com a biblioteca e com o protótipo
    ruins = 0
    for (c, t, nm), (_, li, so) in tempos.items():
        if nm[0] in "tp" or nm.split("_")[1] in ("vistos", "fecha", "recodifica", "treina") or nm == "c_maiuscula_tabela":
            continue
        op = nm.split("_")[1]
        certo = ("1", None) if op == "abre" else tempos[(c, t, "t_" + op)][1:]
        if li != certo[0] or (certo[1] is not None and op not in ("igual", "contem") and float(so) != float(certo[1])):
            ruins += 1; print("DIFERENTE", c, t, nm, li, so, certo)
    for (c, t, nm), (_, li, _) in tempos.items():
        if nm in ("p_igual", "p_contem", "p_group", "p_join") and li != tempos[(c, t, "t_" + nm[2:])][1]:
            ruins += 1; print("DIFERENTE do polars", c, t, nm, li)
    print("comparações diferentes:", ruins)


if __name__ == "__main__":
    main()
