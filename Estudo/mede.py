"""Roda `estudo-colunas` e o polars, como referência, e grava tempo e memória em CSV.

  python -I Estudo/mede.py EXE PASTA_DADOS SAIDA.csv --bench-mem bench_mem.py [--rodadas 2] [--so dic polars ler …]

**Tempo:** cada caso roda num processo próprio, com 1 e 16 threads; fica o menor.
**Memória:** um processo por operação, com o método de `bench_mem.py` (o dos benchmarks): `pico_mb` é o maior valor
durante a operação menos o que havia antes dela, com os dados já carregados (na leitura, o arquivo já na memória), e
`fim_mb` é o que sobra com o resultado ainda vivo."""
import argparse
import csv
import importlib.util
import os
import pathlib
import subprocess
import sys

POLARS = r'''
import importlib.util, io, os, sys, time, polars as pl
d, n, r = sys.argv[1], sys.argv[2], int(sys.argv[3])
so = os.environ.get("MEM")
if so:
    e = importlib.util.spec_from_file_location("bench_mem", sys.argv[4]); bm = importlib.util.module_from_spec(e); e.loader.exec_module(bm)
def m(nome, f):
    if so:
        if so == nome:
            bm.faz(nome, f, lambda x: (x.height, 0)); sys.exit(0)
        return
    t = []
    for _ in range(r):
        a = time.perf_counter(); x = f(); t.append(time.perf_counter() - a); h = x.height; del x
    print(f"{nome};{min(t) * 1e3};{h};0")
b = open(f"{d}/s_{n}_dic.parquet", "rb").read()
m("p_le_texto", lambda: pl.read_parquet(io.BytesIO(b), columns=["s"]))
df = pl.read_parquet(io.BytesIO(b)); dim = pl.read_parquet(f"{d}/d_{n}.parquet")
alvo = df["s"][12345]
def todas(q, df, dim):
    m(q + "group_by", lambda: df.group_by("s").agg(pl.col("v").sum()))
    m(q + "filtro_igual", lambda: df.filter(pl.col("s") == alvo))
    m(q + "filtro_num", lambda: df.filter(pl.col("v") > 0.5))
    m(q + "join", lambda: df.join(dim, on="s"))
    m(q + "sort", lambda: df.sort("s"))
todas("p_", df, dim)
m("p_filtro_contains", lambda: df.filter(pl.col("s").str.contains("77", literal=True)))
m("p_maiuscula", lambda: df.select(pl.col("s").str.to_uppercase()))
m("p_len", lambda: df.select(pl.col("s").str.len_chars()))
c = pl.Categorical
m("p_codifica", lambda: df.select(pl.col("s").cast(c)))
if not so or so.startswith("pc_"):
    dc = df.with_columns(pl.col("s").cast(c)); dimc = dim.with_columns(pl.col("s").cast(c))
    if not so:
        print(f"p_mem_texto;{df['s'].estimated_size()};0;0"); print(f"p_mem_cat;{dc['s'].estimated_size()};0;0")
    todas("pc_", dc, dimc)
'''

MEM_DIC = """le_texto_de_dic le_texto_de_plain le_codigos_blocos unifica_mapa unifica_reescreve codifica_blocos decodifica
t_group_by d_group_by b_group_by_com_mapa t_filtro_igual d_filtro_igual t_filtro_contains d_filtro_contains t_filtro_num
d_filtro_num t_maiuscula d_maiuscula t_len d_len t_join d_join t_sort d_sort t_take d_take""".split()
MEM_POLARS = """p_le_texto p_group_by p_filtro_igual p_filtro_num p_join p_sort p_filtro_contains p_maiuscula p_len p_codifica
pc_group_by pc_join pc_sort""".split()
FLUXO = ["fluxo_inteiro", "fluxo_blocos", "fluxo_blocos_codigos"]
PULA = ["join_le_tudo", "join_pula", "join_pula_por_bloco", "join_tudo_por_bloco"]
NOMES = ("10", "1k", "1kcurto", "1klongo", "100k", "todos")
PARTES = ["dic", "polars", "ler", "fluxo", "pula", "metadados", "larguras", "acesso"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe"); ap.add_argument("dados"); ap.add_argument("saida")
    ap.add_argument("--bench-mem", required=True)
    ap.add_argument("--rodadas", type=int, default=2)
    ap.add_argument("--reps", default="5")
    ap.add_argument("--so", nargs="*", default=PARTES)
    ap.add_argument("--sem-tempo", action="store_true")
    ap.add_argument("--sem-memoria", action="store_true")
    a = ap.parse_args()
    e = importlib.util.spec_from_file_location("bench_mem", a.bench_mem)
    bm = importlib.util.module_from_spec(e)
    e.loader.exec_module(bm)
    tempos, mems, dados = {}, {}, pathlib.Path(a.dados)

    # parte -> [(caso, comando, operações em que se mede a memória)]
    def exe(*xs):
        return [a.exe, *map(str, xs)]

    casos = {
        "dic": [(n, exe("dic", dados, n, a.reps), MEM_DIC if n in ("1k", "100k", "todos") else []) for n in NOMES],
        "polars": [(n, [sys.executable, "-I", "-c", POLARS, str(dados), n, a.reps, a.bench_mem],
                    MEM_POLARS if n in ("1k", "100k", "todos") else []) for n in NOMES],
        "ler": [(q, exe("ler", dados / f"{q}.parquet", m, a.reps), [m])
                for q in ("largo_2", "largo_10", "largo_100", "s_1k_pa", "s_1k_sem", "s_todos_sem") for m in ("contiguo", "blocos", "junta")],
        "fluxo": [(q, exe("fluxo", dados / f"{q}.parquet", a.reps), FLUXO) for q in ("s_1k_dic", "s_100k_dic", "s_todos_dic")],
        "pula": [("fato", exe("pula", dados, a.reps), PULA)],
        "metadados": [("meta", exe("metadados", dados, a.reps), [])],
        "larguras": [("larguras", exe("larguras", a.reps), [])],
        "acesso": [("", exe("acesso", a.reps), [])],
    }

    def amb(t):
        return {"LEAN_NUM_THREADS": str(t), "POLARS_MAX_THREADS": str(t)}

    def grava():
        with open(a.saida, "w", newline="", encoding="utf8") as f:
            w = csv.writer(f)
            w.writerow(["parte", "caso", "threads", "medida", "ms", "linhas", "soma", "pico_mb", "fim_mb"])
            for k in dict.fromkeys([*tempos, *mems]):
                ms, li, so = tempos.get(k, ("", "", ""))
                w.writerow([*k, ms and round(ms, 3), li, so, *mems.get(k, ("", ""))])

    for rodada in range(0 if a.sem_tempo else a.rodadas):
        for t in (1, 16):
            for parte in a.so:
                for caso, cmd, _ in casos[parte]:
                    p = subprocess.run(cmd, env={**os.environ, **amb(t)}, stdout=subprocess.PIPE, text=True, encoding="utf8")
                    if p.returncode:
                        sys.exit(f"falhou: {cmd}")
                    for l in p.stdout.splitlines():
                        *c, nome, ms, li, so = l.split(";")
                        k, ms = (parte, c[0] if c else caso, t, nome), float(ms)
                        v = tempos.get(k)
                        if v and (v[1], v[2]) != (li, so):
                            print("RESULTADO MUDOU", k, v, li, so)
                        if v is None or ms < v[0]:
                            tempos[k] = (ms, li, so)
                grava()
                print("tempo: rodada", rodada + 1, "threads", t, parte, flush=True)
    for t in () if a.sem_memoria else (1, 16):
        for parte in a.so:
            for caso, cmd, ops in casos[parte]:
                for op in ops:
                    _, m = bm.mede(cmd, {**amb(t), "MEM": op})
                    mems[(parte, caso, t, op)] = (round((m.pico - m.antes) / 1e6, 1), round((m.depois - m.antes) / 1e6, 1))
            grava()
            print("memória: threads", t, parte, flush=True)


main()
