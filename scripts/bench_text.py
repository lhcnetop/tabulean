"""Compara as funções de dois textos do Tabulean com as do rapidfuzz.

  lake build api-bench
  python -I scripts/bench_text.py data DIR [--rows 1000000]   grava DIR/short.parquet e DIR/long.parquet
  python -I scripts/bench_text.py run DIR [--reps 5] [--threads 1 16]

`data` precisa do polars. `run` usa o rapidfuzz (`pip install rapidfuzz`) se ele estiver instalado: confere a soma de cada
resultado e mostra a razão dos tempos. Sem ele, mostra só os tempos do Tabulean. O rapidfuzz é chamado por
`process.cpdist`, que faz o laço em C++ com `workers` threads, sobre listas de `str` já prontas; o Tabulean lê as colunas.

Os textos são gerados com semente fixa. Os curtos são nomes de 10 a 40 caracteres, e os longos têm de 300 a 1000. Em metade das
linhas o segundo texto é o primeiro com até 3 edições; na outra metade é outro texto. As colunas `ua` e `ub` têm acentos.
"""
import argparse
import math
import os
import pathlib
import random
import subprocess
import sys
import time

NOMES = "MARIA JOSE ANA JOAO ANTONIO FRANCISCO CARLOS PAULO PEDRO LUCAS LUIZ MARCOS LUIS GABRIEL RAFAEL FRANCISCA DANIEL MARCELO BRUNO".split()
MEIOS = "APARECIDA DA DE DOS CRISTINA EDUARDO HENRIQUE HELENA CONCEICAO FATIMA LUCIA".split()
SOBRENOMES = "SILVA SANTOS OLIVEIRA SOUZA RODRIGUES FERREIRA ALVES PEREIRA LIMA GOMES COSTA RIBEIRO MARTINS CARVALHO ARAUJO ASSUNCAO".split()
ACENTOS = {"JOSE": "JOSÉ", "JOAO": "JOÃO", "ANTONIO": "ANTÔNIO", "LUIS": "LUÍS", "CONCEICAO": "CONCEIÇÃO", "FATIMA": "FÁTIMA", "LUCIA": "LÚCIA",
           "ARAUJO": "ARAÚJO", "ASSUNCAO": "ASSUNÇÃO"}
LIT = "MARIA APARECIDA DA SILVA"


def edita(s, rnd, letras):
    s = list(s)
    for _ in range(rnd.randrange(4)):
        i = rnd.randrange(len(s) + 1)
        op = rnd.randrange(3)
        if op == 0:
            s.insert(i, rnd.choice(letras))
        elif i < len(s):
            if op == 1:
                del s[i]
            else:
                s[i] = rnd.choice(letras)
    return "".join(s)


def dados(a):
    import polars as pl
    d = pathlib.Path(a.dir)
    d.mkdir(parents=True, exist_ok=True)
    rnd = random.Random(7)

    def nome():
        return " ".join([rnd.choice(NOMES), *rnd.choices(MEIOS, k=rnd.randrange(3)), *rnd.choices(SOBRENOMES, k=rnd.randrange(1, 3))])

    def longo():
        n, p = rnd.randrange(300, 1000), []
        while sum(map(len, p)) + len(p) < n:
            p.append(rnd.choice(rnd.choice((NOMES, MEIOS, SOBRENOMES))))
        return " ".join(p)

    for arq, gera, n in (("short", nome, a.rows), ("long", longo, max(1, a.rows // 50))):
        x = [gera() for _ in range(n)]
        col = {}
        for pre, t, letras in (("", x, "ABCDEFGHIJ"), ("u", [" ".join(ACENTOS.get(w, w) for w in s.split(" ")) for s in x], "ABCDEÃÉÇÕÚ")):
            col[pre + "a"] = t
            col[pre + "b"] = [edita(s, rnd, letras) if i % 2 else t[rnd.randrange(n)] for i, s in enumerate(t)]
        pl.DataFrame(col).write_parquet(d / f"{arq}.parquet")


def tabulean(a, t):
    raiz = pathlib.Path(__file__).resolve().parent.parent
    exe = raiz / ".lake/build/bin" / ("api-bench.exe" if os.name == "nt" else "api-bench")
    p = subprocess.run([str(exe), "--text", *(str(pathlib.Path(a.dir) / f"{x}.parquet") for x in ("short", "long")), str(a.reps)],
                       env={**os.environ, "LEAN_NUM_THREADS": str(t)}, capture_output=True, text=True, encoding="utf8")
    if p.returncode:
        sys.exit(p.stderr)
    return {q: (float(ms), float(s)) for q, ms, _, s in (li.split(";") for li in p.stdout.splitlines() if li.count(";") == 3)}


def rapidfuzz(a, t):
    try:
        import numpy as np
        import polars as pl
        from rapidfuzz import process
        from rapidfuzz.distance import Levenshtein as L
    except ImportError:
        return {}
    r = {}

    def mede(nome, f, soma):
        melhor, total = math.inf, 0.0
        for k in range(a.reps):
            if k and total > 4:
                break
            x = time.perf_counter()
            v = f()
            x = time.perf_counter() - x
            melhor, total = min(melhor, x), total + x
        r[nome] = (melhor * 1e3, float(soma(v)))

    for size in ("short", "long"):
        df = pl.read_parquet(pathlib.Path(a.dir) / f"{size}.parquet")
        for kind, p in (("ascii", ""), ("accents", "u")):
            x, y = df[p + "a"].to_list(), df[p + "b"].to_list()
            cp = lambda **kw: process.cpdist(x, y, scorer=L.distance, workers=t, dtype=np.int32, **kw)
            mede(f"levenshtein_{size}_{kind}", cp, lambda v: v.sum())
            for k in (2, 10):
                # acima do limite o rapidfuzz devolve k + 1
                mede(f"levenshtein_at_most_{k}_{size}_{kind}", lambda: cp(score_cutoff=k), lambda v: (v <= k).sum())
            if size == "short":
                mede(f"levenshtein_lit_{size}_{kind}", lambda: process.cdist([LIT], x, scorer=L.distance, workers=t, dtype=np.int32), lambda v: v.sum())
    return r


def run(a):
    for t in a.threads:
        meu, rf = tabulean(a, t), rapidfuzz(a, t)
        print(f"\n{t} thread(s)" + ("" if rf else " (rapidfuzz não instalado)") + "\n\n| consulta | Tabulean (ms) | rapidfuzz (ms) | razão |\n|---|---:|---:|---:|")
        for q, (ms, s) in meu.items():
            if q in rf and rf[q][1] != s:
                sys.exit(f"DIFERE: {q}: {s} != rapidfuzz {rf[q][1]}")
            print(f"| {q} | {ms:.1f} | " + (f"{rf[q][0]:.1f} | {ms / rf[q][0]:.1f}× |" if q in rf else "- | - |"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    d = s.add_parser("data")
    d.add_argument("dir")
    d.add_argument("--rows", type=int, default=1000000)
    r = s.add_parser("run")
    r.add_argument("dir")
    r.add_argument("--reps", type=int, default=5)
    r.add_argument("--threads", type=int, nargs="+", default=[1, 16])
    a = p.parse_args()
    dados(a) if a.cmd == "data" else run(a)
