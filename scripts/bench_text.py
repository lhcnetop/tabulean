"""Compara as funções de textos do Tabulean com um laço em Python puro e com o rapidfuzz.

  lake build api-bench
  python -I scripts/bench_text.py data DIR [--rows 1000000]   grava DIR/short.parquet e DIR/long.parquet
  python -I scripts/bench_text.py run DIR [--reps 5] [--threads 1 16] [--sample 20000]

`data` precisa do polars, e o laço em Python precisa dele para ler os arquivos. O laço é `for a, b in zip(...)` sobre listas de `str`
já prontas, só com a biblioteca padrão, nas primeiras `--sample` linhas dos curtos e 1 a cada 50 disso nos longos. O tempo mostrado é
o dele vezes `linhas / amostra`: é uma estimativa. Quando a amostra cobre o arquivo todo, a soma é conferida. `--sample 0` pula o laço.

`run` usa o rapidfuzz (`pip install rapidfuzz`) se ele estiver instalado: confere a soma de cada
resultado e mostra a razão dos tempos. Sem ele, mostra só os tempos do Tabulean. As funções que ele não tem (cosseno, Jaccard e as de
normalizar) saem só com o tempo do Tabulean. O rapidfuzz é chamado por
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
import unicodedata
from collections import Counter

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
    return {q: (float(ms), float(s)) for q, _, ms, _, s in (li.split(";") for li in p.stdout.splitlines() if li.count(";") == 4)}


def rapidfuzz(a, t):
    try:
        import numpy as np
        import polars as pl
        from rapidfuzz import process
        from rapidfuzz.distance import JaroWinkler, LCSseq, Levenshtein as L, Prefix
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
            f64 = lambda s: process.cpdist(x, y, scorer=s, workers=t, dtype=np.float64)
            mede(f"jaro_winkler_{size}_{kind}", lambda: f64(JaroWinkler.similarity), lambda v: v.sum())
            mede(f"lcs_len_{size}_{kind}", lambda: f64(LCSseq.similarity), lambda v: v.sum())
            mede(f"common_prefix_len_{size}_{kind}", lambda: f64(Prefix.similarity), lambda v: v.sum())
            if size == "short":
                mede(f"levenshtein_lit_{size}_{kind}", lambda: process.cdist([LIT], x, scorer=L.distance, workers=t, dtype=np.int32), lambda v: v.sum())
    return r


def lev(a, b):
    p = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        q = [i]
        for j, y in enumerate(b, 1):
            q.append(p[j - 1] if x == y else 1 + min(p[j - 1], p[j], q[-1]))
        p = q
    return p[-1]


def lcs(a, b):
    p = [0] * (len(b) + 1)
    for x in a:
        q = [0]
        for j, y in enumerate(b, 1):
            q.append(p[j - 1] + 1 if x == y else max(p[j], q[-1]))
        p = q
    return p[-1]


def grams(s):
    return [s[i:i + 3] for i in range(len(s) - 2)]


def cosseno(a, b):
    if len(a) < 3 or len(b) < 3:
        return 0.0
    x, y = Counter(grams(a)), Counter(grams(b))
    return sum(n * y[g] for g, n in x.items()) / math.sqrt(sum(n * n for n in x.values()) * sum(n * n for n in y.values()))


def jaccard(a, b):
    if len(a) < 3 or len(b) < 3:
        return 0.0
    x, y = set(grams(a)), set(grams(b))
    return len(x & y) / len(x | y)


def prefixo(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


def jaro_winkler(a, b):
    if not a and not b:
        return 1.0
    w, livre, pa = max(0, max(len(a), len(b)) // 2 - 1), [True] * len(b), []
    for i, x in enumerate(a):
        for j in range(max(0, i - w), min(len(b), i + w + 1)):
            if livre[j] and b[j] == x:
                livre[j] = False
                pa.append(x)
                break
    if not pa:
        return 0.0
    m, t = len(pa), sum(x != y for x, y in zip(pa, (y for j, y in enumerate(b) if not livre[j])))
    s = (m / len(a) + m / len(b) + (m - t // 2) / m) / 3
    return s + min(4, prefixo(a, b)) * 0.1 * (1 - s) if s > 0.7 else s


def sem_acento(s):
    return "".join(c for c in unicodedata.normalize("NFD", s) if not unicodedata.combining(c))


def laco(a):
    if not a.sample:
        return {}
    try:
        import polars as pl
    except ImportError:
        return {}
    r = {}
    for size, n in (("short", a.sample), ("long", max(1, a.sample // 50))):
        df = pl.read_parquet(pathlib.Path(a.dir) / f"{size}.parquet")
        todas, df = df.height, df.head(n)
        for kind, p in (("ascii", ""), ("accents", "u")):
            x, y = df[p + "a"].to_list(), df[p + "b"].to_list()

            def mede(nome, f, soma=True):
                t = time.perf_counter()
                v = f()
                t = time.perf_counter() - t
                r[f"{nome}_{size}_{kind}"] = (t * 1e3 * todas / len(x), float(math.fsum(v)) if soma and len(x) == todas else None)

            mede("levenshtein", lambda: [lev(u, v) for u, v in zip(x, y)])
            for k in (2, 10):
                mede(f"levenshtein_at_most_{k}", lambda: [lev(u, v) <= k for u, v in zip(x, y)])
            mede("cosine", lambda: [cosseno(u, v) for u, v in zip(x, y)])
            mede("cosine_at_least_0.8", lambda: [cosseno(u, v) >= 0.8 for u, v in zip(x, y)])
            mede("jaccard_at_least_0.5", lambda: [jaccard(u, v) >= 0.5 for u, v in zip(x, y)])
            mede("jaro_winkler", lambda: [jaro_winkler(u, v) for u, v in zip(x, y)])
            mede("lcs_len", lambda: [lcs(u, v) for u, v in zip(x, y)])
            mede("common_prefix_len", lambda: [prefixo(u, v) for u, v in zip(x, y)])
            mede("hamming", lambda: [sum(c != d for c, d in zip(u, v)) if len(u) == len(v) else 0 for u, v in zip(x, y)])
            mede("normalize", lambda: [" ".join(sem_acento(u).lower().split()) for u in x], False)
            mede("strip_accents", lambda: [sem_acento(u) for u in x], False)
            mede("collapse_spaces", lambda: [" ".join(u.split()) for u in x], False)
            if size == "short":
                mede("levenshtein_lit", lambda: [lev(u, LIT) for u in x])
                mede("cosine_lit", lambda: [cosseno(u, LIT) for u in x])
    return r


def run(a):
    py = laco(a)
    for t in a.threads:
        meu, rf = tabulean(a, t), rapidfuzz(a, t)
        print(f"\n{t} thread(s)" + ("" if rf else " (rapidfuzz não instalado)")
              + "\n\n| consulta | Tabulean (ms) | laço em Python (ms) | ganho | rapidfuzz (ms) | razão |\n|---|---:|---:|---:|---:|---:|")
        for q, (ms, s) in meu.items():
            if q in rf and not math.isclose(rf[q][1], s, rel_tol=1e-9, abs_tol=1e-6):
                sys.exit(f"DIFERE: {q}: {s} != rapidfuzz {rf[q][1]}")
            if q in py and py[q][1] is not None and not math.isclose(py[q][1], s, rel_tol=1e-9, abs_tol=1e-6):
                sys.exit(f"DIFERE: {q}: {s} != laço em Python {py[q][1]}")
            print(f"| {q} | {ms:.1f} | " + (f"{py[q][0]:.0f} | {py[q][0] / ms:.0f}× | " if q in py else "- | - | ") + (f"{rf[q][0]:.1f} | {ms / rf[q][0]:.1f}× |" if q in rf else "- | - |"))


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
    r.add_argument("--sample", type=int, default=20000)
    a = p.parse_args()
    dados(a) if a.cmd == "data" else run(a)
