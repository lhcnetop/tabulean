"""Gera as tabelas do H2O db-benchmark em Parquet (Snappy), com numpy e uma semente fixa.

  python -I scripts/gen_h2o.py PASTA [--linhas 1e7] [--so k100 k10000 k100_nulos join]

Segue o esquema e as distribuições de `_data/groupby-datagen.R` e `_data/join-datagen.R`, de
https://github.com/duckdblabs/db-benchmark. Os valores não são os mesmos: lá o sorteio é o do R.

group by, N linhas e K grupos (`G1_{N}_{K}_{nulos}_0.parquet`), tudo sorteado com reposição:
  id1, id2  texto, "id001" a "id{K}"          id3  texto, "id0000000001" a N/K
  id4, id5  inteiro, 1 a K                    id6  inteiro, 1 a N/K
  v1  inteiro, 1 a 5     v2  inteiro, 1 a 15     v3  float de 0 a 100, com 6 casas
  Com 5% de nulos: 5% dos valores distintos de cada id viram nulos, em todas as linhas deles, e 5% das linhas de cada v.

join, N linhas (`J1_{N}_NA_0_0.parquet` e as tabelas da direita, com N/1e6, N/1e3 e N linhas):
  as chaves id1, id2 e id3 têm N/1e6, N/1e3 e N valores distintos; 90% deles estão dos dois lados, e 10%, só de um.
  id4, id5 e id6 são as mesmas chaves em texto ("id" e o número). v1 (esquerda) e v2 (direita) são floats de 0 a 100.
"""
import argparse
import pathlib
import time

import numpy as np
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

SEMENTE = 108
BLOCO = 1_000_000   # linhas por grupo de linhas
VARIANTES = {"k100": (100, 0), "k10000": (10_000, 0), "k100_nulos": (100, 5)}


def sci(n):
    """10000000 -> "1e7", como nos nomes dos arquivos do db-benchmark."""
    e = len(str(n)) - 1
    return f"{n // 10 ** e}e{e}"


def grava(arq, n, colunas):
    """`colunas`: nome -> função que dá o pedaço [a, b) da coluna, para a tabela inteira não ficar em texto na memória."""
    t0, w = time.time(), None
    for a in range(0, n, BLOCO):
        t = pa.table({nm: f(a, min(n, a + BLOCO)) for nm, f in colunas.items()})
        w = w or pq.ParquetWriter(arq, t.schema, compression="snappy")
        w.write_table(t, row_group_size=BLOCO)
    w.close()
    print(f"{arq.name}: {n} linhas, {arq.stat().st_size} bytes, {time.time() - t0:.0f} s", flush=True)


def inteiros(v, nulo=None):
    return lambda a, b: pa.array(v[a:b], mask=None if nulo is None else nulo[a:b])


def textos(v, nomes, nulo=None):
    """Texto a partir de um código de 1 em diante: `nomes[v - 1]`."""
    return lambda a, b: nomes.take(pa.array(v[a:b] - 1, mask=None if nulo is None else nulo[a:b]))


def rotulos(v):
    """"id" e o número, como `sprintf("id%.0f")`."""
    return lambda a, b: pc.binary_join_element_wise(pa.scalar("id"), pc.cast(pa.array(v[a:b]), pa.string()), "")


def group_by(pasta, n, k, nas):
    g = np.random.default_rng([SEMENTE, n, k, nas])
    poucos = pa.array([f"id{i:03}" for i in range(1, k + 1)])
    muitos = pa.array([f"id{i:010}" for i in range(1, n // k + 1)])
    faixas = {"id1": k, "id2": k, "id3": n // k, "id4": k, "id5": k, "id6": n // k, "v1": 5, "v2": 15}
    v = {nm: g.integers(1, f, n, dtype=np.int32, endpoint=True) for nm, f in faixas.items()}
    v3 = np.round(g.random(n) * 100, 6)
    nulo = dict.fromkeys([*faixas, "v3"])
    if nas:
        for nm in nulo:
            if nm.startswith("id"):
                some = np.zeros(faixas[nm] + 1, dtype=bool)
                some[g.choice(faixas[nm], faixas[nm] * nas // 100, replace=False) + 1] = True
                nulo[nm] = some[v[nm]]
            else:
                nulo[nm] = np.zeros(n, dtype=bool)
                nulo[nm][g.choice(n, n * nas // 100, replace=False)] = True
    cols = {nm: inteiros(v[nm], nulo[nm]) for nm in v}
    for nm, nomes in [("id1", poucos), ("id2", poucos), ("id3", muitos)]:
        cols[nm] = textos(v[nm], nomes, nulo[nm])
    grava(pasta / f"G1_{sci(n)}_{sci(k)}_{nas}_0.parquet", n, {**cols, "v3": inteiros(v3, nulo["v3"])})


def join(pasta, n):
    g = np.random.default_rng([SEMENTE, n])

    def separa(m):   # chaves dos dois lados, só da esquerda e só da direita
        p = g.permutation(m + m // 10).astype(np.int32) + 1
        return p[:m - m // 10], p[m - m // 10:m], p[m:]

    def espalha(chaves, m):   # cada chave ao menos uma vez; o resto, sorteado com reposição
        return g.permutation(np.concatenate([chaves, g.choice(chaves, m - len(chaves))]))

    niveis = [separa(n // 10 ** 6), separa(n // 10 ** 3), separa(n)]
    for lado, usa, m in [("NA", 3, n), (sci(n // 10 ** 6), 1, n // 10 ** 6), (sci(n // 10 ** 3), 2, n // 10 ** 3), (sci(n), 3, n)]:
        ids = [espalha(np.concatenate([x, esq if lado == "NA" else dir_]), m) for x, esq, dir_ in niveis[:usa]]
        v = np.round(g.random(m) * 100, 6)
        grava(pasta / f"J1_{sci(n)}_{lado}_0_0.parquet", m, {
            **{f"id{i + 1}": inteiros(x) for i, x in enumerate(ids)}, **{f"id{i + 4}": rotulos(x) for i, x in enumerate(ids)},
            "v1" if lado == "NA" else "v2": inteiros(v)})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("pasta", type=pathlib.Path)
    p.add_argument("--linhas", type=float, default=1e7, help="potência de dez, de 1e7 em diante")
    p.add_argument("--so", nargs="+", choices=[*VARIANTES, "join"], default=[*VARIANTES, "join"])
    a = p.parse_args()
    n = int(a.linhas)
    if n < 10 ** 7 or n != 10 ** (len(str(n)) - 1):
        p.error("--linhas: use 1e7 ou 1e8")
    a.pasta.mkdir(parents=True, exist_ok=True)
    for nome in a.so:
        if nome == "join":
            join(a.pasta, n)
        else:
            group_by(a.pasta, n, *VARIANTES[nome])
