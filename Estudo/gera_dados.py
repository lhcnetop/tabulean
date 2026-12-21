"""Dados do estudo: 10 milhões de linhas, Parquet sem compressão nem dicionário, row groups de 2^20 linhas.

  python -I Estudo/gera_dados.py PASTA [LINHAS]

a_ORDEM.parquet: `k` inteiro de 0 a 10^8, `d` data, `f` = `k` em float com 1% de NaN, `kn` = `k` com 10% de nulos, `v` float.
  ordenado; trechos (mil trechos, cada um ordenado, em ordem sorteada); quase (cada linha a até 10 mil posições do lugar);
  fora (ordenado, com 0,1% das linhas trocadas de lugar); embaralhado.
b_L.parquet: sequências de comprimento médio L (geométrico; com L = 1 os vizinhos são sempre diferentes).
  `k` inteiro com mil distintos espalhados em 10^12, `d` data, `b` bool, `c` código de 32 bits (mil distintos), `v` float, `w` inteiro.
dim.parquet: metade das chaves `k`, com `z`; dimc.parquet: metade dos códigos."""
import pathlib
import sys

import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq

pasta = pathlib.Path(sys.argv[1])
N = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000_000
pasta.mkdir(parents=True, exist_ok=True)
g = np.random.default_rng(20261221)


def grava(nome, t):
    pq.write_table(t, pasta / f"{nome}.parquet", compression="NONE", use_dictionary=False, row_group_size=1 << 20)


def data(dias):
    return pa.array(dias.astype("int32"), pa.int32()).cast(pa.date32())


base = np.sort(g.integers(0, 100_000_000, N))
v = g.random(N)
ordens = {"ordenado": base, "embaralhado": g.permutation(base)}
ordens["trechos"] = np.concatenate([base[p] for p in (lambda q: [q[i] for i in g.permutation(len(q))])(np.array_split(np.arange(N), 1000))])
ordens["quase"] = base[np.argsort(np.arange(N) + g.integers(-10_000, 10_001, N), kind="stable")]
fora = base.copy()
ix = g.choice(N, N // 1000, replace=False)
fora[ix] = fora[g.permutation(ix)]
ordens["fora"] = fora
for nome, k in ordens.items():
    f = k.astype("float64")
    f[g.random(N) < 0.01] = np.nan
    grava("a_" + nome, pa.table({"k": k, "d": data(k // 10_000), "f": f, "kn": pa.array(k, mask=g.random(N) < 0.1), "v": v}))

chaves = np.sort(g.choice(10**12, 1000, replace=False))
for L in (1, 4, 32, 1000):
    comp = np.ones(N, "int64") if L == 1 else g.geometric(1 / L, N // L * 2 + 1000)
    fins = np.cumsum(comp)
    m = int(np.searchsorted(fins, N)) + 1
    comp = comp[:m]
    comp[-1] -= fins[m - 1] - N
    c = np.cumsum(g.integers(1, 1000, m)) % 1000      # o passo nunca é 0 módulo 1000: sequências vizinhas têm valores diferentes
    c = np.repeat(c, comp)
    b = np.repeat(np.arange(m) % 2 == 0, comp)
    grava(f"b_{L}", pa.table({"k": chaves[c], "d": data(10_000 + c), "b": b, "c": c.astype("int32"), "v": v, "w": g.integers(-1000, 1000, N)}))
    print(L, "sequências", m)
meia = np.arange(0, 1000, 2)
grava("dim", pa.table({"k": chaves[meia], "z": meia * 3}))
grava("dimc", pa.table({"c": meia.astype("int32"), "z": meia * 3}))
