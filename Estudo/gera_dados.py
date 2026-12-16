"""Arquivos do estudo de colunas: `python -I estudo/gera_dados.py PASTA [linhas]`.

Para cada cardinalidade, `s_<d>` (texto `s`, `v` float64) e `d_<d>` (as chaves distintas e `w`), com o pyarrow como vem
de fábrica (`_pa`: dicionário de até 1 MiB por row group), com dicionário forçado (`_dic`) e sem (`_sem`). Para o teste
da escolha automática, também os gravados por polars e DuckDB. `largo_<c>`: `c` colunas float64."""
import pathlib
import sys
import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq
import polars as pl
import duckdb

P = pathlib.Path(sys.argv[1]); P.mkdir(exist_ok=True)
N = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10_000_000
g = np.random.default_rng(7)
FORCA = dict(dictionary_pagesize_limit=1 << 30)


def textos(x, largura):
    """`x` em decimal com zeros à esquerda, sem laço em Python."""
    b = np.empty((len(x), largura), np.uint8)
    x = x.copy()
    for k in range(largura - 1, 0, -1):
        b[:, k] = 48 + x % 10
        x //= 10
    b[:, 0] = ord("k")
    off = np.arange(len(b) + 1, dtype=np.int32) * largura
    return pa.StringArray.from_buffers(len(b), pa.py_buffer(off), pa.py_buffer(b.tobytes()))


v = pa.array(g.random(N))
for nome, d, larg in [("10", 10, 12), ("1k", 1000, 12), ("1kcurto", 1000, 6), ("100k", 100_000, 12),
                      ("1klongo", 1000, 60), ("todos", N * 10, 12)]:
    x = g.integers(0, d, N)
    t = pa.table({"s": textos(x, larg), "v": v})
    for suf, o in [("pa", {}), ("dic", FORCA), ("sem", dict(use_dictionary=False))]:
        pq.write_table(t, P / f"s_{nome}_{suf}.parquet", **o)
    chaves = np.unique(x)
    g.shuffle(chaves)
    if d > 1_000_000:
        chaves = chaves[:1_000_000]
    pq.write_table(pa.table({"s": textos(chaves, larg), "w": pa.array(g.random(len(chaves)))}), P / f"d_{nome}.parquet", **FORCA)
    if nome in ("10", "1k", "100k", "todos"):
        pl.from_arrow(t).write_parquet(P / f"s_{nome}_polars.parquet")
        duckdb.sql(f"copy t to '{(P / f's_{nome}_duckdb.parquet').as_posix()}' (format parquet)")
    print(nome, flush=True)

for c, n in [(2, N), (10, N), (100, N // 10)]:
    pq.write_table(pa.table({f"c{i}": g.random(n) for i in range(c)}), P / f"largo_{c}.parquet",
                   row_group_size=n // 10, use_dictionary=False)

# fato com a chave quase em ordem (como uma data de carga) e uma tabela pequena com chaves de 5% do intervalo
k = np.sort(g.integers(0, N, N)) + g.integers(0, 1000, N)
pq.write_table(pa.table({"k": k, "s": textos(g.integers(0, 1000, N), 12), "v": v}), P / "fato.parquet", row_group_size=N // 20)
dk = N // 2 + g.choice(N // 20, N // 200, replace=False)
pq.write_table(pa.table({"k": dk, "w": g.random(len(dk))}), P / "dim_k.parquet")
