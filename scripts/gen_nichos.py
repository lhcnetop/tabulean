"""Gera os dados sintéticos de `bench_nichos.py`, com uma semente fixa.

  python -I scripts/gen_nichos.py PASTA

- `eventos_L_D`: 10 milhões de eventos em ordem de `t`. `k` cresce junto, em sequências repetidas de `L` linhas em média
  (1, 10, 100 ou 1000). `D` é a desordem, em milésimos: a fração das linhas que trocaram de lugar com outra, sorteada.
- `chaves_L`: uma linha por valor de `k`, em ordem, com o atributo `d`.
- `vendas`: 5 milhões de linhas fora de ordem, 1000 lojas: a entrada do fluxo de preparação.
- `p_N` e `pd_N`: as tabelas pequenas, de `N` linhas, e a tabela de chaves de cada uma.
"""
import pathlib
import sys

import numpy as np
import polars as pl

N = 10_000_000
SEQUENCIAS = [(1, 0), (10, 0), (100, 0), (1000, 0), (100, 1), (100, 10)]   # comprimento médio, desordem em milésimos
PEQUENAS = [10, 100, 1000, 10_000, 100_000]
INICIO = 1_672_531_200_000_000   # 1/1/2023, em microssegundos


def eventos(g, seq, desordem):
    t = INICIO + np.cumsum(g.integers(0, 6_000_000, N))          # cerca de 11 meses
    k = np.cumsum(g.random(N) < 1 / seq) if seq > 1 else np.arange(N)
    v, w = np.round(g.random(N) * 100, 2), g.integers(0, 1000, N)
    m = N * desordem // 1000 // 2
    if m:
        p = g.choice(N, 2 * m, replace=False)
        a, b = p[:m], p[m:]
        for x in (t, k):
            x[a], x[b] = x[b].copy(), x[a].copy()
    return pl.DataFrame({"t": t, "k": k.astype(np.int64), "v": v, "w": w}).with_columns(pl.col("t").cast(pl.Datetime("us")))


def main():
    pasta = pathlib.Path(sys.argv[1])
    pasta.mkdir(parents=True, exist_ok=True)

    def grava(nome, d):
        d.write_parquet(pasta / f"{nome}.parquet", compression="snappy", row_group_size=1_000_000)
        print(nome, d.shape, (pasta / f"{nome}.parquet").stat().st_size, flush=True)

    for seq, des in SEQUENCIAS:
        d = eventos(np.random.default_rng(seq), seq, des)
        grava(f"eventos_{seq}_{des}", d)
        if des == 0:
            u = d["k"].unique().sort()
            grava(f"chaves_{seq}", pl.DataFrame({"k": u, "d": u % 7}))
    g, m = np.random.default_rng(5), 5_000_000
    grava("vendas", pl.DataFrame({
        "t": INICIO + g.integers(0, 365 * 86_400, m) * 1_000_000, "loja": g.integers(1, 1001, m),
        "v": np.round(g.random(m) * 1000, 2), "q": g.integers(1, 20, m)}).with_columns(pl.col("t").cast(pl.Datetime("us"))))
    for n in PEQUENAS:
        kk = max(2, min(n // 10, 1000))
        grava(f"p_{n}", pl.DataFrame({"k": g.integers(0, kk, n), "v": np.round(g.random(n) * 100, 2), "w": g.integers(0, 1000, n)}))
        grava(f"pd_{n}", pl.DataFrame({"k": np.arange(kk), "d": np.arange(kk) % 7}))


if __name__ == "__main__":
    main()
