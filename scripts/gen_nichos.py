"""Gera os dados sintéticos de `bench_nichos.py`, com uma semente fixa.

  python -I scripts/gen_nichos.py PASTA [COMEÇO DO NOME …]

- `eventos_L_D`: 10 milhões de eventos em ordem de `t`. `k` cresce junto, em sequências repetidas de `L` linhas em média
  (1, 10, 100 ou 1000). `D` é a desordem, em milésimos: a fração das linhas que trocaram de lugar com outra, sorteada.
- `chaves_L`: uma linha por valor de `k`, em ordem, com o atributo `d`.
- `vendas`: 5 milhões de linhas fora de ordem, 1000 lojas: a entrada do fluxo de preparação.
- `janelas_G`: 5 milhões de linhas fora de ordem, com `G` grupos em `g`, o mesmo grupo como texto em `x`, e 5% de nulos
  em `n`.
  `-esparsas`: chaves sorteadas nos 64 bits, em vez de 0 a `G`. `-500k` e `-20M`: outros números de linhas.
- `p_N` e `pd_N`: as tabelas pequenas, de `N` linhas, e a tabela de chaves de cada uma.
- `a_N`: mil arquivos de `N` linhas.
"""
import pathlib
import sys

import numpy as np
import polars as pl

N = 10_000_000
SEQUENCIAS = [(1, 0), (10, 0), (100, 0), (1000, 0), (100, 1), (100, 10)]   # comprimento médio, desordem em milésimos
GRUPOS = [10, 1000, 100_000, 1_000_000]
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
    pasta, so = pathlib.Path(sys.argv[1]), sys.argv[2:]
    pasta.mkdir(parents=True, exist_ok=True)

    def grava(nome, d):
        if so and not nome.startswith(tuple(so)):
            return
        d.write_parquet(pasta / f"{nome}.parquet", compression="snappy", row_group_size=1_000_000)
        print(nome, d.shape, (pasta / f"{nome}.parquet").stat().st_size, flush=True)

    for seq, des in SEQUENCIAS:
        d = eventos(np.random.default_rng(seq), seq, des)
        grava(f"eventos_{seq}_{des}", d)
        if des == 0:
            u = d["k"].unique().sort()
            grava(f"chaves_{seq}", pl.DataFrame({"k": u, "d": u % 7}))
    m = 5_000_000
    g = np.random.default_rng(5)
    grava("vendas", pl.DataFrame({
        "t": INICIO + g.integers(0, 365 * 86_400, m) * 1_000_000, "loja": g.integers(1, 1001, m),
        "v": np.round(g.random(m) * 1000, 2), "q": g.integers(1, 20, m)}).with_columns(pl.col("t").cast(pl.Datetime("us"))))
    for k, m, resto in [(k, m, "") for k in GRUPOS] + [(k, m, "-esparsas") for k in GRUPOS[1:]] + [(1000, 500_000, "-500k"), (1000, 20_000_000, "-20M")]:
        if so and not f"janelas_{k}{resto}".startswith(tuple(so)):
            continue
        g = np.random.default_rng(k)
        i = g.integers(0, k, m)
        if resto == "-esparsas":   # as mesmas repetições, com chaves espalhadas pelos 64 bits
            i = g.integers(-2 ** 62, 2 ** 62, k)[i]
        grava(f"janelas_{k}{resto}", pl.DataFrame({"g": i, "v": np.round(g.random(m) * 100, 2), "w": g.integers(0, 1000, m)}).with_columns(
            x=pl.lit("grupo-") + pl.col("g").cast(pl.String).str.zfill(6), n=pl.when(pl.Series(g.random(m) < 0.95)).then("v")))
    g = np.random.default_rng(7)
    for n in PEQUENAS:
        kk = max(2, min(n // 10, 1000))
        grava(f"p_{n}", pl.DataFrame({"k": g.integers(0, kk, n), "v": np.round(g.random(n) * 100, 2), "w": g.integers(0, 1000, n)}))
        if n in (100, 1000, 10_000) and (not so or "a_" in so):   # mil arquivos de `n` linhas
            (pasta / f"a_{n}").mkdir(exist_ok=True)
            for i in range(1000):
                pl.DataFrame({"k": g.integers(0, kk, n), "v": np.round(g.random(n) * 100, 2), "w": g.integers(0, 1000, n)}).write_parquet(
                    pasta / f"a_{n}/{i}.parquet", compression="snappy")
        grava(f"pd_{n}", pl.DataFrame({"k": np.arange(kk), "d": np.arange(kk) % 7}))


if __name__ == "__main__":
    main()
