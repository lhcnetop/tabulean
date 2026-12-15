"""Gera os arquivos sintéticos para medir o leitor e o escritor de Parquet, com uma semente fixa.

  python -I scripts/gen_parquet.py PASTA

- `snappy`, `zstd`, `gzip`: a mesma tabela, de 3 milhões de linhas e 7 colunas, em cada codec, com dicionário onde couber.
- `sem_dic`: a mesma, em Snappy e sem dicionário.     - `grupos`: a mesma, em Snappy, com 300 grupos de 10 mil linhas.
- `largo`: 240 colunas (80 `float64`, 80 `int64` e 80 de texto) e 100 mil linhas.
- `longos`: 200 mil linhas com um texto de 50 a 2000 bytes, feito de palavras sorteadas, e um curto.
- `nulos`: 3 milhões de linhas e 9 colunas, com 90% de nulos em todas.
"""
import pathlib
import sys

import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq

N = 3_000_000
PALAVRAS = ("casa rua viagem tarde manhã zona cidade porto ponte carro motorista recibo aeroporto estação número pedido "
            "entrega cliente valor centavo prazo volta saída chegada cartão dinheiro gorjeta trânsito chuva janela").split()


def main():
    pasta = pathlib.Path(sys.argv[1])
    pasta.mkdir(parents=True, exist_ok=True)
    g = np.random.default_rng(108)

    def poucos(n, k, prefixo):
        return pa.array([f"{prefixo}-{i:04}" for i in range(k)]).take(pa.array(g.integers(0, k, n)))

    def grava(nome, t, **op):
        arq = pasta / f"{nome}.parquet"
        pq.write_table(t, arq, **{"compression": "snappy", "row_group_size": 1_000_000, **op})
        print(f"{arq.name}: {t.num_rows} linhas, {t.num_columns} colunas, {arq.stat().st_size} bytes", flush=True)

    base = pa.table({
        "v": np.round(g.random(N) * 100, 2), "f_muitos": g.random(N), "i_poucos": g.integers(1, 1001, N),
        "i_muitos": g.integers(0, 2 ** 62, N), "t_poucos": poucos(N, 200, "região"),
        "t_muitos": pa.array([f"chave-{i:09}" for i in g.permutation(N)]),
        "quando": pa.array(1_672_531_200_000_000 + np.sort(g.integers(0, 365 * 86_400, N)) * 1_000_000, pa.timestamp("us"))})
    grava("snappy", base)
    grava("zstd", base, compression="zstd")
    grava("gzip", base, compression="gzip")
    grava("sem_dic", base, use_dictionary=False)
    grava("grupos", base, row_group_size=10_000)

    m, largo = 100_000, {}
    for k in range(80):
        largo["v" if k == 0 else f"f{k:03}"] = np.round(g.random(m) * 1000, 2)
        largo[f"i{k:03}"] = g.integers(0, 10 ** (1 + k % 9), m)
        largo[f"t{k:03}"] = poucos(m, 50 * (1 + k % 10), f"coluna{k}")
    grava("largo", pa.table(largo))

    m = 200_000
    tiras = [" ".join(PALAVRAS[i] for i in g.integers(0, len(PALAVRAS), 400)).encode() for _ in range(2000)]

    def longo(i, a, n):   # corta no meio das palavras, mas não de um caractere
        return tiras[i][a:a + n].decode(errors="ignore")

    grava("longos", pa.table({
        "v": g.random(m), "curto": [f"linha {i}" for i in range(m)],
        "longo": [longo(*x) for x in zip(g.integers(0, 2000, m).tolist(), g.integers(0, 300, m).tolist(), g.integers(50, 2001, m).tolist())]}))

    def com_nulos(v):
        return pa.array(v, mask=g.random(N) < 0.9)

    grava("nulos", pa.table({
        **{nm: com_nulos(np.round(g.random(N) * 100, 2)) for nm in ["v", "f1", "f2", "f3"]},
        **{nm: com_nulos(g.integers(0, 10 ** 6, N)) for nm in ["i1", "i2", "i3"]},
        "t1": com_nulos(poucos(N, 200, "região").to_numpy(zero_copy_only=False)),
        "t2": com_nulos(base["t_muitos"].to_numpy())}))


if __name__ == "__main__":
    main()
