"""Leitura e gravação de Parquet no polars, para `bench.py`. Os arquivos vêm de `gen_parquet.py`.

Os arquivos são lidos da memória e gravados na memória. O lado do Tabulean está em `Tests/ApiBench/ParquetSint.lean`.
"""
import io
import pathlib

BASE = "3 milhões de linhas e 7 colunas"
LER = {   # arquivo -> o que é, etiquetas a mais, se é do conjunto rápido
    "snappy": (f"{BASE}, Snappy", "texto", True),
    "zstd": ("a mesma tabela, ZSTD", "texto", True),
    "gzip": ("a mesma tabela, GZIP", "texto", False),
    "sem_dic": ("a mesma tabela, Snappy, sem dicionário", "texto", True),
    "grupos": ("a mesma tabela, Snappy, 300 grupos de linhas", "texto", False),
    "largo": ("240 colunas e 100 mil linhas, Snappy", "texto", True),
    "longos": ("200 mil linhas com textos de 50 a 2000 bytes, Snappy", "texto", True),
    "nulos": ("3 milhões de linhas e 9 colunas com 90% de nulos, Snappy", "texto nulos", True),
}
GRAVAR = {   # gravação -> o que é, etiquetas a mais, se é do conjunto rápido, arquivo lido e opções do polars
    "snappy": (f"{BASE}, Snappy", "texto", True, "snappy", {}),
    "zstd": ("a mesma tabela, ZSTD", "texto", True, "snappy", {"compression": "zstd"}),
    "sem_codec": ("a mesma tabela, sem compressão", "texto", False, "snappy", {"compression": "uncompressed"}),
    "grupos": ("a mesma tabela, Snappy, 300 grupos de linhas", "texto", False, "snappy", {"row_group_size": 10_000}),
    "largo": ("240 colunas e 100 mil linhas, Snappy", "texto", True, "largo", {}),
    "longos": ("200 mil linhas com textos de 50 a 2000 bytes, Snappy", "texto", False, "longos", {}),
    "nulos": ("3 milhões de linhas e 9 colunas com 90% de nulos, Snappy", "texto nulos", False, "nulos", {}),
}


def consultas(Consulta):
    r = {f"pq_le_{q}": Consulta(f"Ler: {d}", "parquet", f"io {et}", rap) for q, (d, et, rap) in LER.items()}
    return r | {f"pq_grava_{q}": Consulta(f"Gravar: {d}", "parquet", f"io {et}", rap) for q, (d, et, rap, _, _) in GRAVAR.items()}


def chaves(nome):
    return []   # as linhas saem na ordem do arquivo


def polars(pasta, tam, pedidas):
    """Gera (nome, consulta, resumo). Cada arquivo só é lido se for usado."""
    import polars as pl
    pasta = pathlib.Path(pasta)

    def grava(df, op):
        saida = io.BytesIO()
        df.write_parquet(saida, **{"compression": "snappy", **op})
        return saida

    for q in LER:
        if f"pq_le_{q}" in pedidas:
            bs = (pasta / f"{q}.parquet").read_bytes()
            yield f"pq_le_{q}", lambda: pl.read_parquet(io.BytesIO(bs)), lambda d: (d.height, d["v"].sum())
    for q, (_, _, _, arq, op) in GRAVAR.items():
        if f"pq_grava_{q}" in pedidas:
            df = pl.read_parquet(pasta / f"{arq}.parquet").rechunk()
            yield f"pq_grava_{q}", lambda: grava(df, op), lambda _: (df.height, 0)
