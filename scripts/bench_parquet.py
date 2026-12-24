"""Leitura, gravação e consultas de Parquet no polars, para `bench.py`. Os arquivos vêm de `gen_parquet.py`.

Os arquivos são lidos da memória e gravados na memória. O lado do Tabulean está em `Tests/ApiBench/ParquetSint.lean`.
"""
import io
import pathlib
from datetime import datetime as D

from bench_modos import do_arquivo, gravacao, leitura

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
CONSULTAR = {   # consulta que começa no arquivo de 300 grupos de linhas -> o que é, etiquetas a mais
    "filter": ("`filter` de um mês, 300 grupos de linhas em ordem de data", "filtro texto"),
    "filter_group_by": ("`filter` de um mês e `group_by`, 300 grupos de linhas em ordem de data", "filtro group_by"),
    "group_by": ("`group_by` de uma chave `int64`: `len`, `sum`, 300 grupos de linhas", "group_by"),
}


def consultas(Consulta):
    r = {f"pq_le_{q}": Consulta(f"Ler: {d}", "parquet", f"io {et}", rap) for q, (d, et, rap) in LER.items()}
    r |= {f"pq_grava_{q}": Consulta(f"Gravar: {d}", "parquet", f"io {et}", rap) for q, (d, et, rap, _, _) in GRAVAR.items()}
    return r | {f"pq_scan_{q}": Consulta(f"Do arquivo: {d}", "parquet", f"io {et}", q == "filter_group_by") for q, (d, et) in CONSULTAR.items()}


def chaves(nome):
    return ["i_poucos"] if nome.endswith("group_by") else []   # as outras saem na ordem do arquivo


def polars(pasta, tam, pedidas):
    """Gera (nome, consulta em cada modo, resumo). Cada arquivo só é lido se for usado."""
    import polars as pl
    pasta = pathlib.Path(pasta)

    for q in LER:
        if f"pq_le_{q}" in pedidas:
            bs = (pasta / f"{q}.parquet").read_bytes()
            yield f"pq_le_{q}", leitura(lambda: io.BytesIO(bs)), lambda d: (d.height, d["v"].sum())
    for q, (_, _, _, arq, op) in GRAVAR.items():
        if f"pq_grava_{q}" in pedidas:
            df = pl.read_parquet(pasta / f"{arq}.parquet").rechunk()
            yield f"pq_grava_{q}", gravacao(df, **{"compression": "snappy", **op}), lambda _: (df.height, 0)
    if any(q.startswith("pq_scan_") for q in pedidas):
        bs = (pasta / "grupos.parquet").read_bytes()
        c = pl.col
        mes = (c("quando") >= D(2023, 3, 1)) & (c("quando") < D(2023, 4, 1))
        for q, colunas, f, nm in [
            ("filter", ["quando", "v", "t_poucos"], lambda d: d.select("quando", "v", "t_poucos").filter(mes), "v"),
            ("filter_group_by", ["quando", "v", "i_poucos"], lambda d: d.filter(mes).group_by("i_poucos").agg(n=pl.len(), s=c("v").sum()), "s"),
            ("group_by", ["v", "i_poucos"], lambda d: d.group_by("i_poucos").agg(n=pl.len(), s=c("v").sum()), "s"),
        ]:
            yield f"pq_scan_{q}", do_arquivo(lambda: io.BytesIO(bs), colunas, f), lambda d, nm=nm: (d.height, d[nm].sum())
