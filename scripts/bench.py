"""Compara os tempos da API do Tabulean com os do polars e grava a tabela em Markdown.

  lake build api-bench
  python -I scripts/bench.py run VIAGENS.parquet [--saida docs/desempenho.md] [--reps 5] [--threads 1 16]
                                 [--rodadas 2] [--nota "texto sobre a medição"] [--antes ANTIGA.md --versao v0.1]
  python -I scripts/bench.py run VIAGENS.parquet --conjunto rapido --etiqueta str [--antes docs/desempenho.md --versao main]
  python -I scripts/bench.py run VIAGENS.parquet --so rank rank_over --saida docs/desempenho.md
  python -I scripts/bench.py run PASTA --dados h2o [--tamanho 1e7] [as mesmas opções]
  python -I scripts/bench.py run PASTA --dados h2o --memoria [--saida docs/desempenho-memoria.md] [as mesmas opções]
  python -I scripts/bench.py confere PASTA --dados h2o [--tamanho 1e7] [--so k100_q1]
  python -I scripts/bench.py listar [--dados taxi] [--conjunto rapido] [--etiqueta str]

`--dados` escolhe o conjunto de dados, e as outras opções escolhem dentro dele. Cada consulta de `CONSULTAS` tem um
conjunto de dados e etiquetas. `--conjunto rapido` escolhe ao menos uma consulta de cada família, `--etiqueta`, as que
têm alguma dessas etiquetas, e `--so`, as desses nomes; juntas, as opções se somam. Sem nenhuma, ou com `--conjunto
completo`, mede todas e escreve o documento inteiro. Com uma parte das consultas, mostra a tabela delas ou, com
`--saida`, troca só as linhas delas na tabela que já existe. Com `--rodadas`, repete tudo, fica com o melhor tempo e
avisa quais linhas variaram. Com `--antes`, a última coluna traz os tempos do Tabulean de uma tabela gravada antes, com
o nome em `--versao`.

VIAGENS.parquet: um mês de "Yellow Taxi Trip Records" da NYC TLC com os códigos em int64, como o de
janeiro de 2023. Cada combinação de motor e número de threads roda num processo próprio. O script
para com erro se um resultado do Tabulean diferir do polars (linhas e soma de uma coluna). `confere` não mede:
compara o resultado inteiro, linha a linha, com o do polars (todos os conjuntos, menos o de táxi).

Com `--memoria`, mede a memória em vez do tempo, numa execução separada: cada consulta roda uma vez, num processo só
dela, e vale a mediana das `--rodadas`. O método está em `bench_mem.py`, e `--dados calibra` (no lugar da pasta, `-`) o
confere com alocações de tamanho conhecido. A tabela da página fica entre `<!-- memoria DADOS TAMANHO -->` e `<!-- fim -->`.

Fora do de táxi, `--saida` troca na página só a tabela entre `<!-- tabela DADOS TAMANHO -->` e `<!-- fim -->`.
"""
import argparse
import datetime
import io
import json
import math
import os
import pathlib
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))   # com -I, a pasta do script fica fora
sys.dont_write_bytecode = True
import bench_h2o  # noqa: E402
import bench_mem  # noqa: E402
import bench_parquet  # noqa: E402
import bench_tpch  # noqa: E402

RAIZ = pathlib.Path(__file__).resolve().parent.parent
EXE = RAIZ / ".lake/build/bin" / ("api-bench.exe" if os.name == "nt" else "api-bench")

TRIPS = ["VendorID", "tpep_pickup_datetime", "passenger_count", "trip_distance", "store_and_fwd_flag", "PULocationID",
         "DOLocationID", "fare_amount", "tip_amount", "total_amount"]


class Consulta(NamedTuple):
    descricao: str          # o que faz, como aparece na tabela
    dados: str              # conjunto de dados, em DADOS
    etiquetas: str          # separadas por espaço; a primeira é a família
    rapida: bool = False    # entra no conjunto rápido


# conjunto de dados -> o que é, os tamanhos e o módulo com as consultas no polars (as de táxi ficam aqui)
DADOS = {
    "taxi": ("um mês de viagens de táxi da NYC TLC", ["-"], None),
    "h2o": ("H2O db-benchmark, de `gen_h2o.py`", ["1e7", "1e8"], bench_h2o),
    "parquet": ("arquivos sintéticos, de `gen_parquet.py`", ["-"], bench_parquet),
    "tpch": ("TPC-H, de `gen_tpch.py`", ["sf1", "sf10"], bench_tpch),
    "calibra": ("alocações de tamanho conhecido, para conferir `--memoria`", ["-"], bench_mem),
}

ETIQUETAS = {
    "calibra": "alocações de tamanho conhecido",
    "io": "ler e gravar Parquet",
    "filtro": "`filter`",
    "aritmetica": "contas por linha",
    "agregacao": "agregações do frame todo",
    "group_by": "`group_by` com `agg`",
    "join": "todos os tipos de `join`",
    "unique": "`unique` e `value_counts`",
    "ordenacao": "`sort`, `top_k` e `rank`",
    "remodelar": "`concat` e `unpivot`",
    "str": "funções `.str`",
    "dt": "funções `.dt`",
    "janela": "`over`, `shift`, acumuladas e `rolling`",
    "duas-colunas": "contas e comparações entre duas colunas",
    "texto": "alguma coluna de texto entra na conta",
    "nulos": "alguma coluna usada tem nulos",
}

CONSULTAS = {
    "read_parquet": Consulta("Ler 10 colunas de Parquet (da memória)", "taxi", "io texto nulos", rapida=True),
    "write_parquet": Consulta("Gravar 10 colunas em Parquet, Snappy (na memória)", "taxi", "io texto nulos", rapida=True),
    "filter": Consulta("`filter` com duas condições", "taxi", "filtro", rapida=True),
    "with_columns": Consulta("`with_columns` com uma expressão aritmética", "taxi", "aritmetica", rapida=True),
    "agg": Consulta("`sum` e `mean` no frame todo", "taxi", "agregacao", rapida=True),
    "group_by_int": Consulta("`group_by` de uma chave `int64`: `len`, `sum`, `mean`", "taxi", "group_by", rapida=True),
    "group_by_min_max": Consulta("`group_by` de uma chave `int64`: `min`, `max`", "taxi", "group_by"),
    "group_by_2_keys": Consulta("`group_by` de duas chaves `int64`: `len`, `sum`", "taxi", "group_by", rapida=True),
    "group_by_str": Consulta("`group_by` de uma chave de texto: `len`, `sum`", "taxi", "group_by texto nulos", rapida=True),
    "group_by_nunique": Consulta("`group_by` de uma chave `int64`: `n_unique` de outra coluna `int64`", "taxi", "group_by"),
    "group_by_quantile": Consulta("`group_by` de uma chave `int64`: `quantile(0.9)` de `float64`", "taxi", "group_by"),
    "group_by_std": Consulta("`group_by` de uma chave `int64`: `std` de `float64`", "taxi", "group_by"),
    "group_by_min_max_str": Consulta("`group_by` de uma chave `int64`: `min`, `max` de texto", "taxi", "group_by texto nulos"),
    "agg_min_max_str": Consulta("`min` e `max` de texto no frame todo", "taxi", "agregacao texto"),
    "join_left": Consulta("`join` à esquerda com 265 zonas", "taxi", "join", rapida=True),
    "join_text": Consulta("`join` à esquerda com 265 zonas, com o nome da zona na saída", "taxi", "join texto"),
    "join_2_keys": Consulta("`join` à esquerda por duas chaves `int64`, com uma linha por par de zonas", "taxi", "join"),
    "cross_join": Consulta("`join` cruzado com uma tabela de 3 linhas", "taxi", "join"),
    "unique": Consulta("`unique` de duas colunas `int64`", "taxi", "unique", rapida=True),
    "value_counts": Consulta("`value_counts` de uma coluna `int64`", "taxi", "unique"),
    "sort": Consulta("`sort` decrescente por uma coluna `float64`", "taxi", "ordenacao", rapida=True),
    "sort_text": Consulta("`sort` por uma coluna de texto (3 colunas)", "taxi", "ordenacao texto", rapida=True),
    "filter_text": Consulta("`filter` por igualdade de texto (3 colunas)", "taxi", "filtro texto"),
    "concat": Consulta("`concat` do frame com ele mesmo", "taxi", "remodelar texto nulos"),
    "str_len": Consulta("`str.len_chars`", "taxi", "str texto nulos"),
    "str_contains": Consulta("`str.contains` (literal) em texto ASCII", "taxi", "str texto"),
    "str_lower_acento": Consulta("`str.to_lowercase` em texto com acentos", "taxi", "str texto", rapida=True),
    "dt_hour": Consulta("`dt.hour`", "taxi", "dt"),
    "dt_truncate": Consulta("`dt.truncate` de uma hora", "taxi", "dt", rapida=True),
    "cum_sum_over": Consulta("`cum_sum().over(...)` por zona", "taxi", "janela", rapida=True),
    "shift_over": Consulta("`shift(1).over(...)` por zona", "taxi", "janela"),
    "nunique_over": Consulta("`n_unique().over(...)` de uma coluna `int64`, por zona", "taxi", "janela"),
    "median_over": Consulta("`median().over(...)` de uma coluna `float64`, por zona", "taxi", "janela"),
    "rank": Consulta("`rank` (`min`) de uma coluna `float64`", "taxi", "janela ordenacao"),
    "rank_over": Consulta("`rank` (`min`) com `over(...)` por zona", "taxi", "janela ordenacao", rapida=True),
    "round": Consulta("`round` com uma casa decimal", "taxi", "aritmetica"),
    "abs": Consulta("`abs` de `float64`", "taxi", "aritmetica"),
    "clip": Consulta("`clip` de `float64`, com os dois limites", "taxi", "aritmetica"),
    "ceil": Consulta("`ceil` de `float64`", "taxi", "aritmetica"),
    "filter_is_in": Consulta("`filter` com `is_in` de 6 valores `int64`", "taxi", "filtro"),
    "agg_min_max_f32": Consulta("`min` e `max` de `float32` no frame todo", "taxi", "agregacao"),
    "top_k": Consulta("`top_k` de 1000 linhas por uma coluna `float64`", "taxi", "ordenacao"),
    "unpivot": Consulta("`unpivot` de 3 colunas `float64`", "taxi", "remodelar", rapida=True),
    "semi_join": Consulta("`join` semi com 6 zonas", "taxi", "join"),
    "semi_join_nulls": Consulta("`join` semi por texto, com `nulls_equal`", "taxi", "join texto nulos"),
    "str_upper": Consulta("`str.to_uppercase` em texto ASCII", "taxi", "str texto"),
    "str_upper_acento": Consulta("`str.to_uppercase` em texto com acentos", "taxi", "str texto"),
    "str_replace_all": Consulta("`str.replace_all` (literal) em texto ASCII", "taxi", "str texto"),
    "str_strip": Consulta("`str.strip_chars` com 2 caracteres", "taxi", "str texto"),
    "str_head_acento": Consulta("`str.head` em texto com acentos", "taxi", "str texto"),
    "dt_second": Consulta("`dt.second`", "taxi", "dt"),
    "dt_ordinal_day": Consulta("`dt.ordinal_day`", "taxi", "dt"),
    "shift": Consulta("`shift(1)` sem `over`", "taxi", "janela"),
    "diff": Consulta("`diff` de `int64` sem `over`", "taxi", "janela"),
    "cum_max": Consulta("`cum_max` sem `over`", "taxi", "janela"),
    "forward_fill": Consulta("`forward_fill` sem `over`", "taxi", "janela nulos", rapida=True),
    "rolling_sum_7": Consulta("`rolling_sum` com janela de 7 linhas", "taxi", "janela"),
    "rolling_sum_100": Consulta("`rolling_sum` com janela de 100 linhas", "taxi", "janela", rapida=True),
    "rolling_max_7": Consulta("`rolling_max` com janela de 7 linhas", "taxi", "janela"),
    "rolling_max_100": Consulta("`rolling_max` com janela de 100 linhas", "taxi", "janela"),
    "sub_2_cols": Consulta("`a - b` entre duas colunas `int64`", "taxi", "duas-colunas"),
    "mod_2_cols": Consulta("`a % b` entre duas colunas `int64`", "taxi", "duas-colunas", rapida=True),
    "floordiv_2_cols": Consulta("`a // b` entre duas colunas `int64`", "taxi", "duas-colunas"),
    "mod_const": Consulta("`a % 7` de uma coluna `int64`", "taxi", "aritmetica"),
    "floordiv_const": Consulta("`a // 7` de uma coluna `int64`", "taxi", "aritmetica"),
    "lt_2_cols": Consulta("`a < b` entre duas colunas `int64`", "taxi", "duas-colunas", rapida=True),
    "lt_2_cols_f64": Consulta("`a < b` entre duas colunas `float64`", "taxi", "duas-colunas"),
    "lt_2_cols_ts": Consulta("`a < b` entre duas colunas de data e hora", "taxi", "duas-colunas"),
    "eq_2_cols_str": Consulta("`a == b` entre duas colunas de texto", "taxi", "duas-colunas texto"),
    "abs_diff_le": Consulta("`abs(a - b) <= 30` entre duas colunas `int64`", "taxi", "duas-colunas"),
    "min_horizontal": Consulta("`min_horizontal` de duas colunas `int64`", "taxi", "duas-colunas"),
    "total_days": Consulta("`(a - b).dt.total_days` entre duas colunas de data e hora", "taxi", "duas-colunas dt"),
}

for _, _, modulo in DADOS.values():
    CONSULTAS |= modulo.consultas(Consulta) if modulo else {}


def escolhe(a):
    """Nomes das consultas pedidas: a união de `--so`, `--conjunto` e `--etiqueta`; sem nenhum deles, todas."""
    daqui = {q: c for q, c in CONSULTAS.items() if a.dados in (None, c.dados)}
    if a.conjunto == "completo" or not (a.so or a.conjunto or a.etiqueta):
        return list(daqui)
    return [q for q, c in daqui.items()
            if q in a.so or (a.conjunto == "rapido" and c.rapida) or set(a.etiqueta) & set(c.etiquetas.split())]


def listar(a):
    for q in escolhe(a):
        c = CONSULTAS[q]
        print(f"{q:22}{c.dados:8}{'rapido' if c.rapida else '':8}{c.etiquetas}")


def motor_polars(trips, zonas, reps, so):
    import polars as pl
    c = pl.col
    bs = pathlib.Path(trips).read_bytes()
    df = pl.read_parquet(io.BytesIO(bs), columns=TRIPS).select(TRIPS).rechunk()
    z = pl.read_parquet(zonas, columns=["PULocationID", "borough"])
    nomes = pl.read_parquet(zonas, columns=["PULocationID", "zone"])
    por_nome = df.select("PULocationID", "total_amount").join(nomes, on="PULocationID").rechunk()

    regioes = df.select("PULocationID").join(pl.read_parquet(zonas, columns=["PULocationID", "regiao"]), on="PULocationID").rechunk()
    tres = pl.DataFrame({"k": [1, 2, 3]})
    pares = df.group_by("PULocationID", "DOLocationID").agg(n=pl.len().cast(pl.Int64)).rechunk()

    minusculas = regioes.select(c("regiao").str.to_lowercase()).rechunk()
    seis = pl.DataFrame({"PULocationID": [132, 138, 161, 162, 230, 237]})
    marcas = pl.DataFrame({"store_and_fwd_flag": ["Y", None]})
    f32 = df.select(x=c("fare_amount").cast(pl.Float32)).rechunk()

    horas = pl.read_parquet(io.BytesIO(bs), columns=["tpep_pickup_datetime", "tpep_dropoff_datetime"]).rechunk()
    origem_destino = df.select("PULocationID", "DOLocationID").join(nomes, on="PULocationID").join(
        nomes.select(DOLocationID="PULocationID", destino="zone"), on="DOLocationID").rechunk()

    def grava():
        pl_out = io.BytesIO()
        df.write_parquet(pl_out, compression="snappy")
        return pl_out

    def soma(nm):
        return lambda d: (d.height, d[nm].sum())

    def conta(nm, v):
        return lambda d: (d.height, (d[nm] == v).sum())

    def conta_k(v):   # só as cem mil primeiras linhas, para o tempo ser o da consulta
        return lambda d: (d.height, (d["k"].head(100000) == v).sum())

    qs = {
        "read_parquet": (lambda: pl.read_parquet(io.BytesIO(bs), columns=TRIPS), soma("total_amount")),
        "write_parquet": (grava, lambda b: (df.height, 0)),
        "filter": (lambda: df.filter((c("trip_distance") > 5.0) & (c("fare_amount") > 0.0)), soma("tip_amount")),
        "with_columns": (lambda: df.with_columns(net=c("total_amount") - c("tip_amount") * 0.5), soma("net")),
        "agg": (lambda: df.select(s=c("total_amount").sum(), m=c("trip_distance").mean()), soma("s")),
        "group_by_int": (lambda: df.group_by("PULocationID").agg(
            n=pl.len(), s=c("total_amount").sum(), m=c("trip_distance").mean()), soma("m")),
        "group_by_min_max": (lambda: df.group_by("PULocationID").agg(
            mn=c("fare_amount").min(), mx=c("fare_amount").max()), soma("mx")),
        "group_by_2_keys": (lambda: df.group_by("PULocationID", "DOLocationID").agg(
            n=pl.len(), s=c("total_amount").sum()), soma("s")),
        "group_by_str": (lambda: df.group_by("store_and_fwd_flag").agg(n=pl.len(), s=c("total_amount").sum()), soma("s")),
        "group_by_nunique": (lambda: df.group_by("PULocationID").agg(k=c("DOLocationID").n_unique()), soma("k")),
        "group_by_quantile": (lambda: df.group_by("PULocationID").agg(q=c("fare_amount").quantile(0.9)), soma("q")),
        "group_by_std": (lambda: df.group_by("PULocationID").agg(d=c("fare_amount").std()), soma("d")),
        "group_by_min_max_str": (lambda: df.group_by("PULocationID").agg(
            mn=c("store_and_fwd_flag").min(), mx=c("store_and_fwd_flag").max()), conta("mx", "Y")),
        "agg_min_max_str": (lambda: por_nome.select(mn=c("zone").min(), mx=c("zone").max()), conta("mx", "Zone 265")),
        "join_left": (lambda: df.join(z, on="PULocationID", how="left"), soma("borough")),
        "join_text": (lambda: df.join(nomes, on="PULocationID", how="left"), soma("total_amount")),
        "join_2_keys": (lambda: df.join(pares, on=["PULocationID", "DOLocationID"], how="left"), soma("n")),
        "cross_join": (lambda: df.join(tres, how="cross"), soma("k")),
        "unique": (lambda: df.select("PULocationID", "DOLocationID").unique(), soma("DOLocationID")),
        "value_counts": (lambda: df["PULocationID"].value_counts(), soma("count")),
        "sort": (lambda: df.sort("total_amount", descending=True), lambda d: (d.height, d["total_amount"].head(1000).sum())),
        "sort_text": (lambda: por_nome.sort("zone"), lambda d: (d.height, d["PULocationID"].head(1000000).sum())),
        "filter_text": (lambda: por_nome.filter(c("zone") == "Zone 132"), soma("total_amount")),
        "concat": (lambda: pl.concat([df, df], rechunk=True), soma("total_amount")),
        "str_len": (lambda: df.select(k=c("store_and_fwd_flag").str.len_chars()), soma("k")),
        "str_contains": (lambda: por_nome.select(k=c("zone").str.contains("13", literal=True).cast(pl.Int64)), soma("k")),
        "str_lower_acento": (lambda: regioes.select(k=c("regiao").str.to_lowercase()), conta("k", "região 132")),
        "dt_hour": (lambda: df.select(h=c("tpep_pickup_datetime").dt.hour().cast(pl.Int64)), soma("h")),
        "dt_truncate": (lambda: df.select(h=c("tpep_pickup_datetime").dt.truncate("1h")),
                        lambda d: (d.height, (d["h"] == datetime.datetime(2023, 1, 18, 18)).sum())),
        "cum_sum_over": (lambda: df.with_columns(c=c("total_amount").cum_sum().over("PULocationID")), soma("c")),
        "shift_over": (lambda: df.with_columns(c=c("total_amount").shift(1).over("PULocationID")), soma("c")),
        "nunique_over": (lambda: df.with_columns(c=c("DOLocationID").n_unique().over("PULocationID").cast(pl.Int64)), soma("c")),
        "median_over": (lambda: df.with_columns(c=c("fare_amount").median().over("PULocationID")), soma("c")),
        "rank": (lambda: df.with_columns(c=c("total_amount").rank("min").cast(pl.Int64)), soma("c")),
        "rank_over": (lambda: df.with_columns(c=c("total_amount").rank("min").over("PULocationID").cast(pl.Int64)), soma("c")),
        "round": (lambda: df.select(k=c("trip_distance").round(1)), soma("k")),
        "abs": (lambda: df.select(k=c("total_amount").abs()), soma("k")),
        "clip": (lambda: df.select(k=c("total_amount").clip(0.0, 100.0)), soma("k")),
        "ceil": (lambda: df.select(k=c("trip_distance").ceil()), soma("k")),
        "filter_is_in": (lambda: df.filter(c("PULocationID").is_in([132, 138, 161, 162, 230, 237])), soma("tip_amount")),
        "agg_min_max_f32": (lambda: f32.select(mn=c("x").min(), mx=c("x").max()),
                            lambda d: (d.height, float(d["mn"][0]) + float(d["mx"][0]))),
        "top_k": (lambda: df.top_k(1000, by="total_amount"), soma("total_amount")),
        "unpivot": (lambda: df.unpivot(["fare_amount", "tip_amount", "total_amount"], index="PULocationID"), soma("value")),
        "semi_join": (lambda: df.join(seis, on="PULocationID", how="semi"), soma("tip_amount")),
        "semi_join_nulls": (lambda: df.join(marcas, on="store_and_fwd_flag", how="semi", nulls_equal=True), soma("tip_amount")),
        "str_upper": (lambda: por_nome.select(k=c("zone").str.to_uppercase()), conta_k("ZONE 132")),
        "str_upper_acento": (lambda: minusculas.select(k=c("regiao").str.to_uppercase()), conta_k("REGIÃO 132")),
        "str_replace_all": (lambda: por_nome.select(k=c("zone").str.replace_all("Zone", "Z", literal=True)), conta_k("Z 132")),
        "str_strip": (lambda: por_nome.select(k=c("zone").str.strip_chars("Z2")), conta_k("one 13")),
        "str_head_acento": (lambda: regioes.select(k=c("regiao").str.head(5)), conta_k("REGIÃ")),
        "dt_second": (lambda: df.select(h=c("tpep_pickup_datetime").dt.second().cast(pl.Int64)), soma("h")),
        "dt_ordinal_day": (lambda: df.select(h=c("tpep_pickup_datetime").dt.ordinal_day().cast(pl.Int64)), soma("h")),
        "shift": (lambda: df.with_columns(c=c("total_amount").shift(1)), soma("c")),
        "diff": (lambda: df.with_columns(c=c("PULocationID").diff()), soma("c")),
        "cum_max": (lambda: df.with_columns(c=c("total_amount").cum_max()), soma("c")),
        "forward_fill": (lambda: df.with_columns(c=c("passenger_count").forward_fill()), soma("c")),
        "rolling_sum_7": (lambda: df.with_columns(c=c("total_amount").rolling_sum(7)), soma("c")),
        "rolling_sum_100": (lambda: df.with_columns(c=c("total_amount").rolling_sum(100)), soma("c")),
        "rolling_max_7": (lambda: df.with_columns(c=c("total_amount").rolling_max(7)), soma("c")),
        "rolling_max_100": (lambda: df.with_columns(c=c("total_amount").rolling_max(100)), soma("c")),
        "sub_2_cols": (lambda: df.select(k=c("PULocationID") - c("DOLocationID")), soma("k")),
        "mod_2_cols": (lambda: df.select(k=c("PULocationID") % c("DOLocationID")), soma("k")),
        "floordiv_2_cols": (lambda: df.select(k=c("PULocationID") // c("DOLocationID")), soma("k")),
        "mod_const": (lambda: df.select(k=c("PULocationID") % 7), soma("k")),
        "floordiv_const": (lambda: df.select(k=c("PULocationID") // 7), soma("k")),
        "lt_2_cols": (lambda: df.select(k=c("PULocationID") < c("DOLocationID")), soma("k")),
        "lt_2_cols_f64": (lambda: df.select(k=c("tip_amount") < c("trip_distance")), soma("k")),
        "lt_2_cols_ts": (lambda: horas.select(k=c("tpep_pickup_datetime") < c("tpep_dropoff_datetime")), soma("k")),
        "eq_2_cols_str": (lambda: origem_destino.select(k=c("zone") == c("destino")), soma("k")),
        "abs_diff_le": (lambda: df.select(k=(c("PULocationID") - c("DOLocationID")).abs() <= 30), soma("k")),
        "min_horizontal": (lambda: df.select(k=pl.min_horizontal("PULocationID", "DOLocationID")), soma("k")),
        "total_days": (lambda: horas.select(k=(c("tpep_dropoff_datetime") - c("tpep_pickup_datetime")).dt.total_days()), soma("k")),
    }
    mede(((nome, f, resumo) for nome, (f, resumo) in qs.items()), reps, so)


def mede(consultas, reps, so):
    for nome, f, resumo in consultas:
        if so and nome not in so:
            continue
        if os.environ.get("API_BENCH_MEM"):
            bench_mem.faz(nome, f, resumo)
            continue
        melhor, total = math.inf, 0.0
        for k in range(reps):
            if k and total > 4:
                break
            a = time.perf_counter()
            r = resumo(f())   # o resumo entra no tempo, como no Tabulean
            t = time.perf_counter() - a
            melhor, total = min(melhor, t), total + t
        print(f"{nome};{melhor * 1e3};{r[0]};{r[1]}", flush=True)


def roda(cmd, env):
    p = subprocess.run(cmd, env={**os.environ, **env}, capture_output=True, text=True, encoding="utf8")
    if p.returncode:
        sys.exit(f"FALHOU: {cmd[0]}\n{p.stdout}\n{p.stderr}")
    linhas = [li.split(";") for li in p.stdout.splitlines() if li.count(";") == 3]
    return {q: (float(ms), int(n), float(s)) for q, ms, n, s in linhas}


def num(ms):
    return f"{ms:.0f}" if ms >= 10 else f"{ms:.1f}"


def linha(q, res, ths):
    cel = []
    for t in ths:
        a, b = res["tabulean", t][q][0], res["polars", t][q][0]
        cel += [num(a), num(b), f"{a / b:.1f}×"]
    return f"| {CONSULTAS[q].descricao} | " + " | ".join(cel) + " |"


def cabecalho(ths):
    cab = [f"Tabulean, {t} thread{'s' * (t > 1)} | polars, {t} thread{'s' * (t > 1)} | razão" for t in ths]
    return "| Operação | " + " | ".join(cab) + " |\n|---|" + "---:|" * (3 * len(ths))


def poe_antes(tabela, antiga, versao, ths):
    """Acrescenta a coluna com os tempos do Tabulean da tabela que está no texto `antiga`."""
    velhas = {c[1].strip(): c for c in (li.split("|") for li in antiga.split("\n") if li.startswith("| "))}
    cab, sep, *linhas = tabela.split("\n")
    saida = [f"{cab} Tabulean na {versao} ({' e '.join(map(str, ths))}) |", sep + "---:|"]
    for li in linhas:
        c = velhas.get(li.split("|")[1].strip())
        # a tabela antiga tem as mesmas threads, três colunas para cada
        saida.append(f"{li} {' e '.join(c[2 + 3 * k].strip() for k in range(len(ths))) if c else '-'} |")
    return "\n".join(saida)


def troca_linhas(a, res, data):
    """Troca (ou acrescenta) na tabela de `--saida` só as linhas medidas agora."""
    arq = pathlib.Path(a.saida)
    texto = arq.read_text(encoding="utf8")
    marca = f"<!-- tabela {a.dados} {a.tamanho} -->\n"
    if a.dados != "taxi" and marca not in texto:
        sys.exit(f"{arq}: falta {marca}")
    inicio = 0 if a.dados == "taxi" else texto.index(marca)
    cab, sep = cabecalho(a.threads).split("\n")
    # a última coluna, com os tempos de uma versão antiga, pode existir ou não
    m = re.search(re.escape(cab) + r"( [^|\n]+ \|)?\n" + re.escape(sep) + r"(?:---:\|)?\n", texto[inicio:])
    if not m:
        sys.exit(f"{arq}: a tabela não tem as mesmas colunas (threads {a.threads})")
    antes, cab, resto = texto[:inicio + m.start()], m[0].rstrip("\n"), texto[inicio + m.end():]
    velhas, depois = resto.split("\n\n", 1)
    linhas = {li.split(" | ")[0].removeprefix("| "): li for li in velhas.split("\n")}
    for q in a.so:
        d = CONSULTAS[q].descricao
        extra = "" if not m[1] else f" {linhas[d].split('|')[-2].strip() if d in linhas else '-'} |"
        linhas[d] = linha(q, res, a.threads) + extra
    ordem = [linhas[c.descricao] for c in CONSULTAS.values() if c.descricao in linhas]
    # a data de cada nova medição fica logo antes da tabela
    nota = f"Medidas de novo em {data}: {'; '.join(CONSULTAS[q].descricao for q in a.so)}.\n\n"
    antes = antes.replace(nota, "") + nota
    arq.write_text(antes + cab + "\n" + "\n".join(ordem) + "\n\n" + depois, encoding="utf8", newline="\n")


def troca_tabela(a, tabela, data):
    """Troca a tabela inteira de um conjunto de dados, entre as marcas, e a linha que diz onde e quando foi medida."""
    arq = pathlib.Path(a.saida)
    texto = arq.read_text(encoding="utf8")
    marca = f"<!-- tabela {a.dados} {a.tamanho} -->\n"
    if marca not in texto:
        sys.exit(f"{arq}: falta {marca}")
    antes, resto = texto.split(marca, 1)
    depois = resto[resto.index("<!-- fim -->"):]
    nota = f" {a.nota}" if a.nota else ""
    cabeca = f"**{data}**, {{so}}, {{cpus}} processadores lógicos, Lean {{toolchain}}, polars {{polars}}.".format(**maquina())
    arq.write_text(f"{antes}{marca}{cabeca}{nota}\n\n{tabela}\n\n{depois}", encoding="utf8", newline="\n")


def tabela_vazia(a):
    marca = f"<!-- tabela {a.dados} {a.tamanho} -->\n"
    return a.dados != "taxi" and f"{marca}<!-- fim -->" in pathlib.Path(a.saida).read_text(encoding="utf8")


def maquina():
    import polars as pl
    return {"so": f"{platform.system()} {platform.release()}", "cpus": os.cpu_count(), "polars": pl.__version__,
            "toolchain": (RAIZ / "lean-toolchain").read_text().strip().split(":")[-1]}


def argumentos(a, tmp):
    """Os argumentos de `api-bench` e os do motor polars, sem as repetições."""
    if a.dados != "taxi":
        return [a.dados, a.onde, a.tamanho], [a.onde, a.tamanho]
    import numpy as np
    import polars as pl
    zonas = str(pathlib.Path(tmp) / "zones.parquet")
    ids = np.arange(1, 266, dtype=np.int64)
    pl.DataFrame({"PULocationID": ids, "borough": ids % 7, "zone": [f"Zone {i:03}" for i in ids],
                  "regiao": [f"REGIÃO {i:03}" for i in ids]}).write_parquet(zonas)
    f32 = str(pathlib.Path(tmp) / "f32.parquet")
    pl.read_parquet(a.onde, columns=["fare_amount"]).select(x=pl.col("fare_amount").cast(pl.Float32)).write_parquet(f32)
    return [a.onde, zonas, f32], [a.onde, zonas]


def confere(a):
    """Compara linha a linha, sem medir, o resultado do Tabulean com o do polars."""
    import polars as pl
    from polars.testing import assert_frame_equal
    modulo, so = DADOS[a.dados][2], escolhe(a)
    with tempfile.TemporaryDirectory() as tmp:
        for nome, f, _ in modulo.polars(a.onde, a.tamanho, so):
            if nome not in so:
                continue
            certo, ks, bytes_polars = f(), modulo.chaves(nome), None
            if isinstance(certo, io.BytesIO):   # gravação: vale o que se lê de volta
                bytes_polars = certo.tell()
                certo.seek(0)
                certo = pl.read_parquet(certo)
            for t in a.threads:
                roda([str(EXE), a.dados, a.onde, a.tamanho], {"LEAN_NUM_THREADS": str(t), "API_BENCH_SO": nome, "API_BENCH_GRAVA": tmp})
                arq = pathlib.Path(tmp) / f"{nome}.parquet"
                nosso = pl.read_parquet(arq, memory_map=False)
                tamanhos = f"; {arq.stat().st_size} bytes, polars {bytes_polars}" if bytes_polars else ""
                arq.unlink()
                if nosso.columns != certo.columns:
                    sys.exit(f"DIFERE: {nome}: colunas {nosso.columns} != polars {certo.columns}")
                # contagens são `int64` aqui e `UInt32` no polars
                certo = certo.with_columns(pl.col(pl.UInt32).cast(pl.Int64))
                assert_frame_equal(nosso.sort(ks) if ks else nosso, certo.sort(ks) if ks else certo,
                                   rel_tol=1e-9, abs_tol=1e-9)
                print(f"{nome}, {t} thread(s): {certo.height} linhas iguais{tamanhos}", flush=True)


def mb(x):
    return f"{x / 1e6:.0f}"


def razao(x, y):
    """Com menos de `RUIDO` dos dois lados, a razão não diz nada."""
    if max(x, y) < RUIDO:
        return "-"
    return f"{x / y:.1f}×" if y >= 1e6 else f">{x / 1e6:.0f}×"   # menos de 1 MB conta como 1 MB


RUIDO = 10e6   # bytes


def linha_memoria(q, res, ths, tabela):
    """`tabela` é "pico" ou "fim" (o que sobra com o resultado vivo): o total e, entre parênteses, o que passa do de antes."""
    cel = []
    for t in ths:
        x, y = res["tabulean", t, q], res["polars", t, q]
        (xt, xd), (yt, yd) = [(m.pico if tabela == "pico" else m.depois, m.antes) for m in (x, y)]
        cel += [f"{mb(xt)} (+{mb(max(0, xt - xd))})", f"{mb(yt)} (+{mb(max(0, yt - yd))})",
                f"{razao(xt, yt)} ({razao(xt - xd, yt - yd)})"]
    return f"| {CONSULTAS[q].descricao} | " + " | ".join(cel) + " |"


def e_leitura(q):
    return q == "read_parquet" or q.startswith("pq_le_")


def run_memoria(a):
    """Mede a memória: um processo por consulta, motor e número de threads."""
    consultas, medidas = escolhe(a), {}
    with tempfile.TemporaryDirectory() as tmp:
        nossos, do_polars = argumentos(a, tmp)
        for rodada in range(a.rodadas):
            for q in consultas:
                for t in a.threads:
                    for motor, cmd, env in comandos(a, nossos, do_polars, q, t):
                        nome, m = bench_mem.mede(cmd, env, devolve=a.alocador == "devolve")
                        if nome != q:
                            sys.exit(f"FALHOU: pedi {q}, e veio {nome}")
                        medidas.setdefault((motor, t, q), []).append(m)
                        print(f"rodada {rodada + 1}: {q}, {motor}, {t} thread(s): antes {mb(m.antes)} MB, pico "
                              f"+{mb(m.pico - m.antes)}{'' if m.exato else ' (amostragem)'}, fim {m.depois / 1e6 - m.antes / 1e6:+.0f}",
                              file=sys.stderr, flush=True)
    res = {}
    for (motor, t, q), ms in medidas.items():
        certo = medidas["polars", a.threads[0], q][0]
        for m in ms:
            if a.dados != "calibra" and (m.linhas != certo.linhas or not math.isclose(m.soma, certo.soma, rel_tol=1e-9, abs_tol=1e-6)):
                sys.exit(f"DIFERE: {q}, {motor} com {t} threads: {(m.linhas, m.soma)} != polars {(certo.linhas, certo.soma)}")
        res[motor, t, q] = sorted(ms, key=lambda m: m.pico - m.antes)[(len(ms) - 1) // 2]
        extras = [m.pico - m.antes for m in ms]
        if max(extras) - min(extras) > max(RUIDO, 0.1 * statistics.median(extras)):
            print(f"variou: {q}, {motor}, {t} thread(s): +{', +'.join(map(mb, extras))} MB", file=sys.stderr)
    if a.json:
        linhas = [{"consulta": q, "motor": motor, "threads": t, **m._asdict()} for (motor, t, q), ms in medidas.items() for m in ms]
        pathlib.Path(a.json).write_text(json.dumps(linhas, indent=0), encoding="utf8")
    grupos = {"pico": consultas, "fim": [q for q in consultas if e_leitura(q) or a.dados == "calibra"]}
    data = datetime.date.today().strftime("%d/%m/%Y")
    if a.saida:
        return troca_memoria(a, {k: {CONSULTAS[q].descricao: linha_memoria(q, res, a.threads, k) for q in qs} for k, qs in grupos.items()}, data)
    antiga = pathlib.Path(a.antes).read_text(encoding="utf8").split(marca_memoria(a), 1)[-1].split("<!-- fim -->")[0] if a.antes else None
    for k, qs in grupos.items():
        if qs:
            tabela = "\n".join([cabecalho(a.threads)] + [linha_memoria(q, res, a.threads, k) for q in qs])
            if antiga is not None:
                # a página tem as duas tabelas: a do fim vem depois de `FIM_DA_LEITURA`
                parte = antiga.split(FIM_DA_LEITURA)[min(k == "fim", antiga.count(FIM_DA_LEITURA))]
                tabela = poe_antes(tabela, parte, a.versao, a.threads)
            print(("" if k == "pico" else f"\n{FIM_DA_LEITURA}\n\n") + tabela)


FIM_DA_LEITURA = "Com o resultado pronto, em MB:"


def marca_memoria(a):
    return f"<!-- memoria {a.dados} {a.tamanho} -->\n"


def troca_memoria(a, novas, data):
    """Troca na página as linhas medidas agora; as outras do mesmo conjunto de dados ficam."""
    arq, marca = pathlib.Path(a.saida), marca_memoria(a)
    texto = arq.read_text(encoding="utf8")
    if marca not in texto:
        sys.exit(f"{arq}: falta {marca}")
    antes, resto = texto.split(marca, 1)
    velho, depois = resto.split("<!-- fim -->", 1)
    cab = cabecalho(a.threads)
    if velho.strip() and cab not in velho:
        sys.exit(f"{arq}: a tabela não tem as mesmas colunas (threads {a.threads})")
    partes = (velho.split(FIM_DA_LEITURA) + [""])[:2]
    todas = [c.descricao for c in CONSULTAS.values() if c.dados == a.dados]
    tabelas, parcial = [], False
    for parte, linhas in zip(partes, novas.values()):
        velhas = {li.split(" | ")[0].removeprefix("| "): li for li in parte.split("\n") if li.startswith("| ") and li not in cab}
        parcial = parcial or bool(velhas.keys() - linhas.keys())
        juntas = velhas | linhas
        tabelas.append("\n".join([cab] + [juntas[d] for d in todas if d in juntas]) if juntas else "")
    cabeca = "**{data}**, {so}, {cpus} processadores lógicos, Lean {toolchain}, polars {polars}; mediana de {n}.".format(
        data=data, n="1 execução" if a.rodadas == 1 else f"{a.rodadas} execuções", **maquina()) + (f" {a.nota}" if a.nota else "")
    if parcial:   # a linha de antes continua valendo para as outras
        cabeca = velho.strip().split("\n\n")[0] + f"\n\nMedidas de novo em {data}: {'; '.join(novas['pico'])}."
    fim = f"\n\n{FIM_DA_LEITURA}\n\n{tabelas[1]}" if tabelas[1] else ""
    arq.write_text(f"{antes}{marca}{cabeca}\n\n{tabelas[0]}{fim}\n\n<!-- fim -->{depois}", encoding="utf8", newline="\n")


def comandos(a, nossos, do_polars, so, t):
    """(motor, comando, ambiente) de cada lado, para as consultas `so` (separadas por vírgula; vazio é todas)."""
    return [("tabulean", [str(EXE), *nossos, str(a.reps)], {"LEAN_NUM_THREADS": str(t), **({"API_BENCH_SO": so} if so else {})}),
            ("polars", [sys.executable, "-I", __file__, "polars", a.dados, *do_polars, str(a.reps), so], {"POLARS_MAX_THREADS": str(t)})]


def run(a):
    import polars as pl
    consultas = escolhe(a)
    todas = [q for q, c in CONSULTAS.items() if c.dados == a.dados]
    a.so = [] if consultas == todas else consultas
    res, medidas = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        nossos, do_polars = argumentos(a, tmp)
        so = ",".join(a.so)
        for rodada in range(a.rodadas):
            for t in a.threads:
                for motor, cmd, env in comandos(a, nossos, do_polars, so, t):
                    for q, v in roda(cmd, env).items():
                        medidas.setdefault((motor, t), {}).setdefault(q, []).append(v)
                    print(f"rodada {rodada + 1}: {motor}, {t} thread(s): ok", file=sys.stderr)
    n0s = {q: medidas["polars", a.threads[0]][q][0][1:] for q in consultas}
    for (motor, t), r in medidas.items():
        for q in consultas:
            n0, s0 = n0s[q]
            for _, n, s in r[q]:
                if n != n0 or not math.isclose(s, s0, rel_tol=1e-9, abs_tol=1e-6):
                    sys.exit(f"DIFERE: {q}, {motor} com {t} threads: {(n, s)} != polars {(n0, s0)}")
            ms = [v[0] for v in r[q]]
            if max(ms) > 1.3 * min(ms):
                print(f"variou: {q}, {motor}, {t} thread(s): {', '.join(num(x) for x in ms)} ms", file=sys.stderr)
            res.setdefault((motor, t), {})[q] = min(r[q])
    data = datetime.date.today().strftime("%d/%m/%Y")
    if a.so:
        tabela = "\n".join([cabecalho(a.threads)] + [linha(q, res, a.threads) for q in a.so])
        if a.saida and tabela_vazia(a):
            troca_tabela(a, tabela, data)
        elif a.saida:
            troca_linhas(a, res, data)
        else:
            if a.antes:
                tabela = poe_antes(tabela, pathlib.Path(a.antes).read_text(encoding="utf8"), a.versao, a.threads)
            print(tabela)
        return
    tabela = "\n".join([cabecalho(a.threads)] + [linha(q, res, a.threads) for q in todas])
    if a.antes:
        tabela = poe_antes(tabela, pathlib.Path(a.antes).read_text(encoding="utf8"), a.versao, a.threads)
    if a.dados != "taxi":
        if a.saida:
            troca_tabela(a, tabela, data)
        else:
            print(tabela)
        return
    linhas = pl.scan_parquet(a.onde).select(pl.len()).collect().item()
    texto = MODELO.format(
        data=data, linhas=f"{linhas:,}".replace(",", "."),
        **maquina(), nota=a.nota + "\n\n" if a.nota else "", reps=a.reps * a.rodadas,
        tabela=tabela)
    if a.saida:
        pathlib.Path(a.saida).write_text(texto, encoding="utf8", newline="\n")
    else:
        print(texto)


MODELO = """# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

{nota}**{data}**, {so}, {cpus} processadores lógicos, Lean {toolchain}, polars {polars}. Dados: um mês de viagens de táxi da NYC TLC ({linhas} linhas, 10 colunas).

Tempos em milissegundos, o melhor de até {reps} execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

{tabela}

## Como foi medido

- Só a API pública dos dois lados, no modo imediato (sem plano lazy). Cada tempo inclui somar uma coluna do resultado, para forçar o cálculo.
- O Tabulean limita as threads com `LEAN_NUM_THREADS` e o polars com `POLARS_MAX_THREADS`. Cada combinação roda num processo próprio.
- Todos os resultados conferem com os do polars: número de linhas e soma de uma coluna, com tolerância relativa de 1e-9. É uma conferência leve; a igualdade linha a linha está nos testes da API.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta.

## Como medir

Cada consulta tem um conjunto de dados e etiquetas: `io`, `filtro`, `aritmetica`, `agregacao`, `group_by`, `join`, `unique`, `ordenacao`, `remodelar`, `str`, `dt`, `janela`, `texto`, `duas-colunas` e `nulos`. `python -I scripts/bench.py listar` mostra todas.

A cada PR que mexe em desempenho, basta o conjunto rápido, com ao menos uma consulta de cada família, mais as etiquetas que o PR toca:

```bash
lake build api-bench
python -I scripts/bench.py run taxi_2023_01_snappy.parquet --conjunto rapido --etiqueta str --antes docs/desempenho.md --versao main
```

O conjunto rápido leva cerca de 25 segundos, com 1 e com 16 threads, e o completo, cerca de 45 segundos. O resultado sai na tela; a última coluna traz os tempos desta página. Para comparar de verdade, meça as duas versões no mesmo dia, com o computador livre.

- `--saida docs/desempenho.md` troca na tabela só as linhas medidas.
- `--so rank rank_over` mede só essas consultas. `--so`, `--conjunto` e `--etiqueta` se somam.
- `--conjunto completo`, ou nenhuma dessas opções, mede tudo e, com `--saida`, reescreve esta página inteira, inclusive os textos. É para antes de uma versão.
- `--rodadas 3` mede três vezes, fica com o melhor tempo e avisa o que variou.
- `--dados h2o` mede as consultas do H2O db-benchmark: a tabela e os comandos estão em [desempenho-h2o.md](desempenho-h2o.md).
- `--dados parquet` mede a leitura e a gravação de arquivos sintéticos: veja [desempenho-parquet.md](desempenho-parquet.md).
- `--dados tpch` mede 20 das 22 consultas do TPC-H: veja [desempenho-tpch.md](desempenho-tpch.md).
- `--memoria` mede a memória em vez do tempo, com as mesmas opções: veja [desempenho-memoria.md](desempenho-memoria.md).
"""

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")   # no Windows, a saída para um arquivo não seria UTF-8
    if sys.argv[1:2] == ["polars"]:
        _, _, dados, onde, outro, reps, so = sys.argv
        so = [q for q in so.split(",") if q]
        if dados == "taxi":
            motor_polars(onde, outro, int(reps), so)
        else:
            todas = [q for q, c in CONSULTAS.items() if c.dados == dados]
            mede(DADOS[dados][2].polars(onde, outro, so or todas), int(reps), so)
    else:
        p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
        p.add_argument("cmd", choices=["run", "confere", "listar"])
        p.add_argument("onde", nargs="?", help="VIAGENS.parquet ou a pasta dos dados")
        p.add_argument("--dados", choices=list(DADOS))
        p.add_argument("--tamanho", help="padrão: o primeiro de cada conjunto em DADOS")
        p.add_argument("--saida")
        p.add_argument("--reps", type=int, default=5)
        p.add_argument("--rodadas", type=int, default=1)
        p.add_argument("--so", nargs="+", choices=list(CONSULTAS), default=[], metavar="CONSULTA")
        p.add_argument("--conjunto", choices=["rapido", "completo"])
        p.add_argument("--etiqueta", nargs="+", choices=list(ETIQUETAS), default=[], metavar="ETIQUETA")
        p.add_argument("--threads", type=int, nargs="+", default=[1, 16])
        p.add_argument("--memoria", action="store_true", help="mede a memória em vez do tempo")
        p.add_argument("--alocador", choices=["devolve", "padrao"], default="devolve",
                       help="com --memoria: devolve a memória solta na hora (padrão) ou fica como de fábrica")
        p.add_argument("--json", metavar="ARQUIVO", help="com --memoria, grava também cada medição")
        p.add_argument("--nota", default="")
        p.add_argument("--antes", metavar="ANTIGA.md")
        p.add_argument("--versao", default="versão anterior")
        a = p.parse_args()
        if a.cmd == "listar":
            listar(a)
        else:
            a.dados = a.dados or "taxi"
            a.tamanho = a.tamanho or DADOS[a.dados][1][0]
            if a.dados == "calibra":
                a.onde = a.onde or "-"
            if a.json and not a.memoria:
                p.error("--json: só com --memoria")
            if not a.onde or a.tamanho not in DADOS[a.dados][1]:
                p.error("falta o arquivo de viagens ou a pasta dos dados, ou o tamanho não existe")
            if a.cmd == "confere" and a.dados in ("taxi", "calibra"):
                p.error("confere: não há para este conjunto de dados")
            if a.dados == "calibra" and not a.memoria:
                p.error("--dados calibra: só com --memoria")
            (confere if a.cmd == "confere" else run_memoria if a.memoria else run)(a)
