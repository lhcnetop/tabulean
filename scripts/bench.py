"""Compara os tempos da API do Tabulean com os do polars e grava a tabela em Markdown.

  lake build api-bench
  python -I scripts/bench.py run VIAGENS.parquet [--saida docs/desempenho.md] [--reps 5] [--threads 1 16]
                                 [--rodadas 2] [--nota "texto sobre a medição"] [--antes ANTIGA.md --versao v0.1]
  python -I scripts/bench.py run VIAGENS.parquet --conjunto rapido --etiqueta str [--antes docs/desempenho.md --versao main]
  python -I scripts/bench.py run VIAGENS.parquet --so rank rank_over --saida docs/desempenho.md
  python -I scripts/bench.py listar [--conjunto rapido] [--etiqueta str]

Cada consulta de `CONSULTAS` tem um conjunto de dados e etiquetas. `--conjunto rapido` escolhe ao menos uma
consulta de cada família, `--etiqueta`, as que têm alguma dessas etiquetas, e `--so`, as desses nomes; juntas, as
opções se somam. Sem nenhuma, ou com `--conjunto completo`, mede todas e escreve o documento inteiro. Com uma parte
das consultas, mostra a tabela delas ou, com `--saida`, troca só as linhas delas na tabela que já existe. Com `--rodadas`, repete tudo, fica com o melhor tempo e avisa quais linhas variaram.
Com `--antes`, a última coluna traz os tempos do Tabulean de uma tabela gravada antes, com o nome em `--versao`.

VIAGENS.parquet: um mês de "Yellow Taxi Trip Records" da NYC TLC com os códigos em int64, como o de
janeiro de 2023. Cada combinação de motor e número de threads roda num processo próprio. O script
para com erro se um resultado do Tabulean diferir do polars (linhas e soma de uma coluna).
"""
import argparse
import datetime
import io
import math
import os
import pathlib
import platform
import re
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

TRIPS = ["VendorID", "tpep_pickup_datetime", "passenger_count", "trip_distance", "store_and_fwd_flag", "PULocationID",
         "DOLocationID", "fare_amount", "tip_amount", "total_amount"]


class Consulta(NamedTuple):
    descricao: str          # o que faz, como aparece na tabela
    dados: str              # conjunto de dados, em DADOS
    etiquetas: str          # separadas por espaço; a primeira é a família
    rapida: bool = False    # entra no conjunto rápido


DADOS = {"taxi": "um mês de viagens de táxi da NYC TLC"}

ETIQUETAS = {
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
    "lt_2_cols": Consulta("`a < b` entre duas colunas `int64`", "taxi", "duas-colunas", rapida=True),
    "lt_2_cols_f64": Consulta("`a < b` entre duas colunas `float64`", "taxi", "duas-colunas"),
    "lt_2_cols_ts": Consulta("`a < b` entre duas colunas de data e hora", "taxi", "duas-colunas"),
    "eq_2_cols_str": Consulta("`a == b` entre duas colunas de texto", "taxi", "duas-colunas texto"),
    "abs_diff_le": Consulta("`abs(a - b) <= 30` entre duas colunas `int64`", "taxi", "duas-colunas"),
    "min_horizontal": Consulta("`min_horizontal` de duas colunas `int64`", "taxi", "duas-colunas"),
    "total_days": Consulta("`(a - b).dt.total_days` entre duas colunas de data e hora", "taxi", "duas-colunas dt"),
}


def escolhe(a):
    """Nomes das consultas pedidas: a união de `--so`, `--conjunto` e `--etiqueta`; sem nenhum deles, todas."""
    if a.conjunto == "completo" or not (a.so or a.conjunto or a.etiqueta):
        return list(CONSULTAS)
    return [q for q, c in CONSULTAS.items()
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
        "lt_2_cols": (lambda: df.select(k=c("PULocationID") < c("DOLocationID")), soma("k")),
        "lt_2_cols_f64": (lambda: df.select(k=c("tip_amount") < c("trip_distance")), soma("k")),
        "lt_2_cols_ts": (lambda: horas.select(k=c("tpep_pickup_datetime") < c("tpep_dropoff_datetime")), soma("k")),
        "eq_2_cols_str": (lambda: origem_destino.select(k=c("zone") == c("destino")), soma("k")),
        "abs_diff_le": (lambda: df.select(k=(c("PULocationID") - c("DOLocationID")).abs() <= 30), soma("k")),
        "min_horizontal": (lambda: df.select(k=pl.min_horizontal("PULocationID", "DOLocationID")), soma("k")),
        "total_days": (lambda: horas.select(k=(c("tpep_dropoff_datetime") - c("tpep_pickup_datetime")).dt.total_days()), soma("k")),
    }
    for nome, (f, resumo) in qs.items():
        if so and nome not in so:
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
    cab, sep = cabecalho(a.threads).split("\n")
    # a última coluna, com os tempos de uma versão antiga, pode existir ou não
    m = re.search(re.escape(cab) + r"( [^|\n]+ \|)?\n" + re.escape(sep) + r"(?:---:\|)?\n", texto)
    if not m:
        sys.exit(f"{arq}: a tabela não tem as mesmas colunas (threads {a.threads})")
    antes, cab, resto = texto[:m.start()], m[0].rstrip("\n"), texto[m.end():]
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


def run(a):
    consultas = escolhe(a)
    a.so = [] if consultas == list(CONSULTAS) else consultas
    import numpy as np
    import polars as pl
    raiz = pathlib.Path(__file__).resolve().parent.parent
    exe = raiz / ".lake/build/bin" / ("api-bench.exe" if os.name == "nt" else "api-bench")
    res, medidas = {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        zonas = str(pathlib.Path(tmp) / "zones.parquet")
        ids = np.arange(1, 266, dtype=np.int64)
        pl.DataFrame({"PULocationID": ids, "borough": ids % 7, "zone": [f"Zone {i:03}" for i in ids],
                      "regiao": [f"REGIÃO {i:03}" for i in ids]}).write_parquet(zonas)
        f32 = str(pathlib.Path(tmp) / "f32.parquet")
        pl.read_parquet(a.trips, columns=["fare_amount"]).select(x=pl.col("fare_amount").cast(pl.Float32)).write_parquet(f32)
        so = ",".join(a.so)
        for rodada in range(a.rodadas):
            for t in a.threads:
                for motor, cmd, env in [
                    ("tabulean", [str(exe), a.trips, zonas, f32, str(a.reps)],
                     {"LEAN_NUM_THREADS": str(t), **({"API_BENCH_SO": so} if so else {})}),
                    ("polars", [sys.executable, "-I", __file__, "polars", a.trips, zonas, str(a.reps), so],
                     {"POLARS_MAX_THREADS": str(t)})]:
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
        if a.saida:
            troca_linhas(a, res, data)
        else:
            tabela = "\n".join([cabecalho(a.threads)] + [linha(q, res, a.threads) for q in a.so])
            if a.antes:
                tabela = poe_antes(tabela, pathlib.Path(a.antes).read_text(encoding="utf8"), a.versao, a.threads)
            print(tabela)
        return
    tabela = "\n".join([cabecalho(a.threads)] + [linha(q, res, a.threads) for q in CONSULTAS])
    if a.antes:
        tabela = poe_antes(tabela, pathlib.Path(a.antes).read_text(encoding="utf8"), a.versao, a.threads)
    linhas = pl.scan_parquet(a.trips).select(pl.len()).collect().item()
    texto = MODELO.format(
        data=data, linhas=f"{linhas:,}".replace(",", "."),
        so=f"{platform.system()} {platform.release()}", cpus=os.cpu_count(), polars=pl.__version__,
        toolchain=(raiz / "lean-toolchain").read_text().strip().split(":")[-1],
        nota=a.nota + "\n\n" if a.nota else "", reps=a.reps * a.rodadas,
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

Cada consulta tem um conjunto de dados (por enquanto, só o de táxi) e etiquetas: `io`, `filtro`, `aritmetica`, `agregacao`, `group_by`, `join`, `unique`, `ordenacao`, `remodelar`, `str`, `dt`, `janela`, `texto` e `nulos`. `python -I scripts/bench.py listar` mostra todas.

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
"""

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")   # no Windows, a saída para um arquivo não seria UTF-8
    if sys.argv[1:2] == ["polars"]:
        motor_polars(sys.argv[2], sys.argv[3], int(sys.argv[4]), [q for q in sys.argv[5].split(",") if q])
    else:
        p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
        p.add_argument("cmd", choices=["run", "listar"])
        p.add_argument("trips", nargs="?")
        p.add_argument("--saida")
        p.add_argument("--reps", type=int, default=5)
        p.add_argument("--rodadas", type=int, default=1)
        p.add_argument("--so", nargs="+", choices=list(CONSULTAS), default=[], metavar="CONSULTA")
        p.add_argument("--conjunto", choices=["rapido", "completo"])
        p.add_argument("--etiqueta", nargs="+", choices=list(ETIQUETAS), default=[], metavar="ETIQUETA")
        p.add_argument("--threads", type=int, nargs="+", default=[1, 16])
        p.add_argument("--nota", default="")
        p.add_argument("--antes", metavar="ANTIGA.md")
        p.add_argument("--versao", default="versão anterior")
        a = p.parse_args()
        if a.cmd == "run" and not a.trips:
            p.error("falta o arquivo VIAGENS.parquet")
        (run if a.cmd == "run" else listar)(a)
