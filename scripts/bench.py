"""Compara os tempos da API do Tabulean com os do polars e grava a tabela em Markdown.

  lake build api-bench
  python -I scripts/bench.py run VIAGENS.parquet [--saida docs/desempenho.md] [--reps 5] [--threads 1 16]
                                 [--rodadas 2] [--nota "texto sobre a medição"] [--antes ANTIGA.md --versao v0.1]
  python -I scripts/bench.py run VIAGENS.parquet --so rank rank_over --saida docs/desempenho.md

Com `--so`, mede só essas consultas (nomes em `CONSULTAS`) e troca só as linhas delas na tabela que já
existe em `--saida`. Com `--rodadas`, repete tudo, fica com o melhor tempo e avisa quais linhas variaram.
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

TRIPS = ["VendorID", "tpep_pickup_datetime", "passenger_count", "trip_distance", "store_and_fwd_flag", "PULocationID",
         "DOLocationID", "fare_amount", "tip_amount", "total_amount"]

# consulta -> o que faz, como aparece na tabela
CONSULTAS = {
    "read_parquet": "Ler 10 colunas de Parquet (da memória)",
    "write_parquet": "Gravar 10 colunas em Parquet, Snappy (na memória)",
    "filter": "`filter` com duas condições",
    "with_columns": "`with_columns` com uma expressão aritmética",
    "agg": "`sum` e `mean` no frame todo",
    "group_by_int": "`group_by` de uma chave `int64`: `len`, `sum`, `mean`",
    "group_by_min_max": "`group_by` de uma chave `int64`: `min`, `max`",
    "group_by_2_keys": "`group_by` de duas chaves `int64`: `len`, `sum`",
    "group_by_str": "`group_by` de uma chave de texto: `len`, `sum`",
    "group_by_nunique": "`group_by` de uma chave `int64`: `n_unique` de outra coluna `int64`",
    "group_by_quantile": "`group_by` de uma chave `int64`: `quantile(0.9)` de `float64`",
    "group_by_std": "`group_by` de uma chave `int64`: `std` de `float64`",
    "group_by_min_max_str": "`group_by` de uma chave `int64`: `min`, `max` de texto",
    "agg_min_max_str": "`min` e `max` de texto no frame todo",
    "join_left": "`join` à esquerda com 265 zonas",
    "join_text": "`join` à esquerda com 265 zonas, com o nome da zona na saída",
    "join_2_keys": "`join` à esquerda por duas chaves `int64`, com uma linha por par de zonas",
    "cross_join": "`join` cruzado com uma tabela de 3 linhas",
    "unique": "`unique` de duas colunas `int64`",
    "value_counts": "`value_counts` de uma coluna `int64`",
    "sort": "`sort` decrescente por uma coluna `float64`",
    "sort_text": "`sort` por uma coluna de texto (3 colunas)",
    "filter_text": "`filter` por igualdade de texto (3 colunas)",
    "concat": "`concat` do frame com ele mesmo",
    "str_len": "`str.len_chars`",
    "str_contains": "`str.contains` (literal) em texto ASCII",
    "str_lower_acento": "`str.to_lowercase` em texto com acentos",
    "dt_hour": "`dt.hour`",
    "dt_truncate": "`dt.truncate` de uma hora",
    "cum_sum_over": "`cum_sum().over(...)` por zona",
    "shift_over": "`shift(1).over(...)` por zona",
    "nunique_over": "`n_unique().over(...)` de uma coluna `int64`, por zona",
    "median_over": "`median().over(...)` de uma coluna `float64`, por zona",
    "rank": "`rank` (`min`) de uma coluna `float64`",
    "rank_over": "`rank` (`min`) com `over(...)` por zona",
    "round": "`round` com uma casa decimal",
    "abs": "`abs` de `float64`",
    "clip": "`clip` de `float64`, com os dois limites",
    "ceil": "`ceil` de `float64`",
    "filter_is_in": "`filter` com `is_in` de 6 valores `int64`",
    "agg_min_max_f32": "`min` e `max` de `float32` no frame todo",
    "top_k": "`top_k` de 1000 linhas por uma coluna `float64`",
    "unpivot": "`unpivot` de 3 colunas `float64`",
    "semi_join": "`join` semi com 6 zonas",
    "semi_join_nulls": "`join` semi por texto, com `nulls_equal`",
    "str_upper": "`str.to_uppercase` em texto ASCII",
    "str_upper_acento": "`str.to_uppercase` em texto com acentos",
    "str_replace_all": "`str.replace_all` (literal) em texto ASCII",
    "str_strip": "`str.strip_chars` com 2 caracteres",
    "str_head_acento": "`str.head` em texto com acentos",
    "dt_second": "`dt.second`",
    "dt_ordinal_day": "`dt.ordinal_day`",
    "shift": "`shift(1)` sem `over`",
    "diff": "`diff` de `int64` sem `over`",
    "cum_max": "`cum_max` sem `over`",
    "forward_fill": "`forward_fill` sem `over`",
    "rolling_sum_7": "`rolling_sum` com janela de 7 linhas",
    "rolling_sum_100": "`rolling_sum` com janela de 100 linhas",
    "rolling_max_7": "`rolling_max` com janela de 7 linhas",
    "rolling_max_100": "`rolling_max` com janela de 100 linhas",
}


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
    return f"| {CONSULTAS[q]} | " + " | ".join(cel) + " |"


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
        d = CONSULTAS[q]
        extra = "" if not m[1] else f" {linhas[d].split('|')[-2].strip() if d in linhas else '-'} |"
        linhas[d] = linha(q, res, a.threads) + extra
    ordem = [linhas[d] for d in CONSULTAS.values() if d in linhas]
    # a data de cada nova medição fica logo antes da tabela
    nota = f"Medidas de novo em {data}: {'; '.join(CONSULTAS[q] for q in a.so)}.\n\n"
    antes = antes.replace(nota, "") + nota
    arq.write_text(antes + cab + "\n" + "\n".join(ordem) + "\n\n" + depois, encoding="utf8", newline="\n")


def run(a):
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
    consultas = a.so or list(CONSULTAS)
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
            print(cabecalho(a.threads), *(linha(q, res, a.threads) for q in a.so), sep="\n")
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

Para repetir:

```bash
lake build api-bench
python -I scripts/bench.py run yellow_tripdata_2023-01.parquet --saida docs/desempenho.md
```

Com `--rodadas 3`, mede tudo três vezes e fica com o melhor tempo. Com `--so rank rank_over`, mede só essas linhas e troca só elas na tabela.
"""

if __name__ == "__main__":
    if sys.argv[1:2] == ["polars"]:
        motor_polars(sys.argv[2], sys.argv[3], int(sys.argv[4]), [q for q in sys.argv[5].split(",") if q])
    else:
        p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
        p.add_argument("cmd", choices=["run"])
        p.add_argument("trips")
        p.add_argument("--saida")
        p.add_argument("--reps", type=int, default=5)
        p.add_argument("--rodadas", type=int, default=1)
        p.add_argument("--so", nargs="+", choices=list(CONSULTAS), default=[], metavar="CONSULTA")
        p.add_argument("--threads", type=int, nargs="+", default=[1, 16])
        p.add_argument("--nota", default="")
        p.add_argument("--antes", metavar="ANTIGA.md")
        p.add_argument("--versao", default="versão anterior")
        run(p.parse_args())
