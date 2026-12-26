"""Procura um nicho em que o Tabulean seja mais rápido que o melhor polars.

  python -I scripts/gen_nichos.py PASTA
  lake build nichos
  python -I -X utf8 scripts/bench_nichos.py roda PASTA PARTE --saida R.jsonl [--threads 1 16] [--rodadas 2] [--reps 5]
                                            [--so q1 q2] [--exe A.exe B.exe] [--lado tabulean polars]
  python -I -X utf8 scripts/bench_nichos.py tabela R.jsonl [--formas]
  python -I -X utf8 scripts/bench_nichos.py memoria PASTA PARTE --saida M.jsonl --so q1 q2 [--threads 16]

PARTE é `ordem_L_D` (eventos em ordem, com sequências de `L` linhas e `D` milésimos fora do lugar), `janelas_G` (funções de janela
em `G` grupos, com as linhas fora de ordem), `fluxo`, `arquivos` (ler mil arquivos pequenos)
ou `pequenas`. Com `conhecidas`, PASTA é o arquivo de viagens de táxi, `--exe` é o `api-bench`, e a parte refaz as
vitórias que `bench.py` mostra, com outras formas do polars.

**A regra** é a de `bench_modos.py`: o melhor modo público de cada lado, até o resultado inteiro pronto. Aqui o polars tem mais
formas, e vale a mais rápida:

- `eager`, `lazy` e `streaming`; com `+`, as mesmas com as colunas em ordem marcadas por `set_sorted` (só se estão mesmo em ordem);
- `mao …`: um atalho escrito à mão por quem conhece os dados (`rle`, `search_sorted` com `slice`, …), com o mesmo resultado.

Nas tabelas pequenas, os tempos são em microssegundos, e há três formas a mais, que separam o motor do polars da chamada em Python:

- `pronta`: o plano já montado; só se mede `collect(engine="in-memory")`;
- `crua`: o mesmo plano, chamando direto o objeto Rust: quase tudo é o motor;
- `lote`: 200 planos prontos (20 com 100 mil linhas), de tabelas distintas, num `collect_all` só; o tempo é por plano. Usa todas as
  threads. No Tabulean, são as mesmas tabelas distintas, uma tarefa por consulta. A tabela não o compara: veja `--formas`.
"""
import argparse
import datetime
import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
import bench_mem  # noqa: E402
from bench_modos import MOTOR, do_arquivo, leitura, modos  # noqa: E402

RAIZ = pathlib.Path(__file__).resolve().parent.parent
EXE = RAIZ / ".lake/build/bin" / ("nichos.exe" if os.name == "nt" else "nichos")
D = datetime.datetime
LOTE = 200
CONHECIDAS = ("value_counts dt_hour dt_second filter_select_few agg_min_max_str cum_sum_over filter_twice_few filter_group_by_few abs_diff_le "
              "filter_agg_most nunique_over total_days write_parquet").split()


def ordem(pasta, seq, des):
    """nome -> (formas, resumo)."""
    import polars as pl
    c = pl.col
    df = pl.read_parquet(pasta / f"eventos_{seq}_{des}.parquet").rechunk()
    ch = pl.read_parquet(pasta / f"chaves_{seq}.parquet").rechunk()
    em_ordem = des == "0"
    if em_ordem:
        ds, cs = df.with_columns(c("t").set_sorted(), c("k").set_sorted()), ch.with_columns(c("k").set_sorted())

    def soma(nm):
        return lambda d: (d.height, (d[nm].cast(pl.Int64) if d[nm].dtype.is_integer() else d[nm]).sum())

    def topo(d):
        return d.height, d["v"].head(1000).sum()

    def formas(f, *mao, direita=False, plano=None):
        """`f` nos três modos, sem e com `set_sorted`, e os atalhos: (nome, função dos frames, se exige a ordem)."""
        r = modos(f, *((df, ch) if direita else (df,)), plano=plano)
        if em_ordem:
            r |= {m + "+": g for m, g in modos(f, *((ds, cs) if direita else (ds,)), plano=plano).items()}
        for nome, g, exige in mao:
            if em_ordem or not exige:
                a = (ds, cs) if em_ordem else (df, ch)
                r["mao " + nome] = (lambda g=g, a=a: g(*a))
        return r

    dia, dia2 = D(2023, 6, 10), D(2023, 6, 11)
    m3, m9 = D(2023, 3, 1), D(2023, 9, 1)

    def faixa(a, b):
        return (c("t") >= a) & (c("t") < b)

    def fatia(d, a, b):
        i, j = d["t"].search_sorted(a, "left"), d["t"].search_sorted(b, "left")
        return d.slice(i, j - i)

    def contas(x):
        return [pl.len().alias("n"), c(x).sum().alias("s")]

    prox = c("k").shift(-1)
    em_ordem_kt = (c("k") < prox) | ((c("k") == prox) & (c("t") <= c("t").shift(-1)))

    def muda(x="k"):
        return c(x).ne_missing(c(x).shift())

    qs = {
        "sort_t": (formas(lambda d: d.sort("t"), ("confere antes", lambda d, _: df if df["t"].is_sorted() else df.sort("t"), False)), topo),
        "sort_t_desc": (formas(lambda d: d.sort("t", descending=True), ("reverse", lambda d, _: d.reverse(), True),
                               ("reverse lazy", lambda d, _: d.lazy().reverse().collect(engine="streaming"), True)), topo),
        "sort_k_t": (formas(lambda d: d.sort("k", "t"), ("confere antes", lambda d, _: df if df.select(em_ordem_kt)["k"].all() else df.sort("k", "t"), False),
                            ("is_sorted", lambda d, _: df if df.is_sorted(["k", "t"]) else df.sort("k", "t"), False)), topo),
        "filtro_dia": (formas(lambda d: d.filter(faixa(dia, dia2)),
                              ("is_between", lambda d, _: d.filter(c("t").is_between(dia, dia2, closed="left")), False),
                              ("search_sorted e slice", lambda d, _: fatia(d, dia, dia2), True)), soma("v")),
        "filtro_6_meses": (formas(lambda d: d.filter(faixa(m3, m9)),
                                  ("is_between", lambda d, _: d.filter(c("t").is_between(m3, m9, closed="left")), False),
                                  ("search_sorted e slice", lambda d, _: fatia(d, m3, m9), True)), soma("v")),
        "filtro_dia_soma": (formas(lambda d: d.select("t", "v").filter(faixa(dia, dia2)).select(*contas("v")),
                                   ("numa expressão", lambda d, _: d.select(n=faixa(dia, dia2).sum(), s=c("v").filter(faixa(dia, dia2)).sum()), False),
                                   ("search_sorted e slice", lambda d, _: fatia(d, dia, dia2).select(*contas("v")), True)), soma("s")),
        "grupo_k": (formas(lambda d: d.group_by("k").agg(*contas("v")),
                           ("maintain_order", lambda d, _: d.group_by("k", maintain_order=True).agg(*contas("v")), False)), soma("s")),
        "grupo_k_int": (formas(lambda d: d.group_by("k").agg(*contas("w")),
                               ("maintain_order", lambda d, _: d.group_by("k", maintain_order=True).agg(*contas("w")), False),
                               ("cum_sum nas viradas", lambda d, _: d.lazy().select("k", f=c("w").cum_sum(), i=pl.int_range(pl.len())).filter(
                                   c("k").ne_missing(c("k").shift(-1))).select("k", n=c("i").diff().fill_null(c("i") + 1), s=c("f").diff().fill_null(c("f"))).collect(), True)),
                        soma("s")),
        "conta_k": (formas(lambda d: d.group_by("k").agg(count=pl.len()),
                           ("value_counts", lambda d, _: d["k"].value_counts(), False),
                           ("rle", lambda d, _: d["k"].rle().struct.unnest().rename({"len": "count"}), True)), soma("count")),
        "unique_k": (formas(lambda d: d.select("k").unique(),
                            ("Series.unique", lambda d, _: d["k"].unique().to_frame(), False),
                            ("viradas", lambda d, _: d.select(c("k").filter(muda())), True)), soma("k")),
        "join_k": (formas(lambda d, x: d.join(x, on="k", how="left"),
                          ("join_asof", lambda d, x: d.join_asof(x, on="k"), True),
                          ("search_sorted", lambda d, x: d.with_columns(x["d"].gather(x["k"].search_sorted(d["k"]))), False),
                          direita=True), soma("d")),
        "join_inner_k": (formas(lambda d, x: d.join(x, on="k"),
                                ("maintain_order", lambda d, x: d.join(x, on="k", maintain_order="left"), False), direita=True), soma("d")),
        "cum_sum_over_k": (formas(lambda d: d.with_columns(c=c("v").cum_sum().over("k")),
                                  ("explode", lambda d, _: d.with_columns(d.select(c=c("v").cum_sum().over("k", mapping_strategy="explode"))), True)), soma("c")),
        "cum_sum_int_over_k": (formas(lambda d: d.with_columns(c=c("w").cum_sum().over("k")),
                                      ("explode", lambda d, _: d.with_columns(d.select(c=c("w").cum_sum().over("k", mapping_strategy="explode"))), True),
                                      ("menos o da virada", lambda d, _: d.with_columns(c=c("w").cum_sum() - pl.when(muda()).then(
                                          c("w").cum_sum() - c("w")).forward_fill()), True)), soma("c")),
        "shift_over_k": (formas(lambda d: d.with_columns(c=c("v").shift(1).over("k")),
                                ("explode", lambda d, _: d.with_columns(d.select(c=c("v").shift(1).over("k", mapping_strategy="explode"))), True),
                                ("compara com a de cima", lambda d, _: d.with_columns(c=pl.when(c("k") == c("k").shift()).then(c("v").shift())), True),
                                ("compara, streaming", lambda d, _: d.lazy().with_columns(c=pl.when(c("k") == c("k").shift()).then(
                                    c("v").shift())).collect(engine="streaming"), True)), soma("c")),
        "rank_over_k": (formas(lambda d: d.with_columns(c=c("v").rank("min").over("k")),
                               ("explode", lambda d, _: d.with_columns(d.select(c=c("v").rank("min").over("k", mapping_strategy="explode"))), True)), soma("c")),
        "diff_w": (formas(lambda d: d.with_columns(c=c("w").diff())), soma("c")),
        "rolling_sum_100": (formas(lambda d: d.with_columns(c=c("v").rolling_sum(100))), soma("c")),
        "rolling_max_100": (formas(lambda d: d.with_columns(c=c("v").rolling_max(100))), soma("c")),
        "ultimos": (formas(lambda d: d.top_k(1000, by="t"), ("tail", lambda d, _: d.tail(1000).reverse(), True)), soma("v")),
        "hora": (formas(lambda d: d.select(h=c("t").dt.hour()),
                        ("conta com inteiros", lambda d, _: d.select(h=(c("t").to_physical() // 3_600_000_000 % 24).cast(pl.Int8)), False),
                        ("conta, streaming", lambda d, _: d.lazy().select(h=(c("t").to_physical() // 3_600_000_000 % 24).cast(pl.Int8)).collect(
                            engine="streaming"), False)), soma("h")),
    }
    return qs


def janelas(pasta, grupos):
    import polars as pl
    c = pl.col
    df = pl.read_parquet(pasta / f"janelas_{grupos}.parquet").rechunk()

    def soma(d):
        return d.height, (d["c"].cast(pl.Int64) if d["c"].dtype.is_integer() else d["c"]).sum()

    def janela(e, chave="g"):
        return modos(lambda d: d.with_columns(c=e.over(chave)), df), soma

    def agregada(e):   # ou calcula por grupo e traz de volta com `join`
        def volta(d):
            return d.join(d.group_by("g").agg(c=e), on="g", how="left", maintain_order="left")
        return janela(e)[0] | {"mao join, " + m: g for m, g in modos(volta, df).items()}, soma

    v, w = c("v"), c("w")
    conta = janela(v.cum_count())
    conta = conta[0] | {"mao int_range, " + m: g for m, g in janela(pl.int_range(1, pl.len() + 1))[0].items()}, soma   # sem nulos, é o mesmo
    return {
        "cum_sum": janela(v.cum_sum()), "cum_sum_int": janela(w.cum_sum()), "cum_sum_texto": janela(v.cum_sum(), "x"),
        "cum_sum_nulos": janela(c("n").cum_sum()), "cum_sum_2_chaves": janela(v.cum_sum(), ["g", "w"]),
        "cum_max": janela(v.cum_max()), "cum_count": conta, "sum": agregada(v.sum()), "mean": agregada(v.mean()),
        "max": agregada(v.max()), "n_unique": agregada(w.n_unique()), "shift": janela(v.shift(1)), "diff": janela(w.diff()),
        "rank": janela(v.rank("min")), "rolling_sum_7": janela(v.rolling_sum(7)), "rolling_max_7": janela(v.rolling_max(7)),
        "quatro_juntas": (modos(lambda d: d.with_columns(c=v.cum_sum().over("g"), c2=v.cum_count().over("g"), c3=v.sum().over("g"),
                                                         c4=v.shift(1).over("g")), df), soma),
    }


def fluxo(pasta, saida):
    import polars as pl
    c = pl.col
    arq = pasta / "vendas.parquet"
    bs = arq.read_bytes()
    df = pl.read_parquet(io.BytesIO(bs)).rechunk()
    partes = [c("t").dt.year().alias("ano"), c("t").dt.month().alias("mes"), c("t").dt.day().alias("dia"), c("t").dt.hour().alias("hora")]
    # a mesma conta sem refazer o dia do calendário três vezes, e a hora com inteiros
    dt = c("t").cast(pl.Date)
    partes_b = [dt.dt.year().alias("ano"), dt.dt.month().alias("mes"), dt.dt.day().alias("dia"),
                (c("t").to_physical() // 3_600_000_000 % 24).cast(pl.Int8).alias("hora")]
    acum = c("v").cum_sum().over("loja").alias("acum")
    com = df.with_columns(partes).rechunk()
    pronto = com.with_columns(acum).rechunk()

    def soma(nm):
        return lambda d: (d.height, (d[nm].cast(pl.Int64) if d[nm].dtype.is_integer() else d[nm]).sum())

    def tam(b):
        return 1, float(b.getbuffer().nbytes)

    def plano(d, exprs, motor, destino, **op):
        d.with_columns(exprs).sink_parquet(destino, engine=motor, **op)
        return destino

    qs = {
        "le": (leitura(lambda: io.BytesIO(bs)), soma("v")),
        "partes": ({**modos(lambda d: d.with_columns(partes), df),
                    **{"mao " + m: g for m, g in modos(lambda d: d.with_columns(partes_b), df).items()}}, soma("hora")),
        "acumula": (modos(lambda d: d.with_columns(acum), com), soma("acum")),
    }
    alvo = pathlib.Path(saida) / "pl.parquet"
    grupos = {"": {}, ", grupos de 250 mil": {"row_group_size": 250_000}}

    def memoria():   # `BytesIO` já do tamanho do arquivo: crescer aos poucos custa caro
        b = io.BytesIO(bytes(120_000_000))
        b.seek(0)
        return b

    def cortado(b):
        b.truncate(b.tell()) if b.tell() else None
        return tam(b)

    def formas(entrada, exprs, destino, comp):
        """Do `entrada` ao `destino`, em cada modo e com dois tamanhos de grupo de linhas."""
        r = {}
        for rot, op in grupos.items():
            op = {"compression": comp, **op}

            def eager(op=op):
                d = pronto if entrada is None else pl.read_parquet(entrada())
                alvo_ = destino()
                d.with_columns(exprs).write_parquet(alvo_, **op)
                return alvo_
            r["eager" + rot] = eager
            for m, motor in MOTOR.items():
                def f(op=op, motor=motor):
                    return plano(pronto.lazy() if entrada is None else pl.scan_parquet(entrada()), exprs, motor, destino(), **op)
                r[m + rot] = f
        return r

    def duas(entrada, a, b, destino, comp):
        return formas(entrada, a, destino, comp) | {"mao " + m: g for m, g in formas(entrada, b, destino, comp).items()}

    def em_disco(_):
        return 1, float(alvo.stat().st_size)
    for nm, comp in [("snappy", "snappy"), ("zstd", "zstd"), ("sem_codec", "uncompressed")]:
        qs |= {
            f"grava_{nm}": (formas(None, [], io.BytesIO, comp) | {"mao tamanho pronto, " + m: g for m, g in formas(None, [], memoria, comp).items()}, cortado),
            f"disco_grava_{nm}": (formas(None, [], lambda: alvo, comp), em_disco),
            f"disco_fluxo_{nm}": (duas(lambda: arq, [*partes, acum], [*partes_b, acum], lambda: alvo, comp), em_disco),
            f"disco_fluxo_sem_acum_{nm}": (duas(lambda: arq, partes, partes_b, lambda: alvo, comp), em_disco),
        }
    qs["fluxo_snappy"] = (duas(lambda: io.BytesIO(bs), [*partes, acum], [*partes_b, acum], io.BytesIO, "snappy"), tam)
    return qs


def conhecidas(viagens, tmp):
    """As vitórias que `bench.py` mostra no táxi, com as formas de lá e mais as que alguém escreveria à mão."""
    import polars as pl
    import bench
    c = pl.col
    df = pl.read_parquet(viagens, columns=bench.TRIPS).select(bench.TRIPS).rechunk()
    por_nome = df.select("PULocationID", "total_amount").join(pl.read_parquet(zonas(tmp), columns=["PULocationID", "zone"]), on="PULocationID").rechunk()
    horas = pl.read_parquet(viagens, columns=["tpep_pickup_datetime", "tpep_dropoff_datetime"]).rechunk()
    longe, paga = c("trip_distance") > 20.0, c("fare_amount") > 0.0
    t = c("tpep_pickup_datetime").to_physical()
    pu, do = c("PULocationID"), c("DOLocationID")
    alvo = pathlib.Path(tmp) / "pl.parquet"

    def pronta():
        b = io.BytesIO(bytes(200_000_000))
        b.seek(0)
        return b
    mais = {   # nome -> os frames e as formas
        "value_counts": (df, [lambda d: d.select("PULocationID").group_by("PULocationID").agg(count=pl.len()),
                              lambda d: d.select(pu.value_counts(name="count")).unnest("PULocationID"),
                              lambda d: d.select(pu.cast(pl.Int16)).group_by("PULocationID").agg(count=pl.len())]),
        "dt_hour": (df, [lambda d: d.select(h=(t // 3_600_000_000 % 24).cast(pl.Int8))]),
        "dt_second": (df, [lambda d: d.select(h=(t // 1_000_000 % 60).cast(pl.Int8))]),
        "filter_select_few": (df, [lambda d: d.select(pu.filter(longe), c("total_amount").filter(longe),
                                                      net=c("total_amount").filter(longe) - c("tip_amount").filter(longe) * 0.5)]),
        "agg_min_max_str": (por_nome, [lambda d: d.select(c("zone").unique()).select(mn=c("zone").min(), mx=c("zone").max())]),
        "cum_sum_over": (df, [lambda d: d.with_columns(c=c("total_amount").cum_sum().over(pu.cast(pl.Int16)))]),
        "filter_twice_few": (df, [lambda d: d.with_columns(rate=c("tip_amount") / c("fare_amount")).filter(longe & (c("rate") > 0.25)),
                                  lambda d: d.filter(longe & (c("tip_amount") / c("fare_amount") > 0.25)).with_columns(rate=c("tip_amount") / c("fare_amount"))]),
        "filter_group_by_few": (df, [lambda d: d.select(pu.filter(longe), c("total_amount").filter(longe)).group_by("PULocationID").agg(
            n=pl.len(), s=c("total_amount").sum())]),
        "abs_diff_le": (df, [lambda d: d.select(k=(pu - do).is_between(-30, 30)), lambda d: d.select(k=(pu <= do + 30) & (do <= pu + 30))]),
        "filter_agg_most": (df, [lambda d: d.select(n=paga.sum(), s=c("tip_amount").filter(paga).sum()),
                                 lambda d: d.select(n=paga.sum(), s=pl.when(paga).then("tip_amount").sum())]),
        "nunique_over": (df, [lambda d: d.join(d.group_by("PULocationID").agg(c=do.n_unique()), on="PULocationID", how="left", maintain_order="left")]),
        "total_days": (horas, []),
        "write_parquet": (df, []),
    }
    qs = {}
    for nome, f, resumo in bench.motor_polars(str(viagens), str(zonas(tmp))):
        if nome not in mais:
            continue
        frame, fs = mais[nome]
        for i, g in enumerate(fs, 1):
            f = f | {f"mao {i}, {m}": h for m, h in modos(g, frame).items()}
        if nome == "write_parquet":
            f = f | {"mao tamanho pronto": lambda: df.write_parquet(pronta(), compression="snappy"),
                     "mao em disco": lambda: df.write_parquet(alvo, compression="snappy")}
        qs[nome] = f, resumo
    return qs


def zonas(tmp):
    return pathlib.Path(tmp) / "zones.parquet"


def arquivos(pasta):
    import concurrent.futures

    import polars as pl
    qs = {}
    fio = concurrent.futures.ThreadPoolExecutor(16)
    for n in (100, 1000, 10_000):
        arqs = [pasta / f"a_{n}/{i}.parquet" for i in range(1000)]
        qs[f"junta_{n}"] = ({
            "eager": lambda arqs=arqs: pl.read_parquet(arqs).rechunk(), "lazy": lambda arqs=arqs: pl.scan_parquet(arqs).collect(engine="in-memory").rechunk(),
            "streaming": lambda arqs=arqs: pl.scan_parquet(arqs).collect(engine="streaming").rechunk(),
            "mao sem estatísticas": lambda arqs=arqs: pl.scan_parquet(arqs, use_statistics=False, glob=False).collect(engine="streaming").rechunk(),
            "mao esquema dado": lambda arqs=arqs: pl.scan_parquet(arqs, schema={"k": pl.Int64, "v": pl.Float64, "w": pl.Int64}, glob=False).collect(
                engine="streaming").rechunk(),
            "mao um a um": lambda arqs=arqs: pl.concat([pl.read_parquet(a) for a in arqs], rechunk=True),
            "mao threads do Python": lambda arqs=arqs: pl.concat(list(fio.map(pl.read_parquet, arqs)), rechunk=True),
        }, lambda d: (d.height, d["v"].sum()))
    return qs


def pequenas(pasta):
    import polars as pl
    c = pl.col
    qs = {}

    # as formas de uma consulta: `f` recebe os frames e monta tudo de novo a cada vez, como faz quem usa a API
    def tudo(f, *frames, mao=None):
        lote = LOTE if frames[0].height <= 10_000 else LOTE // 10
        lz = [d.lazy() for d in frames]
        pronta = f(*lz)
        cru = pronta._ldf
        # o que `collect` faz antes de chamar o motor, uma vez só
        opt = pl.QueryOptFlags()._pyoptflags
        alvo = cru.with_optimizations(opt) if hasattr(cru, "with_optimizations") else cru
        r = {"eager": lambda: f(*frames), "lazy": lambda: f(*(d.lazy() for d in frames)).collect(engine="in-memory"),
             "streaming": lambda: f(*(d.lazy() for d in frames)).collect(engine="streaming"),
             "pronta": lambda: pronta.collect(engine="in-memory")}
        crua = acha_crua(alvo, pronta)
        if crua:
            r["crua"] = crua
        # tabelas distintas: com a mesma, o plano comum às consultas seria calculado uma vez só
        todas = [f(*(d.select(x.gather(range(d.height)) for x in d).lazy() for d in frames)) for _ in range(lote)]
        r["lote"] = lambda: pl.collect_all(todas, engine="in-memory")
        r["lote"].tamanho = lote
        return r | {"mao " + k: g for k, g in (mao or {}).items()}

    def soma(nm):
        return lambda d: (d.height, (d[nm].cast(pl.Int64) if d[nm].dtype.is_integer() else d[nm]).sum())

    def topo(d):
        return d.height, d["v"].head(1000).sum()

    for n in (10, 100, 1000, 10_000, 100_000):
        bs = (pasta / f"p_{n}.parquet").read_bytes()
        df = pl.read_parquet(io.BytesIO(bs)).rechunk()
        ch = pl.read_parquet(pasta / f"pd_{n}.parquet").rechunk()
        v, w = df["v"], df["w"]

        def por_coluna(df, m):   # sem passar pelo plano, que todo método do `DataFrame` monta por baixo
            return pl.DataFrame([x.filter(m) for x in df])
        qs |= {
            f"filtro_{n}": (tudo(lambda d: d.filter(c("v") > 50.0), df, mao={"coluna a coluna": lambda df=df, v=v: por_coluna(df, v > 50.0)}), soma("v")),
            f"conta_{n}": (tudo(lambda d: d.with_columns(x=c("v") * 2.0 + 1.0), df,
                                mao={"hstack": lambda df=df, v=v: df.hstack([(v * 2.0 + 1.0).alias("x")])}), soma("x")),
            f"soma_{n}": (tudo(lambda d: d.select(s=c("v").sum(), m=c("w").max()), df,
                               mao={"Series": lambda v=v, w=w: pl.DataFrame({"s": [v.sum()], "m": [w.max()]})}), soma("s")),
            f"soma_escalar_{n}": ({"eager": lambda v=v: v.sum()}, lambda x: (1, x)),
            f"grupo_{n}": (tudo(lambda d: d.group_by("k").agg(n=pl.len(), s=c("v").sum()), df), soma("s")),
            f"ordena_{n}": (tudo(lambda d: d.sort("v"), df, mao={"arg_sort": lambda df=df, v=v: df[v.arg_sort()]}), topo),
            f"join_{n}": (tudo(lambda d, x: d.join(x, on="k", how="left"), df, ch), soma("d")),
            f"acumula_{n}": (tudo(lambda d: d.with_columns(c=c("v").cum_sum().over("k")), df), soma("c")),
            f"cadeia_{n}": (tudo(lambda d: d.filter(c("v") > 50.0).group_by("k").agg(n=pl.len(), s=c("v").sum()).sort("s", descending=True), df), soma("s")),
            f"le_{n}": ({**leitura(lambda bs=bs: io.BytesIO(bs)), "mao use_statistics=False": lambda bs=bs: pl.read_parquet(io.BytesIO(bs), use_statistics=False)}, soma("v")),
            f"grava_{n}": ({"eager": lambda df=df: grava_de(df), "lazy": lambda df=df: grava_de(df, "in-memory"),
                            "streaming": lambda df=df: grava_de(df, "streaming")}, lambda b: (1, float(b.getbuffer().nbytes))),
        }
    return qs


def grava_de(df, motor=None):
    s = io.BytesIO()
    if motor:
        df.lazy().sink_parquet(s, engine=motor, compression="snappy")
    else:
        df.write_parquet(s, compression="snappy")
    return s


def acha_crua(ldf, pronta):
    """Uma chamada direta ao objeto Rust, que devolve o `PyDataFrame`, ou `None` se esta versão não deixar."""
    import polars as pl
    for args in (("in-memory",), ("in-memory", None), ("in-memory", None, None)):
        try:
            ldf.collect(*args)
        except TypeError:
            continue
        g = lambda: ldf.collect(*args)
        g.embrulha = pl.DataFrame._from_pydf
        return g
    return None


def consultas(parte, pasta, saida):
    if parte.startswith("ordem_"):
        return ordem(pasta, *parte.split("_")[1:])
    if parte.startswith("janelas_"):
        return janelas(pasta, parte.split("_")[1])
    if parte == "conhecidas":
        return conhecidas(pasta, saida)
    if parte == "arquivos":
        return arquivos(pasta)
    return fluxo(pasta, saida) if parte == "fluxo" else pequenas(pasta)


def confere(x, y):
    return x[0] == y[0] and abs(x[1] - y[1]) <= 1e-6 * max(1, abs(x[1]))


def do_polars(a):
    """Roda aqui dentro. Escreve `consulta;forma;tempo;linhas;soma`."""
    parte = a.parte
    for q, (fs, resumo) in consultas(parte, a.pasta, a.tmp).items():
        if a.so and q not in a.so:
            continue
        if parte == "pequenas":
            for m, f in fs.items():
                lote, melhor, r = 1, None, 0
                while r < a.reps + 20:
                    t = time.perf_counter_ns()
                    for _ in range(lote):
                        f()
                    d = time.perf_counter_ns() - t
                    us = d / 1e3 / lote / getattr(f, "tamanho", 1)
                    melhor = us if melhor is None else min(melhor, us)
                    if r < 20 and d < 5e6:
                        lote *= 2
                    r += 1
                x = f()
                if m == "lote":
                    x = x[0]
                elif m == "crua":
                    x = f.embrulha(x)
                print(q, m, melhor, *resumo(x), sep=";", flush=True)
            continue
        ms = {}
        for r in range(a.reps):   # as formas se alternam, como em `medirModos`
            for m, f in fs.items():
                b, tot, *_ = ms.get(m, (1e99, 0))
                if r and tot > 4000:
                    continue
                t = time.perf_counter_ns()
                x = f()
                d = (time.perf_counter_ns() - t) / 1e6
                ms[m] = (min(b, d), tot + d, *resumo(x))
                del x
        for m, (b, _, n, s) in ms.items():
            print(q, m, b, n, s, sep=";", flush=True)


def comando(a, lado, exe, ths):
    env = {**os.environ, "LEAN_NUM_THREADS": str(ths), "POLARS_MAX_THREADS": str(ths)}
    if lado == "polars":
        return [sys.executable, "-I", "-X", "utf8", __file__, "polars", str(a.pasta), a.parte, "--reps", str(a.reps), "--tmp", a.tmp,
                *(["--so", *a.so] if a.so else [])], env
    if a.parte == "conhecidas":
        return [str(exe), str(a.pasta), str(zonas(a.tmp)), str(zonas(a.tmp).with_name("f32.parquet")), str(a.reps)], {**env, "API_BENCH_SO": ",".join(a.so or CONHECIDAS)}
    p, *resto = a.parte.split("_")
    if a.so:
        env["API_BENCH_SO"] = ",".join(a.so)
    return [str(exe), p, str(a.pasta), *(resto or ([a.tmp] if p == "fluxo" else [])), str(a.reps)], env


def roda(a):
    with tempfile.TemporaryDirectory() as tmp, open(a.saida, "a", encoding="utf8") as saida:
        a.tmp = tmp
        if a.parte == "conhecidas":
            import bench
            bench.argumentos(argparse.Namespace(dados="taxi", onde=str(a.pasta)), tmp)
        for r in range(a.rodadas):
            lados = [("tabulean", e) for e in a.exe] + [("polars", None)]
            for ths in a.threads:
                for lado, exe in lados if r % 2 == 0 else lados[::-1]:
                    if lado not in a.lado:
                        continue
                    cmd, env = comando(a, lado, exe, ths)
                    ini = time.time()
                    p = subprocess.run(cmd, env=env, capture_output=True, text=True, encoding="utf8")
                    if p.returncode:
                        sys.exit(f"FALHOU: {cmd}\n{p.stderr[-3000:]}")
                    for li in p.stdout.splitlines():
                        q, m, t, n, s = li.split(";")
                        saida.write(json.dumps({"parte": a.parte, "q": q, "lado": lado, "exe": exe and pathlib.Path(exe).stem, "forma": m, "threads": ths,
                                                "rodada": r, "t": float(t), "linhas": int(float(n)), "soma": float(s)}, ensure_ascii=False) + "\n")
                    print(f"{a.parte} rodada {r} {lado} {ths}t: {time.time() - ini:.0f} s", flush=True)


def tabela(a):
    """`nós` é o melhor tempo de todos os executáveis; a faixa ao lado da razão vai do melhor ao pior deles (cada um com o seu
    melhor tempo). Só há vitória firme se a faixa inteira fica abaixo de 1."""
    rs = [json.loads(li) for f in a.arquivos for li in open(f, encoding="utf8")]
    ths = sorted({r["threads"] for r in rs})
    chaves = list(dict.fromkeys((r["parte"], r["q"]) for r in rs))
    print("| Parte | Consulta | " + " | ".join(f"nós {t}t | polars {t}t | razão {t}t" for t in ths) + " | razão, qualquer nº | sem `+` nem `mao` | melhor forma do polars |")
    print("|---|---|" + "---:|" * (3 * len(ths) + 2) + "---|")
    for parte, q in chaves:
        d = [r for r in rs if (r["parte"], r["q"]) == (parte, q)]
        tam = "grava" in q or "fluxo" in q   # a soma é o tamanho do arquivo, que difere
        ref = d[0]
        for r in d:
            if r["linhas"] != ref["linhas"] or not tam and not confere((ref["linhas"], ref["soma"]), (r["linhas"], r["soma"])):
                print(f"DIFERE: {parte} {q}: {ref} x {r}", file=sys.stderr)

        def nossos(t=None):
            """O melhor tempo de cada executável, em ordem."""
            x = {}
            for r in d:
                if r["lado"] == "tabulean" and t in (None, r["threads"]) and r["forma"] != "lote":
                    x[r["exe"]] = min(x.get(r["exe"], 1e99), r["t"])
            return sorted(x.values())

        def deles(t=None, comuns=False):
            x = [r for r in d if r["lado"] == "polars" and t in (None, r["threads"]) and r["forma"] != "lote"
                 and not (comuns and ("+" in r["forma"] or r["forma"].startswith("mao")))]
            return min(x, key=lambda r: r["t"]) if x else None

        def raz(n, p):
            x, y = f"{n[0] / p['t']:.2f}", f"{n[-1] / p['t']:.2f}"
            return x if x == y else f"{x} a {y}"
        if not nossos() or not deles():
            continue
        cel = []
        for t in ths:
            n, p = nossos(t), deles(t)
            cel += [f"{n[0]:.2f}", f"{p['t']:.2f}", raz(n, p)] if n and p else ["", "", ""]
        p = deles()
        print(f"| {parte} | {q} | " + " | ".join(cel) + f" | {raz(nossos(), p)} | {raz(nossos(), deles(comuns=True))} | {p['forma']}, {p['threads']}t |")
        if a.formas:
            for lado in ("tabulean", "polars"):   # inclui `lote`
                fs = {}
                for r in d:
                    if r["lado"] == lado:
                        x = fs.setdefault(r["forma"], {})
                        x[r["threads"]] = min(x.get(r["threads"], 1e99), r["t"])
                print(f"  {lado}: " + "; ".join(f"{m} " + "/".join(f"{x.get(t, float('nan')):.2f}" for t in ths) for m, x in fs.items()))


def memoria(a):
    """O pico de um processo por consulta e forma, com `bench_mem.py`."""
    with tempfile.TemporaryDirectory() as tmp, open(a.saida, "a", encoding="utf8") as saida:
        a.tmp = tmp
        todas, a.reps = a.so, 1
        for q in todas:
            a.so = [q]
            for ths in a.threads:
                fs = [("tabulean", m) for m in a.nossas] + [("polars", m) for m in a.formas_pl]
                for lado, m in fs:
                    cmd, env = comando(a, lado, a.exe[0], ths)
                    if lado == "polars":
                        cmd[5] = "mem"
                    try:
                        _, x = bench_mem.mede(cmd, {**env, "API_BENCH_MODO": m})
                    except SystemExit as e:
                        print("sem", q, lado, m, str(e)[:80])
                        continue
                    saida.write(json.dumps({"parte": a.parte, "q": q, "lado": lado, "forma": m, "threads": ths, "antes": x.antes, "pico": x.pico,
                                            "depois": x.depois}, ensure_ascii=False) + "\n")
                    print(f"{a.parte} {q} {ths}t {lado:9}{m:24} antes {x.antes / 1e6:7.0f}  pico {x.pico / 1e6:7.0f} (+{(x.pico - x.antes) / 1e6:.0f}) MB", flush=True)


def mem_polars(a):
    q = a.so[0]
    fs, resumo = consultas(a.parte, a.pasta, a.tmp)[q]
    bench_mem.faz(q, fs[os.environ["API_BENCH_MODO"]], resumo)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    for nome in ("roda", "polars", "memoria", "mem"):
        x = s.add_parser(nome)
        x.add_argument("pasta", type=pathlib.Path)
        x.add_argument("parte")
        x.add_argument("--saida")
        x.add_argument("--threads", type=int, nargs="+", default=[1, 16])
        x.add_argument("--rodadas", type=int, default=2)
        x.add_argument("--reps", type=int, default=5)
        x.add_argument("--so", nargs="+")
        x.add_argument("--exe", nargs="+", default=[EXE])
        x.add_argument("--lado", nargs="+", default=["tabulean", "polars"])
        x.add_argument("--nossas", nargs="+", default=["eager"])
        x.add_argument("--formas-pl", nargs="+", default=["eager", "lazy", "streaming"])
        x.add_argument("--tmp")
    x = s.add_parser("tabela")
    x.add_argument("arquivos", nargs="+")
    x.add_argument("--formas", action="store_true")
    a = p.parse_args()
    {"roda": roda, "polars": do_polars, "tabela": tabela, "memoria": memoria, "mem": mem_polars}[a.cmd](a)


if __name__ == "__main__":
    main()
