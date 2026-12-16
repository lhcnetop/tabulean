"""Quantos row groups da tabela grande um `join` deixaria de ler no TPC-H, pelo mínimo e máximo das chaves da pequena.

  python -I Estudo/tpch_pula.py PASTA_TPCH…"""
import datetime as dt
import pathlib
import sys

import numpy as np
import polars as pl
import pyarrow.parquet as pq


def casos(p):
    o, c = pl.scan_parquet(p / "orders.parquet"), pl.scan_parquet(p / "customer.parquet")
    pa, d = pl.scan_parquet(p / "part.parquet"), pl.col("o_orderdate").cast(pl.Date)
    yield "q3: orders antes de 15/3/95 de BUILDING", o.filter(d < dt.date(1995, 3, 15)).join(
        c.filter(pl.col("c_mktsegment") == "BUILDING"), left_on="o_custkey", right_on="c_custkey").select("o_orderkey"), "l_orderkey"
    yield "q4: orders de um trimestre", o.filter(d.is_between(dt.date(1993, 7, 1), dt.date(1993, 9, 30))).select("o_orderkey"), "l_orderkey"
    yield "q17: part Brand#23 MED BOX", pa.filter((pl.col("p_brand") == "Brand#23") & (pl.col("p_container") == "MED BOX")).select("p_partkey"), "l_partkey"
    yield "q18: orders com mais de 300 itens", pl.scan_parquet(p / "lineitem.parquet").group_by("l_orderkey").agg(
        pl.col("l_quantity").sum().alias("q")).filter(pl.col("q") > 300).select("l_orderkey"), "l_orderkey"
    yield "faixa de chaves: 5% de orders", o.select("o_orderkey").filter(pl.col("o_orderkey") < pl.col("o_orderkey").max() * 0.05), "l_orderkey"


for a in sys.argv[1:]:
    p = pathlib.Path(a)
    f = pq.ParquetFile(p / "lineitem.parquet")
    md = f.metadata
    nomes = f.schema_arrow.names
    for nome, q, k in casos(p):
        ch = q.collect().to_series()
        i = nomes.index(k)
        st = [md.row_group(g).column(i).statistics for g in range(md.num_row_groups)]
        mm = sum(s.max >= ch.min() and s.min <= ch.max() for s in st)
        ord_ = np.sort(ch.to_numpy())
        # com a lista das chaves ordenada, em vez de só o intervalo: alguma cai em [min, max] do grupo?
        ex = sum(np.searchsorted(ord_, s.max, "right") > np.searchsorted(ord_, s.min, "left") for s in st)
        li = pl.scan_parquet(p / "lineitem.parquet").filter(pl.col(k).is_in(ch.implode())).select(pl.len()).collect().item()
        print(f"{p.name};{nome};chaves={len(ch)};grupos={len(st)};le_por_min_max={mm};le_por_chaves={ex};linhas_que_casam={li / md.num_rows:.2%}")
