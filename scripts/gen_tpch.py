"""Gera as tabelas do TPC-H em Parquet (Snappy), com o `tpchgen-cli`, nos tipos que o Tabulean lê.

  python -m venv ONDE && ONDE/Scripts/python -m pip install tpchgen-cli==4.0.0
  python -I scripts/gen_tpch.py PASTA --escala 1 --tpchgen ONDE/Scripts/tpchgen-cli

Os arquivos originais ficam em PASTA/sf1/original. Os que as medições leem, em PASTA/sf1, têm duas mudanças, porque
o Tabulean recusa DECIMAL e DATE: os valores em DECIMAL viram float64, como nas medições do próprio polars, e as
datas viram timestamp em microssegundos, à meia-noite. Os grupos de linhas têm 1 milhão de linhas.
"""
import argparse
import pathlib
import subprocess

import pyarrow as pa
import pyarrow.parquet as pq

TABELAS = ["region", "nation", "supplier", "customer", "part", "partsupp", "orders", "lineitem"]


def tipo(t):
    if pa.types.is_decimal(t):
        return pa.float64()
    if pa.types.is_date(t):
        return pa.timestamp("us")
    return pa.string() if pa.types.is_string_view(t) or pa.types.is_large_string(t) else t


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("pasta", type=pathlib.Path)
    p.add_argument("--escala", type=int, default=1)
    p.add_argument("--tpchgen", default="tpchgen-cli")
    a = p.parse_args()
    destino = a.pasta / f"sf{a.escala}"
    original = destino / "original"
    original.mkdir(parents=True, exist_ok=True)
    subprocess.run([a.tpchgen, "parquet", "-s", str(a.escala), "--output-dir", str(original), "--quiet"], check=True)
    for nome in TABELAS:
        t = pq.read_table(original / f"{nome}.parquet")
        t = t.cast(pa.schema([pa.field(f.name, tipo(f.type)) for f in t.schema])).combine_chunks()
        arq = destino / f"{nome}.parquet"
        pq.write_table(t, arq, compression="snappy", row_group_size=1_000_000)
        print(f"{arq.name}: {t.num_rows} linhas, {arq.stat().st_size} bytes", flush=True)


if __name__ == "__main__":
    main()
