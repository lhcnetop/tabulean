"""Dados de teste e conferência de Examples/Taxi.lean contra o polars.

  python -I scripts/taxi_example.py gen DIR
      grava em DIR arquivos pequenos e sintéticos, com as colunas e os tipos dos da NYC TLC:
        month1.parquet, month2.parquet   corridas; o código da zona é int64 no 1º e int32 no 2º
        zones.parquet                    tabela de zonas, sem algumas das zonas das corridas
        zones_repeated.parquet           com um código repetido: o exemplo tem de recusar
        zones_265.parquet                nomes fictícios para os códigos 1 a 263, para rodar com os
                                         meses reais sem ter a tabela oficial
  python -I scripts/taxi_example.py check OUT ZONES MONTH...
      refaz a consulta no polars e compara com OUT, o arquivo gravado pelo exemplo
"""
import math
import pathlib
import sys

import numpy as np
import polars as pl
import pyarrow as pa
import pyarrow.parquet as pq


def gen(out):
    out.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(20261213)

    def nulls(x, p, t):
        return pa.array(x, type=t, mask=rng.random(len(x)) < p)

    for name, n, t_id, codec in [("month1", 4001, pa.int64(), "gzip"), ("month2", 3003, pa.int32(), "zstd")]:
        fare = np.round(rng.gamma(2.0, 8.0, n) - 2.0, 2)  # algumas negativas (estornos)
        dist = np.round(np.maximum(0.0, rng.gamma(1.5, 2.0, n) - 0.3), 2)  # algumas iguais a zero
        pq.write_table(pa.table({
            "VendorID": pa.array(rng.integers(1, 3, n), type=t_id),
            "trip_distance": nulls(dist, 0.02, pa.float64()),
            "PULocationID": nulls(rng.integers(1, 26, n), 0.01, t_id),  # 21 a 25 não estão nas zonas
            "fare_amount": nulls(fare, 0.02, pa.float64()),
            "total_amount": nulls(np.round(fare * 1.2 + 1.0, 2), 0.02, pa.float64()),
        }), out / f"{name}.parquet", compression=codec)

    def zones(ids, name):
        boroughs = ["Bronx", "Brooklyn", "Manhattan", "Queens", None]
        pq.write_table(pa.table({
            "LocationID": pa.array(ids, type=pa.int64()),
            "Borough": pa.array([boroughs[i % 5] for i in ids], type=pa.string()),
            "Zone": pa.array([f"Zona fictícia {i}" for i in ids], type=pa.string()),
            "service_zone": pa.array(["Boro Zone"] * len(ids), type=pa.string()),
        }), out / name)

    zones(list(range(1, 21)), "zones.parquet")
    zones(list(range(1, 21)) + [7], "zones_repeated.parquet")
    zones(list(range(1, 264)), "zones_265.parquet")


def check(out, zones, months):
    cols = ["PULocationID", "trip_distance", "fare_amount", "total_amount"]
    z = pl.read_parquet(zones, columns=["LocationID", "Borough", "Zone"]).rename({"LocationID": "PULocationID"})
    trips = pl.concat([pl.read_parquet(m, columns=cols).select(cols).with_columns(pl.col("PULocationID").cast(pl.Int64))
                       for m in months])
    valid = trips.filter((pl.col("fare_amount") > 0) & (pl.col("trip_distance") > 0))
    ref = (valid.join(z, on="PULocationID", how="left")
           .group_by("PULocationID", "Borough", "Zone")
           .agg(trips=pl.len().cast(pl.Int64), mean_miles=pl.col("trip_distance").mean(), revenue=pl.col("total_amount").sum())
           .sort(["trips", "PULocationID"], descending=[True, False]))
    got = pl.read_parquet(out)
    if got.schema != ref.schema:
        return f"schema {got.schema} != {ref.schema}"
    if got.height != ref.height:
        return f"{got.height} linhas != {ref.height}"
    for i, (a, b) in enumerate(zip(got.iter_rows(), ref.iter_rows())):
        for nm, x, y in zip(got.columns, a, b):
            # o polars soma em outra ordem: os últimos dígitos dos float64 podem diferir
            ok = math.isclose(x, y, rel_tol=1e-9) if isinstance(x, float) and isinstance(y, float) else x == y
            if not ok:
                return f"linha {i}, coluna {nm}: exemplo={x!r} polars={y!r}"
    if got["trips"].sum() != valid.height:  # o que diz o teorema `no_trip_lost`
        return f"soma de trips {got['trips'].sum()} != {valid.height} corridas válidas"
    print(f"ok: {trips.height} corridas, {valid.height} válidas, {got.height} linhas iguais às do polars")
    return None


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["gen", d]:
            gen(pathlib.Path(d))
        case ["check", out, zones, *months] if months:
            if e := check(out, zones, months):
                sys.exit(f"DIFERE: {e}")
        case _:
            sys.exit(__doc__)
