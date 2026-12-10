"""Teste diferencial da API (Tests/Api.lean) contra o polars.

Uso: python -I scripts/api_diff.py saida_do_api_tests.txt
(gere os dados com scripts/gen_taxi.py e rode
 .lake/build/bin/api-tests testdata/taxi.parquet testdata/zones.parquet > saida.txt)
"""
import math
import pathlib
import struct
import sys

import polars as pl

root = pathlib.Path(__file__).resolve().parent.parent
df = pl.read_parquet(root / "testdata" / "taxi.parquet")
zones = pl.read_parquet(root / "testdata" / "zones.parquet")
col = pl.col

UNORDERED = {"q6"}


def parse_lean(path):
    out, cur, name = {}, None, None
    for line in pathlib.Path(path).read_text(encoding="utf8").splitlines():
        if line.startswith("## "):
            name = line[3:].strip()
            cur = out[name] = {"header": None, "rows": []}
        elif cur is not None and cur["header"] is None:
            cur["header"] = line.split("|")
        elif cur is not None:
            cur["rows"].append([decode(v) for v in line.split("|")])
    return out


def decode(v):
    if v == "null":
        return None
    k, x = v.split(":", 1)
    if k == "i":
        return int(x)
    if k == "b":
        return x == "true"
    if k == "f":
        return struct.unpack("<d", struct.pack("<Q", int(x)))[0]
    raise ValueError(v)


def frame(d):
    return {"header": list(d.columns), "rows": [list(r) for r in d.iter_rows()]}


def same(a, b):
    if a is None or b is None:
        return a is None and b is None
    if isinstance(a, bool) or isinstance(b, bool):
        return bool(a) == bool(b)
    if isinstance(a, float) or isinstance(b, float):
        a, b = float(a), float(b)
        if math.isnan(a) or math.isnan(b):
            return math.isnan(a) and math.isnan(b)
        if math.isinf(a) or math.isinf(b):
            return a == b
        return abs(a - b) <= 1e-9 * max(1.0, abs(a), abs(b))
    return a == b


def key(r):
    return [(x is None, x if x is not None else 0) for x in r]


def compare(name, lean, ref):
    if lean is None:
        return f"{name}: ausente na saída do Lean"
    if lean["header"] != ref["header"]:
        return f"{name}: cabeçalho {lean['header']} != {ref['header']}"
    lr, rr = lean["rows"], ref["rows"]
    if name in UNORDERED:
        lr, rr = sorted(lr, key=key), sorted(rr, key=key)
    if len(lr) != len(rr):
        return f"{name}: {len(lr)} linhas != {len(rr)}"
    for i, (a, b) in enumerate(zip(lr, rr)):
        for j, (x, y) in enumerate(zip(a, b)):
            if not same(x, y):
                return f"{name}: linha {i} coluna {lean['header'][j]}: lean={x!r} polars={y!r}"
    return None


def queries():
    q = {}
    q["q1"] = (df.filter((col("fare_amount") > 10.0) & (col("passenger_count") >= 2))
               .sort(["fare_amount", "VendorID"], descending=[True, False], maintain_order=True)
               .select(["VendorID", "fare_amount", "passenger_count"]).head(20))
    d2 = df.with_columns(
        total=col("fare_amount") + col("tip_amount"),
        tip_pct=col("tip_amount") / col("fare_amount"),
        pcf=col("passenger_count").cast(pl.Float64) * 1.5,
        cat=pl.when(col("fare_amount") > 50.0).then(pl.lit(2, pl.Int64))
              .when(col("fare_amount") > 20.0).then(pl.lit(1, pl.Int64)).otherwise(pl.lit(0, pl.Int64)),
        fare_filled=col("fare_amount").fill_null(0.0),
        pc_null=col("passenger_count").is_null(),
        VendorID=col("VendorID") * 10,
    )
    q["q2a"] = d2.head(30)
    q["q2b"] = d2.select(
        total=col("total").sum(), pcf=col("pcf").sum(), cat=col("cat").sum(),
        fare_filled=col("fare_filled").sum(), pc_null=col("pc_null").cast(pl.Int64).sum(),
        VendorID=col("VendorID").sum())
    q["q3"] = (df.group_by("PULocationID", maintain_order=True).agg(
        s_fare=col("fare_amount").sum(), m_tip=col("tip_amount").mean(),
        c_pc=col("passenger_count").count(), n=pl.len().cast(pl.Int64),
        nv=col("VendorID").n_unique().cast(pl.Int64),
        mn=col("fare_amount").min(), mx=col("fare_amount").max(),
        sd=col("fare_amount").std(), f=col("passenger_count").first())
        .with_columns(col("c_pc").cast(pl.Int64)).sort("PULocationID", maintain_order=True))
    j = df.join(zones, on="PULocationID", how="left")
    q["q4a"] = j.select(n=pl.len().cast(pl.Int64), b=col("borough").sum(), f=col("fare_amount").sum())
    z2 = zones.filter(col("borough") <= 2)
    q["q4b"] = df.join(z2, on="PULocationID").select(n=pl.len().cast(pl.Int64), b=col("borough").sum())
    q["q4c"] = df.join(z2, on="PULocationID", how="semi").select(n=pl.len().cast(pl.Int64))
    q["q4d"] = df.join(z2, on="PULocationID", how="anti").select(n=pl.len().cast(pl.Int64))
    q["q5"] = (df.select(["VendorID", "PULocationID"]).unique(maintain_order=True)
               .sort(["VendorID", "PULocationID"], maintain_order=True))
    q["q6"] = df["passenger_count"].value_counts().with_columns(col("count").cast(pl.Int64))
    lazy = (df.lazy().with_columns(total=col("fare_amount") + col("tip_amount"))
            .filter(col("fare_amount") > 30.0).select(["PULocationID", "total", "VendorID"])
            .filter(col("PULocationID") < 5)
            .sort(["total", "VendorID"], descending=[True, False], maintain_order=True).head(10))
    q["q7a"] = lazy.collect(optimizations=pl.QueryOptFlags.none())
    q["q7b"] = lazy.collect()
    s = df["fare_amount"]
    q["q8"] = pl.DataFrame({"count": [s.count()], "null_count": [s.null_count()], "mean": [s.mean()],
                            "std": [s.std()], "min": [s.min()], "max": [s.max()]})
    q["q9a"] = df.filter((col("fare_amount") > 10.0) | (col("passenger_count") > 3)).select(n=pl.len().cast(pl.Int64))
    q["q9b"] = df.filter(~col("store_and_fwd")).select(n=pl.len().cast(pl.Int64))
    q["q9c"] = df.filter(col("passenger_count").is_between(2, 4) & col("PULocationID").is_in([1, 3, 5])).select(
        n=pl.len().cast(pl.Int64))
    q["q10a"] = df.tail(5)
    q["q10b"] = df.slice(100, 7)
    q["q11"] = df.null_count()
    q["q12"] = df.rename({"fare_amount": "fare"}).drop("store_and_fwd").head(3)
    return {k: frame(v) for k, v in q.items()}


def main():
    lean = parse_lean(sys.argv[1])
    ref = queries()
    fails = 0
    for name, r in ref.items():
        err = compare(name, lean.get(name), r)
        if err:
            fails += 1
            print("FALHA", err)
        else:
            print(f"ok   {name} ({len(r['rows'])} linhas)")
    print(f"{len(ref) - fails}/{len(ref)} consultas iguais ao polars {pl.__version__}")
    sys.exit(1 if fails else 0)


main()
