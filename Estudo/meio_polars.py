# mesmas etapas no polars: melhor de eager, lazy e streaming
import sys, time, os
os.environ["POLARS_MAX_THREADS"] = sys.argv[1]
import polars as pl
TR=["VendorID","tpep_pickup_datetime","passenger_count","trip_distance","store_and_fwd_flag","PULocationID","DOLocationID","fare_amount","tip_amount","total_amount"]
df=pl.read_parquet(sys.argv[2],columns=TR).select(TR).rechunk(); zs=pl.read_parquet(sys.argv[3],columns=["PULocationID","borough"])
c=pl.col; h=df.height//2; k="total_amount"
a=df.slice(0,h).sort(k,descending=True,maintain_order=True).rechunk(); b=df.slice(h,h).sort(k,descending=True,maintain_order=True).rechunk()
# merge_sorted pede ordem crescente: chave trocada de sinal
q=df.height//8; ds=[df.slice(i*q,q) for i in range(8)]
g=[c(k).sum().alias("s"),pl.len()]
ee=lambda d: d
Q={
 "concat_sort":lambda L: pl.concat([L(a),L(b)]).sort(k,descending=True,maintain_order=True),
 "concat_groupby":lambda L: pl.concat([L(d) for d in ds]).group_by("PULocationID",maintain_order=True).agg(g),
 "join_groupby":lambda L: L(df).join(L(zs),on="PULocationID",maintain_order="left").group_by("borough",maintain_order=True).agg(g),
 "sort_groupby":lambda L: L(df).sort("PULocationID").group_by("PULocationID",maintain_order=True).agg(pl.len(),c(k).max()),
 "sort_head":lambda L: L(df).sort(k,descending=True,maintain_order=True).head(100),
}
for nm,f in Q.items():
    for modo in ("eager","lazy","streaming"):
        best=1e9
        for _ in range(7):
            t=time.perf_counter()
            r=f(ee) if modo=="eager" else f(lambda d:d.lazy()).collect(engine="streaming" if modo=="streaming" else "in-memory")
            best=min(best,(time.perf_counter()-t)*1e3)
        print(f"{nm};{modo};{best:.2f};{r.height}",flush=True)
