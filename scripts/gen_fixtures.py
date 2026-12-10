"""Gera fixtures Parquet com pyarrow e imprime checksums de referência (JSON)."""
import sys, json, numpy as np, pyarrow as pa, pyarrow.parquet as pq
out = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 200_000
rng = np.random.default_rng(42)
idv = np.arange(n, dtype=np.int64) * 3 - 1000
price = rng.random(n) * 100
pm = rng.random(n) < 0.05
qty = rng.integers(0, 50, n).astype(np.int32)
qm = rng.random(n) < 0.10
flag = rng.random(n) < 0.3
fm = rng.random(n) < 0.02
t = pa.table({
    "id": pa.array(idv),
    "price": pa.array(price, mask=pm),
    "qty": pa.array(qty, mask=qm),
    "flag": pa.array(flag, mask=fm),
}, schema=pa.schema([pa.field("id", pa.int64(), nullable=False), ("price", pa.float64()), ("qty", pa.int32()), ("flag", pa.bool_())]))
variants = {
    "plain_none_v1": dict(compression="none", use_dictionary=False, data_page_version="1.0"),
    "dict_none_v1": dict(compression="none", use_dictionary=True, data_page_version="1.0"),
    "dict_snappy_v1": dict(compression="snappy", use_dictionary=True, data_page_version="1.0"),
    "plain_snappy_v2": dict(compression="snappy", use_dictionary=False, data_page_version="2.0"),
    "dict_snappy_v2_rg": dict(compression="snappy", use_dictionary=True, data_page_version="2.0", row_group_size=30_000),
}
for name, kw in variants.items():
    pq.write_table(t, f"{out}/{name}.parquet", **kw)
def stats(col):
    c = t.column(col)
    nn = c.null_count
    if col == "flag":
        s = int(np.sum(np.where(fm, False, flag)))
    else:
        import pyarrow.compute as pc
        s = pc.sum(c).as_py()
    return {"nulls": nn, "sum": s}
print(json.dumps({"rows": n, **{c: stats(c) for c in ["id", "price", "qty", "flag"]}}))
