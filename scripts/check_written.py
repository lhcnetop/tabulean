"""Valida um Parquet escrito pelo Lean: lê com pyarrow, polars e duckdb e compara os
checksums (os mesmos de taxi_ref.py) com um arquivo de referência.

uso: python -I scripts/check_written.py escrito.parquet ref.txt
     python -I scripts/check_written.py --bench-write original.parquet [--reps N]
       (tempo de escrita do pyarrow: snappy+dicionário e sem compressão, V1 e V2)
"""
import sys, os, io, importlib.util
import pyarrow as pa, pyarrow.parquet as pq


sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("taxi_ref", os.path.join(os.path.dirname(os.path.abspath(__file__)), "taxi_ref.py"))
_ref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_ref)
checksums, best = _ref.checksums, _ref.best

def limits(lo, hi, ty):
    """O mínimo e o máximo de uma coluna. Nos tipos de tempo, os inteiros gravados: um `datetime` não tem nanossegundos."""
    return (lo.value, hi.value) if pa.types.is_temporal(ty) else (lo.as_py(), hi.as_py())

def stat_limits(st, ty):
    return (st.min_raw, st.max_raw) if pa.types.is_temporal(ty) else (st.min, st.max)

def norm(lines):
    return [l for l in lines if l.startswith("rows=") or ": nulls=" in l]

def main():
    if sys.argv[1] == "--bench-write":
        path = sys.argv[2]
        reps = int(sys.argv[sys.argv.index("--reps") + 1]) if "--reps" in sys.argv else 3
        t = pq.read_table(path)
        pa.set_cpu_count(os.cpu_count())
        for comp in ["snappy", "none"]:
            for ver in ["1.0", "2.0"]:
                def w():
                    b = io.BytesIO()
                    pq.write_table(t, b, compression=comp, data_page_version=ver, row_group_size=1 << 20)
                    return b
                ms = best(w, reps)
                print(f"pyarrow escrita compression={comp} page V{ver[0]}: {ms:.1f} ms, {len(w().getvalue())} B")
        import polars as pl
        df = pl.from_arrow(t)
        ms = best(lambda: df.write_parquet(io.BytesIO(), compression="snappy"), reps)
        print(f"polars escrita snappy: {ms:.1f} ms")
        return
    path, ref = sys.argv[1], sys.argv[2]
    sys.exit(1 if check(path, norm(open(ref, encoding="utf-8").read().splitlines())) else 0)

def reference(path):
    """As linhas de referência do arquivo original, lidas com pyarrow."""
    t = pq.read_table(path)
    return [f"rows={t.num_rows}"] + checksums(t)

def duckdb_units(t, path):
    """O duckdb lê TIMESTAMP em ms como TIMESTAMP, em µs, e em ns como TIMESTAMP_NS (`ParquetTimestampLogicalType`, em
    `parquet_column_schema.hpp`). As colunas em ms voltam para ms, com erro se a divisão por 1000 não for exata."""
    for i, f in enumerate(pq.read_schema(path)):
        if pa.types.is_timestamp(f.type) and f.type.unit == "ms":
            t = t.set_column(i, f.name, t.column(i).cast(pa.timestamp("ms"), safe=True))
    return t

def check(path, want):
    """Confere o arquivo com os três leitores; devolve o número de problemas."""
    import polars as pl, duckdb
    readers = {
        "pyarrow": lambda: pq.read_table(path),
        "polars": lambda: pl.read_parquet(path).to_arrow(),
        "duckdb": lambda: duckdb.sql(f"select * from read_parquet('{path}')").arrow(),
    }
    bad = 0
    for nm, f in readers.items():
        try:
            t = f()
            if hasattr(t, "read_all"):
                t = t.read_all()
            if nm == "duckdb":
                t = duckdb_units(t, path)
            got = [f"rows={t.num_rows}"] + checksums(t)
        except Exception as e:
            print(f"{nm}: ERRO {e}"); bad += 1; continue
        if got == want:
            print(f"{nm}: CHECKSUMS OK")
        else:
            bad += 1
            print(f"{nm}: CHECKSUMS DIFEREM")
            for a, b in zip(got, want):
                if a != b: print("   lido:", a, "\n   ref: ", b)
    # estatísticas de todos os row groups conferidas contra pyarrow.compute
    import pyarrow.compute as pc
    pf = pq.ParquetFile(path)
    md = pf.metadata
    sbad = 0
    for g in range(md.num_row_groups):
        tg = pf.read_row_group(g)
        for i in range(md.num_columns):
            st = md.row_group(g).column(i).statistics
            col = tg.column(i)
            mm = pc.min_max(col)
            lo, hi = limits(mm["min"], mm["max"], col.type)
            if lo != lo:  # só NaN: o formato manda omitir min/max
                lo = hi = None
            if st is None or st.null_count != col.null_count or (lo is not None and (not st.has_min_max or stat_limits(st, col.type) != (lo, hi))):
                sbad += 1
                print(f"  estatística errada rg={g} {tg.column_names[i]}: arquivo={st and (stat_limits(st, col.type) if st.has_min_max else None, st.null_count)} real={(lo, hi, col.null_count)}")
    print("estatísticas (min/max/null_count) por row group:", "OK" if sbad == 0 else f"{sbad} ERRADAS")
    bad += sbad
    # metadados: encodings do primeiro row group
    if md.num_row_groups == 0:
        return bad
    rg = md.row_group(0)
    print(f"row groups={md.num_row_groups}; created_by={md.created_by}")
    for i in range(rg.num_columns):
        c = rg.column(i); st = c.statistics
        lo, hi = stat_limits(st, pf.schema_arrow.field(i).type) if st and st.has_min_max else (None, None)
        print(f"  {c.path_in_schema}: {c.compression} {c.encodings} comp={c.total_compressed_size} "
              f"min={lo} max={hi} "
              f"nulls={st.null_count if st else None}")
    return bad

if __name__ == "__main__":
    main()
