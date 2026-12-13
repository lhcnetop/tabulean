"""Matriz de casos de borda do escritor: gera os arquivos (gen_edge.py), copia cada um com
parquet-copy em várias opções e confere a cópia com pyarrow, polars e duckdb (check_written.py).
Um processo Python só: importar os três leitores a cada caso custava quase todo o tempo.

uso: python -I scripts/edge_matrix.py PASTA
"""
import contextlib, importlib.util, io, os, pathlib, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parent.parent
EXE = ROOT / ".lake/build/bin" / ("parquet-copy.exe" if os.name == "nt" else "parquet-copy")
OPTS = [[], ["--v2"], ["--plain"], ["--codec", "0", "--v2"], ["--rg", "1000", "--page", "64"],
        ["--dict-bytes", "64", "--page", "8"]]


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def main():
    cw = load("check_written")
    d = pathlib.Path(sys.argv[1]).resolve() / "edge"
    subprocess.run([sys.executable, "-I", ROOT / "scripts/gen_edge.py", d], check=True, stdout=subprocess.DEVNULL)
    for f in sorted((ROOT / "testdata").glob("*.parquet")):
        shutil.copy(f, d / f"fx_{f.name}")
    srcs = sorted(d.glob("edge_*.parquet")) + sorted(d.glob("fx_*.parquet"))
    refs = {s: cw.reference(s) for s in srcs}
    jobs = [(s, o, d / f"out_{s.stem}_{''.join(o).replace('-', '')}.parquet") for o in OPTS for s in srcs]

    def copy(job):
        s, o, out = job
        return subprocess.run([EXE, s, out, *o], capture_output=True, text=True, encoding="utf-8")

    fails = 0
    with ThreadPoolExecutor(4) as ex:
        for (s, o, out), r in zip(jobs, ex.map(copy, jobs)):
            tag = f"{s.stem} [{' '.join(o)}]"
            if r.returncode != 0:
                fails += 1
                print(f"LEAN FALHOU {tag}\n{r.stdout}{r.stderr}")
                continue
            log = io.StringIO()
            with contextlib.redirect_stdout(log):
                bad = cw.check(out, refs[s])
            if bad:
                fails += 1
                print(f"LEITOR FALHOU {tag}\n{log.getvalue()}")
            out.unlink()
    print(f"casos={len(jobs)} falhas={fails}")
    return 1 if fails or not jobs else 0


if __name__ == "__main__":
    sys.exit(main())
