"""Mede a GPU pelo OpenCL do driver: cópias, redução, expressão, escolha de linhas e radix sort.

    python -I scripts/gpu/medir.py [--n 1e6,1e7,1e8] [--reps 7] [--ajuste]

Só precisa do numpy e do driver de vídeo. Os tempos são de relógio de parede, com `clFinish`, e cada
linha traz o melhor e a mediana. Os resultados dos kernels são conferidos com o numpy."""
import argparse, ctypes as C, os, statistics, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import cl

ULL = C.c_uint64


def tempo(f, reps):
    ts = []
    for _ in range(reps):
        a = time.perf_counter(); f(); ts.append((time.perf_counter() - a) * 1e3)
    return min(ts), statistics.median(ts)


class Radix:
    def __init__(self, g, rb=8, wg=64, kpi=64):
        self.g, self.rb, self.wg, self.kpi = g, rb, wg, kpi
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kernels.cl"), encoding="utf-8").read()
        a = time.perf_counter()
        p = g.program(src, f"-DRB={rb} -DWG={wg} -DKPI={kpi}")
        for k in "soma_i64 soma_f64 min_u64 max_u64 expr gather prepara conta pre1 pre2 pre3 espalha busca".split():
            setattr(self, k, g.kernel(p, k))
        self.compila_ms = (time.perf_counter() - a) * 1e3

    def reduz(self, k, a, n, dtype, f, grupos=2688, wg=256):
        o = self.g.buf(grupos * 8)
        k(grupos * wg, wg, a, o, n, cl.Local(8 * wg))
        h = np.empty(grupos, dtype)
        self.g.read(o, h.ctypes.data, grupos * 8)
        self.g.free(o)
        return f(h)

    def aloca(self, n):
        g = self.g
        tiles = -(-n // (self.wg * self.kpi)); m = tiles << self.rb
        return dict(tiles=tiles, m=m, s=-(-m // 512), k=[g.buf(8 * n), g.buf(8 * n)], ix=[g.buf(4 * n), g.buf(4 * n)],
                    cnt=g.buf(4 * m), sums=g.buf(4 * (-(-m // 512))))

    def ordena(self, a, n, b, flip=0, real=0, faixa=True):
        """Permutação estável das chaves do buffer `a`: devolve (buffer, passadas). As chaves em ordem ficam em `self.ks`."""
        self.prepara(n, None, a, b["k"][0], b["ix"][0], (ULL, flip), real)
        mn, bits = 0, 64
        if faixa:
            mn = int(self.reduz(self.min_u64, b["k"][0], n, np.uint64, np.min))
            mx = int(self.reduz(self.max_u64, b["k"][0], n, np.uint64, np.max))
            bits = (mx - mn).bit_length()
        x, ps = 0, -(-bits // self.rb)
        t, m, s = b["tiles"], b["m"], b["s"]
        R = 1 << self.rb
        for p in range(ps):
            sh = p * self.rb
            self.conta(t * self.wg, self.wg, b["k"][x], b["cnt"], n, t, (ULL, mn), sh, cl.Local(4 * R))
            self.pre1(s, None, b["cnt"], b["sums"], m)
            self.pre2(1, None, b["sums"], s)
            self.pre3(s, None, b["cnt"], b["sums"], m)
            self.espalha(t * self.wg, self.wg, b["k"][x], b["ix"][x], b["k"][1 - x], b["ix"][1 - x], b["cnt"], n, t,
                         (ULL, mn), sh, cl.Local(2 * R * self.wg), cl.Local(4 * R))
            x = 1 - x
        self.ks = b["k"][x]
        return b["ix"][x], ps

    def libera(self, b):
        self.g.free(*b["k"], *b["ix"], b["cnt"], b["sums"])


def linha(nome, n, t, gb=None):
    print(f"{nome};{n};{t[0]:.3f};{t[1]:.3f};{'' if gb is None else f'{gb / t[0] * 1e3:.1f}'}", flush=True)


def ordena_arquivo(g, entrada, saida, real):
    """Ordena as chaves de um arquivo (8 bytes cada) e grava a permutação, para o Lean conferir."""
    k = np.fromfile(entrada, np.int64); n = len(k); r = Radix(g); d = g.buf(8 * n); b = r.aloca(n)
    perm = np.ones(n, np.uint32)

    def tudo():
        g.write(d, k.ctypes.data, 8 * n); tudo.p = r.ordena(d, n, b, real=real)[1]
        g.read(b["ix"][tudo.p % 2], perm.ctypes.data, 4 * n)
    linha(f"radix de {entrada}, com as cópias", n, tempo(tudo, 9))
    print(f"# {tudo.p} passadas de {r.rb} bits")
    perm.tofile(saida)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", default="1e6,1e7,1e8")
    ap.add_argument("--reps", type=int, default=7)
    ap.add_argument("--ajuste", action="store_true", help="compara larguras de dígito e tamanhos de grupo")
    ap.add_argument("--ordena", nargs=2, metavar=("CHAVES", "PERMUTACAO"))
    ap.add_argument("--real", action="store_true", help="com --ordena: as chaves são float64")
    a = ap.parse_args()
    g = cl.Gpu()
    if a.ordena:
        return ordena_arquivo(g, *a.ordena, int(a.real))
    print("#", g.nome, "| driver", g.resumo()["driver"])
    ns = [int(float(x)) for x in a.n.split(",")]
    rng = np.random.default_rng(1)
    if a.ajuste:
        for rb, wg, kpi in [(4, 128, 32), (4, 256, 16), (4, 128, 64), (5, 128, 64), (6, 128, 64), (8, 32, 256),
                            (8, 64, 64), (8, 64, 128), (8, 64, 256), (8, 32, 512), (7, 128, 64), (7, 64, 128)]:
            r = Radix(g, rb, wg, kpi)
            for n in ns:
                k = rng.integers(-2**63, 2**63 - 1, n, np.int64); d = g.buf(8 * n); g.write(d, k.ctypes.data, 8 * n)
                b = r.aloca(n)
                linha(f"radix rb={rb} wg={wg} kpi={kpi}", n, tempo(lambda: (r.ordena(d, n, b), g.finish()), a.reps))
                r.libera(b); g.free(d)
        return
    r = Radix(g)
    print(f"# compilar os kernels: {r.compila_ms:.0f} ms (o driver guarda o resultado em cache)")
    print("medida;n;melhor_ms;mediana_ms;GB/s")
    d = g.buf(8); t = tempo(lambda: (r.pre2(1, None, d, 1), g.finish()), 200); g.free(d)
    linha("lançar um kernel vazio e esperar", 0, t)
    for n in ns:
        B, gb = 8 * n, 8 * n / 1e9
        k = rng.integers(-2**63, 2**63 - 1, n, np.int64)
        d, o = g.buf(B), g.buf(B)
        pb, pp = g.pinned(B)
        out = np.ones(n, np.int64)
        for _ in range(3): g.write(d, pp, B)          # tira a placa do modo de economia
        linha("cópia p/ GPU, memória comum", n, tempo(lambda: g.write(d, k.ctypes.data, B), a.reps), gb)
        linha("cópia p/ CPU, memória comum", n, tempo(lambda: g.read(d, out.ctypes.data, B), a.reps), gb)
        assert (out == k).all()

        def nova():
            x = np.empty(n, np.int64); g.read(d, x.ctypes.data, B)
        linha("cópia p/ CPU, memória recém-alocada", n, tempo(nova, a.reps), gb)
        linha("cópia p/ GPU, memória presa", n, tempo(lambda: g.write(d, pp, B), a.reps), gb)
        linha("cópia p/ CPU, memória presa", n, tempo(lambda: g.read(d, pp, B), a.reps), gb)
        linha("memcpy CPU, comum p/ presa, 1 thread", n, tempo(lambda: C.memmove(pp, k.ctypes.data, B), a.reps), gb)
        g.write(d, k.ctypes.data, B)
        res = []
        linha("redução int64, dados já na GPU", n, tempo(lambda: res.append(r.reduz(r.soma_i64, d, n, np.int64, np.sum)), a.reps), gb)
        assert int(res[-1]) == int(k.sum())
        f = rng.random(n) * 100; g.write(o, f.ctypes.data, B)
        linha("redução float64, dados já na GPU", n, tempo(lambda: res.append(r.reduz(r.soma_f64, o, n, np.float64, np.sum)), a.reps), gb)
        s = f.sum(); print(f"# soma float64: GPU - CPU = {res[-1] - s:.3g} (relativo {abs(res[-1] - s) / s:.1e})")
        linha("redução int64, com a cópia", n, tempo(lambda: (g.write(d, k.ctypes.data, B), r.reduz(r.soma_i64, d, n, np.int64, np.sum)), a.reps))
        e = g.buf(B)
        g.write(d, f.ctypes.data, B)
        linha("expressão a - b*0.5, dados já na GPU", n, tempo(lambda: (r.expr(n, None, d, o, e), g.finish()), a.reps))
        linha("expressão, com as três cópias", n, tempo(lambda: (g.write(d, f.ctypes.data, B), g.write(o, f.ctypes.data, B),
              r.expr(n, None, d, o, e), g.read(e, out.ctypes.data, B)), a.reps))
        g.free(e); g.write(d, k.ctypes.data, B)
        b = r.aloca(n)
        linha("radix 64 bits + índice, dados já na GPU", n, tempo(lambda: (r.ordena(d, n, b), g.finish()), a.reps))
        perm = np.ones(n, np.uint32)

        def tudo():
            g.write(d, k.ctypes.data, B); p, _ = r.ordena(d, n, b); g.read(p, perm.ctypes.data, 4 * n)
        linha("radix, com as cópias (8 n de ida, 4 n de volta)", n, tempo(tudo, a.reps))
        x = k[perm]; assert (x[1:] > x[:-1]).all() or ((x[1:] >= x[:-1]).all() and (perm == np.argsort(k, kind="stable")).all())
        p, _ = r.ordena(d, n, b)
        linha("escolha de linhas (8 bytes), dados já na GPU", n, tempo(lambda: (r.gather(n, None, d, p, o), g.finish()), a.reps))
        if n <= 20_000_000:
            # join: direita com as mesmas chaves noutra ordem; a busca dá a posição na direita ordenada
            kr = k[rng.permutation(n)]; pos = np.ones(n, np.uint32); e, po, le = g.buf(B), g.buf(4 * n), g.buf(B)

            def join():
                g.write(d, k.ctypes.data, B); g.write(e, kr.ctypes.data, B)
                r.prepara(n, None, d, le, po, (ULL, 0), 0)
                p, _ = r.ordena(e, n, b)
                r.busca(n, None, le, r.ks, po, n)
                g.read(p, perm.ctypes.data, 4 * n); g.read(po, pos.ctypes.data, 4 * n)
            linha("join por ordenação e busca, com as cópias", n, tempo(join, a.reps))
            assert (kr[perm[pos]] == k).all()
            g.free(e, po, le)
        r.libera(b); g.free(d, o, pb)
    # desempates: poucas chaves distintas, com negativos, nulo de sinal e NaN
    n = 1_000_003
    v = rng.integers(-5, 6, n).astype(np.float64) * 0.5; v[::7] = -0.0; v[::1001] = np.nan
    d = g.buf(8 * n); g.write(d, v.ctypes.data, 8 * n); b = r.aloca(n); perm = np.empty(n, np.uint32)
    p, _ = r.ordena(d, n, b, real=1); g.read(p, perm.ctypes.data, 4 * n)
    assert (perm == np.argsort(v, kind="stable")).all()
    print("# conferido: permutação estável igual à do numpy com empates, -0.0 e NaN")


if __name__ == "__main__":
    main()
