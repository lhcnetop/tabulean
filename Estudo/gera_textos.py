"""Textos inventados e quase todos distintos. Parquet sem compressão nem dicionário, row groups de 2^20 linhas.

  python -I Estudo/gera_textos.py PASTA [LINHAS]

t_CASO.parquet: `s` (texto) e `w` (inteiro). r_CASO.parquet: um décimo das linhas, sorteadas e sem repetir, com `z`: o lado direito do `join`.
Nada vem de dados reais: números sorteados, sílabas e listas de nomes comuns. `frase` tem um quinto das linhas."""
import pathlib
import sys

import numpy as np
import polars as pl
import pyarrow as pa
import pyarrow.parquet as pq

pasta = pathlib.Path(sys.argv[1])
N = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000_000
pasta.mkdir(parents=True, exist_ok=True)
g = np.random.default_rng(20261222)


def grava(nome, s):
    n = len(s)
    w = g.integers(-1000, 1000, n)
    pq.write_table(pl.DataFrame({"s": s, "w": w}).to_arrow().cast(pa.schema([("s", pa.utf8()), ("w", pa.int64())])),
                   pasta / f"t_{nome}.parquet", compression="NONE", use_dictionary=False, row_group_size=1 << 20)
    r = s.gather(np.sort(g.choice(n, n // 10, replace=False))).unique(maintain_order=True)
    pq.write_table(pl.DataFrame({"s": r, "z": np.arange(len(r))}).to_arrow().cast(pa.schema([("s", pa.utf8()), ("z", pa.int64())])),
                   pasta / f"r_{nome}.parquet", compression="NONE", use_dictionary=False, row_group_size=1 << 20)
    print(nome, n, "distintos", s.n_unique(), "bytes por linha", round(s.str.len_bytes().mean(), 1), flush=True)


def fixo(alfa, m, tam=None):
    """Linhas de `tam` (ou `m`) caracteres sorteados de `alfa`."""
    a = np.frombuffer(alfa.encode(), "uint8")[g.integers(0, len(alfa), (N, m), dtype="uint8")]
    tam = np.full(N, m) if tam is None else tam
    offs = np.concatenate([[0], np.cumsum(tam)]).astype("int32")
    return pl.Series(pa.StringArray.from_buffers(N, pa.py_buffer(offs), pa.py_buffer(a[np.arange(m) < tam[:, None]])))


DIG, AL = "0123456789", "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
d11 = fixo(DIG, 11)
grava("doc11", d11)
grava("doc14", fixo(DIG, 14))
# 0,1% das linhas com pontuação, só depois da linha 100 mil: a amostra do começo não vê o ponto nem o hífen
i = pl.Series(np.arange(N))
fora = pl.Series((g.random(N) < 0.001) & (np.arange(N) > min(100_000, N // 2)))
c = pl.col("s").str
grava("docfora", pl.DataFrame({"s": d11, "f": fora}).select(
    pl.when(pl.col("f")).then(pl.concat_str(c.slice(0, 3), pl.lit("."), c.slice(3, 3), pl.lit("."), c.slice(6, 3), pl.lit("-"), c.slice(9, 2)))
    .otherwise(pl.col("s")).alias("s"))["s"])
grava("cod10", fixo(AL, 10, g.integers(8, 11, N)))
grava("cod20", fixo(AL, 20, g.integers(16, 21, N)))

nomes = "Ana Maria João José Antônio Francisco Carlos Paulo Pedro Lucas Luiz Marcos Luís Gabriel Rafael Daniel Marcelo Bruno Eduardo Felipe Adriana Juliana Márcia Fernanda Patrícia Aline Sandra Camila Amanda Bruna Jéssica Letícia Júlia Luciana Vanessa Mariana Gabriela Vera Vitória Larissa Cláudia Beatriz Rita Luana Sônia Renata Eliane Conceição Inês Sebastião".split()
sobre = "Silva Santos Oliveira Souza Rodrigues Ferreira Alves Pereira Lima Gomes Costa Ribeiro Martins Carvalho Almeida Lopes Soares Fernandes Vieira Barbosa Rocha Dias Nascimento Andrade Moreira Nunes Marques Machado Mendes Freitas Cardoso Ramos Gonçalves Santana Teixeira Araújo Guimarães Magalhães Brandão Falcão Simões Conceição Assunção Mourão Leitão".split()
sil = [a + b for a in "b c d f g l m n p r s t v br cr pr tr ch lh".split() for b in "a e i o u ão ar or en is".split()]


def palavras(k):
    return ["".join(g.choice(sil, g.integers(2, 5))) for _ in range(k)]


def sorteia(lista, n=N, zipf=False):
    p = 1 / np.arange(1, len(lista) + 1) if zipf else np.ones(len(lista))
    return pl.Series(lista).gather(g.choice(len(lista), n, p=p / p.sum()))


def sem(s):
    return s.str.normalize("NFD").str.replace_all(r"\p{M}", "")


def junta(*xs, sep=""):
    return pl.select(pl.concat_str(*xs, separator=sep)).to_series()


sobre = sobre * 3 + [p.capitalize() for p in palavras(800)]
p, a, b = sorteia(nomes), sorteia(sobre), sorteia(sobre)
ac = junta(p, a, b, sep=" ")
grava("acento", ac)
grava("nome", sem(ac))
del ac
num = pl.Series(g.integers(1, 10_000, N)).cast(pl.String)
dom = [d + e + ".example" for d in ["correio", "mensagem", "caixa", "empresa", "grupo", "loja"] + sem(pl.Series(palavras(60))).to_list() for e in ("", ".com", ".org")]
grava("email", junta(sem(p).str.to_lowercase(), pl.lit("."), sem(a).str.to_lowercase(), num, pl.lit("@"), sorteia(dom, zipf=True)))
pal = sem(pl.Series(palavras(2000))).to_list()
url = junta(pl.lit("https://www.loja.example/produtos/"), sorteia(pal[:40]), pl.lit("/"), sorteia(pal), pl.lit("-"), sorteia(pal), pl.lit("/"),
            pl.Series(g.integers(10**7, 10**8, N)).cast(pl.String), pl.lit("?ref="), fixo(AL.lower(), 6))
grava("url", url)
# a segunda metade tem outra forma: a amostra do começo não a vê
outra = junta(pl.lit("http://CDN7.outro.example/IMG/2026/"), fixo("0123456789ABCDEF", 16), pl.lit(".JPEG"))
grava("urlmuda", pl.select(pl.when(i < N // 2).then(url).otherwise(outra)).to_series())
del url, outra
M = N // 5
comuns = "de a o que e do da em um para é com não uma os no se na por mais as dos como mas foi ao ele das tem à seu sua ou ser quando muito há nos já está eu também só pelo pela até isso ela entre era depois sem mesmo aos ter seus quem nas me esse eles estão você tinha foram essa num nem suas meu às minha têm numa pelos elas havia seja qual será nós".split()
voc = comuns + palavras(5000)
frase = junta(*[sorteia(voc, M, zipf=True) for _ in range(20)], sep=" ")
grava("frase", pl.select(frase.str.slice(0, 1).str.to_uppercase() + frase.str.slice(1) + ".").to_series())
