"""As consultas do H2O db-benchmark no polars, para `bench.py`. Os arquivos vêm de `gen_h2o.py`.

Cada uma é a de https://github.com/duckdblabs/db-benchmark (pasta `polars/`), com as chaves de texto como
texto, não como categoria, e roda nos três modos de `bench_modos.py`. O lado do Tabulean está em `Tests/ApiBench/H2O.lean`.
"""
import pathlib

from bench_modos import modos

VARIANTES = {"k100": ("1e2_0", "K=100"), "k10000": ("1e4_0", "K=10 mil"), "k100_nulos": ("1e2_5", "K=100, 5% de nulos")}

# consulta -> o que faz, etiquetas, se é do conjunto rápido na variante k100, e a chave de cada linha do resultado
GROUP_BY = {
    "q1": ("`sum` de `v1` por `id1`", "group_by texto", True, ["id1"]),
    "q2": ("`sum` de `v1` por `id1` e `id2`", "group_by texto", False, ["id1", "id2"]),
    "q3": ("`sum` de `v1` e `mean` de `v3` por `id3`", "group_by texto", True, ["id3"]),
    "q4": ("`mean` de `v1`, `v2` e `v3` por `id4`", "group_by", False, ["id4"]),
    "q5": ("`sum` de `v1`, `v2` e `v3` por `id6`", "group_by", True, ["id6"]),
    "q6": ("`median` e `std` de `v3` por `id4` e `id5`", "group_by", True, ["id4", "id5"]),
    "q7": ("`max` de `v1` menos `min` de `v2` por `id3`", "group_by texto", False, ["id3"]),
    "q8": ("os dois maiores `v3` de cada `id6`", "group_by janela ordenacao", True, ["id6", "v3"]),
    "q9": ("quadrado da correlação de `v1` e `v2` por `id2` e `id4`", "group_by texto aritmetica", False, ["id2", "id4"]),
    "q10": ("`sum` de `v3` e `len` pelas seis chaves", "group_by texto", False, ["id1", "id2", "id3", "id4", "id5", "id6"]),
}
JOIN = {
    "q1": ("`join` com a tabela pequena, por `id1`", "join texto", True),
    "q2": ("`join` com a média, por `id2`", "join texto", False),
    "q3": ("`join` à esquerda com a média, por `id2`", "join texto nulos", False),
    "q4": ("`join` com a média, por `id5`, de texto", "join texto", True),
    "q5": ("`join` com a grande, por `id3`", "join texto", True),
}


def consultas(Consulta):
    r = {f"{v}_{q}": Consulta(f"{rotulo}, {q}: {d}", "h2o", et + " nulos" * (v == "k100_nulos"), rap and v == "k100")
         for v, (_, rotulo) in VARIANTES.items() for q, (d, et, rap, _) in GROUP_BY.items()}
    return r | {f"join_{q}": Consulta(f"join, {q}: {d}", "h2o", et, rap) for q, (d, et, rap) in JOIN.items()}


def chaves(nome):
    """Colunas que identificam uma linha do resultado: `bench.py confere` ordena por elas."""
    v, q = nome.rsplit("_", 1)
    return ["id3"] if v == "join" else GROUP_BY[q][3]


def polars(pasta, n, pedidas):
    """Gera (nome, consulta em cada modo, resumo). Lê cada tabela só se alguma consulta dela foi pedida."""
    import polars as pl
    c, pasta = pl.col, pathlib.Path(pasta)

    def le(arq):
        return pl.read_parquet(pasta / f"{arq}_0.parquet").rechunk()

    def soma(nm):
        return lambda d: (d.height, d[nm].sum())

    def q8_lazy(d):   # com grupos pequenos, ordenar tudo é mais rápido no lazy e no streaming; com grandes, quem ganha é o eager
        return d.select("id6", "v3").drop_nulls("v3").sort("v3", descending=True).group_by("id6").agg(c("v3").head(2)).explode("v3")

    for v, (arq, _) in VARIANTES.items():
        if not any(q.startswith(v + "_q") for q in pedidas):
            continue
        df = le(f"G1_{n}_{arq}")
        yield from ((f"{v}_{q}", modos(f, df, plano=q8_lazy if q == "q8" else None), r) for q, f, r in [
            ("q1", lambda d: d.group_by("id1").agg(v1_sum=c("v1").sum()), soma("v1_sum")),
            ("q2", lambda d: d.group_by("id1", "id2").agg(v1_sum=c("v1").sum()), soma("v1_sum")),
            ("q3", lambda d: d.group_by("id3").agg(v1_sum=c("v1").sum(), v3_mean=c("v3").mean()), soma("v3_mean")),
            ("q4", lambda d: d.group_by("id4").agg(v1_mean=c("v1").mean(), v2_mean=c("v2").mean(), v3_mean=c("v3").mean()),
             soma("v3_mean")),
            ("q5", lambda d: d.group_by("id6").agg(v1_sum=c("v1").sum(), v2_sum=c("v2").sum(), v3_sum=c("v3").sum()),
             soma("v3_sum")),
            ("q6", lambda d: d.group_by("id4", "id5").agg(v3_median=c("v3").median(), v3_std=c("v3").std()), soma("v3_median")),
            ("q7", lambda d: d.group_by("id3").agg(range_v1_v2=c("v1").max() - c("v2").min()), soma("range_v1_v2")),
            ("q8", lambda d: d.select("id6", "v3").group_by("id6").agg(c("v3").drop_nulls().top_k(2)).explode("v3"), soma("v3")),
            ("q9", lambda d: d.group_by("id2", "id4").agg(r2=pl.corr("v1", "v2") ** 2),
             lambda d: (d.height, d["r2"].fill_nan(0.0).sum())),
            ("q10", lambda d: d.group_by("id1", "id2", "id3", "id4", "id5", "id6").agg(v3=c("v3").sum(), count=pl.len()),
             soma("v3")),
        ])
        del df
    if any(q.startswith("join_") for q in pedidas):
        e = int(n[2:])
        x, pequena, media = le(f"J1_{n}_NA_0"), le(f"J1_{n}_1e{e - 6}_0"), le(f"J1_{n}_1e{e - 3}_0")
        grande = le(f"J1_{n}_{n}_0") if "join_q5" in pedidas else None
        yield from [
            ("join_q1", modos(lambda x, y: x.join(y, on="id1"), x, pequena), soma("v2")),
            ("join_q2", modos(lambda x, y: x.join(y, on="id2"), x, media), soma("v2")),
            ("join_q3", modos(lambda x, y: x.join(y, on="id2", how="left"), x, media), soma("v2")),
            ("join_q4", modos(lambda x, y: x.join(y, on="id5"), x, media), soma("v2")),
            ("join_q5", modos(lambda x, y: x.join(y, on="id3"), x, grande), soma("v2")),
        ]
