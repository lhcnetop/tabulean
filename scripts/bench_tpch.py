"""As consultas do TPC-H no polars, para `bench.py`. Os arquivos vêm de `gen_tpch.py`.

Cada consulta é um plano só, e roda nos três modos de `bench_modos.py`. Os passos estão na ordem escrita à mão: escolher as
colunas, filtrar e só então juntar. O otimizador do lazy não troca a ordem dos `join`; por isso, onde outra ordem foi mais rápida
nele (`qN_lazy`, no estilo das consultas de https://github.com/pola-rs/polars-benchmark), os modos lazy e streaming usam a outra.
O lado do Tabulean está em `Tests/ApiBench/Tpch.lean`.
"""
import io
import pathlib
from datetime import datetime as D

from bench_modos import do_arquivo, modos

# consulta -> o que faz, etiquetas, se é do conjunto rápido, e a chave de cada linha do resultado
CONSULTAS = {
    "q1": ("resumo de preços por situação", "group_by aritmetica texto", True, ["l_returnflag", "l_linestatus"]),
    "q2": ("fornecedor de menor custo", "join group_by texto", False, ["p_partkey", "s_name"]),
    "q3": ("pedidos de maior valor a entregar", "join group_by ordenacao", True, ["l_orderkey"]),
    "q4": ("pedidos por prioridade, com atraso", "join group_by", False, ["o_orderpriority"]),
    "q5": ("receita por país, na Ásia", "join group_by", False, ["n_name"]),
    "q6": ("receita com desconto", "filtro agregacao", True, ["revenue"]),
    "q7": ("volume entre dois países", "join group_by dt", False, ["supp_nation", "cust_nation", "l_year"]),
    "q8": ("participação no mercado", "join group_by dt", False, ["o_year"]),
    "q9": ("lucro por país e ano", "join group_by dt str texto", True, ["nation", "o_year"]),
    "q10": ("clientes com mais devoluções", "join group_by texto", False, ["c_custkey"]),
    "q11": ("peças de maior valor em estoque", "join group_by", False, ["ps_partkey"]),
    "q12": ("pedidos por modo de envio", "join group_by filtro texto", False, ["l_shipmode"]),
    "q14": ("efeito de promoções", "join str agregacao", False, ["promo_revenue"]),
    "q15": ("maior fornecedor", "group_by join", False, ["s_suppkey"]),
    "q17": ("receita de pedidos pequenos", "join group_by", False, ["avg_yearly"]),
    "q18": ("clientes de pedidos grandes", "group_by join ordenacao", True, ["o_orderkey"]),
    "q19": ("receita com muitas condições", "join filtro texto", False, ["revenue"]),
    "q20": ("possíveis promoções", "join group_by str", False, ["s_name"]),
    "q21": ("fornecedores que atrasaram", "join group_by", True, ["s_name"]),
    "q22": ("clientes sem pedidos", "str join group_by", False, ["cntrycode"]),
    "scan_q1": ("a q1 a partir do arquivo de `lineitem`", "io group_by aritmetica texto", False, ["l_returnflag", "l_linestatus"]),
    "scan_q6": ("a q6 a partir do arquivo de `lineitem`", "io filtro agregacao", True, ["revenue"]),
}


def consultas(Consulta):
    return {f"tpch_{q}": Consulta(f"{q}: {d}", "tpch", et, rap) for q, (d, et, rap, _) in CONSULTAS.items()}


def chaves(nome):
    return CONSULTAS[nome.removeprefix("tpch_")][3]


def polars(pasta, tam, pedidas):
    """Gera (nome, consulta em cada modo, resumo)."""
    import polars as pl
    c, pasta, escala = pl.col, pathlib.Path(pasta) / tam, int(tam[2:])
    ler = {
        "region": ["r_regionkey", "r_name"], "nation": ["n_nationkey", "n_name", "n_regionkey"],
        "supplier": ["s_suppkey", "s_name", "s_address", "s_nationkey", "s_phone", "s_acctbal", "s_comment"],
        "customer": ["c_custkey", "c_name", "c_address", "c_nationkey", "c_phone", "c_acctbal", "c_mktsegment", "c_comment"],
        "part": ["p_partkey", "p_name", "p_mfgr", "p_brand", "p_type", "p_size", "p_container"],
        "partsupp": ["ps_partkey", "ps_suppkey", "ps_availqty", "ps_supplycost"],
        "orders": ["o_orderkey", "o_custkey", "o_orderstatus", "o_totalprice", "o_orderdate", "o_orderpriority", "o_shippriority"],
        "lineitem": ["l_orderkey", "l_partkey", "l_suppkey", "l_quantity", "l_extendedprice", "l_discount", "l_tax",
                     "l_returnflag", "l_linestatus", "l_shipdate", "l_commitdate", "l_receiptdate", "l_shipinstruct", "l_shipmode"]}
    t = {nm: pl.read_parquet(pasta / f"{nm}.parquet", columns=cs).select(cs).rechunk() for nm, cs in ler.items()}
    liquido = c("l_extendedprice") * (1.0 - c("l_discount"))

    def entre(col, a, b):
        return (c(col) >= a) & (c(col) < b)

    def q1(lineitem):
        return (lineitem.select("l_returnflag", "l_linestatus", "l_quantity", "l_extendedprice", "l_discount", "l_tax", "l_shipdate")
                .filter(c("l_shipdate") <= D(1998, 9, 2)).group_by("l_returnflag", "l_linestatus").agg(
            sum_qty=c("l_quantity").sum(), sum_base_price=c("l_extendedprice").sum(), sum_disc_price=liquido.sum(),
            sum_charge=(liquido * (1.0 + c("l_tax"))).sum(), avg_qty=c("l_quantity").mean(),
            avg_price=c("l_extendedprice").mean(), avg_disc=c("l_discount").mean(), count_order=pl.len())
            .sort("l_returnflag", "l_linestatus"))

    def q2(region, nation, supplier, part, partsupp):
        europa = region.filter(c("r_name") == "EUROPE").join(nation, left_on="r_regionkey", right_on="n_regionkey")
        forn = europa.select("n_nationkey", "n_name").join(supplier, left_on="n_nationkey", right_on="s_nationkey")
        pecas = (part.select("p_partkey", "p_mfgr", "p_type", "p_size")
                 .filter((c("p_size") == 15) & c("p_type").str.ends_with("BRASS")).select("p_partkey", "p_mfgr"))
        ofertas = (pecas.join(partsupp.select("ps_partkey", "ps_suppkey", "ps_supplycost"), left_on="p_partkey", right_on="ps_partkey")
                   .join(forn, left_on="ps_suppkey", right_on="s_suppkey"))
        minimos = ofertas.group_by("p_partkey").agg(ps_supplycost=c("ps_supplycost").min())
        return (ofertas.join(minimos, on=["p_partkey", "ps_supplycost"], how="semi")
                .select("s_acctbal", "s_name", "n_name", "p_partkey", "p_mfgr", "s_address", "s_phone", "s_comment")
                .top_k(100, by=["s_acctbal", "n_name", "s_name", "p_partkey"], reverse=[False, True, True, True])
                .sort("s_acctbal", "n_name", "s_name", "p_partkey", descending=[True, False, False, False]))

    def q2_lazy(region, nation, supplier, part, partsupp):
        ofertas = (part.filter((c("p_size") == 15) & c("p_type").str.ends_with("BRASS"))
                   .join(partsupp, left_on="p_partkey", right_on="ps_partkey").join(supplier, left_on="ps_suppkey", right_on="s_suppkey")
                   .join(nation, left_on="s_nationkey", right_on="n_nationkey")
                   .join(region.filter(c("r_name") == "EUROPE"), left_on="n_regionkey", right_on="r_regionkey"))
        return (ofertas.group_by("p_partkey").agg(c("ps_supplycost").min()).join(ofertas, on=["p_partkey", "ps_supplycost"])
                .select("s_acctbal", "s_name", "n_name", "p_partkey", "p_mfgr", "s_address", "s_phone", "s_comment")
                .top_k(100, by=["s_acctbal", "n_name", "s_name", "p_partkey"], reverse=[False, True, True, True])
                .sort("s_acctbal", "n_name", "s_name", "p_partkey", descending=[True, False, False, False]))

    def q3(customer, orders, lineitem):
        clientes = customer.filter(c("c_mktsegment") == "BUILDING").select("c_custkey")
        pedidos = orders.select("o_orderkey", "o_custkey", "o_orderdate", "o_shippriority").filter(c("o_orderdate") < D(1995, 3, 15))
        itens = (lineitem.select("l_orderkey", "l_extendedprice", "l_discount", "l_shipdate")
                 .filter(c("l_shipdate") > D(1995, 3, 15)).select("l_orderkey", "l_extendedprice", "l_discount"))
        j = itens.join(pedidos.join(clientes, left_on="o_custkey", right_on="c_custkey", how="semi"),
                       left_on="l_orderkey", right_on="o_orderkey")
        return (j.group_by("l_orderkey", "o_orderdate", "o_shippriority").agg(revenue=liquido.sum())
                .select("l_orderkey", "revenue", "o_orderdate", "o_shippriority")
                .top_k(10, by=["revenue", "o_orderdate"], reverse=[False, True])
                .sort("revenue", "o_orderdate", descending=[True, False]))

    def q4(orders, lineitem):
        pedidos = orders.select("o_orderkey", "o_orderdate", "o_orderpriority").filter(entre("o_orderdate", D(1993, 7, 1), D(1993, 10, 1)))
        atrasos = (lineitem.select("l_orderkey", "l_commitdate", "l_receiptdate")
                   .filter(c("l_commitdate") < c("l_receiptdate")).select("l_orderkey"))
        return (pedidos.join(atrasos, left_on="o_orderkey", right_on="l_orderkey", how="semi")
                .group_by("o_orderpriority").agg(order_count=pl.len()).sort("o_orderpriority"))

    def q5(region, nation, supplier, customer, orders, lineitem):
        asia = (region.filter(c("r_name") == "ASIA").join(nation, left_on="r_regionkey", right_on="n_regionkey")
                .select("n_nationkey", "n_name"))
        clientes = customer.select("c_custkey", "c_nationkey").join(asia, left_on="c_nationkey", right_on="n_nationkey")
        pedidos = (orders.select("o_orderkey", "o_custkey", "o_orderdate").filter(entre("o_orderdate", D(1994, 1, 1), D(1995, 1, 1)))
                   .join(clientes, left_on="o_custkey", right_on="c_custkey"))
        itens = (lineitem.select("l_orderkey", "l_suppkey", "l_extendedprice", "l_discount")
                 .join(pedidos.select("o_orderkey", "c_nationkey", "n_name"), left_on="l_orderkey", right_on="o_orderkey"))
        return (itens.join(supplier.select("s_suppkey", "s_nationkey"), left_on=["l_suppkey", "c_nationkey"],
                           right_on=["s_suppkey", "s_nationkey"])
                .group_by("n_name").agg(revenue=liquido.sum()).sort("revenue", descending=True))

    def q5_lazy(region, nation, supplier, customer, orders, lineitem):
        return (region.filter(c("r_name") == "ASIA").join(nation, left_on="r_regionkey", right_on="n_regionkey")
                .join(customer, left_on="n_nationkey", right_on="c_nationkey")
                .join(orders.filter(entre("o_orderdate", D(1994, 1, 1), D(1995, 1, 1))), left_on="c_custkey", right_on="o_custkey")
                .join(lineitem, left_on="o_orderkey", right_on="l_orderkey")
                .join(supplier, left_on=["l_suppkey", "n_nationkey"], right_on=["s_suppkey", "s_nationkey"])
                .group_by("n_name").agg(revenue=liquido.sum()).sort("revenue", descending=True))

    def q6(lineitem):
        return (lineitem.select("l_shipdate", "l_discount", "l_quantity", "l_extendedprice")
                .filter(entre("l_shipdate", D(1994, 1, 1), D(1995, 1, 1)) & (c("l_discount") >= 0.05) & (c("l_discount") <= 0.07)
                        & (c("l_quantity") < 24.0))
                .select(revenue=(c("l_extendedprice") * c("l_discount")).sum()))

    def q7(nation, supplier, customer, orders, lineitem):
        paises = nation.select("n_nationkey", "n_name").filter(c("n_name").is_in(["FRANCE", "GERMANY"]))
        forn = (supplier.select("s_suppkey", "s_nationkey").join(paises, left_on="s_nationkey", right_on="n_nationkey")
                .select("s_suppkey", supp_nation="n_name"))
        clientes = (customer.select("c_custkey", "c_nationkey").join(paises, left_on="c_nationkey", right_on="n_nationkey")
                    .select("c_custkey", cust_nation="n_name"))
        pedidos = (orders.select("o_orderkey", "o_custkey").join(clientes, left_on="o_custkey", right_on="c_custkey")
                   .select("o_orderkey", "cust_nation"))
        itens = (lineitem.select("l_orderkey", "l_suppkey", "l_shipdate", "l_extendedprice", "l_discount")
                 .filter((c("l_shipdate") >= D(1995, 1, 1)) & (c("l_shipdate") <= D(1996, 12, 31)))
                 .join(forn, left_on="l_suppkey", right_on="s_suppkey"))
        j = itens.join(pedidos, left_on="l_orderkey", right_on="o_orderkey").filter(c("supp_nation") != c("cust_nation"))
        return (j.select("supp_nation", "cust_nation", l_year=c("l_shipdate").dt.year(), volume=liquido)
                .group_by("supp_nation", "cust_nation", "l_year").agg(revenue=c("volume").sum())
                .sort("supp_nation", "cust_nation", "l_year"))

    def q8(region, nation, supplier, customer, part, orders, lineitem):
        america = (region.filter(c("r_name") == "AMERICA").join(nation, left_on="r_regionkey", right_on="n_regionkey")
                   .select("n_nationkey"))
        clientes = customer.select("c_custkey", "c_nationkey").join(america, left_on="c_nationkey", right_on="n_nationkey", how="semi")
        pedidos = (orders.select("o_orderkey", "o_custkey", "o_orderdate")
                   .filter((c("o_orderdate") >= D(1995, 1, 1)) & (c("o_orderdate") <= D(1996, 12, 31)))
                   .join(clientes, left_on="o_custkey", right_on="c_custkey", how="semi"))
        pecas = part.select("p_partkey", "p_type").filter(c("p_type") == "ECONOMY ANODIZED STEEL").select("p_partkey")
        itens = (lineitem.select("l_orderkey", "l_partkey", "l_suppkey", "l_extendedprice", "l_discount")
                 .join(pecas, left_on="l_partkey", right_on="p_partkey", how="semi"))
        forn = (supplier.select("s_suppkey", "s_nationkey").join(nation, left_on="s_nationkey", right_on="n_nationkey")
                .select("s_suppkey", "n_name"))
        j = itens.join(pedidos, left_on="l_orderkey", right_on="o_orderkey").join(forn, left_on="l_suppkey", right_on="s_suppkey")
        v = j.select("n_name", o_year=c("o_orderdate").dt.year(), volume=liquido)
        return (v.group_by("o_year").agg(
            brasil=pl.when(c("n_name") == "BRAZIL").then(c("volume")).otherwise(0.0).sum(), total=c("volume").sum())
            .select("o_year", mkt_share=c("brasil") / c("total")).sort("o_year"))

    def q8_lazy(region, nation, supplier, customer, part, orders, lineitem):
        forn = supplier.join(nation.select(s_nationkey="n_nationkey", pais="n_name"), on="s_nationkey")
        america = nation.join(region.filter(c("r_name") == "AMERICA"), left_on="n_regionkey", right_on="r_regionkey").select("n_nationkey")
        return (part.filter(c("p_type") == "ECONOMY ANODIZED STEEL").join(lineitem, left_on="p_partkey", right_on="l_partkey")
                .join(forn, left_on="l_suppkey", right_on="s_suppkey")
                .join(orders.filter((c("o_orderdate") >= D(1995, 1, 1)) & (c("o_orderdate") <= D(1996, 12, 31))),
                      left_on="l_orderkey", right_on="o_orderkey")
                .join(customer, left_on="o_custkey", right_on="c_custkey").join(america, left_on="c_nationkey", right_on="n_nationkey")
                .select("pais", o_year=c("o_orderdate").dt.year(), volume=liquido)
                .group_by("o_year").agg(mkt_share=pl.when(c("pais") == "BRAZIL").then(c("volume")).otherwise(0.0).sum() / c("volume").sum())
                .sort("o_year"))

    def q9(nation, supplier, part, partsupp, orders, lineitem):
        pecas = part.select("p_partkey", "p_name").filter(c("p_name").str.contains("green", literal=True)).select("p_partkey")
        itens = (lineitem.select("l_orderkey", "l_partkey", "l_suppkey", "l_quantity", "l_extendedprice", "l_discount")
                 .join(pecas, left_on="l_partkey", right_on="p_partkey", how="semi"))
        custo = itens.join(partsupp.select("ps_partkey", "ps_suppkey", "ps_supplycost"), left_on=["l_partkey", "l_suppkey"],
                           right_on=["ps_partkey", "ps_suppkey"])
        forn = (supplier.select("s_suppkey", "s_nationkey").join(nation, left_on="s_nationkey", right_on="n_nationkey")
                .select("s_suppkey", "n_name"))
        j = (custo.join(forn, left_on="l_suppkey", right_on="s_suppkey")
             .join(orders.select("o_orderkey", "o_orderdate"), left_on="l_orderkey", right_on="o_orderkey"))
        return (j.select(nation="n_name", o_year=c("o_orderdate").dt.year(), amount=liquido - c("ps_supplycost") * c("l_quantity"))
                .group_by("nation", "o_year").agg(sum_profit=c("amount").sum()).sort("nation", "o_year", descending=[False, True]))

    def q9_lazy(nation, supplier, part, partsupp, orders, lineitem):
        return (part.filter(c("p_name").str.contains("green", literal=True)).join(partsupp, left_on="p_partkey", right_on="ps_partkey")
                .join(supplier, left_on="ps_suppkey", right_on="s_suppkey")
                .join(lineitem, left_on=["p_partkey", "ps_suppkey"], right_on=["l_partkey", "l_suppkey"])
                .join(orders, left_on="l_orderkey", right_on="o_orderkey").join(nation, left_on="s_nationkey", right_on="n_nationkey")
                .select(nation="n_name", o_year=c("o_orderdate").dt.year(), amount=liquido - c("ps_supplycost") * c("l_quantity"))
                .group_by("nation", "o_year").agg(sum_profit=c("amount").sum()).sort("nation", "o_year", descending=[False, True]))

    def q10(nation, customer, orders, lineitem):
        pedidos = (orders.select("o_orderkey", "o_custkey", "o_orderdate").filter(entre("o_orderdate", D(1993, 10, 1), D(1994, 1, 1)))
                   .select("o_orderkey", "o_custkey"))
        itens = (lineitem.select("l_orderkey", "l_extendedprice", "l_discount", "l_returnflag").filter(c("l_returnflag") == "R")
                 .join(pedidos, left_on="l_orderkey", right_on="o_orderkey"))
        j = itens.join(customer.drop("c_mktsegment"), left_on="o_custkey", right_on="c_custkey")
        j = j.join(nation, left_on="c_nationkey", right_on="n_nationkey")
        return (j.group_by("o_custkey", "c_name", "c_acctbal", "c_phone", "n_name", "c_address", "c_comment").agg(revenue=liquido.sum())
                .select("c_name", "revenue", "c_acctbal", "n_name", "c_address", "c_phone", "c_comment", c_custkey="o_custkey")
                .select("c_custkey", "c_name", "revenue", "c_acctbal", "n_name", "c_address", "c_phone", "c_comment")
                .top_k(20, by="revenue").sort("revenue", descending=True))

    def q11(nation, supplier, partsupp):
        forn = (supplier.select("s_suppkey", "s_nationkey").join(nation.filter(c("n_name") == "GERMANY"),
                                                                 left_on="s_nationkey", right_on="n_nationkey").select("s_suppkey"))
        v = (partsupp.join(forn, left_on="ps_suppkey", right_on="s_suppkey", how="semi")
             .select("ps_partkey", value=c("ps_supplycost") * c("ps_availqty").cast(pl.Float64)))
        return (v.group_by("ps_partkey").agg(value=c("value").sum()).filter(c("value") > c("value").sum() * 0.0001 / escala)
                .sort("value", descending=True))

    def q12(orders, lineitem):
        itens = (lineitem.select("l_orderkey", "l_shipmode", "l_shipdate", "l_commitdate", "l_receiptdate")
                 .filter(c("l_shipmode").is_in(["MAIL", "SHIP"]) & (c("l_commitdate") < c("l_receiptdate"))
                         & (c("l_shipdate") < c("l_commitdate")) & entre("l_receiptdate", D(1994, 1, 1), D(1995, 1, 1)))
                 .select("l_orderkey", "l_shipmode"))
        j = (itens.join(orders.select("o_orderkey", "o_orderpriority"), left_on="l_orderkey", right_on="o_orderkey")
             .select("l_shipmode", alta=c("o_orderpriority").is_in(["1-URGENT", "2-HIGH"]).cast(pl.Int64)))
        return (j.group_by("l_shipmode").agg(high_line_count=c("alta").sum(), low_line_count=(1 - c("alta")).sum()).sort("l_shipmode"))

    def q14(part, lineitem):
        itens = (lineitem.select("l_partkey", "l_extendedprice", "l_discount", "l_shipdate")
                 .filter(entre("l_shipdate", D(1995, 9, 1), D(1995, 10, 1)))
                 .join(part.select("p_partkey", "p_type"), left_on="l_partkey", right_on="p_partkey"))
        v = itens.select(promo=c("p_type").str.starts_with("PROMO"), volume=liquido)
        return (v.select(p=pl.when(c("promo")).then(c("volume")).otherwise(0.0).sum(), total=c("volume").sum())
                .select(promo_revenue=100.0 * c("p") / c("total")))

    def q15(supplier, lineitem):
        receita = (lineitem.select("l_suppkey", "l_extendedprice", "l_discount", "l_shipdate")
                   .filter(entre("l_shipdate", D(1996, 1, 1), D(1996, 4, 1))).group_by("l_suppkey").agg(total_revenue=liquido.sum()))
        return (supplier.select("s_suppkey", "s_name", "s_address", "s_phone")
                .join(receita.filter(c("total_revenue") == c("total_revenue").max()), left_on="s_suppkey", right_on="l_suppkey")
                .sort("s_suppkey"))

    def q17(part, lineitem):
        pecas = part.select("p_partkey", "p_brand", "p_container")
        pecas = pecas.filter((c("p_brand") == "Brand#23") & (c("p_container") == "MED BOX")).select("p_partkey")
        itens = (lineitem.select("l_partkey", "l_quantity", "l_extendedprice")
                 .join(pecas, left_on="l_partkey", right_on="p_partkey", how="semi"))
        medias = itens.group_by("l_partkey").agg(media=c("l_quantity").mean())
        return (itens.join(medias, on="l_partkey").filter(c("l_quantity") < 0.2 * c("media"))
                .select(avg_yearly=c("l_extendedprice").sum() / 7.0))

    def q17_lazy(part, lineitem):
        itens = (part.filter((c("p_brand") == "Brand#23") & (c("p_container") == "MED BOX"))
                 .join(lineitem, left_on="p_partkey", right_on="l_partkey"))
        return (itens.filter(c("l_quantity") < 0.2 * c("l_quantity").mean().over("p_partkey"))
                .select(avg_yearly=c("l_extendedprice").sum() / 7.0))

    def q18(customer, orders, lineitem):
        grandes = lineitem.group_by("l_orderkey").agg(sum_quantity=c("l_quantity").sum()).filter(c("sum_quantity") > 300.0)
        pedidos = (orders.select("o_orderkey", "o_custkey", "o_orderdate", "o_totalprice")
                   .join(grandes, left_on="o_orderkey", right_on="l_orderkey"))
        return (pedidos.join(customer.select("c_custkey", "c_name"), left_on="o_custkey", right_on="c_custkey")
                .select("c_name", c("o_custkey").alias("c_custkey"), "o_orderkey", "o_orderdate", "o_totalprice", "sum_quantity")
                .top_k(100, by=["o_totalprice", "o_orderdate"], reverse=[False, True])
                .sort("o_totalprice", "o_orderdate", descending=[True, False]))

    def q19(part, lineitem):
        itens = (lineitem.select("l_partkey", "l_quantity", "l_extendedprice", "l_discount", "l_shipinstruct", "l_shipmode")
                 .filter(c("l_shipmode").is_in(["AIR", "AIR REG"]) & (c("l_shipinstruct") == "DELIVER IN PERSON")))
        j = itens.join(part.select("p_partkey", "p_brand", "p_size", "p_container"), left_on="l_partkey", right_on="p_partkey")

        def caso(marca, caixas, q0, tam_max):
            return ((c("p_brand") == marca) & c("p_container").is_in(caixas) & (c("l_quantity") >= q0)
                    & (c("l_quantity") <= q0 + 10.0) & (c("p_size") >= 1) & (c("p_size") <= tam_max))
        return (j.filter(caso("Brand#12", ["SM CASE", "SM BOX", "SM PACK", "SM PKG"], 1.0, 5)
                         | caso("Brand#23", ["MED BAG", "MED BOX", "MED PKG", "MED PACK"], 10.0, 10)
                         | caso("Brand#34", ["LG CASE", "LG BOX", "LG PACK", "LG PKG"], 20.0, 15))
                .select(revenue=liquido.sum()))

    def q20(nation, supplier, part, partsupp, lineitem):
        pecas = part.select("p_partkey", "p_name").filter(c("p_name").str.starts_with("forest")).select("p_partkey")
        vendas = (lineitem.select("l_partkey", "l_suppkey", "l_quantity", "l_shipdate")
                  .filter(entre("l_shipdate", D(1994, 1, 1), D(1995, 1, 1)))
                  .group_by("l_partkey", "l_suppkey").agg(qtd=c("l_quantity").sum()))
        sobra = (partsupp.select("ps_partkey", "ps_suppkey", "ps_availqty")
                 .join(pecas, left_on="ps_partkey", right_on="p_partkey", how="semi")
                 .join(vendas, left_on=["ps_partkey", "ps_suppkey"], right_on=["l_partkey", "l_suppkey"])
                 .filter(c("ps_availqty").cast(pl.Float64) > 0.5 * c("qtd")).select("ps_suppkey"))
        canada = nation.filter(c("n_name") == "CANADA")
        return (supplier.select("s_suppkey", "s_name", "s_address", "s_nationkey")
                .join(canada, left_on="s_nationkey", right_on="n_nationkey", how="semi")
                .join(sobra, left_on="s_suppkey", right_on="ps_suppkey", how="semi").select("s_name", "s_address").sort("s_name"))

    def q21(nation, supplier, orders, lineitem):
        itens = lineitem.select("l_orderkey", "l_suppkey", "l_commitdate", "l_receiptdate")
        varios = itens.group_by("l_orderkey").agg(n=c("l_suppkey").n_unique()).filter(c("n") > 1)
        atrasos = itens.filter(c("l_receiptdate") > c("l_commitdate")).select("l_orderkey", "l_suppkey")
        so_um = atrasos.group_by("l_orderkey").agg(n=c("l_suppkey").n_unique()).filter(c("n") == 1)
        forn = (supplier.select("s_suppkey", "s_name", "s_nationkey")
                .join(nation.filter(c("n_name") == "SAUDI ARABIA"), left_on="s_nationkey", right_on="n_nationkey", how="semi"))
        falhos = orders.select("o_orderkey", "o_orderstatus").filter(c("o_orderstatus") == "F").select("o_orderkey")
        j = (atrasos.join(forn.select("s_suppkey", "s_name"), left_on="l_suppkey", right_on="s_suppkey")
             .join(falhos, left_on="l_orderkey", right_on="o_orderkey", how="semi"))
        return (j.join(varios, on="l_orderkey", how="semi").join(so_um, on="l_orderkey", how="semi")
                .group_by("s_name").agg(numwait=pl.len()).top_k(100, by=["numwait", "s_name"], reverse=[False, True])
                .sort("numwait", "s_name", descending=[True, False]))

    def q22(customer, orders):
        x = (customer.select("c_custkey", "c_phone", "c_acctbal")
             .select("c_custkey", c("c_phone").str.slice(0, 2).alias("cntrycode"), "c_acctbal")
             .filter(c("cntrycode").is_in(["13", "31", "23", "29", "30", "18", "17"])))
        return (x.filter(c("c_acctbal") > c("c_acctbal").filter(c("c_acctbal") > 0.0).mean())
                .join(orders.select("o_custkey"), left_on="c_custkey", right_on="o_custkey", how="anti")
                .group_by("cntrycode").agg(numcust=pl.len(), totacctbal=c("c_acctbal").sum()).sort("cntrycode"))

    def soma(nm):
        return lambda d: (d.height, d[nm].sum())

    resumos = {"q1": "sum_charge", "q2": "s_acctbal", "q3": "revenue", "q4": "order_count", "q5": "revenue", "q6": "revenue",
               "q7": "revenue", "q8": "mkt_share", "q9": "sum_profit", "q10": "revenue", "q11": "value", "q12": "high_line_count",
               "q14": "promo_revenue", "q15": "total_revenue", "q17": "avg_yearly", "q18": "o_totalprice", "q19": "revenue",
               "q20": None, "q21": "numwait", "q22": "totacctbal"}
    funcoes = locals()
    for q, nm in resumos.items():
        f = funcoes[q]
        frames = [t[a] for a in f.__code__.co_varnames[:f.__code__.co_argcount]]   # cada argumento tem o nome da tabela
        yield f"tpch_{q}", modos(f, *frames, plano=funcoes.get(f"{q}_lazy")), soma(nm) if nm else lambda d: (d.height, 0)
    if {"tpch_scan_q1", "tpch_scan_q6"} & set(pedidas):
        bs = (pasta / "lineitem.parquet").read_bytes()
        for q, f in [("q1", q1), ("q6", q6)]:
            colunas = {
                "q1": ["l_returnflag", "l_linestatus", "l_quantity", "l_extendedprice", "l_discount", "l_tax", "l_shipdate"],
                "q6": ["l_shipdate", "l_discount", "l_quantity", "l_extendedprice"]}[q]
            yield f"tpch_scan_{q}", do_arquivo(lambda: io.BytesIO(bs), colunas, f), soma(resumos[q])
