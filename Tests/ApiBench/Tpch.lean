import Tests.ApiBench.Comum
open Tabulean DataFrame

/-! As consultas do TPC-H que a API expressa, sobre os arquivos de `scripts/gen_tpch.py`:
`api-bench tpch PASTA sf1 [reps]`. Faltam a 13 e a 16 (veja `docs/desempenho-tpch.md`).

Só a q1 e a q6 têm o modo `lazy`: o plano não tem `join`, e as outras usam `join`. `tpch_scan_q1` e `tpch_scan_q6` são as mesmas,
a partir do arquivo de `lineitem`, na memória.

Cada uma começa escolhendo as colunas que usa. A ordem dos `join` é a mais rápida das que medimos aqui; a do polars, em
`scripts/bench_tpch.py`, pode ser outra. -/

namespace Tpch

abbrev Region : Schema := [("r_regionkey", .int64), ("r_name", .utf8)]
abbrev Nation : Schema := [("n_nationkey", .int64), ("n_name", .utf8), ("n_regionkey", .int64)]
abbrev Supplier : Schema :=
  [("s_suppkey", .int64), ("s_name", .utf8), ("s_address", .utf8), ("s_nationkey", .int64), ("s_phone", .utf8),
   ("s_acctbal", .float64), ("s_comment", .utf8)]
abbrev Customer : Schema :=
  [("c_custkey", .int64), ("c_name", .utf8), ("c_address", .utf8), ("c_nationkey", .int64), ("c_phone", .utf8),
   ("c_acctbal", .float64), ("c_mktsegment", .utf8), ("c_comment", .utf8)]
abbrev Part : Schema :=
  [("p_partkey", .int64), ("p_name", .utf8), ("p_mfgr", .utf8), ("p_brand", .utf8), ("p_type", .utf8), ("p_size", .int32),
   ("p_container", .utf8)]
abbrev Partsupp : Schema :=
  [("ps_partkey", .int64), ("ps_suppkey", .int64), ("ps_availqty", .int32), ("ps_supplycost", .float64)]
abbrev Orders : Schema :=
  [("o_orderkey", .int64), ("o_custkey", .int64), ("o_orderstatus", .utf8), ("o_totalprice", .float64),
   ("o_orderdate", .timestamp), ("o_orderpriority", .utf8), ("o_shippriority", .int32)]
abbrev Lineitem : Schema :=
  [("l_orderkey", .int64), ("l_partkey", .int64), ("l_suppkey", .int64), ("l_quantity", .float64),
   ("l_extendedprice", .float64), ("l_discount", .float64), ("l_tax", .float64), ("l_returnflag", .utf8),
   ("l_linestatus", .utf8), ("l_shipdate", .timestamp), ("l_commitdate", .timestamp), ("l_receiptdate", .timestamp),
   ("l_shipinstruct", .utf8), ("l_shipmode", .utf8)]

structure Tabelas where
  region : DataFrame Region
  nation : DataFrame Nation
  supplier : DataFrame Supplier
  customer : DataFrame Customer
  part : DataFrame Part
  partsupp : DataFrame Partsupp
  orders : DataFrame Orders
  lineitem : DataFrame Lineitem

/-- O valor de um frame de uma linha e uma coluna. -/
def escalar {nm : String} (df : DataFrame [(nm, .float64)]) : Float :=
  match df.toRows with
  | [(some x, ())] => x
  | _ => 0

/-- As colunas usadas pela q1 e pela q6, para ler só elas do arquivo. -/
abbrev L1 : Schema := [("l_returnflag", .utf8), ("l_linestatus", .utf8), ("l_quantity", .float64), ("l_extendedprice", .float64),
  ("l_discount", .float64), ("l_tax", .float64), ("l_shipdate", .timestamp)]
abbrev L6 : Schema := [("l_shipdate", .timestamp), ("l_discount", .float64), ("l_quantity", .float64), ("l_extendedprice", .float64)]

def q1Filtro : Expr L1 .bool := col "l_shipdate" <=. lit (Timestamp.datetime 1998 9 2)

def q1Contas := (aggs![sum_qty := (col "l_quantity").sum, sum_base_price := (col "l_extendedprice").sum,
      sum_disc_price := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum,
      sum_charge := (col "l_extendedprice" * (lit 1.0 - col "l_discount") * (lit 1.0 + col "l_tax")).sum,
      avg_qty := (col "l_quantity").mean, avg_price := (col "l_extendedprice").mean, avg_disc := (col "l_discount").mean,
      count_order := len] : Aggs L1 _)

def q1 (l : DataFrame L1) :=
  (((l.filterE q1Filtro).groupBy ["l_returnflag", "l_linestatus"]).agg q1Contas).sort [asc (col "l_returnflag"), asc (col "l_linestatus")]

def q1Plano {S : Schema → Type} (p : PlanOf S L1) :=
  (((p.filter q1Filtro).groupBy ["l_returnflag", "l_linestatus"]).agg q1Contas).sort [asc (col "l_returnflag"), asc (col "l_linestatus")]

def q2 (t : Tabelas) :=
  let europa := (t.region.filterE (col "r_name" ==. lit "EUROPE")).join t.nation (leftRight "r_regionkey" "n_regionkey")
  let forn := (europa.selectCols ["n_nationkey", "n_name"]).join t.supplier (leftRight "n_nationkey" "s_nationkey")
  let pecas := ((t.part.selectCols ["p_partkey", "p_mfgr", "p_type", "p_size"]).filterE (col "p_size" ==. 15 &&& (col "p_type").str.endsWith "BRASS")).selectCols ["p_partkey", "p_mfgr"]
  let ofertas := (pecas.join (t.partsupp.selectCols ["ps_partkey", "ps_suppkey", "ps_supplycost"]) (leftRight "p_partkey" "ps_partkey")).join
    forn (leftRight "ps_suppkey" "s_suppkey")
  let minimos := (ofertas.groupBy ["p_partkey"]).agg aggs![ps_supplycost := (col "ps_supplycost").min]
  ((ofertas.semiJoin minimos ["p_partkey", "ps_supplycost"]).selectCols
    ["s_acctbal", "s_name", "n_name", "p_partkey", "p_mfgr", "s_address", "s_phone", "s_comment"]).topK 100
    [key (col "s_acctbal"), key (col "n_name") (reverse := true), key (col "s_name") (reverse := true), key (col "p_partkey") (reverse := true)]

def q3 (t : Tabelas) :=
  let clientes := (t.customer.filterE (col "c_mktsegment" ==. lit "BUILDING")).selectCols ["c_custkey"]
  let pedidos := (t.orders.selectCols ["o_orderkey", "o_custkey", "o_orderdate", "o_shippriority"]).filterE
    (col "o_orderdate" <. lit (Timestamp.datetime 1995 3 15))
  let itens := ((t.lineitem.selectCols ["l_orderkey", "l_extendedprice", "l_discount", "l_shipdate"]).filterE
    (col "l_shipdate" >. lit (Timestamp.datetime 1995 3 15))).selectCols ["l_orderkey", "l_extendedprice", "l_discount"]
  let j := itens.join (pedidos.semiJoin clientes (leftRight "o_custkey" "c_custkey")) (leftRight "l_orderkey" "o_orderkey")
  ((j.groupBy ["l_orderkey", "o_orderdate", "o_shippriority"]).agg
    aggs![revenue := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum]).selectCols
    ["l_orderkey", "revenue", "o_orderdate", "o_shippriority"]
  |>.topK 10 [key (col "revenue"), key (col "o_orderdate") (reverse := true)]

def q4 (t : Tabelas) :=
  let pedidos := (t.orders.selectCols ["o_orderkey", "o_orderdate", "o_orderpriority"]).filterE
    (col "o_orderdate" >=. lit (Timestamp.datetime 1993 7 1) &&& col "o_orderdate" <. lit (Timestamp.datetime 1993 10 1))
  let atrasos := ((t.lineitem.selectCols ["l_orderkey", "l_commitdate", "l_receiptdate"]).filterE
    (col "l_commitdate" <. col "l_receiptdate")).selectCols ["l_orderkey"]
  ((pedidos.semiJoin atrasos (leftRight "o_orderkey" "l_orderkey")).groupBy ["o_orderpriority"]).agg aggs![order_count := len]
  |>.sort [asc (col "o_orderpriority")]

def q5 (t : Tabelas) :=
  let asia := ((t.region.filterE (col "r_name" ==. lit "ASIA")).join t.nation (leftRight "r_regionkey" "n_regionkey")).selectCols
    ["n_nationkey", "n_name"]
  let clientes := (t.customer.selectCols ["c_custkey", "c_nationkey"]).join asia (leftRight "c_nationkey" "n_nationkey")
  let pedidos := ((t.orders.selectCols ["o_orderkey", "o_custkey", "o_orderdate"]).filterE
    (col "o_orderdate" >=. lit (Timestamp.datetime 1994 1 1) &&& col "o_orderdate" <. lit (Timestamp.datetime 1995 1 1))).join
    clientes (leftRight "o_custkey" "c_custkey")
  let itens := (t.lineitem.selectCols ["l_orderkey", "l_suppkey", "l_extendedprice", "l_discount"]).join
    (pedidos.selectCols ["o_orderkey", "c_nationkey", "n_name"]) (leftRight "l_orderkey" "o_orderkey")
  ((itens.join (t.supplier.selectCols ["s_suppkey", "s_nationkey"])
    (leftRight ["l_suppkey", "c_nationkey"] ["s_suppkey", "s_nationkey"])).groupBy ["n_name"]).agg
    aggs![revenue := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum]
  |>.sort [desc (col "revenue")]

def q6Filtro : Expr L6 .bool :=
  col "l_shipdate" >=. lit (Timestamp.datetime 1994 1 1) &&& col "l_shipdate" <. lit (Timestamp.datetime 1995 1 1)
    &&& col "l_discount" >=. 0.05 &&& col "l_discount" <=. 0.07 &&& col "l_quantity" <. 24.0

def q6Soma : Aggs L6 [("revenue", .float64)] := aggs![revenue := ((col "l_extendedprice" * col "l_discount" : Expr L6 .float64)).sum]
def q6 (l : DataFrame L6) := (l.filterE q6Filtro).agg q6Soma
def q6Plano {S : Schema → Type} (l : PlanOf S L6) := (l.filter q6Filtro).agg q6Soma

/-- A q6 numa passada só, com o kernel `cntSumWhere`. Não é API: serve de teto. As colunas não têm nulos. -/
def q6Teto (t : Tabelas) (T : Nat) : CntSum :=
  let dia := t.lineitem.col "l_shipdate"; let desc := t.lineitem.col "l_discount"
  let qtd := t.lineitem.col "l_quantity"; let preco := t.lineitem.col "l_extendedprice"
  let a := Timestamp.datetime 1994 1 1; let b := Timestamp.datetime 1995 1 1
  cntSumWhere (fun i => a.micros ≤ (DType.load .timestamp dia.data i).micros && (DType.load .timestamp dia.data i).micros < b.micros
      && 0.05 ≤ DType.load .float64 desc.data i && DType.load .float64 desc.data i ≤ 0.07 && DType.load .float64 qtd.data i < 24)
    (fun i => DType.load .float64 preco.data i * DType.load .float64 desc.data i) T

def q7 (t : Tabelas) :=
  let paises := (t.nation.selectCols ["n_nationkey", "n_name"]).filterE ((col "n_name").isIn ["FRANCE", "GERMANY"])
  let forn := ((t.supplier.selectCols ["s_suppkey", "s_nationkey"]).join paises (leftRight "s_nationkey" "n_nationkey")).select
    sel![col "s_suppkey", supp_nation := col "n_name"]
  let clientes := ((t.customer.selectCols ["c_custkey", "c_nationkey"]).join paises (leftRight "c_nationkey" "n_nationkey")).select
    sel![col "c_custkey", cust_nation := col "n_name"]
  let pedidos := ((t.orders.selectCols ["o_orderkey", "o_custkey"]).join clientes (leftRight "o_custkey" "c_custkey")).selectCols
    ["o_orderkey", "cust_nation"]
  let itens := ((t.lineitem.selectCols ["l_orderkey", "l_suppkey", "l_shipdate", "l_extendedprice", "l_discount"]).filterE
    (col "l_shipdate" >=. lit (Timestamp.datetime 1995 1 1) &&& col "l_shipdate" <=. lit (Timestamp.datetime 1996 12 31))).join
    forn (leftRight "l_suppkey" "s_suppkey")
  let j := (itens.join pedidos (leftRight "l_orderkey" "o_orderkey")).filterE (col "supp_nation" !=. col "cust_nation")
  ((j.select sel![col "supp_nation", col "cust_nation", l_year := (col "l_shipdate").dt.year,
      volume := col "l_extendedprice" * (lit 1.0 - col "l_discount")]).groupBy ["supp_nation", "cust_nation", "l_year"]).agg
    aggs![revenue := (col "volume").sum]
  |>.sort [asc (col "supp_nation"), asc (col "cust_nation"), asc (col "l_year")]

def q8 (t : Tabelas) :=
  let america := ((t.region.filterE (col "r_name" ==. lit "AMERICA")).join t.nation (leftRight "r_regionkey" "n_regionkey")).selectCols
    ["n_nationkey"]
  let clientes := (t.customer.selectCols ["c_custkey", "c_nationkey"]).semiJoin america (leftRight "c_nationkey" "n_nationkey")
  let pedidos := ((t.orders.selectCols ["o_orderkey", "o_custkey", "o_orderdate"]).filterE
    (col "o_orderdate" >=. lit (Timestamp.datetime 1995 1 1) &&& col "o_orderdate" <=. lit (Timestamp.datetime 1996 12 31))).semiJoin
    clientes (leftRight "o_custkey" "c_custkey")
  let pecas := ((t.part.selectCols ["p_partkey", "p_type"]).filterE (col "p_type" ==. lit "ECONOMY ANODIZED STEEL")).selectCols ["p_partkey"]
  let itens := (t.lineitem.selectCols ["l_orderkey", "l_partkey", "l_suppkey", "l_extendedprice", "l_discount"]).semiJoin
    pecas (leftRight "l_partkey" "p_partkey")
  let forn := ((t.supplier.selectCols ["s_suppkey", "s_nationkey"]).join t.nation (leftRight "s_nationkey" "n_nationkey")).selectCols
    ["s_suppkey", "n_name"]
  let j := (itens.join pedidos (leftRight "l_orderkey" "o_orderkey")).join forn (leftRight "l_suppkey" "s_suppkey")
  let v := j.select sel![o_year := (col "o_orderdate").dt.year, col "n_name",
    volume := col "l_extendedprice" * (lit 1.0 - col "l_discount")]
  (((v.groupBy ["o_year"]).agg aggs![brasil := (when (col "n_name" ==. lit "BRAZIL") then col "volume" otherwise lit 0.0).sum,
      total := (col "volume").sum]).select sel![col "o_year", mkt_share := col "brasil" / col "total"]).sort [asc (col "o_year")]

def q9 (t : Tabelas) :=
  let pecas := ((t.part.selectCols ["p_partkey", "p_name"]).filterE ((col "p_name").str.contains "green")).selectCols ["p_partkey"]
  let itens := (t.lineitem.selectCols ["l_orderkey", "l_partkey", "l_suppkey", "l_quantity", "l_extendedprice", "l_discount"]).semiJoin
    pecas (leftRight "l_partkey" "p_partkey")
  let ofertas := (t.partsupp.selectCols ["ps_partkey", "ps_suppkey", "ps_supplycost"]).semiJoin pecas (leftRight "ps_partkey" "p_partkey")
  let custo := itens.join ofertas (leftRight ["l_partkey", "l_suppkey"] ["ps_partkey", "ps_suppkey"])
  let forn := ((t.supplier.selectCols ["s_suppkey", "s_nationkey"]).join t.nation (leftRight "s_nationkey" "n_nationkey")).selectCols
    ["s_suppkey", "n_name"]
  let j := (t.orders.selectCols ["o_orderkey", "o_orderdate"]).join (custo.join forn (leftRight "l_suppkey" "s_suppkey"))
    (leftRight "o_orderkey" "l_orderkey")
  ((j.select sel![nation := col "n_name", o_year := (col "o_orderdate").dt.year,
      amount := col "l_extendedprice" * (lit 1.0 - col "l_discount") - col "ps_supplycost" * col "l_quantity"]).groupBy
    ["nation", "o_year"]).agg aggs![sum_profit := (col "amount").sum]
  |>.sort [asc (col "nation"), desc (col "o_year")]

def q10 (t : Tabelas) :=
  let pedidos := ((t.orders.selectCols ["o_orderkey", "o_custkey", "o_orderdate"]).filterE
    (col "o_orderdate" >=. lit (Timestamp.datetime 1993 10 1) &&& col "o_orderdate" <. lit (Timestamp.datetime 1994 1 1))).selectCols
    ["o_orderkey", "o_custkey"]
  let itens := ((t.lineitem.selectCols ["l_orderkey", "l_extendedprice", "l_discount", "l_returnflag"]).filterE
    (col "l_returnflag" ==. lit "R")).join pedidos (leftRight "l_orderkey" "o_orderkey")
  let clientes := t.customer.selectCols ["c_custkey", "c_name", "c_address", "c_nationkey", "c_phone", "c_acctbal", "c_comment"]
  let j := (itens.join clientes (leftRight "o_custkey" "c_custkey")).join t.nation (leftRight "c_nationkey" "n_nationkey")
  ((j.groupBy ["o_custkey", "c_name", "c_acctbal", "c_phone", "n_name", "c_address", "c_comment"]).agg
    aggs![revenue := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum]).select
    sel![c_custkey := col "o_custkey", col "c_name", col "revenue", col "c_acctbal", col "n_name", col "c_address", col "c_phone", col "c_comment"]
  |>.topK 20 [key (col "revenue")]

def q11 (t : Tabelas) (escala : Float) :=
  let forn := ((t.supplier.selectCols ["s_suppkey", "s_nationkey"]).join (t.nation.filterE (col "n_name" ==. lit "GERMANY"))
    (leftRight "s_nationkey" "n_nationkey")).selectCols ["s_suppkey"]
  let v := (t.partsupp.semiJoin forn (leftRight "ps_suppkey" "s_suppkey")).select
    sel![col "ps_partkey", value := col "ps_supplycost" * (col "ps_availqty").cast .float64]
  let minimo := escalar (v.agg aggs![s := (col "value").sum]) * 0.0001 / escala
  ((v.groupBy ["ps_partkey"]).agg aggs![value := (col "value").sum]).filterE (col "value" >. lit minimo)
  |>.sort [desc (col "value")]

def q12 (t : Tabelas) :=
  let itens := ((t.lineitem.selectCols ["l_orderkey", "l_shipmode", "l_shipdate", "l_commitdate", "l_receiptdate"]).filterE
    ((col "l_shipmode").isIn ["MAIL", "SHIP"] &&& col "l_commitdate" <. col "l_receiptdate" &&& col "l_shipdate" <. col "l_commitdate"
      &&& col "l_receiptdate" >=. lit (Timestamp.datetime 1994 1 1) &&& col "l_receiptdate" <. lit (Timestamp.datetime 1995 1 1))).selectCols
    ["l_orderkey", "l_shipmode"]
  let j := (itens.join (t.orders.selectCols ["o_orderkey", "o_orderpriority"]) (leftRight "l_orderkey" "o_orderkey")).select
    sel![col "l_shipmode", alta := ((col "o_orderpriority").isIn ["1-URGENT", "2-HIGH"]).cast .int64]
  (j.groupBy ["l_shipmode"]).agg aggs![high_line_count := (col "alta").sum, low_line_count := (lit (1 : Int64) - col "alta").sum]
  |>.sort [asc (col "l_shipmode")]

def q14 (t : Tabelas) :=
  let vendas := (t.lineitem.selectCols ["l_partkey", "l_extendedprice", "l_discount", "l_shipdate"]).filterE
    (col "l_shipdate" >=. lit (Timestamp.datetime 1995 9 1) &&& col "l_shipdate" <. lit (Timestamp.datetime 1995 10 1))
  let itens := (t.part.selectCols ["p_partkey", "p_type"]).join vendas (leftRight "p_partkey" "l_partkey")
  let v := itens.select sel![promo := (col "p_type").str.startsWith "PROMO",
    volume := col "l_extendedprice" * (lit 1.0 - col "l_discount")]
  (v.agg aggs![p := (when (col "promo") then col "volume" otherwise lit 0.0).sum, total := (col "volume").sum]).select
    sel![promo_revenue := lit 100.0 * col "p" / col "total"]

def q15 (t : Tabelas) :=
  let receita := (((t.lineitem.selectCols ["l_suppkey", "l_extendedprice", "l_discount", "l_shipdate"]).filterE
    (col "l_shipdate" >=. lit (Timestamp.datetime 1996 1 1) &&& col "l_shipdate" <. lit (Timestamp.datetime 1996 4 1))).groupBy
    ["l_suppkey"]).agg aggs![total_revenue := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum]
  let maior := escalar (receita.agg aggs![m := (col "total_revenue").max])
  ((t.supplier.selectCols ["s_suppkey", "s_name", "s_address", "s_phone"]).join
    (receita.filterE (col "total_revenue" ==. lit maior)) (leftRight "s_suppkey" "l_suppkey")).sort [asc (col "s_suppkey")]

def q17 (t : Tabelas) :=
  let pecas := ((t.part.selectCols ["p_partkey", "p_brand", "p_container"]).filterE (col "p_brand" ==. lit "Brand#23" &&& col "p_container" ==. lit "MED BOX")).selectCols ["p_partkey"]
  let itens := (t.lineitem.selectCols ["l_partkey", "l_quantity", "l_extendedprice"]).semiJoin pecas (leftRight "l_partkey" "p_partkey")
  let medias := (itens.groupBy ["l_partkey"]).agg aggs![media := (col "l_quantity").mean]
  (((itens.join medias "l_partkey").filterE (col "l_quantity" <. lit 0.2 * col "media")).agg aggs![s := (col "l_extendedprice").sum]).select
    sel![avg_yearly := col "s" / lit 7.0]

def q18 (t : Tabelas) :=
  let grandes := ((t.lineitem.groupBy ["l_orderkey"]).agg aggs![sum_quantity := (col "l_quantity").sum]).filterE
    (col "sum_quantity" >. 300.0)
  let pedidos := (t.orders.selectCols ["o_orderkey", "o_custkey", "o_orderdate", "o_totalprice"]).join
    grandes (leftRight "o_orderkey" "l_orderkey")
  ((pedidos.join (t.customer.selectCols ["c_custkey", "c_name"]) (leftRight "o_custkey" "c_custkey")).select
    sel![col "c_name", c_custkey := col "o_custkey", col "o_orderkey", col "o_orderdate", col "o_totalprice", col "sum_quantity"]).topK 100
    [key (col "o_totalprice"), key (col "o_orderdate") (reverse := true)]

def q19 (t : Tabelas) :=
  let itens := (t.lineitem.selectCols ["l_partkey", "l_quantity", "l_extendedprice", "l_discount", "l_shipinstruct", "l_shipmode"]).filterE
    ((col "l_shipmode").isIn ["AIR", "AIR REG"] &&& col "l_shipinstruct" ==. lit "DELIVER IN PERSON")
  let j := itens.join (t.part.selectCols ["p_partkey", "p_brand", "p_size", "p_container"]) (leftRight "l_partkey" "p_partkey")
  (j.filterE
    ((col "p_brand" ==. lit "Brand#12" &&& (col "p_container").isIn ["SM CASE", "SM BOX", "SM PACK", "SM PKG"]
        &&& col "l_quantity" >=. 1.0 &&& col "l_quantity" <=. 11.0 &&& col "p_size" >=. 1 &&& col "p_size" <=. 5)
      ||| (col "p_brand" ==. lit "Brand#23" &&& (col "p_container").isIn ["MED BAG", "MED BOX", "MED PKG", "MED PACK"]
        &&& col "l_quantity" >=. 10.0 &&& col "l_quantity" <=. 20.0 &&& col "p_size" >=. 1 &&& col "p_size" <=. 10)
      ||| (col "p_brand" ==. lit "Brand#34" &&& (col "p_container").isIn ["LG CASE", "LG BOX", "LG PACK", "LG PKG"]
        &&& col "l_quantity" >=. 20.0 &&& col "l_quantity" <=. 30.0 &&& col "p_size" >=. 1 &&& col "p_size" <=. 15))).agg
    aggs![revenue := (col "l_extendedprice" * (lit 1.0 - col "l_discount")).sum]

def q20 (t : Tabelas) :=
  let pecas := ((t.part.selectCols ["p_partkey", "p_name"]).filterE ((col "p_name").str.startsWith "forest")).selectCols ["p_partkey"]
  let vendas := (((t.lineitem.selectCols ["l_partkey", "l_suppkey", "l_quantity", "l_shipdate"]).filterE
    (col "l_shipdate" >=. lit (Timestamp.datetime 1994 1 1) &&& col "l_shipdate" <. lit (Timestamp.datetime 1995 1 1))).groupBy
    ["l_partkey", "l_suppkey"]).agg aggs![qtd := (col "l_quantity").sum]
  let sobra := ((((t.partsupp.selectCols ["ps_partkey", "ps_suppkey", "ps_availqty"]).semiJoin pecas (leftRight "ps_partkey" "p_partkey")).join
    vendas (leftRight ["ps_partkey", "ps_suppkey"] ["l_partkey", "l_suppkey"])).filterE
    ((col "ps_availqty").cast .float64 >. lit 0.5 * col "qtd")).selectCols ["ps_suppkey"]
  let canada := t.nation.filterE (col "n_name" ==. lit "CANADA")
  ((((t.supplier.selectCols ["s_suppkey", "s_name", "s_address", "s_nationkey"]).semiJoin canada (leftRight "s_nationkey" "n_nationkey")).semiJoin sobra (leftRight "s_suppkey" "ps_suppkey")).selectCols
    ["s_name", "s_address"]).sort [asc (col "s_name")]

def q21 (t : Tabelas) :=
  let itens := t.lineitem.selectCols ["l_orderkey", "l_suppkey", "l_commitdate", "l_receiptdate"]
  let varios := ((itens.groupBy ["l_orderkey"]).agg aggs![n := (col "l_suppkey").nUnique]).filterE (col "n" >. 1)
  let atrasos := (itens.filterE (col "l_receiptdate" >. col "l_commitdate")).selectCols ["l_orderkey", "l_suppkey"]
  let so_um := ((atrasos.groupBy ["l_orderkey"]).agg aggs![n := (col "l_suppkey").nUnique]).filterE (col "n" ==. 1)
  let forn := (t.supplier.selectCols ["s_suppkey", "s_name", "s_nationkey"]).semiJoin
    (t.nation.filterE (col "n_name" ==. lit "SAUDI ARABIA")) (leftRight "s_nationkey" "n_nationkey")
  let falhos := ((t.orders.selectCols ["o_orderkey", "o_orderstatus"]).filterE (col "o_orderstatus" ==. lit "F")).selectCols ["o_orderkey"]
  let j := (atrasos.join (forn.selectCols ["s_suppkey", "s_name"]) (leftRight "l_suppkey" "s_suppkey")).semiJoin falhos
    (leftRight "l_orderkey" "o_orderkey")
  (((j.semiJoin varios "l_orderkey").semiJoin so_um "l_orderkey").groupBy ["s_name"]).agg aggs![numwait := len]
  |>.topK 100 [key (col "numwait"), key (col "s_name") (reverse := true)]

def q22 (t : Tabelas) :=
  let c := ((t.customer.selectCols ["c_custkey", "c_phone", "c_acctbal"]).select
    sel![col "c_custkey", cntrycode := (col "c_phone").str.slice 0 (some 2), col "c_acctbal"]).filterE
    ((col "cntrycode").isIn ["13", "31", "23", "29", "30", "18", "17"])
  let media := escalar ((c.filterE (col "c_acctbal" >. 0.0)).agg aggs![m := (col "c_acctbal").mean])
  (((c.filterE (col "c_acctbal" >. lit media)).antiJoin (t.orders.selectCols ["o_custkey"]) (leftRight "c_custkey" "o_custkey")).groupBy
    ["cntrycode"]).agg aggs![numcust := len, totacctbal := (col "c_acctbal").sum]
  |>.sort [asc (col "cntrycode")]

def main (args : List String) : IO UInt32 := do
  let pasta :: tam :: resto := args | IO.eprintln "uso: api-bench tpch PASTA sf1 [reps]"; return 2
  let reps := (resto.head?.bind String.toNat?).getD 5
  let escala := ((tam.drop 2).toNat?.getD 1).toFloat
  let arq := fun (nm : String) => s!"{pasta}/{tam}/{nm}.parquet"
  let t : Tabelas := {
    region := ← Parquet.read _ (arq "region"), nation := ← Parquet.read _ (arq "nation")
    supplier := ← Parquet.read _ (arq "supplier"), customer := ← Parquet.read _ (arq "customer")
    part := ← Parquet.read _ (arq "part"), partsupp := ← Parquet.read _ (arq "partsupp")
    orders := ← Parquet.read _ (arq "orders"), lineitem := ← Parquet.read _ (arq "lineitem") }
  medirModosDF "tpch_q1" reps [("eager", fun _ => q1 (t.lineitem.selectCols ["l_returnflag", "l_linestatus", "l_quantity", "l_extendedprice", "l_discount", "l_tax", "l_shipdate"])),
    ("lazy", fun _ => (q1Plano (t.lineitem.selectCols ["l_returnflag", "l_linestatus", "l_quantity", "l_extendedprice", "l_discount", "l_tax", "l_shipdate"]).lazy).run)] (somaF "sum_charge")
  medirDF "tpch_q2" reps (fun _ => q2 t) (somaF "s_acctbal")
  medirDF "tpch_q3" reps (fun _ => q3 t) (somaF "revenue")
  medirDF "tpch_q4" reps (fun _ => q4 t) (somaI "order_count")
  medirDF "tpch_q5" reps (fun _ => q5 t) (somaF "revenue")
  medirModosDF "tpch_q6" reps [("eager", fun _ => q6 (t.lineitem.selectCols ["l_shipdate", "l_discount", "l_quantity", "l_extendedprice"])),
    ("lazy", fun _ => (q6Plano (t.lineitem.selectCols ["l_shipdate", "l_discount", "l_quantity", "l_extendedprice"]).lazy).run)] (somaF "revenue")
  medirTeto "tpch_q6" reps (fun _ => q6Teto t 16) (fun r => (1, r.sum))
  medirDF "tpch_q7" reps (fun _ => q7 t) (somaF "revenue")
  medirDF "tpch_q8" reps (fun _ => q8 t) (somaF "mkt_share")
  medirDF "tpch_q9" reps (fun _ => q9 t) (somaF "sum_profit")
  medirDF "tpch_q10" reps (fun _ => q10 t) (somaF "revenue")
  medirDF "tpch_q11" reps (fun _ => q11 t escala) (somaF "value")
  medirDF "tpch_q12" reps (fun _ => q12 t) (somaI "high_line_count")
  medirDF "tpch_q14" reps (fun _ => q14 t) (somaF "promo_revenue")
  medirDF "tpch_q15" reps (fun _ => q15 t) (somaF "total_revenue")
  medirDF "tpch_q17" reps (fun _ => q17 t) (somaF "avg_yearly")
  medirDF "tpch_q18" reps (fun _ => q18 t) (somaF "o_totalprice")
  medirDF "tpch_q19" reps (fun _ => q19 t) (somaF "revenue")
  medirDF "tpch_q20" reps (fun _ => q20 t) (fun d => (d.nrows, 0))
  medirDF "tpch_q21" reps (fun _ => q21 t) (somaI "numwait")
  medirDF "tpch_q22" reps (fun _ => q22 t) (somaF "totacctbal")
  if (← pedida "tpch_scan_q1") || (← pedida "tpch_scan_q6") then
    let bs ← IO.FS.readBinFile (arq "lineitem")
    lidoDF "tpch_scan_q1" reps (doArquivo bs (some q1Filtro.mayPass) q1 q1Plano id) (somaF "sum_charge")
    lidoDF "tpch_scan_q6" reps (doArquivo bs (some q6Filtro.mayPass) q6 q6Plano id) (somaF "revenue")
  return 0

end Tpch
