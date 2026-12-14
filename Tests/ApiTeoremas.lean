import Tabulean
open Tabulean DataFrame

/-! # Teoremas sobre dados, de ponta a ponta (exemplo NY taxi)

Três níveis (veja `arquitetura-dataframes.md`, "Teoremas sobre os dados"):
1. teoremas sobre pipelines, para qualquer entrada (só o kernel do Lean é confiado);
2. fatos sobre um dataset concreto, checados em runtime (`Checked.expr?`; kernel + compilador);
3. propagação dos fatos do nível 2 pelo pipeline, sem rechecar (lemas do nível 1).

`lake build api-teoremas && .lake/build/bin/api-teoremas testdata/taxi.parquet testdata/zones.parquet` -/

abbrev Taxi : Schema :=
  [("VendorID", .int64), ("passenger_count", .int64), ("fare_amount", .float64),
   ("tip_amount", .float64), ("PULocationID", .int64), ("store_and_fwd", .bool)]

abbrev Zones : Schema := [("PULocationID", .int64), ("borough", .int64)]

/-! ## Nível 1: teoremas sobre o pipeline, para qualquer dataframe -/

/-- Tarifa não negativa. -/
def tarifaOk : Expr Taxi .bool := col "fare_amount" >=. 0.0

/-- Corrida com passageiro. -/
def temPassageiro : Expr Taxi .bool := col "passenger_count" >. 0

/-- O pipeline: corridas com passageiro, as mais caras primeiro, top 100. -/
def topCorridas (df : DataFrame Taxi) : DataFrame Taxi :=
  df.filterE temPassageiro |>.sort [desc (col "fare_amount"), asc (col "VendorID")] |>.head' 100

/-- **O pipeline preserva "tarifa ≥ 0"**: se vale na entrada, vale na saída. -/
theorem topCorridas_preserva (df : DataFrame Taxi) (h : AllRows df tarifaOk.holds) :
    AllRows (topCorridas df) tarifaOk.holds :=
  ((h.filterE _).sort _).head' _

/-- **O pipeline estabelece "tem passageiro"** (o filtro estabelece, sort/head preservam). -/
theorem topCorridas_passageiro (df : DataFrame Taxi) : AllRows (topCorridas df) temPassageiro.holds :=
  ((allRows_filterE _ _).sort _).head' _

/-- Semântica do pipeline em listas: é exatamente filtrar, ordenar (estável) e cortar. -/
theorem topCorridas_spec (df : DataFrame Taxi) :
    (topCorridas df).toRows =
      ((df.toRows.filter temPassageiro.holds).mergeSort
        (SortKey.leRows [desc (col "fare_amount"), asc (col "VendorID")])).take 100 := by
  simp only [topCorridas, toRows_head', toRows_sort, toRows_filterE]

/-- No máximo 100 linhas, e nunca mais do que a entrada. -/
theorem topCorridas_nrows (df : DataFrame Taxi) : (topCorridas df).nrows ≤ min 100 df.nrows := by
  rw [← length_toRows, topCorridas_spec, List.length_take, List.length_mergeSort]
  have := List.length_filter_le temPassageiro.holds df.toRows
  rw [length_toRows] at this
  omega

/-- **Conservação de passageiros no `group_by`**: a soma, sobre as zonas, dos passageiros por
zona é o total de passageiros (aritmética `Int64` exata). -/
theorem passageiros_conservados (df : DataFrame Taxi) :
    (((df.groupBy ["PULocationID"]).agg aggs![total := (col "passenger_count").sum]).toRows.map
        (fun r => r.2.1.getD 0)).foldr (· + ·) 0
      = sumVals (t := .int64) (df.toRows.map (col "passenger_count" : Expr Taxi .int64).eval) :=
  GroupBy.agg_sum_total (df.groupBy ["PULocationID"]) "total" (col "passenger_count")

/-- **Contagem**: somando `len` por zona dá o número de corridas. -/
theorem corridas_por_zona (df : DataFrame Taxi) :
    (((df.groupBy ["PULocationID"]).agg aggs![n := len]).toRows.map (fun r => r.2.1.getD 0)).foldr (· + ·) 0
      = Int64.ofNat df.nrows :=
  GroupBy.agg_len_total (df.groupBy ["PULocationID"]) "n"

/-- **Left join com tabela de zonas de chave única não duplica corridas.** -/
theorem join_zonas_preserva (df : DataFrame Taxi) (zs : DataFrame Zones) (h : zs.KeyUnique "PULocationID") :
    (df.join zs "PULocationID" (how := .left)).nrows = df.nrows :=
  nrows_join_left df zs "PULocationID" h

/-- Um plano lazy e seu otimizado têm a mesma semântica (instância do teorema geral). -/
def planoTaxi (df : DataFrame Taxi) :=
  df.lazy
    |>.withColumns sel![total := col "fare_amount" + col "tip_amount"]
    |>.filter (col "fare_amount" >. 30.0)
    |>.filter (col "PULocationID" <. 5)

theorem planoTaxi_otimizado (df : DataFrame Taxi) :
    ((planoTaxi df).run).toRows = ((planoTaxi df).run (opt := false)).toRows := by
  rw [Plan.toRows_run, Plan.toRows_run]

/-- E o plano otimizado tem os filtros fundidos *abaixo* do `with_columns` (checado por `rfl`
na forma do plano: a regra `pushFilter` disparou). -/
example (df : DataFrame Taxi) :
    ∃ (e : Expr Taxi .bool) (es : Exprs Taxi [("total", .float64)]) (U : Upsert _ _ _),
      (planoTaxi df).optimize = .withCols (.filter (.scan df) e) es U :=
  ⟨_, _, _, rfl⟩

#print axioms topCorridas_preserva
#print axioms topCorridas_spec
#print axioms passageiros_conservados
#print axioms corridas_por_zona
#print axioms join_zonas_preserva
#print axioms planoTaxi_otimizado
#print axioms Tabulean.Plan.denote_optimize
#print axioms Tabulean.Expr.get_evalCol
#print axioms Tabulean.Expr.get_evalColT
#print axioms Tabulean.DataFrame.filterE_eq_filter

/-! ## Níveis 2 e 3: um dataset concreto checado, e a evidência propagada -/

/-- Passageiros nulos ou entre 0 e 6. -/
def passageirosValidos : Expr Taxi .bool :=
  (col "passenger_count").isNull ||| (col "passenger_count" >=. 0 &&& col "passenger_count" <=. 6)

def main (args : List String) : IO UInt32 := do
  let [taxiPath, zonesPath] := args | IO.eprintln "uso: api-teoremas taxi.parquet zones.parquet"; return 2
  let df ← Parquet.read Taxi taxiPath
  let zones ← Parquet.read Zones zonesPath
  -- Nível 2: checagem em runtime (Decidable) produz a evidência.
  let some c := Checked.expr? df passageirosValidos
    | IO.println "dado inválido: passenger_count fora de [0, 6]"; return 1
  IO.println s!"checado: {df.nrows} linhas com passageiros válidos"
  -- "tarifa ≥ 0" não vale nos dados brutos (há estornos):
  match Checked.expr? df tarifaOk with
  | some _ => IO.println "todas as tarifas ≥ 0"
  | none => IO.println "há tarifas negativas (estornos) — como esperado"
  -- Nível 3: a evidência atravessa filtro e ordenação sem rechecar (O(1)).
  let c2 : Checked Taxi (AllRows · passageirosValidos.holds) :=
    (c.filterE temPassageiro).sort [desc (col "fare_amount")]
  -- E o filtro *estabelece* tarifa ≥ 0, por construção:
  let limpo : Checked Taxi (AllRows · tarifaOk.holds) := ⟨c2.1.filterE tarifaOk, allRows_filterE _ _⟩
  IO.println s!"limpo: {limpo.1.nrows} linhas; evidências: passageiros válidos (propagada), tarifa ≥ 0 (por construção)"
  IO.println (limpo.1.head' 5).show'
  -- Chave única nas zonas: checada em runtime, com prova; o teorema do join usa a evidência.
  let some z := Checked.keyUnique? zones "PULocationID"
    | IO.println "zonas: chave repetida"; return 1
  let j := df.join z.1 "PULocationID" (how := .left)
  have _hj : j.nrows = df.nrows := join_zonas_preserva df z.1 z.2
  IO.println s!"left join com zonas (chave única checada): {df.nrows} → {j.nrows} linhas (garantido pelo teorema)"
  return 0
