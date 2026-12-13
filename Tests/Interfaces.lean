import Tabulean
open Tabulean DataFrame

/-! Testes da frente Interfaces: `concat`, gravação, `drop_nulls`, `with_row_index`, `.str`.
Os valores esperados foram calculados com o polars 2.2.0.

`lake build interfaces && .lake/build/bin/interfaces [pasta de saída]` grava `interfaces.parquet` na pasta
(padrão: `.lake/interfaces`). -/

def colOf (t : DType) (xs : List (Option t.Val)) (h : xs.length * 8 < USize.size := by frame_small) :
    Column t xs.length := Column.ofFn xs.length (fun i => xs[i]) h

def rows {σ : Schema} (df : DataFrame σ) : List (List String) := df.toRows.map Row.toStrings

def check (nome : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "ok    " else "FALHOU"} {nome}"
  return ok

/-- Confere as linhas e, se diferirem, mostra o que veio. -/
def checkRows {σ : Schema} (nome : String) (df : DataFrame σ) (esperado : List (List String)) : IO Bool := do
  let r := rows df
  unless r == esperado do IO.println s!"       veio {r}"
  check nome (r == esperado)

abbrev A : Schema := [("a", .int64), ("s", .utf8), ("x", .float64)]

def d1 : DataFrame A :=
  { nrows := 3, small := by frame_small,
    cols := .cons "a" (colOf .int64 [some 1, none, some 3]) (.cons "s" (colOf .utf8 [some "x", some "ação", none])
      (.cons "x" (colOf .float64 [some 1.5, some 2.5, some (0.0 / 0.0)]) .nil)) }

/-! ## Conferido na compilação -/

-- `concat` é a concatenação das linhas
example (a b c : DataFrame A) (h : ([a, b, c].map nrows).sum ≤ maxRows) :
    (concat [a, b, c]).toRows = a.toRows ++ b.toRows ++ c.toRows := by
  simp [toRows_concat _ h]

-- schemas diferentes não compilam
/-- error: failed to synthesize instance of type class -/
#guard_msgs (error, substring := true) in
example := concat [d1, d1.rename "a" "b"]

-- gravar com nomes repetidos não compila
/-- error: há nomes de coluna repetidos -/
#guard_msgs (error, substring := true) in
example := (d1.withColumn "a" (d1.col "a")).writeParquet "x.parquet"

/-- error: há nomes de coluna repetidos -/
#guard_msgs (error, substring := true) in
example := d1.withRowIndex "a"

-- a coluna nova é vista pelas expressões
def comIndice := d1.withRowIndex.filterE (col "index" >. 0 &&& col "a" >. 1)

#print axioms DataFrame.toRows_concat
#print axioms DataFrame.writeBytes_eq
#print axioms DataFrame.toRows_dropNulls
#print axioms DataFrame.toRows_withRowIndex

/-! ## Execução -/

def basico (dir : System.FilePath) : IO Bool := do
  let mut ok := true
  let r1 := rows d1
  ok := (← checkRows "concat de 3" (concat [d1, d1.slice 1 1, d1]) (r1 ++ (r1.drop 1).take 1 ++ r1)) && ok
  ok := (← checkRows "concat vazio" (concat ([] : List (DataFrame A))) []) && ok
  ok := (← checkRows "concat com frames vazios" (concat [d1.slice 0 0, d1, d1.slice 0 0]) r1) && ok
  -- 1..40 pedaços de tamanhos variados (inclui 0) refazem o frame
  let grande := concat (List.replicate 50 d1)
  let mut ruins := 0
  for k in [1:41] do
    let ps := (List.range (150 / k + 1)).map fun i => grande.slice (i * k) k
    if rows (concat ps) != rows grande then ruins := ruins + 1
  ok := (← check s!"concat dos pedaços refaz o frame ({ruins} falhas em 40)" (ruins == 0)) && ok
  -- gravação
  IO.FS.createDirAll dir
  let p := dir / "interfaces.parquet"
  for c in [Parquet.Codec.uncompressed, .snappy] do
    grande.writeParquet p { codec := c, rowGroupRows := 64 }
    ok := (← checkRows s!"writeParquet e leitura, {repr c}" (← Parquet.read A p) (rows grande)) && ok
    ok := (← checkRows s!"concat de readChunks = read, {repr c}" (concat (← Parquet.readChunks A p).toList) (rows grande)) && ok
  -- drop_nulls (NaN não é nulo)
  ok := (← checkRows "dropNulls" d1.dropNulls [["1", "x", "1.500000"]]) && ok
  ok := (← checkRows "dropNullsIn" (d1.dropNullsIn ["s"]) (r1.take 2)) && ok
  ok := (← checkRows "dropNullsIn []" (d1.dropNullsIn []) r1) && ok
  ok := (← checkRows "dropNulls guarda NaN" ((d1.selectCols ["x"]).dropNulls) [["1.500000"], ["2.500000"], ["NaN"]]) && ok
  -- with_row_index
  ok := (← checkRows "withRowIndex" ((d1.withRowIndex "i" (offset := 5)).selectCols ["i", "a"])
    [["5", "1"], ["6", "null"], ["7", "3"]]) && ok
  ok := (← checkRows "withRowIndex em expressão" (comIndice.selectCols ["index"]) [["2"]]) && ok
  return ok

/-! ## Texto -/

abbrev S : Schema := [("s", .utf8)]

def ds : DataFrame S :=
  { nrows := 7, small := by frame_small,
    cols := .cons "s" (colOf .utf8 [some "Ação", some "ß İ Σ ΑΣ", some "", none, some "a.c", some "abc", some "Éa😀b"]) .nil }

/-- Uma coluna só, como lista de textos. -/
def col1 {nm : String} {t : DType} (df : DataFrame [(nm, t)]) : List String := (rows df).flatten

def checkCol (nome : String) {nm : String} {t : DType} (df : DataFrame [(nm, t)]) (esperado : List String) : IO Bool := do
  unless col1 df == esperado do IO.println s!"       veio {col1 df}"
  check nome (col1 df == esperado)

def texto : IO Bool := do
  let mut ok := true
  ok := (← checkCol "str.lenChars" (ds.select sel![n := (col "s").str.lenChars])
    ["4", "8", "0", "null", "3", "3", "4"]) && ok
  ok := (← checkCol "str.contains é literal" (ds.select sel![b := (col "s").str.contains "a.c"])
    ["false", "false", "false", "null", "true", "false", "false"]) && ok
  ok := (← checkCol "str.contains vazio" (ds.select sel![b := (col "s").str.contains ""])
    ["true", "true", "true", "null", "true", "true", "true"]) && ok
  ok := (← checkCol "str.contains acento, em filtro" (ds.filterE ((col "s").str.contains "çã")) ["Ação"]) && ok
  ok := (← checkRows "literal de texto em filtro" (d1.filterE (col "s" ==. lit "ação")) [["null", "ação", "2.500000"]]) && ok
  ok := (← checkRows "sort por utf8" ((d1.sort [desc (col "s") (nullsLast := true)]).selectCols ["s"]) [["x"], ["ação"], ["null"]]) && ok
  ok := (← check "explain de .str" ((ds.lazy.filter ((col "s").str.contains "a")).explain.startsWith
    "FILTER col(\"s\").str.contains[\"a\"]()")) && ok
  return ok

#print axioms StrExpr.eval_contains

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head?.getD ".lake/interfaces"
  let mut ok ← basico dir
  ok := (← texto) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
