import Tabulean
open Tabulean DataFrame

/-! Testes da frente Interfaces: `concat`, gravação, `drop_nulls`, `with_row_index`, `.str`, `.dt`, janelas, `scanParquet` e contratos.
Os valores esperados foram calculados com o polars 2.2.0.

`lake build interfaces && .lake/build/bin/interfaces` grava `interfaces.parquet` na pasta
`.lake/interfaces`. Os argumentos que `scripts/check.sh` passa a todos os testes são ignorados. -/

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

/-- Soma de verificação das minúsculas de todos os caracteres. O valor esperado foi calculado com o
`str.to_lowercase` do polars (só `İ`, que lá vira dois caracteres, foi trocado por `i`). -/
def somaMinusculas : UInt64 := Id.run do
  let mut h : UInt64 := 0
  for n in [0:0x110000] do
    if n < 0xD800 || 0xE000 ≤ n then h := h * 31 + (lowerChar (Char.ofNat n)).val.toUInt64
  return h

/-- O mesmo para as maiúsculas, com todos os caracteres de cada resultado, como no `str.to_uppercase` do polars. -/
def somaMaiusculas : UInt64 := Id.run do
  let mut h : UInt64 := 0
  for n in [0:0x110000] do
    if n < 0xD800 || 0xE000 ≤ n then
      for c in upperChars (Char.ofNat n) do h := h * 31 + c.val.toUInt64
  return h

def texto : IO Bool := do
  let mut ok := true
  ok := (← checkCol "str.lenChars" (ds.select sel![n := (col "s").str.lenChars])
    ["4", "8", "0", "null", "3", "3", "4"]) && ok
  ok := (← checkCol "str.lenBytes" (ds.select sel![n := (col "s").str.lenBytes])
    ["6", "13", "0", "null", "3", "3", "8"]) && ok
  for (p, e) in [("a", ["false", "false", "false", "null", "true", "true", "false"]),
      ("", ["true", "true", "true", "null", "true", "true", "true"]),
      ("Éa", ["false", "false", "false", "null", "false", "false", "true"])] do
    ok := (← checkCol s!"str.startsWith {p.quote}" (ds.select sel![b := (col "s").str.startsWith p]) e) && ok
  for (p, e) in [("ão", ["true", "false", "false", "null", "false", "false", "false"]),
      ("", ["true", "true", "true", "null", "true", "true", "true"]),
      ("c", ["false", "false", "false", "null", "true", "true", "false"])] do
    ok := (← checkCol s!"str.endsWith {p.quote}" (ds.select sel![b := (col "s").str.endsWith p]) e) && ok
  let fatias : List (Int × Option Nat × List String) := [
    (1, none, ["ção", " İ Σ ΑΣ", "", "null", ".c", "bc", "a😀b"]),
    (1, some 2, ["çã", " İ", "", "null", ".c", "bc", "a😀"]),
    (-2, none, ["ão", "ΑΣ", "", "null", ".c", "bc", "😀b"]),
    (-2, some 1, ["ã", "Α", "", "null", ".", "b", "😀"]),
    (-3, some 2, ["çã", " Α", "", "null", "a.", "ab", "a😀"]),
    (0, some 0, ["", "", "", "null", "", "", ""]),
    (9, none, ["", "", "", "null", "", "", ""]),
    (-10, some 8, ["Aç", "ß İ Σ ", "", "null", "a", "a", "Éa"]),
    (-4, some 2, ["Aç", "Σ ", "", "null", "a", "a", "Éa"])]
  for (o, n, e) in fatias do
    ok := (← checkCol s!"str.slice {o} {n}" (ds.select sel![f := (col "s").str.slice o n]) e) && ok
  -- no polars, `Σ` no fim da palavra vira `ς` e `İ` vira dois caracteres
  ok := (← checkCol "str.toLowercase" (ds.select sel![m := (col "s").str.toLowercase])
    ["ação", "ß i σ ασ", "", "null", "a.c", "abc", "éa😀b"]) && ok
  ok := (← check "toLowercase em todos os caracteres" (somaMinusculas == 12519783090209140203)) && ok
  ok := (← checkCol "str.toUppercase" (ds.select sel![m := (col "s").str.toUppercase]) ["AÇÃO", "SS İ Σ ΑΣ", "", "null", "A.C", "ABC", "ÉA😀B"]) && ok
  ok := (← check "toUppercase em todos os caracteres" (somaMaiusculas == 3427389144985499900)) && ok
  -- os mesmos caracteres numa coluna: 1087 linhas de 1025, pelos bytes
  let todos : Column .utf8 1087 := Column.ofFnDense (t := .utf8) 1087 (fun i =>
    String.ofList ((List.range 1025).map fun k => Char.ofNat (i.val * 1025 + k))) (by have := USize.le_size; omega)
  let dt : DataFrame [("s", .utf8)] := { nrows := 1087, cols := .cons "s" todos .nil, small := by have := USize.le_size; omega }
  ok := (← check "toLowercase em todos os caracteres, pelos bytes"
    (((StrBuf.text? todos.data).bind (StrKern.lower? · (by have := USize.le_size; omega))).isSome &&
      (dt.select sel![m := (col "s").str.toLowercase]).toRows.map (·.1) == dt.toRows.map (·.1.map fun x : String => x.map lowerChar))) && ok
  ok := (← check "toUppercase em todos os caracteres, pelos bytes"
    (((StrBuf.text? todos.data).bind (StrKern.upper? · (by have := USize.le_size; omega))).isSome &&
      (dt.select sel![m := (col "s").str.toUppercase]).toRows.map (·.1) ==
        dt.toRows.map (·.1.map fun x : String => String.ofList (x.toList.flatMap upperChars)))) && ok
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

def dtr : DataFrame S :=
  { nrows := 8, small := by frame_small,
    cols := .cons "s" (colOf .utf8 [some "aaa", some "abcabc", some "ÉaÉ", some "ação, ação", some "", none, some "é€é€é", some "xaax"]) .nil }

/-- `.str.replace` e `.str.replace_all` com `literal=True`, contra o polars. -/
def trocas : IO Bool := do
  let mut ok := true
  let c := (col "s" : Expr S .utf8).str
  let casos : List (String × Expr S .utf8 × List String) := [
    ("replaceAll 'a' '-'", c.replaceAll "a" "-", ["---", "-bc-bc", "É-É", "-ção, -ção", "", "null", "é€é€é", "x--x"]),
    ("replace 'a' '-'", c.replace "a" "-", ["-aa", "-bcabc", "É-É", "-ção, ação", "", "null", "é€é€é", "x-ax"]),
    ("replace 'a' '-' 2", c.replace "a" "-" (2), ["--a", "-bc-bc", "É-É", "-ção, -ção", "", "null", "é€é€é", "x--x"]),
    ("replace 'a' '-' 0", c.replace "a" "-" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'a' '-' -1", c.replace "a" "-" (-1), ["---", "-bc-bc", "É-É", "-ção, -ção", "", "null", "é€é€é", "x--x"]),
    ("replaceAll 'aa' 'b'", c.replaceAll "aa" "b", ["ba", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xbx"]),
    ("replace 'aa' 'b'", c.replace "aa" "b", ["ba", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xbx"]),
    ("replace 'aa' 'b' 2", c.replace "aa" "b" (2), ["ba", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xbx"]),
    ("replace 'aa' 'b' 0", c.replace "aa" "b" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'aa' 'b' -1", c.replace "aa" "b" (-1), ["ba", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xbx"]),
    ("replaceAll 'ação' 'x'", c.replaceAll "ação" "x", ["aaa", "abcabc", "ÉaÉ", "x, x", "", "null", "é€é€é", "xaax"]),
    ("replace 'ação' 'x'", c.replace "ação" "x", ["aaa", "abcabc", "ÉaÉ", "x, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'ação' 'x' 2", c.replace "ação" "x" (2), ["aaa", "abcabc", "ÉaÉ", "x, x", "", "null", "é€é€é", "xaax"]),
    ("replace 'ação' 'x' 0", c.replace "ação" "x" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'ação' 'x' -1", c.replace "ação" "x" (-1), ["aaa", "abcabc", "ÉaÉ", "x, x", "", "null", "é€é€é", "xaax"]),
    ("replaceAll 'é' 'éé'", c.replaceAll "é" "éé", ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "éé€éé€éé", "xaax"]),
    ("replace 'é' 'éé'", c.replace "é" "éé", ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "éé€é€é", "xaax"]),
    ("replace 'é' 'éé' 2", c.replace "é" "éé" (2), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "éé€éé€é", "xaax"]),
    ("replace 'é' 'éé' 0", c.replace "é" "éé" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'é' 'éé' -1", c.replace "é" "éé" (-1), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "éé€éé€éé", "xaax"]),
    ("replaceAll 'a' ''", c.replaceAll "a" "", ["", "bcbc", "ÉÉ", "ção, ção", "", "null", "é€é€é", "xx"]),
    ("replace 'a' ''", c.replace "a" "", ["aa", "bcabc", "ÉÉ", "ção, ação", "", "null", "é€é€é", "xax"]),
    ("replace 'a' '' 2", c.replace "a" "" (2), ["a", "bcbc", "ÉÉ", "ção, ção", "", "null", "é€é€é", "xx"]),
    ("replace 'a' '' 0", c.replace "a" "" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'a' '' -1", c.replace "a" "" (-1), ["", "bcbc", "ÉÉ", "ção, ção", "", "null", "é€é€é", "xx"]),
    ("replaceAll '' '-'", c.replaceAll "" "-", ["-a-a-a-", "-a-b-c-a-b-c-", "-É-a-É-", "-a-ç-ã-o-,- -a-ç-ã-o-", "-", "null", "-é-€-é-€-é-", "-x-a-a-x-"]),
    ("replace '' '-'", c.replace "" "-", ["-aaa", "-abcabc", "-ÉaÉ", "-ação, ação", "-", "null", "-é€é€é", "-xaax"]),
    ("replace '' '-' 2", c.replace "" "-" (2), ["-a-aa", "-a-bcabc", "-É-aÉ", "-a-ção, ação", "-", "null", "-é-€é€é", "-x-aax"]),
    ("replace '' '-' 0", c.replace "" "-" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace '' '-' -1", c.replace "" "-" (-1), ["-a-a-a-", "-a-b-c-a-b-c-", "-É-a-É-", "-a-ç-ã-o-,- -a-ç-ã-o-", "-", "null", "-é-€-é-€-é-", "-x-a-a-x-"]),
    ("replaceAll 'É' '$0'", c.replaceAll "É" "$0", ["aaa", "abcabc", "$0a$0", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'É' '$0'", c.replace "É" "$0", ["aaa", "abcabc", "$0aÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'É' '$0' 2", c.replace "É" "$0" (2), ["aaa", "abcabc", "$0a$0", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'É' '$0' 0", c.replace "É" "$0" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'É' '$0' -1", c.replace "É" "$0" (-1), ["aaa", "abcabc", "$0a$0", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replaceAll 'zz' 'q'", c.replaceAll "zz" "q", ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'zz' 'q'", c.replace "zz" "q", ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'zz' 'q' 2", c.replace "zz" "q" (2), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'zz' 'q' 0", c.replace "zz" "q" (0), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"]),
    ("replace 'zz' 'q' -1", c.replace "zz" "q" (-1), ["aaa", "abcabc", "ÉaÉ", "ação, ação", "", "null", "é€é€é", "xaax"])]
  for (nome, e, esperado) in casos do
    ok := (← checkCol s!"str.{nome}" (dtr.select sel![x := e]) esperado) && ok
  return ok

def dc : DataFrame S :=
  { nrows := 10, small := by frame_small,
    cols := .cons "s" (colOf .utf8 [some "  ab  ", some "\u0009ação\u000a", some "\u00a0x\u3000", some "", none, some "aaa", some "abcabc", some "ÉaÉ", some "xxaxbxx", some "\u200b \u0085"]) .nil }

/-- `.str` que recorta as pontas, contra o polars. O conjunto de espaços em branco foi conferido nos 1 112 064 caracteres. -/
def recortes : IO Bool := do
  let mut ok := true
  let c := (col "s" : Expr S .utf8).str
  let casos : List (String × Expr S .utf8 × List String) := [
    ("stripChars", c.stripChars, ["ab", "ação", "x", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b"]),
    ("stripChars ''", c.stripChars "", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripChars 'ab'", c.stripChars "ab", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "", "cabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripChars 'É x'", c.stripChars "É x", ["ab", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "a", "axb", "\u200b \u0085"]),
    ("stripCharsStart", c.stripCharsStart, ["ab  ", "ação\u000a", "x\u3000", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripCharsStart 'xÉ'", c.stripCharsStart "xÉ", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "aÉ", "axbxx", "\u200b \u0085"]),
    ("stripCharsEnd", c.stripCharsEnd, ["  ab", "\u0009ação", "\u00a0x", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b"]),
    ("stripCharsEnd 'xÉ'", c.stripCharsEnd "xÉ", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "Éa", "xxaxb", "\u200b \u0085"]),
    ("stripPrefix 'a'", c.stripPrefix "a", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aa", "bcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripPrefix ''", c.stripPrefix "", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripPrefix 'Éa'", c.stripPrefix "Éa", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "É", "xxaxbxx", "\u200b \u0085"]),
    ("stripSuffix 'bc'", c.stripSuffix "bc", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abca", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("stripSuffix 'aÉ'", c.stripSuffix "aÉ", ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "É", "xxaxbxx", "\u200b \u0085"]),
    ("head 0", c.head 0, ["", "", "", "", "null", "", "", "", "", ""]),
    ("head 2", c.head 2, ["  ", "\u0009a", "\u00a0x", "", "null", "aa", "ab", "Éa", "xx", "\u200b "]),
    ("head (-2)", c.head (-2), ["  ab", "\u0009açã", "\u00a0", "", "null", "a", "abca", "É", "xxaxb", "\u200b"]),
    ("head 9", c.head 9, ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("head (-9)", c.head (-9), ["", "", "", "", "null", "", "", "", "", ""]),
    ("tail 0", c.tail 0, ["", "", "", "", "null", "", "", "", "", ""]),
    ("tail 2", c.tail 2, ["  ", "o\u000a", "x\u3000", "", "null", "aa", "bc", "aÉ", "xx", " \u0085"]),
    ("tail (-2)", c.tail (-2), ["ab  ", "ção\u000a", "\u3000", "", "null", "a", "cabc", "É", "axbxx", "\u0085"]),
    ("tail 9", c.tail 9, ["  ab  ", "\u0009ação\u000a", "\u00a0x\u3000", "", "null", "aaa", "abcabc", "ÉaÉ", "xxaxbxx", "\u200b \u0085"]),
    ("tail (-9)", c.tail (-9), ["", "", "", "", "null", "", "", "", "", ""])]
  for (nome, e, esperado) in casos do
    ok := (← checkCol s!"str.{nome}" (dc.select sel![x := e]) esperado) && ok
  return ok

/-! ## Data -/

abbrev T : Schema := [("t", .timestamp)]

def micros : List (Option Int) :=
  [some 0, some (-1), some (-86400000001), some 951782400000000, some 1709164799999999, some 1735603200000000,
   some 1735689599999999, none, some (-62135596800000000), some 1483228800000000]

def dt : DataFrame T :=
  { nrows := 10, small := by frame_small,
    cols := .cons "t" (colOf .timestamp (micros.map (·.map fun x => ⟨Int64.ofInt x⟩))) .nil }

-- datas e horas que não existem não compilam
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Timestamp.datetime 2023 13 1
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Timestamp.datetime 2023 2 29
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Timestamp.datetime 2023 1 0
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Timestamp.datetime 2023 1 1 24
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Timestamp.datetime 300000 1 1

/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := TimestampMs.datetime 2023 2 29
/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := TimestampNs.datetime 2262 4 12

/-- error: data ou hora inválida -/
#guard_msgs (error, substring := true) in
example := Time.hms 24 0 0
example : (Time.hms 23 59 59 999999999).InDay := by decide

-- horas não se somam nem se comparam com instantes, e não têm data
abbrev Horas : Schema := [("d", .date), ("t", .time), ("ts", .timestamp)]
#guard_msgs (drop error) in
#check_failure ((col "t" : Expr Horas .time) + (col "t" : Expr Horas .time))
#guard_msgs (drop error) in
#check_failure ((col "t" : Expr Horas .time) ==. (col "ts" : Expr Horas .timestamp))
#guard_msgs (drop error) in
#check_failure (col "t" : Expr Horas .time).dt.year

def horas : IO Bool := do
  let df : DataFrame Horas :=
    { nrows := 3, small := by frame_small,
      cols := .cons "d" (colOf .date [some (Date.ymd 2024 2 29), some (Date.ymd 1969 12 31), none])
        (.cons "t" (colOf .time [some (Time.hms 9 30 0 1500), some (Time.hms 23 59 59 999999999), some (Time.hms 0 0 0)])
        (.cons "ts" (colOf .timestamp [some ⟨-1⟩, none, some (Timestamp.datetime 2024 2 29 1 2 3 4)]) .nil)) }
  let t : Expr Horas .time := col "t"
  let d : Expr Horas .date := col "d"
  let mut ok := true
  ok := (← checkCol "time em texto" (df.select sel![x := t]) ["09:30:00.000001500", "23:59:59.999999999", "00:00:00"]) && ok
  ok := (← checkCol "combine us" (df.select sel![x := d.dt.combine t .timestamp])
    ["2024-02-29 09:30:00.000001", "1969-12-31 23:59:59.999999", "null"]) && ok
  ok := (← checkCol "combine ns" (df.select sel![x := d.dt.combine t .timestampNs])
    ["2024-02-29 09:30:00.000001500", "1969-12-31 23:59:59.999999999", "null"]) && ok
  ok := (← checkCol "dt.time" (df.select sel![x := (col "ts" : Expr Horas .timestamp).dt.time]) ["23:59:59.999999000", "null", "01:02:03.000004000"]) && ok
  ok := (← checkCol "filtro por hora" ((df.filterE (t >=. lit (Time.hms 9 30 0))).select sel![x := t.dt.hour]) ["9", "23"]) && ok
  ok := (← check "menor e maior hora" ((df.agg aggs![a := (col "t").min, b := (col "t").max]).toRows.map Row.toStrings == [["00:00:00", "23:59:59.999999999"]])) && ok
  return ok

/-- error: could not synthesize default value for parameter 'fits' -/
#guard_msgs (error, substring := true) in
example := Decimal.of 10 2 0.005
#guard_msgs (drop error) in
#check_failure (DType.decimal 19 2)
#guard_msgs (drop error) in
#check_failure (DType.decimal 4 5)
example : (Decimal.of 10 2 (-12.5)).units = -1250 := by decide

-- decimais só se comparam na mesma escala, e ainda não têm contas
abbrev Precos : Schema := [("p", .decimal 10 2), ("q", .decimal 10 3), ("i", .int64)]
#guard_msgs (drop error) in
#check_failure ((col "p" : Expr Precos (.decimal 10 2)) ==. (col "q" : Expr Precos (.decimal 10 3)))
#guard_msgs (drop error) in
#check_failure ((col "p" : Expr Precos (.decimal 10 2)) + (col "p" : Expr Precos (.decimal 10 2)))

def precos : IO Bool := do
  let df : DataFrame Precos :=
    { nrows := 4, small := by frame_small,
      cols := .cons "p" (colOf (.decimal 10 2) [some (Decimal.of 10 2 12.34), none, some (Decimal.of 10 2 (-0.5)), some (Decimal.of 10 2 12.34)])
        (.cons "q" (colOf (.decimal 10 3) [some (Decimal.of 10 3 1), some (Decimal.of 10 3 0.001), some (Decimal.of 10 3 (-9999999.999)), none])
        (.cons "i" (colOf .int64 [some 1, some 2, some 3, some 4]) .nil)) }
  let p : Expr Precos (.decimal 10 2) := col "p"
  let mut ok := true
  ok := (← checkCol "decimal em texto" (df.select sel![x := p]) ["12.34", "null", "-0.50", "12.34"]) && ok
  ok := (← checkCol "decimal de escala 3" (df.select sel![x := (col "q" : Expr Precos (.decimal 10 3))]) ["1.000", "0.001", "-9999999.999", "null"]) && ok
  ok := (← checkCol "filtro por decimal" ((df.filterE (p >=. lit (Decimal.of 10 2 12.34))).select sel![x := (col "i" : Expr Precos .int64)]) ["1", "4"]) && ok
  ok := (← check "menor e maior decimal" ((df.agg aggs![a := (col "p").min, b := (col "p").max]).toRows.map Row.toStrings == [["-0.50", "12.34"]])) && ok
  return ok

abbrev Units : Schema := [("ms", .timestampMs), ("us", .timestamp), ("ns", .timestampNs)]

-- unidades diferentes não se misturam sem `cast`
#guard_msgs (drop error) in
#check_failure ((col "ms" : Expr Units .timestampMs) ==. (col "us" : Expr Units .timestamp))
#guard_msgs (drop error) in
#check_failure ((col "ns" : Expr Units .timestampNs) -  (col "us" : Expr Units .timestamp))
example : Expr Units .bool := (col "ns" : Expr Units .timestampNs).cast .timestamp ==. col "us"

/-- `cast` arredonda para baixo, e `castExact` recusa a coluna que perderia algo. -/
def unidades : IO Bool := do
  let df : DataFrame [("ns", .timestampNs), ("i", .int64)] :=
    { nrows := 3, small := by frame_small,
      cols := .cons "ns" (colOf .timestampNs [some ⟨-1⟩, none, some (TimestampNs.datetime 2024 2 29 23 59 59 1000)])
        (.cons "i" (colOf .int64 [some 1, some 2, some 3]) .nil) }
  let exato := df.filterE (col "i" >. 1)
  let t : Expr [("ns", .timestampNs), ("i", .int64)] .timestampNs := col "ns"
  let mut ok := true
  ok := (← checkCol "ns em texto" (df.select sel![x := t]) ["1969-12-31 23:59:59.999999999", "null", "2024-02-29 23:59:59.000001000"]) && ok
  ok := (← checkCol "ns → us" (df.select sel![x := t.cast .timestamp])
    ["1969-12-31 23:59:59.999999", "null", "2024-02-29 23:59:59.000001"]) && ok
  ok := (← checkCol "ns → ms" (df.select sel![x := t.cast .timestampMs]) ["1969-12-31 23:59:59.999", "null", "2024-02-29 23:59:59"]) && ok
  ok := (← check "castExact recusa" (match df.castExact "ns" .timestamp with
    | .ok _ => false
    | .error e => e == "castExact: column 'ns' has 1 of 3 values that Tabulean.DType.timestamp cannot hold exactly; the first is 1969-12-31 23:59:59.999999999. Use cast to round")) && ok
  ok := (← check "castExact aceita" (match exato.castExact "ns" .timestamp with
    | .ok d => d.toRows.map Row.toStrings == [["null", "2"], ["2024-02-29 23:59:59.000001", "3"]]
    | .error _ => false)) && ok
  ok := (← check "castExact em inteiros" (match df.castExact "i" .int32 with
    | .ok d => d.toRows.map Row.toStrings == df.toRows.map Row.toStrings
    | .error _ => false)) && ok
  return ok

-- valores de execução: o teste serve de prova
def dataDe (y : Int) (m d : Nat) : Option Timestamp :=
  if h : Timestamp.ValidDatetime y m d 0 0 0 0 then some (Timestamp.datetime y m d) else none

/-- Calendário por contagem: confere `civil` e `daysOf` dia a dia, de 0001-01-01 a 4000-12-31. -/
def calendario : Nat := Id.run do
  let bissexto (y : Nat) := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let mut dia : Int := -719162
  let mut erros := 0
  for y in [1:4001] do
    for m in [1:13] do
      let n := if m == 2 then (if bissexto y then 29 else 28) else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31
      for d in [1:n+1] do
        if Timestamp.civil dia != ((y : Int), m, d) || Timestamp.daysOf y m d != dia || Timestamp.daysInMonth y m != n then erros := erros + 1
        dia := dia + 1
  return erros

def datas : IO Bool := do
  let mut ok := true
  ok := (← check "calendário 1 a 4000" (calendario == 0)) && ok
  ok := (← checkCol "dt.year" (dt.select sel![y := (col "t").dt.year])
    ["1970", "1969", "1969", "2000", "2024", "2024", "2024", "null", "1", "2017"]) && ok
  ok := (← checkCol "dt.month" (dt.select sel![m := (col "t").dt.month])
    ["1", "12", "12", "2", "2", "12", "12", "null", "1", "1"]) && ok
  ok := (← checkCol "dt.day" (dt.select sel![d := (col "t").dt.day])
    ["1", "31", "30", "29", "28", "31", "31", "null", "1", "1"]) && ok
  ok := (← checkCol "dt.weekday" (dt.select sel![d := (col "t").dt.weekday])
    ["4", "3", "2", "2", "3", "2", "2", "null", "1", "7"]) && ok
  ok := (← checkCol "dt.hour" (dt.select sel![h := (col "t").dt.hour])
    ["0", "23", "23", "0", "23", "0", "23", "null", "0", "0"]) && ok
  ok := (← checkCol "dt.minute" (dt.select sel![x := (col "t").dt.minute])
    ["0", "59", "59", "0", "59", "0", "59", "null", "0", "0"]) && ok
  ok := (← checkCol "dt.second" (dt.select sel![x := (col "t").dt.second])
    ["0", "59", "59", "0", "59", "0", "59", "null", "0", "0"]) && ok
  ok := (← checkCol "dt.millisecond" (dt.select sel![x := (col "t").dt.millisecond])
    ["0", "999", "999", "0", "999", "0", "999", "null", "0", "0"]) && ok
  ok := (← checkCol "dt.microsecond" (dt.select sel![x := (col "t").dt.microsecond])
    ["0", "999999", "999999", "0", "999999", "0", "999999", "null", "0", "0"]) && ok
  ok := (← checkCol "dt.quarter" (dt.select sel![x := (col "t").dt.quarter])
    ["1", "4", "4", "1", "1", "4", "4", "null", "1", "1"]) && ok
  ok := (← checkCol "dt.ordinal_day" (dt.select sel![x := (col "t").dt.ordinalDay])
    ["1", "365", "364", "60", "59", "366", "366", "null", "1", "1"]) && ok
  ok := (← check "datetime" ((Timestamp.datetime 2024 2 29 23 59 59 999999).micros.toInt == 1709251199999999 &&
    (Timestamp.datetime (-44) 3 15).micros.toInt == -63549360000000000)) && ok
  ok := (← check "datetime em execução" ([(2024, 2, 29), (2023, 2, 29), (1900, 2, 29), (2000, 2, 29), (2023, 13, 1), (2023, 4, 31)].map
    (fun (y, m, d) => (dataDe y m d).isSome) == [true, false, false, true, false, false])) && ok
  let z := fun (l : List String) => l.map fun s => if s == "null" || s.length > 10 then s else s ++ " 00:00:00"
  let casos : List (Timestamp.Every × List String) := [
    (.us 1, ["1970-01-01", "1969-12-31 23:59:59.999999", "1969-12-30 23:59:59.999999", "2000-02-29", "2024-02-28 23:59:59.999999", "2024-12-31", "2024-12-31 23:59:59.999999", "null", "0001-01-01", "2017-01-01"]),
    (.h 0, ["1970-01-01", "1969-12-31 23:59:59.999999", "1969-12-30 23:59:59.999999", "2000-02-29", "2024-02-28 23:59:59.999999", "2024-12-31", "2024-12-31 23:59:59.999999", "null", "0001-01-01", "2017-01-01"]),
    (.ms 1, ["1970-01-01", "1969-12-31 23:59:59.999000", "1969-12-30 23:59:59.999000", "2000-02-29", "2024-02-28 23:59:59.999000", "2024-12-31", "2024-12-31 23:59:59.999000", "null", "0001-01-01", "2017-01-01"]),
    (.s 1, ["1970-01-01", "1969-12-31 23:59:59", "1969-12-30 23:59:59", "2000-02-29", "2024-02-28 23:59:59", "2024-12-31", "2024-12-31 23:59:59", "null", "0001-01-01", "2017-01-01"]),
    (.m 15, ["1970-01-01", "1969-12-31 23:45:00", "1969-12-30 23:45:00", "2000-02-29", "2024-02-28 23:45:00", "2024-12-31", "2024-12-31 23:45:00", "null", "0001-01-01", "2017-01-01"]),
    (.h 3, ["1970-01-01", "1969-12-31 21:00:00", "1969-12-30 21:00:00", "2000-02-29", "2024-02-28 21:00:00", "2024-12-31", "2024-12-31 21:00:00", "null", "0001-01-01", "2017-01-01"]),
    (.d 2, ["1970-01-01", "1969-12-30", "1969-12-30", "2000-02-29", "2024-02-27", "2024-12-31", "2024-12-31", "null", "0001-01-01", "2016-12-31"]),
    (.w 1, ["1969-12-29", "1969-12-29", "1969-12-29", "2000-02-28", "2024-02-26", "2024-12-30", "2024-12-30", "null", "0001-01-01", "2016-12-26"]),
    (.w 2, ["1969-12-22", "1969-12-22", "1969-12-22", "2000-02-21", "2024-02-19", "2024-12-23", "2024-12-23", "null", "0001-01-01", "2016-12-19"]),
    (.mo 1, ["1970-01-01", "1969-12-01", "1969-12-01", "2000-02-01", "2024-02-01", "2024-12-01", "2024-12-01", "null", "0001-01-01", "2017-01-01"]),
    (.mo 3, ["1970-01-01", "1969-10-01", "1969-10-01", "2000-01-01", "2024-01-01", "2024-10-01", "2024-10-01", "null", "0001-01-01", "2017-01-01"]),
    (.q 1, ["1970-01-01", "1969-10-01", "1969-10-01", "2000-01-01", "2024-01-01", "2024-10-01", "2024-10-01", "null", "0001-01-01", "2017-01-01"]),
    (.y 1, ["1970-01-01", "1969-01-01", "1969-01-01", "2000-01-01", "2024-01-01", "2024-01-01", "2024-01-01", "null", "0001-01-01", "2017-01-01"])]
  for (e, esperado) in casos do
    ok := (← checkCol s!"dt.truncate {e.toStr}" (dt.select sel![t := (col "t").dt.truncate e]) (z esperado)) && ok
  ok := (← checkCol "literal de data em filtro"
    (dt.filterE (col "t" >=. lit (Timestamp.datetime 2024 12 31))) (z ["2024-12-31", "2024-12-31 23:59:59.999999"])) && ok
  return ok

/-! ## Janelas -/

abbrev W : Schema := [("g", .int64), ("x", .int64), ("f", .float64)]

def dw : DataFrame W :=
  { nrows := 7, small := by frame_small,
    cols := .cons "g" (colOf .int64 [some 1, some 1, some 2, some 1, some 2, none, none])
      (.cons "x" (colOf .int64 [some 3, none, some 5, some 3, some 1, some 2, some 7])
      (.cons "f" (colOf .float64 [some 1, some 2, none, some (-0.0), some 0, some (0.0 / 0.0), some 2]) .nil)) }

-- o valor de `sum().over` é o agregado do grupo
example (rs : List (Row W × Nat)) (i : Nat) (hi : i < rs.length) :=
  AggExpr.evalAt_over (σ := W) (Expr.sum (col "x")) ["g"] rs i hi

def janelas : IO Bool := do
  let mut ok := true
  let r := dw.withWindows sel![
    s1 := (col "x").shift 1, s2 := (col "x").shift (-2), s9 := (col "x").shift 9, c := (col "x").cumSum,
    so := (col "x").shift.over ["g"], co := (col "x").cumSum.over ["g"], s := (col "x").sum.over ["g"],
    n := len.over ["g"], m := (col "x").mean.over ["g"], tot := (col "x").sum.over [], cf := (col "f").cumSum]
  let c1 := fun (nm : String) => r.toRows.map fun l => ((r.columnNames.zip l.toStrings).lookup nm).getD "?"
  let casos := [
    ("shift 1", c1 "s1", ["null", "3", "null", "5", "3", "1", "2"]),
    ("shift -2", c1 "s2", ["5", "3", "1", "2", "7", "null", "null"]),
    ("shift 9", c1 "s9", List.replicate 7 "null"),
    ("cumSum", c1 "c", ["3", "null", "8", "11", "12", "14", "21"]),
    ("shift over", c1 "so", ["null", "3", "null", "null", "5", "null", "2"]),
    ("cumSum over", c1 "co", ["3", "null", "5", "6", "6", "2", "9"]),
    ("sum over", c1 "s", ["6", "6", "6", "6", "6", "9", "9"]),
    ("len over", c1 "n", ["3", "3", "2", "3", "2", "2", "2"]),
    ("mean over", c1 "m", ["3.000000", "3.000000", "3.000000", "3.000000", "3.000000", "4.500000", "4.500000"]),
    ("sum over []", c1 "tot", List.replicate 7 "21"),
    ("cumSum float", c1 "cf", ["1.000000", "3.000000", "null", "3.000000", "3.000000", "NaN", "NaN"])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado)) && ok
  -- substitui coluna de mesmo nome, e particiona por várias chaves e por texto
  ok := (← checkRows "janela substitui a coluna" ((dw.withWindows sel![x := (col "x").shift]).selectCols ["x"])
    [["null"], ["3"], ["null"], ["5"], ["3"], ["1"], ["2"]]) && ok
  -- NaN e -0.0 como chaves: uma partição cada, como no group_by
  ok := (← checkRows "partição por float" ((dw.withWindows sel![n := len.over ["f"]]).selectCols ["n"])
    [["1"], ["2"], ["1"], ["2"], ["2"], ["1"], ["2"]]) && ok
  -- tamanho: 200 mil linhas, 1000 partições (pilha e tempo)
  let n := 200000
  if h : n * 8 < USize.size then
    let big : DataFrame [("g", .int64), ("x", .int64)] :=
      { nrows := n, small := h, cols := .cons "g" (.ofFn n (fun i => some (Int64.ofNat (i.val % 1000))) h)
          (.cons "x" (.ofFn n (fun i => some (Int64.ofNat i.val)) h) .nil) }
    let t0 ← IO.monoMsNow
    let b := big.withWindows sel![p := (col "x").shift.over ["g"], c := (col "x").cumSum, s := (col "x").sum.over ["g"]]
    let erros := b.toRows.zipIdx.countP fun ((g, _, p, c, s, _), i) =>
      !(p == (if i < 1000 then none else some (Int64.ofNat (i - 1000))) && c == some (Int64.ofNat (i * (i + 1) / 2))
        && s == some (Int64.ofNat (200 * g.get!.toNatClampNeg + 1000 * (199 * 200 / 2))))
    ok := (← check s!"200 mil linhas, {erros} erros" (erros == 0)) && ok
    IO.eprintln s!"janelas, 200 mil linhas: {(← IO.monoMsNow) - t0} ms"
  return ok

abbrev WS : Schema := [("g", .int64), ("a", .int64), ("f", .float64), ("s", .utf8)]

def dws : DataFrame WS :=
  { nrows := 7, small := by frame_small,
    cols := .cons "g" (colOf .int64 [some 1, some 1, some 2, some 2, some 1, some 2, some 1])
      (.cons "a" (colOf .int64 [some 5, none, some 3, some 8, none, some 1, some 7])
      (.cons "f" (colOf .float64 [some (0.0 / 0.0), some 1.5, none, some (-2), some 4, some 0.5, some 0])
      (.cons "s" (colOf .utf8 [some "b", some "a", none, some "c", some "c", some "é", none]) .nil))) }

/-- `diff`, `pct_change`, `cum_max`, `cum_min`, `cum_count`, `forward_fill` e `backward_fill`, contra o polars. -/
def janelasScan : IO Bool := do
  let mut ok := true
  let w1 := fun {u : DType} (w : WinExpr WS u) => col1 ((dws.withWindows sel![x := w]).selectCols ["x"])
  let casos : List (String × List String × List String) := [
    ("a.diff (1)", w1 ((col "a" : Expr WS .int64).diff (1)), ["null", "null", "null", "5", "null", "null", "6"]),
    ("a.diff (1) over", w1 (((col "a" : Expr WS .int64).diff (1)).over ["g"]), ["null", "null", "null", "5", "null", "-7", "null"]),
    ("a.diff (2)", w1 ((col "a" : Expr WS .int64).diff (2)), ["null", "null", "-2", "null", "null", "-7", "null"]),
    ("a.diff (2) over", w1 (((col "a" : Expr WS .int64).diff (2)).over ["g"]), ["null", "null", "null", "null", "null", "-2", "null"]),
    ("a.diff (-1)", w1 ((col "a" : Expr WS .int64).diff (-1)), ["null", "null", "-5", "null", "null", "-6", "null"]),
    ("a.diff (-1) over", w1 (((col "a" : Expr WS .int64).diff (-1)).over ["g"]), ["null", "null", "-5", "7", "null", "null", "null"]),
    ("a.diff (0)", w1 ((col "a" : Expr WS .int64).diff (0)), ["0", "null", "0", "0", "null", "0", "0"]),
    ("a.diff (0) over", w1 (((col "a" : Expr WS .int64).diff (0)).over ["g"]), ["0", "null", "0", "0", "null", "0", "0"]),
    ("a.pctChange", w1 ((col "a" : Expr WS .int64).pctChange), ["null", "null", "null", "1.666667", "null", "null", "6.000000"]),
    ("a.pctChange over", w1 (((col "a" : Expr WS .int64).pctChange).over ["g"]), ["null", "null", "null", "1.666667", "null", "-0.875000", "null"]),
    ("a.pctChange (-2)", w1 ((col "a" : Expr WS .int64).pctChange (-2)), ["0.666667", "null", "null", "7.000000", "null", "null", "null"]),
    ("a.pctChange (-2) over", w1 (((col "a" : Expr WS .int64).pctChange (-2)).over ["g"]), ["null", "null", "2.000000", "null", "null", "null", "null"]),
    ("f.diff (1)", w1 ((col "f" : Expr WS .float64).diff (1)), ["null", "NaN", "null", "null", "6.000000", "-3.500000", "-0.500000"]),
    ("f.diff (1) over", w1 (((col "f" : Expr WS .float64).diff (1)).over ["g"]), ["null", "NaN", "null", "null", "2.500000", "2.500000", "-4.000000"]),
    ("f.diff (2)", w1 ((col "f" : Expr WS .float64).diff (2)), ["null", "null", "null", "-3.500000", "null", "2.500000", "-4.000000"]),
    ("f.diff (2) over", w1 (((col "f" : Expr WS .float64).diff (2)).over ["g"]), ["null", "null", "null", "null", "NaN", "null", "-1.500000"]),
    ("f.diff (-1)", w1 ((col "f" : Expr WS .float64).diff (-1)), ["NaN", "null", "null", "-6.000000", "3.500000", "0.500000", "null"]),
    ("f.diff (-1) over", w1 (((col "f" : Expr WS .float64).diff (-1)).over ["g"]), ["NaN", "-2.500000", "null", "-2.500000", "4.000000", "null", "null"]),
    ("f.diff (0)", w1 ((col "f" : Expr WS .float64).diff (0)), ["NaN", "0.000000", "null", "0.000000", "0.000000", "0.000000", "0.000000"]),
    ("f.diff (0) over", w1 (((col "f" : Expr WS .float64).diff (0)).over ["g"]), ["NaN", "0.000000", "null", "0.000000", "0.000000", "0.000000", "0.000000"]),
    ("f.pctChange", w1 ((col "f" : Expr WS .float64).pctChange), ["null", "NaN", "null", "null", "-3.000000", "-0.875000", "-1.000000"]),
    ("f.pctChange over", w1 (((col "f" : Expr WS .float64).pctChange).over ["g"]), ["null", "NaN", "null", "null", "1.666667", "-1.250000", "-1.000000"]),
    ("f.pctChange (-2)", w1 ((col "f" : Expr WS .float64).pctChange (-2)), ["null", "-1.750000", "null", "-5.000000", "inf", "null", "null"]),
    ("f.pctChange (-2) over", w1 (((col "f" : Expr WS .float64).pctChange (-2)).over ["g"]), ["NaN", "inf", "null", "null", "null", "null", "null"]),
    ("a.cumMax false", w1 ((col "a" : Expr WS .int64).cumMax false), ["5", "null", "5", "8", "null", "8", "8"]),
    ("a.cumMax false over", w1 (((col "a" : Expr WS .int64).cumMax false).over ["g"]), ["5", "null", "3", "8", "null", "8", "7"]),
    ("a.cumMax true", w1 ((col "a" : Expr WS .int64).cumMax true), ["8", "null", "8", "8", "null", "7", "7"]),
    ("a.cumMax true over", w1 (((col "a" : Expr WS .int64).cumMax true).over ["g"]), ["7", "null", "8", "8", "null", "1", "7"]),
    ("a.cumMin false", w1 ((col "a" : Expr WS .int64).cumMin false), ["5", "null", "3", "3", "null", "1", "1"]),
    ("a.cumMin false over", w1 (((col "a" : Expr WS .int64).cumMin false).over ["g"]), ["5", "null", "3", "3", "null", "1", "5"]),
    ("a.cumMin true", w1 ((col "a" : Expr WS .int64).cumMin true), ["1", "null", "1", "1", "null", "1", "7"]),
    ("a.cumMin true over", w1 (((col "a" : Expr WS .int64).cumMin true).over ["g"]), ["5", "null", "1", "1", "null", "1", "7"]),
    ("a.cumCount false", w1 ((col "a" : Expr WS .int64).cumCount false), ["1", "1", "2", "3", "3", "4", "5"]),
    ("a.cumCount false over", w1 (((col "a" : Expr WS .int64).cumCount false).over ["g"]), ["1", "1", "1", "2", "1", "3", "2"]),
    ("a.cumCount true", w1 ((col "a" : Expr WS .int64).cumCount true), ["5", "4", "4", "3", "2", "2", "1"]),
    ("a.cumCount true over", w1 (((col "a" : Expr WS .int64).cumCount true).over ["g"]), ["2", "1", "3", "2", "1", "1", "1"]),
    ("a.forwardFill", w1 ((col "a" : Expr WS .int64).forwardFill), ["5", "5", "3", "8", "8", "1", "7"]),
    ("a.forwardFill over", w1 (((col "a" : Expr WS .int64).forwardFill).over ["g"]), ["5", "5", "3", "8", "5", "1", "7"]),
    ("a.backwardFill", w1 ((col "a" : Expr WS .int64).backwardFill), ["5", "3", "3", "8", "1", "1", "7"]),
    ("a.backwardFill over", w1 (((col "a" : Expr WS .int64).backwardFill).over ["g"]), ["5", "7", "3", "8", "7", "1", "7"]),
    ("f.cumMax false", w1 ((col "f" : Expr WS .float64).cumMax false), ["NaN", "1.500000", "null", "1.500000", "4.000000", "4.000000", "4.000000"]),
    ("f.cumMax false over", w1 (((col "f" : Expr WS .float64).cumMax false).over ["g"]), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "4.000000"]),
    ("f.cumMax true", w1 ((col "f" : Expr WS .float64).cumMax true), ["4.000000", "4.000000", "null", "4.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.cumMax true over", w1 (((col "f" : Expr WS .float64).cumMax true).over ["g"]), ["4.000000", "4.000000", "null", "0.500000", "4.000000", "0.500000", "0.000000"]),
    ("f.cumMin false", w1 ((col "f" : Expr WS .float64).cumMin false), ["NaN", "1.500000", "null", "-2.000000", "-2.000000", "-2.000000", "-2.000000"]),
    ("f.cumMin false over", w1 (((col "f" : Expr WS .float64).cumMin false).over ["g"]), ["NaN", "1.500000", "null", "-2.000000", "1.500000", "-2.000000", "0.000000"]),
    ("f.cumMin true", w1 ((col "f" : Expr WS .float64).cumMin true), ["-2.000000", "-2.000000", "null", "-2.000000", "0.000000", "0.000000", "0.000000"]),
    ("f.cumMin true over", w1 (((col "f" : Expr WS .float64).cumMin true).over ["g"]), ["0.000000", "0.000000", "null", "-2.000000", "0.000000", "0.500000", "0.000000"]),
    ("f.cumCount false", w1 ((col "f" : Expr WS .float64).cumCount false), ["1", "2", "2", "3", "4", "5", "6"]),
    ("f.cumCount false over", w1 (((col "f" : Expr WS .float64).cumCount false).over ["g"]), ["1", "2", "0", "1", "3", "2", "4"]),
    ("f.cumCount true", w1 ((col "f" : Expr WS .float64).cumCount true), ["6", "5", "4", "4", "3", "2", "1"]),
    ("f.cumCount true over", w1 (((col "f" : Expr WS .float64).cumCount true).over ["g"]), ["4", "3", "2", "2", "2", "1", "1"]),
    ("f.forwardFill", w1 ((col "f" : Expr WS .float64).forwardFill), ["NaN", "1.500000", "1.500000", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.forwardFill over", w1 (((col "f" : Expr WS .float64).forwardFill).over ["g"]), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.backwardFill", w1 ((col "f" : Expr WS .float64).backwardFill), ["NaN", "1.500000", "-2.000000", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.backwardFill over", w1 (((col "f" : Expr WS .float64).backwardFill).over ["g"]), ["NaN", "1.500000", "-2.000000", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("s.cumMax false", w1 ((col "s" : Expr WS .utf8).cumMax false), ["b", "b", "null", "c", "c", "é", "null"]),
    ("s.cumMax false over", w1 (((col "s" : Expr WS .utf8).cumMax false).over ["g"]), ["b", "b", "null", "c", "c", "é", "null"]),
    ("s.cumMax true", w1 ((col "s" : Expr WS .utf8).cumMax true), ["é", "é", "null", "é", "é", "é", "null"]),
    ("s.cumMax true over", w1 (((col "s" : Expr WS .utf8).cumMax true).over ["g"]), ["c", "c", "null", "é", "c", "é", "null"]),
    ("s.cumMin false", w1 ((col "s" : Expr WS .utf8).cumMin false), ["b", "a", "null", "a", "a", "a", "null"]),
    ("s.cumMin false over", w1 (((col "s" : Expr WS .utf8).cumMin false).over ["g"]), ["b", "a", "null", "c", "a", "c", "null"]),
    ("s.cumMin true", w1 ((col "s" : Expr WS .utf8).cumMin true), ["a", "a", "null", "c", "c", "é", "null"]),
    ("s.cumMin true over", w1 (((col "s" : Expr WS .utf8).cumMin true).over ["g"]), ["a", "a", "null", "c", "c", "é", "null"]),
    ("s.cumCount false", w1 ((col "s" : Expr WS .utf8).cumCount false), ["1", "2", "2", "3", "4", "5", "5"]),
    ("s.cumCount false over", w1 (((col "s" : Expr WS .utf8).cumCount false).over ["g"]), ["1", "2", "0", "1", "3", "2", "3"]),
    ("s.cumCount true", w1 ((col "s" : Expr WS .utf8).cumCount true), ["5", "4", "3", "3", "2", "1", "0"]),
    ("s.cumCount true over", w1 (((col "s" : Expr WS .utf8).cumCount true).over ["g"]), ["3", "2", "2", "2", "1", "1", "0"]),
    ("s.forwardFill", w1 ((col "s" : Expr WS .utf8).forwardFill), ["b", "a", "a", "c", "c", "é", "é"]),
    ("s.forwardFill over", w1 (((col "s" : Expr WS .utf8).forwardFill).over ["g"]), ["b", "a", "null", "c", "c", "é", "c"]),
    ("s.backwardFill", w1 ((col "s" : Expr WS .utf8).backwardFill), ["b", "a", "c", "c", "c", "é", "null"]),
    ("s.backwardFill over", w1 (((col "s" : Expr WS .utf8).backwardFill).over ["g"]), ["b", "a", "c", "c", "c", "é", "null"])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado)) && ok
  return ok

/-! ## Escolha de linhas: texto copiado em bytes -/

/-- As janelas rolantes contra o polars. -/
def janelasRoll : IO Bool := do
  let mut ok := true
  let w1 := fun {u : DType} (w : WinExpr WS u) => col1 ((dws.withWindows sel![x := w]).selectCols ["x"])
  let casos : List (String × List String × List String) := [
    ("a.rollingSum 2 None", w1 (((col "a" : Expr WS .int64).rollingSum 2)), ["null", "null", "null", "11", "null", "null", "8"]),
    ("a.rollingSum 2 None over", w1 (((col "a" : Expr WS .int64).rollingSum 2).over ["g"]), ["null", "null", "null", "11", "null", "9", "null"]),
    ("a.rollingSum 3 1", w1 (((col "a" : Expr WS .int64).rollingSum 3 (minSamples := 1))), ["5", "5", "8", "11", "11", "9", "8"]),
    ("a.rollingSum 3 1 over", w1 (((col "a" : Expr WS .int64).rollingSum 3 (minSamples := 1)).over ["g"]), ["5", "5", "3", "11", "5", "12", "7"]),
    ("a.rollingSum 3 2", w1 (((col "a" : Expr WS .int64).rollingSum 3 (minSamples := 2))), ["null", "null", "8", "11", "11", "9", "8"]),
    ("a.rollingSum 3 2 over", w1 (((col "a" : Expr WS .int64).rollingSum 3 (minSamples := 2)).over ["g"]), ["null", "null", "null", "11", "null", "12", "null"]),
    ("a.rollingSum 2 0", w1 (((col "a" : Expr WS .int64).rollingSum 2 (minSamples := 0))), ["5", "5", "3", "11", "8", "1", "8"]),
    ("a.rollingSum 2 0 over", w1 (((col "a" : Expr WS .int64).rollingSum 2 (minSamples := 0)).over ["g"]), ["5", "5", "3", "11", "0", "9", "7"]),
    ("a.rollingSum 10 2", w1 (((col "a" : Expr WS .int64).rollingSum 10 (minSamples := 2))), ["null", "null", "8", "16", "16", "17", "24"]),
    ("a.rollingSum 10 2 over", w1 (((col "a" : Expr WS .int64).rollingSum 10 (minSamples := 2)).over ["g"]), ["null", "null", "null", "11", "null", "12", "12"]),
    ("a.rollingSum 1 None", w1 (((col "a" : Expr WS .int64).rollingSum 1)), ["5", "null", "3", "8", "null", "1", "7"]),
    ("a.rollingSum 1 None over", w1 (((col "a" : Expr WS .int64).rollingSum 1).over ["g"]), ["5", "null", "3", "8", "null", "1", "7"]),
    ("a.rollingMean 2 None", w1 (((col "a" : Expr WS .int64).rollingMean 2)), ["null", "null", "null", "5.500000", "null", "null", "4.000000"]),
    ("a.rollingMean 2 None over", w1 (((col "a" : Expr WS .int64).rollingMean 2).over ["g"]), ["null", "null", "null", "5.500000", "null", "4.500000", "null"]),
    ("a.rollingMean 3 1", w1 (((col "a" : Expr WS .int64).rollingMean 3 (minSamples := 1))), ["5.000000", "5.000000", "4.000000", "5.500000", "5.500000", "4.500000", "4.000000"]),
    ("a.rollingMean 3 1 over", w1 (((col "a" : Expr WS .int64).rollingMean 3 (minSamples := 1)).over ["g"]), ["5.000000", "5.000000", "3.000000", "5.500000", "5.000000", "4.000000", "7.000000"]),
    ("a.rollingMean 3 2", w1 (((col "a" : Expr WS .int64).rollingMean 3 (minSamples := 2))), ["null", "null", "4.000000", "5.500000", "5.500000", "4.500000", "4.000000"]),
    ("a.rollingMean 3 2 over", w1 (((col "a" : Expr WS .int64).rollingMean 3 (minSamples := 2)).over ["g"]), ["null", "null", "null", "5.500000", "null", "4.000000", "null"]),
    ("a.rollingMean 2 0", w1 (((col "a" : Expr WS .int64).rollingMean 2 (minSamples := 0))), ["5.000000", "5.000000", "3.000000", "5.500000", "8.000000", "1.000000", "4.000000"]),
    ("a.rollingMean 2 0 over", w1 (((col "a" : Expr WS .int64).rollingMean 2 (minSamples := 0)).over ["g"]), ["5.000000", "5.000000", "3.000000", "5.500000", "null", "4.500000", "7.000000"]),
    ("a.rollingMean 10 2", w1 (((col "a" : Expr WS .int64).rollingMean 10 (minSamples := 2))), ["null", "null", "4.000000", "5.333333", "5.333333", "4.250000", "4.800000"]),
    ("a.rollingMean 10 2 over", w1 (((col "a" : Expr WS .int64).rollingMean 10 (minSamples := 2)).over ["g"]), ["null", "null", "null", "5.500000", "null", "4.000000", "6.000000"]),
    ("a.rollingMean 1 None", w1 (((col "a" : Expr WS .int64).rollingMean 1)), ["5.000000", "null", "3.000000", "8.000000", "null", "1.000000", "7.000000"]),
    ("a.rollingMean 1 None over", w1 (((col "a" : Expr WS .int64).rollingMean 1).over ["g"]), ["5.000000", "null", "3.000000", "8.000000", "null", "1.000000", "7.000000"]),
    ("a.rollingMin 2 None", w1 (((col "a" : Expr WS .int64).rollingMin 2)), ["null", "null", "null", "3", "null", "null", "1"]),
    ("a.rollingMin 2 None over", w1 (((col "a" : Expr WS .int64).rollingMin 2).over ["g"]), ["null", "null", "null", "3", "null", "1", "null"]),
    ("a.rollingMin 3 1", w1 (((col "a" : Expr WS .int64).rollingMin 3 (minSamples := 1))), ["5", "5", "3", "3", "3", "1", "1"]),
    ("a.rollingMin 3 1 over", w1 (((col "a" : Expr WS .int64).rollingMin 3 (minSamples := 1)).over ["g"]), ["5", "5", "3", "3", "5", "1", "7"]),
    ("a.rollingMin 3 2", w1 (((col "a" : Expr WS .int64).rollingMin 3 (minSamples := 2))), ["null", "null", "3", "3", "3", "1", "1"]),
    ("a.rollingMin 3 2 over", w1 (((col "a" : Expr WS .int64).rollingMin 3 (minSamples := 2)).over ["g"]), ["null", "null", "null", "3", "null", "1", "null"]),
    ("a.rollingMin 2 0", w1 (((col "a" : Expr WS .int64).rollingMin 2 (minSamples := 0))), ["5", "5", "3", "3", "8", "1", "1"]),
    ("a.rollingMin 2 0 over", w1 (((col "a" : Expr WS .int64).rollingMin 2 (minSamples := 0)).over ["g"]), ["5", "5", "3", "3", "null", "1", "7"]),
    ("a.rollingMin 10 2", w1 (((col "a" : Expr WS .int64).rollingMin 10 (minSamples := 2))), ["null", "null", "3", "3", "3", "1", "1"]),
    ("a.rollingMin 10 2 over", w1 (((col "a" : Expr WS .int64).rollingMin 10 (minSamples := 2)).over ["g"]), ["null", "null", "null", "3", "null", "1", "5"]),
    ("a.rollingMin 1 None", w1 (((col "a" : Expr WS .int64).rollingMin 1)), ["5", "null", "3", "8", "null", "1", "7"]),
    ("a.rollingMin 1 None over", w1 (((col "a" : Expr WS .int64).rollingMin 1).over ["g"]), ["5", "null", "3", "8", "null", "1", "7"]),
    ("a.rollingMax 2 None", w1 (((col "a" : Expr WS .int64).rollingMax 2)), ["null", "null", "null", "8", "null", "null", "7"]),
    ("a.rollingMax 2 None over", w1 (((col "a" : Expr WS .int64).rollingMax 2).over ["g"]), ["null", "null", "null", "8", "null", "8", "null"]),
    ("a.rollingMax 3 1", w1 (((col "a" : Expr WS .int64).rollingMax 3 (minSamples := 1))), ["5", "5", "5", "8", "8", "8", "7"]),
    ("a.rollingMax 3 1 over", w1 (((col "a" : Expr WS .int64).rollingMax 3 (minSamples := 1)).over ["g"]), ["5", "5", "3", "8", "5", "8", "7"]),
    ("a.rollingMax 3 2", w1 (((col "a" : Expr WS .int64).rollingMax 3 (minSamples := 2))), ["null", "null", "5", "8", "8", "8", "7"]),
    ("a.rollingMax 3 2 over", w1 (((col "a" : Expr WS .int64).rollingMax 3 (minSamples := 2)).over ["g"]), ["null", "null", "null", "8", "null", "8", "null"]),
    ("a.rollingMax 2 0", w1 (((col "a" : Expr WS .int64).rollingMax 2 (minSamples := 0))), ["5", "5", "3", "8", "8", "1", "7"]),
    ("a.rollingMax 2 0 over", w1 (((col "a" : Expr WS .int64).rollingMax 2 (minSamples := 0)).over ["g"]), ["5", "5", "3", "8", "null", "8", "7"]),
    ("a.rollingMax 10 2", w1 (((col "a" : Expr WS .int64).rollingMax 10 (minSamples := 2))), ["null", "null", "5", "8", "8", "8", "8"]),
    ("a.rollingMax 10 2 over", w1 (((col "a" : Expr WS .int64).rollingMax 10 (minSamples := 2)).over ["g"]), ["null", "null", "null", "8", "null", "8", "7"]),
    ("a.rollingMax 1 None", w1 (((col "a" : Expr WS .int64).rollingMax 1)), ["5", "null", "3", "8", "null", "1", "7"]),
    ("a.rollingMax 1 None over", w1 (((col "a" : Expr WS .int64).rollingMax 1).over ["g"]), ["5", "null", "3", "8", "null", "1", "7"]),
    ("f.rollingMin 2 None", w1 (((col "f" : Expr WS .float64).rollingMin 2)), ["null", "NaN", "null", "null", "-2.000000", "0.500000", "0.000000"]),
    ("f.rollingMin 2 None over", w1 (((col "f" : Expr WS .float64).rollingMin 2).over ["g"]), ["null", "NaN", "null", "null", "1.500000", "-2.000000", "0.000000"]),
    ("f.rollingMin 3 1", w1 (((col "f" : Expr WS .float64).rollingMin 3 (minSamples := 1))), ["NaN", "NaN", "NaN", "-2.000000", "-2.000000", "-2.000000", "0.000000"]),
    ("f.rollingMin 3 1 over", w1 (((col "f" : Expr WS .float64).rollingMin 3 (minSamples := 1)).over ["g"]), ["NaN", "NaN", "null", "-2.000000", "NaN", "-2.000000", "0.000000"]),
    ("f.rollingMin 3 2", w1 (((col "f" : Expr WS .float64).rollingMin 3 (minSamples := 2))), ["null", "NaN", "NaN", "-2.000000", "-2.000000", "-2.000000", "0.000000"]),
    ("f.rollingMin 3 2 over", w1 (((col "f" : Expr WS .float64).rollingMin 3 (minSamples := 2)).over ["g"]), ["null", "NaN", "null", "null", "NaN", "-2.000000", "0.000000"]),
    ("f.rollingMin 2 0", w1 (((col "f" : Expr WS .float64).rollingMin 2 (minSamples := 0))), ["NaN", "NaN", "1.500000", "-2.000000", "-2.000000", "0.500000", "0.000000"]),
    ("f.rollingMin 2 0 over", w1 (((col "f" : Expr WS .float64).rollingMin 2 (minSamples := 0)).over ["g"]), ["NaN", "NaN", "null", "-2.000000", "1.500000", "-2.000000", "0.000000"]),
    ("f.rollingMin 10 2", w1 (((col "f" : Expr WS .float64).rollingMin 10 (minSamples := 2))), ["null", "NaN", "NaN", "NaN", "NaN", "NaN", "NaN"]),
    ("f.rollingMin 10 2 over", w1 (((col "f" : Expr WS .float64).rollingMin 10 (minSamples := 2)).over ["g"]), ["null", "NaN", "null", "null", "NaN", "-2.000000", "NaN"]),
    ("f.rollingMin 1 None", w1 (((col "f" : Expr WS .float64).rollingMin 1)), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.rollingMin 1 None over", w1 (((col "f" : Expr WS .float64).rollingMin 1).over ["g"]), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.rollingMax 2 None", w1 (((col "f" : Expr WS .float64).rollingMax 2)), ["null", "NaN", "null", "null", "4.000000", "4.000000", "0.500000"]),
    ("f.rollingMax 2 None over", w1 (((col "f" : Expr WS .float64).rollingMax 2).over ["g"]), ["null", "NaN", "null", "null", "4.000000", "0.500000", "4.000000"]),
    ("f.rollingMax 3 1", w1 (((col "f" : Expr WS .float64).rollingMax 3 (minSamples := 1))), ["NaN", "NaN", "NaN", "1.500000", "4.000000", "4.000000", "4.000000"]),
    ("f.rollingMax 3 1 over", w1 (((col "f" : Expr WS .float64).rollingMax 3 (minSamples := 1)).over ["g"]), ["NaN", "NaN", "null", "-2.000000", "NaN", "0.500000", "4.000000"]),
    ("f.rollingMax 3 2", w1 (((col "f" : Expr WS .float64).rollingMax 3 (minSamples := 2))), ["null", "NaN", "NaN", "1.500000", "4.000000", "4.000000", "4.000000"]),
    ("f.rollingMax 3 2 over", w1 (((col "f" : Expr WS .float64).rollingMax 3 (minSamples := 2)).over ["g"]), ["null", "NaN", "null", "null", "NaN", "0.500000", "4.000000"]),
    ("f.rollingMax 2 0", w1 (((col "f" : Expr WS .float64).rollingMax 2 (minSamples := 0))), ["NaN", "NaN", "1.500000", "-2.000000", "4.000000", "4.000000", "0.500000"]),
    ("f.rollingMax 2 0 over", w1 (((col "f" : Expr WS .float64).rollingMax 2 (minSamples := 0)).over ["g"]), ["NaN", "NaN", "null", "-2.000000", "4.000000", "0.500000", "4.000000"]),
    ("f.rollingMax 10 2", w1 (((col "f" : Expr WS .float64).rollingMax 10 (minSamples := 2))), ["null", "NaN", "NaN", "NaN", "NaN", "NaN", "NaN"]),
    ("f.rollingMax 10 2 over", w1 (((col "f" : Expr WS .float64).rollingMax 10 (minSamples := 2)).over ["g"]), ["null", "NaN", "null", "null", "NaN", "0.500000", "NaN"]),
    ("f.rollingMax 1 None", w1 (((col "f" : Expr WS .float64).rollingMax 1)), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "0.000000"]),
    ("f.rollingMax 1 None over", w1 (((col "f" : Expr WS .float64).rollingMax 1).over ["g"]), ["NaN", "1.500000", "null", "-2.000000", "4.000000", "0.500000", "0.000000"])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado)) && ok
  return ok

/-- `n` textos de 0 a 4 bytes quaisquer, inclusive UTF-8 inválido e cortado no meio. -/
def brutos (n : Nat) (h : n * 8 < USize.size) : StrBuf n :=
  let b := (List.range (2 * n + 8)).foldl (fun (b : ByteArray) k =>
    b.push ((#[0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xFF, 0xF0, 0x9F, 0x98, 0x80, 0x80, 0xED, 0xA0] : Array UInt8)[(k * k + k / 7) % 14]!)) .empty
  .plain { offsets := Buf.ofFn (n + 1) (fun j => UInt32.ofNat (2 * j.val + (if j.val % 3 == 1 then 2 else 0))) (TextBuf.offs_small n h), data := b }

def dtop : DataFrame [("i", .int64), ("a", .int64), ("f", .float64), ("s", .utf8)] :=
  { nrows := 9, small := by frame_small,
    cols := .cons "i" (colOf .int64 [some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8])
      (.cons "a" (colOf .int64 [some 3, none, some 5, some 3, some 1, some 5, none, some 2, some 3])
      (.cons "f" (colOf .float64 [some 1, some (0.0 / 0.0), some 2, none, some (-1), some (0.0 / 0.0), some 0, some 2, some 5])
      (.cons "s" (colOf .utf8 [some "b", some "a", none, some "c", some "c", some "é", none, some "b", some "z"]) .nil))) }

/-- `top_k` e `bottom_k` contra o polars: as linhas que saem, pelo número. -/
def maiores : IO Bool := do
  let mut ok := true
  let ii := fun (d : DataFrame [("i", .int64), ("a", .int64), ("f", .float64), ("s", .utf8)]) => d.toRows.map fun r => (r.1.map (·.toInt)).getD (-1)
  let casos : List (String × List Int × List Int) := [
    ("topK 0 a", ii (dtop.topK 0 [key (col "a")]), []), ("bottomK 0 a", ii (dtop.bottomK 0 [key (col "a")]), []),
    ("topK 3 a", ii (dtop.topK 3 [key (col "a")]), [2, 5, 0]), ("bottomK 3 a", ii (dtop.bottomK 3 [key (col "a")]), [4, 7, 0]),
    ("topK 8 a", ii (dtop.topK 8 [key (col "a")]), [2, 5, 0, 3, 8, 7, 4, 1]), ("bottomK 8 a", ii (dtop.bottomK 8 [key (col "a")]), [4, 7, 0, 3, 8, 2, 5, 1]),
    ("topK 20 a", ii (dtop.topK 20 [key (col "a")]), [2, 5, 0, 3, 8, 7, 4, 1, 6]), ("bottomK 20 a", ii (dtop.bottomK 20 [key (col "a")]), [4, 7, 0, 3, 8, 2, 5, 1, 6]),
    ("topK 0 f", ii (dtop.topK 0 [key (col "f")]), []), ("bottomK 0 f", ii (dtop.bottomK 0 [key (col "f")]), []),
    ("topK 3 f", ii (dtop.topK 3 [key (col "f")]), [1, 5, 8]), ("bottomK 3 f", ii (dtop.bottomK 3 [key (col "f")]), [4, 6, 0]),
    ("topK 8 f", ii (dtop.topK 8 [key (col "f")]), [1, 5, 8, 2, 7, 0, 6, 4]), ("bottomK 8 f", ii (dtop.bottomK 8 [key (col "f")]), [4, 6, 0, 2, 7, 8, 1, 5]),
    ("topK 20 f", ii (dtop.topK 20 [key (col "f")]), [1, 5, 8, 2, 7, 0, 6, 4, 3]), ("bottomK 20 f", ii (dtop.bottomK 20 [key (col "f")]), [4, 6, 0, 2, 7, 8, 1, 5, 3]),
    ("topK 0 s", ii (dtop.topK 0 [key (col "s")]), []), ("bottomK 0 s", ii (dtop.bottomK 0 [key (col "s")]), []),
    ("topK 3 s", ii (dtop.topK 3 [key (col "s")]), [5, 8, 3]), ("bottomK 3 s", ii (dtop.bottomK 3 [key (col "s")]), [1, 0, 7]),
    ("topK 7 s", ii (dtop.topK 7 [key (col "s")]), [5, 8, 3, 4, 0, 7, 1]), ("bottomK 7 s", ii (dtop.bottomK 7 [key (col "s")]), [1, 0, 7, 3, 4, 8, 5]),
    ("topK 20 s", ii (dtop.topK 20 [key (col "s")]), [5, 8, 3, 4, 0, 7, 1, 2, 6]), ("bottomK 20 s", ii (dtop.bottomK 20 [key (col "s")]), [1, 0, 7, 3, 4, 8, 5, 2, 6]),
    ("topK 2 chaves", ii (dtop.topK 5 [key (col "a"), key (col "s")]), [5, 2, 8, 3, 0]),
    ("topK reverse", ii (dtop.topK 5 [key (col "a"), key (col "i") (reverse := true)]), [2, 5, 0, 3, 8]),
    ("bottomK reverse", ii (dtop.bottomK 5 [key (col "a"), key (col "i") (reverse := true)]), [4, 7, 8, 3, 0])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado)) && ok
  return ok

def escolha : IO Bool := do
  let n := 20000
  if h : n * 8 < USize.size then
    let s := brutos n h
    let nulos : Bitmap n := Bitmap.ofFn n (fun i => i.val % 5 != 2) h
    let ruins := (List.finRange n).countP fun i => (s.load i).contains '\uFFFD'
    let mut ok ← check "texto bruto: há UTF-8 inválido e válido" (0 < ruins && ruins < n)
    for (nome, valid) in [("sem nulos", none), ("com nulos", some nulos)] do
      let c : Column .utf8 n := { data := s, valid }
      let cs : Cols [("s", .utf8), ("i", .int64)] n := .cons "s" c (.cons "i" (.ofFn n (fun i => some (Int64.ofNat i.val)) h) .nil)
      let igual (m : Nat) (a : Cols [("s", .utf8), ("i", .int64)] m) (r : Nat → Option Nat) : Bool :=
        (List.finRange m).all fun j =>
          let (x, y, _) := a.row j
          match r j.val with
          | none => x == none && y == none
          | some k => if hk : k < n then x == c.get ⟨k, hk⟩ && y == some (Int64.ofNat k) else false
      for (ordem, f) in [("todas", fun (i : Nat) => i), ("ao contrário", fun i => n - 1 - i), ("com repetição", fun i => i * 7919 % 1000)] do
        let ix : Array (Fin n) := Array.ofFn fun i : Fin n => if hi : f i.val < n then ⟨f i.val, hi⟩ else i
        let iy : Array Nat := Array.ofFn fun i : Fin n => if i.val % 3 == 0 then n + i.val else f i.val
        for T in [1, 4] do
          if hx : ix.size * 8 < USize.size ∧ iy.size * 8 < USize.size then
            ok := (← check s!"escolha {nome}, {ordem}, T={T}" (igual ix.size (cs.takeIx ix rfl hx.1 T) fun i => some (f i))) && ok
            ok := (← check s!"escolha com linhas ausentes {nome}, {ordem}, T={T}"
              (igual iy.size (cs.takeOpt iy rfl hx.2 T) fun i => if i % 3 == 0 then none else some (f i))) && ok
      let vazio : Array (Fin n) := #[]
      if hv : vazio.size * 8 < USize.size then
        ok := (← check s!"escolha {nome}, nenhuma" (igual vazio.size (cs.takeIx vazio rfl hv 4) fun _ => none)) && ok
    return ok
  else check "plataforma" false

#print axioms DataFrame.toRows_join
#print axioms DataFrame.toRows_semiJoin
#print axioms DataFrame.toRows_antiJoin
/-! ## rank -/

abbrev R : Schema := [("g", .int64), ("x", .int64), ("f", .float64), ("s", .utf8), ("b", .bool)]

def dr : DataFrame R :=
  { nrows := 8, small := by frame_small,
    cols := .cons "g" (colOf .int64 [some 1, some 1, some 2, some 1, some 2, none, none, some 1])
      (.cons "x" (colOf .int64 [some 3, none, some 5, some 3, some 1, some 2, some 7, some 5])
      (.cons "f" (colOf .float64 [some 1, some (0.0 / 0.0), none, some (-0.0), some 0, some (0.0 / 0.0), some 2, some (1.0 / 0.0)])
      (.cons "s" (colOf .utf8 [some "b", some "a", none, some "á", some "B", some "b", some "", some "a"])
      (.cons "b" (colOf .bool [some true, none, some false, some true, some false, some true, none, some false]) .nil)))) }

/-- A janela `w` sozinha, como coluna. -/
def um {u : DType} (w : WinExpr R u) : DataFrame [("r", u)] := (dr.withWindows sel![r := w]).select sel![r := col "r"]

def postos : IO Bool := do
  let mut ok := true
  let casos := [
    ("x min", col1 (um ((col "x").rank .min)), ["3", "null", "5", "3", "1", "2", "7", "5"]),
    ("x min over", col1 (um (((col "x").rank .min).over ["g"])), ["1", "null", "2", "1", "1", "1", "2", "3"]),
    ("x min desc", col1 (um ((col "x").rank .min (descending := true))), ["4", "null", "2", "4", "7", "6", "1", "2"]),
    ("x min desc over", col1 (um (((col "x").rank .min (descending := true)).over ["g"])), ["2", "null", "1", "2", "2", "2", "1", "1"]),
    ("x max", col1 (um ((col "x").rank .max)), ["4", "null", "6", "4", "1", "2", "7", "6"]),
    ("x max over", col1 (um (((col "x").rank .max).over ["g"])), ["2", "null", "2", "2", "1", "1", "2", "3"]),
    ("x max desc", col1 (um ((col "x").rank .max (descending := true))), ["5", "null", "3", "5", "7", "6", "1", "3"]),
    ("x max desc over", col1 (um (((col "x").rank .max (descending := true)).over ["g"])), ["3", "null", "1", "3", "2", "2", "1", "1"]),
    ("x dense", col1 (um ((col "x").rank .dense)), ["3", "null", "4", "3", "1", "2", "5", "4"]),
    ("x dense over", col1 (um (((col "x").rank .dense).over ["g"])), ["1", "null", "2", "1", "1", "1", "2", "2"]),
    ("x dense desc", col1 (um ((col "x").rank .dense (descending := true))), ["3", "null", "2", "3", "5", "4", "1", "2"]),
    ("x dense desc over", col1 (um (((col "x").rank .dense (descending := true)).over ["g"])), ["2", "null", "1", "2", "2", "2", "1", "1"]),
    ("x ordinal", col1 (um ((col "x").rank .ordinal)), ["3", "null", "5", "4", "1", "2", "7", "6"]),
    ("x ordinal over", col1 (um (((col "x").rank .ordinal).over ["g"])), ["1", "null", "2", "2", "1", "1", "2", "3"]),
    ("x ordinal desc", col1 (um ((col "x").rank .ordinal (descending := true))), ["4", "null", "2", "5", "7", "6", "1", "3"]),
    ("x ordinal desc over", col1 (um (((col "x").rank .ordinal (descending := true)).over ["g"])), ["2", "null", "1", "3", "2", "2", "1", "1"]),
    ("x average", col1 (um ((col "x").rankAverage)), ["3.500000", "null", "5.500000", "3.500000", "1.000000", "2.000000", "7.000000", "5.500000"]),
    ("x average over", col1 (um (((col "x").rankAverage).over ["g"])), ["1.500000", "null", "2.000000", "1.500000", "1.000000", "1.000000", "2.000000", "3.000000"]),
    ("x average desc", col1 (um ((col "x").rankAverage (descending := true))), ["4.500000", "null", "2.500000", "4.500000", "7.000000", "6.000000", "1.000000", "2.500000"]),
    ("x average desc over", col1 (um (((col "x").rankAverage (descending := true)).over ["g"])), ["2.500000", "null", "1.000000", "2.500000", "2.000000", "2.000000", "1.000000", "1.000000"]),
    ("f min", col1 (um ((col "f").rank .min)), ["3", "6", "null", "1", "1", "6", "4", "5"]),
    ("f min over", col1 (um (((col "f").rank .min).over ["g"])), ["2", "4", "null", "1", "1", "2", "1", "3"]),
    ("f min desc", col1 (um ((col "f").rank .min (descending := true))), ["5", "1", "null", "6", "6", "1", "4", "3"]),
    ("f min desc over", col1 (um (((col "f").rank .min (descending := true)).over ["g"])), ["3", "1", "null", "4", "1", "1", "2", "2"]),
    ("f max", col1 (um ((col "f").rank .max)), ["3", "7", "null", "2", "2", "7", "4", "5"]),
    ("f max over", col1 (um (((col "f").rank .max).over ["g"])), ["2", "4", "null", "1", "1", "2", "1", "3"]),
    ("f max desc", col1 (um ((col "f").rank .max (descending := true))), ["5", "2", "null", "7", "7", "2", "4", "3"]),
    ("f max desc over", col1 (um (((col "f").rank .max (descending := true)).over ["g"])), ["3", "1", "null", "4", "1", "1", "2", "2"]),
    ("f dense", col1 (um ((col "f").rank .dense)), ["2", "5", "null", "1", "1", "5", "3", "4"]),
    ("f dense over", col1 (um (((col "f").rank .dense).over ["g"])), ["2", "4", "null", "1", "1", "2", "1", "3"]),
    ("f dense desc", col1 (um ((col "f").rank .dense (descending := true))), ["4", "1", "null", "5", "5", "1", "3", "2"]),
    ("f dense desc over", col1 (um (((col "f").rank .dense (descending := true)).over ["g"])), ["3", "1", "null", "4", "1", "1", "2", "2"]),
    ("f ordinal", col1 (um ((col "f").rank .ordinal)), ["3", "6", "null", "1", "2", "7", "4", "5"]),
    ("f ordinal over", col1 (um (((col "f").rank .ordinal).over ["g"])), ["2", "4", "null", "1", "1", "2", "1", "3"]),
    ("f ordinal desc", col1 (um ((col "f").rank .ordinal (descending := true))), ["5", "1", "null", "6", "7", "2", "4", "3"]),
    ("f ordinal desc over", col1 (um (((col "f").rank .ordinal (descending := true)).over ["g"])), ["3", "1", "null", "4", "1", "1", "2", "2"]),
    ("f average", col1 (um ((col "f").rankAverage)), ["3.000000", "6.500000", "null", "1.500000", "1.500000", "6.500000", "4.000000", "5.000000"]),
    ("f average over", col1 (um (((col "f").rankAverage).over ["g"])), ["2.000000", "4.000000", "null", "1.000000", "1.000000", "2.000000", "1.000000", "3.000000"]),
    ("f average desc", col1 (um ((col "f").rankAverage (descending := true))), ["5.000000", "1.500000", "null", "6.500000", "6.500000", "1.500000", "4.000000", "3.000000"]),
    ("f average desc over", col1 (um (((col "f").rankAverage (descending := true)).over ["g"])), ["3.000000", "1.000000", "null", "4.000000", "1.000000", "1.000000", "2.000000", "2.000000"]),
    ("s min", col1 (um ((col "s").rank .min)), ["5", "3", "null", "7", "2", "5", "1", "3"]),
    ("s min desc", col1 (um ((col "s").rank .min (descending := true))), ["2", "4", "null", "1", "6", "2", "7", "4"]),
    ("s max", col1 (um ((col "s").rank .max)), ["6", "4", "null", "7", "2", "6", "1", "4"]),
    ("s max desc", col1 (um ((col "s").rank .max (descending := true))), ["3", "5", "null", "1", "6", "3", "7", "5"]),
    ("s dense", col1 (um ((col "s").rank .dense)), ["4", "3", "null", "5", "2", "4", "1", "3"]),
    ("s dense desc", col1 (um ((col "s").rank .dense (descending := true))), ["2", "3", "null", "1", "4", "2", "5", "3"]),
    ("s ordinal", col1 (um ((col "s").rank .ordinal)), ["5", "3", "null", "7", "2", "6", "1", "4"]),
    ("s ordinal desc", col1 (um ((col "s").rank .ordinal (descending := true))), ["2", "4", "null", "1", "6", "3", "7", "5"]),
    ("s average", col1 (um ((col "s").rankAverage)), ["5.500000", "3.500000", "null", "7.000000", "2.000000", "5.500000", "1.000000", "3.500000"]),
    ("s average desc", col1 (um ((col "s").rankAverage (descending := true))), ["2.500000", "4.500000", "null", "1.000000", "6.000000", "2.500000", "7.000000", "4.500000"]),
    ("b min", col1 (um ((col "b").rank .min)), ["4", "null", "1", "4", "1", "4", "null", "1"]),
    ("b min desc", col1 (um ((col "b").rank .min (descending := true))), ["1", "null", "4", "1", "4", "1", "null", "4"]),
    ("b max", col1 (um ((col "b").rank .max)), ["6", "null", "3", "6", "3", "6", "null", "3"]),
    ("b max desc", col1 (um ((col "b").rank .max (descending := true))), ["3", "null", "6", "3", "6", "3", "null", "6"]),
    ("b dense", col1 (um ((col "b").rank .dense)), ["2", "null", "1", "2", "1", "2", "null", "1"]),
    ("b dense desc", col1 (um ((col "b").rank .dense (descending := true))), ["1", "null", "2", "1", "2", "1", "null", "2"]),
    ("b ordinal", col1 (um ((col "b").rank .ordinal)), ["4", "null", "1", "5", "2", "6", "null", "3"]),
    ("b ordinal desc", col1 (um ((col "b").rank .ordinal (descending := true))), ["1", "null", "4", "2", "5", "3", "null", "6"]),
    ("b average", col1 (um ((col "b").rankAverage)), ["5.000000", "null", "2.000000", "5.000000", "2.000000", "5.000000", "null", "2.000000"]),
    ("b average desc", col1 (um ((col "b").rankAverage (descending := true))), ["2.000000", "null", "5.000000", "2.000000", "5.000000", "2.000000", "null", "5.000000"])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check s!"rank {nome}" (veio == esperado)) && ok
  return ok

/-! ## Plano sobre arquivo -/

def plano {O : Schema → Type} (p : PlanOf O A) :=
  p |>.withColumns sel![y := col "x" * 2.0]
    |>.filter (col "a" >. 1)
    |>.select sel![col "a", col "y"]
    |>.sort [desc (col "a")]
    |>.head 4

/-- `group_by` no meio do plano: filtro embaixo, filtro e ordem em cima. -/
def planoAgrupado {O : Schema → Type} (p : PlanOf O A) :=
  ((p |>.withColumns sel![k := col "a" % 2]
    |>.filter (col "a" >. 0)).groupBy ["k"]).agg aggs![n := len, soma := (col "x").sum, maior := (col "a").max]
    |>.filter (col "n" >. 0)
    |>.sort [desc (col "k")]

-- as linhas são as de `DataFrame.groupBy`
example (df : DataFrame A) : (((df.lazy.groupBy ["s", "a"]).agg aggs![n := len, soma := (col "x").sum]).run).toRows =
    ((df.groupBy ["s", "a"]).agg aggs![n := len, soma := (col "x").sum]).toRows := by
  rw [PlanOf.toRows_run, PlanOf.denote_groupBy, GroupBy.toRows_agg, show Row.canon = id from funext Row.canon_id, List.map_id]; rfl

-- agrupar por coluna que não existe não compila
/-- error: failed to synthesize instance of type class -/
#guard_msgs (error, substring := true) in
example := (d1.lazy.groupBy ["zzz"]).agg aggs![n := len]

def falha {α : Type} (parte : String) (x : IO α) : IO Bool := do
  match ← x.toBaseIO with
  | .ok _ => return false
  | .error e => return (toString e).contains parte

/-- Destrói as páginas de uma coluna, sem mexer no rodapé. -/
def estraga (nm : String) (bs : ByteArray) : Except String ByteArray := do
  let fm ← Parquet.readFooter bs
  let mut out := bs
  for (_, cms) in fm.rowGroups do
    for cm in cms do
      if cm.name == nm then
        let ini := min cm.dataPageOffset (cm.dictPageOffset.getD cm.dataPageOffset)
        for i in [ini : ini + cm.totalCompressed] do
          out := out.set! i 0xff
  return out

/-- O plano dá as linhas de ler tudo, mesmo com a coluna `s` destruída no arquivo. -/
def semS {τ : Schema} (nome : String) (bs ruim : ByteArray) (p : ScanPlan τ) : IO Bool := do
  let um (r : Except String (DataFrame τ)) : Option (List (List String)) := r.toOption.map rows
  let tudo := um (ScanPlan.runWith (fun _ => .ok bs) p)
  let ok1 ← check s!"{nome}: lê só o que usa" (tudo.isSome && um (ScanPlan.runCols (fun _ => .ok ruim) p) == tudo)
  let ok2 ← check s!"{nome}: ler tudo percebe o defeito" (um (ScanPlan.runWith (fun _ => .ok ruim) p)).isNone
  return ok1 && ok2

def arquivo (dir : System.FilePath) : IO Bool := do
  let mut ok := true
  let p := dir / "interfaces.parquet"
  let df := concat [d1, d1, d1]
  df.writeParquet p
  for opt in [false, true] do
    ok := (← checkRows s!"scanParquet = ler e aplicar, opt={opt}" (← (plano (scanParquet A p)).collectIO opt)
      (rows ((plano df.lazy).run opt))) && ok
  let bs ← IO.FS.readBinFile p
  let ruim ← IO.ofExcept (estraga "s" bs)
  let scan := scanParquet A p
  ok := (← semS "plano" bs ruim (plano scan)) && ok
  ok := (← semS "ordem por coluna que não sai" bs ruim (scan.sort [desc (col "x"), asc (col "a")] |>.select sel![col "a"])) && ok
  ok := (← semS "filtro por coluna que não sai" bs ruim (scan.select sel![col "x", col "a"] |>.filter (col "a" >. 1)
    |>.select sel![col "x"])) && ok
  ok := (← semS "coluna substituída" bs ruim (scan.withColumns sel![s := col "x" + 1.0] |>.filter (col "s" >. 2.0))) && ok
  ok := (← semS "coluna calculada e não usada" bs ruim
    (scan.withColumns sel![n := (col "s").str.lenChars, y := col "a" + 1] |>.select sel![col "y"] |>.head 5)) && ok
  ok := (← semS "nenhuma coluna" bs ruim (scan.select sel![k := lit (1 : Int64)])) && ok
  -- a mesma conta, com os verbos imediatos
  let agrupado := (((df.withColumns sel![k := col "a" % 2]).filterE (col "a" >. 0)).groupBy ["k"]).agg
    aggs![n := len, soma := (col "x").sum, maior := (col "a").max] |>.sort [desc (col "k")]
  for opt in [false, true] do
    ok := (← checkRows s!"group_by no plano, na memória, opt={opt}" ((planoAgrupado df.lazy).run opt) (rows agrupado)) && ok
    ok := (← checkRows s!"group_by no plano, do arquivo, opt={opt}" (← (planoAgrupado scan).collectIO opt) (rows agrupado)) && ok
  ok := (← semS "group_by" bs ruim (planoAgrupado scan)) && ok
  ok := (← semS "group_by só com len" bs ruim ((scan.groupBy ["a"]).agg aggs![n := len])) && ok
  ok := (← check "explain mostra o group_by" ((planoAgrupado scan).explain.contains "AGGREGATE [n, soma, maior] BY [k]")) && ok
  ok := (← check "coluna usada e defeituosa é erro"
    (ScanPlan.runCols (fun _ => .ok ruim) (scan.select sel![col "s"])).toOption.isNone) && ok
  ok := (← check "coluna ausente é erro, mesmo sem uso" (← falha "zzz"
    ((scanParquet [("a", .int64), ("zzz", .int64)] p).select sel![col "a"]).collectIO)) && ok
  ok := (← check "explain mostra o arquivo" ((plano (scanParquet A p)).optimize.explain.contains "PARQUET SCAN")) && ok
  ok := (← check "arquivo inexistente é erro" (← falha "nao-existe" (scanParquet A (dir / "nao-existe.parquet")).collectIO)) && ok
  ok := (← check "coluna ausente é erro" (← falha "zzz" (scanParquet [("zzz", .int64)] p).collectIO)) && ok
  return ok

/-! ## Join por várias chaves

Pares conferidos com o polars 2.2.0 (`maintain_order="left_right"`): `NaN` casa com `NaN`, `-0.0` com `0.0`, e
uma linha com nulo em alguma chave não casa. -/

abbrev JE : Schema := [("a", .int64), ("b", .utf8), ("f", .float64), ("v", .int64)]
abbrev JD : Schema := [("a", .int64), ("b", .utf8), ("f", .float64), ("w", .int64)]

def je : DataFrame JE :=
  let nan : Float := 0.0 / 0.0
  { nrows := 6, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 1, some 1, some 2, none, some 3, some 2])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "x", none, some "x"])
      (.cons "f" (colOf .float64 [some 0.0, some nan, some (-0.0), some 1.0, some 2.0, some nan])
      (.cons "v" (colOf .int64 [some 10, some 20, some 30, some 40, some 50, some 60]) .nil))) }
def jd : DataFrame JD :=
  let nan : Float := 0.0 / 0.0
  { nrows := 7, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 2, some 1, none, some 2, some 1, some 3, some 1])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "x", some "x", none, some "y"])
      (.cons "f" (colOf .float64 [some 0.0, some nan, some 1.0, some nan, some (-0.0), some 2.0, some 0.0])
      (.cons "w" (colOf .int64 [some 1, some 2, some 3, some 4, some 5, some 6, some 7]) .nil))) }

-- o schema sai sem as chaves da direita, e com sufixo no que sobra repetido
example : DataFrame [("a", .int64), ("b", .utf8), ("f", .float64), ("v", .int64), ("f_right", .float64), ("w", .int64)] :=
  je.join jd ["a", "b"]

-- coluna que não existe, tipos diferentes, chave repetida e lista vazia não compilam (no polars, são erros)
#guard_msgs (drop error) in
example := je.join jd ["a", "zz"]
#guard_msgs (drop error) in
example := je.join (jd.withColumns sel![b := col "a"]) ["a", "b"]
#guard_msgs (drop error) in
example := je.semiJoin jd ["a", "a"] |>.join jd ["a", "a"]
#guard_msgs (drop error) in
example := je.semiJoin jd ([] : List String)

def variasChaves : IO Bool := do
  let mut ok := true
  let vw {σ : Schema} (df : DataFrame σ) [HasIdx σ "v" .int64] [HasIdx σ "w" .int64] : List (List String) :=
    rows (df.select sel![col "v", col "w"])
  let par (v w : Nat) : List String := [toString v, if w == 0 then "null" else toString w]
  let ab := [par 10 5, par 20 2, par 20 7, par 30 1, par 30 4]
  let ab6 := [par 60 1, par 60 4]
  ok := (← check "join a, b" (vw (je.join jd ["a", "b"]) == ab ++ ab6)) && ok
  ok := (← check "join b, a" (vw (je.join jd ["b", "a"]) == ab ++ ab6)) && ok
  ok := (← check "left join a, b" (vw (je.join jd ["a", "b"] (how := .left)) == ab ++ [par 40 0, par 50 0] ++ ab6)) && ok
  ok := (← check "join a, f" (vw (je.join jd ["a", "f"]) == [par 10 5, par 10 7, par 20 2, par 30 1, par 50 6, par 60 4])) && ok
  ok := (← check "left join a, b, f" (vw (je.join jd ["a", "b", "f"] (how := .left)) ==
    [par 10 5, par 20 2, par 30 1, par 40 0, par 50 0, par 60 4])) && ok
  ok := (← check "join [a] = join a" (vw (je.join jd ["a"]) == vw (je.join jd "a"))) && ok
  let v (df : DataFrame JE) := rows (df.select sel![col "v"])
  ok := (← check "semi a, b" (v (je.semiJoin jd ["a", "b"]) == [["10"], ["20"], ["30"], ["60"]])) && ok
  ok := (← check "anti a, b" (v (je.antiJoin jd ["a", "b"]) == [["40"], ["50"]])) && ok
  ok := (← check "semi a, f" (v (je.semiJoin jd ["a", "f"]) == [["10"], ["20"], ["30"], ["50"], ["60"]])) && ok
  return ok

/-! ## Contratos -/

abbrev Zonas : Schema := [("id", .int64), ("nome", .utf8)]
abbrev Corridas : Schema := [("id", .int64), ("tarifa", .float64)]

def zonas : DataFrame Zonas :=
  { nrows := 3, small := by frame_small,
    cols := .cons "id" (colOf .int64 [some 1, some 2, some 3]) (.cons "nome" (colOf .utf8 [some "a", some "b", none]) .nil) }
def corridas : DataFrame Corridas :=
  { nrows := 5, small := by frame_small,
    cols := .cons "id" (colOf .int64 [some 1, some 1, some 3, none, some 9])
      (.cons "tarifa" (colOf .float64 [some 10, none, some (-5), some (0.0 / 0.0), some 2000]) .nil) }

def zonasOk : Contract Zonas := [.notNull "id", .unique "id"]
def corridasOk (zs : DataFrame Zonas) : Contract Corridas :=
  [.notNull "id", .subset "id" zs "id", .between "tarifa" (-100.0) 1000.0]

/-- Contratos aprovados viram a hipótese do teorema: o join não perde nem duplica corridas. -/
theorem join_seguro (zs : DataFrame Zonas) (cs : DataFrame Corridas) (hz : zonasOk.Holds zs)
    (hc : (corridasOk zs).Holds cs) : (cs.join zs "id").nrows = cs.nrows :=
  nrows_join_inner cs zs "id" hc.1 hc.2.1 hz.2.1

/-- E `unique` é a hipótese que o left join já pedia. -/
theorem left_seguro (zs : DataFrame Zonas) (cs : DataFrame Corridas) (hz : zonasOk.Holds zs) :
    (cs.join zs "id" (how := .left)).nrows = cs.nrows := nrows_join_left cs zs "id" hz.2.1

def contratos : IO Bool := do
  let mut ok := true
  let resumo {σ : Schema} (vs : List (Violation σ)) := vs.map fun v => (v.rule, v.count, v.examples.map Prod.fst)
  ok := (← check "zonas aprovadas" (zonasOk.check zonas).isOk) && ok
  let vs := (corridasOk zonas).violations corridas
  let esperado := [("not_null(id)", 1, [3]), ("subset(id, id)", 1, [4]),
    ("between(tarifa, -100.000000, 1000.000000)", 2, [3, 4])]
  unless resumo vs == esperado do IO.println s!"       veio {resumo vs}"
  ok := (← check "corridas reprovadas, com contraexemplos" (resumo vs == esperado)) && ok
  ok := (← check "unique aponta todas as repetidas" (resumo (Contract.violations [.unique "id"] corridas) == [("unique(id)", 2, [0, 1])])) && ok
  ok := (← check "limite de contraexemplos" (resumo (Contract.violations [.unique "id"] corridas (k := 1)) == [("unique(id)", 2, [0])])) && ok
  ok := (← check "expr conta nulo como falso"
    (resumo (Contract.violations [.expr "positiva" (col "tarifa" >. 0.0)] corridas) == [("positiva", 2, [1, 2])])) && ok
  ok := (← check "relatório" (vs.head?.map toString == some "not_null(id): 1 linha(s) violam\n  linha 3: id=null, tarifa=NaN")) && ok
  ok := (← check "checkIO falha com o relatório" (← falha "subset(id, id)" ((corridasOk zonas).checkIO corridas))) && ok
  -- aprovado: a prova acompanha o frame
  let z ← zonasOk.checkIO zonas
  let c ← (corridasOk z.1).checkIO (corridas.head' 3)
  have h : (c.1.join z.1 "id").nrows = c.1.nrows := join_seguro z.1 c.1 z.2 c.2
  let j : { d : DataFrame _ // d.nrows = c.1.nrows } := ⟨c.1.join z.1 "id", h⟩
  ok := (← check "join seguro" (j.1.nrows == 3)) && ok
  return ok

/-! ## `left_on`/`right_on`, `full` e `cross`, conferidos com o polars 2.2.0 -/

abbrev FE : Schema := [("a", .int64), ("b", .utf8), ("v", .int64)]
abbrev FD : Schema := [("a", .int64), ("b", .utf8), ("v", .int64), ("w", .int64)]
abbrev FQ : Schema := [("k", .int64), ("c", .utf8), ("v", .int64), ("w", .int64)]

def fe : DataFrame FE :=
  { nrows := 5, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 1, some 1, some 2, none, some 3])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "x", none])
      (.cons "v" (colOf .int64 [some 10, some 20, some 30, some 40, some 50]) .nil)) }
def fd : DataFrame FD :=
  { nrows := 4, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 2, some 1, none, some 4])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "z"])
      (.cons "v" (colOf .int64 [some 7, some 8, some 9, some 11])
      (.cons "w" (colOf .int64 [some 1, some 2, some 3, some 4]) .nil))) }
def fq : DataFrame FQ := (fd.rename "a" "k").rename "b" "c"

-- inner e left: sai a chave da direita. full: ficam as duas. cross: todas as colunas
example : DataFrame [("a", .int64), ("b", .utf8), ("v", .int64), ("c", .utf8), ("v_right", .int64), ("w", .int64)] :=
  fe.join fq (leftRight (leftOn := "a") (rightOn := "k"))
example : DataFrame [("a", .int64), ("b", .utf8), ("v", .int64), ("v_right", .int64), ("w", .int64)] :=
  fe.join fq (leftRight ["a", "b"] ["k", "c"]) (how := .left)
example : DataFrame [("a", .int64), ("b", .utf8), ("v", .int64), ("k", .int64), ("c", .utf8), ("v_right", .int64), ("w", .int64)] :=
  fe.fullJoin fq (leftRight "a" "k")
example : DataFrame [("a", .int64), ("b", .utf8), ("v", .int64), ("a_right", .int64), ("b_right", .utf8), ("v_right", .int64),
  ("w", .int64)] := fe.fullJoin fd "a"
example : DataFrame [("a", .int64), ("b", .utf8), ("v", .int64), ("a_right", .int64), ("b_right", .utf8), ("v_right", .int64),
  ("w", .int64)] := fe.crossJoin fd

-- listas de tamanhos diferentes, tipos trocados e nome que se repete mesmo com o sufixo não compilam
#guard_msgs (drop error) in
example := fe.join fq (leftRight ["a", "b"] ["k"])
#guard_msgs (drop error) in
example := fe.join fq (leftRight ["a", "b"] ["c", "k"])
#guard_msgs (drop error) in
example := (fe.rename "b" "a_right").fullJoin fd "a"
#guard_msgs (drop error) in
example := (fe.rename "b" "a_right").crossJoin fd

def juncoesNovas : IO Bool := do
  let mut ok := true
  let n := "null"
  ok := (← check "inner left_on/right_on" (rows (fe.join fq (leftRight "a" "k")) ==
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"]])) && ok
  ok := (← check "left com duas chaves de nomes diferentes" (rows (fe.join fq (leftRight ["a", "b"] ["k", "c"]) (how := .left)) ==
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], [n, "x", "40", n, n], ["3", n, "50", n, n]])) && ok
  ok := (← check "semi left_on/right_on" (rows (fe.semiJoin fq (leftRight "a" "k")) ==
    [["1", "x", "10"], ["1", "y", "20"], ["2", "x", "30"]])) && ok
  ok := (← check "anti left_on/right_on" (rows (fe.antiJoin fq (leftRight "a" "k")) == [[n, "x", "40"], ["3", n, "50"]])) && ok
  let fim := [[n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"]]
  let full := [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"],
    [n, "x", "40", n, n, n, n], ["3", n, "50", n, n, n, n]] ++ fim
  ok := (← check "full" (rows (fe.fullJoin fd "a") == full)) && ok
  ok := (← check "full left_on/right_on" (rows (fe.fullJoin fq (leftRight "a" "k")) == full)) && ok
  ok := (← check "full com duas chaves" (rows (fe.fullJoin fd ["a", "b"]) ==
    [["1", "x", "10", n, n, n, n], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"],
     [n, "x", "40", n, n, n, n], ["3", n, "50", n, n, n, n]] ++ fim)) && ok
  ok := (← check "cross" (rows ((fe.head 2).crossJoin (fd.head 2)) ==
    [["1", "x", "10", "2", "x", "7", "1"], ["1", "x", "10", "1", "y", "8", "2"],
     ["1", "y", "20", "2", "x", "7", "1"], ["1", "y", "20", "1", "y", "8", "2"]])) && ok
  ok := (← check "cross e full com vazio" ((fe.crossJoin (fd.head 0)).nrows == 0 && ((fe.head 0).crossJoin fd).nrows == 0 &&
    (fe.fullJoin (fd.head 0) "a").nrows == 5 && ((fe.head 0).fullJoin fd "a").nrows == 4)) && ok
  return ok

/-! ## `round`, conferido com o polars 2.2.0 -/

/-- Entradas de `round`, pelos bits. -/
def bitsRound : List (Option UInt64) := [
  some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
  some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
  some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFF, some 0xBFDFFFFFFFFFFFFF, some 0x4330000000000002,
  some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000001,
  some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
  none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
  some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
  some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
  some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
  some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDB,
  some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC944,
  some 0x3FE91A5F8616EA68, some 0xBFE45F8A6078E194, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
  some 0xC1BC27E33A199D80, some 0xBD5BF4CAEA53A1DC, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
  some 0x3FA41D07040ACA74]

/-- O `round` do polars 2.2.0 nas mesmas entradas. -/
def casosRound : List (RoundMode × Nat × List (Option UInt64)) := [
  (.halfToEven, 0, [
    some 0x0000000000000000, some 0x4000000000000000, some 0x4000000000000000, some 0x8000000000000000, some 0xC000000000000000,
    some 0xC000000000000000, some 0x8000000000000000, some 0x4008000000000000, some 0x3FF0000000000000, some 0x0000000000000000,
    some 0x0000000000000000, some 0x8000000000000000, some 0x0000000000000000, some 0x8000000000000000, some 0x4330000000000002,
    some 0x4330000000000000, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EC00000000000, some 0x407E400000000000, some 0x4082700000000000, some 0x408BA80000000000,
    some 0x407E000000000000, some 0x408A680000000000, some 0xC08D700000000000, some 0xC051400000000000, some 0x408BB80000000000,
    some 0x4072A00000000000, some 0x4089100000000000, some 0xC088300000000000, some 0xC04F000000000000, some 0xC07FB00000000000,
    some 0x4056000000000000, some 0x4062800000000000, some 0xC08E700000000000, some 0xC081B80000000000, some 0xC07B900000000000,
    some 0x408A080000000000, some 0x0000000000000000, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC018000000000000, some 0x0000000000000000, some 0x4126BAE000000000, some 0x8000000000000000,
    some 0x3FF0000000000000, some 0xBFF0000000000000, some 0x426B28599B3F4000, some 0xC222BD3F1B1A0000, some 0x8000000000000000,
    some 0xC1BC27E33A000000, some 0x8000000000000000, some 0x41A6E2171A000000, some 0xC2002ABB80680000, some 0x43A1AE6A01578522,
    some 0x0000000000000000]),
  (.halfToEven, 1, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x400599999999999A, some 0x3FF0000000000000, some 0x3FB999999999999A,
    some 0x3FD999999999999A, some 0xBFB999999999999A, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFE, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9999999999A, some 0x407E39999999999A, some 0x4082733333333333, some 0x408BA73333333333,
    some 0x407DFCCCCCCCCCCD, some 0x408A64CCCCCCCCCD, some 0xC08D700000000000, some 0xC051333333333333, some 0x408BB5999999999A,
    some 0x40729E6666666666, some 0x40890E6666666666, some 0xC0882CCCCCCCCCCD, some 0xC04EF33333333333, some 0xC07FAE6666666666,
    some 0x4055E00000000000, some 0x40627CCCCCCCCCCD, some 0xC08E6E6666666666, some 0xC081B40000000000, some 0xC07B900000000000,
    some 0x408A05999999999A, some 0x0000000000000000, some 0x0000000000000000, some 0xC339AAC84A2711B2, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC017333333333333, some 0x0000000000000000, some 0x4126BADF00000000, some 0xBFD999999999999A,
    some 0x3FE999999999999A, some 0xBFE3333333333333, some 0x426B28599B3F4CCD, some 0xC222BD3F1B1A6666, some 0x8000000000000000,
    some 0xC1BC27E33A19999A, some 0x8000000000000000, some 0x41A6E2171A333333, some 0xC2002ABB80680000, some 0x43A1AE6A01578522,
    some 0x0000000000000000]),
  (.halfToEven, 2, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x400570A3D70A3D71, some 0x3FF0000000000000, some 0x3FBEB851EB851EB8,
    some 0x3FD851EB851EB852, some 0xBFBEB851EB851EB8, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9999999999A, some 0x407E391EB851EB85, some 0x4082731EB851EB85, some 0x408BA73333333333,
    some 0x407DFCCCCCCCCCCD, some 0x408A653333333333, some 0xC08D6FEB851EB852, some 0xC051300000000000, some 0x408BB5AE147AE148,
    some 0x40729F3333333333, some 0x40890E6666666666, some 0xC0882CB851EB851F, some 0xC04EEE147AE147AE, some 0xC07FAD999999999A,
    some 0x4055E147AE147AE1, some 0x40627C28F5C28F5C, some 0xC08E6E28F5C28F5C, some 0xC081B451EB851EB8, some 0xC07B90A3D70A3D71,
    some 0x408A05851EB851EC, some 0x3F847AE147AE147B, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC0173D70A3D70A3D, some 0x3F847AE147AE147B, some 0x4126BADF0F5C28F6, some 0xBFD7AE147AE147AE,
    some 0x3FE8F5C28F5C28F6, some 0xBFE47AE147AE147B, some 0x426B28599B3F4C7B, some 0xC222BD3F1B1A75C3, some 0x8000000000000000,
    some 0xC1BC27E33A19999A, some 0x8000000000000000, some 0x41A6E2171A2E147B, some 0xC2002ABB8067D70A, some 0x43A1AE6A01578522,
    some 0x3FA47AE147AE147B]),
  (.halfToEven, 5, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759D, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75BFF04577D955, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC0173E54B48D3AE7, some 0x3F82D77318FC5048, some 0x4126BADF0FCE3151, some 0xBFD7DA5119CE075F,
    some 0x3FE91A60D4562E0A, some 0xBFE45F84CAD57BC8, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264840E1719F80,
    some 0xC1BC27E33A199D88, some 0x8000000000000000, some 0x41A6E2171A2DC5D6, some 0xC2002ABB8067D3E3, some 0x43A1AE6A01578522,
    some 0x3FA41C8216C61523]),
  (.halfToEven, 15, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3EDEF, some 0x3E367FCD32E2D2FB, some 0xC339AAC84A2711B1, some 0xBD6A4860BA568419,
    some 0x3D709FE6D264FD31, some 0xC0173E55524399A3, some 0x3F82D8C847970A00, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC948,
    some 0x3FE91A5F8616EA6C, some 0xBFE45F8A6078E198, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E83901128E8,
    some 0xC1BC27E33A199D80, some 0xBD5BEFB7596CC080, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA41]),
  (.halfToEven, 30, [
    some 0x3FE0000000000000, some 0x3FF8000000000001, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000001,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000001, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFF, some 0xBFDFFFFFFFFFFFFF, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB369, some 0x407E392F1A9FBE76, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333332, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F90,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECBF, some 0xC081B452BD3C3611, some 0xC07B909096BB98C7,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDA,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3E, some 0xBFD7DA45A09DC945,
    some 0x3FE91A5F8616EA69, some 0xBFE45F8A6078E195, some 0x426B28599B3F4C83, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D7F, some 0xBD5BF4CAEA53A1DB, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74]),
  (.halfToEven, 308, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFE, some 0xBFDFFFFFFFFFFFFE, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDB,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC944,
    some 0x3FE91A5F8616EA68, some 0xBFE45F8A6078E194, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D80, some 0xBD5BF4CAEA53A1DC, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74]),
  (.halfToEven, 400, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFF, some 0xBFDFFFFFFFFFFFFF, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000001,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDB,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC944,
    some 0x3FE91A5F8616EA68, some 0xBFE45F8A6078E194, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D80, some 0xBD5BF4CAEA53A1DC, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74]),
  (.halfAwayFromZero, 0, [
    some 0x3FF0000000000000, some 0x4000000000000000, some 0x4008000000000000, some 0xBFF0000000000000, some 0xC000000000000000,
    some 0xC008000000000000, some 0x8000000000000000, some 0x4008000000000000, some 0x3FF0000000000000, some 0x0000000000000000,
    some 0x0000000000000000, some 0x8000000000000000, some 0x0000000000000000, some 0x8000000000000000, some 0x4330000000000002,
    some 0x4330000000000000, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EC00000000000, some 0x407E400000000000, some 0x4082700000000000, some 0x408BA80000000000,
    some 0x407E000000000000, some 0x408A680000000000, some 0xC08D700000000000, some 0xC051400000000000, some 0x408BB80000000000,
    some 0x4072A00000000000, some 0x4089100000000000, some 0xC088300000000000, some 0xC04F000000000000, some 0xC07FB00000000000,
    some 0x4056000000000000, some 0x4062800000000000, some 0xC08E700000000000, some 0xC081B80000000000, some 0xC07B900000000000,
    some 0x408A080000000000, some 0x0000000000000000, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC018000000000000, some 0x0000000000000000, some 0x4126BAE000000000, some 0x8000000000000000,
    some 0x3FF0000000000000, some 0xBFF0000000000000, some 0x426B28599B3F4000, some 0xC222BD3F1B1A0000, some 0x8000000000000000,
    some 0xC1BC27E33A000000, some 0x8000000000000000, some 0x41A6E2171A000000, some 0xC2002ABB80680000, some 0x43A1AE6A01578522,
    some 0x0000000000000000]),
  (.halfAwayFromZero, 1, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x400599999999999A, some 0x3FF0000000000000, some 0x3FB999999999999A,
    some 0x3FD999999999999A, some 0xBFB999999999999A, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFE, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9999999999A, some 0x407E39999999999A, some 0x4082733333333333, some 0x408BA73333333333,
    some 0x407DFCCCCCCCCCCD, some 0x408A65999999999A, some 0xC08D700000000000, some 0xC051333333333333, some 0x408BB5999999999A,
    some 0x40729E6666666666, some 0x40890E6666666666, some 0xC0882CCCCCCCCCCD, some 0xC04EF33333333333, some 0xC07FAE6666666666,
    some 0x4055E00000000000, some 0x40627CCCCCCCCCCD, some 0xC08E6E6666666666, some 0xC081B40000000000, some 0xC07B900000000000,
    some 0x408A05999999999A, some 0x0000000000000000, some 0x0000000000000000, some 0xC339AAC84A2711B2, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC017333333333333, some 0x0000000000000000, some 0x4126BADF00000000, some 0xBFD999999999999A,
    some 0x3FE999999999999A, some 0xBFE3333333333333, some 0x426B28599B3F4CCD, some 0xC222BD3F1B1A6666, some 0x8000000000000000,
    some 0xC1BC27E33A19999A, some 0x8000000000000000, some 0x41A6E2171A333333, some 0xC2002ABB80680000, some 0x43A1AE6A01578522,
    some 0x0000000000000000]),
  (.halfAwayFromZero, 2, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x400570A3D70A3D71, some 0x3FF0000000000000, some 0x3FC0A3D70A3D70A4,
    some 0x3FD851EB851EB852, some 0xBFC0A3D70A3D70A4, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9999999999A, some 0x407E391EB851EB85, some 0x4082731EB851EB85, some 0x408BA73333333333,
    some 0x407DFCCCCCCCCCCD, some 0x408A653333333333, some 0xC08D6FEB851EB852, some 0xC051300000000000, some 0x408BB5AE147AE148,
    some 0x40729F3333333333, some 0x40890E6666666666, some 0xC0882CB851EB851F, some 0xC04EEE147AE147AE, some 0xC07FAD999999999A,
    some 0x4055E147AE147AE1, some 0x40627C28F5C28F5C, some 0xC08E6E28F5C28F5C, some 0xC081B451EB851EB8, some 0xC07B90A3D70A3D71,
    some 0x408A05851EB851EC, some 0x3F847AE147AE147B, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC0173D70A3D70A3D, some 0x3F847AE147AE147B, some 0x4126BADF0F5C28F6, some 0xBFD7AE147AE147AE,
    some 0x3FE8F5C28F5C28F6, some 0xBFE47AE147AE147B, some 0x426B28599B3F4C7B, some 0xC222BD3F1B1A75C3, some 0x8000000000000000,
    some 0xC1BC27E33A19999A, some 0x8000000000000000, some 0x41A6E2171A2E147B, some 0xC2002ABB8067D70A, some 0x43A1AE6A01578522,
    some 0x3FA47AE147AE147B]),
  (.halfAwayFromZero, 5, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759D, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75BFF04577D955, some 0x0000000000000000, some 0xC339AAC84A2711B1, some 0x8000000000000000,
    some 0x0000000000000000, some 0xC0173E54B48D3AE7, some 0x3F82D77318FC5048, some 0x4126BADF0FCE3151, some 0xBFD7DA5119CE075F,
    some 0x3FE91A60D4562E0A, some 0xBFE45F84CAD57BC8, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264840E1719F80,
    some 0xC1BC27E33A199D88, some 0x8000000000000000, some 0x41A6E2171A2DC5D6, some 0xC2002ABB8067D3E3, some 0x43A1AE6A01578522,
    some 0x3FA41C8216C61523]),
  (.halfAwayFromZero, 15, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FE0000000000000, some 0xBFE0000000000000, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3EDEF, some 0x3E367FCD32E2D2FB, some 0xC339AAC84A2711B1, some 0xBD6A4860BA568419,
    some 0x3D709FE6D264FD31, some 0xC0173E55524399A3, some 0x3F82D8C847970A00, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC948,
    some 0x3FE91A5F8616EA6C, some 0xBFE45F8A6078E198, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E83901128E8,
    some 0xC1BC27E33A199D80, some 0xBD5BEFB7596CC080, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA41]),
  (.halfAwayFromZero, 30, [
    some 0x3FE0000000000000, some 0x3FF8000000000001, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000001,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000001, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFF, some 0xBFDFFFFFFFFFFFFF, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB369, some 0x407E392F1A9FBE76, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333332, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F90,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECBF, some 0xC081B452BD3C3611, some 0xC07B909096BB98C7,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDA,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3E, some 0xBFD7DA45A09DC945,
    some 0x3FE91A5F8616EA69, some 0xBFE45F8A6078E195, some 0x426B28599B3F4C83, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D7F, some 0xBD5BF4CAEA53A1DB, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74]),
  (.halfAwayFromZero, 308, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFE, some 0xBFDFFFFFFFFFFFFE, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000000,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDB,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC944,
    some 0x3FE91A5F8616EA68, some 0xBFE45F8A6078E194, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D80, some 0xBD5BF4CAEA53A1DC, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74]),
  (.halfAwayFromZero, 400, [
    some 0x3FE0000000000000, some 0x3FF8000000000000, some 0x4004000000000000, some 0xBFE0000000000000, some 0xBFF8000000000000,
    some 0xC004000000000000, some 0xBFC999999999999A, some 0x4005666666666666, some 0x3FF0147AE147AE14, some 0x3FC0000000000000,
    some 0x3FD8000000000000, some 0xBFC0000000000000, some 0x3FDFFFFFFFFFFFFF, some 0xBFDFFFFFFFFFFFFF, some 0x4330000000000002,
    some 0x432FFFFFFFFFFFFF, some 0x4340000000000000, some 0x7E37E43C8800759C, some 0x7FEE42D130773B76, some 0x0000000000000001,
    some 0x7FF8000000000000, some 0x7FF0000000000000, some 0xFFF0000000000000, some 0x8000000000000000, some 0x0000000000000000,
    none, some 0x406EB9B573EAB368, some 0x407E392F1A9FBE77, some 0x40827318C7E28241, some 0x408BA7346DC5D639,
    some 0x407DFCC0EBEDFA44, some 0x408A653333333333, some 0xC08D6FEA7EF9DB23, some 0xC051304D013A92A3, some 0x408BB5B50B0F27BB,
    some 0x40729F2F837B4A23, some 0x40890E6872B020C5, some 0xC0882CB46DC5D639, some 0xC04EEE52BD3C3611, some 0xC07FADAB367A0F91,
    some 0x4055E163886594AF, some 0x40627C3C9EECBFB1, some 0xC08E6E2C3C9EECC0, some 0xC081B452BD3C3611, some 0xC07B909096BB98C8,
    some 0x408A05868DB8BAC7, some 0x3F75C4AAA7D3ED31, some 0x3E367FCD12989C92, some 0xC339AAC84A2711B1, some 0xBD6A44C9EE0EFBDB,
    some 0x3D709E6FA32D9B26, some 0xC0173E55524399A3, some 0x3F82D8C8479709FB, some 0x4126BADF0FCEAA3D, some 0xBFD7DA45A09DC944,
    some 0x3FE91A5F8616EA68, some 0xBFE45F8A6078E194, some 0x426B28599B3F4C82, some 0xC222BD3F1B1A73F1, some 0xBF264E839010E23E,
    some 0xC1BC27E33A199D80, some 0xBD5BF4CAEA53A1DC, some 0x41A6E2171A2DC652, some 0xC2002ABB8067D3E1, some 0x43A1AE6A01578522,
    some 0x3FA41D07040ACA74])]


def arredonda : IO Bool := do
  let mut ok := true
  if h : bitsRound.length * 8 < USize.size then
    let d : DataFrame [("x", .float64)] := ⟨bitsRound.length, .cons "x" (Column.ofFn _ (fun i => bitsRound[i].map Float.ofBits) h) .nil, h⟩
    for (mode, casas, esperado) in casosRound do
      let veio := (d.select sel![r := (col "x").round casas mode]).toRows.map fun r => (r.1 : Option Float).map fun x =>
        if x.isNaN then 0x7FF8000000000000 else x.toBits
      ok := (← check s!"round {casas} {repr mode}" (veio == esperado)) && ok
    ok := (← check "round sem argumentos" ((d.select sel![r := (col "x").round]).toRows == (d.select sel![r := (col "x").round 0 .halfToEven]).toRows)) && ok
  return ok

/-! ## `unpivot`, conferido com o polars 2.2.0 -/

def fu : DataFrame [("i", .utf8), ("x", .float64), ("y", .float64), ("z", .float64)] :=
  { nrows := 3, small := by frame_small, cols :=
      .cons "i" (colOf .utf8 [some "p", some "é", none]) (.cons "x" (colOf .float64 [some 1, none, some 3])
      (.cons "y" (colOf .float64 [some 4, some 5, some 6]) (.cons "z" (colOf .float64 [some 7, some 8, none]) .nil))) }

example : DataFrame [("b", .utf8), ("variable", .utf8), ("value", .int64)] := fe.unpivot ["a", "v"] (index := ["b"])
-- tipos diferentes, coluna que não existe e nome que já está em `index` não compilam
#guard_msgs (drop error) in
example := fe.unpivot ["a", "b"]
#guard_msgs (drop error) in
example := fe.unpivot ["a", "c"]
#guard_msgs (drop error) in
example := fe.unpivot ["a"] (index := ["b"]) (valueName := "b")

def despivota : IO Bool := do
  let mut ok := true
  let casos : List (String × List String × List (List String) × List String × List (List String)) := [
    ("unpivot 2 colunas", ["b", "variable", "value"], rows (fe.unpivot ["a", "v"] (index := ["b"])), ((fe.unpivot ["a", "v"] (index := ["b"])).columnNames), [["x", "a", "1"], ["y", "a", "1"], ["x", "a", "2"], ["x", "a", "null"], ["null", "a", "3"], ["x", "v", "10"], ["y", "v", "20"], ["x", "v", "30"], ["x", "v", "40"], ["null", "v", "50"]]),
    ("unpivot sem index", ["variable", "value"], rows (fe.unpivot ["v", "a"]), ((fe.unpivot ["v", "a"]).columnNames), [["v", "10"], ["v", "20"], ["v", "30"], ["v", "40"], ["v", "50"], ["a", "1"], ["a", "1"], ["a", "2"], ["a", "null"], ["a", "3"]]),
    ("unpivot texto e nomes", ["v", "a", "col", "txt"], rows (fe.unpivot ["b"] (index := ["v", "a"]) (variableName := "col") (valueName := "txt")), ((fe.unpivot ["b"] (index := ["v", "a"]) (variableName := "col") (valueName := "txt")).columnNames), [["10", "1", "b", "x"], ["20", "1", "b", "y"], ["30", "2", "b", "x"], ["40", "null", "b", "x"], ["50", "3", "b", "null"]]),
    ("unpivot float", ["i", "variable", "value"], rows (fu.unpivot ["x", "y", "z"] (index := ["i"])), ((fu.unpivot ["x", "y", "z"] (index := ["i"])).columnNames), [["p", "x", "1.000000"], ["é", "x", "null"], ["null", "x", "3.000000"], ["p", "y", "4.000000"], ["é", "y", "5.000000"], ["null", "y", "6.000000"], ["p", "z", "7.000000"], ["é", "z", "8.000000"], ["null", "z", "null"]]),
    ("unpivot vazio", ["i", "variable", "value"], rows ((fu.head 0).unpivot ["x", "y", "z"] (index := ["i"])), (((fu.head 0).unpivot ["x", "y", "z"] (index := ["i"])).columnNames), [])]
  for (nome, nomes, veio, vieram, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado && nomes == vieram)) && ok
  return ok

/-! ## `joinWith`: `how`, `suffix`, `nullsEqual` e `coalesce`, conferidos com o polars 2.2.0 -/

/-! ## Funções numéricas, conferidas com o polars 2.2.0 -/

def fx : DataFrame [("x", .float64)] :=
  { nrows := 13, small := by frame_small, cols := .cons "x" (colOf .float64 [some 0.5, some 1.5, some (-2.5), some (-0.5), some 2.675, some 1e300,
      some (0.0 / 0.0), some (1.0 / 0.0), some (-1.0 / 0.0), none, some (-0.0), some 0.0, some 27.0]) .nil }

def numericas : IO Bool := do
  let mut ok := true
  let cf (x : Float) : String := toString x
  ok := (← checkCol "ceil" (fx.select sel![m := (col "x").ceil]) [cf (1.0), cf (2.0), cf (-2.0), cf (-0.0), cf (3.0), cf (1e+300), cf (0.0 / 0.0), cf (1.0 / 0.0), cf (-1.0 / 0.0), "null", cf (-0.0), cf (0.0), cf (27.0)]) && ok
  ok := (← checkCol "floor" (fx.select sel![m := (col "x").floor]) [cf (0.0), cf (1.0), cf (-3.0), cf (-1.0), cf (2.0), cf (1e+300), cf (0.0 / 0.0), cf (1.0 / 0.0), cf (-1.0 / 0.0), "null", cf (-0.0), cf (0.0), cf (27.0)]) && ok
  ok := (← checkCol "truncate" (fx.select sel![m := (col "x").truncate]) [cf (0.0), cf (1.0), cf (-2.0), cf (-0.0), cf (2.0), cf (1e+300), cf (0.0 / 0.0), cf (1.0 / 0.0), cf (-1.0 / 0.0), "null", cf (-0.0), cf (0.0), cf (27.0)]) && ok
  ok := (← checkCol "sign" (fx.select sel![m := (col "x").sign]) [cf (1.0), cf (1.0), cf (-1.0), cf (-1.0), cf (1.0), cf (1.0), cf (0.0 / 0.0), cf (1.0), cf (-1.0), "null", cf (-0.0), cf (0.0), cf (1.0)]) && ok
  ok := (← checkCol "isFinite" (fx.select sel![m := (col "x").isFinite]) ["true", "true", "true", "true", "true", "true", "false", "false", "false", "null", "true", "true", "true"]) && ok
  ok := (← checkCol "isInfinite" (fx.select sel![m := (col "x").isInfinite]) ["false", "false", "false", "false", "false", "false", "false", "true", "true", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isNotNan" (fx.select sel![m := (col "x").isNotNan]) ["true", "true", "true", "true", "true", "true", "false", "true", "true", "null", "true", "true", "true"]) && ok
  ok := (← checkCol "fillNan 9.0" (fx.select sel![m := (col "x").fillNan 9.0]) [cf (0.5), cf (1.5), cf (-2.5), cf (-0.5), cf (2.675), cf (1e+300), cf (9.0), cf (1.0 / 0.0), cf (-1.0 / 0.0), "null", cf (-0.0), cf (0.0), cf (27.0)]) && ok
  ok := (← checkCol "cbrt" (fx.select sel![m := (col "x").cbrt]) [cf (0.7937005259840997), cf (1.1447142425533319), cf (-1.3572088082974534), cf (-0.7937005259840997), cf (1.3881655492727805), cf (1e+100), cf (0.0 / 0.0), cf (1.0 / 0.0), cf (-1.0 / 0.0), "null", cf (-0.0), cf (0.0), cf (3.0)]) && ok
  ok := (← checkCol "sign de inteiro" (fe.select sel![m := ((col "v") - 30).sign]) ["-1", "-1", "0", "1", "1"]) && ok
  return ok

def fg : DataFrame FD :=
  { nrows := 6, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 2, some 1, none, some 4, some 3, some 2])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "z", none, some "x"])
      (.cons "v" (colOf .int64 [some 7, some 8, some 9, some 11, some 12, some 13])
      (.cons "w" (colOf .int64 [some 1, some 2, some 3, some 4, some 5, some 6]) .nil))) }
def fh : DataFrame FQ := (fg.rename "a" "k").rename "b" "c"

/-- `semiJoin` e `antiJoin`, com e sem `nullsEqual`, pela coluna `v` das linhas que ficam. -/
def semiNulos : IO Bool := do
  let mut ok := true
  let vs := fun (d : DataFrame FE) => d.toRows.map fun r => (r.2.2.1.map (·.toInt)).getD (-1)
  let casos : List (String × List Int × List Int) := [
    ("semi fg ’a’ False", vs (fe.semiJoin fg "a"), [10, 20, 30, 50]),
    ("semi fg ’b’ False", vs (fe.semiJoin fg "b"), [10, 20, 30, 40]),
    ("semi fg [’a’,’b’] False", vs (fe.semiJoin fg ["a", "b"]), [20, 30]),
    ("semi fh leftRight False", vs (fe.semiJoin fh (leftRight ["a", "b"] ["k", "c"])), [20, 30]),
    ("semi sem nulos [’a’,’b’] False", vs (fe.semiJoin (fg.dropNulls) ["a", "b"]), [20, 30]),
    ("semi fg ’a’ True", vs (fe.semiJoin fg "a" (nullsEqual := true)), [10, 20, 30, 40, 50]),
    ("semi fg ’b’ True", vs (fe.semiJoin fg "b" (nullsEqual := true)), [10, 20, 30, 40, 50]),
    ("semi fg [’a’,’b’] True", vs (fe.semiJoin fg ["a", "b"] (nullsEqual := true)), [20, 30, 40, 50]),
    ("semi fh leftRight True", vs (fe.semiJoin fh (leftRight ["a", "b"] ["k", "c"]) (nullsEqual := true)), [20, 30, 40, 50]),
    ("semi sem nulos [’a’,’b’] True", vs (fe.semiJoin (fg.dropNulls) ["a", "b"] (nullsEqual := true)), [20, 30]),
    ("anti fg ’a’ False", vs (fe.antiJoin fg "a"), [40]),
    ("anti fg ’b’ False", vs (fe.antiJoin fg "b"), [50]),
    ("anti fg [’a’,’b’] False", vs (fe.antiJoin fg ["a", "b"]), [10, 40, 50]),
    ("anti fh leftRight False", vs (fe.antiJoin fh (leftRight ["a", "b"] ["k", "c"])), [10, 40, 50]),
    ("anti sem nulos [’a’,’b’] False", vs (fe.antiJoin (fg.dropNulls) ["a", "b"]), [10, 40, 50]),
    ("anti fg ’a’ True", vs (fe.antiJoin fg "a" (nullsEqual := true)), []),
    ("anti fg ’b’ True", vs (fe.antiJoin fg "b" (nullsEqual := true)), []),
    ("anti fg [’a’,’b’] True", vs (fe.antiJoin fg ["a", "b"] (nullsEqual := true)), [10]),
    ("anti fh leftRight True", vs (fe.antiJoin fh (leftRight ["a", "b"] ["k", "c"]) (nullsEqual := true)), [10]),
    ("anti sem nulos [’a’,’b’] True", vs (fe.antiJoin (fg.dropNulls) ["a", "b"] (nullsEqual := true)), [10, 40, 50])]
  for (nome, veio, esperado) in casos do
    unless veio == esperado do IO.println s!"       veio {veio}"
    ok := (← check nome (veio == esperado)) && ok
  return ok

/-- Confere os nomes das colunas e as linhas. -/
def confereJoin {σ : Schema} (nome : String) (df : DataFrame σ) (nomes : List String) (linhas : List (List String)) : IO Bool :=
  check s!"joinWith {nome}" (σ.map (·.1) == nomes && rows df == linhas)

-- os tipos também saem certos, e as opções por omissão são as do polars
example : DataFrame [("b", .utf8), ("v", .int64), ("a", .int64), ("b_right", .utf8), ("v_right", .int64), ("w", .int64)] :=
  fe.joinWith fd "a" (how := .right)
example : fe.joinWith fd "a" = fe.joinWith fd "a" (how := .inner) (suffix := "_right") (nullsEqual := false) (coalesce := none) := rfl
-- a chave `k` da esquerda saiu, então a coluna `k` da direita fica sem sufixo
example : DataFrame [("v", .int64), ("a", .int64), ("k", .utf8), ("v_right", .int64), ("w", .int64)] :=
  ((fe.drop "b").rename "a" "k").joinWith (fd.rename "b" "k") (leftRight "k" "a") (how := .right)

-- nomes repetidos não compilam: sem sufixo, ou com um que leva a um nome que já existe
#guard_msgs (drop error) in
example := fe.joinWith fd "a" (suffix := "")
#guard_msgs (drop error) in
example := (fe.rename "b" "v_r").joinWith fd "a" (suffix := "_r")
#guard_msgs (drop error) in
example := fe.joinWith fd ["a", "c"] (how := .right)

/-! ## `isBetween`, conferido com o polars 2.2.0 -/

def fbt : DataFrame [("x", .float64), ("h", .float64)] :=
  { nrows := 12, small := by frame_small, cols :=
      .cons "x" (colOf .float64 [some 1.0, some 2.0, some (0.0 / 0.0), some (-0.0), some 0.0, none, some (-5.0), some 1.5, some 2.0, some 3.0, some (0.0 / 0.0), none])
      (.cons "h" (colOf .float64 [some 2.0, some 2.0, some (0.0 / 0.0), some 2.0, some 0.0, some 2.0, some 2.0, none, none, none, some 2.0, none]) .nil) }

def intervalos : IO Bool := do
  let mut ok := true
  ok := (← checkCol "x entre 0 e 2 both" (fbt.select sel![m := (col "x").isBetween 0.0 2.0 (closed := .both)]) ["true", "true", "false", "true", "true", "null", "false", "true", "true", "false", "false", "null"]) && ok
  ok := (← checkCol "x entre 1 e h both" (fbt.select sel![m := (col "x").isBetween 1.0 (col "h") (closed := .both)]) ["true", "true", "true", "false", "false", "null", "false", "null", "null", "null", "false", "null"]) && ok
  ok := (← checkCol "x entre 0 e 2 left" (fbt.select sel![m := (col "x").isBetween 0.0 2.0 (closed := .left)]) ["true", "false", "false", "true", "true", "null", "false", "true", "false", "false", "false", "null"]) && ok
  ok := (← checkCol "x entre 1 e h left" (fbt.select sel![m := (col "x").isBetween 1.0 (col "h") (closed := .left)]) ["true", "false", "false", "false", "false", "null", "false", "null", "null", "null", "false", "null"]) && ok
  ok := (← checkCol "x entre 0 e 2 right" (fbt.select sel![m := (col "x").isBetween 0.0 2.0 (closed := .right)]) ["true", "true", "false", "false", "false", "null", "false", "true", "true", "false", "false", "null"]) && ok
  ok := (← checkCol "x entre 1 e h right" (fbt.select sel![m := (col "x").isBetween 1.0 (col "h") (closed := .right)]) ["false", "true", "true", "false", "false", "null", "false", "null", "null", "null", "false", "null"]) && ok
  ok := (← checkCol "x entre 0 e 2 none" (fbt.select sel![m := (col "x").isBetween 0.0 2.0 (closed := .none)]) ["true", "false", "false", "false", "false", "null", "false", "true", "false", "false", "false", "null"]) && ok
  ok := (← checkCol "x entre 1 e h none" (fbt.select sel![m := (col "x").isBetween 1.0 (col "h") (closed := .none)]) ["false", "false", "false", "false", "false", "null", "false", "null", "null", "null", "false", "null"]) && ok
  ok := (← check "isBetween sem closed" ((fbt.select sel![m := (col "x").isBetween 0.0 2.0]).toRows ==
    (fbt.select sel![m := (col "x").isBetween 0.0 2.0 (closed := .both)]).toRows)) && ok
  return ok

def juncoesOpcoes : IO Bool := do
  let mut ok := true
  let n := "null"
  ok := (← confereJoin "fg 'a'" (fe.joinWith fg "a")
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (coalesce := true)" (fe.joinWith fg "a" (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (coalesce := false)" (fe.joinWith fg "a" (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (nullsEqual := true) (coalesce := true)" (fe.joinWith fg "a" (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", "x", "9", "3"], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (nullsEqual := true) (coalesce := false)" (fe.joinWith fg "a" (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (nullsEqual := true) (coalesce := true)" (fe.joinWith fg ["a", "b"] (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (nullsEqual := true) (coalesce := false)" (fe.joinWith fg ["a", "b"] (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b']" (fe.joinWith fg ["a", "b"])
    ["a", "b", "v", "v_right", "w"]
    [["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"]]) && ok
  ok := (← confereJoin "fh (leftRight 'a' 'k')" (fe.joinWith fh (leftRight "a" "k"))
    ["a", "b", "v", "c", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fh (leftRight ['a', 'b'] ['k', 'c']) (nullsEqual := true) (coalesce := true)" (fe.joinWith fh (leftRight ["a", "b"] ["k", "c"]) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (suffix := '_r') (coalesce := false)" (fe.joinWith fg "a" (suffix := "_r") (coalesce := false))
    ["a", "b", "v", "a_r", "b_r", "v_r", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left)" (fe.joinWith fg "a" (how := .left))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", n, n, n], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left) (coalesce := true)" (fe.joinWith fg "a" (how := .left) (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", n, n, n], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left) (coalesce := false)" (fe.joinWith fg "a" (how := .left) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg "a" (how := .left) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", "x", "9", "3"], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg "a" (how := .left) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .left) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg ["a", "b"] (how := .left) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .left) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg ["a", "b"] (how := .left) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", n, n, n, n], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .left)" (fe.joinWith fg ["a", "b"] (how := .left))
    ["a", "b", "v", "v_right", "w"]
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", n, n], ["3", n, "50", n, n]]) && ok
  ok := (← confereJoin "fh (leftRight 'a' 'k') (how := .left)" (fe.joinWith fh (leftRight "a" "k") (how := .left))
    ["a", "b", "v", "c", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", n, n, n], ["3", n, "50", n, "12", "5"]]) && ok
  ok := (← confereJoin "fh (leftRight ['a', 'b'] ['k', 'c']) (how := .left) (nullsEqual := true) (coalesce := true)" (fe.joinWith fh (leftRight ["a", "b"] ["k", "c"]) (how := .left) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .left) (suffix := '_r') (coalesce := false)" (fe.joinWith fg "a" (how := .left) (suffix := "_r") (coalesce := false))
    ["a", "b", "v", "a_r", "b_r", "v_r", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right)" (fe.joinWith fg "a" (how := .right))
    ["b", "v", "a", "b_right", "v_right", "w"]
    [["x", "30", "2", "x", "7", "1"], ["x", "10", "1", "y", "8", "2"], ["y", "20", "1", "y", "8", "2"], [n, n, n, "x", "9", "3"], [n, n, "4", "z", "11", "4"], [n, "50", "3", n, "12", "5"], ["x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right) (coalesce := true)" (fe.joinWith fg "a" (how := .right) (coalesce := true))
    ["b", "v", "a", "b_right", "v_right", "w"]
    [["x", "30", "2", "x", "7", "1"], ["x", "10", "1", "y", "8", "2"], ["y", "20", "1", "y", "8", "2"], [n, n, n, "x", "9", "3"], [n, n, "4", "z", "11", "4"], [n, "50", "3", n, "12", "5"], ["x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right) (coalesce := false)" (fe.joinWith fg "a" (how := .right) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["2", "x", "30", "2", "x", "7", "1"], ["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"], ["3", n, "50", "3", n, "12", "5"], ["2", "x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg "a" (how := .right) (nullsEqual := true) (coalesce := true))
    ["b", "v", "a", "b_right", "v_right", "w"]
    [["x", "30", "2", "x", "7", "1"], ["x", "10", "1", "y", "8", "2"], ["y", "20", "1", "y", "8", "2"], ["x", "40", n, "x", "9", "3"], [n, n, "4", "z", "11", "4"], [n, "50", "3", n, "12", "5"], ["x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg "a" (how := .right) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["2", "x", "30", "2", "x", "7", "1"], ["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], [n, "x", "40", n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"], ["3", n, "50", "3", n, "12", "5"], ["2", "x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .right) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg ["a", "b"] (how := .right) (nullsEqual := true) (coalesce := true))
    ["v", "a", "b", "v_right", "w"]
    [["30", "2", "x", "7", "1"], ["20", "1", "y", "8", "2"], ["40", n, "x", "9", "3"], [n, "4", "z", "11", "4"], ["50", "3", n, "12", "5"], ["30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .right) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg ["a", "b"] (how := .right) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["2", "x", "30", "2", "x", "7", "1"], ["1", "y", "20", "1", "y", "8", "2"], [n, "x", "40", n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"], ["3", n, "50", "3", n, "12", "5"], ["2", "x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .right)" (fe.joinWith fg ["a", "b"] (how := .right))
    ["v", "a", "b", "v_right", "w"]
    [["30", "2", "x", "7", "1"], ["20", "1", "y", "8", "2"], [n, n, "x", "9", "3"], [n, "4", "z", "11", "4"], [n, "3", n, "12", "5"], ["30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fh (leftRight 'a' 'k') (how := .right)" (fe.joinWith fh (leftRight "a" "k") (how := .right))
    ["b", "v", "k", "c", "v_right", "w"]
    [["x", "30", "2", "x", "7", "1"], ["x", "10", "1", "y", "8", "2"], ["y", "20", "1", "y", "8", "2"], [n, n, n, "x", "9", "3"], [n, n, "4", "z", "11", "4"], [n, "50", "3", n, "12", "5"], ["x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fh (leftRight ['a', 'b'] ['k', 'c']) (how := .right) (nullsEqual := true) (coalesce := true)" (fe.joinWith fh (leftRight ["a", "b"] ["k", "c"]) (how := .right) (nullsEqual := true) (coalesce := true))
    ["v", "k", "c", "v_right", "w"]
    [["30", "2", "x", "7", "1"], ["20", "1", "y", "8", "2"], ["40", n, "x", "9", "3"], [n, "4", "z", "11", "4"], ["50", "3", n, "12", "5"], ["30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .right) (suffix := '_r') (coalesce := false)" (fe.joinWith fg "a" (how := .right) (suffix := "_r") (coalesce := false))
    ["a", "b", "v", "a_r", "b_r", "v_r", "w"]
    [["2", "x", "30", "2", "x", "7", "1"], ["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"], ["3", n, "50", "3", n, "12", "5"], ["2", "x", "30", "2", "x", "13", "6"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full)" (fe.joinWith fg "a" (how := .full))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full) (coalesce := true)" (fe.joinWith fg "a" (how := .full) (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", n, n, n], ["3", n, "50", n, "12", "5"], [n, n, n, "x", "9", "3"], ["4", n, n, "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full) (coalesce := false)" (fe.joinWith fg "a" (how := .full) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg "a" (how := .full) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "b_right", "v_right", "w"]
    [["1", "x", "10", "y", "8", "2"], ["1", "y", "20", "y", "8", "2"], ["2", "x", "30", "x", "7", "1"], ["2", "x", "30", "x", "13", "6"], [n, "x", "40", "x", "9", "3"], ["3", n, "50", n, "12", "5"], ["4", n, n, "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg "a" (how := .full) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .full) (nullsEqual := true) (coalesce := true)" (fe.joinWith fg ["a", "b"] (how := .full) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"], ["4", "z", n, "11", "4"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .full) (nullsEqual := true) (coalesce := false)" (fe.joinWith fg ["a", "b"] (how := .full) (nullsEqual := true) (coalesce := false))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", n, n, n, n], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, "x", "9", "3"], ["3", n, "50", "3", n, "12", "5"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← confereJoin "fg ['a', 'b'] (how := .full)" (fe.joinWith fg ["a", "b"] (how := .full))
    ["a", "b", "v", "a_right", "b_right", "v_right", "w"]
    [["1", "x", "10", n, n, n, n], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", n, n, n, n], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"], [n, n, n, "3", n, "12", "5"]]) && ok
  ok := (← confereJoin "fh (leftRight 'a' 'k') (how := .full)" (fe.joinWith fh (leftRight "a" "k") (how := .full))
    ["a", "b", "v", "k", "c", "v_right", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← confereJoin "fh (leftRight ['a', 'b'] ['k', 'c']) (how := .full) (nullsEqual := true) (coalesce := true)" (fe.joinWith fh (leftRight ["a", "b"] ["k", "c"]) (how := .full) (nullsEqual := true) (coalesce := true))
    ["a", "b", "v", "v_right", "w"]
    [["1", "x", "10", n, n], ["1", "y", "20", "8", "2"], ["2", "x", "30", "7", "1"], ["2", "x", "30", "13", "6"], [n, "x", "40", "9", "3"], ["3", n, "50", "12", "5"], ["4", "z", n, "11", "4"]]) && ok
  ok := (← confereJoin "fg 'a' (how := .full) (suffix := '_r') (coalesce := false)" (fe.joinWith fg "a" (how := .full) (suffix := "_r") (coalesce := false))
    ["a", "b", "v", "a_r", "b_r", "v_r", "w"]
    [["1", "x", "10", "1", "y", "8", "2"], ["1", "y", "20", "1", "y", "8", "2"], ["2", "x", "30", "2", "x", "7", "1"], ["2", "x", "30", "2", "x", "13", "6"], [n, "x", "40", n, n, n, n], ["3", n, "50", "3", n, "12", "5"], [n, n, n, n, "x", "9", "3"], [n, n, n, "4", "z", "11", "4"]]) && ok
  ok := (← check "joinWith com vazio" ((fe.joinWith (fd.head 0) "a" (how := .right)).nrows == 0 &&
    ((fe.head 0).joinWith fd "a" (how := .right)).nrows == 4 && ((fe.head 0).joinWith fd "a" (how := .full) (coalesce := true)).nrows == 4)) && ok
  return ok

#print axioms DataFrame.toRows_joinWith
#print axioms Expr.eval_round
#print axioms DataFrame.toRows_semiJoinNulls
#print axioms DataFrame.toRows_antiJoinNulls
#print axioms DataFrame.toRows_fullJoin
#print axioms DataFrame.toRows_unpivot
#print axioms DataFrame.toRows_crossJoin
#print axioms Expr.eval_ceil
#print axioms Expr.eval_floor
#print axioms Expr.eval_truncate
#print axioms CeilBits.ceilF_spec
#print axioms CeilBits.ceilF_nonfinite
#print axioms CeilBits.ceilF_sign
#print axioms CeilBits.floorF_spec
#print axioms CeilBits.floorF_nonfinite
#print axioms CeilBits.floorF_sign
#print axioms CeilBits.truncF_spec
#print axioms CeilBits.truncF_nonfinite
#print axioms CeilBits.truncF_sign
#print axioms Expr.eval_cbrt
#print axioms Expr.eval_sign
#print axioms Expr.eval_isFinite
#print axioms Expr.eval_isInfinite
#print axioms Expr.eval_isNotNan
#print axioms Expr.eval_fillNan
#print axioms DataFrame.nrows_crossJoin
#print axioms Expr.eval_isBetween
#print axioms DataFrame.toRows_joinOn
#print axioms isInK
#print axioms clipK
#print axioms DataFrame.toRows_semiJoinOn
#print axioms DataFrame.toRows_antiJoinOn
#print axioms DataFrame.nrows_joinOn_left

/-! ## `isIn`, `abs` e `clip`, conferidos com o polars 2.2.0 -/

def fin : DataFrame [("x", .float64)] :=
  { nrows := 9, small := by frame_small, cols :=
      .cons "x" (colOf .float64 [some 1.0, some 2.0, some (0.0 / 0.0), some (-0.0), some 0.0, none, some (-5.0), some (-1.0 / 0.0), some 7.0]) .nil }
def tin : DataFrame [("s", .utf8)] :=
  { nrows := 7, small := by frame_small, cols :=
      .cons "s" (colOf .utf8 [some "ação", some "a", some "", none, some "abcdefghij", some "A", some "acao"]) .nil }
def iin : DataFrame [("i", .int64)] :=
  { nrows := 6, small := by frame_small, cols := .cons "i" (colOf .int64 [some Int64.minValue, some (-1), some 5, some 0, none, some 40]) .nil }

def pertinencia : IO Bool := do
  let mut ok := true
  let cf (x : Float) : String := toString x
  ok := (← checkCol "isIn com NaN" (fin.select sel![m := (col "x").isIn [0.0 / 0.0, 0.0]]) ["false", "false", "true", "true", "true", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isIn -0.0" (fin.select sel![m := (col "x").isIn [-0.0, 2.0]]) ["false", "true", "false", "true", "true", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isIn []" (fin.select sel![m := (col "x").isIn []]) ["false", "false", "false", "false", "false", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isIn longo" (fin.select sel![m := (col "x").isIn [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0, 18.0, 19.0]]) ["true", "true", "false", "false", "false", "null", "false", "false", "true"]) && ok
  ok := (← checkCol "isIn texto" (tin.select sel![m := (col "s").isIn ["ação", "", "abcdefghij"]]) ["true", "false", "true", "null", "true", "false", "false"]) && ok
  ok := (← checkCol "isIn um texto" (tin.select sel![m := (col "s").isIn ["a"]]) ["false", "true", "false", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isIn texto vazio" (tin.select sel![m := (col "s").isIn []]) ["false", "false", "false", "null", "false", "false", "false"]) && ok
  ok := (← checkCol "isIn texto longo" (tin.select sel![m := (col "s").isIn ["ação", "A", "p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9", "p10", "p11", "p12", "p13", "p14", "p15", "p16", "p17", "p18", "p19"]]) ["true", "false", "false", "null", "false", "true", "false"]) && ok
  ok := (← checkCol "isIn inteiro" (iin.select sel![m := (col "i").isIn [5, -1]]) ["false", "true", "true", "false", "null", "false"]) && ok
  ok := (← checkCol "isIn inteiro longo" (iin.select sel![m := (col "i").isIn [0, -1, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]]) ["false", "true", "false", "true", "null", "true"]) && ok
  ok := (← checkCol "abs inteiro" (iin.select sel![m := (col "i").abs]) ["-9223372036854775808", "1", "5", "0", "null", "40"]) && ok
  ok := (← checkCol "abs" (fin.select sel![m := (col "x").abs]) [cf (1.0), cf (2.0), cf (0.0 / 0.0), cf (0.0), cf (0.0), "null", cf (5.0), cf (1.0 / 0.0), cf (7.0)]) && ok
  ok := (← checkCol "clip inteiro" (iin.select sel![m := (col "i").clip (-1) 5]) ["-1", "-1", "5", "0", "null", "5"]) && ok
  ok := (← checkCol "clip 0.0 1.0" (fin.select sel![m := (col "x").clip 0.0 1.0]) [cf (1.0), cf (1.0), cf (0.0 / 0.0), cf (-0.0), cf (0.0), "null", cf (0.0), cf (0.0), cf (1.0)]) && ok
  ok := (← checkCol "clip -0.0 1.0" (fin.select sel![m := (col "x").clip (-0.0) 1.0]) [cf (1.0), cf (1.0), cf (0.0 / 0.0), cf (-0.0), cf (0.0), "null", cf (-0.0), cf (-0.0), cf (1.0)]) && ok
  ok := (← checkCol "clip nan nan" (fin.select sel![m := (col "x").clip (0.0 / 0.0) (0.0 / 0.0)]) [cf (1.0), cf (2.0), cf (0.0 / 0.0), cf (-0.0), cf (0.0), "null", cf (-5.0), cf (-1.0 / 0.0), cf (7.0)]) && ok
  ok := (← checkCol "clip 3.0 1.0" (fin.select sel![m := (col "x").clip 3.0 1.0]) [cf (3.0), cf (3.0), cf (0.0 / 0.0), cf (3.0), cf (3.0), "null", cf (3.0), cf (3.0), cf (1.0)]) && ok
  ok := (← checkCol "clip -inf 1.5" (fin.select sel![m := (col "x").clip (-1.0 / 0.0) 1.5]) [cf (1.0), cf (1.5), cf (0.0 / 0.0), cf (-0.0), cf (0.0), "null", cf (-5.0), cf (-1.0 / 0.0), cf (1.5)]) && ok
  ok := (← checkCol "clip 1.5 inf" (fin.select sel![m := (col "x").clip 1.5 (1.0 / 0.0)]) [cf (1.5), cf (2.0), cf (0.0 / 0.0), cf (1.5), cf (1.5), "null", cf (1.5), cf (1.5), cf (7.0)]) && ok
  return ok

/-! ## Pular row groups -/

abbrev G : Schema := [("i", .int64), ("f", .float64), ("s", .utf8), ("d", .timestamp), ("n", .int64)]

/-- 6 row groups de 8 linhas; `n` é toda nula no bloco 2, e o bloco 4 tem um `NaN` em `f`. -/
def dg : DataFrame G :=
  let n := 48
  have h : n * 8 < USize.size := by frame_small
  { nrows := n, small := h, cols :=
      .cons "i" (.ofFn n (fun k => some (Int64.ofNat k)) h)
      (.cons "f" (.ofFn n (fun k => some (if k.val == 35 then 0.0 / 0.0 else k.val.toFloat / 2)) h)
      (.cons "s" (.ofFn n (fun k => some s!"t{10 + k.val}") h)
      (.cons "d" (.ofFn n (fun k => some ⟨Int64.ofNat (k.val * 86400000000)⟩) h)
      (.cons "n" (.ofFn n (fun k => if k.val / 8 == 2 then none else some 1) h) .nil)))) }

/-- O plano dá as linhas de ler tudo, inclusive com os blocos `fora` destruídos no arquivo, e o filtro
aceita exatamente os outros blocos. -/
def pula (nome : String) (bs : ByteArray) (e : Expr G .bool) (fora : List Nat) : IO Bool := do
  let fm ← IO.ofExcept (Parquet.readFooter bs)
  let lidos := fm.rowGroups.toList.map fun rg => e.mayPass (Parquet.groupStats G fm rg)
  let mut ruim := bs
  for k in fora do
    for cm in fm.rowGroups[k]!.2 do
      let ini := min cm.dataPageOffset (cm.dictPageOffset.getD cm.dataPageOffset)
      for i in [ini : ini + cm.totalCompressed] do
        ruim := ruim.set! i 0xff
  let p := (scanParquet G "x").filter e |>.select sel![col "i", col "n"]
  let um (r : Except String (DataFrame [("i", .int64), ("n", .int64)])) := r.toOption.map rows
  let tudo := um (ScanPlan.runWith (fun _ => .ok bs) p)
  let ok1 ← check s!"pula {nome}: blocos" (lidos == (List.range 6).map fun k => !fora.contains k)
  let ok2 ← check s!"pula {nome}: linhas" (tudo.isSome && um (ScanPlan.exec (fun _ => .ok ruim) p) == tudo)
  let p' := (scanParquet G "x" (useStatistics := false)).filter e |>.select sel![col "i", col "n"]
  let ok3 ← check s!"pula {nome}: sem estatísticas, lê todos"
    (um (ScanPlan.exec (fun _ => .ok bs) p') == tudo && (um (ScanPlan.exec (fun _ => .ok ruim) p')).isSome == fora.isEmpty)
  return ok1 && ok2 && ok3

def blocos : IO Bool := do
  let bs ← IO.ofExcept (Parquet.writeBytes dg { rowGroupRows := 8 })
  let mut ok := true
  let i : Expr G .int64 := col "i"
  let f : Expr G .float64 := col "f"
  let d : Expr G .timestamp := col "d"
  let n : Expr G .int64 := col "n"
  let casos : List (String × Expr G .bool × List Nat) := [
    ("i > 30", i >. 30, [0, 1, 2]),
    ("i >= 31", i >=. 31, [0, 1, 2]),
    ("i < 8", i <. 8, [1, 2, 3, 4, 5]),
    ("i <= 8", i <=. 8, [2, 3, 4, 5]),
    ("i == 17", i ==. 17, [0, 1, 3, 4, 5]),
    ("i != 17", i !=. 17, []),
    ("17 != i", Expr.ne (lit (17 : Int64)) i, []),
    ("10 < i", Expr.lt (lit (10 : Int64)) i, [0]),
    ("entre 10 e 20", i.isBetween (lit (10 : Int64)) (lit (20 : Int64)), [0, 3, 4, 5]),
    ("8 <= i < 32", i.isBetween (lit (8 : Int64)) (lit (32 : Int64)) (closed := .left), [0, 4, 5]),
    ("7 < i <= 32", i.isBetween (lit (7 : Int64)) (lit (32 : Int64)) (closed := .right), [0, 5]),
    ("7 < i < 32", i.isBetween (lit (7 : Int64)) (lit (32 : Int64)) (closed := .none), [0, 4, 5]),
    ("i < 3 ou i > 45", (i <. 3) ||| (i >. 45), [1, 2, 3, 4]),
    ("i > 100", i >. 100, [0, 1, 2, 3, 4, 5]),
    ("f < 4", f <. 4.0, [1, 2, 3, 4, 5]),
    ("f > 20, com NaN possível", f >. 20.0, []),
    ("f == 10", f ==. 10.0, [0, 1, 3, 4, 5]),
    ("f < NaN", f <. (0.0 / 0.0), []),
    ("f == NaN", f ==. (0.0 / 0.0), []),
    ("s == t20", Expr.eq (col "s") (lit "t20"), [0, 2, 3, 4, 5]),
    ("d >= 1970-02-02", Expr.ge d (lit (Timestamp.datetime 1970 2 2)), [0, 1, 2, 3]),
    ("n nulo", n.isNull, [0, 1, 3, 4, 5]),
    ("conta sobre a coluna", i + 1 >. 30, [])]
  for (nome, e, fora) in casos do
    ok := (← pula nome bs e fora) && ok
  return ok

#print axioms DataFrame.toRows_withWindows
#print axioms Expr.rank_f
#print axioms Expr.rankAverage_f
#print axioms AggExpr.evalAt_over
#print axioms StrExpr.eval_contains
#print axioms StrExpr.eval_slice
#print axioms StrExpr.eval_toLowercase
#print axioms StrExpr.eval_toUppercase
#print axioms Timestamp.truncate_fixed
#print axioms ScanPlan.denote_optimize
#print axioms PlanOf.denote_groupBy
#print axioms AggStream.streamAgg_spec
#print axioms ScanPlan.runWith_implements
#print axioms ScanPlan.runCols_implements
#print axioms Timestamp.date_datetime
#print axioms Instant.time_spec
#print axioms Instant.truncate_fixed
#print axioms Instant.date_ofDate
#print axioms Instant.toInt_totalDays
#print axioms TimestampMs.toInt_datetime
#print axioms TimestampNs.toInt_datetime
#print axioms Stamp.conv_floor
#print axioms Stamp.conv_exact
#print axioms Stamp.conv_none
#print axioms Stamp.conv_conv
#print axioms InstantExpr.eval_truncate
#print axioms InstantDurationDt.eval_totalDays
#print axioms DataFrame.castExact_ok
#print axioms Time.ofInt?_eq_some
#print axioms Time.toInt_hms
#print axioms Time.parts_spec
#print axioms Time.parts_hms
#print axioms Time.cast_int64
#print axioms Stamp.time_spec
#print axioms Stamp.combine_floor
#print axioms Stamp.combine_exact
#print axioms Stamp.combine_split
#print axioms DateExpr.eval_combine
#print axioms Parquet.microsToNanos_exact
#print axioms Decimal.ofUnits?_eq_some
#print axioms Decimal.Exact.units?_spec
#print axioms Decimal.of_spec
#print axioms Parquet.nanosCols_row
#print axioms join_seguro
#print axioms ScanPlan.exec_spec
#print axioms cumMax_spec
#print axioms getElem?_diffList
#print axioms getElem?_fill
#print axioms Timestamp.days_hour_datetime
#print axioms StrExpr.eval_replace
#print axioms replaceList_first
#print axioms StrExpr.stripList_spec
#print axioms toRows_topK
#print axioms toRows_bottomK
#print axioms StrExpr.eval_stripChars
#print axioms getElem?_rollList
#print axioms WinKern.rollRun_ok

/-! ## Muitas colunas novas numa tabela larga

19 colunas e 8 novas na mesma chamada compilam sem `synthInstance.maxSize`. -/

abbrev Larga : Schema := [
  ("c00", .int64), ("c01", .float64), ("c02", .utf8), ("c03", .int64), ("c04", .float64), ("c05", .utf8), ("c06", .int64),
  ("c07", .float64), ("c08", .utf8), ("c09", .int64), ("c10", .float64), ("c11", .utf8), ("c12", .int64), ("c13", .float64),
  ("c14", .utf8), ("c15", .int64), ("c16", .float64), ("c17", .utf8), ("c18", .int64)]

def larga : DataFrame Larga := DataFrame.ofRows _ [
  (some 1, some 11.5, some "a2", some 4, some 14.5, some "a5", some 7, some 17.5, some "a8", some 10, some 20.5, some "a11", some 13, some 23.5, some "a14", some 16, some 26.5, some "a17", some 19, ()),
  (none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, ()),
  (some 40, some 31.5, some "é2", some 43, some 34.5, some "é5", some 46, some 37.5, some "é8", some 49, some 40.5, some "é11", some 52, some 43.5, some "é14", some 55, some 46.5, some "é17", some 58, ())]

/-- `c02` e `c17` mudam de tipo no lugar, e as 8 novas vão para o fim. -/
def largaMais : DataFrame [
  ("c00", .int64), ("c01", .float64), ("c02", .int64), ("c03", .int64), ("c04", .float64), ("c05", .utf8), ("c06", .int64),
  ("c07", .float64), ("c08", .utf8), ("c09", .int64), ("c10", .float64), ("c11", .utf8), ("c12", .int64), ("c13", .float64),
  ("c14", .utf8), ("c15", .int64), ("c16", .float64), ("c17", .float64), ("c18", .int64), ("n0", .float64), ("n1", .float64),
  ("n2", .float64), ("n3", .float64), ("n4", .int64), ("n5", .bool), ("n6", .utf8), ("n7", .int64)] :=
  larga.withColumns sel![c02 := col "c00", c17 := col "c16", n0 := col "c01" + 0.5, n1 := col "c01" * 2.0, n2 := col "c16" - col "c01", n3 := (col "c00").cast .float64, n4 := (col "c17").str.lenChars, n5 := (col "c18").isNull, n6 := (col "c02").str.toUppercase, n7 := col "c18" + 1]

/-- O mesmo, uma coluna por chamada: as trocas por último, porque as novas leem os valores de antes. -/
def largaUma := larga
    |>.withColumns sel![n0 := col "c01" + 0.5]
    |>.withColumns sel![n1 := col "c01" * 2.0]
    |>.withColumns sel![n2 := col "c16" - col "c01"]
    |>.withColumns sel![n3 := (col "c00").cast .float64]
    |>.withColumns sel![n4 := (col "c17").str.lenChars]
    |>.withColumns sel![n5 := (col "c18").isNull]
    |>.withColumns sel![n6 := (col "c02").str.toUppercase]
    |>.withColumns sel![n7 := col "c18" + 1]
    |>.withColumns sel![c02 := col "c00"]
    |>.withColumns sel![c17 := col "c16"]

def largaJanelas := larga.withWindows sel![w0 := (col "c00").shift 1, w1 := (col "c01").cumSum, w2 := (col "c18").cumMax, w3 := (col "c16").diff, w4 := (col "c02").forwardFill, w5 := (col "c03").rank .min, w6 := (col "c17").shift (-1), w7 := (col "c00").cumSum.over ["c03"]]
def largaJanelasUma := larga
    |>.withWindows sel![w0 := (col "c00").shift 1]
    |>.withWindows sel![w1 := (col "c01").cumSum]
    |>.withWindows sel![w2 := (col "c18").cumMax]
    |>.withWindows sel![w3 := (col "c16").diff]
    |>.withWindows sel![w4 := (col "c02").forwardFill]
    |>.withWindows sel![w5 := (col "c03").rank .min]
    |>.withWindows sel![w6 := (col "c17").shift (-1)]
    |>.withWindows sel![w7 := (col "c00").cumSum.over ["c03"]]

def colunasNovas : IO Bool := do
  let mut ok := true
  ok := (← check "19 colunas, 8 novas e 2 trocadas" (rows largaMais == rows largaUma && (rows largaMais).length == 3)) && ok
  ok := (← check "19 colunas e 8 janelas novas" (rows largaJanelas == rows largaJanelasUma)) && ok
  ok := (← check "19 colunas e 8 novas no plano" (rows (larga.lazy.withColumns sel![n0 := col "c01" + 0.5, n1 := col "c01" * 2.0, n2 := col "c16" - col "c01", n3 := (col "c00").cast .float64, n4 := (col "c17").str.lenChars, n5 := (col "c18").isNull, n6 := (col "c02").str.toUppercase, n7 := col "c18" + 1]).collect ==
    rows (larga.withColumns sel![n0 := col "c01" + 0.5, n1 := col "c01" * 2.0, n2 := col "c16" - col "c01", n3 := (col "c00").cast .float64, n4 := (col "c17").str.lenChars, n5 := (col "c18").isNull, n6 := (col "c02").str.toUppercase, n7 := col "c18" + 1]))) && ok
  return ok

/-! ## Mínimo e máximo entre colunas e dias entre datas, conferidos com o polars 2.2.0 -/

def hx : DataFrame [("a", .float64), ("b", .float64), ("c", .float64)] :=
  { nrows := 11, small := by frame_small, cols := .cons "a" (colOf .float64 [some (1.0), some (0.0 / 0.0), some (-0.0), some (0.0), none, none, some (0.0 / 0.0), some (3.0), none, some (-1.0 / 0.0), some (2.0)])
      (.cons "b" (colOf .float64 [some (0.0 / 0.0), some (1.0), some (0.0), some (-0.0), some (0.0 / 0.0), none, some (0.0 / 0.0), some (-4.0), some (5.0), some (1.0 / 0.0), none])
      (.cons "c" (colOf .float64 [some (2.0), none, some (-1.0), some (-0.0), none, none, some (0.0 / 0.0), some (3.5), some (4.0), some (0.0 / 0.0), some (0.0 / 0.0)]) .nil)) }
def hs : DataFrame [("a", .utf8), ("b", .utf8)] :=
  { nrows := 5, small := by frame_small, cols := .cons "a" (colOf .utf8 [some "b", none, some "ação", some "", none]) (.cons "b" (colOf .utf8 [some "a", some "c", some "acao", none, none]) .nil) }
def ht : DataFrame [("a", .timestamp), ("b", .timestamp)] :=
  { nrows := 7, small := by frame_small, cols := .cons "a" (colOf .timestamp [some ⟨1672704000000000⟩, some ⟨1672531200000000⟩, some ⟨1672703999000000⟩, none, some ⟨1709251200000000⟩, some ⟨-62135596800000000⟩, some ⟨1672531200000000⟩])
      (.cons "b" (colOf .timestamp [some ⟨1672531200000000⟩, some ⟨1672660800000000⟩, some ⟨1672531200000000⟩, some ⟨1672531200000000⟩, some ⟨1677628800000000⟩, some ⟨253402214400000000⟩, none]) .nil) }

def entreColunas : IO Bool := do
  let mut ok := true
  let cf (x : Float) : String := toString x
  ok := (← checkCol "min_horizontal float64" (hx.select sel![m := minHorizontal [col "a", col "b", col "c"]]) [cf (1.0), cf (1.0), cf (-1.0), cf (-0.0), cf (0.0 / 0.0), "null", cf (0.0 / 0.0), cf (-4.0), cf (4.0), cf (-1.0 / 0.0), cf (2.0)]) && ok
  ok := (← checkCol "min_horizontal dois" (hx.select sel![m := minHorizontal [col "a", col "b"]]) [cf (1.0), cf (1.0), cf (0.0), cf (-0.0), cf (0.0 / 0.0), "null", cf (0.0 / 0.0), cf (-4.0), cf (5.0), cf (-1.0 / 0.0), cf (2.0)]) && ok
  ok := (← checkCol "min_horizontal com literal" (hx.select sel![m := minHorizontal [col "a", lit 1.5]]) [cf (1.0), cf (1.5), cf (-0.0), cf (0.0), cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (-1.0 / 0.0), cf (1.5)]) && ok
  ok := (← checkCol "min_horizontal texto" (hs.select sel![m := minHorizontal [col "a", col "b"]]) ["a", "c", "acao", "", "null"]) && ok
  ok := (← checkCol "min_horizontal de uma" (hs.select sel![m := minHorizontal [col "a"]]) ["b", "null", "ação", "", "null"]) && ok
  ok := (← checkCol "max_horizontal float64" (hx.select sel![m := maxHorizontal [col "a", col "b", col "c"]]) [cf (2.0), cf (1.0), cf (0.0), cf (-0.0), cf (0.0 / 0.0), "null", cf (0.0 / 0.0), cf (3.5), cf (5.0), cf (1.0 / 0.0), cf (2.0)]) && ok
  ok := (← checkCol "max_horizontal dois" (hx.select sel![m := maxHorizontal [col "a", col "b"]]) [cf (1.0), cf (1.0), cf (0.0), cf (-0.0), cf (0.0 / 0.0), "null", cf (0.0 / 0.0), cf (3.0), cf (5.0), cf (1.0 / 0.0), cf (2.0)]) && ok
  ok := (← checkCol "max_horizontal com literal" (hx.select sel![m := maxHorizontal [col "a", lit 1.5]]) [cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (1.5), cf (3.0), cf (1.5), cf (1.5), cf (2.0)]) && ok
  ok := (← checkCol "max_horizontal texto" (hs.select sel![m := maxHorizontal [col "a", col "b"]]) ["b", "c", "ação", "", "null"]) && ok
  ok := (← checkCol "max_horizontal de uma" (hs.select sel![m := maxHorizontal [col "a"]]) ["b", "null", "ação", "", "null"]) && ok
  ok := (← checkCol "dt.total_days" (ht.select sel![m := (col "a" - col "b").dt.totalDays]) ["2", "-1", "1", "null", "366", "-3652058", "null"]) && ok
  ok := (← checkCol "dt.total_days ao contrário" (ht.select sel![m := (col "b" - col "a").dt.totalDays]) ["-2", "1", "-1", "null", "-366", "3652058", "null"]) && ok
  return ok

#print axioms DataFrame.eval_minHorizontal
#print axioms DataFrame.eval_maxHorizontal
#print axioms DataFrame.eval_minHorizontal_eq_none
#print axioms DataFrame.eval_maxHorizontal_eq_none
#print axioms DType.minOf_le
#print axioms DType.le_maxOf
#print axioms DurationDtExpr.eval_totalDays
#print axioms Timestamp.toInt_totalDays

/-! ## `group_by` lendo alguns row groups por vez -/

abbrev GS : Schema := [("k", .utf8), ("i", .int64), ("f", .float64), ("x", .float64), ("n", .int32), ("b", .bool)]

/-- Chaves com nulos, `NaN` e os dois zeros; valores cuja soma depende da ordem e dos blocos. -/
def muitas (m : Nat) : DataFrame GS := DataFrame.ofRows GS <| (List.range m).map fun j =>
  let h := (j * 7919 + 13) % 100003
  (if h % 11 == 0 then none else some s!"chave {h % 37}",
   some (Int64.ofNat j),
   if h % 13 == 0 then none else some (if h % 5 == 0 then -0.0 else if h % 5 == 1 then 0.0 else if h % 5 == 2 then 0.0/0.0 else (h % 3).toFloat),
   if h % 17 == 0 then none else some ((h.toFloat - 50000.0) * 1.1 / 3.0 + 1.0e9 / (j + 1).toFloat),
   if h % 19 == 0 then none else some (Int32.ofNat (h % 1000)),
   some (h % 2 == 0), ())

/-- As linhas com os `float64` bit a bit: o texto de um número esconde os últimos dígitos. -/
def Row.bits : {σ : Schema} → Row σ → List (Option (UInt64 ⊕ String))
  | [], _ => []
  | (_, .float64) :: _, r => r.1.map (fun x => .inl (Float.toBits x)) :: Row.bits r.2
  | (_, t) :: _, r => r.1.map (fun x => .inr (toString (repr (t.enc x)))) :: Row.bits r.2

/-- O plano dá, bit a bit, o que ler tudo dá; `porPartes` diz se ele deve ter agrupado durante a leitura. -/
def emPartes {σ κ α ρ : Schema} (nome : String) (bs : ByteArray) (p : ScanPlan σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ)
    (porPartes : Bool) : IO Bool := do
  let files : Files := fun _ => .ok bs
  let q : ScanPlan ρ := .groupAgg p ks as A
  let bits (r : Except String (DataFrame ρ)) := r.toOption.map fun d => d.toRows.map Row.bits
  let tudo := bits (ScanPlan.runWith files q false)
  let ok1 ← check s!"{nome}: igual a ler tudo" (tudo.isSome && bits (ScanPlan.exec files q) == tudo)
  let direto := AggStream.streamAgg files p ks as A 16 30000
  let ok2 ← check s!"{nome}: {if porPartes then "agrupa durante a leitura" else "lê tudo"}" (direto.isSome == porPartes)
  let ok3 ← if porPartes then check s!"{nome}: o caminho direto" (bits (direto.elim (.error "") .ok) == tudo) else pure true
  return ok1 && ok2 && ok3

abbrev GP : Schema := [("a", .int8), ("u", .uint16), ("k", .int64), ("v", .uint32), ("w", .uint64)]

/-- Inteiros de 8 e 16 bits e sem sinal, com nulos e os extremos de cada tipo; as somas passam do que cabe neles. -/
def pequenos (m : Nat) : DataFrame GP := DataFrame.ofRows GP <| (List.range m).map fun j =>
  let h := (j * 7919 + 13) % 100003
  (if h % 11 == 0 then none else some (Int8.ofInt ((h % 256 : Nat) - 128)),
   if h % 13 == 0 then none else some (UInt16.ofNat (65535 - h % 3000 * 21)),
   some (Int64.ofNat (h % 23)),
   if h % 17 == 0 then none else some (UInt32.ofNat (4294967295 - h % 3000 * 1000003)),
   if h % 19 == 0 then none else some (UInt64.ofNat (18446744073709551615 - h % 3000 * 5000000000000003)), ())

/-- `group_by` por janelas com `int8`, `uint16`, `uint32` e `uint64`, contra o `DataFrame.groupBy`. -/
def pequenosEmPartes : IO Bool := do
  let df := pequenos 60000
  let bs ← IO.ofExcept (Parquet.writeBytes df { rowGroupRows := 7001 })
  let scan : ScanPlan GP := scanParquet GP "p"
  let mut ok := true
  let as := aggs![n := len, sa := (col "a").sum, su := (col "u").sum, menorA := (col "a").min, maiorA := (col "a").max,
    menorU := (col "u").min, maiorU := (col "u").max,
    sv := (col "v").sum, menorV := (col "v").min, maiorV := (col "v").max, sw := (col "w").sum, menorW := (col "w").min, maiorW := (col "w").max, ca := (col "a").count, nu := (col "u").nullCount]
  -- o tipo da soma é `int64`
  let soma : DataFrame [("k", .int64), ("sa", .int64), ("su", .int64)] :=
    (df.groupBy ["k"]).agg aggs![sa := (col "a").sum, su := (col "u").sum]
  let janelas : Option (DataFrame [("k", .int64), ("sa", .int64), ("su", .int64)]) :=
    AggStream.streamAgg (fun _ => .ok bs) scan sel![k := col "k"] aggs![sa := (col "a").sum, su := (col "u").sum] inferInstance 16 15000
  ok := (← check "int8 e uint16: a soma em int64" (janelas.map rows == some (rows soma))) && ok
  -- em `uint32` e `uint64`, a soma exata módulo 2³² e 2⁶⁴
  let semSinal : Option (DataFrame [("sv", .uint32), ("sw", .uint64)]) :=
    AggStream.streamAgg (fun _ => .ok bs) scan .nil aggs![sv := (col "v").sum, sw := (col "w").sum] inferInstance 16 15000
  let exata (m : Nat) (f : Row GP → Nat) : Nat := (df.toRows.map f).sum % m
  ok := (← check "uint32 e uint64: a soma dá a volta" (semSinal.map rows == some [[toString (exata (2 ^ 32) fun r => (r.2.2.2.1.map UInt32.toNat).getD 0),
    toString (exata (2 ^ 64) fun r => (r.2.2.2.2.1.map UInt64.toNat).getD 0)]])) && ok
  let confere {κ ρ : Schema} (nome : String) (d : DataFrame ρ) (ks : Exprs GP κ) (A : SAppend κ _ ρ) : IO Bool := do
    let r := AggStream.streamAgg (fun _ => .ok bs) scan ks as A 16 15000
    check s!"{nome}: por janelas, igual ao DataFrame.groupBy" (r.map (·.toRows.map Row.bits) == some (d.toRows.map Row.bits))
  ok := (← confere "chave int64" ((df.groupBy ["k"]).agg as) sel![k := col "k"] inferInstance) && ok
  ok := (← confere "chave int8" ((df.groupBy ["a"]).agg as) sel![a := col "a"] inferInstance) && ok
  ok := (← confere "chaves int8 e uint16" ((df.groupBy ["a", "u"]).agg as) sel![a := col "a", u := col "u"] inferInstance) && ok
  ok := (← confere "chave uint32" ((df.groupBy ["v"]).agg as) sel![v := col "v"] inferInstance) && ok
  ok := (← confere "chaves uint64 e int8" ((df.groupBy ["w", "a"]).agg as) sel![w := col "w", a := col "a"] inferInstance) && ok
  -- a média de inteiros não é do kernel: o plano lê tudo
  ok := (← emPartes "média de int8" bs scan sel![k := col "k"] aggs![ma := (col "a").mean, su := (col "u").sum] inferInstance false) && ok
  return ok

def leituraEmPartes : IO Bool := do
  let mut ok := true
  -- cortes de 7001 linhas: nenhum cai num limite de bloco da soma (65 536)
  let bs ← IO.ofExcept (Parquet.writeBytes (muitas 150000) { rowGroupRows := 7001 })
  let scan : ScanPlan GS := scanParquet GS "m"
  let todas := aggs![n := len, sx := (col "x").sum, mx := (col "x").mean, menor := (col "x").min, maior := (col "x").max,
    si := (col "i").sum, sn := (col "n").sum, menorN := (col "n").min, maiorI := (col "i").max, cx := (col "x").count, nx := (col "x").nullCount,
    maiorB := (col "b").max, conta := (col "x" * 2.0 + 1.0).sum]
  ok := (← emPartes "chave de texto" bs scan sel![k := col "k"] todas inferInstance true) && ok
  ok := (← emPartes "chave float64" bs scan sel![f := col "f"] todas inferInstance true) && ok
  ok := (← emPartes "duas chaves" bs scan sel![k := col "k", b := col "b"] todas inferInstance true) && ok
  ok := (← emPartes "chave calculada" bs scan sel![r := col "i" % 10] todas inferInstance true) && ok
  ok := (← emPartes "sem chaves" bs scan .nil todas inferInstance true) && ok
  ok := (← emPartes "com filtro que pula blocos" bs (scan.filter (col "i" >. 60000)) sel![k := col "k"] todas inferInstance true) && ok
  ok := (← emPartes "filtro, select e withColumns" bs (scan.filter (col "n" >. 500) |>.withColumns sel![i := col "i" + 1]
    |>.filter (col "b")) sel![k := col "k"] todas inferInstance true) && ok
  ok := (← emPartes "filtro que tira tudo" bs (scan.filter (col "n" >. 5000)) sel![k := col "k"] todas inferInstance false) && ok
  ok := (← emPartes "nenhuma linha passa, mas os blocos são lidos" bs (scan.filter (col "n" + 0 >. 5000)) sel![k := col "k"] todas inferInstance true) && ok
  ok := (← emPartes "mediana não é do kernel" bs scan sel![k := col "k"] aggs![m := (col "x").median] inferInstance false) && ok
  ok := (← emPartes "head antes do group_by" bs (scan.head 50000) sel![k := col "k"] todas inferInstance false) && ok
  ok := (← emPartes "grupos demais" bs scan sel![i := col "i"] aggs![n := len, sx := (col "x").sum] inferInstance false) && ok
  let poucos ← IO.ofExcept (Parquet.writeBytes (muitas 3000) { rowGroupRows := 1000 })
  ok := (← emPartes "poucos row groups" poucos scan sel![k := col "k"] todas inferInstance false) && ok
  -- pela API, com a ordem por cima
  let p := ((scan.filter (col "i" >. 100)).groupBy ["k"]).agg aggs![n := len, sx := (col "x").sum] |>.sort [desc (col "sx")] |>.head 5
  let files : Files := fun _ => .ok bs
  ok := (← check "group_by, sort e head" ((ScanPlan.exec files p).toOption.map rows == (ScanPlan.runWith files p false).toOption.map rows)) && ok
  return ok

/-! ## Filtros no plano, sem copiar as linhas -/

/-- O plano, com e sem otimização, dá as linhas de `esperado`, feitas com os verbos imediatos. -/
def noPlano {σ : Schema} (nome : String) (p : Plan σ) (esperado : DataFrame σ) : IO Bool := do
  let e := rows esperado
  let mut ok := true
  for opt in [false, true] do
    ok := (← check s!"filtro no plano: {nome}, {e.length} linhas, opt={opt}" (rows (p.run opt) == e)) && ok
  return ok

/-- Todas as formas de plano com o filtro `f` na frente. -/
def filtrosDe (nome : String) (df : DataFrame GS) (f : Expr GS .bool) : IO Bool := do
  let mut ok := true
  let l := df.lazy.filter f
  let d := df.filterE f
  -- a referência não usa a seleção nova: as linhas são escolhidas uma a uma
  ok := (← check s!"filtro no plano: {nome}, filterE" (rows d == ((df.toRows.filter f.holds).map Row.toStrings))) && ok
  ok := (← noPlano s!"{nome}, só o filtro" l d) && ok
  ok := (← noPlano s!"{nome}, dois filtros" (l.filter (col "x" >. 3.0)) (d.filterE (col "x" >. 3.0))) && ok
  ok := (← noPlano s!"{nome}, select de colunas" (l.select sel![col "k", col "n"]) (d.select sel![col "k", col "n"])) && ok
  ok := (← noPlano s!"{nome}, select de uma conta" (l.select sel![y := (col "i").cast .float64 * col "x" + (col "n").cast .float64])
    (d.select sel![y := (col "i").cast .float64 * col "x" + (col "n").cast .float64])) && ok
  ok := (← noPlano s!"{nome}, select de texto" (l.select sel![m := (col "k").str.toUppercase, i := col "i"])
    (d.select sel![m := (col "k").str.toUppercase, i := col "i"])) && ok
  ok := (← noPlano s!"{nome}, select sem colunas da tabela" (l.select sel![c := lit (1 : Int64)]) (d.select sel![c := lit (1 : Int64)])) && ok
  ok := (← noPlano s!"{nome}, select no meio" (l.select sel![k := col "k", y := col "x" * 2.0] |>.filter (col "y" >. 9.0))
    ((d.select sel![k := col "k", y := col "x" * 2.0]).filterE (col "y" >. 9.0))) && ok
  ok := (← noPlano s!"{nome}, withColumns no meio" (l.withColumns sel![i := col "i" + 1, z := col "x" + 1.0] |>.filter (col "z" >. 5.0)
      |>.select sel![col "z", col "i", col "k"])
    (((d.withColumns sel![i := col "i" + 1, z := col "x" + 1.0]).filterE (col "z" >. 5.0)).select sel![col "z", col "i", col "k"])) && ok
  ok := (← noPlano s!"{nome}, withColumns no fim" (l.withColumns sel![z := col "x" + 1.0]) (d.withColumns sel![z := col "x" + 1.0])) && ok
  ok := (← noPlano s!"{nome}, sort e head" (l.filter (col "b") |>.sort [desc (col "i")] |>.head 7 |>.filter (col "x" >. 0.0))
    ((((d.filterE (col "b")).sort [desc (col "i")]).head 7).filterE (col "x" >. 0.0))) && ok
  ok := (← noPlano s!"{nome}, group_by" ((l.filter (col "x" >. 1.0)).groupBy ["b"] |>.agg aggs![n := len, s := (col "x").sum])
    (((d.filterE (col "x" >. 1.0)).groupBy ["b"]).agg aggs![n := len, s := (col "x").sum])) && ok
  return ok

/-- `agg` no plano dá, bit a bit, o que a definição dá sobre as linhas que passam no filtro, escolhidas uma a uma. -/
def aggNoPlano {σ α : Schema} (nome : String) (df : DataFrame σ) (f : Expr σ .bool) (as : Aggs σ α) : IO Bool := do
  let esperado := Row.bits (as.eval (df.toRows.filter f.holds).zipIdx)
  let p := (df.lazy.filter f).agg as
  let mut ok := true
  for opt in [false, true] do
    ok := (← check s!"agg no plano: {nome}, opt={opt}" ((p.run opt).toRows.map Row.bits == [esperado])) && ok
  return ok

/-- As agregações da tabela toda depois do filtro `f`: do kernel, com e sem contas, e as que copiam as linhas antes. -/
def aggsDe (nome : String) (df : DataFrame GS) (f : Expr GS .bool) : IO Bool := do
  let mut ok := true
  ok := (← aggNoPlano s!"{nome}, colunas" df f aggs![n := len, sx := (col "x").sum, mx := (col "x").mean, menor := (col "x").min, maior := (col "x").max,
    menorF := (col "f").min, maiorF := (col "f").max, sf := (col "f").sum, si := (col "i").sum, menorI := (col "i").min, maiorI := (col "i").max,
    sn := (col "n").sum, menorN := (col "n").min, maiorN := (col "n").max, menorB := (col "b").min, maiorB := (col "b").max,
    cx := (col "x").count, nx := (col "x").nullCount, ck := (col "k").count, sx2 := (col "x").sum]) && ok
  ok := (← aggNoPlano s!"{nome}, contas" df f aggs![s := (col "x" * 2.0 + (col "n").cast .float64).sum, m := (col "i" + 1).max, sx := (col "x").sum]) && ok
  ok := (← aggNoPlano s!"{nome}, só len" df f aggs![n := len]) && ok
  ok := (← aggNoPlano s!"{nome}, sem agregações" df f .nil) && ok
  if df.nrows ≤ 1000 then
    ok := (← aggNoPlano s!"{nome}, fora do kernel" df f aggs![mi := (col "i").mean, md := (col "x").median, d := (col "x").std, p := (col "k").first,
      u := (col "i").last, q := (col "k").nUnique, s := (col "x").sum]) && ok
  return ok

/-- `agg` no meio de um plano, sobre outras operações e do arquivo. -/
def aggNoMeio : IO Bool := do
  let df := muitas 70001
  let mut ok := true
  let d := df.filterE (col "x" >. 1.0)
  ok := (← noPlano "agg depois de select" (df.lazy.filter (col "x" >. 1.0) |>.select sel![y := col "x" * 2.0] |>.agg aggs![s := (col "y").sum])
    ((d.select sel![y := col "x" * 2.0]).agg aggs![s := (col "y").sum])) && ok
  ok := (← noPlano "agg e depois filter e select" (df.lazy.filter (col "x" >. 1.0) |>.agg aggs![s := (col "x").sum, n := len] |>.filter (col "n" >. 3)
    |>.select sel![r := col "s" + 1.0]) (((d.agg aggs![s := (col "x").sum, n := len]).filterE (col "n" >. 3)).select sel![r := col "s" + 1.0])) && ok
  ok := (← noPlano "agg sem filtro" (df.lazy.agg aggs![s := (col "x").sum]) (df.agg aggs![s := (col "x").sum])) && ok
  ok := (← check "explain com agg" (((df.lazy.filter (col "b")).agg aggs![s := (col "x").sum]).explain.startsWith "AGGREGATE")) && ok
  let bs ← IO.ofExcept (Parquet.writeBytes (muitas 150000) { rowGroupRows := 7001 })
  let files : Files := fun _ => .ok bs
  for (nome, f) in ([("alguns row groups", col "i" >. 60000), ("nenhum row group", col "n" >. 5000), ("todos", col "b")] : List (String × Expr GS .bool)) do
    let as := aggs![n := len, s := (col "x").sum, m := (col "f").max]
    let p := ((scanParquet GS "m").filter f).agg as
    let e := some [Row.bits (as.eval ((muitas 150000).toRows.filter f.holds).zipIdx)]
    let bits (r : Except String (DataFrame _)) := r.toOption.map fun d => d.toRows.map Row.bits
    ok := (← check s!"agg do arquivo: {nome}" (bits (ScanPlan.exec files p) == e && bits (ScanPlan.runWith files p false) == e)) && ok
  return ok

/-- `group_by` no plano dá, bit a bit e na mesma ordem, os grupos das linhas que passam no filtro: nas tabelas pequenas contra a definição por
listas, nas grandes contra o `group_by` das linhas copiadas por `filterE`. -/
def grupoNoPlano {σ κ α ρ : Schema} (nome : String) (df : DataFrame σ) (f : Expr σ .bool) (ks : Exprs σ κ) (as : Aggs σ α)
    (A : SAppend κ α ρ) : IO Bool := do
  let p : Plan ρ := .groupAgg (.filter (.scan df) f) ks as A
  let bits (l : List (Row ρ)) := l.map Row.bits
  let esperado := if df.nrows ≤ 100 then bits p.denote else bits (PlanOf.groupAgg (S := DataFrame) (.scan (df.filterE f)) ks as A).run.toRows
  let mut ok := true
  for opt in [false, true] do
    ok := (← check s!"group_by no plano: {nome}, {esperado.length} grupos, opt={opt}" (bits (p.run opt).toRows == esperado)) && ok
  return ok

/-- As chaves de todos os feitios depois do filtro `f`, com agregações do kernel, com contas e fora dele. -/
def gruposDe (nome : String) (df : DataFrame GS) (f : Expr GS .bool) : IO Bool := do
  let mut ok := true
  let as := aggs![n := len, sx := (col "x").sum, mx := (col "x").mean, menor := (col "x").min, maior := (col "f").max, si := (col "i").sum,
    maiorN := (col "n").max, menorB := (col "b").min, cx := (col "x").count, nx := (col "x").nullCount, conta := (col "x" * 2.0 + 1.0).sum]
  let so := aggs![s := (col "x").sum, si := (col "i").sum]
  let n := aggs![n := len, c := (col "x").count]
  ok := (← grupoNoPlano s!"{nome}, texto" df f sel![k := col "k"] as inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, float64" df f sel![f := col "f"] as inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, bool" df f sel![b := col "b"] as inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, texto e bool" df f sel![k := col "k", b := col "b"] as inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, chave que não se repete" df f sel![i := col "i"] so inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, chave calculada, só somas" df f sel![r := col "i" % 10] so inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, chave calculada, só contagens" df f sel![r := col "i" % 10] n inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, três chaves, só somas" df f sel![r := col "i" % 10, f := col "f", k := col "k"] so inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, texto longo" df f sel![k := (col "k").str.replaceAll "k" "chave com mais de oito bytes "] so inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, sem chaves" df f .nil so inferInstance) && ok
  ok := (← grupoNoPlano s!"{nome}, sem agregações" df f sel![k := col "k"] .nil inferInstance) && ok
  if df.nrows ≤ 1000 then
    ok := (← grupoNoPlano s!"{nome}, fora do kernel" df f sel![k := col "k"] aggs![md := (col "x").median, u := (col "k").last, s := (col "x").sum]
      inferInstance) && ok
  return ok

def filtrosNoPlano : IO Bool := do
  let mut ok := true
  -- tamanhos em volta de um byte de bits, de um bloco de 65 536 linhas e do limite para usar tarefas
  for n in [0, 1, 7, 8, 9, 63, 64, 65, 1000, 65535, 65536, 65545, 140003] do
    let df := muitas n
    let N := Int64.ofNat n
    for (nome, f) in ([("nenhuma", col "i" <. (-1)), ("todas", col "i" >=. 0), ("um trecho", col "i" >=. lit (N - 20)), ("poucas", col "i" % 97 ==. 5),
        ("um terço", col "i" % 3 ==. 1), ("quase todas", col "i" % 50 !=. 7), ("com nulos", col "x" >. 2.0)] : List (String × Expr GS .bool)) do
      -- nas tabelas grandes, só o que depende do tamanho
      if n < 65535 || n == 140003 then ok := (← filtrosDe s!"{n}, {nome}" df f) && ok
      else ok := (← check s!"filtro no plano: {n}, {nome}" (rows (df.filterE f) == ((df.toRows.filter f.holds).map Row.toStrings))) && ok
      ok := (← aggsDe s!"{n}, {nome}" df f) && ok
      ok := (← gruposDe s!"{n}, {nome}" df f) && ok
  for n in [64, 1000, 140003] do
    let df := pequenos n
    for (nome, f) in ([("poucas", col "k" ==. 5), ("quase todas", col "k" !=. 7), ("com nulos", col "a" >. 2)] : List (String × Expr GP .bool)) do
      ok := (← aggNoPlano s!"{n}, {nome}, inteiros pequenos" df f aggs![sa := (col "a").sum, na := (col "a").min, xa := (col "a").max, su := (col "u").sum,
        nu := (col "u").min, xu := (col "u").max, sv := (col "v").sum, nv := (col "v").min, xv := (col "v").max, sw := (col "w").sum, nw := (col "w").min,
        xw := (col "w").max]) && ok
      let as := aggs![n := len, sa := (col "a").sum, xa := (col "a").max, su := (col "u").sum, nu := (col "u").min, sv := (col "v").sum, xv := (col "v").max,
        sw := (col "w").sum, nw := (col "w").min]
      ok := (← grupoNoPlano s!"{n}, {nome}, chave int8" df f sel![a := col "a"] as inferInstance) && ok
      ok := (← grupoNoPlano s!"{n}, {nome}, chaves uint16 e int64" df f sel![u := col "u", k := col "k"] as inferInstance) && ok
      ok := (← grupoNoPlano s!"{n}, {nome}, chaves uint32 e uint64" df f sel![v := col "v", w := col "w"] as inferInstance) && ok
  ok := (← aggNoMeio) && ok
  return ok

def main (_ : List String) : IO UInt32 := do
  let mut ok ← basico ".lake/interfaces"
  ok := (← texto) && ok
  ok := (← trocas) && ok
  ok := (← recortes) && ok
  ok := (← datas) && ok
  ok := (← unidades) && ok
  ok := (← horas) && ok
  ok := (← precos) && ok
  ok := (← variasChaves) && ok
  ok := (← janelasRoll) && ok
  ok := (← janelas) && ok
  ok := (← janelasScan) && ok
  ok := (← escolha) && ok
  ok := (← maiores) && ok
  ok := (← contratos) && ok
  ok := (← blocos) && ok
  ok := (← intervalos) && ok
  ok := (← juncoesNovas) && ok
  ok := (← despivota) && ok
  ok := (← juncoesOpcoes) && ok
  ok := (← arredonda) && ok
  ok := (← semiNulos) && ok
  ok := (← arquivo ".lake/interfaces") && ok
  ok := (← numericas) && ok
  ok := (← postos) && ok
  ok := (← pertinencia) && ok
  ok := (← colunasNovas) && ok
  ok := (← entreColunas) && ok
  ok := (← leituraEmPartes) && ok
  ok := (← pequenosEmPartes) && ok
  ok := (← filtrosNoPlano) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
