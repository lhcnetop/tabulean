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

/-! ## Escolha de linhas: texto copiado em bytes -/

/-- `n` textos de 0 a 4 bytes quaisquer, inclusive UTF-8 inválido e cortado no meio. -/
def brutos (n : Nat) (h : n * 8 < USize.size) : StrBuf n :=
  let b := (List.range (2 * n + 8)).foldl (fun (b : ByteArray) k =>
    b.push ((#[0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xFF, 0xF0, 0x9F, 0x98, 0x80, 0x80, 0xED, 0xA0] : Array UInt8)[(k * k + k / 7) % 14]!)) .empty
  { offsets := Buf.ofFn (n + 1) (fun j => UInt32.ofNat (2 * j.val + (if j.val % 3 == 1 then 2 else 0))) (StrBuf.offs_small n h), data := b }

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

/-! ## `joinWith`: `how`, `suffix`, `nullsEqual` e `coalesce`, conferidos com o polars 2.2.0 -/

def fg : DataFrame FD :=
  { nrows := 6, small := by frame_small, cols :=
      .cons "a" (colOf .int64 [some 2, some 1, none, some 4, some 3, some 2])
      (.cons "b" (colOf .utf8 [some "x", some "y", some "x", some "z", none, some "x"])
      (.cons "v" (colOf .int64 [some 7, some 8, some 9, some 11, some 12, some 13])
      (.cons "w" (colOf .int64 [some 1, some 2, some 3, some 4, some 5, some 6]) .nil))) }
def fh : DataFrame FQ := (fg.rename "a" "k").rename "b" "c"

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
#print axioms DataFrame.toRows_fullJoin
#print axioms DataFrame.toRows_crossJoin
#print axioms DataFrame.nrows_crossJoin
#print axioms DataFrame.toRows_joinOn
#print axioms DataFrame.toRows_semiJoinOn
#print axioms DataFrame.toRows_antiJoinOn
#print axioms DataFrame.nrows_joinOn_left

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
#print axioms Timestamp.truncate_fixed
#print axioms ScanPlan.denote_optimize
#print axioms ScanPlan.runWith_implements
#print axioms ScanPlan.runCols_implements
#print axioms Timestamp.date_datetime
#print axioms join_seguro
#print axioms ScanPlan.exec_spec
#print axioms Timestamp.days_hour_datetime

def main (_ : List String) : IO UInt32 := do
  let mut ok ← basico ".lake/interfaces"
  ok := (← texto) && ok
  ok := (← datas) && ok
  ok := (← variasChaves) && ok
  ok := (← janelas) && ok
  ok := (← escolha) && ok
  ok := (← contratos) && ok
  ok := (← blocos) && ok
  ok := (← juncoesNovas) && ok
  ok := (← juncoesOpcoes) && ok
  ok := (← arredonda) && ok
  ok := (← arquivo ".lake/interfaces") && ok
  ok := (← postos) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
