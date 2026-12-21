import Tabulean
open Tabulean DataFrame

/-! Testes das distâncias entre textos (`.str.levenshtein` e afins), contra uma referência escrita aqui: a tabela inteira, caractere a
caractere; e de `.str.normalize`, `stripAccents` e `collapseSpaces`. Os textos são sorteados com semente fixa: só ASCII, com acentos, e com caracteres de 3 e 4 bytes; vazios, curtos, perto de
64 e de 128 caracteres (as bordas dos blocos) e longos. Os argumentos que `scripts/check.sh` passa são ignorados. -/

def check (nome : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "ok    " else "FALHOU"} {nome}"
  return ok

/-! ## Sorteio -/

structure Rnd where
  s : UInt64

def Rnd.next (r : Rnd) (n : Nat) : Nat × Rnd :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  ((x >>> 11).toNat % (max n 1), ⟨x⟩)

def alphabets : List (List Char) := ["abC ".toList, "aáeéçãÃ ".toList, "aãж漢😀𝄞é".toList]

def randText (r : Rnd) (alpha : List Char) (len : Nat) : List Char × Rnd := Id.run do
  let mut r := r
  let mut l := []
  for _ in [0:len] do
    let (k, r') := r.next alpha.length
    r := r'
    l := alpha.getD k 'a' :: l
  return (l, r)

/-- Até `n` inserções, remoções e trocas. -/
def edit (r : Rnd) (alpha : List Char) (l : List Char) (n : Nat) : List Char × Rnd := Id.run do
  let mut r := r
  let mut l := l
  for _ in [0:n] do
    let (i, r1) := r.next (l.length + 1)
    let (op, r2) := r1.next 3
    let (k, r3) := r2.next alpha.length
    r := r3
    let c := alpha.getD k 'a'
    l := l.take i ++ (if op == 0 then c :: l.drop i else if op == 1 then l.drop (i + 1) else c :: l.drop (i + 1))
  return (l, r)

/-- Pares de textos de vários tamanhos: metade editada a partir do primeiro, metade sorteada. -/
def pairs (seed : UInt64) (n : Nat) (lens : List Nat) (alpha : List Char) : List (String × String) := Id.run do
  let mut r : Rnd := ⟨seed⟩
  let mut out := []
  for i in [0:n] do
    let (k, r1) := r.next lens.length
    let (a, r2) := randText r1 alpha (lens.getD k 0)
    let (e, r3) := r2.next 5
    let (b, r4) := if i % 2 == 0 then edit r3 alpha a e else
      let (k, r) := r3.next lens.length
      randText r alpha (lens.getD k 0)
    r := r4
    out := (String.ofList a, String.ofList b) :: out
  return out

def lens : List Nat := [0, 1, 2, 5, 9, 17, 31, 62, 63, 64, 65, 66, 100, 127, 128, 129, 200]

/-! ## Referência -/

def levRef (a b : String) : Nat := Id.run do
  let x := a.toList.toArray
  let y := b.toList.toArray
  let mut p := Array.range (y.size + 1)
  for i in [0:x.size] do
    let mut q := #[i + 1]
    for j in [0:y.size] do
      q := q.push (min (min (p[j + 1]! + 1) (q[j]! + 1)) (p[j]! + if x[i]! == y[j]! then 0 else 1))
    p := q
  return p[y.size]!

/-! ## Colunas -/

abbrev P : Schema := [("a", .utf8), ("b", .utf8)]

/-- Uma linha nula a cada `gap`, alternando os lados. -/
def frame (ps : Array (String × String)) (gap : Nat) : DataFrame P :=
  ofRows P (ps.toList.zipIdx.map fun (p, i) => (if i % gap == 3 then none else some p.1, if i % gap == 5 then none else some p.2, ()))

/-- Uma coluna contra a função valor a valor, por todos os caminhos: 1 tarefa, várias, e um trecho no meio da tabela. -/
def checkPair {t : DType} [BEq t.Val] (nome : String) (df : DataFrame P) (e : Expr P t) (f : Option String → Option String → Option t.Val) : IO Bool := do
  let want := df.toRows.map fun r => f r.1 r.2.1
  let mut ok := true
  for T in [1, 2, 7, 16] do
    let c := e.evalColT df T
    ok := (List.ofFn c.get == want) && ok
  let cut := df.filterE ((col "a").str.lenChars >. 1)
  ok := (List.ofFn (e.evalCol cut).get == cut.toRows.map fun r => f r.1 r.2.1) && ok
  check nome ok

def both {β : Type} (f : String → String → β) : Option String → Option String → Option β
  | some a, some b => some (f a b)
  | _, _ => none

def levenshtein : IO Bool := do
  let mut ok := true
  for (alpha, k) in alphabets.zipIdx do
    let ps := (pairs (UInt64.ofNat (77 + k)) 1500 lens alpha).toArray
    ok := (← check s!"levenshtein, alfabeto {k}" (ps.all fun (a, b) => Text.levenshtein a b == levRef a b)) && ok
    ok := (← check s!"levenshteinAtMost, alfabeto {k}"
      (ps.all fun (a, b) => [0, 1, 2, 3, 4, 10, 64, 150].all fun k => Text.levenshteinAtMost k a b == decide (levRef a b ≤ k))) && ok
    let df := frame ps 11
    ok := (← checkPair (t := .int64) s!"str.levenshtein, duas colunas, alfabeto {k}" df ((col "a").str.levenshtein (col "b"))
      (both fun a b => Int64.ofNat (levRef a b))) && ok
    for k in [0, 1, 3, 12] do
      ok := (← checkPair (t := .bool) s!"str.levenshteinAtMost {k}, duas colunas" df ((col "a").str.levenshteinAtMost (col "b") k)
        (both fun a b => decide (levRef a b ≤ k))) && ok
    for y in ["", "abC", "São 漢😀", ps[7]!.1] do
      ok := (← checkPair (t := .int64) s!"str.levenshtein com texto fixo, {y.length} caracteres" df ((col "a").str.levenshtein (lit y))
        (fun a _ => a.map fun a => Int64.ofNat (levRef a y))) && ok
      ok := (← checkPair (t := .int64) s!"texto fixo à esquerda, {y.length} caracteres" df ((lit y : Expr P .utf8).str.levenshtein (col "b"))
        (fun _ b => b.map fun b => Int64.ofNat (levRef y b))) && ok
  let df := frame #[("a", "b"), ("a", "b")] 11
  ok := (← checkPair (t := .int64) "str.levenshtein com nulo fixo" df ((col "a").str.levenshtein Expr.null) (fun _ _ => none)) && ok
  ok := (← checkPair (t := .int64) "str.levenshtein de dois textos fixos" df ((lit "kitten" : Expr P .utf8).str.levenshtein (lit "sitting")) (fun _ _ => some 3)) && ok
  -- `é` num caractere só, e `e` com o acento separado
  ok := (← check "acento composto e decomposto" (Text.levenshtein "café" "café" == 2 && Text.levenshtein "café" "cafe" == 1
    && Text.levenshtein "café" "cafe" == 1)) && ok
  return ok

/-- Textos longos só no começo da tabela: os cortes por bytes não mudam o resultado, com qualquer número de tarefas. -/
def balance : IO Bool := do
  let alpha := alphabets.getD 1 []
  let ps := (pairs 5 400 [600, 900, 1500] alpha ++ pairs 6 3000 [0, 3, 8] alpha).toArray
  let df := frame ps 13
  let e : Expr P .bool := (col "a").str.levenshteinAtMost (col "b") 4
  let w := e.textBytes df
  let cuts := Column.spans df.nrows (fun q => Column.seek w (w (8 * q) + 65536) 14 (q + 1) (q + 8192)) 0 |>.map (·.len)
  let mut ok ← check s!"cortes por bytes: {cuts.length} trechos" (8 ≤ cuts.length && cuts.sum == df.nrows && 2 * cuts.head! < cuts.foldl max 0)
  ok := (← checkPair (t := .bool) "levenshteinAtMost em textos longos e curtos" df e (both fun a b => decide (levRef a b ≤ 4))) && ok
  return ok

/-! ## Trigramas -/

/-- Contagens por busca direta: quantos pares de posições têm o mesmo trigrama. -/
def dotRef (a b : Array Char) : Nat := Id.run do
  let mut s := 0
  for i in [0:a.size - 2] do
    for j in [0:b.size - 2] do
      if a[i]! == b[j]! && a[i + 1]! == b[j + 1]! && a[i + 2]! == b[j + 2]! then s := s + 1
  return s

/-- Os trigramas distintos, guardados como textos. -/
def gramsRef (a : Array Char) : List String := Id.run do
  let mut l := []
  for i in [0:a.size - 2] do
    let g := String.ofList [a[i]!, a[i + 1]!, a[i + 2]!]
    if !l.contains g then l := g :: l
  return l

def ifThree {β : Type} (f : Array Char → Array Char → β) : Option String → Option String → Option β
  | some a, some b => if a.length < 3 || b.length < 3 then none else some (f a.toList.toArray b.toList.toArray)
  | _, _ => none

def cosRef (a b : Array Char) : Float := (dotRef a b).toFloat / (dotRef a a * dotRef b b).toFloat.sqrt
def cosGeRef (p q : Nat) (a b : Array Char) : Bool := p ^ 2 * (dotRef a a * dotRef b b) ≤ dotRef a b ^ 2 * q ^ 2
def jaccRef (a b : Array Char) : Nat × Nat :=
  let g := gramsRef a
  let h := gramsRef b
  let c := (g.filter h.contains).length
  (c, g.length + h.length - c)

def trigrams : IO Bool := do
  let mut ok := true
  for (alpha, k) in (alphabets ++ ["ab".toList]).zipIdx do
    let ps := (pairs (UInt64.ofNat (277 + k)) 400 [0, 1, 2, 3, 4, 5, 9, 17, 31, 41, 42, 43, 44, 100, 200] alpha).toArray
    let df := frame ps 11
    let a : Expr P .utf8 := col "a"
    let b : Expr P .utf8 := col "b"
    ok := (← checkPair (t := .float64) s!"str.cosine, alfabeto {k}" df (a.str.cosine b) (ifThree cosRef)) && ok
    ok := (← checkPair (t := .float64) s!"str.jaccard, alfabeto {k}" df (a.str.jaccard b)
      (ifThree fun a b => let r := jaccRef a b; r.1.toFloat / r.2.toFloat)) && ok
    for (p, q) in [(0, 1), (1, 2), (8, 10), (1, 1), (11, 10)] do
      ok := (← checkPair (t := .bool) s!"str.cosineAtLeast {p}/{q}" df (a.str.cosineAtLeast b p q) (ifThree (cosGeRef p q))) && ok
      ok := (← checkPair (t := .bool) s!"str.jaccardAtLeast {p}/{q}" df (a.str.jaccardAtLeast b p q)
        (ifThree fun a b => let r := jaccRef a b; decide (p * r.2 ≤ r.1 * q))) && ok
    for y in ["", "ab", "abC", "São 漢😀", ps[7]!.1] do
      ok := (← checkPair (t := .float64) s!"str.cosine com texto fixo, {y.length} caracteres" df (a.str.cosine (lit y)) (fun a _ => ifThree cosRef a (some y))) && ok
      ok := (← checkPair (t := .float64) s!"texto fixo à esquerda, {y.length} caracteres" df ((lit y : Expr P .utf8).str.cosine b) (fun _ b => ifThree cosRef (some y) b)) && ok
  return ok

#print axioms StrExpr.eval_cosine
#print axioms StrExpr.eval_cosineAtLeast
#print axioms StrExpr.eval_jaccard
#print axioms StrExpr.eval_jaccardAtLeast
#print axioms Text.cos_le_one
#print axioms Text.cos_self
#print axioms Text.cos_comm
#print axioms Text.cos_none

/-! ## Jaro-Winkler, Hamming, começo em comum e maior subsequência comum -/

def lcsRef (a b : String) : Nat := Id.run do
  let x := a.toList.toArray
  let y := b.toList.toArray
  let mut p := Array.replicate (y.size + 1) 0
  for i in [0:x.size] do
    let mut q := #[0]
    for j in [0:y.size] do
      q := q.push (if x[i]! == y[j]! then p[j]! + 1 else max p[j + 1]! q[j]!)
    p := q
  return p[y.size]!

def prefixRef (a b : String) : Nat := ((a.toList.zip b.toList).takeWhile fun (x, y) => x == y).length

def hammingRef (a b : String) : Option Nat :=
  if a.length == b.length then some ((a.toList.zip b.toList).filter fun (x, y) => x != y).length else none

/-- Jaro-Winkler pela receita usual, com dois vetores de marcas. -/
def jaroRef (a b : String) : Float := Id.run do
  let x := a.toList.toArray
  let y := b.toList.toArray
  if x.isEmpty && y.isEmpty then return 1
  let w := max x.size y.size / 2 - 1
  let mut mx := Array.replicate x.size false
  let mut my := Array.replicate y.size false
  let mut m := 0
  for i in [0:x.size] do
    for j in [i - w:min y.size (i + w + 1)] do
      if !my[j]! && x[i]! == y[j]! then
        mx := mx.set! i true
        my := my.set! j true
        m := m + 1
        break
  if m == 0 then return 0
  let mut k := 0
  let mut t := 0
  for i in [0:x.size] do
    if mx[i]! then
      while !my[k]! do k := k + 1
      if x[i]! != y[k]! then t := t + 1
      k := k + 1
  let s := (m.toFloat / x.size.toFloat + m.toFloat / y.size.toFloat + (m - t / 2).toFloat / m.toFloat) / 3
  return if s > 0.7 then s + (min 4 (prefixRef a b)).toFloat * 0.1 * (1 - s) else s

def more : IO Bool := do
  let mut ok := true
  for (alpha, k) in (alphabets ++ ["ab".toList]).zipIdx do
    let ps := (pairs (UInt64.ofNat (377 + k)) 1000 lens alpha ++ pairs (UInt64.ofNat (477 + k)) 400 [5] alpha).toArray
    let df := frame ps 11
    let a : Expr P .utf8 := col "a"
    let b : Expr P .utf8 := col "b"
    let run (nome : String) (a b : Expr P .utf8) (g : (String → String → Option Int64) → Option String → Option String → Option Int64)
        (h : (String → String → Float) → Option String → Option String → Option Float) : IO Bool := do
      let mut ok ← checkPair (t := .float64) s!"str.jaroWinkler, {nome}, alfabeto {k}" df (a.str.jaroWinkler b) (h jaroRef)
      ok := (← checkPair (t := .int64) s!"str.lcsLen, {nome}, alfabeto {k}" df (a.str.lcsLen b) (g fun a b => some (Int64.ofNat (lcsRef a b)))) && ok
      ok := (← checkPair (t := .int64) s!"str.commonPrefixLen, {nome}, alfabeto {k}" df (a.str.commonPrefixLen b) (g fun a b => some (Int64.ofNat (prefixRef a b)))) && ok
      ok := (← checkPair (t := .int64) s!"str.hamming, {nome}, alfabeto {k}" df (a.str.hamming b) (g fun a b => (hammingRef a b).map Int64.ofNat)) && ok
      return ok
    ok := (← run "duas colunas" a b (fun f a b => (both f a b).join) both) && ok
    for y in ["", "abC", "São 漢😀", ps[7]!.1] do
      ok := (← run s!"texto fixo de {y.length}" a (lit y) (fun f a _ => a.bind (f · y)) (fun f a _ => a.map (f · y))) && ok
      ok := (← run s!"texto fixo de {y.length} à esquerda" (lit y) b (fun f _ b => b.bind (f y)) (fun f _ b => b.map (f y))) && ok
  return ok

#print axioms StrExpr.eval_jaroWinkler
#print axioms StrExpr.eval_hamming
#print axioms StrExpr.eval_commonPrefixLen
#print axioms StrExpr.eval_lcsLen
#print axioms Text.lcs_sublist
#print axioms Text.lcs_max

/-- `levenshteinAtMost` em textos longos, com o limite logo abaixo, igual e logo acima da distância: a busca por diagonais e a passagem dela
para a tabela, que depende de `k` e do comprimento. -/
def limits : IO Bool := do
  let mut ok := true
  for (alpha, k) in alphabets.zipIdx do
    let mut r : Rnd := ⟨UInt64.ofNat (977 + k)⟩
    let mut ps : Array (String × String) := #[]
    for n in [60, 65, 66, 90, 130, 200, 400, 970] do
      for edits in [0, 1, 4, 5, 8, 12, 25, 50, 119, 121, 130] do
        let (a, r1) := randText r alpha n
        let (b, r2) := edit r1 alpha a edits
        r := r2
        ps := ps.push (String.ofList a, String.ofList b)
    let ds := ps.map fun (a, b) => levRef a b
    ok := (← check s!"levenshteinAtMost perto do limite, alfabeto {k}" (ps.zip ds |>.all fun ((a, b), d) =>
      [d - 2, d - 1, d, d + 1, d + 2, 4, 120, 121].all fun k => Text.levenshteinAtMost k a b == decide (d ≤ k) && Text.levenshteinAtMost k b a == decide (d ≤ k))) && ok
    let df := frame ps 11
    for q in [4, 7, 8, 9, 20, 49, 50, 51, 120, 121] do
      ok := (← checkPair (t := .bool) s!"str.levenshteinAtMost {q} em textos longos, alfabeto {k}" df ((col "a").str.levenshteinAtMost (col "b") q)
        (both fun a b => decide (levRef a b ≤ q))) && ok
  return ok

/-- Perto do limite do rascunho (4096 bytes), com linhas curtas e letras fora da tabela no meio: os dois caminhos no mesmo bloco. -/
def edges : IO Bool := do
  let mut ok := true
  for (alpha, k) in ["abcdeé".toList, "abcdefgh".toList].zipIdx do
    let big := pairs (UInt64.ofNat (577 + k)) 8 [4090, 4095, 4096, 4097, 4100, 3500] alpha
    let small := pairs (UInt64.ofNat (677 + k)) 40 [3, 8, 20] alpha
    let rare := [("漢字漢字ab", "ab漢字漢"), ("abc࿿abc", "abcကabc"), ("࿿࿿࿿a", "a࿿࿿࿿")]
    let ps := (big.zip (small.take 8) |>.flatMap fun (x, y) => x :: y :: rare).append small |>.toArray
    let df := frame ps 11
    let a : Expr P .utf8 := col "a"
    let b : Expr P .utf8 := col "b"
    ok := (← checkPair (t := .float64) s!"str.cosine perto de 4096 bytes, alfabeto {k}" df (a.str.cosine b) (ifThree cosRef)) && ok
    ok := (← checkPair (t := .bool) s!"str.cosineAtLeast perto de 4096 bytes, alfabeto {k}" df (a.str.cosineAtLeast b 8 10) (ifThree (cosGeRef 8 10))) && ok
    ok := (← checkPair (t := .float64) s!"str.jaccard perto de 4096 bytes, alfabeto {k}" df (a.str.jaccard b)
      (ifThree fun a b => let r := jaccRef a b; r.1.toFloat / r.2.toFloat)) && ok
    ok := (← checkPair (t := .float64) s!"str.jaroWinkler perto de 4096 bytes, alfabeto {k}" df (a.str.jaroWinkler b) both_) && ok
  return ok
where
  both_ : Option String → Option String → Option Float
    | some a, some b => some (jaroRef a b)
    | _, _ => none

/-! ## Acentos e espaços -/

/-- Uma coluna contra a função valor a valor. -/
def checkOne (nome : String) (df : DataFrame P) (e : Expr P .utf8) (f : String → String) : IO Bool :=
  checkPair (t := .utf8) nome df e (fun a _ => a.map f)

/-- Referência de `collapseSpaces`: as palavras, com um espaço entre elas. -/
def wordsRef (s : String) : String := " ".intercalate ((s.splitToList isSpace).filter (· != ""))

def normalize : IO Bool := do
  -- `unaccent` em todos os code points, contra a soma que `unicodedata` do Python (Unicode 15.0) dá
  let mut h : UInt64 := 0
  for c in [0:0x110000] do
    if c < 0xD800 || 0xE000 ≤ c then h := h * 31 + UInt64.ofNat (((accentAt id StrKern.unaccentTab (Char.ofNat c)).map Char.toNat).getD 0)
  let mut ok ← check "letras sem acento, contra o Unicode" (h == 7779143442231216884)
  let cases : List (String × String) := [("  São\t\n Paulo ", "sao paulo"), ("SA\u0303O  PAULO", "sao paulo"), ("é\u0301", "e"), ("ÅÉÎÕÜçñ", "aeioucn"), ("", ""), (" \u00A0\u3000 ", ""),
    ("\u0301", ""), ("a \u0301 b", "a b"), ("Øłßæ", "øłßæ"), ("Й Ё ά ≠", "и е α ≠"), ("Ǖ Ệ", "u e"), ("İI", "ii"), ("a\u200Bb", "a\u200Bb"), ("漢 😀", "漢 😀")]
  for (a, b) in cases do
    ok := (← check s!"normalize {a.quote}" (String.ofList (normalizeList a.toList) == b)) && ok
  let alphas := ["aB \t ".toList, "aÁ éÉç\u0303\u0301 \u00A0".toList, "aãЖйẾ漢😀\u2003 \u0301 Ø".toList]
  for (alpha, k) in alphas.zipIdx do
    let ps := (pairs (UInt64.ofNat (177 + k)) 1500 lens alpha ++ [(" ", "")] ++ cases).toArray
    let df := frame ps 11
    let a : Expr P .utf8 := col "a"
    ok := (← checkOne s!"str.stripAccents, alfabeto {k}" df a.str.stripAccents fun s => String.ofList (unaccentList s.toList)) && ok
    ok := (← checkOne s!"str.collapseSpaces, alfabeto {k}" df a.str.collapseSpaces wordsRef) && ok
    ok := (← checkOne s!"str.normalize, alfabeto {k}" df a.str.normalize fun s =>
      wordsRef (String.ofList ((unaccentList s.toList).map lowerSpec))) && ok
    ok := (← checkOne s!"str.normalize duas vezes, alfabeto {k}" df a.str.normalize.str.normalize fun s => String.ofList (normalizeList s.toList)) && ok
  return ok

#print axioms StrExpr.eval_stripAccents
#print axioms StrExpr.eval_collapseSpaces
#print axioms StrExpr.eval_normalize
#print axioms unaccent_decomposed
#print axioms normalize_normalize
#print axioms StrExpr.eval_levenshtein
#print axioms StrExpr.eval_levenshteinAtMost
#print axioms Expr.get_evalColT
#print axioms Utf8.validate_eq

/-- A validação de 8 em 8 bytes contra a do Lean: todo par de bytes em cada posição da palavra, e textos com um byte trocado. -/
def utf8 : IO Bool := do
  let mut bad := 0
  for at_ in [0:10] do
    for x in [0:256] do
      for y in [0:256] do
        let mut b := "abcdefghijklmnopqr".toByteArray
        b := (b.set! at_ x.toUInt8).set! (at_ + 1) y.toUInt8
        if Utf8.validate b != b.validateUTF8 then bad := bad + 1
  let ok ← check "validação UTF-8, todo par de bytes" (bad == 0)
  bad := 0
  for (s, k) in ["A solução não é trivial, porém há opções.", "Привет мир", "数据框架 abc", "ok 😀 é 👍 ção", "ééééééééééééé"].zipIdx do
    let b := (s ++ s ++ s).toByteArray
    unless Utf8.validate b do bad := bad + 1
    for i in [0:b.size] do
      if Utf8.validate (b.extract i b.size) != (b.extract i b.size).validateUTF8 then bad := bad + 1
      if Utf8.validate (b.extract 0 i) != (b.extract 0 i).validateUTF8 then bad := bad + 1
      for v in [0x00, 0x41, 0x7F, 0x80, 0xBF, 0xC0, 0xC1, 0xC2, 0xC3, 0xDF, 0xE0, 0xED, 0xF0, 0xF4, 0xF5, 0xFF, k] do
        let c := b.set! i v.toUInt8
        if Utf8.validate c != c.validateUTF8 then bad := bad + 1
  return (← check "validação UTF-8, textos cortados e com um byte trocado" (bad == 0)) && ok

/-! ## Uma vez por texto distinto -/

/-- Colunas que repetem, contra um texto fixo: o resultado não muda, e o atalho é usado quando deve. -/
def repeated : IO Bool := do
  let mut ok := true
  for (alpha, k) in alphabets.zipIdx do
    for (d, ls) in [(1, [0]), (1, [7]), (30, [0, 1, 5, 9, 17]), (30, [100, 129, 200]), (2500, [9, 12])] do
      let pool := (pairs (UInt64.ofNat (777 + k + d)) d ls alpha).toArray
      let n := 3000
      let ps := (Array.range n).map fun i => pool[i * 7919 % pool.size]!
      let good := frame ps 11
      let c : Column .utf8 good.nrows := good.col "a"
      -- o mesmo, com um byte inválido no meio
      let some s := StrBuf.text? c.data | continue
      let s' : TextBuf good.nrows := { s with data := s.data.set! (s.data.size / 2) 0xFF, facts := .unknown }
      let c' : Column .utf8 good.nrows := { data := .plain s', valid := c.valid }
      let bad : DataFrame P := ⟨good.nrows, .cons "a" c' (.cons "b" c .nil), good.small⟩
      ok := (← check s!"distintos achados, {d} textos, alfabeto {k}" ((Distinct.find s).isSome == decide (d < 1000))) && ok
      if s.data.size > 0 then ok := (← check "bytes inválidos: sem atalho" (Distinct.find s').isNone) && ok
      for (df, nm) in [(good, "repetidos"), (bad, "repetidos, com bytes inválidos")] do
        let a : Expr P .utf8 := col "a"
        let y := pool[0]!.2
        let nm := s!"{nm}, {d} textos, alfabeto {k}"
        ok := (← checkPair (t := .int64) s!"str.levenshtein, {nm}" df (a.str.levenshtein (lit y)) fun a _ => a.map fun a => Int64.ofNat (levRef a y)) && ok
        ok := (← checkPair (t := .int64) s!"str.levenshtein à esquerda, {nm}" df ((lit y : Expr P .utf8).str.levenshtein a) fun a _ => a.map fun a => Int64.ofNat (levRef y a)) && ok
        ok := (← checkPair (t := .bool) s!"str.levenshteinAtMost, {nm}" df (a.str.levenshteinAtMost (lit y) 6) fun a _ => a.map fun a => decide (levRef a y ≤ 6)) && ok
        ok := (← checkPair (t := .float64) s!"str.cosine, {nm}" df (a.str.cosine (lit y)) fun a _ => a.bind fun a => Text.cosine a y) && ok
        ok := (← checkPair (t := .bool) s!"str.jaccardAtLeast, {nm}" df (a.str.jaccardAtLeast (lit y) 1 2) fun a _ => a.bind fun a => Text.jaccardAtLeast 1 2 a y) && ok
        ok := (← checkPair (t := .float64) s!"str.jaroWinkler, {nm}" df (a.str.jaroWinkler (lit y)) fun a _ => a.map fun a => jaroRef a y) && ok
        ok := (← checkPair (t := .int64) s!"str.lcsLen, {nm}" df (a.str.lcsLen (lit y)) fun a _ => a.map fun a => Int64.ofNat (lcsRef a y)) && ok
  return ok

/-! ## O que se guarda dos bytes (`TextFacts`) -/

/-- O que um `TextFacts` afirma: 0 nada, 1 UTF-8, 2 ASCII. -/
def level {d : ByteArray} : TextFacts d → Nat
  | .unknown => 0
  | .utf8 _ => 1
  | .ascii _ => 2

def levelRef (d : ByteArray) : Nat := if d.data.all (· < 0x80) then 2 else if d.validateUTF8 then 1 else 0

/-- A conferência em blocos contra uma byte a byte, com um caractere largo ou um byte inválido em volta das bordas dos blocos. -/
def scans : IO Bool := do
  let mut ok := true
  let b := Utf8.bloco
  let base (n : Nat) : ByteArray := ByteArray.replicate n 97
  let put (d : ByteArray) (p : Nat) (l : List UInt8) : ByteArray := (l.zipIdx).foldl (fun d (x, k) => d.set! (p + k) x) d
  let mut cases : List (String × ByteArray) := [("vazio", .empty), ("curto", "abc".toUTF8), ("acento", "ação".toUTF8), ("só largos", (String.ofList (List.replicate (b / 2) '𝄞')).toUTF8),
    ("bytes soltos", ⟨Array.replicate (b + 9) 0x80⟩)]
  for n in [b - 1, b, b + 1, 2 * b, 2 * b + 3] do
    cases := (s!"ASCII, {n} bytes", base n) :: cases
  for p in [0, b - 4, b - 3, b - 2, b - 1, b, b + 1, 2 * b - 2, 2 * b + 1] do
    cases := (s!"4 bytes em {p}", put (base (2 * b + 5)) p [0xF0, 0x9D, 0x84, 0x9E]) :: (s!"3 bytes em {p}", put (base (2 * b + 5)) p [0xE6, 0xBC, 0xA2]) ::
      (s!"2 bytes em {p}", put (base (2 * b + 5)) p [0xC3, 0xA9]) :: (s!"inválido em {p}", put (base (2 * b + 5)) p [0xFF]) ::
      (s!"cortado em {p}", put (base (2 * b + 5)) p [0xE6, 0xBC]) :: cases
  let mut bad := []
  for (nm, d) in cases do
    for T in [1, 8] do
      if level (TextFacts.scan d T) != levelRef d then bad := s!"{nm}, T={T}" :: bad
  ok := (← check s!"TextFacts.scan: {cases.length} casos {bad}" bad.isEmpty) && ok
  return ok

/-- Trechos, junções e linhas escolhidas guardam o que dá para guardar, e nunca afirmam o que não vale. -/
def facts : IO Bool := do
  let mut ok := true
  for (alpha, k) in alphabets.zipIdx do
    let ps := (pairs (UInt64.ofNat (55 + k)) 3000 [0, 1, 5, 9, 17] alpha).toArray
    let df := frame ps 7
    let c : Column .utf8 df.nrows := df.col "a"
    let some s0 := StrBuf.text? c.data | ok := (← check "sem buffers" false)
    let s : TextBuf df.nrows := s0.withFacts (.scan s0.data 8)
    let want := levelRef s.data
    ok := (← check s!"scan, alfabeto {k}" (level s.facts == want)) && ok
    if hn : df.nrows = 3000 then
      let v := s.view 100 900 (by omega)
      let u := s.sub 100 900 (by omega)
      ok := (← check s!"view, alfabeto {k}" (level v.facts == want && (List.finRange 900).all fun i => v.load i == s.load ⟨100 + i.val, by omega⟩)) && ok
      ok := (← check s!"sub, alfabeto {k}" (level u.facts == want && level u.facts ≤ levelRef u.data && (List.finRange 900).all fun i => u.load i == s.load ⟨100 + i.val, by omega⟩)) && ok
      let two : List ((n : Nat) × TextBuf n) := [⟨900, u⟩, ⟨df.nrows, s⟩, ⟨900, v⟩]
      let r := Cat.catF? two (1800 + df.nrows)
      ok := (← check s!"junção, alfabeto {k}" ((r.map fun r => level r.facts == want && level r.facts ≤ levelRef r.data).getD false)) && ok
      let r := Cat.catF? [⟨900, u⟩, ⟨900, v.withFacts .unknown⟩] 1800
      ok := (← check s!"junção com peça não conferida, alfabeto {k}" ((r.map fun r => level r.facts == 0).getD false)) && ok
      if h : 900 * 8 < USize.size then
        let t := StrBuf.take (.plain s) (fun i : Fin 900 => ⟨(i.val * 7919) % df.nrows, Nat.mod_lt _ (by omega)⟩) (fun _ => true) h 4
        ok := (← check s!"linhas escolhidas, alfabeto {k}" ((StrBuf.text? t |>.map fun r => level r.facts == (if want == 2 then 2 else 0)).getD false)) && ok
    else ok := (← check "número de linhas" false)
  return ok

/-- Os textos de um arquivo chegam com o fato certo, e ele vem da conferência do leitor: já está nos buffers da coluna, antes da conferência
de reserva de `mkStore`. -/
def readFacts : IO Bool := do
  let mut ok := true
  let files := alphabets.zipIdx.map fun (alpha, k) => (s!"alfabeto {k}", pairs (UInt64.ofNat (70 + k)) 2000 [0, 1, 5, 9, 17] alpha)
  let ascii := files.head!.2
  let accents := (files.getD 1 ("", [])).2
  let few := ascii.map fun p => (String.ofList (p.1.toList.take 1), "é")
  let cases := files ++ [("poucos distintos", few), ("um acento no fim", ascii ++ [("é", "é")]), ("acentos num row group só", ascii ++ accents ++ ascii),
    ("só vazios", List.replicate 2000 ("", "")), ("sem linhas", [])]
  for (nm, ps) in cases do
    for (gn, gap) in [("com nulos", 7), ("sem nulos", ps.length + 10), ("só nulos", 1)] do
      let df := if gap == 1 then ofRows P (ps.map fun _ => (none, none, ())) else frame ps.toArray gap
      let mut bad := []
      for dictionary in [true, false] do
        for maxDictBytes in [300, 1048576] do
          for codec in [Parquet.Codec.uncompressed, .snappy, .zstd] do
            for pageV2 in [false, true] do
              for (rowGroupRows, pageRows) in [(1048576, 131072), (2000, 64), (700, 200)] do
                let got : Except String Bool := do
                  let bs ← Parquet.writeBytes df { codec, dictionary, maxDictBytes, pageV2, rowGroupRows, pageRows }
                  let fm ← Parquet.readFooter bs
                  let mut good := true
                  for col in ["a", "b"] do
                    for par in [true, false] do
                      let c ← (← Parquet.columnTask bs fm fm.rowGroups fm.numRows par col .utf8).get
                      good := good && level c.facts == levelRef c.vals
                  let back ← Parquet.readBytes P bs
                  pure (good && back.toRows == df.toRows)
                match got with
                | .ok true => pure ()
                | .ok false => bad := s!"{dictionary} {maxDictBytes} {repr codec} {pageV2} {rowGroupRows}/{pageRows}" :: bad
                | .error e => bad := e :: bad
      ok := (← check s!"fato na leitura, {nm}, {gn} {bad}" bad.isEmpty) && ok
  return ok

/-! ## Colunas com dicionário, montadas à mão -/

abbrev Q : Schema := [("s", .utf8), ("t", .utf8), ("i", .int64)]

/-- `n` linhas com `d` textos. `loose`: códigos fora do dicionário em algumas linhas, nulas ou não. Devolve a tabela com a coluna `s` em dicionário e a
mesma com `s` construída linha a linha. -/
def dictFrames (n : Nat) (pool : Array String) (loose nulls dup : Bool) : Option (DataFrame Q × DataFrame Q) := do
  let d := pool.size
  if h : n * 8 < USize.size then
    if hd : d * 8 < USize.size then
      let vals ← (StrBuf.build d (fun i => pool[i]) hd).text?
      let codes : Buf UInt32 n := Buf.ofFn n (fun i => UInt32.ofNat (if loose && i.val % 13 == 5 then d + i.val else (i.val * 7919) % max d 1)) (by show _ * 4 < _; omega)
      let u ← if hu : ∀ i j, vals.load i = vals.load j → i = j then some (some ⟨hu⟩) else if dup then some none else none
      let v : Option (Bitmap n) := if nulls then some (Bitmap.ofFn n (fun i => i.val % 13 != 5 && i.val % 7 != 2) h) else none
      let dict : Column .utf8 n := ⟨.dict codes (vals.withFacts (.scan vals.data 4)) u, v⟩
      let plain : Column .utf8 n := Column.ofFn n (fun i => if nulls && (i.val % 13 == 5 || i.val % 7 == 2) then none else
        some (if loose && i.val % 13 == 5 then "" else pool.getD ((i.val * 7919) % max d 1) "")) h
      let t : Column .utf8 n := Column.ofFn n (fun i => some (pool.getD (i.val % max d 1) "")) h
      let k : Column .int64 n := Column.ofFn n (fun i => some (Int64.ofNat ((i.val * 31) % (n + 1)))) h
      return (⟨n, .cons "s" dict (.cons "t" t (.cons "i" k .nil)), h⟩, ⟨n, .cons "s" plain (.cons "t" t (.cons "i" k .nil)), h⟩)
    else none
  else none

/-- Tudo o que se faz com a coluna dá o mesmo com e sem dicionário, inclusive a ida e volta pelo Parquet. -/
def dicts : IO Bool := do
  let mut ok := true
  for (alpha, k) in alphabets.zipIdx do
    let words := (((pairs (UInt64.ofNat (91 + k)) 60 [0, 1, 5, 9, 17] alpha).map (·.1)).eraseDups).toArray
    for (n, pool, loose, nulls, dup) in [(0, #[], false, false, false), (0, words, false, false, false), (9, #[], true, true, false), (1, words, false, false, false),
        (3000, words, false, false, false), (3000, words, false, true, false), (3000, words, true, true, false), (3000, words, true, false, false),
        (3000, words ++ words, false, true, true), (9000, #["um texto só, em 9000 linhas"], false, false, false)] do
      let nm := s!"alfabeto {k}, {n} linhas, {pool.size} textos, soltos={loose}, nulos={nulls}"
      let some (a, b) := dictFrames n pool loose nulls dup | ok := (← check s!"montar, {nm}" false)
      let c : Column .utf8 a.nrows := a.col "s"
      let same {σ : Schema} [BEq (Row σ)] (f : DataFrame Q → DataFrame σ) : Bool := (f a).toRows == (f b).toRows
      let mut bad : List String := []
      let isDict := match (c.data : StrBuf a.nrows) with | .dict .. => true | _ => false
      if !isDict then bad := "forma" :: bad
      if a.toRows != b.toRows then bad := "linhas" :: bad
      let p : Column .utf8 a.nrows := ⟨StrBuf.toPlain c.data, c.valid⟩
      if List.ofFn p.get != List.ofFn c.get then bad := "toPlain" :: bad
      if !(match p.data with | .plain _ => true | _ => false) then bad := "forma de toPlain" :: bad
      let some x := StrBuf.text? c.data | bad := "text?" :: bad
      if List.ofFn x.load != List.ofFn (StrBuf.load c.data) then bad := "text? linhas" :: bad
      if level x.facts > levelRef x.data then bad := "fatos" :: bad
      for T in [1, 7] do
        if !same (·.filterE (col "i" >. 100) T) then bad := s!"filtro por número T={T}" :: bad
        if !same (·.filterE (col "s" ==. lit (words.getD 3 "")) T) then bad := s!"filtro igual T={T}" :: bad
        if !same (·.filterE (col "s" ==. col "t") T) then bad := s!"filtro com outra coluna T={T}" :: bad
        if !same (·.filterE ((col "s").str.contains "a") T) then bad := s!"filtro contains T={T}" :: bad
        if !same (fun d => d.select (sel![k := (col "s").str.toUppercase, l := (col "s").str.lenChars, z := (col "s").fillNull (col "t")]) T) then bad := s!"funções T={T}" :: bad
      if !same (·.sort [asc (col "s"), asc (col "i")]) then bad := "sort por texto" :: bad
      if !same (·.sort [desc (col "i")]) then bad := "sort por número" :: bad
      let byS : DataFrame.SortKey Q := asc (col "s")
      if !same (·.sort [byS]) then bad := "sort só pelo texto" :: bad
      if inOrder ([byS.col a].map SortCol.plain) 4 != inOrder [byS.col b] 4 || (pool.size == 1 && !inOrder ([byS.col a].map SortCol.plain) 4) then bad := "em ordem" :: bad
      if !same (·.topK 7 [key (col "i")]) then bad := "topK" :: bad
      if !same (·.head' 5) then bad := "head" :: bad
      if !same (·.slice 8 400) then bad := "slice" :: bad
      if !same (·.unique) then bad := "unique" :: bad
      if !same (fun d => ((d.groupBy ["s"]).agg aggs![n := len, m := (col "i").sum])) then bad := "group_by" :: bad
      if !same (fun d => ((d.groupBy ["t"]).agg aggs![m := (col "s").min, w := (col "s").max, f := (col "s").first, u := (col "s").nUnique])) then bad := "agregações de texto" :: bad
      if !same (fun d => concat [d, b, d]) then bad := "concat" :: bad
      let r : DataFrame [("s", .utf8), ("w", .int64)] := ((b.groupBy ["s"]).agg aggs![w := (col "i").sum])
      if !same (·.join r "s") then bad := "join" :: bad
      let r' : DataFrame [("s", .utf8), ("w", .int64)] := (a.select sel![s := col "s", w := col "i"]).head' 50
      if (b.join r' "s").toRows != (b.join ((b.select sel![s := col "s", w := col "i"]).head' 50) "s").toRows then bad := "join à direita" :: bad
      for o in [({} : Parquet.WriteOpts), { rowGroupRows := 700 }] do
        match Parquet.writeBytes a o with
        | .error e => bad := s!"gravar: {e}" :: bad
        | .ok bs => match Parquet.readBytes Q bs with
          | .error e => bad := s!"ler: {e}" :: bad
          | .ok d => if d.toRows != b.toRows then bad := "ida e volta" :: bad
      ok := (← check s!"dicionário, {nm} {bad}" bad.isEmpty) && ok
  return ok

#print axioms StrBuf.load_toPlain
#print axioms StrBuf.load_dict_eq_iff
#print axioms Parquet.TextWF.ofDict
#print axioms TextFacts.scan
#print axioms Parquet.decodeStrRaw_utf8
#print axioms Parquet.decodeStrRaw_dict
#print axioms Parquet.joinFacts
#print axioms Kern2.once
#print axioms Column.get_once

/-! ## Hash dos textos

O hash do `group_by` já perdeu os bits do que vinha antes dos últimos bytes: milhões de textos tinham 256 hashes, e o resultado saía certo,
mas pelo caminho lento. Aqui se contam os hashes; o tempo não entra. -/

/-- Quantos dos textos repetem o hash de outro, nos 64 bits, e se as metades de 32 bits quase não repetem. -/
def hashStats (xs : Array String) : Nat × Bool := Id.run do
  let xs := (Std.HashSet.ofList xs.toList).toArray
  let hs := xs.map Utf8.hashStr
  let distinct (f : UInt64 → UInt64) : Nat := (hs.foldl (fun (s : Std.HashSet UInt64) h => s.insert (f h)) {}).size
  -- em 32 bits, 60 mil hashes ao acaso repetem em média 0,4 vez
  let half := xs.size - distinct (· >>> 32) ≤ 6 && xs.size - distinct (· &&& 0xFFFFFFFF) ≤ 6
  return (xs.size - distinct id, half)

def digits (len n : Nat) : String :=
  let d := toString n
  String.ofList (List.replicate (len - d.length) '0') ++ d

def hashes : IO Bool := do
  let n := 4000
  let word (i : Nat) (salt : UInt64) (len : Nat) : String := Id.run do
    let mut r : Rnd := ⟨(UInt64.ofNat i + 1) * 0x9E3779B97F4A7C15 ^^^ salt⟩
    let mut l := []
    for _ in [0:len] do
      let (k, r') := r.next 26
      r := r'
      l := Char.ofNat (97 + k) :: l
    return String.ofList l
  let mut ok := true
  let sets : List (String × (Nat → Nat → String)) := [
    ("números em sequência", fun len i => digits len i),
    ("números espalhados", fun len i => digits len (i * 7919 * 104729 % 10 ^ len)),
    ("letras sorteadas", fun len i => word i 5 len),
    ("só o começo muda", fun len i => word i 7 (min len 5) ++ String.ofList (List.replicate (len - 5) 'x')),
    ("só o meio muda", fun len i => let k := (len - 5) / 2; String.ofList (List.replicate k 'x') ++ word i 9 (min len 5) ++ String.ofList (List.replicate (len - 5 - k) 'y')),
    ("só o fim muda", fun len i => String.ofList (List.replicate (len - 5) 'x') ++ word i 11 (min len 5))]
  for (nm, f) in sets do
    let mut bad := []
    for len in [0:65] do
      let (rep, half) := hashStats ((Array.range n).map (f len))
      if rep != 0 || !half then bad := (len, rep) :: bad
    ok := (← check s!"hash, {nm}, de 0 a 64 bytes: nenhum repetido {if bad.isEmpty then "" else toString bad.reverse}" bad.isEmpty) && ok
  -- como os dados em que o defeito apareceu
  let mail (i : Nat) := s!"{word (i % 997) 1 (3 + i % 5)}.{word (i % 1009) 2 (4 + i % 7)}{i % 9999}@{word (i % 31) 3 (6 + i % 3)}.example.com"
  let url (i : Nat) := s!"https://www.loja.example/produtos/{word (i % 40) 4 6}/{word (i % 1999) 5 (4 + i % 9)}/{10000000 + i * 4481}?ref={word i 6 6}"
  for (nm, f) in [("e-mails", mail), ("URLs", url), ("de 0 a 1999 bytes zero", fun i => String.ofList (List.replicate (i % 2000) '\x00'))] do
    let (rep, half) := hashStats ((Array.range 60000).map f)
    ok := (← check s!"hash, {nm}: {rep} repetidos; as metades quase não repetem: {half}" (rep == 0 && half)) && ok
  return ok

/-- Pares de textos diferentes de 16 bytes com o mesmo hash, feitos de propósito: o segundo bloco desfaz a diferença que o primeiro deixou. -/
def twins (n : Nat) : List (String × String) := Id.run do
  let word (i : Nat) : ByteArray := (digits 8 i).toUTF8
  let w64 (b : ByteArray) : UInt64 := (List.range 8).foldr (fun j x => x * 256 + (b.get! j).toUInt64) 0
  let st (b : ByteArray) : UInt64 := Chain.mix (0x9E3779B97F4A7C15 ^^^ w64 b)
  let end1 := word 12345678
  let mut out := []
  let mut i := 0
  while out.length < n && i < 1000000 do
    let (a, b) := (word (2 * i), word (2 * i + 1))
    let x := w64 end1 ^^^ st a ^^^ st b
    let end2 := (List.range 8).foldl (fun (r : ByteArray) j => r.push (x >>> (8 * UInt64.ofNat j)).toUInt8) .empty
    if x &&& 0x8080808080808080 == 0 then  -- só ASCII, para o texto ser UTF-8 válido
      if let (some s, some t) := (String.fromUTF8? (a ++ end1), String.fromUTF8? (b ++ end2)) then out := (s, t) :: out
    i := i + 1
  return out

/-- Hashes repetidos não levam o `group_by` ao caminho lento: os números de grupo saem com a outra semente. -/
def collisions : IO Bool := do
  let ts := twins 300
  let mut ok ← check "textos diferentes com o mesmo hash" (ts.length == 300 && ts.all fun (a, b) => a != b && Utf8.hashStr a == Utf8.hashStr b)
  let ps := (ts ++ ts.take 100).toArray.flatMap fun (a, b) => #[(a, b), (b, a)]
  let df := frame ps 7
  -- o nulo entra no hash como este número: as duas primeiras linhas têm o mesmo hash
  let nul : DataFrame [("s", .utf8), ("k", .int64)] := ofRows _ ((List.range 600).map fun i =>
    (some "um texto de mais de 7 bytes", if i % 3 == 0 then none else some (if i % 3 == 1 then KeyView.nullCode.toInt64 else Int64.ofNat i), ()))
  let try1 {σ κ ρ : Schema} [SAppend κ [("n", .int64)] ρ] (nm : String) (g : GroupBy σ κ) (T : Nat) : IO Bool := do
    let as : Aggs σ [("n", .int64)] := aggs![n := len]
    let a ← check s!"hashes repetidos, {nm}, T={T}: a primeira semente falha" (g.keyCols.gidWith 0 g.df.small T).isNone
    let b ← check s!"hashes repetidos, {nm}, T={T}: há números de grupo" (g.keyCols.gidCol g.df.small T).isSome
    let c ← check s!"hashes repetidos, {nm}, T={T}: agg" ((g.agg as T).toRows == g.aggRows as)
    return a && b && c
  for T in [1, 16] do
    ok := (← try1 "uma chave" (df.groupBy ["a"]) T) && ok
    ok := (← try1 "duas chaves" (df.groupBy ["a", "b"]) T) && ok
    ok := (← try1 "nulo e número" (nul.groupBy ["s", "k"]) T) && ok
  return ok

/-- Textos fora dos buffers (`boxed`): o `sort` de linhas já em ordem e o `group_by` dão o mesmo, sem números de grupo. -/
def boxedText : IO Bool := do
  let d0 := (frame (pairs 77 700 [0, 1, 5, 9, 17] (alphabets.getD 1 [])).toArray 7).select sel![a := col "a"]
  let d := d0.sort [asc (col "a")]
  let box (d : DataFrame [("a", .utf8)]) : DataFrame [("a", .utf8)] :=
    let c : Column .utf8 d.nrows := d.col "a"
    ⟨d.nrows, .cons "a" ⟨(.boxed (Array.ofFn fun i => StrBuf.load c.data i) : StrBuf d.nrows), c.valid⟩ .nil, d.small⟩
  let mut ok := true
  for T in [1, 4] do
    let key : DataFrame.SortKey [("a", .utf8)] := asc (col "a")
    ok := (← check s!"boxed, em ordem, T={T}" (inOrder [key.col (box d)] T && !inOrder [key.col (box d0)] T)) && ok
    ok := (← check s!"boxed, sort, T={T}" (((box d).sort [key] T).toRows == d.toRows && ((box d0).sort [key] T).toRows == d.toRows)) && ok
    let g := (box d0).groupBy ["a"]
    let as : Aggs [("a", .utf8)] [("n", .int64)] := aggs![n := len]
    ok := (← check s!"boxed, group_by, T={T}" ((g.keyCols.gidCol g.df.small T).isNone && (g.agg as T).toRows == ((d0.groupBy ["a"]).agg as T).toRows)) && ok
  return ok

#print axioms Cols.gidCol
#print axioms Utf8.hashAt_tail_inj

def main (_ : List String) : IO UInt32 := do
  let mut ok ← levenshtein
  ok := (← balance) && ok
  ok := (← normalize) && ok
  ok := (← trigrams) && ok
  ok := (← more) && ok
  ok := (← edges) && ok
  ok := (← limits) && ok
  ok := (← utf8) && ok
  ok := (← repeated) && ok
  ok := (← hashes) && ok
  ok := (← collisions) && ok
  ok := (← boxedText) && ok
  ok := (← scans) && ok
  ok := (← facts) && ok
  ok := (← readFacts) && ok
  ok := (← dicts) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
