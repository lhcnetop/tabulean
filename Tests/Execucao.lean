import Tabulean
import Tests.Conferencia

/-! # Testes da execução por hash contra a definição

`toRows_joinT`, `semiAntiT_eq` etc. já provam a igualdade; aqui se confere o **código compilado**
(buffers, tarefas e `@[extern]` de `Float`/`String`, que a prova supõe corretos). Compara bit a bit,
com todos os tipos de chave, nulos, `NaN` com cargas diferentes, `-0.0`, strings vazias, tabelas
vazias e tamanhos que ativam o paralelismo. A definição é quadrática: um dos lados é pequeno.

Uso: `execucao` roda os testes; `execucao --parte i/k` roda só a parte `i` de `k`;
`execucao --bench [N]` mede (N linhas, padrão 1 milhão). -/

open Tabulean

/-! ## Dados -/

/-- O `k`-ésimo valor de um tipo. Os primeiros são os casos difíceis; `k` e `k'` grandes dão
valores diferentes. -/
def valor : (t : DType) → Nat → t.Val
  | .bool, k => k % 2 == 1
  | .int32, k => match k with
    | 0 => 0 | 1 => -1 | 2 => Int32.minValue | 3 => Int32.maxValue
    | k => Int32.ofNat (k * 7919)
  | .int8, k => match k with
    | 0 => 0 | 1 => -1 | 2 => Int8.minValue | 3 => Int8.maxValue
    | k => Int8.ofNat (k * 37)
  | .int16, k => match k with
    | 0 => 0 | 1 => -1 | 2 => Int16.minValue | 3 => Int16.maxValue
    | k => Int16.ofNat (k * 37)
  | .uint8, k => match k with
    | 0 => 0 | 1 => 1 | 2 => 128 | 3 => 255
    | k => UInt8.ofNat (k * 37)
  | .uint16, k => match k with
    | 0 => 0 | 1 => 1 | 2 => 32768 | 3 => 65535
    | k => UInt16.ofNat (k * 37)
  | .uint32, k => match k with
    | 0 => 0 | 1 => 1 | 2 => 2147483648 | 3 => 4294967295
    | k => UInt32.ofNat (k * 7919)
  | .uint64, k => match k with
    | 0 => 0 | 1 => 1 | 2 => 9223372036854775808 | 3 => 18446744073709551615 | 4 => 4294967296
    | k => UInt64.ofNat (k * 1099511627791)
  | .int64, k => match k with
    | 0 => 0 | 1 => -1 | 2 => Int64.minValue | 3 => Int64.maxValue | 4 => Int64.ofNat (2 ^ 32)
    | k => Int64.ofNat (k * 1099511627791)
  | .float64, k => match k with
    | 0 => 0.0 | 1 => -0.0 | 2 => Float.ofBits 0x7FF8000000000000 | 3 => Float.ofBits 0xFFF8000000000001
    | 4 => Float.ofBits 0x7FF0000000000000 | 5 => Float.ofBits 0xFFF0000000000000 | 6 => Float.ofBits 1
    | 7 => Float.ofBits 0x7FF0000000000001
    | k => k.toFloat / 8
  | .float32, k => match k with
    | 0 => 0.0 | 1 => -0.0 | 2 => Float32.ofBits 0x7FC00000 | 3 => Float32.ofBits 0xFFC00001
    | 4 => Float32.ofBits 0x7F800000 | 5 => Float32.ofBits 0xFF800000 | 6 => Float32.ofBits 1
    | 7 => Float32.ofBits 0x7F800001
    | k => k.toFloat.toFloat32 / 8
  | .timestamp, k => ⟨Int64.ofNat (k * 86400000000) - 5⟩
  | .timestampMs, k => ⟨Int64.ofNat (k * 86400000) - 5⟩
  | .timestampNs, k => match k with
    | 0 => ⟨Int64.minValue⟩ | 1 => ⟨Int64.maxValue⟩ | k => ⟨Int64.ofNat (k * 86400000000000) - 5⟩
  | .time, k => match k with
    | 0 => ⟨Int64.minValue⟩ | 1 => ⟨Int64.maxValue⟩ | k => ⟨Int64.ofNat (k * 86400000000000) - 5⟩
  | .decimal p _ _, k => match k with
    | 0 => ⟨Int64.ofNat (10 ^ p - 1)⟩ | 1 => ⟨-Int64.ofNat (10 ^ p - 1)⟩ | k => ⟨Int64.ofNat (k * 7919) - 99999⟩
  | .date, k => match k with
    | 0 => ⟨-2147483648⟩ | 1 => ⟨2147483647⟩ | 2 => ⟨-1⟩ | k => ⟨Int32.ofNat k⟩
  | .utf8, k => match k with
    | 0 => "" | 1 => "a" | 2 => "aa" | 3 => "ação €😀" | 4 => String.ofList (List.replicate 300 'x')
    | k => s!"chave-{k}"

/-- Espalha `i` em `[0, m)`. -/
def mistura (i m seed : Nat) : Nat := ((i + seed) * 2654435761 % 4294967291 / 7) % m

/-- Coluna de `n` linhas com `m` valores distintos; com `nulos`, um quinto delas é nulo. -/
def coluna (t : DType) (n m seed : Nat) (nulos : Bool) (h : n * 8 < USize.size) : Column t n :=
  if nulos then Column.ofFn n (fun i => if mistura i.val 5 (seed + 3) == 0 then none else some (valor t (mistura i.val m seed))) h
  else Column.ofFnDense n (fun i => valor t (mistura i.val m seed)) h

abbrev Esq (t : DType) : Schema := [("k", t), ("v", .int64), ("s", .utf8)]
abbrev Dir (t : DType) : Schema := [("v", .float64), ("k", t), ("w", .bool)]

def esq (t : DType) (n m seed : Nat) (nulos : Bool) (h : n * 8 < USize.size) : DataFrame (Esq t) :=
  ⟨n, .cons "k" (coluna t n m seed nulos h) (.cons "v" (coluna .int64 n n 1 false h) (.cons "s" (coluna .utf8 n 9 2 true h) .nil)), h⟩

def dir (t : DType) (n m seed : Nat) (nulos : Bool) (h : n * 8 < USize.size) : DataFrame (Dir t) :=
  ⟨n, .cons "v" (coluna .float64 n 20 5 true h) (.cons "k" (coluna t n m seed nulos h) (.cons "w" (coluna .bool n 2 7 false h) .nil)), h⟩

/-- Os buffers de uma coluna de texto que está no layout Arrow. -/
def buffers {n : Nat} (s : StrBuf n) (h : n * 8 < USize.size) : TextBuf n :=
  s.text?.getD ⟨Buf.ofFn (n + 1) (fun _ => 0) (TextBuf.offs_small n h), .empty, .unknown⟩

/-! ## Comparação bit a bit -/

def nomeTipo (t : DType) : String := ((repr t).pretty.splitOn ".").getLast!

def bits : (t : DType) → t.Val → UInt64 ⊕ String
  | .float64, x => .inl x.toBits
  | .float32, x => .inl x.toBits.toUInt64
  | t, x => t.enc x

def linhaIgual : {σ : Schema} → Row σ → Row σ → Bool
  | [], _, _ => true
  | (_, t) :: _, a, b => (a.1.map (bits t) == b.1.map (bits t)) && linhaIgual a.2 b.2

def tudoIgual {σ : Schema} (a b : List (Row σ)) : Bool :=
  a.length == b.length && (a.zip b).all fun p => linhaIgual p.1 p.2

/-- `parte` de `de`: só rodam as chamadas cujo número deixa esse resto (`vez`). -/
structure Placar where
  casos : Nat := 0
  falhas : Nat := 0
  chamadas : Nat := 0
  parte : Nat := 0
  de : Nat := 1
  naVez : Bool := false

/-- A parte pedida na linha de comando (a partir de 0) e o número de partes. -/
initialize parteDe : IO.Ref (Nat × Nat) ← IO.mkRef (0, 1)

/-- Uma chamada de teste: recebe o próximo número, e só roda se ele for desta parte. -/
def vez (p : IO.Ref Placar) (a : IO Unit) : IO Unit := do
  let s ← p.get
  p.set { s with chamadas := s.chamadas + 1, naVez := true }
  if s.chamadas % s.de == s.parte then a
  p.modify ({ · with naVez := false })

open Lean in
/-- Troca cada chamada `testaX p …` por `vez p (testaX p …)`. -/
partial def comVez (s : Syntax) : MacroM Syntax := do
  if s.isOfKind ``Parser.Term.doExpr && s[0].isOfKind ``Parser.Term.app && "testa".isPrefixOf s[0][0].getId.toString then
    let e : Term := ⟨s[0]⟩
    let p : Term := ⟨s[0][1][0]⟩
    return s.setArg 0 (← `(vez $p $e))
  match s with
  | .node i k as => return .node i k (← as.mapM comVez)
  | _ => return s

/-- `porPartes% do …`: o bloco, com cada chamada `testaX p …` dentro de uma `vez`. -/
macro "porPartes% " b:term : term => return ⟨← comVez b⟩

/-- Um caso. Fora de uma `vez`, ele rodaria em todas as partes: conta como falha. -/
def confere (p : IO.Ref Placar) (nome : String) (ok : Bool) : IO Unit := do
  let ok := ok && (← p.get).naVez
  p.modify fun s => { s with casos := s.casos + 1, falhas := s.falhas + (if ok then 0 else 1) }
  unless ok do IO.println s!"FALHOU: {nome}"

def tipos : List DType := [.bool, .int8, .int16, .uint8, .uint16, .uint32, .uint64, .int32, .int64, .float64, .float32, .timestamp, .date, .timestampMs, .timestampNs, .decimal 10 2, .utf8]

/-! ## Textos pelos bytes -/

/-- Comparação de textos pelos bytes (`TextBuf.sameBytes`): tamanhos 0 a 40, iguais ou com um byte trocado em cada
posição, e textos que são prefixo um do outro. -/
def testaBytes (p : IO.Ref Placar) : IO Unit := do
  for len in List.range 41 do
    let base := (List.range len).map fun i => Char.ofNat (97 + i % 23)
    let outros := (List.range len).map fun k => String.ofList (base.set k 'Z')
    let xs := (String.ofList base :: String.ofList base :: String.ofList (base ++ ['a']) :: String.ofList (base.drop 1) :: outros).toArray
    if h : xs.size * 8 < USize.size then
      let s : TextBuf xs.size := buffers (StrBuf.build xs.size (fun i => xs[i]) h) h
      let ruim := (List.finRange xs.size).any fun i => (List.finRange xs.size).any fun j => s.sameBytes i j != (xs[i] == xs[j])
      confere p s!"mesmos bytes, tamanho {len}" (!ruim)

/-! ## Joins -/

def testaJoin (p : IO.Ref Placar) (t : DType) (nl nr m : Nat) (nulosL nulosR : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let l := esq t nl m 11 nulosL h.1
    let r := dir t nr m 5 nulosR h.2
    let nome := s!"{nomeTipo t} {nl}x{nr} m={m} nulos={nulosL},{nulosR}"
    for how in [JoinHow.inner, .left] do
      let ref := l.joinList r "k" how
      for T in [1, 3, 16] do
        confere p s!"join {if how == .inner then "inner" else "left"} T={T} {nome}" (tudoIgual (l.joinT r "k" how T).toRows ref)
    let ls := l.toRows
    let rs := r.toRows
    let par := ls.map fun x => !(joinMatches (·.getIdx (HasIdx.idx "k")) (·.getIdx (HasIdx.idx "k")) x rs).isEmpty
    let com := ((ls.zip par).filter (·.2)).map (·.1)
    let sem := ((ls.zip par).filter (!·.2)).map (·.1)
    for T in [1, 16] do
      confere p s!"semi T={T} {nome}" (tudoIgual (l.semiAntiT r "k" true T).toRows com)
      confere p s!"anti T={T} {nome}" (tudoIgual (l.semiAntiT r "k" false T).toRows sem)
      confere p s!"semiJoin T={T} {nome}" (tudoIgual (l.semiAntiRows r "k" true T).toRows com)
      confere p s!"antiJoin T={T} {nome}" (tudoIgual (l.semiAntiRows r "k" false T).toRows sem)
    -- os mesmos pares com tarefas, mesmo em tabelas pequenas (a API usa uma tarefa só)
    let a := joinPairsOf (l.cols.getIdx (HasIdx.idx "k")) (r.cols.getIdx (HasIdx.idx "k")) (fun r => r.val) (some nr) h.1 h.2 1
    let b := joinPairsOf (l.cols.getIdx (HasIdx.idx "k")) (r.cols.getIdx (HasIdx.idx "k")) (fun r => r.val) (some nr) h.1 h.2 5
    confere p s!"pares T=1 e T=5 {nome}" (a.1 == b.1 && a.2 == b.2)

/-- A busca que o join de uma chave que não é texto usa: a tabela por valor, ou os pares, com os bits antes da cadeia, o mapa dos hashes antes da
cadeia, ou só a cadeia. É a escolha de `lookU64` e de `pairsU64` (`Api/GroupChain.lean`), e serve para saber que cada caso de `testaBusca` passa por onde devia. -/
def caminho {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl) (vr : Option (Bitmap nr)) (cr : Buf UInt64 nr) (tem : Fin nl → Bool)
    (hr : nr < USize.size) (T : Nat) : String :=
  let o := if nr ≤ 16 * nl then KeyTab.faixa? vr cr (KeyTab.limBits nl nr) T else none
  if let some F := KeyTab.densa nl o then if !tentaCadeia nl nr && KeyTab.repete F then "repetidas" else "tabela" else
  let o := if 65536 ≤ nl && tentaCadeia nl nr then o else none
  match KeyTab.peneira o vl cl hr T with
  | .bits .. => "bits"
  | .nada => if (Chain.filtro o.isNone tem (validOf vr) (fun r => cr.get r)).size != 0 then "mapa" else "cadeia"

/-- As buscas de `semiJoin`, `antiJoin` e `join` por uma chave, contra uma tabela comum (`Std.HashMap`), em tamanhos em que a definição, quadrática,
não cabe. `kl` e `kr` dão a chave de cada linha, ou nulo. `via` é o caminho esperado (`caminho`), e `faixa`, se a direita tem de caber nos bits. -/
def testaBusca (p : IO.Ref Placar) (nome : String) (t : DType) (nl nr : Nat) (kl kr : Nat → Option t.Val) (via : String) (faixa : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let cl := Column.ofFn nl (fun i => kl i.val) h.1
    let cr := Column.ofFn nr (fun i => kr i.val) h.2
    let txt := fun (x : t.Val) => match t.enc x with | .inl a => toString a | .inr s => "s" ++ s
    let mut linhas : Std.HashMap String (Array Nat) := {}
    for r in [0:nr] do
      if let some x := kr r then linhas := linhas.alter (txt x) fun a => some ((a.getD #[]).push r)
    let ref : Array (Array Nat) := Array.ofFn (n := nl) fun i => match kl i.val with | none => #[] | some x => linhas.getD (txt x) #[]
    let nome := s!"{nome} {nomeTipo t} {nl}x{nr}"
    if t != .utf8 then
      let a := cl.codes h.1
      let b := cr.codes h.2
      have hr : nr < USize.size := by omega
      let c := caminho cl.valid a cr.valid b (fun i => ref[i.val]!.size != 0) hr 16
      confere p s!"caminho {nome}: {c}" (c == via)
      confere p s!"faixa {nome}" ((KeyTab.faixa? cr.valid b (KeyTab.limBits nl nr) 16).isSome == faixa)
    for T in [1, 3, 16] do
      for nul in [false, true] do
        for keep in [true, false] do
          let quer := (Array.range nl).filter fun i => (if (kl i).isSome then ref[i]!.size != 0 else nul) == keep
          confere p s!"linhas nul={nul} keep={keep} T={T} {nome}" ((matchIdxN cl cr nul keep h.1 h.2 T).map (·.val) == quer)
      match lookOf? cl cr h.1 h.2 T with
      | some b => confere p s!"uma linha T={T} {nome}" ((List.finRange nl).all fun i => (Chain.rowsOf nr (b.get i)).map (·.val) == ref[i.val]!.toList)
      | none => confere p s!"uma linha T={T} {nome}: desistiu sem repetidas" (ref.any (·.size > 1) || (!tentaCadeia nl nr && via != "tabela"))
      let a := joinPairsOf cl cr (fun r => r.val) (some nr) h.1 h.2 T
      let quer := (Array.range nl).flatMap fun i => if ref[i]!.isEmpty then #[(i, nr)] else ref[i]!.map fun r => (i, r)
      confere p s!"pares left T={T} {nome}" ((a.1.map (·.val)).zip a.2 == quer && a.1.size == a.2.size)
      let a := joinPairsOf cl cr (fun r => r) none h.1 h.2 T
      let quer := (Array.range nl).flatMap fun i => ref[i]!.map fun r => (i, r)
      confere p s!"pares inner T={T} {nome}" ((a.1.map (·.val)).zip (a.2.map (·.val)) == quer && a.1.size == a.2.size)
    -- a API, com e sem `nullsEqual`
    let l : DataFrame [("k", t), ("v", .int64)] := ⟨nl, .cons "k" cl (.cons "v" (Column.ofFnDense nl (fun i => Int64.ofNat i.val) h.1) .nil), h.1⟩
    let d : DataFrame [("k", t), ("w", .int64)] := ⟨nr, .cons "k" cr (.cons "w" (Column.ofFnDense nr (fun i => Int64.ofNat i.val) h.2) .nil), h.2⟩
    let nuloD := (Array.range nr).any fun r => (kr r).isNone
    let quais := fun (x : DataFrame [("k", t), ("v", .int64)]) => (List.finRange x.nrows).map fun i => (x.col "v").get i
    let quer := fun (igual b : Bool) => ((List.range nl).filter fun i => (if (kl i).isSome then ref[i]!.size != 0 else igual && nuloD) == b).map
      fun i => some (Int64.ofNat i)
    confere p s!"semiJoin {nome}" (quais (l.semiJoin d "k") == quer false true)
    confere p s!"antiJoin {nome}" (quais (l.antiJoin d "k") == quer false false)
    confere p s!"semiJoin nullsEqual {nome}" (quais (l.semiJoin d "k" (nullsEqual := true)) == quer true true)
    confere p s!"antiJoin nullsEqual {nome}" (quais (l.antiJoin d "k" (nullsEqual := true)) == quer true false)

/-- Os casos de `testaBusca`: os limites de `Compute/KeyTab.lean` e de `Compute/ChainFilter.lean`, dos dois lados. -/
def testaBuscas (p : IO.Ref Placar) : IO Unit := do
  let i64 := fun (f : Nat → Int) (i : Nat) => some (Int64.ofInt (f i))
  let nulos := fun {α : Type} (f : Nat → Option α) (i : Nat) => if mistura i 5 3 == 0 then none else f i
  let menor : Int := -(2 ^ 63)
  let maior : Int := 2 ^ 63 - 1
  -- uma chave em cada 97 é um extremo do inteiro: fora da faixa, e a subtração dá a volta
  let ext := fun (f : Nat → Int) (i : Nat) => if i % 97 == 5 then (if i % 2 == 0 then menor else maior) else f i
  let em := fun (lo : Int) (m sem : Nat) (i : Nat) => lo + mistura i m sem
  let busca := testaBusca p
  busca "negativos" .int64 1000 300 (i64 (ext (em (-500) 1000 3))) (i64 fun r => (r : Int) * 3 - 450) "tabela" true
  busca "negativos, nulos" .int64 1000 300 (nulos (i64 (ext (em (-500) 1000 3)))) (nulos (i64 fun r => (r : Int) * 3 - 450)) "tabela" true
  busca "no menor" .int64 1000 300 (i64 (ext (em menor 400 3))) (i64 fun r => menor + r) "tabela" true
  busca "no maior" .int64 1000 300 (i64 (ext (em (maior - 400) 400 3))) (i64 fun r => maior - r) "tabela" true
  busca "menor e maior" .int64 1000 300 (i64 (ext (em menor 400 3))) (i64 (ext fun r => menor + r)) "cadeia" false
  busca "repetidas" .int64 1000 300 (i64 (ext (em (-10) 60 3))) (i64 (em (-10) 40 5)) "cadeia" true
  busca "uma linha" .int64 1000 1 (i64 (em (-3) 7 3)) (i64 fun _ => -1) "tabela" true
  busca "só nulos" .int64 1000 50 (nulos (i64 (em 0 7 3))) (fun _ => none) "cadeia" true
  busca "direita vazia" .int64 1000 0 (nulos (i64 (em 0 7 3))) (fun _ => none) "tabela" true
  busca "esquerda vazia" .int64 0 300 (fun _ => none) (i64 fun r => r) "cadeia" true
  busca "tudo vazio" .int64 0 0 (fun _ => none) (fun _ => none) "cadeia" false
  -- acima de 2^63 o código é negativo: junto de 2^63 a faixa dá a volta no inteiro com sinal
  let u64 := fun (f : Nat → Nat) (i : Nat) => some (UInt64.ofNat (f i))
  busca "perto do fim" .uint64 1000 300 (u64 fun i => if i % 97 == 5 then i else 2 ^ 64 - 1 - mistura i 400 3) (u64 fun r => 2 ^ 64 - 1 - r) "tabela" true
  busca "em volta de 2^63" .uint64 1000 300 (u64 fun i => 2 ^ 63 - 200 + mistura i 400 3) (u64 fun r => 2 ^ 63 - 150 + r) "cadeia" false
  busca "extremos" .int32 1000 300 (fun i => some (Int32.ofInt (-(2 ^ 31) + mistura i 400 3))) (fun r => some (Int32.ofInt (-(2 ^ 31) + r))) "tabela" true
  busca "dias" .date 1000 300 (fun i => some ⟨Int32.ofInt (mistura i 400 3 - 200)⟩) (fun r => some ⟨Int32.ofInt (r - 150)⟩) "tabela" true
  busca "lógico" .bool 1000 1 (nulos fun i => some (mistura i 2 3 == 0)) (fun _ => some true) "tabela" true
  busca "zeros e NaN" .float64 1000 9 (fun i => some (valor .float64 (mistura i 12 3))) (fun r => some (valor .float64 r)) "cadeia" false
  -- com tarefas
  busca "tabela" .int64 150000 80000 (nulos (i64 (ext (em (-40000) 100000 3)))) (nulos (i64 fun r => (r : Int) - 40000)) "tabela" true
  busca "tabela, repetidas" .int64 150000 30000 (i64 (em 0 200000 3)) (i64 (em 0 100000 5)) "tabela" true
  busca "repetidas, direita grande" .int64 150000 70000 (i64 (em 0 200000 3)) (i64 (em 0 100000 5)) "repetidas" true
  busca "em ordem, repetidas" .int64 90000 150000 (i64 fun i => i) (i64 fun r => ((r / 2) * 6 : Nat)) "repetidas" true
  busca "bits" .int64 150000 1000 (nulos (i64 (ext (em (-1000000) 2000000 3)))) (nulos (i64 fun r => (r : Int) * 2000 - 1000000)) "bits" true
  busca "bits, repetidas" .int64 150000 30000 (i64 (ext (em 0 1000000 3))) (i64 (em 0 20000 5)) "bits" true
  busca "bits, muitos pares" .int64 150000 1000 (i64 fun i => ((em 0 1000 3 i : Int) * 2000)) (i64 fun r => (r : Int) * 2000) "cadeia" true
  busca "mapa" .int64 150000 1000 (nulos (i64 (ext fun i => (em 0 30000 3 i : Int) * 1000000007))) (nulos (i64 fun r => (r : Int) * 1000000007)) "mapa" false
  busca "mapa, repetidas" .int64 150000 70000 (i64 (ext fun i => (em 0 1000000 3 i : Int) * 1000000007)) (i64 fun r => (em 0 50000 5 r : Int) * 1000000007) "mapa" false
  busca "espalhadas, muitos pares" .int64 150000 1000 (i64 fun i => (em 0 1000 3 i : Int) * 1000000007) (i64 fun r => (r : Int) * 1000000007) "cadeia" false
  busca "direita maior" .int64 5000 150000 (nulos (i64 (ext (em (-70000) 200000 3)))) (nulos (i64 fun r => (r : Int) - 70000)) "cadeia" true
  busca "direita maior, até 16 vezes" .int64 12000 150000 (i64 (ext (em (-70000) 200000 3))) (i64 fun r => (r : Int) - 70000) "tabela" true
  busca "mapa" .utf8 150000 1000 (nulos fun i => some s!"chave-{mistura i 30000 3}") (nulos fun r => some s!"chave-{r}") "" false
  busca "muitos pares" .utf8 70000 100 (fun i => some s!"chave-{mistura i 120 3}") (fun r => some s!"chave-{r % 90}") "" false

/-- `semiJoin` e `antiJoin` de texto, que comparam bytes, contra a definição: tamanhos 0 a 40, iguais ou com um byte trocado, e buffers em que
o trecho de uma linha corta um caractere ao meio (`corte`) ou não é UTF-8 (`sujo`). -/
def testaSemiTexto (p : IO.Ref Placar) : IO Unit := do
  let base := fun len => (List.range len).map fun i => Char.ofNat (97 + i % 23)
  let textos := ((List.range 41).flatMap fun len =>
    String.ofList (base len) :: [0, 3, 7, 8, 15, 16, 31, len - 1].map fun k => String.ofList ((base len).set k 'Z')).toArray
  let monta := fun (n : Nat) (passo : Nat) (corte sujo nulos : Bool) (h : n * 8 < USize.size) =>
    let s : TextBuf n := buffers (StrBuf.build n (fun i => textos[(i.val * passo) % textos.size]?.getD "") h) h
    let par := (String.ofList (List.replicate (s.data.size / 2 + 1) 'é')).toByteArray
    let dados := if corte then par else if sujo then (List.range s.data.size).foldl (fun (b : ByteArray) i => if i % 50 == 0 then b.set! i 0xF0 else b) s.data
      else s.data
    let c : Column .utf8 n := ⟨(.plain ⟨s.offsets, dados, .unknown⟩ : StrBuf n), if nulos then some (Bitmap.ofFn n (fun i => i.val % 7 != 2) h) else none⟩
    (⟨n, .cons "s" c (.cons "v" (coluna .int64 n n 1 false h) .nil), h⟩ : DataFrame [("s", .utf8), ("v", .int64)])
  for (nl, nr) in [(textos.size, 150), (1500, 40), (300, 0), (0, 3), (66000, 5)] do
    if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
      for (ce, se) in [(false, false), (true, false), (false, true)] do
        for (cd, sd) in [(false, false), (true, false), (false, true)] do
          for nulos in [false, true] do
            let l := monta nl 1 ce se nulos h.1
            let r := monta nr 5 cd sd nulos h.2
            let ls := l.toRows
            let rs := r.toRows
            let nome := s!"texto {nl}x{nr} corte={ce},{cd} sujo={se},{sd} nulos={nulos}"
            let com := ls.map fun x => rs.any (JoinCols.rel "s" true x)
            let sem := ls.map fun x => rs.any (JoinCols.rel "s" false x)
            let so := fun (m : List Bool) (b : Bool) => ((ls.zip m).filter (·.2 == b)).map (·.1)
            confere p s!"semiJoin nullsEqual {nome}" (tudoIgual (l.semiJoin r "s" (nullsEqual := true)).toRows (so com true))
            confere p s!"antiJoin nullsEqual {nome}" (tudoIgual (l.antiJoin r "s" (nullsEqual := true)).toRows (so com false))
            confere p s!"semiJoin {nome}" (tudoIgual (l.semiJoin r "s").toRows (so sem true))
            confere p s!"antiJoin {nome}" (tudoIgual (l.antiJoin r "s").toRows (so sem false))

/-- `abs` e `clip` de float, que trabalham nos bits, contra as contas em `Float`, bit a bit: os dois zeros, `NaN` de
qualquer sinal e carga, infinitos, subnormais e bits espalhados; limites `NaN`, iguais, com sinal trocado e invertidos. -/
def testaAbsClip (p : IO.Ref Placar) : IO Unit := do
  let d64 : Array UInt64 := #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x8010000000000000,
    0x3FEFFFFFFFFFFFFF, 0x3FF0000000000000, 0x3FF0000000000001, 0xBFF0000000000000, 0xC059000000000000, 0x4059000000000000,
    0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000000,
    0x7FF0000000000001, 0xFFF0000000000001, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]
  let d32 : Array UInt32 := #[0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x00800000, 0x80800000, 0x3F7FFFFF, 0x3F800000, 0x3F800001,
    0xBF800000, 0xC2C80000, 0x42C80000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001,
    0xFF800001, 0x7FFFFFFF, 0xFFFFFFFF]
  let n := 700
  if h : n * 8 < USize.size then
    let b64 := fun (i : Nat) => d64[i]?.getD (UInt64.ofNat ((i + 1) * 0x9E3779B97F4A7C15))
    let b32 := fun (i : Nat) => d32[i]?.getD (UInt32.ofNat ((i + 1) * 0x9E3779B1))
    for nulos in [false, true] do
      let vale := fun (i : Nat) => !nulos || i % 5 != 3
      let v : Option (Bitmap n) := if nulos then some (Bitmap.ofFn n (fun i => vale i.val) h) else none
      let c64 : Column .float64 n := ⟨(Buf.ofFn n (fun i => b64 i.val) h : Buf UInt64 n), v⟩
      let c32 : Column .float32 n := ⟨(Buf.ofFn n (fun i => b32 i.val) (by show n * 4 < _; omega) : Buf UInt32 n), v⟩
      let d : DataFrame [("x", .float64), ("y", .float32)] := ⟨n, .cons "x" c64 (.cons "y" c32 .nil), h⟩
      let x : Expr [("x", .float64), ("y", .float32)] .float64 := col "x"
      let y : Expr [("x", .float64), ("y", .float32)] .float32 := col "y"
      let certo64 := fun (e : Expr [("x", .float64), ("y", .float32)] .float64) (f : Float → Float) =>
        let c := e.evalCol d
        (List.finRange n).all fun i => (c.get i).map Float.toBits == if vale i.val then some (f (Float.ofBits (b64 i.val))).toBits else none
      let certo32 := fun (e : Expr [("x", .float64), ("y", .float32)] .float32) (f : Float32 → Float32) =>
        let c := e.evalCol d
        (List.finRange n).all fun i => (c.get i).map Float32.toBits == if vale i.val then some (f (Float32.ofBits (b32 i.val))).toBits else none
      confere p s!"abs pelos bits nulos={nulos}" (certo64 x.abs Float.abs)
      for l in d64 do
        for k in d64 do
          let lo := Float.ofBits l
          let hi := Float.ofBits k
          confere p s!"clip pelos bits {l} {k} nulos={nulos}" (certo64 (x.clip lo hi) fun v =>
            if v < lo then lo else if v > hi then hi else v)
      for l in d32 do
        for k in d32 do
          let lo := Float32.ofBits l
          let hi := Float32.ofBits k
          confere p s!"clip de float32 pelos bits {l} {k} nulos={nulos}" (certo32 (y.clip lo hi) fun v =>
            if v < lo then lo else if v > hi then hi else v)
    let z : DataFrame [("x", .float64)] := DataFrame.ofRows _ [(some (-0.0), ()), (some 0.0, ()), (none, ())]
    confere p "abs dos zeros" ((z.select (.cons "x" (col "x" : Expr [("x", .float64)] .float64).abs .nil)).toRows.map (fun r => r.1.map Float.toBits) ==
      [some 0, some 0, none])

abbrev Esq2 (t : DType) : Schema := [("k", t), ("i", .int64), ("s", .utf8), ("j", .int32), ("v", .int64)]
abbrev Dir2 (t : DType) : Schema := [("w", .float64), ("s", .utf8), ("k", t), ("i", .int64), ("j", .int32)]

/-- `crossJoin` contra a definição, com blocos de um e de dois níveis nas repetições da direita. -/
def testaCross (p : IO.Ref Placar) (t : DType) (nl nr : Nat) (nulos : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let l := esq t nl 7 11 nulos h.1
    let r : DataFrame [("w", t), ("s", .utf8), ("b", .bool)] := ⟨nr, .cons "w" (coluna t nr 5 5 nulos h.2)
      (.cons "s" (coluna .utf8 nr 6 8 nulos h.2) (.cons "b" (coluna .bool nr 2 3 (!nulos) h.2) .nil)), h.2⟩
    for T in [1, 5] do
      confere p s!"cross T={T} {nomeTipo t} {nl}x{nr} nulos={nulos}" (tudoIgual (l.crossJoinT r T).toRows (l.crossJoinList r))

/-- Join por várias chaves contra a definição: duas e três sem texto (laços próprios), e com texto. -/
def testaJoinVarias (p : IO.Ref Placar) (t : DType) (nl nr m : Nat) (nulosL nulosR : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let l : DataFrame (Esq2 t) := ⟨nl, .cons "k" (coluna t nl m 11 nulosL h.1) (.cons "i" (coluna .int64 nl 6 3 nulosL h.1)
      (.cons "s" (coluna .utf8 nl 6 2 nulosL h.1) (.cons "j" (coluna .int32 nl 3 4 false h.1)
      (.cons "v" (coluna .int64 nl nl 1 false h.1) .nil)))), h.1⟩
    let r : DataFrame (Dir2 t) := ⟨nr, .cons "w" (coluna .float64 nr 20 5 true h.2) (.cons "s" (coluna .utf8 nr 6 8 nulosR h.2)
      (.cons "k" (coluna t nr m 5 nulosR h.2) (.cons "i" (coluna .int64 nr 6 9 false h.2)
      (.cons "j" (coluna .int32 nr 3 1 nulosR h.2) .nil)))), h.2⟩
    let ls := l.toRows
    let rs := r.toRows
    let um {K : Type} (nm : String) (on : K) [J : JoinOn (Esq2 t) (Dir2 t) on] : IO Unit := do
      let nome := s!"{nm} {nomeTipo t} {nl}x{nr} m={m} nulos={nulosL},{nulosR}"
      let ms := ls.map fun x => rs.filter (J.rel x)
      let idx := ((List.range nl).zip ms)
      for T in [1, 5] do
        let a := J.inner l.cols r.cols h.1 h.2 T
        let b := J.left l.cols r.cols h.1 h.2 T
        -- a linha da esquerda em cada par, e o valor da linha da direita
        confere p s!"inner {nome} T={T}" (a.1.toList.map (·.val) == idx.flatMap (fun (i, m) => m.map fun _ => i) &&
          tudoIgual (a.2.toList.map r.row) ms.flatten)
        confere p s!"left {nome} T={T}" (b.1.toList.map (·.val) == idx.flatMap (fun (i, m) => if m.isEmpty then [i] else m.map fun _ => i) &&
          tudoIgual (b.2.toList.map fun q => if hq : q < nr then r.row ⟨q, hq⟩ else Row.nulls _) (ms.flatMap fun m => if m.isEmpty then [Row.nulls _] else m))
        let com := (idx.filter fun x => !x.2.isEmpty).map (·.1)
        let sem := (idx.filter fun x => x.2.isEmpty).map (·.1)
        confere p s!"semi {nome} T={T}" ((J.idx l.cols r.cols true h.1 h.2 T).toList.map (·.val) == com)
        confere p s!"anti {nome} T={T}" ((J.idx l.cols r.cols false h.1 h.2 T).toList.map (·.val) == sem)
    um "k,i" ["k", "i"]
    um "j,i,k" ["j", "i", "k"]
    um "k,s" ["k", "s"]
    um "s,j,k,i" ["s", "j", "k", "i"]
    um "[k]" ["k"]
    for how in [JoinHow.inner, .left] do
      confere p s!"join k,i {nomeTipo t} {nl}x{nr}" (tudoIgual (l.joinT r ["k", "i"] how 5).toRows (l.joinListOn r ["k", "i"] how))
      confere p s!"join k,s {nomeTipo t} {nl}x{nr}" (tudoIgual (l.joinT r ["k", "s"] how 5).toRows (l.joinListOn r ["k", "s"] how))
    let d := r.drop "w"
    confere p s!"full k,i {nomeTipo t} {nl}x{nr}" (tudoIgual (l.fullJoinT d ["k", "i"] 5).toRows (l.fullJoinList d ["k", "i"]))
    confere p s!"full k {nomeTipo t} {nl}x{nr}" (tudoIgual (l.fullJoinT d "k" 5).toRows (l.fullJoinList d "k"))
    confere p s!"full s,j = s,j {nomeTipo t} {nl}x{nr}" (tudoIgual (l.fullJoinT d (leftRight ["s", "j"] ["s", "j"]) 1).toRows (l.fullJoinList d ["s", "j"]))
    if nl * nr ≤ 20000 then
      for T in [1, 5] do
        confere p s!"cross T={T} {nomeTipo t} {nl}x{nr}" (tudoIgual (l.crossJoinT d T).toRows (l.crossJoinList d))
    confere p s!"semiJoin k,i {nomeTipo t} {nl}x{nr}" (tudoIgual (l.semiJoin r ["k", "i"]).toRows
      (ls.filter fun x => rs.any (JoinOn.rel ["k", "i"] x)))

/-- `joinWith` contra a definição, com e sem `nullsEqual`: uma chave, várias, com texto. -/
def testaJoinCom (p : IO.Ref Placar) (t : DType) (nl nr m : Nat) (nulosL nulosR : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let l : DataFrame [("k", t), ("s", .utf8), ("v", .int64)] := ⟨nl, .cons "k" (coluna t nl m 11 nulosL h.1)
      (.cons "s" (coluna .utf8 nl 4 2 nulosL h.1) (.cons "v" (coluna .int64 nl nl 1 false h.1) .nil)), h.1⟩
    let r : DataFrame [("w", .float64), ("s", .utf8), ("k", t)] := ⟨nr, .cons "w" (coluna .float64 nr 20 5 true h.2)
      (.cons "s" (coluna .utf8 nr 4 8 nulosR h.2) (.cons "k" (coluna t nr m 5 nulosR h.2) .nil)), h.2⟩
    for how in [JoinStrategy.inner, .left, .right, .full] do
      for ne in [false, true] do
        let nome := s!"{repr how} nullsEqual={ne} {nomeTipo t} {nl}x{nr} m={m} nulos={nulosL},{nulosR}"
        confere p s!"joinWith k {nome}" (tudoIgual (l.joinWithT r "k" how "_right" ne (some false) 5).toRows
          (l.joinWithList r "k" how "_right" ne (some false)))
        confere p s!"joinWith s {nome}" (tudoIgual (l.joinWithT r "s" how "_right" ne (some false) 1).toRows
          (l.joinWithList r "s" how "_right" ne (some false)))
        confere p s!"joinWith k,s {nome}" (tudoIgual (l.joinWithT r ["k", "s"] how "_right" ne (some false) 5).toRows
          (l.joinWithList r ["k", "s"] how "_right" ne (some false)))
    let ls := l.toRows
    let rs := r.toRows
    let semi {K : Type} (nm : String) (on : K) [JoinCols [("k", t), ("s", .utf8), ("v", .int64)] [("w", .float64), ("s", .utf8), ("k", t)] on] : IO Unit := do
      let com := fun x => rs.any (JoinCols.rel on true x)
      let nome := s!"{nm} nullsEqual {nomeTipo t} {nl}x{nr} m={m} nulos={nulosL},{nulosR}"
      confere p s!"semiJoin {nome}" (tudoIgual (l.semiJoin r on (nullsEqual := true)).toRows (ls.filter com))
      confere p s!"antiJoin {nome}" (tudoIgual (l.antiJoin r on (nullsEqual := true)).toRows (ls.filter (!com ·)))
    semi "k" "k"
    semi "s" "s"
    semi "k,s" ["k", "s"]
    confere p s!"joinWith full junto {nomeTipo t} {nl}x{nr}" (tudoIgual (l.joinWithT r ["s", "k"] .full "_right" true (some true) 5).toRows
      (l.joinWithList r ["s", "k"] .full "_right" true (some true)))
    confere p s!"joinWith right junto {nomeTipo t} {nl}x{nr}" (tudoIgual (l.joinWithT r "k" .right "_right" false none 5).toRows
      (l.joinWithList r "k" .right "_right" false none))
    -- sem opções, é o `join`
    confere p s!"joinWith = join {nomeTipo t} {nl}x{nr}" (
      tudoIgual (l.joinWithT r "k" .inner "_right" false none 5).toRows (l.joinT r "k" .inner 5).toRows &&
      tudoIgual (l.joinWithT r ["k", "s"] .left "_right" false none 5).toRows (l.joinT r ["k", "s"] .left 5).toRows &&
      tudoIgual (l.joinWithT r "k" .full "_right" false none 5).toRows (l.fullJoinT r "k" 5).toRows)

/-- Join com no máximo um par por linha (`Api/JoinOne.lean`) contra a definição. À direita, as chaves `ini, ini + 1, …`;
à esquerda, também chaves sem par. Com `tarde`, a última chave da direita é repetida e só aparece à esquerda depois
da linha `tarde`: a busca tem de desistir no meio. -/
def testaJoinUm (p : IO.Ref Placar) (t : DType) (nl nr ini : Nat) (nulosL nulosR : Bool) (tarde : Option Nat) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let chaveL := fun (i : Fin nl) =>
      if nulosL && mistura i.val 5 3 == 0 then none
      else some (valor t (ini + match tarde with
        | none => mistura i.val (nr + 1) 11
        | some x => if i.val < x then mistura i.val (nr - 2) 11 else nr - 2))
    let chaveR := fun (i : Fin nr) =>
      if nulosR && i.val % 4 == 1 then none else some (valor t (ini + if tarde.isSome && i.val + 1 == nr then nr - 2 else i.val))
    let l : DataFrame (Esq t) := ⟨nl, .cons "k" (Column.ofFn nl chaveL h.1) (.cons "v" (coluna .int64 nl nl 1 false h.1)
      (.cons "s" (coluna .utf8 nl 9 2 true h.1) .nil)), h.1⟩
    let r : DataFrame [("i", .int32), ("k", t), ("w", .bool), ("f", .float64), ("g", .float32), ("d", .timestamp), ("v", .int64), ("s", .utf8), ("z", .utf8)] :=
      ⟨nr, .cons "i" (coluna .int32 nr 20 5 false h.2) (.cons "k" (Column.ofFn nr chaveR h.2) (.cons "w" (coluna .bool nr 2 7 true h.2)
        (.cons "f" (coluna .float64 nr 9 1 true h.2) (.cons "g" (coluna .float32 nr 9 2 false h.2) (.cons "d" (coluna .timestamp nr 9 3 true h.2)
        (.cons "v" (coluna .int64 nr 9 4 false h.2) (.cons "s" (coluna .utf8 nr 6 8 true h.2) (.cons "z" (coluna .utf8 nr 6 8 false h.2) .nil)))))))), h.2⟩
    let nome := s!"{nomeTipo t} {nl}x{nr} ini={ini} nulos={nulosL},{nulosR} tarde={tarde}"
    for how in [JoinHow.inner, .left] do
      let ref := l.joinList r "k" how
      for T in [1, 3, 16] do
        confere p s!"join um {if how == .inner then "inner" else "left"} T={T} {nome}" (tudoIgual (l.joinT r "k" how T).toRows ref)
      confere p s!"join um [k] {nome}" (tudoIgual (l.joinT r ["k"] how 5).toRows ref)
    -- a busca dá resultado quando deve, e desiste quando há dois pares. Com a direita maior que um quarto da esquerda, ela pode não tentar
    let J : JoinOn (Esq t) _ "k" := inferInstanceAs (JoinOn (Esq t) [("i", .int32), ("k", t), ("w", .bool), ("f", .float64), ("g", .float32), ("d", .timestamp), ("v", .int64), ("s", .utf8), ("z", .utf8)] "k")
    if t != .bool && ini ≥ 8 then
      for T in [1, 5] do
        let um := (J.one? l.cols r.cols h.1 h.2 T).isSome
        confere p s!"busca um T={T} {nome}" (
          let cabe := tarde.isNone || nl ≤ tarde.getD 0
          if tentaCadeia nl nr then um == cabe else !um || cabe)

/-! ## unique e value_counts -/

/-! ## unpivot -/

/-- `unpivot` contra a definição, com todos os tipos de coluna. -/
def testaUnpivot (p : IO.Ref Placar) (t : DType) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("k", t), ("s", .utf8), ("k2", t), ("k3", t)] := ⟨n, .cons "k" (coluna t n 50 11 nulos h)
      (.cons "s" (coluna .utf8 n 4 2 nulos h) (.cons "k2" (coluna t n 9 3 (!nulos) h) (.cons "k3" (coluna t n 9 4 nulos h) .nil))), h⟩
    confere p s!"unpivot {nomeTipo t} {n} nulos={nulos}" (tudoIgual (d.unpivot ["k3", "k"] (index := ["s", "k2"]) (_distinct := by show List.Nodup ["s", "k2", "variable", "value"]; decide)).toRows
      (d.unpivotList ["k3", "k"] ["s", "k2"] "variable" "value"))
    confere p s!"unpivot uma {nomeTipo t} {n} nulos={nulos}" (tudoIgual (d.unpivot ["k2"] (variableName := "longo demais para 8") (_distinct := by show List.Nodup ["longo demais para 8", "value"]; decide)).toRows
      (d.unpivotList ["k2"] [] "longo demais para 8" "value"))

/-- Três frames com repetições: a chave só, a chave com uma coluna de texto com nulos, e a chave no fim. -/
def testaUnique (p : IO.Ref Placar) (t : DType) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let k := coluna t n m 11 nulos h
    let s := coluna .utf8 n 3 2 true h
    let f := coluna .float64 n 2 9 nulos h
    let nome := s!"{nomeTipo t} {n} m={m} nulos={nulos}"
    let d1 : DataFrame [("k", t)] := ⟨n, .cons "k" k .nil, h⟩
    let d2 : DataFrame [("k", t), ("s", .utf8)] := ⟨n, .cons "k" k (.cons "s" s .nil), h⟩
    let d3 : DataFrame [("f", .float64), ("s", .utf8), ("k", t)] := ⟨n, .cons "f" f (.cons "s" s (.cons "k" k .nil)), h⟩
    let r1 := distinct d1.toRows
    let r2 := distinct d2.toRows
    let r3 := distinct d3.toRows
    for T in [1, 3, 16] do
      confere p s!"unique T={T} {nome}" (tudoIgual (d1.uniqueT T).toRows r1)
      confere p s!"unique k,s T={T} {nome}" (tudoIgual (d2.uniqueT T).toRows r2)
      confere p s!"unique f,s,k T={T} {nome}" (tudoIgual (d3.uniqueT T).toRows r3)
    -- as mesmas linhas com tarefas, mesmo em tabelas pequenas (a API usa uma tarefa só)
    confere p s!"1ª ocorrência T=1 e T=5 {nome}" (firstRows d3.cols h 1 == firstRows d3.cols h 5)
    confere p s!"contagem T=1 e T=16 {nome}" (tudoIgual (d1.countFrame "k" 1).toRows (d1.countFrame "k" 16).toRows)
    -- a definição da contagem é quadrática no tamanho do grupo
    if n ≤ 10000 then
      confere p s!"contagem {nome}" (tudoIgual (d1.countFrame "k" 1).toRows (d1.countRows "k"))
      confere p s!"valueCounts {nome}" (tudoIgual (d1.valueCounts "k").toRows (d1.valueCountsList "k"))
      confere p s!"valueCounts sort {nome}" (tudoIgual (d1.valueCounts "k" (sort := true)).toRows (d1.valueCountsList "k" (sort := true)))
    else
      -- contagem direta por valor distinto
      let cs := r1.map fun v => (v.1, some (Int64.ofNat (d1.toRows.countP fun r => r.1 == v.1)), ())
      confere p s!"contagem direta {nome}" (tudoIgual (σ := [("k", t), ("count", .int64)]) (d1.countFrame "k" 16).toRows cs)

/-- Os caminhos da 1ª ocorrência, um contra o outro e contra a definição: em série, uma tarefa por parte dos hashes, por blocos de
linhas (`Chain.locals`) e pela tabela de números (`Parts.firsts`), que tem de servir se as colunas são inteiras de faixa pequena. -/
def testaPrimeiras (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let nulo (i s : Nat) := nulos && mistura i 6 s == 0
    let a : Column .int64 n := Column.ofFn n (fun i => if nulo i 1 then none else some (Int64.minValue + Int64.ofNat (mistura i m 3))) h
    let b : Column .int32 n := Column.ofFn n (fun i => if nulo i 2 then none else some (Int32.ofNat (mistura i 4 9) - 2)) h
    let t : Column .timestamp n := Column.ofFn n (fun i => if nulo i 5 then none else some ⟨Int64.ofNat (mistura i 3 7)⟩) h
    let nome := s!"primeiras n={n} m={m} nulos={nulos}"
    let confereCols {κ : Schema} (rot : String) (cs : Cols κ n) (combina : Nat) : IO Unit := do
      let r := firstRows cs h 1
      if n ≤ 5000 then confere p s!"{nome} {rot} definição" (r == DataFrame.selIdx n (Chain.isFirst fun i j => cs.eqRow i j))
      let x := cs.mixCodes h 1 (Buf.ofFn n (fun _ => 0) h)
      let same (i j : Fin n) : Bool := x.get i == x.get j && cs.eqRow i j
      for T in [1, 2, 3, 16, 40] do
        confere p s!"{nome} {rot} T={T}" (firstRows cs h T == r && firstRowsD cs h T == r)
        if T ≤ 1024 then
          let c := Chain.locals (fun i => x.get i) same T
          confere p s!"{nome} {rot} blocos T={T}" (Chain.firstsOf (fun i => x.get i) same c.size (fun k => c[k]) == r)
        if hn : n < USize.size then confere p s!"{nome} {rot} partes T={T}" (Chain.firsts (fun i => x.get i) same hn T == r)
        match Parts.ofCols? cs h T with
        | some q => confere p s!"{nome} {rot} tabela T={T}" (q.1.firsts h T == r)
        | none => confere p s!"{nome} {rot} tabela T={T}: não serviu" (n < 16 * combina)
    confereCols "a" (.cons "a" a .nil) (m + 2)
    confereCols "a, b" (.cons "a" a (.cons "b" b .nil)) ((m + 2) * 6)
    confereCols "t, b, a" (.cons "t" t (.cons "b" b (.cons "a" a .nil))) ((m + 2) * 6 * 5)

/-! ## group_by com as agregações do kernel -/

abbrev Agr (t : DType) : Schema := [("k", t), ("i", .int64), ("j", .int32), ("f", .float64)]

def agr (t : DType) (n m v : Nat) (nulos : Bool) (h : n * 8 < USize.size) : DataFrame (Agr t) :=
  ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "i" (coluna .int64 n v 3 nulos h)
    (.cons "j" (coluna .int32 n v 4 (!nulos) h) (.cons "f" (coluna .float64 n v 5 true h) .nil))), h⟩

/-- Cada agregação sozinha e várias juntas, em ordens que reaproveitam a tabela de uma coluna. -/
def testaAgg (p : IO.Ref Placar) (t : DType) (n m v : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let g := (agr t n m v nulos h).groupBy ["k"]
    let i : Expr (Agr t) .int64 := col "i"
    let j : Expr (Agr t) .int32 := col "j"
    let f : Expr (Agr t) .float64 := col "f"
    let nome := s!"{nomeTipo t} {n} m={m} v={v} nulos={nulos}"
    let um {α ρ : Schema} [SAppend [("k", t)] α ρ] (rot : String) (as : Aggs (Agr t) α) : IO Unit := do
      -- a definição é quadrática no tamanho do grupo; acima disso, o caminho por hash, em série
      let ref := if n ≤ 10000 then g.aggRows as else (g.aggHash as).1.toRows
      for T in [1, 3, 16] do
        confere p s!"agg {rot} T={T} {nome}" (tudoIgual (g.agg as T).toRows ref)
    -- o frame todo, contra a definição
    let todo {α : Schema} (rot : String) (as : Aggs (Agr t) α) : IO Unit := do
      let d := g.df
      let ref := [as.eval d.toRows.zipIdx]
      for T in [1, 3, 16] do
        confere p s!"agg todo {rot} T={T} {nome}" (tudoIgual (d.agg as T).toRows ref)
    todo "somas" (.cons "a" i.sum (.cons "b" j.sum (.cons "c" f.sum (.cons "d" (i + i).sum (.cons "e" len .nil)))))
    todo "médias" (.cons "a" f.mean (.cons "b" i.mean (.cons "c" j.mean (.cons "d" f.std .nil))))
    todo "min e max" (.cons "a" i.min (.cons "b" i.max (.cons "c" j.min (.cons "d" j.max (.cons "e" f.min (.cons "g" f.max
      (.cons "h" (i ==. 0).min (.cons "l" (i ==. 0).max .nil))))))))
    todo "contagens" (.cons "a" f.count (.cons "b" f.nullCount (.cons "c" f.sum (.cons "d" i.count (.cons "e" j.nullCount
      (.cons "g" (col "k" : Expr (Agr t) t).count (.cons "h" f.min (.cons "l" f.mean .nil))))))))
    todo "primeiro e último" (.cons "a" f.first (.cons "b" i.last .nil))
    todo "vazio" .nil
    um "sum i" (.cons "a" i.sum .nil)
    um "sum j" (.cons "a" j.sum .nil)
    um "sum f" (.cons "a" f.sum .nil)
    um "sum de expressão" (.cons "a" (i + i).sum (.cons "b" (j * j).sum .nil))
    um "min i" (.cons "a" i.min .nil)
    um "max i" (.cons "a" i.max .nil)
    um "min j" (.cons "a" j.min .nil)
    um "max j" (.cons "a" j.max .nil)
    um "min f" (.cons "a" f.min .nil)
    um "max f" (.cons "a" f.max .nil)
    um "min, max de bool" (.cons "a" (i ==. 0).min (.cons "b" (i ==. 0).max .nil))
    um "min antes de count" (.cons "a" f.min (.cons "b" f.count (.cons "c" f.max (.cons "d" f.sum (.cons "e" f.min .nil)))))
    um "max, count, sum, min" (.cons "a" i.max (.cons "b" i.count (.cons "c" i.sum (.cons "d" i.min (.cons "e" i.nullCount .nil)))))
    um "count, sum, nulos" (.cons "a" i.count (.cons "b" i.sum (.cons "c" i.nullCount (.cons "d" j.sum
      (.cons "e" j.count (.cons "g" f.count (.cons "h" f.sum (.cons "l" len .nil))))))))

    um "first e last" (.cons "a" i.first (.cons "b" f.last (.cons "c" j.last (.cons "d" (col "k" : Expr (Agr t) t).first .nil))))
    um "nUnique" (.cons "a" i.nUnique (.cons "b" j.nUnique (.cons "c" f.nUnique (.cons "d" (i ==. 0).nUnique .nil))))
    um "mean de inteiros" (.cons "a" i.mean (.cons "b" j.mean .nil))
    um "std" (.cons "a" f.std (.cons "b" i.std (.cons "c" j.std (.cons "d" (f + f).std .nil))))
    um "todas" (.cons "a" f.sum (.cons "b" f.std (.cons "c" i.first (.cons "d" len (.cons "e" j.nUnique (.cons "g" f.mean (.cons "h" i.last .nil)))))))
    todo "distintos" (.cons "a" i.nUnique (.cons "b" f.nUnique (.cons "c" j.last (.cons "d" j.first .nil))))
    -- a definição é quadrática no número de distintos
    if m ≤ 1000 then todo "distintos da chave" (.cons "a" (col "k" : Expr (Agr t) t).nUnique .nil)
    um "median e quantile" (.cons "a" f.median (.cons "b" i.median (.cons "c" (j.quantile 0.9) (.cons "d" (f.quantile 0.3 .linear)
      (.cons "e" f.sum (.cons "g" (f.quantile 0.25 .midpoint) .nil))))))
    -- nenhuma destas pode cair nas listas
    let pg {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} (o : Option (PerGroup f)) := o.isSome
    confere p "agg com cálculo por grupo" (pg i.mean.group && pg j.mean.group && pg f.std.group && pg i.std.group && pg j.std.group &&
      pg f.first.group && pg f.last.group && pg f.nUnique.group)

/-- Quantis do polars 2.2.0, em bits, dos valores de `valorQ`: para 2, 7 e 41 linhas, os seis métodos com
`q` em 0; 0,1; 0,3; 0,5; 0,9 e 1, e depois a mediana. -/
def quantisPolars : Array UInt64 := #[
  0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0x400E000000000000, 0x400E000000000000, 0x400E000000000000,
  0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0x400E000000000000,
  0xBFF6000000000000, 0x400E000000000000, 0x400E000000000000, 0x400E000000000000, 0x400E000000000000, 0x400E000000000000,
  0xBFF6000000000000, 0x3FF3000000000000, 0x3FF3000000000000, 0x3FF3000000000000, 0x3FF3000000000000, 0x400E000000000000,
  0xBFF6000000000000, 0xBFEB999999999999, 0x3FC4CCCCCCCCCCC8, 0x3FF3000000000000, 0x4009E66666666666, 0x400E000000000000,
  0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0x400E000000000000, 0x400E000000000000,
  0x3FF3000000000000, 0xBFF6000000000000, 0xBFF0000000000000, 0x400E000000000000, 0x4010800000000000, 0x4021C00000000000,
  0x4021C00000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0xBFF0000000000000, 0x400E000000000000, 0x401A000000000000,
  0x4021C00000000000, 0xBFF6000000000000, 0xBFF0000000000000, 0x400E000000000000, 0x4010800000000000, 0x4021C00000000000,
  0x4021C00000000000, 0xBFF6000000000000, 0xBFF3000000000000, 0x3FF6000000000000, 0x400F800000000000, 0x401EC00000000000,
  0x4021C00000000000, 0xBFF6000000000000, 0xBFF3000000000000, 0x3FF6000000000000, 0x400F800000000000, 0x401EC00000000000,
  0x4021C00000000000, 0xBFF6000000000000, 0xBFF6000000000000, 0xBFF0000000000000, 0x400E000000000000, 0x4021C00000000000,
  0x4021C00000000000, 0x400F800000000000, 0xC008000000000000, 0xBFFE000000000000, 0x3FC0000000000000, 0x4012000000000000,
  0x4022400000000000, 0x7FF8000000000000, 0xC008000000000000, 0xBFFE000000000000, 0xBFD0000000000000, 0x4012000000000000,
  0x4021C00000000000, 0x7FF8000000000000, 0xC008000000000000, 0xBFF8000000000000, 0x3FC0000000000000, 0x4012000000000000,
  0x4022400000000000, 0x7FF8000000000000, 0xC008000000000000, 0xBFFB000000000000, 0xBFB0000000000000, 0x4012000000000000,
  0x4022000000000000, 0x7FF8000000000000, 0xC008000000000000, 0xBFFCCCCCCCCCCCCC, 0xBF999999999999C0, 0x4012000000000000,
  0x4022266666666666, 0x7FF8000000000000, 0xC008000000000000, 0xBFFE000000000000, 0xBFD0000000000000, 0x4012000000000000,
  0x4022400000000000, 0x7FF8000000000000, 0x4012000000000000]

def valorQ (i : Nat) : Option Float :=
  if i % 5 == 3 then none else if i % 11 == 7 then some (0.0 / 0.0) else some (((i * 7919 + 13) % 101).toFloat / 8 - 3)

def metodos : List QuantileMethod := [.nearest, .lower, .higher, .midpoint, .linear, .equiprobable]

def testaQuantis (p : IO.Ref Placar) : IO Unit := do
  let mut e := 0
  for n in [2, 7, 41] do
    if h : n * 8 < USize.size then
      let d : DataFrame [("k", .bool), ("x", .float64)] :=
        ⟨n, .cons "k" (Column.ofFnDense n (fun _ => true) h) (.cons "x" (Column.ofFn n (fun i => valorQ i.val) h) .nil), h⟩
      let x : Expr [("k", .bool), ("x", .float64)] .float64 := col "x"
      let qs := metodos.flatMap fun m => [0, 0.1, 0.3, 0.5, 0.9, 1].map fun q => (s!"{repr m} {q}", x.quantile q m)
      for (nome, a) in qs ++ [("median", x.median)] do
        let esperado := [some quantisPolars[e]!]
        let t1 := (d.agg (.cons "x" a .nil)).toRows.map fun r => r.1.map (·.toBits)
        let t2 := ((d.groupBy ["k"]).agg (.cons "x" a .nil)).toRows.map fun r => r.2.1.map (·.toBits)
        confere p s!"quantil do polars, {n} linhas, {nome}" (t1 == esperado && t2 == esperado)
        e := e + 1
      for q in [-0.1, 1.1, 0.0 / 0.0] do
        confere p s!"quantil {q} é nulo" ((d.agg (.cons "x" (x.quantile q) .nil)).toRows.all (·.1.isNone))

/-- Todos os métodos contra a definição, em colunas grandes, repetidas, ordenadas e constantes. -/
def testaQuantisGrandes (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size ∧ n < 2 ^ 31 then
    let h31 := h.2
    have h := h.1
    for (forma, f) in ([("misturada", fun i => mistura i m 3), ("crescente", id), ("decrescente", (n - ·)), ("constante", fun _ => 7)] :
        List (String × (Nat → Nat))) do
      let v (i : Nat) : Option Float := if nulos && mistura i 7 5 == 0 then none else if nulos && mistura i 90 6 == 0 then some (0.0 / 0.0)
        else some ((f i).toFloat / 3 - 10)
      let d : DataFrame [("k", .int64), ("x", .float64)] :=
        ⟨n, .cons "k" (coluna .int64 n 5 11 false h) (.cons "x" (Column.ofFn n (fun i => v i.val) h) .nil), h⟩
      let x : Expr [("k", .int64), ("x", .float64)] .float64 := col "x"
      for mt in metodos do
        let a := x.quantile 0.37 mt
        let as : Aggs _ [("a", .float64), ("b", .float64)] := .cons "a" a (.cons "b" x.median .nil)
        let ref := DataFrame.ofRows _ [as.eval d.toRows.zipIdx]
        for T in [1, 16] do
          confere p s!"quantil {n} {forma} {repr mt} T={T}" (tudoIgual (d.agg as T).toRows ref.toRows)
          confere p s!"quantil por grupo {n} {forma} {repr mt} T={T}"
            (tudoIgual ((d.groupBy ["k"]).agg as T).toRows ((d.groupBy ["k"]).aggHash as).1.toRows)
      match x.median.group with
      | some g => confere p s!"quantil {n} {forma}: conferência" (g.whole (x.evalCol d) h h31 4).isSome
      | none => confere p "median sem cálculo por grupo" false

/-- A numeração direta de uma chave inteira: os números saem na ordem da primeira linha, e o caminho tem de servir quando a faixa é pequena. -/
def testaDireta (p : IO.Ref Placar) : IO Unit := do
  let um (t : DType) (rot : String) (n : Nat) (v : Nat → Option t.Val) (serve : Bool) : IO Unit := do
    if h : n * 8 < USize.size then
      let c : Column t n := Column.ofFn n (fun i => v i.val) h
      let mut vistos : List (Option (UInt64 ⊕ String)) := []
      let mut ref : Array Nat := #[]
      for i in List.finRange n do
        let k := (c.get i).map t.enc
        match vistos.findIdx? (· == k) with
        | some j => ref := ref.push j
        | none => ref := ref.push vistos.length; vistos := vistos ++ [k]
      for T in [1, 3, 16, 40] do
        confere p s!"numeração direta {nomeTipo t} {rot} n={n} T={T}" <| match Parts.ofCol? c h T with
          | none => !serve
          | some r => serve && (n == 0 || r.1.ng == vistos.length) && (List.finRange n).all fun i => r.1.g i == ref[i.val]!
  for n in [0, 15, 16, 400, 5000, 70000] do
    let nulo (i : Nat) := mistura i 5 2 == 0
    for m in [1, 2, 24, 300] do
      let serve := 16 * (m + 1) ≤ n
      if serve || n < 16 then
        for (rot, base) in [("do zero", (0 : Int64)), ("negativas", -150), ("menor", Int64.minValue), ("maior", Int64.maxValue - 299)] do
          let x (i : Nat) : Int64 := base + Int64.ofNat (if i < m then m - 1 - i else mistura i m 9)
          um .int64 s!"{rot} m={m}" n (fun i => some (x i)) serve
          um .int64 s!"{rot} m={m} com nulos" n (fun i => if nulo i then none else some (x i)) serve
          um .timestamp s!"{rot} m={m}" n (fun i => some ⟨x i⟩) serve
        if serve then
          um .int32 s!"m={m}" n (fun i => if nulo i then none else some (Int32.ofNat (mistura i m 9) - 7)) serve
    if 400 ≤ n then
      um .bool "com nulos" n (fun i => if nulo i then none else some (mistura i 2 4 == 0)) true
      um .int64 "tudo nulo" n (fun _ => none) true
      um .int64 "faixa enorme" n (fun i => some (if i == 3 then Int64.maxValue else Int64.minValue)) false
      um .int64 "dois distantes" n (fun i => some (Int64.ofNat (mistura i 2 4 * n))) false

/-- Quantis por blocos de linhas e pelo caminho de muitas partições, contra a definição. As conferências têm de passar. -/
def testaQuantisPartes (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size ∧ n < 2 ^ 31 then
    -- um grupo com quase todas as linhas, e os outros pequenos
    let g (i : Nat) : Nat := if mistura i 4 1 == 0 then mistura i m 8 else 0
    let k : Column .int64 n := Column.ofFnDense n (fun i => Int64.ofNat (g i.val)) h.1
    let d : Column .float64 n := Column.ofFn n (fun i => if nulos && (mistura i.val 4 5 == 0 || g i.val == 2) then none else some (valor .float64 (mistura i.val 60 3))) h.1
    match partsOfCol k h.1 4 with
    | none => confere p "partes dos quantis" false
    | some ⟨q, _⟩ =>
      let mut vs : Array (Array Float) := Array.replicate q.ng #[]
      for i in List.finRange n do
        if let some x := d.get i then vs := vs.modify (q.g i) (·.push x)
      for (qt, mt) in [(0.5, QuantileMethod.linear), (0.9, .nearest), (0, .lower), (1, .higher), (0.37, .midpoint)] do
        let ref := vs.map fun ys => Quant.quantL qt mt ys.toList
        for T in [1, 3, 16, 40] do
          confere p s!"quantil em partes n={n} m={m} nulos={nulos} {qt} {repr mt} T={T}" <| match q.quantCol qt mt d h.1 h.2 T with
            | none => false
            | some r => (List.finRange q.ng).all fun x => (r.1.get x).map Float.toBits == ref[x.val]!.map Float.toBits

/-- `first`, `last` e `nUnique` de valores de qualquer tipo, por uma e por duas chaves, contra a definição. -/
def testaPorGrupo (p : IO.Ref Placar) (t : DType) (n m v : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("g", .int64), ("s", .utf8), ("v", t), ("f", .float64)] :=
      ⟨n, .cons "g" (coluna .int64 n m 11 nulos h) (.cons "s" (coluna .utf8 n 3 2 nulos h) (.cons "v" (coluna t n v 5 nulos h)
        (.cons "f" (coluna .float64 n v 6 nulos h) .nil))), h⟩
    let x : Expr [("g", .int64), ("s", .utf8), ("v", t), ("f", .float64)] t := col "v"
    let f : Expr [("g", .int64), ("s", .utf8), ("v", t), ("f", .float64)] .float64 := col "f"
    let as := Aggs.cons "a" x.first (.cons "b" x.last (.cons "c" x.nUnique (.cons "d" f.std (.cons "e" f.sum .nil))))
    let nome := s!"por grupo {nomeTipo t} {n} m={m} v={v} nulos={nulos}"
    let ref1 := (d.groupBy ["g"]).aggHash as
    let ref2 := (d.groupBy ["g", "s"]).aggHash as
    let ref3 := (d.groupBy ["s"]).aggHash as
    if n ≤ 10000 then confere p s!"{nome} hash" (tudoIgual ref1.1.toRows ((d.groupBy ["g"]).aggRows as))
    for T in [1, 3, 16] do
      confere p s!"{nome} g T={T}" (tudoIgual ((d.groupBy ["g"]).agg as T).toRows ref1.1.toRows)
      confere p s!"{nome} g,s T={T}" (tudoIgual ((d.groupBy ["g", "s"]).agg as T).toRows ref2.1.toRows)
      confere p s!"{nome} s T={T}" (tudoIgual ((d.groupBy ["s"]).agg as T).toRows ref3.1.toRows)
    if 512 ≤ n then
      confere p s!"{nome}: caminho rápido" ((d.groupBy ["g", "s"]).aggCoded as 4).isSome

/-- `uniqCol` contra a definição, na 1ª linha de cada grupo: grupos de uma linha, pequenos, maiores que `Chain.uniqMax` (que usam o conjunto) e
um só; e o caminho que a API escolhe. -/
def testaDistintosPorGrupo (p : IO.Ref Placar) (k t : DType) (n m v : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let c := coluna k n m 11 nulos h
    let x := coluna t n v 5 nulos h
    let nome := s!"distintos por grupo {nomeTipo k} {nomeTipo t} {n} m={m} v={v} nulos={nulos}"
    let linhas := List.finRange n
    -- só as linhas que são a primeira da sua chave, com a definição
    let ref := linhas.filterMap fun i =>
      if linhas.any fun r => r.val < i.val && c.get r == c.get i then none
      else some (i, Int64.ofNat (distinct ((linhas.filter fun r => c.get r == c.get i).map x.get)).length)
    for T in [1, 3, 16] do
      let r := uniqCol c x h T
      confere p s!"{nome} T={T}" (ref.all fun (i, u) => r.get i == some u)
    let d : DataFrame [("g", k), ("v", t)] := ⟨n, .cons "g" c (.cons "v" x .nil), h⟩
    let as := Aggs.cons "u" (col "v" : Expr [("g", k), ("v", t)] t).nUnique .nil
    for T in [1, 4] do
      confere p s!"{nome} agg T={T}" (tudoIgual ((d.groupBy ["g"]).agg as T).toRows ((d.groupBy ["g"]).aggRows as))

/-! ## Janelas -/

abbrev Jan (t : DType) : Schema := [("k", t), ("s", .utf8), ("i", .int64), ("j", .int32), ("f", .float64), ("b", .bool)]

/-- As tabelas feitas com os grupos já numerados (`PartBase.tabOf`) contra as do kernel, palavra por palavra, e a recusa de uma numeração que não
segue a ordem dos grupos. -/
def testaNumerados (p : IO.Ref Placar) (k : DType) (n m v : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    if hn : KernelFits n then
      let c := coluna k n m 5 nulos h
      let nome := s!"numerados {nomeTipo k} {n} linhas m={m} v={v} nulos={nulos}"
      for T in [1, 3, 16] do
        match partsOfCol c h T with
        | none => confere p s!"{nome} T={T}: sem partição" (n == 0)
        | some ⟨q, hq⟩ =>
          match PartBase.of c q hq h T with
          | none => confere p s!"{nome} T={T}: recusou a numeração na ordem" false
          | some B =>
            let um := fun {t : DType} (rot : String) (kd : KernIn t) => do
              let x := coluna t n v 11 nulos h
              match tabOf c kd x 1, B.tabOf hn kd x h T with
              | some a, some b =>
                confere p s!"{nome} {rot} T={T}" (a.ng == b.ng && (List.range a.ng).all fun j => [1, 2, 3, 4].all fun f => a.raw j f == b.raw j f)
              | a, b => confere p s!"{nome} {rot} T={T}: {a.isSome} {b.isSome}" false
            um "sumF" .sumF
            um "sum64" .sum64
            um "sum32" .sum32
            um "sumN int8" (.sumN (t := .int8) rfl)
            um "sumN int16" (.sumN (t := .int16) rfl)
            um "sumN uint8" (.sumN (t := .uint8) rfl)
            um "sumN uint16" (.sumN (t := .uint16) rfl)
            um "sumN uint32" (.sumN (t := .uint32) rfl)
            um "sumN uint64" (.sumN (t := .uint64) rfl)
            for mx in [false, true] do
              um s!"ext bool {mx}" (.ext (t := .bool) mx rfl)
              um s!"ext int32 {mx}" (.ext (t := .int32) mx rfl)
              um s!"ext int8 {mx}" (.ext (t := .int8) mx rfl)
              um s!"ext int16 {mx}" (.ext (t := .int16) mx rfl)
              um s!"ext uint8 {mx}" (.ext (t := .uint8) mx rfl)
              um s!"ext uint16 {mx}" (.ext (t := .uint16) mx rfl)
              um s!"ext uint32 {mx}" (.ext (t := .uint32) mx rfl)
              um s!"ext uint64 {mx}" (.ext (t := .uint64) mx rfl)
              um s!"ext int64 {mx}" (.ext (t := .int64) mx rfl)
              um s!"extF {mx}" (.extF mx)
            um "valid" (.valid (t := .utf8))
            let u := (B.lastTab hn h T).1
            let ult := (lastTab c hn 1).map fun a => a.1.ng == u.ng && (List.range a.1.ng).all fun j => a.1.raw j 3 == u.raw j 3
            confere p s!"{nome} última T={T}" (ult == some true)
          -- os mesmos grupos, numerados de trás para a frente
          if 1 < q.ng && n ≤ 500 then
            let gid : Buf UInt32 n := Buf.ofFn n (fun i => UInt32.ofNat (q.ng - 1 - q.g i)) (by show n * 4 < _; omega)
            match Parts.ofGid gid T with
            | none => confere p s!"{nome} T={T}: números trocados" false
            | some r =>
              if hr : ∀ i j, (r.g i == r.g j) = (c.get i == c.get j) then
                confere p s!"{nome} T={T}: aceitou a ordem trocada" (PartBase.of c r hr h T).isNone
              else confere p s!"{nome} T={T}: números trocados" false

/-- A janela em buffers contra a das listas, e o kernel não pode recusar. -/
def testaJanela (p : IO.Ref Placar) {σ : Schema} {u : DType} (nome : String) (df : DataFrame σ) (w : WinExpr σ u) : IO Unit := do
  let ref := w.evalArr df
  let igual (c : Column u df.nrows) : Bool :=
    ref.size == df.nrows && (List.finRange df.nrows).all fun i => (c.get i).map (bits u) == (ref[i.val]?.join).map (bits u)
  for T in [1, 4] do
    match w.fast df T with
    | some c => confere p s!"{nome} T={T}" (igual c)
    | none => confere p s!"{nome} T={T}: sem caminho rápido" (df.nrows == 0)
    confere p s!"{nome} T={T}, coluna" (igual (w.evalColT df T))

/-- `cum_max`, `cum_min` e `fill` sem partição, em blocos: nulos espalhados, no começo, num bloco inteiro, no fim, em tudo e em nada. -/
def testaPassadas (p : IO.Ref Placar) (t : DType) [OrdT t] [CumPickT t] : IO Unit := do
  for n in [0, 1, 70, 65536, 65537, 210000] do
    if h : n * 8 < USize.size then
      let nulos : List (String × (Nat → Bool)) := [("espalhados", fun i => mistura i 5 3 == 0), ("no começo", fun i => i < 70000),
        ("num bloco", fun i => 65530 ≤ i && i < 131080), ("no fim", fun i => i ≥ 9), ("em tudo", fun _ => true), ("em nada", fun _ => false)]
      for (rot, nulo) in nulos do
        let d : DataFrame [("k", t)] := ⟨n, .cons "k" (Column.ofFn n (fun i => if nulo i.val then none else some (valor t (mistura i.val 90 7))) h) .nil, h⟩
        let k : Expr [("k", t)] t := col "k"
        for (nm, w) in [("cumMax", k.cumMax), ("cumMin", k.cumMin), ("cumMax reverse", k.cumMax true), ("cumMin reverse", k.cumMin true),
            ("forwardFill", k.forwardFill), ("backwardFill", k.backwardFill)] do
          let ref := w.evalArr d
          for T in [1, 3, 16] do
            let c := w.evalColT d T
            confere p s!"{nm} {nomeTipo t} n={n} nulos {rot} T={T}" ((List.finRange d.nrows).all fun i => (c.get i).map (bits t) == ((ref[i.val]?).join).map (bits t))
      let d : DataFrame [("k", t)] := ⟨n, .cons "k" (coluna t n 90 7 false h) .nil, h⟩
      let w := (col "k" : Expr [("k", t)] t).cumMax
      let ref := w.evalArr d
      for T in [1, 16] do
        let c := w.evalColT d T
        confere p s!"cumMax {nomeTipo t} n={n} sem validade T={T}" ((List.finRange d.nrows).all fun i => (c.get i).map (bits t) == ((ref[i.val]?).join).map (bits t))

/-- A passada em blocos com palpites errados: a conferência pega, e o resultado é o da passada em série. -/
def testaPalpites (p : IO.Ref Placar) : IO Unit := do
  for n in [1, 65536, 65537, 200000] do
    if h : n * 8 < USize.size then
      let v (i : Fin n) : UInt64 := (mistura i.val 1000 3).toUInt64
      let step (s : UInt64) (i : Fin n) : UInt64 := s * 3 + v i
      let h4 : n * Word.width UInt64 < USize.size := h
      let certo := Buf.scanT step (fun s i => s ^^^ v i) 5 (fun _ => 0) (fun s _ => s) h4 1
      let mut s : UInt64 := 5
      let mut ok := true
      for i in List.finRange n do
        s := step s i
        ok := ok && certo.get i == s ^^^ v i
      confere p s!"passada em série n={n}" ok
      for (rot, r, j) in [("zero", (fun _ => 0 : Fin (nBlocks n) → UInt64), (fun _ r => r : UInt64 → UInt64 → UInt64)),
          ("o começo", fun _ => 0, fun s _ => s), ("só o primeiro certo", fun b => if b.val == 0 then foldR step 0 blockSize 5 else 1, fun _ r => r),
          ("todos certos", fun b => foldR step 0 ((b.val + 1) * blockSize) 5, fun _ r => r),
          ("o último errado", fun b => if b.val + 1 == nBlocks n then 1 else foldR step 0 ((b.val + 1) * blockSize) 5, fun _ r => r)] do
        for T in [2, 16] do
          let b := Buf.scanT step (fun s i => s ^^^ v i) 5 r j h4 T
          confere p s!"palpite {rot} n={n} T={T}" ((List.finRange n).all fun i => b.get i == certo.get i)

/-- `min` e `max` de uma coluna de cada tipo, por grupo, no frame todo e como janela, contra a definição.
`sujo` põe bytes fora de UTF-8 nos textos: ali vale a ordem do texto decodificado. -/
def testaMinMax (p : IO.Ref Placar) (t : DType) [OrdT t] (n m v : Nat) (nulos : Bool) (sujo : Bool := false) : IO Unit := do
  if h : n * 8 < USize.size then
    let c : Column t n := coluna t n v 5 nulos h
    let c : Column t n := match t, c with
      | .utf8, c => if sujo then
          let sb : TextBuf n := buffers c.data h
          let bytes := (List.range sb.data.size).foldl (fun (b : ByteArray) i => if i % 5 == 0 then b.set! i 0xF0 else b) sb.data
          ⟨(.plain ⟨sb.offsets, bytes, .unknown⟩ : StrBuf n), c.valid⟩
        else c
      | _, c => c
    let d : DataFrame [("g", .int64), ("v", t)] := ⟨n, .cons "g" (coluna .int64 n m 11 false h) (.cons "v" c .nil), h⟩
    let x : Expr [("g", .int64), ("v", t)] t := col "v"
    let nome := s!"{nomeTipo t} n={n} m={m} v={v} nulos={nulos} sujo={sujo}"
    let g := d.groupBy ["g"]
    let as : Aggs [("g", .int64), ("v", t)] [("a", t), ("b", t), ("c", .int64)] := .cons "a" x.min (.cons "b" x.max (.cons "c" x.count .nil))
    -- a definição é quadrática no tamanho do grupo; acima disso, o caminho por hash, em série
    let ref := if n ≤ 5000 then g.aggRows as else (g.aggHash as).1.toRows
    let todo := [as.eval d.toRows.zipIdx]
    for T in [1, 3, 16] do
      confere p s!"min e max por grupo T={T} {nome}" (tudoIgual (g.agg as T).toRows ref)
      confere p s!"min e max do frame T={T} {nome}" (tudoIgual (d.agg as T).toRows todo)
    confere p s!"min e max fora das listas {nomeTipo t}" (x.min.group.isSome && x.max.group.isSome)
    if n ≤ 5000 then
      testaJanela p s!"min de {nome}" d (x.min.over ["g"])
      testaJanela p s!"max de {nome}" d (x.max.over ["g"])

/-- `min` e `max` de texto no frame todo, onde a chave dos 8 primeiros bytes não basta: prefixos iguais, textos que são começo de outro,
bytes zero, textos vazios e acentos. Com `corte`, linhas que cortam um caractere ao meio e linhas com o fim antes do começo. -/
def testaMinMaxTexto (p : IO.Ref Placar) (n passo : Nat) (nulos corte : Bool) : IO Unit := do
  let ts : Array String := #["prefixo igual b", "prefixo igual", "prefixo igual c", "prefixo", "prefixo ", "a", "a\x00", "a\x00\x00\x00\x00\x00\x00\x00", "ação",
    "açãozinha ok", "açã", "zzzzzzzz", "zzzzzzzz\x00", "zzzzzzzzé", "é", "b", "B", "12345678", "123456789"]
  if h : n * 8 < USize.size then
    for vazio in [false, true] do
      let c : Column .utf8 n := .ofFn n (fun i => if nulos && i.val % 7 == 3 then none else
        if vazio && i.val % 11 == 5 then some "" else some (ts.getD ((i.val * passo + i.val / 19) % ts.size) "")) h
      let c : Column .utf8 n := if corte then
          let sb : TextBuf n := buffers c.data h
          ⟨(.plain ⟨Buf.ofFn (n + 1) (fun i => sb.offsets.get i + (if i.val % 1000 == 17 then 1 else if i.val % 1000 == 400 then 60 else 0)) (TextBuf.offs_small n h),
            sb.data, .unknown⟩ : StrBuf n), c.valid⟩
        else c
      let d : DataFrame [("v", .utf8)] := ⟨n, .cons "v" c .nil, h⟩
      let x : Expr [("v", .utf8)] .utf8 := col "v"
      let as : Aggs [("v", .utf8)] [("a", .utf8), ("b", .utf8)] := .cons "a" x.min (.cons "b" x.max .nil)
      let todo := [as.eval d.toRows.zipIdx]
      for T in [1, 3, 16] do
        confere p s!"min e max de texto T={T} n={n} passo={passo} nulos={nulos} corte={corte} vazio={vazio}" (tudoIgual (d.agg as T).toRows todo)
      if h2 : n < 2 ^ 31 ∧ 8 ≤ (buffers c.data h).data.size ∧ (buffers c.data h).data.size < 2 ^ 32 then
        if n > 65536 then
          let a := TextBest.go (buffers c.data h) (fun _ _ => true) true (fun x y => TextBest.piorDe true x y)
            (USize.ofNat (buffers c.data h).data.size) (toNat_ofNat_lt (by have := USize.le_size; omega))
            (by rw [toNat_ofNat_lt (by have := USize.le_size; omega)]; exact h2.2.1) (KeyMax.fim n 0) (by rw [KeyMax.fim_toNat h2.1]; omega) 0 0 0 0
          confere p s!"laço das chaves n={n} corte={corte}" ((a == TextBest.desiste) == corte)

/-- A chave inteira de `float32` contra as comparações de `Float32`, em volta dos limites de cada classe, nos dois sinais. -/
def testaChave32 (p : IO.Ref Placar) : IO Unit := do
  let meio : List UInt32 := [0, 1, 2, 0x007FFFFF, 0x00800000, 0x00800001, 0x3F7FFFFF, 0x3F800000, 0x3F800001, 0x7F7FFFFF, 0x7F800000,
    0x7F800001, 0x7FC00000, 0x7FFFFFFF]
  let bits := meio ++ meio.map (· + 0x80000000)
  let mut ok := true
  for a in bits do
    for b in bits do
      let x := Float32.ofBits a
      let y := Float32.ofBits b
      let menor := if x.isNaN then false else if y.isNaN then true else decide (x < y)
      let maior := if y.isNaN then false else if x.isNaN then true else decide (x < y)
      ok := ok && decide (Float32Key.okey 0xFFFFFFFF a < Float32Key.okey 0xFFFFFFFF b) == menor
        && decide (Float32Key.okey 0 a < Float32Key.okey 0 b) == maior
  confere p "chave inteira de float32" ok

/-- `rank` contra a versão em listas, e o caminho ordenado só pode recusar a tabela vazia. -/
def testaRank (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let df : DataFrame (Jan t) := ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "s" (coluna .utf8 n 9 2 nulos h)
      (.cons "i" (coluna .int64 n 50 1 nulos h) (.cons "j" (coluna .int32 n 50 4 nulos h)
      (.cons "f" (coluna .float64 n 40 5 nulos h) (.cons "b" (coluna .bool n 2 7 nulos h) .nil))))), h⟩
    let k : Expr (Jan t) t := col "k"
    let um {u : DType} (nm : String) (w : WinExpr (Jan t) u) : IO Unit := do
      let nome := s!"rank {nm} {nomeTipo t} n={n} m={m} nulos={nulos}"
      testaJanela p nome df w
      testaJanela p s!"{nome} over b" df (w.over ["b"])
      testaJanela p s!"{nome} over j,s" df (w.over ["j", "s"])
    let c : Column t n := coluna t n m 11 nulos h
    for d in [false, true] do
      for (nm, me) in [("min", RankMethod.min), ("max", .max), ("dense", .dense), ("ordinal", .ordinal)] do
        um s!"{nm} desc={d}" (k.rank me (descending := d))
      um s!"average desc={d}" (k.rankAverage (descending := d))
      match partsOf (df.selectCols ["b", "j"]).cols df.small 1 with
      | none => confere p s!"rank {nomeTipo t} n={n}: sem partições" (n == 0)
      | some pt =>
        let direto := n > 0
        for T in [1, 4] do
          confere p s!"rank {nomeTipo t} n={n} T={T}: caminho ordenado"
            ((RankKern.run .dense d c pt h T).isSome == direto && (RankKern.runAvg d c pt h T).isSome == direto)

/-- `rank` com `over` em muitas linhas, que é calculado em pedaços (`WinKern.split`), contra a versão em listas.
`g` dá a partição da linha `i`; `pedacos` diz se o plano deve aceitar a divisão, com 1 tarefa e com mais de uma. -/
def testaRankPedacos (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (nulos : Bool) (rot : String) (g : Nat → Int64) (pedacos : Bool × Bool) :
    IO Unit := do
  if h : n * 8 < USize.size then
    let df : DataFrame [("k", t), ("g", .int64)] := ⟨n, .cons "k" (coluna t n m 11 nulos h)
      (.cons "g" (Column.ofFn (t := .int64) n (fun i => if nulos && i.val % 97 == 5 then none else some (g i.val)) h) .nil), h⟩
    let k : Expr [("k", t), ("g", .int64)] t := col "k"
    let nome := s!"rank em pedaços {nomeTipo t} n={n} m={m} {rot} nulos={nulos}"
    for (nm, me) in [("min", RankMethod.min), ("max", .max), ("dense", .dense), ("ordinal", .ordinal)] do
      testaJanela p s!"{nome} {nm}" df ((k.rank me).over ["g"])
    testaJanela p s!"{nome} min desc" df ((k.rank .min (descending := true)).over ["g"])
    testaJanela p s!"{nome} average" df (k.rankAverage.over ["g"])
    if let some pt := partsOf (df.selectCols ["g"]).cols df.small 4 then
      confere p s!"{nome}: plano" ((Split.plan pt 1).isSome == pedacos.1 && (Split.plan pt 4).isSome == pedacos.2 && (Split.plan pt 16).isSome == pedacos.2)

def testaJanelas (p : IO.Ref Placar) (t : DType) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let df : DataFrame (Jan t) := ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "s" (coluna .utf8 n 9 2 nulos h)
      (.cons "i" (coluna .int64 n 50 1 nulos h) (.cons "j" (coluna .int32 n 50 4 nulos h)
      (.cons "f" (coluna .float64 n 40 5 nulos h) (.cons "b" (coluna .bool n 2 7 nulos h) .nil))))), h⟩
    let k : Expr (Jan t) t := col "k"
    let s : Expr (Jan t) .utf8 := col "s"
    let i : Expr (Jan t) .int64 := col "i"
    let j : Expr (Jan t) .int32 := col "j"
    let f : Expr (Jan t) .float64 := col "f"
    let b : Expr (Jan t) .bool := col "b"
    let um {u : DType} (nm : String) (w : WinExpr (Jan t) u) : IO Unit := do
      let nome := s!"janela {nm} {nomeTipo t} n={n} m={m} nulos={nulos}"
      testaJanela p s!"{nome} over k" df (w.over ["k"])
      if n < 70000 then
        testaJanela p nome df w
        testaJanela p s!"{nome} over k,s" df (w.over ["k", "s"])
    um "cumSum f" f.cumSum
    um "cumSum i" i.cumSum
    um "cumSum j" j.cumSum
    um "shift 1" (k.shift 1)
    um "diff i" i.diff
    um "pctChange f" f.pctChange
    um "cumCount k" k.cumCount
    um "forwardFill k" k.forwardFill
    um "backwardFill k" k.backwardFill
    um "cumMax f" f.cumMax
    um "cumMin s reverse" (s.cumMin (reverse := true))
    um "shift -2" (s.shift (-2))
    um "rollingSum f 7" (f.rollingSum 7)
    um "rollingMean i 5 1" (i.rollingMean 5 (minSamples := 1))
    um "rollingMax f 4 2" (f.rollingMax 4 (minSamples := 2))
    um "sum f" (f.sum.over [])
    um "max i" (i.max.over [])
    um "len" (len.over [])
    -- cálculos por grupo: sem lista por partição, e sem recusar
    let per {u : DType} (nm : String) (a : AggExpr (Jan t) u) : IO Unit := do
      um nm (a.over [])
      let c := a.e.evalCol df
      for ks in [["k"], ["s", "b"]] do
        let w : Option (Parts df.nrows) := if ks == ["k"] then partsOf (df.selectCols ["k"]).cols df.small 4 else partsOf (df.selectCols ["s", "b"]).cols df.small 4
        match w, a.winKern with
        | some pt, some kr => confere p s!"janela {nm} {nomeTipo t} n={n} {ks}: caminho rápido" (n == 0 || (kr.run (fun _ => c) pt df.small 4).isSome)
        | none, some _ => confere p s!"janela {nm} {nomeTipo t} n={n} {ks}: sem partições" (n == 0)
        | _, none => confere p s!"janela {nm} {nomeTipo t}: sem kernel" false
    per "first k" k.first
    per "last s" s.last
    per "nUnique k" k.nUnique
    per "std f" f.std
    per "median i" i.median
    if n < 1500 then
      per "last k" k.last
      per "first s" s.first
      per "first f" f.first
      per "last b" b.last
      per "nUnique s" s.nUnique
      per "nUnique f" f.nUnique
      per "std i" i.std
      per "std j" j.std
      per "mean i" i.mean
      per "median f" f.median
      for q in [0.0, 0.3, 0.9, 1.0, 1.5] do
        per s!"quantile f {q}" (f.quantile q)
        per s!"quantile j {q} linear" (j.quantile q .linear)
    if n < 70000 then
      um "cumSum de conta" (i + i).cumSum
      um "diff j -2" (j.diff (-2))
      um "diff f 3" (f.diff 3)
      um "pctChange i 0" (i.pctChange 0)
      um "cumCount s reverse" (s.cumCount (reverse := true))
      um "cumMax i reverse" (i.cumMax (reverse := true))
      um "cumMin f reverse" (f.cumMin (reverse := true))
      um "cumMax b" b.cumMax
      um "cumMin j" j.cumMin
      um "cumMax s" s.cumMax
      um "forwardFill de conta" (i + i).forwardFill
      um "shift 0" (b.shift 0)
      um "rollingSum i 3 0" (i.rollingSum 3 (minSamples := 0))
      um "rollingSum j 0" (j.rollingSum 0)
      um "rollingMin f 6 1" (f.rollingMin 6 (minSamples := 1))
      um "rollingMin j 1" (j.rollingMin 1)
      um "rollingMax i 9 3" (i.rollingMax 9 (minSamples := 3))
      um "rollingMean f 2 3" (f.rollingMean 2 (minSamples := 3))
      um "shift 7" (f.shift 7)
      um "shift longe" (f.shift (-1000000))
      um "sum j" (j.sum.over [])
      um "mean f" (f.mean.over [])
      um "min f" (f.min.over [])
      um "max b" (b.max.over [])
      um "count s" (s.count.over [])
      um "nullCount k" (k.nullCount.over [])

/-- `shift` e `diff` sem `over`, que copiam bytes e bits: todo tipo, com deslocamentos e tamanhos em volta de 8, e o trecho
deslocado (`Column.shiftWin`) contra a definição, linha a linha. -/
def testaDesloca (p : IO.Ref Placar) (t : DType) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let c := coluna t n 12 3 nulos h
    let df : DataFrame [("k", t), ("i", .int64), ("j", .int32), ("f", .float64)] :=
      ⟨n, .cons "k" c (.cons "i" (coluna .int64 n 50 1 nulos h) (.cons "j" (coluna .int32 n 50 4 nulos h) (.cons "f" (coluna .float64 n 40 5 nulos h) .nil))), h⟩
    let N : Int := n
    for k in [0, 1, -1, 5, -6, 7, 8, 9, -8, -13, 64, -67, N - 1, N, N + 3, 1 - N, -N, -N - 9] do
      let nome := s!"desloca {k} {nomeTipo t} n={n} nulos={nulos}"
      testaJanela p s!"{nome} shift" df ((col "k").shift k)
      if t == .int64 then
        testaJanela p s!"{nome} diff i" df ((col "i").diff k)
        testaJanela p s!"{nome} diff j" df ((col "j").diff k)
        testaJanela p s!"{nome} diff f" df ((col "f").diff k)
        testaJanela p s!"{nome} pctChange f" df ((col "f").pctChange k)
      let up := k.toNat
      let down := (-k).toNat
      for (q, len) in [(0, n), (0, n + 11), (1, 7), (2, 16), (n / 16, n / 2 + 3)] do
        if hl : len * 8 < USize.size then
          let r := c.shiftWin up down q len hl
          confere p s!"{nome} trecho {q} {len}" ((List.finRange len).all fun i =>
            let j := 8 * q + i.val + down - up
            let quer := if hj : up ≤ 8 * q + i.val + down ∧ j < n then c.get ⟨j, hj.2⟩ else none
            (r.get i).map (bits t) == quer.map (bits t))

/-- `shift` e `diff` com `over`, pelas origens em ordem de partição (`WinKern.shiftSrc`): uma partição, poucas, muitas, uma por
linha, partições por duas chaves e com nulos, deslocamentos para os dois lados, maiores que as partições, em todo tipo. -/
def testaDeslocaOver (p : IO.Ref Placar) (t : DType) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    for m in [1, 3, 700, n + 1] do
      let df : DataFrame [("k", t), ("g", .int64), ("e", .int32), ("f", .float64)] :=
        ⟨n, .cons "k" (coluna t n 12 3 nulos h) (.cons "g" (coluna .int64 n m 7 nulos h) (.cons "e" (coluna .int32 n 2 5 false h)
          (.cons "f" (coluna .float64 n 40 5 nulos h) .nil))), h⟩
      for k in [1, -1, 3, -4, 0, 9, (n : Int), -(n : Int) - 2] do
        let nome := s!"desloca over {k} {nomeTipo t} n={n} m={m} nulos={nulos}"
        testaJanela p s!"{nome} g" df (((col "k").shift k).over ["g"])
        testaJanela p s!"{nome} g e" df (((col "k").shift k).over ["g", "e"])
        if t == .int64 then
          testaJanela p s!"{nome} diff f" df (((col "f").diff k).over ["g"])

/-- `min` e `max` de `float32` no frame todo, bit a bit, contra a definição. As linhas escolhidas ficam nas bordas dos blocos, com `NaN`,
zeros dos dois sinais, infinitos e nulos; as outras são todas nulas, todas `NaN` ou todas `fundo`. -/
def testaMelhor32 (p : IO.Ref Placar) : IO Unit := do
  let difs : List (Option Float32) := [none, some (0.0 / 0.0), some 0.0, some (-0.0), some 1.0, some (-1.0), some (1.0 / 0.0), some (-1.0 / 0.0)]
  for (n, i, j) in [(0, 0, 0), (1, 0, 0), (2, 0, 1), (9, 3, 8), (65536, 0, 65535), (65537, 65535, 65536), (140000, 70000, 139999)] do
    if h : n * 8 < USize.size then
      for fundo in [none, some (0.0 / 0.0), some 0.0, some (-0.0)] do
        for a in difs do
          for b in difs do
            let f : Fin n → Option Float32 := fun k => if k.val == i then a else if k.val == j then b else fundo
            let c : Column .float32 n := Column.ofFn n f h
            -- as linhas do fundo são iguais entre si: basta a primeira de cada trecho
            let vs : List (Option Float32) := ((List.finRange n).filter fun k => k.val ≤ 1 || k.val == i || k.val == i + 1 || k.val == j || k.val == j + 1).map f
            let bits : Option Float32 → Option UInt32 := Option.map Float32.toBits
            let d : DataFrame [("x", .float32)] := ⟨n, .cons "x" c .nil, h⟩
            let x : Expr [("x", .float32)] .float32 := col "x"
            let as : Aggs [("x", .float32)] [("a", .float32), ("b", .float32)] := .cons "a" x.min (.cons "b" x.max .nil)
            for T in [1, 4] do
              let r := (d.agg as T).toRows
              confere p s!"min e max de float32 no frame n={n} T={T} {fundo} {a} {b}" (r.length == 1 && r.all fun l =>
                bits l.1 == bits (minVals (t := .float32) vs) && bits l.2.1 == bits (maxVals (t := .float32) vs))

/-- `min`/`max` de `float64` com o 1º valor do grupo e o 1º de um bloco posterior escolhidos entre
`NaN`, zeros e comuns: o caso em que fundir blocos poderia mudar o resultado. -/
def testaNaN (p : IO.Ref Placar) : IO Unit := do
  let n := 140000
  if h : n * 8 < USize.size then
    let difs : List (Option Float) := [none, some (0.0 / 0.0), some 0.0, some (-0.0), some 1.0, some (-1.0)]
    for a in difs do
      for b in difs do
        for c in difs do
          -- grupo 0: três valores, um por bloco; grupo 1: as outras linhas
          let pos := [5, 70000, 135000]
          let k : Column .int64 n := Column.ofFnDense n (fun i => if pos.contains i.val then 0 else 1) h
          let f : Column .float64 n := Column.ofFn n (fun i =>
            if i.val == 5 then a else if i.val == 70000 then b else if i.val == 135000 then c else some 2.0) h
          let d : DataFrame [("k", .int64), ("f", .float64)] := ⟨n, .cons "k" k (.cons "f" f .nil), h⟩
          let x : Expr [("k", .int64), ("f", .float64)] .float64 := col "f"
          let r := ((d.groupBy ["k"]).agg (ρ := [("k", .int64), ("a", .float64), ("b", .float64)])
            (.cons "a" x.min (.cons "b" x.max .nil)) 16).toRows
          let ok := r.any fun l => l.1 == some 0 && (l.2.1.map Float.toBits == (minVals (t := .float64) [a, b, c]).map Float.toBits)
            && (l.2.2.1.map Float.toBits == (maxVals (t := .float64) [a, b, c]).map Float.toBits)
          confere p s!"NaN entre blocos {a} {b} {c}" ok

/-- `rollingMax`, `rollingMin`, `rollingSum` e `rollingMean` sem `over`, com valores que empatam e extremos (zeros com sinal, `NaN`, infinitos, o menor e o maior inteiro),
contra a definição: janelas de 1 a mais que a coluna, com e sem nulos. -/
def testaRola (p : IO.Ref Placar) (n : Nat) (nulos : Bool) (ws : List Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let fs : Array Float := #[0.0, -0.0, 1.5, -1.5, 1.0 / 0.0, -1.0 / 0.0, 2.0, 0.0 / 0.0, -0.0, 3.0]
    let is : Array Int64 := #[0, 1, -1, Int64.minValue, Int64.maxValue, 7, -7, 7, 3, 2]
    -- `raro` deixa trechos sem `NaN` nem extremos
    let pos (seed : Nat) (i : Nat) : Nat := let r := mistura i 1000 seed; if r < 6 then 7 else if r < 12 then 4 else r % 4
    let gera {t : DType} (f : Nat → t.Val) (seed : Nat) : Column t n :=
      if nulos then Column.ofFn n (fun i => if mistura i.val 3 (seed + 1) == 0 then none else some (f i.val)) h else Column.ofFnDense n (fun i => f i.val) h
    let df : DataFrame [("f", .float64), ("g", .float32), ("i", .int64), ("j", .int32), ("h", .float64)] :=
      ⟨n, .cons "f" (gera (fun i => fs[pos 1 i]!) 3) (.cons "g" (gera (fun i => (fs[pos 2 i]!).toFloat32) 4)
        (.cons "i" (gera (fun i => is[mistura i 10 5]!) 5) (.cons "j" (gera (fun i => (is[mistura i 10 6]!).toInt32) 6)
        -- ordens de grandeza diferentes: a soma muda com a ordem das parcelas
        (.cons "h" (gera (fun i => ((mistura i 2001 8).toFloat - 1000.0) * [0.1, 1e16, 1e-9, 3.7].getD (mistura i 4 9) 1.0) 7) .nil)))), h⟩
    for w in ws do
      for m in [w, 1, 0, w / 2 + 1, w + 1] do
        let nome := s!"rola w={w} m={m} n={n} nulos={nulos}"
        testaJanela p s!"{nome} max f" df ((col "f").rollingMax w (minSamples := m))
        testaJanela p s!"{nome} min f" df ((col "f").rollingMin w (minSamples := m))
        testaJanela p s!"{nome} max g" df ((col "g").rollingMax w (minSamples := m))
        testaJanela p s!"{nome} min g" df ((col "g").rollingMin w (minSamples := m))
        testaJanela p s!"{nome} max i" df ((col "i").rollingMax w (minSamples := m))
        testaJanela p s!"{nome} min i" df ((col "i").rollingMin w (minSamples := m))
        testaJanela p s!"{nome} max j" df ((col "j").rollingMax w (minSamples := m))
        testaJanela p s!"{nome} min j" df ((col "j").rollingMin w (minSamples := m))
        testaJanela p s!"{nome} soma f" df ((col "f").rollingSum w (minSamples := m))
        testaJanela p s!"{nome} soma h" df ((col "h").rollingSum w (minSamples := m))
        testaJanela p s!"{nome} soma i" df ((col "i").rollingSum w (minSamples := m))
        testaJanela p s!"{nome} soma j" df ((col "j").rollingSum w (minSamples := m))
        testaJanela p s!"{nome} média f" df ((col "f").rollingMean w (minSamples := m))
        testaJanela p s!"{nome} média h" df ((col "h").rollingMean w (minSamples := m))
        testaJanela p s!"{nome} média i" df ((col "i").rollingMean w (minSamples := m))

/-- `std` e `mean` por partição, bit a bit contra a soma em sequência. Os valores vão de 1e-3 a 1e16, com sinais trocados: em outra ordem
o arredondamento muda, e o teste confere que muda mesmo. -/
def testaMomentos (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let k : Column .int64 n := Column.ofFnDense n (fun i => Int64.ofNat (mistura i m 3)) h
    let x (i : Nat) : Float := (if i % 2 == 0 then 1.0 else -1.0) * (mistura i 9973 5).toFloat * Float.pow 10.0 ((mistura i 17 8).toFloat - 3.0)
    let d : Column .float64 n := Column.ofFn n (fun i => if nulos && mistura i 6 2 == 0 then none else some (x i)) h
    let nome := s!"momentos n={n} m={m} nulos={nulos}"
    match partsOfCol k h 1 with
    | none => confere p s!"{nome}: numeração" (n == 0)
    | some ⟨q, _⟩ =>
      -- os valores de cada partição, em ordem
      let vs : Array (Array Float) := (List.finRange n).foldl (fun a i => match d.get i with
        | some y => a.modify (q.g i) (·.push y)
        | none => a) (Array.replicate q.ng #[])
      let igual (sd : Bool) (c : Column .float64 q.ng) (vs : Array (Array Float)) : Bool :=
        (List.finRange q.ng).all fun g => (c.get g).map (bits .float64) == ((cond sd stdL meanL) (vs.getD g.val #[]).toList).map (bits .float64)
      for T in [1, 2, 3, 16, 40] do
        confere p s!"{nome} std T={T}" (igual true (momentsCol q true d h T) vs)
        confere p s!"{nome} mean T={T}" (igual false (momentsCol q false d h T) vs)
        let c := q.classes T
        confere p s!"{nome} classes T={T}" (c.rows.size == T && c.rows.all (·.size == 2 ^ c.b) &&
          (c.rows.foldl (fun s a => a.foldl (fun s l => s + l.size) s) 0) == n)
      if n ≥ 5000 && m ≤ 20 then
        confere p s!"{nome} a ordem importa" (!igual false (momentsCol q false d h 16) (vs.map (·.reverse)))

/-- A fusão dividida em `P` partes contra a fusão em série, palavra por palavra: a conferência tem de
passar (`mergeParts` devolver `some`), senão o caminho rápido estaria desligado sem ninguém ver. -/
def testaPartes (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  let key : Fin n → UInt64 := fun i => UInt64.ofNat (mistura i.val m 11) * 0x9E3779B97F4A7C15
  let valid : Fin n → Bool := fun i => !nulos || i.val % 7 != 3
  let vx : Fin n → UInt64 := fun i => (Float.ofNat (mistura i.val 1000 5) / 7).toBits
  for (nome, op) in [("sumF", GAgg.Op.sumF), ("sumI", .sumI), ("extU", .extU true), ("count", .count)] do
    let bs : Array GAgg.Tbl := (Array.range (nBlocks n)).map fun b =>
      let hi := USize.ofNat (min ((b + 1) * blockSize) n)
      if h : hi.toNat ≤ n then GAgg.aggBlock op key valid (fun i => i.val % 5 != 0) vx (USize.ofNat (b * blockSize)) hi h else default
    let (ng, acc) := GAgg.mergeAll op bs
    for P in [1, 2, 3, 16, 256] do
      confere p s!"partes {nome} n={n} m={m} nulos={nulos} P={P}" <| match GAgg.mergeParts op bs P n with
        | none => false
        | some (ng', acc') => ng' == ng && (List.range (ng * 5)).all fun w => Raw.rd64 acc (USize.ofNat w) == Raw.rd64 acc' (USize.ofNat w)
/-! ## group_by com várias chaves e com texto -/

/-- `agg` do kernel com várias chaves contra a definição (`aggRows`), e se os números de grupo
passaram nas conferências: se não passassem, o resultado sairia certo, mas pelo caminho lento. -/
def testaChaves (p : IO.Ref Placar) (t : DType) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("k", t), ("f", .float64), ("s", .utf8), ("b", .bool), ("x", .float64), ("i", .int64)] :=
      ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "f" (coluna .float64 n 9 5 true h) (.cons "s" (coluna .utf8 n 6 2 nulos h)
        (.cons "b" (coluna .bool n 2 7 true h) (.cons "x" (coluna .float64 n 50 4 true h) (.cons "i" (coluna .int64 n 40 8 nulos h) .nil))))), h⟩
    let as : Aggs _ [("sx", .float64), ("mi", .int64), ("l", .int64)] :=
      .cons "sx" (col "x" : Expr _ .float64).sum (.cons "mi" (col "i" : Expr _ .int64).max (.cons "l" len .nil))
    let nome := s!"{nomeTipo t} n={n} m={m} nulos={nulos}"
    let um {κ ρ : Schema} (q : String) (g : GroupBy _ κ) [SAppend κ [("sx", .float64), ("mi", .int64), ("l", .int64)] ρ] : IO Unit := do
      -- a definição é quadrática no tamanho do grupo; acima disso, o caminho por hash, em série
      let ref := if n ≤ 10000 then g.aggRows as else (g.aggHash as).1.toRows
      for T in [1, 3, 16] do
        confere p s!"agg por {q} T={T} {nome}" (tudoIgual (g.agg as T).toRows ref)
        confere p s!"números de grupo de {q} T={T} {nome}" (n == 0 || (g.keyCols.gidCol g.df.small T).isSome)
    um "k" (d.groupBy ["k"])
    um "k,b" (d.groupBy ["k", "b"])
    um "s,k" (d.groupBy ["s", "k"])
    um "f,s,k,b" (d.groupBy ["f", "s", "k", "b"])

/-- As chaves de `GroupFind`, com o número de cada linha: iguais só em chaves iguais, de `0` a `ng - 1` na ordem em que aparecem, e `first`
com a primeira linha de cada uma. -/
def testaGroupFind (p : IO.Ref Placar) (n m : Nat) : IO Unit := do
  let key : Fin n → UInt64 := fun i => UInt64.ofNat (mistura i.val m 5) * 0x9E3779B97F4A7C15
  for T in [0, 1, 2, 3, 16, 300] do
    let F := GroupFind.build key T
    let mut vistos : Std.HashMap UInt64 UInt32 := {}
    let mut ok := true
    for h : i in [0:n] do
      let k := key ⟨i, h.upper⟩
      let g := F.find k
      match vistos[k]? with
      | some g' => ok := ok && g == g'
      | none =>
        ok := ok && g.toNat == vistos.size && Raw.rd32 F.first g.toUSize == i.toUInt32
        vistos := vistos.insert k g
    confere p s!"números n={n} m={m} T={T}" (ok && F.ng == vistos.size)

/-- Várias chaves inteiras numa palavra só (`KeyView.exact?`): a palavra decide a igualdade das linhas, e a recusa vem quando as faixas
multiplicadas não cabem em 64 bits. `la` e `lb` são as larguras das faixas. -/
def testaChaveJunta (p : IO.Ref Placar) (n : Nat) (la lb : Nat) (nulos : Bool) (cabe : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let nulo (i k : Nat) : Bool := nulos && i % k == 3
    -- os extremos da faixa aparecem sempre; os outros valores se repetem de três em três linhas
    let val (l i k : Nat) : Int64 := Int64.ofInt (-(Int.ofNat (l / 2)) + (if i == 0 then 0 else if i == 1 then Int.ofNat (l - 1) else Int.ofNat (mistura (i / 3) l k)))
    let faz (l k s : Nat) : Column .int64 n := if nulos then Column.ofFn n (fun i => if nulo i.val k then none else some (val l i.val s)) h
      else Column.ofFnDense n (fun i => val l i.val s) h
    let a := faz la 7 3
    let b := faz lb 11 5
    let cs : Cols [("a", .int64), ("b", .int64)] n := .cons "a" a (.cons "b" b .nil)
    let ref := ((List.finRange n).map fun i => (a.get i, b.get i)).toArray
    for T in [1, 3, 16] do
      let r := KeyView.exact? (cs.views h T) h T
      confere p s!"chave junta n={n} {la}x{lb} nulos={nulos} T={T}: cabe" (r.isSome == cabe)
      let igual (w : Fin n → UInt64) : Bool := Id.run do
        let mut ida : Std.HashMap (Option Int64 × Option Int64) UInt64 := {}
        let mut volta : Std.HashMap UInt64 (Option Int64 × Option Int64) := {}
        for i in List.finRange n do
          let k := ref[i.val]!
          let x := w i
          if ida.getD k x != x || volta.getD x k != k then return false
          ida := ida.insert k x
          volta := volta.insert x k
        return true
      if let some r := r then confere p s!"chave junta n={n} {la}x{lb} nulos={nulos} T={T}: palavras" (igual r.1.get)
      match cs.gidCol h T with
      | some c => confere p s!"chave junta n={n} {la}x{lb} nulos={nulos} T={T}: números" (igual fun i => ((c.1.get i).getD 0).toInt64.toUInt64)
      | none => confere p s!"chave junta n={n} {la}x{lb} nulos={nulos} T={T}: números" (n == 0)

/-- As agregações de `testaMuitosGrupos`. -/
abbrev Varias : Schema := [("l", .int64), ("c", .int64), ("sx", .float64), ("mx", .float64), ("ma", .int32), ("mi", .float64), ("dp", .float64), ("md", .float64), ("pt", .utf8), ("pi", .int32), ("ul", .utf8), ("u", .int64)]

/-- `agg` por várias chaves com quase um grupo por linha: as chaves e as agregações saem em blocos, por cópia. -/
def testaMuitosGrupos (p : IO.Ref Placar) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let texto : Column .utf8 n := coluna .utf8 n m 11 nulos h
    let sb : TextBuf n := buffers texto.data h
    -- a mesma coluna nas outras formas: em caixas, e com um byte inválido no fim
    let caixas : Column .utf8 n := ⟨(.boxed (Array.ofFn fun i => sb.load i) : StrBuf n), texto.valid⟩
    let ruim : Column .utf8 n := ⟨(.plain ⟨sb.offsets, sb.data.set! (sb.data.size - 1) 0xC3, .unknown⟩ : StrBuf n), none⟩
    for (forma, c) in [("bytes", texto), ("caixas", caixas), ("UTF-8 inválido", ruim)] do
      let d : DataFrame [("s", .utf8), ("k", .int32), ("f", .float64), ("x", .float64), ("i", .int32), ("t", .utf8)] :=
        ⟨n, .cons "s" c (.cons "k" (coluna .int32 n m 3 nulos h) (.cons "f" (coluna .float64 n 9 5 true h) (.cons "x" (coluna .float64 n 50 4 nulos h)
          (.cons "i" (coluna .int32 n 40 8 nulos h) (.cons "t" (coluna .utf8 n 9 2 true h) .nil))))), h⟩
      let i : Expr _ .int32 := col "i"
      let x : Expr _ .float64 := col "x"
      let t : Expr _ .utf8 := col "t"
      let as : Aggs _ Varias := aggs![l := len, c := i.count, sx := x.sum, mx := x.mean, ma := i.max, mi := i.mean, dp := x.std, md := x.median, pt := t.first, pi := i.first,
        ul := t.last, u := i.nUnique]
      let um {κ ρ : Schema} (q : String) (g : GroupBy _ κ) [SAppend κ Varias ρ] : IO Unit := do
        let ref := (g.aggHash as).1.toRows
        for T in [1, 3, 16] do
          confere p s!"muitos grupos por {q}, texto em {forma}, n={n} m={m} nulos={nulos} T={T}" (tudoIgual (g.agg as T).toRows ref)
      um "s,k" (d.groupBy ["s", "k"])
      if forma == "bytes" then um "k,i,f" (d.groupBy ["k", "i", "f"])

/-- Média de inteiros com as somas em `Int64`: vale até o limite em que a soma em `Float` é exata, e recusa acima dele. -/
def testaMediaInteira (p : IO.Ref Placar) (n m : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let B : Int := ((2 ^ 53 - 1) / n : Nat)
    let g : Column .int32 n := Column.ofFn n (fun i => some (Int32.ofNat (i.val % m))) h
    for (nome, alto, cabe) in [("pequenos", (50 : Int), true), ("no limite", B, true), ("um acima", B + 1, false), ("Int64", 2 ^ 63 - 1, false)] do
      for nulos in [false, true] do
        let v : Column .int64 n := Column.ofFn n (fun i => if nulos && i.val % 3 == 1 then none else
          some (Int64.ofInt (if i.val % 5 == 0 then alto else if i.val % 5 == 1 then -alto else alto / 3 + i.val % 7))) h
        let v32 : Column .int32 n := Column.ofFn n (fun i => (v.get i).map (·.toInt32)) h
        let d : DataFrame [("g", .int32), ("v", .int64), ("w", .int32)] := ⟨n, .cons "g" g (.cons "v" v (.cons "w" v32 .nil)), h⟩
        let a : Expr _ .int64 := col "v"
        let b : Expr _ .int32 := col "w"
        let as : Aggs _ [("a", .float64), ("b", .float64)] := aggs![a := a.mean, b := b.mean]
        let ref := ((d.groupBy ["g"]).aggHash as).1.toRows
        for T in [1, 3, 16] do
          confere p s!"média de inteiros {nome} n={n} m={m} nulos={nulos} T={T}" (tudoIgual ((d.groupBy ["g"]).agg as T).toRows ref)
          match Parts.ofCol? g h T with
          | none => pure ()
          | some ⟨q, _⟩ =>
            let r := match v.valid with
              | none => q.meanInt (fun _ => true) (fun i => (Buf.get v.data i : UInt64).toInt64) h T
              | some ok => q.meanInt ok.get (fun i => (Buf.get v.data i : UInt64).toInt64) h T
            confere p s!"média de inteiros {nome} n={n} m={m} nulos={nulos} T={T}: em Int64" (r.isSome == (cabe && min T q.ng * q.ng ≤ n))

/-- Textos curtos como inteiros: todos os pares contra a igualdade dos textos, e o que tem de ser recusado. -/
def testaCurtos (p : IO.Ref Placar) : IO Unit := do
  let ts : Array (Option String) := #[some "", none, some "a", some "a\x00", some "\x00", some "\x00\x00", some "b", some "ab", some "ba",
    some "é", some "😀", some "abcdefg", some "bbcdefg", some "abcdefh", some "😀é", some "\x7f\x7f\x7f\x7f\x7f\x7f\x7f", some "a", none, some "😀", some "abcdefg"]
  for n in [1, 5, 20, 41, 70000] do
    if h : n * 8 < USize.size then
      let col (f : Nat → Option String) : Column .utf8 n := Column.ofFn n (fun i => f i.val) h
      let c := col fun i => ts[i % 20]!
      for T in [1, 3, 16] do
        match c.shortKey? h T with
        | none => confere p s!"textos curtos {n} T={T}" false
        | some k => confere p s!"textos curtos {n} T={T}" ((List.finRange (min n 41)).all fun i => (List.finRange n).all fun j =>
            (k.k.get ⟨i.val, by omega⟩ == k.k.get j) == (c.get ⟨i.val, by omega⟩ == c.get j))
        -- um texto de 8 bytes em qualquer lugar, ou a forma em caixas, recusa; sob um nulo, não
        for m in [0, n / 2, n - 1] do
          confere p s!"texto longo na linha {m} de {n} T={T}" ((col fun i => if i == m then some "abcdefgh" else ts[i % 20]!).shortKey? h T).isNone
        let sb : TextBuf n := buffers c.data h
        confere p s!"caixas {n} T={T}" ((⟨(.boxed (Array.ofFn fun i => sb.load i) : StrBuf n), c.valid⟩ : Column .utf8 n).shortKey? h T).isNone
        let longo := col fun i => some (if i % 3 == 0 then "abcdefghij" else "x")
        confere p s!"texto longo sob nulo {n} T={T}"
          ((⟨longo.data, some (Bitmap.ofFn n (fun i => i.val % 3 != 0) h)⟩ : Column .utf8 n).shortKey? h T).isSome
        let bytes := sb.data.set! (sb.data.size - 1) 0xC3
        if n > 5 then confere p s!"UTF-8 inválido {n} T={T}" ((⟨(.plain ⟨sb.offsets, bytes, .unknown⟩ : StrBuf n), c.valid⟩ : Column .utf8 n).shortKey? h T).isNone

/-- Só textos de até 3 bytes (códigos de 32 bits), um texto maior fora da amostra, e offsets incoerentes. -/
def testaCurtos32 (p : IO.Ref Placar) : IO Unit := do
  let ts : Array (Option String) := #[some "Y", some "Y", none, some "", some "é", some "é\x00", some "abc", some "\x00", some "\x00\x00", some "\x00\x00\x00",
    some "~~~", some "\x7f\x7f\x7f", some "€", some "N", none, some "ab"]
  for n in [1, 3, 16, 65, 70000] do
    if h : n * 8 < USize.size then
      let col (f : Nat → Option String) : Column .utf8 n := Column.ofFn n (fun i => f i.val) h
      let iguais (c : Column .utf8 n) (k : ShortKey c) : Bool := (List.finRange (min n 33)).all fun i => (List.finRange n).all fun j =>
        (k.k.get ⟨i.val, by omega⟩ == k.k.get j) == (c.get ⟨i.val, by omega⟩ == c.get j)
      for T in [1, 3, 16] do
        for m in [0, 4, 7] do  -- `m` bytes na última linha, longe da amostra das 64 primeiras
          let c := col fun i => if m != 0 && i + 1 == n then some ("wxyzuvt".take m).toString else ts[i % 16]!
          match c.shortKey? h T with
          | none => confere p s!"códigos de 32 bits {n} m={m} T={T}" false
          | some k =>
            confere p s!"códigos de 32 bits {n} m={m} T={T}" (iguais c k)
            if m == 0 then confere p s!"códigos estreitos {n} T={T}" (k.t == .int32)
          match c.shortKey? h T false with
          | none => confere p s!"códigos de 64 bits {n} m={m} T={T}" false
          | some k => confere p s!"códigos de 64 bits {n} m={m} T={T}" (iguais c k && k.t == .int64)
        -- um offset que volta, ou que passa do fim, recusa
        let c := col fun i => ts[i % 16]!
        let sb : TextBuf n := buffers c.data h
        for ruim in [(0xFFFF : UInt32), 0xFFFFFFF0] do
          let off := Buf.ofFn (n + 1) (fun i => if i.val == n / 2 then ruim else (sb.offsets.get i)) (sb.offsets.size_eq ▸ sb.offsets.lt_usize)
          confere p s!"offset ruim {n} T={T}" ((⟨(.plain ⟨off, sb.data, .unknown⟩ : StrBuf n), none⟩ : Column .utf8 n).shortKey? h T).isNone

/-- Somas com a chave repetida em sequência: o laço que guarda a soma em registradores, contra a definição. -/
def testaSequencias (p : IO.Ref Placar) : IO Unit := do
  for n in [600, 5000, 140000] do
    if h : n * 8 < USize.size then
      for (nome, ch) in [("uma só", fun (_ : Nat) => some "Y"), ("sequências de 7", fun i => some (if i / 7 % 3 == 0 then "N" else "Y")),
          ("nulos no meio", fun i => if i % 11 == 5 then none else some (if i / 100 % 2 == 0 then "Y" else "")),
          ("alternadas depois da amostra", fun i => if i < 64 then some "a" else some (if i % 2 == 0 then "a" else "bc")),
          ("só nulos no começo", fun i => if i < 100 then none else some "Y")] do
        for m in [1, 3, 5] do  -- de cada `m` valores, um é nulo (`m = 1`: todos)
          let d : DataFrame [("k", .utf8), ("x", .float64)] := ⟨n, .cons "k" (Column.ofFn n (fun i => ch i.val) h)
            (.cons "x" (Column.ofFn n (fun i => if i.val % m == 0 then none else some (Float.ofNat (i.val % 1000) / 7 - 50)) h) .nil), h⟩
          let as : Aggs _ [("s", .float64), ("m", .float64), ("l", .int64)] :=
            .cons "s" (col "x" : Expr _ .float64).sum (.cons "m" (col "x" : Expr _ .float64).mean (.cons "l" len .nil))
          let g := d.groupBy ["k"]
          let ref := if n ≤ 5000 then g.aggRows as else (g.aggHash as).1.toRows
          for T in [1, 3, 16] do
            confere p s!"soma em {nome} n={n} m={m} T={T}" (tudoIgual (g.agg as T).toRows ref)

/-- As conferências recusam números de grupo errados. -/
def testaNumeros (p : IO.Ref Placar) : IO Unit := do
  let h : 4 * 8 < USize.size := by have := USize.le_size; omega
  let u32 (l : List UInt32) : ByteArray := (l.zipIdx).foldl (fun a x => Raw.wr32 a (USize.ofNat x.2) x.1) (Raw.zeros32 l.length)
  let gid (l : List UInt32) : Buf UInt32 4 := Buf.ofFn 4 (fun i => l.getD i.val 0) (by have := USize.le_size; show 4 * 4 < _; omega)
  let c : Column .utf8 4 := Column.ofFn 4 (fun i => [some "a", some "b", none, some "a"].getD i.val none) h
  let i : Column .int32 4 := Column.ofFn 4 (fun i => [some 7, some 8, none, some 7].getD i.val none) h
  for (l, ok) in [([0, 1, 2, 0], true), ([0, 1, 2, 1], false), ([0, 1, 0, 0], false), ([2, 1, 2, 0], false)] do
    for T in [1, 3] do
      confere p s!"conferência do texto {l} T={T}" ((KeyView.text (buffers c.data h) c.valid).check (gid l) (u32 [0, 1, 2]) (by decide) 3 T == ok)
      confere p s!"conferência do inteiro {l} T={T}" ((i.view h T).check (gid l) (u32 [0, 1, 2]) (by decide) 3 T == ok)
      confere p s!"conferência do texto curto {l} T={T}" ((c.view h T).check (gid l) (u32 [0, 1, 2]) (by decide) 3 T == ok)
  -- linhas 0 e 3 iguais em grupos diferentes: só a busca por representantes repetidas pega
  let cs : Cols [("c", .utf8)] 4 := .cons "c" c .nil
  confere p "representantes repetidas" ((firstRows cs h 1).size == 3)
/-! ## A ordem de floats, contra o polars

Resultados do polars 2.2.0 para `float64` e `float32` (dão o mesmo). Os valores são
`[NaN, 0.0, -0.0, 1.0, inf, -inf, nulo, 2.0]`, e as comparações cobrem todos os pares. -/

def testaOrdem (p : IO.Ref Placar) (t : DType) [OrdT t] (v : Float → t.Val) : IO Unit := do
  let inf : Float := 1.0 / 0.0
  let nan : Float := 0.0 / 0.0
  let vs : List (Option Float) := [some nan, some 0.0, some (-0.0), some 1.0, some inf, some (-inf), none, some 2.0]
  let pares : List (Row [("a", t), ("b", t)]) := vs.flatMap fun a => vs.map fun b => (a.map v, b.map v, ())
  let d := DataFrame.ofRows [("a", t), ("b", t)] pares
  let a : Expr [("a", t), ("b", t)] t := col "a"
  let b : Expr [("a", t), ("b", t)] t := col "b"
  let um := fun nome (e : Expr [("a", t), ("b", t)] .bool) (esp : String) => do
    let r := String.join (pares.map fun r => match e.eval r with | none => "-" | some true => "1" | some false => "0")
    let c := String.join ((d.select (.cons "r" e .nil)).toRows.map fun r => match r.1 with
      | none => "-" | some true => "1" | some false => "0")
    confere p s!"{nomeTipo t} {nome}" (r == esp && c == esp)
  um "<" (.lt a b) "000000-0100110-1100110-1100010-1100000-0111110-1--------100010-0"
  um "<=" (.le a b) "100000-0111110-1111110-1100110-1100010-0111111-1--------100010-1"
  um ">" (.gt a b) "011111-1000001-0000001-0011001-0011101-1000000-0--------011101-0"
  um ">=" (.ge a b) "111111-1011001-0011001-0011101-0011111-1000001-0--------011101-1"
  um "==" (.eq a b) "100000-0011000-0011000-0000100-0000010-0000001-0--------000000-1"
  um "!=" (.ne a b) "011111-1100111-1100111-1111011-1111101-1111110-1--------111111-0"
  for (c, f, g) in [(ClosedInterval.left, Expr.ge a b, Expr.lt a b), (.right, .gt a b, .le a b), (.none, .gt a b, .lt a b)] do
    confere p s!"isBetween {repr c} {nomeTipo t}" ((d.select (.cons "x" (a.isBetween b b c) .nil)).toRows.map (·.1) ==
      (d.select (.cons "x" (.and f g) .nil)).toRows.map (·.1))
  um "isBetween" (a.isBetween (.lit (some (v 1.0))) b) "100000-00000000000000000100110-1100010-000000000--------100010-1"
  let um := DataFrame.ofRows [("a", t), ("i", .int64)] ((vs.zipIdx).map fun x => (x.1.map v, some (Int64.ofNat x.2), ()))
  let k : Expr [("a", t), ("i", .int64)] t := col "a"
  for (nome, ks, esp) in [
      ("asc", [DataFrame.asc k], [6, 5, 1, 2, 3, 7, 4, 0]), ("asc, nulos no fim", [DataFrame.asc k true], [5, 1, 2, 3, 7, 4, 0, 6]),
      ("desc", [DataFrame.desc k], [6, 0, 4, 7, 3, 1, 2, 5]), ("desc, nulos no fim", [DataFrame.desc k true], [0, 4, 7, 3, 1, 2, 5, 6])] do
    confere p s!"sort {nomeTipo t} {nome}" ((um.sort ks).toRows.map (fun r => r.2.1) == esp.map fun (i : Nat) => some (Int64.ofNat i))
  confere p s!"clip {nomeTipo t}" ((um.toRows.map fun r => (k.clip (v 0.5) (v 1.5)).eval r) ==
    [some nan, some 0.5, some 0.5, some 1.0, some 1.5, some 0.5, none, some 1.5].map (·.map v))
  let g := DataFrame.ofRows [("k", .int64), ("a", t)] ([(0, some nan), (0, some 3.0), (0, some 1.0), (1, some nan), (1, some nan),
    (2, some nan), (2, none), (3, none), (4, some 2.0), (4, some nan), (4, some (-inf))].map fun (x : Int64 × Option Float) => (some x.1, x.2.map v, ()))
  let x : Expr [("k", .int64), ("a", t)] t := col "a"
  let esp : List (Option Float × Option Float) :=
    [(some 1.0, some 3.0), (some nan, some nan), (some nan, some nan), (none, none), (some (-inf), some 2.0)]
  let r := ((g.groupBy ["k"]).agg (ρ := [("k", .int64), ("mn", t), ("mx", t)]) (.cons "mn" x.min (.cons "mx" x.max .nil))).toRows
  confere p s!"min e max {nomeTipo t}" (r.map (fun l => (l.2.1, l.2.2.1)) == esp.map fun e => (e.1.map v, e.2.map v))

/-! ## Expressões por coluna -/

/-- `evalCol` (um laço por operação) contra `evalFn` (a função da linha), bit a bit. -/
def colIgual {σ : Schema} {t : DType} (d : DataFrame σ) (e : Expr σ t) : Bool :=
  let c := e.evalCol d
  let f := e.evalFn d
  (List.finRange d.nrows).all fun i => (c.get i).map (bits t) == (f i).map (bits t)

/-- As contas de `float64` que se juntam num laço (`Compute/Fuse.lean`), `-x` e `fill_nan` contra a conta da linha, bit a bit: as 18 combinações,
com colunas, literais e nulos, no frame inteiro e em blocos. -/
def testaFuse (p : IO.Ref Placar) (n : Nat) (nulos : Bool) : IO Unit := do
  let d64 : Array UInt64 := #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x3FF0000000000000,
    0xBFF0000000000000, 0x4059000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000,
    0x7FF8000000000000, 0xFFF8000000000000, 0x7FF0000000000001, 0xFFFFFFFFFFFFFFFF]
  if h : n * 8 < USize.size then
    let c := fun (s : Nat) =>
      let b := fun (i : Nat) => if i < 17 * 17 * 17 then d64[i / s % 17]?.getD 0 else (((i + s) * 7919 % 100003).toFloat / 100 - 300).toBits
      (⟨(Buf.ofFn n (fun i => b i.val) h : Buf UInt64 n), if nulos then some (Bitmap.ofFn n (fun i => (i.val / s) % 5 != 3) h) else none⟩ : Column .float64 n)
    let d : DataFrame [("x", .float64), ("y", .float64), ("z", .float64)] := ⟨n, .cons "x" (c 1) (.cons "y" (c 17) (.cons "z" (c 289) .nil)), h⟩
    let E := Expr [("x", .float64), ("y", .float64), ("z", .float64)] .float64
    let x : E := col "x"; let y : E := col "y"; let z : E := col "z"
    let l : E := Expr.lit (some (0.1 : Float)); let nul : E := Expr.lit none
    let ops : List (String × (E → E → E)) := [("+", (· + ·)), ("-", (· - ·)), ("*", (· * ·))]
    let bate := fun (e : E) =>
      let f := e.evalFn d
      [1, 3].all fun T => let c := e.evalColT d T; (List.finRange n).all fun i => (c.get i).map Float.toBits == (f i).map Float.toBits
    for (o1, f) in ops do
      for (o2, g) in ops do
        for (nome, a, b, k) in [("xyz", x, y, z), ("lyz", l, y, z), ("xlz", x, l, z), ("xyl", x, y, l), ("lly", l, l, y), ("nyz", nul, y, z), ("xxx", x, x, x)] do
          confere p s!"a {o1} (b {o2} c) {nome} n={n} nulos={nulos}" (bate (f a (g b k)))
          confere p s!"(b {o2} c) {o1} a {nome} n={n} nulos={nulos}" (bate (f (g b k) a))
        confere p s!"(x {o2} y) {o1} (y {o2} z) n={n} nulos={nulos}" (bate (f (g x y) (g y z)))
    confere p s!"-x n={n} nulos={nulos}" (bate (-x))
    confere p s!"fill_nan n={n} nulos={nulos}" (bate (x.fillNan 2.5) && bate (x.fillNan (0.0 / 0.0)))

/-- `ceil`, `floor` e `truncate` de uma coluna contra `Float.ceil`, `Float.floor` e o `truncate` antigo, nos bits **guardados**: iguais em todo valor
que não é `NaN`. Um `NaN` sai com os bits com que entrou, sem virar o canônico; lido como `Float`, é o mesmo valor. -/
def confereCeil (p : IO.Ref Placar) (nome : String) (n : Nat) (b : Nat → UInt64) (T : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let c : Column .float64 n := ⟨(Buf.ofFn n (fun i => b i.val) h : Buf UInt64 n), none⟩
    let d : DataFrame [("x", .float64)] := ⟨n, .cons "x" c .nil, h⟩
    let x : Expr [("x", .float64)] .float64 := col "x"
    let antigo := fun (x : Float) => if x < 0 then x.ceil else x.floor
    for (op, e, f) in [("ceil", x.ceil, Float.ceil), ("floor", x.floor, Float.floor), ("truncate", x.truncate, antigo)] do
      let r := e.evalColT d T
      let guardado : Buf UInt64 n := r.data
      confere p s!"{op} nos bits, {nome} T={T}" ((List.finRange n).all fun i =>
        let e := Buf.get c.data i
        let v := f (Float.ofBits e)
        Buf.get guardado i == (if v.isNaN then e else v.toBits) && (r.get i).map Float.toBits == some v.toBits)

def testaCeil (p : IO.Ref Placar) : IO Unit := do
  -- bordas: cada valor, os 3 vizinhos de cada lado e o sinal trocado
  let centros : Array UInt64 := #[0, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x3FE0000000000000, 0x3FF0000000000000, 0x3FF8000000000000,
    0x4000000000000000, 0x4004000000000000, 0x4320000000000000, 0x4330000000000000, 0x4340000000000000, 0x43E0000000000000,
    0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0x7FF4000000000000, 0x7FF8000000000000, 0x7FFFFFFFFFFFFFFC]
  let bordas := centros.flatMap fun c => #[c - 3, c - 2, c - 1, c, c + 1, c + 2, c + 3].flatMap fun b => #[b, b ^^^ 0x8000000000000000]
  -- em cada expoente com fração: a mantissa só com zeros, só com uns, e um bit só
  let mant : Array UInt64 := (#[0, 0x000FFFFFFFFFFFFF] : Array UInt64) ++ ((Array.range 52).map fun k => (1 : UInt64) <<< k.toUInt64 : Array UInt64)
  let campos : Array UInt64 := (Array.range 60).flatMap fun e => mant.flatMap fun m =>
    let ex : UInt64 := (e + 1018).toUInt64 <<< (52 : UInt64); let b : UInt64 := ex ||| m; #[b, b ^^^ 0x8000000000000000]
  for T in [1, 3] do
    confereCeil p "bordas" bordas.size (fun i => bordas[i]?.getD 0) T
    confereCeil p "campos" campos.size (fun i => campos[i]?.getD 0) T
  -- aleatórios (splitmix64): 64 bits quaisquer, e expoentes de 1018 a 1077, onde a conta corta a fração
  let sorteia : Nat → Nat → UInt64 := fun s i =>
    let z : UInt64 := (s * 1000003 + i + 1).toUInt64 * 0x9E3779B97F4A7C15
    let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
    let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
    z ^^^ (z >>> 31)
  for s in List.range 5 do
    confereCeil p s!"aleatórios {s}" 200000 (sorteia s) 3
    confereCeil p s!"aleatórios com fração {s}" 200000 (fun i =>
      let z := sorteia (s + 5) i
      let ex : UInt64 := (1018 : UInt64) + (z >>> 52) % 60
      (z &&& 0x800FFFFFFFFFFFFF) ||| (ex <<< (52 : UInt64))) 3

abbrev Exp (t : DType) : Schema := [("a", t), ("b", t), ("p", .bool), ("q", .bool)]

/-- Colunas `a`, `b`, `p`, `q`; `na` e `nb` dizem quais têm nulos. -/
def frameExp (t : DType) (n m : Nat) (na nb : Bool) (h : n * 8 < USize.size) : DataFrame (Exp t) :=
  ⟨n, .cons "a" (coluna t n m 11 na h) (.cons "b" (coluna t n m 4 nb h)
    (.cons "p" (coluna .bool n 2 7 na h) (.cons "q" (coluna .bool n 2 2 nb h) .nil))), h⟩

/-- Formas de cada operação de dois operandos: coluna, literal e literal nulo dos dois lados. -/
def formas {t : DType} (m : Nat) : List (Expr (Exp t) t × Expr (Exp t) t) :=
  let a : Expr (Exp t) t := col "a"
  let b : Expr (Exp t) t := col "b"
  let l := fun k => (Expr.lit (some (valor t k)) : Expr (Exp t) t)
  [(a, b), (a, a), (a, .lit none), (.lit none, b), (l 1, .lit none), (l 1, l 2)] ++
    (List.range (min m 9)).flatMap fun k => [(a, l k), (l k, b)]

def testaExpr (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp t n m na nb h
    let nome := s!"{nomeTipo t} {n} m={m} nulos={na},{nb}"
    let x : Expr (Exp t) .bool := col "p"
    let y : Expr (Exp t) .bool := col "q"
    let ver {u : DType} (op : String) (e : Expr (Exp t) u) := confere p s!"expressão {op} {nome}" (colIgual d e)
    let filtra (op : String) (e : Expr (Exp t) .bool) := do
      let ref := (d.toRows.zip ((List.finRange d.nrows).map (e.evalFn d))).filter (·.2 == some true) |>.map (·.1)
      for T in [1, 16] do confere p s!"filter {op} T={T} {nome}" (tudoIgual (d.filterE e T).toRows ref)
    for (a, b) in formas m do
      ver "==" (a.eq b); ver "!=" (a.ne b); ver "<" (a.lt b); ver "<=" (a.le b); ver ">" (a.gt b); ver ">=" (a.ge b)
      ver "fill_null" (a.fillNull b); ver "when" (.cond x a b); ver "when &&" (.cond (x &&& a.lt b) b a)
    let a : Expr (Exp t) t := col "a"
    let b : Expr (Exp t) t := col "b"
    ver "coluna" a; ver "literal" (Expr.lit (σ := Exp t) (some (valor t 3))); ver "nulo" (Expr.lit (σ := Exp t) (t := t) none)
    for k in [0, 1, 2, 3, 4, 12, 13, 40] do
      ver s!"is_in {k}" (a.isIn ((List.range k).map (valor t))); ver s!"is_in de 3 em 3, {k}" (a.isIn ((List.range k).map (valor t <| 3 * · + 1)))
    for (lo, hi) in [(0, 5), (5, 0), (2, 3), (3, 2), (7, 8), (4, 9)] do ver s!"clip {lo} {hi}" (a.clip (valor t lo) (valor t hi))
    ver "is_null" a.isNull; ver "is_null literal" (Expr.lit (σ := Exp t) (t := t) none).isNull
    for (u, v) in [(x, y), (x, x), (x, .lit none), (.lit none, y), (x, .lit (some true)), (.lit (some false), y), (a.lt b, y), (.lit none, .lit none)] do
      ver "&&" (u &&& v); ver "||" (u ||| v); ver "not" (~~~u); ver "not &&" (~~~(u &&& ~~~v))
      filtra "&&" (u &&& v); filtra "||" (u ||| v)
    filtra "<" (a.lt b); filtra "nulo" (.lit none); filtra "true" (.lit (some true)); filtra "coluna" x

def testaNumExpr (p : IO.Ref Placar) (t : DType) [NumT t] [CastT t .float64] [CastT t .int64] (n m : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp t n m na nb h
    let ver {u : DType} (op : String) (e : Expr (Exp t) u) :=
      confere p s!"expressão {op} {nomeTipo t} {n} m={m} nulos={na},{nb}" (colIgual d e)
    for (a, b) in formas m do
      ver "+" (a + b); ver "-" (a - b); ver "*" (a * b); ver "/" (a.truediv b); ver "neg" (-a)
      ver "a - b * a" (a - b * a)
      ver "cast float64" (a.cast .float64); ver "cast int64" (a.cast .int64)

/-- Inteiros de 8 e 16 bits: conversões contra a conta em `Int`, e somas e janelas contra as da coluna em `int64`. `paraInt` é o valor. -/
def testaPequenos (p : IO.Ref Placar) (t : DType) [NumT t] [IntT t] [OrdT t] [CastT t .int64] [CastT t .float64] [CastT t .bool] [CastT .int64 t] [CastT .float64 t]
    [SumT t .int64] [SumAgg t .int64] [CumPickT t] [RollBestT t] (menor maior : Int) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let vs : Array Int := #[menor - 1, menor, menor + 1, -1, 0, 1, maior - 1, maior, maior + 1, 300, -300, 70000, -2 ^ 63, 2 ^ 63 - 1]
    let larga : Column .int64 n := Column.ofFn n (fun i => if nulos && mistura i.val 5 1 == 0 then none else some (Int64.ofInt (vs.getD (mistura i.val vs.size 3) 0))) h
    let d : DataFrame [("a", t), ("w", .int64), ("k", .int64)] := ⟨n, .cons "a" (coluna t n 400 3 nulos h) (.cons "w" larga (.cons "k" (coluna .int64 n 7 5 false h) .nil)), h⟩
    let a : Expr [("a", t), ("w", .int64), ("k", .int64)] t := col "a"
    let w : Expr [("a", t), ("w", .int64), ("k", .int64)] .int64 := col "w"
    let nome := s!"{nomeTipo t} n={n} nulos={nulos}"
    let l := a.cast .int64
    let ca := a.evalColT d 1
    confere p s!"cast int64 {nome}" (colIgual d l && (List.finRange n).all fun i => ((l.evalColT d 1).get i).map (·.toInt) == (ca.get i).map IntT.toInt)
    confere p s!"cast float64 {nome}" (colIgual d (a.cast .float64) && colIgual d (a.cast .bool))
    for (rot, e) in [("int64", w.cast t), ("float64", (w.cast .float64).cast t)] do
      let c := e.evalColT d 1
      confere p s!"cast de {rot} {nome}" (colIgual d e && (List.finRange n).all fun i =>
        (c.get i).map IntT.toInt == (larga.get i).bind fun x => if menor ≤ x.toInt && x.toInt ≤ maior then some x.toInt else none)
    let igual {u : DType} (x y : Option u.Val) : Bool := x.map (bits u) == y.map (bits u)
    let janela {u : DType} (op : String) (x : WinExpr _ u) (y : Option (WinExpr _ u)) : IO Unit := do
      let ref := (y.getD x).evalArr d
      for T in [1, 16] do
        let c := x.evalColT d T
        confere p s!"{op} T={T} {nome}" ((List.finRange d.nrows).all fun i => igual (c.get i) (ref[i.val]?).join)
    janela "cum_sum" a.cumSum (some l.cumSum); janela "rolling_sum" (a.rollingSum 5 2) (some (l.rollingSum 5 2))
    janela "rolling_mean" (a.rollingMean 5 2) none; janela "rolling_max" (a.rollingMax 5 2) none; janela "rolling_min" (a.rollingMin 5 2) none
    janela "diff" a.diff none; janela "shift" (a.shift 3) none
    janela "sum over" (a.sum.over ["k"]) (some (l.sum.over ["k"])); janela "mean over" (a.mean.over ["k"]) (some (l.mean.over ["k"]))
    janela "median over" (a.median.over ["k"]) (some (l.median.over ["k"])); janela "max over" (a.max.over ["k"]) none

/-- `uint32` e `uint64`: conversões contra a conta em `Int`, somas contra a soma exata reduzida ao tipo, e janelas contra as listas. -/
def testaSemSinal (p : IO.Ref Placar) (t : DType) [NumT t] [IntT t] [OrdT t] [CastT t .int64] [CastT t .int32] [CastT t .int8] [CastT t .uint8] [CastT t .uint16]
    [CastT t .float64] [CastT t .bool] [CastT .int64 t] [CastT .float64 t] [CumPickT t] [RollBestT t] [CumT t] [RollSumT t] (maior : Int) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let vs : Array Int := #[-1, 0, 1, 127, 128, 255, 256, 65535, 65536, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 53 + 1, -2 ^ 63, 2 ^ 63 - 1]
    let larga : Column .int64 n := Column.ofFn n (fun i => if nulos && mistura i.val 5 1 == 0 then none else some (Int64.ofInt (vs.getD (mistura i.val vs.size 3) 0))) h
    let d : DataFrame [("a", t), ("w", .int64), ("k", .int64)] := ⟨n, .cons "a" (coluna t n 400 3 nulos h) (.cons "w" larga (.cons "k" (coluna .int64 n 7 5 false h) .nil)), h⟩
    let a : Expr [("a", t), ("w", .int64), ("k", .int64)] t := col "a"
    let w : Expr [("a", t), ("w", .int64), ("k", .int64)] .int64 := col "w"
    let nome := s!"{nomeTipo t} n={n} nulos={nulos}"
    let ca := a.evalColT d 1
    let para (u : DType) [CastT t u] [IntT u] (lo hi : Int) : IO Unit := do
      let e := a.cast u
      let c := e.evalColT d 1
      confere p s!"cast para {nomeTipo u} {nome}" (colIgual d e && (List.finRange n).all fun i =>
        (c.get i).map IntT.toInt == (ca.get i).bind fun x => if lo ≤ IntT.toInt x && IntT.toInt x ≤ hi then some (IntT.toInt x) else none)
    para .int64 (-2 ^ 63) (2 ^ 63 - 1); para .int32 (-2 ^ 31) (2 ^ 31 - 1); para .int8 (-128) 127; para .uint8 0 255; para .uint16 0 65535
    let f := (a.cast .float64).evalColT d 1
    confere p s!"cast float64 {nome}" (colIgual d (a.cast .float64) && colIgual d (a.cast .bool) && (List.finRange n).all fun i =>
      (f.get i).map Float.toBits == (ca.get i).map fun x => (Float.ofInt (IntT.toInt x)).toBits)
    let c := (w.cast t).evalColT d 1
    confere p s!"cast de int64 {nome}" (colIgual d (w.cast t) && (List.finRange n).all fun i =>
      (c.get i).map IntT.toInt == (larga.get i).bind fun x => if 0 ≤ x.toInt && x.toInt ≤ maior then some x.toInt else none)
    for x in [0.0, -0.5, -1.0, 0.5, 255.9, 4294967295.5, 4294967296.0, 18446744073709549568.0, 18446744073709551616.0, 1e300, 0.0 / 0.0] do
      let e : Expr [("a", t), ("w", .int64), ("k", .int64)] t := (Expr.lit (t := .float64) (some x)).cast t
      let certo : Option Int := if -1 < x && x < Float.ofInt (maior + 1) then some x.toUInt64.toNat else none
      confere p s!"cast de {x} {nome}" (colIgual d e && (List.finRange n).all fun i => ((e.evalColT d 1).get i).map IntT.toInt == certo)
    let exata : Int := ((List.finRange n).filterMap fun i => (ca.get i).map IntT.toInt).foldl (· + ·) 0
    for T in [1, 16] do
      let s := (a.sum.over []).evalColT d T
      confere p s!"sum T={T} {nome}" (n == 0 || (List.finRange d.nrows).all fun i => (s.get i).map IntT.toInt == some (exata % (maior + 1)))
    let janela {u : DType} (op : String) (x : WinExpr _ u) : IO Unit := do
      let ref := x.evalArr d
      for T in [1, 16] do
        let c := x.evalColT d T
        confere p s!"{op} T={T} {nome}" ((List.finRange d.nrows).all fun i => (c.get i).map (bits u) == ((ref[i.val]?).join).map (bits u))
    janela "cum_sum" a.cumSum; janela "cum_max" a.cumMax; janela "cum_min" a.cumMin; janela "rolling_sum" (a.rollingSum 5 2)
    janela "rolling_mean" (a.rollingMean 5 2); janela "rolling_max" (a.rollingMax 5 2); janela "rolling_min" (a.rollingMin 5 2)
    janela "diff" a.diff; janela "shift" (a.shift 3)
    janela "sum over" (a.sum.over ["k"]); janela "mean over" (a.mean.over ["k"]); janela "std over" (a.std.over ["k"])
    janela "median over" (a.median.over ["k"]); janela "max over" (a.max.over ["k"])

/-- Trechos de coluna (`Column.slice`): todo começo múltiplo de 8 e todo tamanho. -/
def testaTrecho (p : IO.Ref Placar) (t : DType) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let c := coluna t n 9 3 nulos h
    for q in [0:n / 8 + 1] do
      for len in [0:n - 8 * q + 1] do
        if hl : 8 * q + len ≤ n then
          let d := c.slice q len hl
          confere p s!"trecho {nomeTipo t} {n} q={q} len={len}"
            ((List.finRange len).all fun i => (d.get i).map (bits t) == (c.get ⟨8 * q + i.val, by omega⟩).map (bits t))

/-- Índices num buffer (`selBuf?`) contra os de `selIdx`. -/
def testaSelBuf (p : IO.Ref Placar) : IO Unit := do
  for n in [1, 7, 65535, 65536, 65537, 131072 + 5] do
    if hn : 0 < n then
      for (nome, f) in [("nenhuma", fun _ => false), ("todas", fun _ => true), ("última", fun i => i + 1 == n), ("primeira", fun i => i == 0),
          ("metade", fun i => mistura i 2 1 == 0), ("poucas", fun i => mistura i 1000 2 == 0), ("bloco 2", fun i => i ≥ 65536)] do
        let q : Fin n → Bool := fun i => f i.val
        for T in [1, 2, 16, 40] do
          confere p s!"selBuf {nome} {n} T={T}" (match selBuf? n q T with
            | some ⟨_, b⟩ => List.ofFn (selAt hn b) == (DataFrame.selIdx n q).toList
            | none => false)

/-- Expressões por blocos, em várias tarefas, contra a coluna calculada de uma vez. -/
def testaBlocos (p : IO.Ref Placar) (t : DType) [OrdT t] (n : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp t n 9 na nb h
    let a : Expr (Exp t) t := col "a"
    let b : Expr (Exp t) t := col "b"
    let x : Expr (Exp t) .bool := col "p"
    let l : Expr (Exp t) t := .lit (some (valor t 2))
    let ver {u : DType} (op : String) (e : Expr (Exp t) u) := do
      let c := e.evalCol d
      for T in [1, 3, 16] do
        let f := e.evalColT d T
        confere p s!"blocos {op} {nomeTipo t} {n} T={T} nulos={na},{nb}"
          ((List.finRange d.nrows).all fun i => (f.get i).map (bits u) == (c.get i).map (bits u))
    ver "coluna" a; ver "literal" l; ver "nulo" (Expr.lit (σ := Exp t) (t := t) none)
    ver "<" (a.lt b); ver "== literal" (a.eq l); ver "&&" (a.lt b &&& x); ver "is_null" a.isNull
    ver "fill_null" (a.fillNull b); ver "when" (.cond x a b); ver "when literal" (.cond (a.ne b) l a)
    ver "map" (Expr.map "id" some a)
    for (nome, e) in [("<", a.lt b), ("== literal", a.eq l), ("== literal não", a.ne l)] do
      let um := (d.filterE e 1).toRows
      for T in [3, 16] do confere p s!"blocos filter {nome} {nomeTipo t} {n} T={T}" (tudoIgual (d.filterE e T).toRows um)
    let s16 := d.select sel![u := Expr.cond x a b, v := a, w := a.lt b]
    confere p s!"blocos select {nomeTipo t} {n}" (tudoIgual s16.toRows (d.select sel![u := Expr.cond x a b, v := a, w := a.lt b] 1).toRows)

/-- Contas por blocos, que leem a coluna a partir do meio, contra a definição: coluna com coluna, com literal dos
dois lados, e uma conta dentro da outra. -/
def testaBlocosNum (p : IO.Ref Placar) (t : DType) [NumT t] [CastT t .float64] (n : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp t n 300 na nb h
    let a : Expr (Exp t) t := col "a"
    let b : Expr (Exp t) t := col "b"
    let l : Expr (Exp t) t := .lit (some (valor t 2))
    let ver {u : DType} (op : String) (e : Expr (Exp t) u) := do
      let f := e.evalFn d
      for T in [1, 3, 16] do
        let c := e.evalColT d T
        confere p s!"contas {op} {nomeTipo t} {n} T={T} nulos={na},{nb}"
          ((List.finRange d.nrows).all fun i => (c.get i).map (bits u) == (f i).map (bits u))
    ver "+" (a + b); ver "-" (a - b); ver "*" (a * b); ver "/" (a.truediv b); ver "neg" (-a)
    ver "+ literal" (a + l); ver "literal -" (l - b); ver "* literal" (a * l); ver "literal /" (l.truediv b)
    ver "a - b * literal" (a - b * l); ver "(a + literal) * b" ((a + l) * b); ver "cast" (a.cast .float64)

def testaExprs (p : IO.Ref Placar) : IO Unit := do
  for (n, na, nb) in [(65536 + 77, true, true), (131072 + 9, false, true), (140003, false, false)] do
    testaBlocosNum p .int32 n na nb
    testaBlocosNum p .int8 n na nb
    testaBlocosNum p .int16 n na nb
    testaBlocosNum p .uint8 n na nb
    testaBlocosNum p .uint16 n na nb
    testaBlocosNum p .uint32 n na nb
    testaBlocosNum p .uint64 n na nb
    testaBlocosNum p .int64 n na nb
    testaBlocosNum p .float64 n na nb
  testaSelBuf p
  for nulos in [false, true] do
    for n in [1, 8, 29] do
      for t in tipos do testaTrecho p t n nulos
  for (n, na, nb) in [(0, true, true), (65537, false, false), (65536 + 77, true, true)] do
    testaBlocos p .bool n na nb
    testaBlocos p .int32 n na nb
    testaBlocos p .int8 n na nb
    testaBlocos p .int16 n na nb
    testaBlocos p .uint8 n na nb
    testaBlocos p .uint16 n na nb
    testaBlocos p .uint32 n na nb
    testaBlocos p .uint64 n na nb
    testaBlocos p .int64 n na nb
    testaBlocos p .float64 n na nb
    testaBlocos p .float32 n na nb
    testaBlocos p .timestamp n na nb
    testaBlocos p .timestampNs n na nb
    testaBlocos p .date n na nb
    testaBlocos p .utf8 n na nb
  for (n, m) in [(0, 1), (1, 1), (7, 9), (8, 9), (9, 9), (65, 3), (600, 40)] do
    for (na, nb) in [(false, false), (true, false), (false, true), (true, true)] do
      testaExpr p .bool n m na nb
      testaExpr p .int32 n m na nb
      testaExpr p .int8 n m na nb
      testaExpr p .int16 n m na nb
      testaExpr p .uint8 n m na nb
      testaExpr p .uint16 n m na nb
      testaExpr p .uint32 n m na nb
      testaExpr p .uint64 n m na nb
      testaExpr p .int64 n m na nb
      testaExpr p .float64 n m na nb
      testaExpr p .float32 n m na nb
      testaExpr p .timestamp n m na nb
      testaExpr p .timestampNs n m na nb
      testaExpr p .date n m na nb
      testaExpr p .utf8 n m na nb
      testaNumExpr p .int32 n m na nb
      testaNumExpr p .int8 n m na nb
      testaNumExpr p .int16 n m na nb
      testaNumExpr p .uint8 n m na nb
      testaNumExpr p .uint16 n m na nb
      testaNumExpr p .uint32 n m na nb
      testaNumExpr p .uint64 n m na nb
      testaNumExpr p .int64 n m na nb
      testaNumExpr p .float64 n m na nb
      if h : n * 8 < USize.size then
        let d := frameExp .float64 n m na nb h
        let a : Expr (Exp .float64) .float64 := col "a"
        for (op, e) in [("sqrt", a.sqrt), ("log", a.log), ("exp", a.exp), ("round", a.round),
            ("round 2", a.round 2), ("round 400", a.round 400), ("round longe", a.round 0 .halfAwayFromZero), ("round 1 longe", a.round 1 .halfAwayFromZero),
            ("floor", a.floor), ("abs", a.abs),
            ("ceil", a.ceil), ("truncate", a.truncate), ("cbrt", a.cbrt), ("sign", a.sign), ("fill_nan", a.fillNan 9.0)] do
          confere p s!"expressão {op} {n}" (colIgual d e)
        for (op, e) in [("is_nan", a.isNan), ("is_finite", a.isFinite), ("is_infinite", a.isInfinite), ("is_not_nan", a.isNotNan)] do
          confere p s!"expressão {op} {n}" (colIgual d e)
        confere p s!"expressão sign int64 {n}" (colIgual (frameExp .int64 n m na nb h) (col "a" : Expr (Exp .int64) .int64).sign)
        confere p s!"expressão sign int32 {n}" (colIgual (frameExp .int32 n m na nb h) (col "a" : Expr (Exp .int32) .int32).sign)
        let e := frameExp .bool n m na nb h
        confere p s!"expressão abs int64 {n}" (colIgual (frameExp .int64 n m na nb h) (col "a" : Expr (Exp .int64) .int64).abs)
        confere p s!"expressão abs int32 {n}" (colIgual (frameExp .int32 n m na nb h) (col "a" : Expr (Exp .int32) .int32).abs)
        confere p s!"expressão cast bool {n}" (colIgual e ((col "a" : Expr (Exp .bool) .bool).cast .int64))
  if h : 70000 * 8 < USize.size then
    let d := frameExp .float64 70000 300 true true h
    let a : Expr (Exp .float64) .float64 := col "a"
    let b : Expr (Exp .float64) .float64 := col "b"
    confere p "expressão 70000" (colIgual d (.cond (a.lt b &&& a.ne b) (a - b * a) (b.fillNull a)))
    for T in [1, 3, 16] do
      confere p s!"filter 70000 T={T}" (tudoIgual (d.filterE (a.lt b ||| b.isNull) T).toRows (d.toRows.filter (a.lt b ||| b.isNull).holds))

/-- `evalColT` contra `evalFn`, com 1, 3 e 16 tarefas. -/
def colIgualT {σ : Schema} {t : DType} (d : DataFrame σ) (e : Expr σ t) : Bool :=
  let f := e.evalFn d
  [1, 3, 16].all fun T =>
    let c := e.evalColT d T
    (List.finRange d.nrows).all fun i => (c.get i).map (bits t) == (f i).map (bits t)

/-- `%`, `tdiv`, `floorMod` e `floorDiv` pelos kernels contra a definição, e contra as contas de `Int`: todos os pares de valores de borda, divisor zero numa linha só, em todas ou em nenhuma,
e literais dos dois lados. -/
def testaRestoDivisao (p : IO.Ref Placar) (t : DType) [IntT t] (de : Int → t.Val) (menor maior : Int) : IO Unit := do
  -- os valores em volta de `2 ^ 31` são o limite da divisão por multiplicação (`Compute/DivConst.lean`)
  let vs : Array Int := #[menor, menor + 1, -8, -7, -2, -1, 0, 1, 2, 3, 7, 8, maior - 1, maior, -1000003, 641, 65536,
    -2 ^ 32, -2 ^ 31 - 1, -2 ^ 31, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32 + 7].filter fun v => menor ≤ v && v ≤ maior
  let k := vs.size
  let com (nome : String) (n : Nat) (f : Nat → Option Int × Option Int) : IO Unit := do
    if h : n * 8 < USize.size then
      let d : DataFrame [("a", t), ("b", t)] := ⟨n, .cons "a" (Column.ofFn n (fun i => (f i).1.map de) h) (.cons "b" (Column.ofFn n (fun i => (f i).2.map de) h) .nil), h⟩
      let a : Expr [("a", t), ("b", t)] t := col "a"
      let b : Expr [("a", t), ("b", t)] t := col "b"
      let um (rot : String) (x y : Expr [("a", t), ("b", t)] t) : IO Unit := do
        confere p s!"resto {nomeTipo t} {nome} {rot}" (colIgual d (x % y) && colIgualT d (x % y))
        confere p s!"divisão {nomeTipo t} {nome} {rot}" (colIgual d (x.tdiv y) && colIgualT d (x.tdiv y))
        confere p s!"resto para baixo {nomeTipo t} {nome} {rot}" (colIgual d (x.floorMod y) && colIgualT d (x.floorMod y))
        confere p s!"divisão para baixo {nomeTipo t} {nome} {rot}" (colIgual d (x.floorDiv y) && colIgualT d (x.floorDiv y))
        let contas : List (String × Expr [("a", t), ("b", t)] t × (Int → Int → Int)) :=
          [("tdiv", x.tdiv y, Int.tdiv), ("%", x % y, Int.tmod), ("floorDiv", x.floorDiv y, Int.fdiv), ("floorMod", x.floorMod y, Int.fmod)]
        for (op, e, f) in contas do
          let (cx, cy, ce) := (x.evalColT d 1, y.evalColT d 1, e.evalColT d 1)
          confere p s!"{op} como em Int {nomeTipo t} {nome} {rot}" ((List.finRange n).all fun i =>
            (ce.get i).map IntT.toInt == match cx.get i, cy.get i with
              | some u, some v =>
                let (u, v) := (IntT.toInt u, IntT.toInt v)
                -- `minValue` por `-1` não cabe e dá a volta
                if v == 0 then none else some (if u == menor && v == -1 && (op == "tdiv" || op == "floorDiv") then menor else f u v)
              | _, _ => none)
      um "a, b" a b
      um "b, a" b a
      um "a, nulo" a (.lit none)
      um "nulo, b" (.lit none) b
      if n < 3000 then
        um "nulo, zero" (.lit none) (.lit (some (de 0)))
        for v in vs do
          um s!"a, {v}" a (.lit (some (de v)))
          um s!"{v}, b" (.lit (some (de v))) b
          um s!"{v}, 3" (.lit (some (de v))) (.lit (some (de 3)))
  let par (i : Nat) : Int × Int := (vs[i / k % k]!, vs[i % k]!)
  com "pares" (k * k) fun i => (some (par i).1, some (par i).2)
  com "pares com nulos" (k * k * 3) fun i => (if i % 5 == 0 then none else some (par i).1, if i % 7 == 0 then none else some (par i).2)
  com "vazio" 0 fun _ => (none, none)
  com "sem zero" 140003 fun i => (some (Int.ofNat (mistura i 900 3) - 400), some (Int.ofNat (mistura i 50 5) + 1))
  com "um zero" 140003 fun i => (some (Int.ofNat (mistura i 900 3) - 400), some (if i == 100001 then 0 else 7))
  com "nulos e zeros" 140003 fun i => (if i % 11 == 3 then none else some (Int.ofNat (mistura i 900 3)), if i % 13 == 2 then none else some (Int.ofNat (mistura i 5 5) - 2))

/-- `minHorizontal`, `maxHorizontal` e `totalDays` pelos kernels contra a definição, em todas as formas de operandos, com 1 e mais tarefas. -/
def testaHorizontal (p : IO.Ref Placar) (t : DType) (n m : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp t n m na nb h
    let nome := s!"{nomeTipo t} {n} m={m} nulos={na},{nb}"
    let igual (op : String) {u : DType} (e : Expr (Exp t) u) : IO Unit := confere p s!"{op} {nome}" (colIgual d e && colIgualT d e)
    for (x, y) in formas (t := t) m do
      igual "min_horizontal" (DataFrame.minHorizontal [x, y])
      igual "max_horizontal" (DataFrame.maxHorizontal [x, y])
      igual "min_horizontal de três" (DataFrame.minHorizontal [y, x, col "a"])
      igual "max_horizontal de três" (DataFrame.maxHorizontal [y, x, col "b"])
    igual "min_horizontal de nenhuma" (DataFrame.minHorizontal ([] : List (Expr (Exp t) t)))

def testaDiasEntre (p : IO.Ref Placar) (n : Nat) (na nb : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d := frameExp .timestamp n 300 na nb h
    for (x, y) in formas (t := .timestamp) 5 do
      confere p s!"total_days {n} nulos={na},{nb}" (colIgual d (x - y).dt.totalDays && colIgualT d (x - y).dt.totalDays)

/-- `==` entre duas colunas de texto (`eqCols`) contra a definição: todos os pares de textos parecidos, de 0 a 20 bytes; só uma das
colunas em ASCII; nenhuma; bytes que não são UTF-8; posições fora do buffer ou em ordem trocada; e a forma em caixas. -/
def testaTextoColunas (p : IO.Ref Placar) : IO Unit := do
  let base := "abcdefghijklmnopqrst"
  let pre (k : Nat) : String := String.ofList (base.toList.take k)
  let troca (s : String) (k : Nat) : String := String.ofList (s.toList.set k 'Z')
  let ascii := ((List.range 21).map pre ++ [1, 7, 8, 9, 15, 16, 17, 20].flatMap (fun k => [0, k - 1].map (troca (pre k))) ++ ["\x00", "a\x00"]).toArray
  let outros := ascii ++ #["é", "abcdefgé", "�", "abc�", "😀", "abcdefg😀h"]
  let na := outros.size
  let um (nome : String) (xs ys : Array String) (rapido : Bool) : IO Unit := do
    let n := xs.size * ys.size
    if h : n * 8 < USize.size then
    if h4 : (n + 1) * Word.width UInt32 < USize.size then
      let a : Column .utf8 n := Column.ofFn n (fun i => if i.val % 17 == 5 then none else some xs[i.val / ys.size]!) h
      let b : Column .utf8 n := Column.ofFn n (fun i => if i.val % 19 == 3 then none else some ys[i.val % ys.size]!) h
      let sa : TextBuf n := buffers a.data h
      let com (f : Fin (n + 1) → Nat) (x : ByteArray) : Column .utf8 n := ⟨(.plain ⟨Buf.ofFn (n + 1) (fun i => UInt32.ofNat (f i)) h4, x, .unknown⟩ : StrBuf n), a.valid⟩
      let o (i : Fin (n + 1)) : Nat := (sa.offsets.get i).toNat
      let ruim (k : Nat) (v : UInt8) : ByteArray := (List.range sa.data.size).foldl (fun (x : ByteArray) i => if i % k == 0 then x.set! i v else x) sa.data
      let cols : List (String × Column .utf8 n) := [("normal", a), ("inválido F0", com o (ruim 5 0xF0)), ("sequência cortada", com o (ruim 7 0xC3)),
        ("além do fim", com (fun i => 2 * o i) sa.data), ("fora de ordem", com (fun i => if i.val % 3 == 0 then o i + 9 else o i) sa.data),
        ("buffer curto", com o (sa.data.extract 0 5)), ("caixas", ⟨(.boxed (Array.ofFn fun i => sa.load i) : StrBuf n), a.valid⟩)]
      for (rot, x) in cols do
        let d : DataFrame [("a", .utf8), ("b", .utf8)] := ⟨n, .cons "a" x (.cons "b" b .nil), h⟩
        let ea : Expr [("a", .utf8), ("b", .utf8)] .utf8 := col "a"
        let eb : Expr [("a", .utf8), ("b", .utf8)] .utf8 := col "b"
        confere p s!"texto a == b {nome} {rot}" (colIgual d (ea.eq eb))
        confere p s!"texto b == a {nome} {rot}" (colIgual d (eb.eq ea))
        confere p s!"texto a != b {nome} {rot}" (colIgual d (ea.ne eb))
        confere p s!"texto a == a {nome} {rot}" (colIgual d (ea.eq ea))
        if rot == "normal" then
          confere p s!"texto caminho {nome}" ((eqCols h a b).isSome == rapido && (eqCols h b a).isSome == rapido)
  um "ascii" ascii ascii true
  um "um ascii" ascii outros true
  um "outro ascii" outros ascii true
  um "nenhum ascii" outros outros false
  um "vazios" #["", ""] #["", ""] false
  let m := 140003
  if h : m * 8 < USize.size then
    for (nome, xs) in [("ascii", ascii), ("acentos", outros)] do
      let c (s : Nat) : Column .utf8 m := Column.ofFn m (fun i => if mistura i.val 13 s == 0 then none else some (xs[mistura i.val (if i.val < 70000 then 3 else na) (s + i.val % 2)]?.getD "fim")) h
      let d : DataFrame [("a", .utf8), ("b", .utf8)] := ⟨m, .cons "a" (c 4) (.cons "b" (c 5) .nil), h⟩
      let ea : Expr [("a", .utf8), ("b", .utf8)] .utf8 := col "a"
      confere p s!"texto a == b 140003 {nome}" (colIgual d (ea.eq (col "b")) && colIgualT d (ea.eq (col "b")))

/-- Escolha de linhas em paralelo (`Column.takeFn`, `Cols.takeFn`) contra a definição: linhas repetidas, fora de ordem e em
ordem, saídas em volta dos tamanhos de bloco (8192 linhas, e 65536 no texto) e do limite `takeWhole`. -/
def testaEscolha (p : IO.Ref Placar) : IO Unit := do
  for (n, m) in [(1, 0), (1, 20), (9, 8191), (40, 8192), (300, 8193), (70001, 8200), (5000, 65536), (70001, 65537), (3000, 131077),
      (90000, 262144), (270007, 262145), (1000, 270007)] do
    if hn : 0 < n then
    if h : n * 8 < USize.size then
    if hm : m * 8 < USize.size then
      let grande := 200000 < m
      for nulos in [false, true] do
        for (nome, idx) in [("misturadas", fun i => mistura i n 5), ("em ordem", fun i => i * n / (m + 1)), ("a última", fun _ => n - 1)] do
          let ix : Fin m → Fin n := fun i => ⟨idx i.val % n, Nat.mod_lt _ hn⟩
          for t in tipos do
            let c := coluna t n 300 3 nulos h
            for T in (if grande then [16] else [1, 2, 16]) do
              let r := c.takeFn ix hm T
              confere p s!"escolha {nomeTipo t} {nome} {n}→{m} T={T} nulos={nulos}"
                ((List.finRange m).all fun i => (r.get i).map (bits t) == (c.get (ix i)).map (bits t))
          if nome == "misturadas" then
            let d := esq .float64 n 300 4 nulos h
            for T in [1, 3, 16] do
              let r := d.takeFn ix hm T
              confere p s!"escolha do dataframe {n}→{m} T={T}" ((List.finRange m).all fun i => linhaIgual (r.row i) (d.row (ix i)))
  -- texto que não é UTF-8, e a forma em caixas
  let n := 70000
  if h : n * 8 < USize.size then
    let c := coluna .utf8 n 300 3 true h
    let sb : TextBuf n := buffers c.data h
    let ruim := (List.range sb.data.size).foldl (fun (b : ByteArray) i => if i % 7 == 0 then b.set! i 0xF0 else b) sb.data
    for (nome, x) in [("inválido", (⟨(.plain ⟨sb.offsets, ruim, .unknown⟩ : StrBuf n), c.valid⟩ : Column .utf8 n)),
        ("buffer curto", ⟨(.plain ⟨sb.offsets, sb.data.extract 0 1000, .unknown⟩ : StrBuf n), c.valid⟩),
        ("caixas", ⟨(.boxed (Array.ofFn fun i => sb.load i) : StrBuf n), c.valid⟩)] do
      for T in [1, 16] do
        let ix : Fin n → Fin n := fun i => ⟨mistura i.val n 8 % n, Nat.mod_lt _ (by decide)⟩
        let r := x.takeFn ix h T
        confere p s!"escolha texto {nome} T={T}" ((List.finRange n).all fun i => r.get i == x.get (ix i))

/-- `slice`, `head'` e `tail` de frames com texto, inteiros e `float64`, com e sem nulos, contra `drop` e `take` das linhas:
começos e tamanhos em volta de 8, além do fim e vazios. -/
def testaFatias (p : IO.Ref Placar) (n : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let df : DataFrame [("s", .utf8), ("i", .int64), ("f", .float64), ("b", .bool)] :=
      ⟨n, .cons "s" (coluna .utf8 n 30 3 nulos h) (.cons "i" (coluna .int64 n 50 1 nulos h)
        (.cons "f" (coluna .float64 n 40 5 nulos h) (.cons "b" (coluna .bool n 2 7 nulos h) .nil))), h⟩
    let ls := df.toRows
    for o in [0, 1, 7, 8, 9, n / 2, n - 1, n, n + 5] do
      for len in [0, 1, 8, 9, 63, n / 3, n, n + 1] do
        confere p s!"slice {o} {len} n={n} nulos={nulos}" (tudoIgual (df.slice o len).toRows ((ls.drop o).take len))
    for k in [0, 1, 5, n - 1, n, n + 2] do
      confere p s!"head' {k} n={n} nulos={nulos}" (tudoIgual (df.head' k).toRows (ls.take k))
      confere p s!"tail {k} n={n} nulos={nulos}" (tudoIgual (df.tail k).toRows (ls.drop (n - k)))

/-- Comparação de textos pelos bytes contra a definição: prefixos comuns de vários tamanhos, textos vazios,
bytes fora de UTF-8 e linhas que cortam um caractere ao meio (nessas, o valor é o texto decodificado). -/
def testaTextoBytes (p : IO.Ref Placar) (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
  if h4 : (n + 1) * Word.width UInt32 < USize.size then
    let letras := #['a', '\x00', 'b', 'Z', '@', 'é', '😀', '\x7f', 'É']
    let texto (ascii : Bool) (i : Nat) : String :=
      String.ofList ((List.range (mistura i 27 3)).map fun k =>
        if k < mistura i 20 5 then 'a' else letras[mistura (i * 31 + k) (if ascii then 5 else 9) 9]!)
    let coluna (ascii : Bool) (s : Nat) : Column .utf8 n :=
      Column.ofFn n (fun i => if mistura i.val 7 s == 0 then none else some (texto ascii (i.val / 2 * 2 + s * (i.val % 2)))) h
    let estraga (c : Column .utf8 n) : Column .utf8 n :=
      let sb : TextBuf n := buffers c.data h
      let bytes := (List.range sb.data.size).foldl (fun (b : ByteArray) i => if i % 5 == 0 then b.set! i 0xF0 else b) sb.data
      ⟨(.plain ⟨sb.offsets, bytes, .unknown⟩ : StrBuf n), c.valid⟩
    -- buffer válido, mas com linhas de tamanho fixo que não respeitam os caracteres
    let corta (c : Column .utf8 n) : Column .utf8 n :=
      let sb : TextBuf n := buffers c.data h
      ⟨(.plain ⟨Buf.ofFn (n + 1) (fun i => UInt32.ofNat (min (3 * i.val) sb.data.size)) h4, sb.data, .unknown⟩ : StrBuf n), c.valid⟩
    let caixa (c : Column .utf8 n) : Column .utf8 n :=
      let sb : TextBuf n := buffers c.data h
      ⟨(.boxed (Array.ofFn fun i => sb.load i) : StrBuf n), c.valid⟩
    let x := coluna false 0
    let y := coluna false 1
    let pares := [("ascii", coluna true 0, coluna true 1), ("válido", x, y), ("inválido", estraga x, estraga y), ("misto", x, estraga y),
      ("cortado", corta x, corta y), ("caixas", caixa x, y)]
    for (nome, c, _) in pares do
      for q in [0:n / 8 + 1] do
        for len in [0, 1, 9, n - 8 * q] do
          if hl : 8 * q + len ≤ n then
            let d := c.slice q len hl
            confere p s!"trecho texto {nome} {n} q={q} len={len}" ((List.finRange len).all fun i => d.get i == c.get ⟨8 * q + i.val, by omega⟩)
    for (nome, a, b) in pares do
      let d : DataFrame (Exp .utf8) := ⟨n, .cons "a" a (.cons "b" b
        (.cons "p" (Column.ofFn n (fun _ => none) h) (.cons "q" (Column.ofFn n (fun _ => none) h) .nil))), h⟩
      let ea : Expr (Exp .utf8) .utf8 := col "a"
      let eb : Expr (Exp .utf8) .utf8 := col "b"
      let lits : List (Expr (Exp .utf8) .utf8) := ["", "a", "aaaaaaaa", "aaaaaaaaaaaaaaaaé", "é", "\uFFFD"].map fun t => .lit (some t)
      for (u, v) in [(ea, eb), (eb, ea), (ea, ea)] ++ lits.flatMap (fun l => [(ea, l), (l, eb)]) do
        for (op, e) in [("==", u.eq v), ("!=", u.ne v), ("<", u.lt v), ("<=", u.le v), (">", u.gt v), (">=", u.ge v)] do
          confere p s!"texto {op} {nome} n={n}" (colIgual d e)
      let t? := StrBuf.text? a.data
      let modo := t?.bind (·.mode)
      if 9 < n then confere p s!"caminho dos bytes {nome}" (modo == match nome with
        | "ascii" => some true
        | "válido" | "misto" | "cortado" => some false
        | _ => none)
      confere p s!"str.len_chars {nome} n={n}" (colIgual d ea.str.lenChars)
      confere p s!"str.len_bytes {nome} n={n}" (colIgual d ea.str.lenBytes)
      confere p s!"str.to_lowercase {nome} n={n}" (colIgual d ea.str.toLowercase)
      confere p s!"str.to_uppercase {nome} n={n}" (colIgual d ea.str.toUppercase)
      if 9 < n then confere p s!"to_uppercase pelos bytes {nome}" ((t?.bind (StrKern.upper? · h)).isSome == (modo.isSome && nome != "cortado"))
      if 9 < n then confere p s!"to_lowercase pelos bytes {nome}" ((t?.bind (StrKern.lower? · h)).isSome == (modo.isSome && nome != "cortado"))
      for t in ["", "a", "aa", "é", "Z@", "aaaaaaaaa", "aaaaaaaaaaaaaaaaé", "\x00b", "😀", "\uFFFD"] do
        confere p s!"str.starts_with {nome} n={n}" (colIgual d (ea.str.startsWith t))
        confere p s!"str.ends_with {nome} n={n}" (colIgual d (ea.str.endsWith t))
        confere p s!"str.contains {nome} n={n}" (colIgual d (ea.str.contains t))
      for o in [0, 1, 5, 26, 30, -1, -4, -26, -40, 2 ^ 70, -(2 ^ 70)] do
        for l in (if n < 100 then [none, some 0, some 1, some 7, some 30, some (2 ^ 70)] else [none, some 7]) do
          confere p s!"str.slice {o} {l} {nome} n={n}" (colIgual d (ea.str.slice o l))
      for t in ["", "a", "aa", "é", "Z@", "aaaaaaaaa", "\x00b", "😀", "\uFFFD"] do
        for v in ["", "a", "é-é", t ++ t] do
          confere p s!"str.replace_all {nome} n={n}" (colIgual d (ea.str.replaceAll t v))
          for k in [-1, 0, 1, 3] do
            confere p s!"str.replace {k} {nome} n={n}" (colIgual d (ea.str.replace t v k))
      for t in [none, some "", some "a", some "bZa", some "é", some "a😀éb\uFFFD", some "\x00\x7fÉa"] do
        confere p s!"str.strip_chars {nome} n={n}" (colIgual d (ea.str.stripChars t))
        confere p s!"str.strip_chars_start {nome} n={n}" (colIgual d (ea.str.stripCharsStart t))
        confere p s!"str.strip_chars_end {nome} n={n}" (colIgual d (ea.str.stripCharsEnd t))
      for t in ["", "a", "aa", "é", "aaaaaaaaa", "\x00b", "😀", "\uFFFD"] do
        confere p s!"str.strip_prefix {nome} n={n}" (colIgual d (ea.str.stripPrefix t))
        confere p s!"str.strip_suffix {nome} n={n}" (colIgual d (ea.str.stripSuffix t))
      for o in [0, 1, 5, 26, 30, -1, -4, -26, -40, 2 ^ 70, -(2 ^ 70)] do
        confere p s!"str.head {o} {nome} n={n}" (colIgual d (ea.str.head o))
        confere p s!"str.tail {o} {nome} n={n}" (colIgual d (ea.str.tail o))
      if nome == "ascii" || nome == "válido" then
        confere p "replace pelos bytes" (t?.bind (StrKern.replace? "a".toByteArray "bc".toByteArray false 0 (by decide) · h)).isSome
        confere p "strip pelos bytes" (t?.bind ((StrKern.strip StrExpr.spaces true true).col? · h)).isSome
        confere p "slice pelos bytes" (t?.bind (StrKern.slice? (-4) (some 2) · h)).isSome

/-- `coluna == literal` pelos bytes (`textEqLitK`) contra a definição: literais de 1 a 20 bytes e textos que diferem deles em um
byte só, no tamanho ou num zero no fim; bytes que não são UTF-8; linhas no fim do buffer; posições fora dele ou em
ordem trocada; e a forma em caixas. -/
def testaTextoLiteral (p : IO.Ref Placar) : IO Unit := do
  let base := "abcdefghijklmnopqrst"
  let pre (k : Nat) : String := String.ofList (base.toList.take k)
  let lits := ((List.range 21).map pre) ++ ["\x00", "a\x00", "abcdefgh\x00", "é", "abcdefgé", "\uFFFD", "abc\uFFFD", "😀", "abcdefg😀h"]
  let troca (s : String) (k : Nat) : String := String.ofList (s.toList.set k 'Z')
  let textos := (lits ++ (List.range 21).flatMap (fun k => (List.range k).map (troca (pre k))) ++ lits.map (· ++ "\x00") ++ lits.map ("\x00" ++ ·)).toArray
  let n := textos.size
  if h : n * 8 < USize.size then
  if h4 : (n + 1) * Word.width UInt32 < USize.size then
    let c : Column .utf8 n := Column.ofFn n (fun i => if i.val % 11 == 10 then none else some textos[i]) h
    let sb : TextBuf n := buffers c.data h
    let sz := sb.data.size
    let ruim (k : Nat) (v : UInt8) : ByteArray := (List.range sz).foldl (fun (b : ByteArray) i => if i % k == 0 then b.set! i v else b) sb.data
    let com (f : Fin (n + 1) → Nat) (b : ByteArray) : Column .utf8 n := ⟨(.plain ⟨Buf.ofFn (n + 1) (fun i => UInt32.ofNat (f i)) h4, b, .unknown⟩ : StrBuf n), c.valid⟩
    let o (i : Fin (n + 1)) : Nat := (sb.offsets.get i).toNat
    let cols : List (String × Bool × Column .utf8 n) := [("normal", true, c), ("inválido F0", true, com o (ruim 5 0xF0)), ("inválido 80", true, com o (ruim 9 0x80)),
      ("sequência cortada", true, com o (ruim 7 0xC3)), ("além do fim", true, com (fun i => 2 * o i) sb.data),
      ("fora de ordem", true, com (fun i => if i.val % 3 == 0 then o i + 9 else o i) sb.data),
      ("uma posição", true, com (fun _ => 3) sb.data), ("buffer curto", false, com o (sb.data.extract 0 5)), ("buffer vazio", false, com o .empty),
      ("caixas", false, ⟨(.boxed (Array.ofFn fun i => sb.load i) : StrBuf n), c.valid⟩)]
    for (nome, rapido, x) in cols do
      let d : DataFrame (Exp .utf8) := ⟨n, .cons "a" x (.cons "b" c
        (.cons "p" (Column.ofFn n (fun _ => none) h) (.cons "q" (Column.ofFn n (fun _ => none) h) .nil))), h⟩
      let a : Expr (Exp .utf8) .utf8 := col "a"
      for t in lits do
        let l : Expr (Exp .utf8) .utf8 := .lit (some t)
        confere p s!"literal {nome} a == {t.length}" (colIgual d (a.eq l))
        confere p s!"literal {nome} {t.length} == a" (colIgual d (l.eq a))
        confere p s!"literal {nome} a != {t.length}" (colIgual d (a.ne l))
        confere p s!"literal {nome} isIn {t.length}" (colIgual d (a.isIn [t, "abcdefghi", "é"]))
        -- o literal vazio e o que tem U+FFFD ficam no caminho geral
        confere p s!"literal {nome} caminho {t.length}" ((litCol h x t).isSome == (rapido && t != "" && !t.toList.contains '\uFFFD'))
  -- vários blocos e trechos que começam no meio da coluna
  let m := 140003
  if h : m * 8 < USize.size then
    let c : Column .utf8 m := Column.ofFn m (fun i => if mistura i.val 13 1 == 0 then none else some (pre (mistura i.val 21 4))) h
    let d : DataFrame [("s", .utf8)] := ⟨m, .cons "s" c .nil, h⟩
    let s : Expr [("s", .utf8)] .utf8 := col "s"
    for t in ["a", pre 8, pre 9, pre 16, pre 20, "zzz"] do
      confere p s!"literal 140003 {t.length}" (colIgual d (s.eq (.lit (some t))))
      for T in [1, 3, 16] do
        confere p s!"filtro literal 140003 {t.length} T={T}" (tudoIgual (d.filterE (s.eq (.lit (some t))) T).toRows (d.toRows.filter (s.eq (.lit (some t))).holds))

/-- `group_by` de duas e três chaves inteiras, pela tabela dos pares ou por hash, contra o caminho por hash em série. Os valores `float64`
têm tamanhos bem diferentes: a soma muda se os blocos forem outros. -/
def testaVariasChaves (p : IO.Ref Placar) (n ma mb : Nat) (passo : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let nulo (i s : Nat) := nulos && mistura i 6 s == 0
    let a : Column .int64 n := Column.ofFn n (fun i => if nulo i 1 then none else some (Int64.minValue + Int64.ofNat (mistura i ma 3 * passo))) h
    let b : Column .int32 n := Column.ofFn n (fun i => if nulo i 2 then none else some (Int32.ofNat (mistura i mb 9) - 2)) h
    let d : Column .bool n := Column.ofFn n (fun i => if nulo i 5 then none else some (mistura i 2 7 == 0)) h
    let x : Column .float64 n := Column.ofFn n (fun i => if nulo i 8 then none else some (Float.ofNat (mistura i 1000 5) * (if i.val % 3 == 0 then 1e17 else 0.1))) h
    let df : DataFrame [("a", .int64), ("b", .int32), ("d", .bool), ("x", .float64)] := ⟨n, .cons "a" a (.cons "b" b (.cons "d" d (.cons "x" x .nil))), h⟩
    let nome := s!"várias chaves n={n} {ma}x{mb} passo={passo} nulos={nulos}"
    let um {κ ρ : Schema} (rot : String) (g : GroupBy _ κ) [SAppend κ [("n", .int64), ("s", .float64), ("m", .int32), ("u", .int64), ("e", .float64)] ρ] : IO Unit := do
      let as : Aggs [("a", .int64), ("b", .int32), ("d", .bool), ("x", .float64)] [("n", .int64), ("s", .float64), ("m", .int32), ("u", .int64), ("e", .float64)] :=
        .cons "n" len (.cons "s" (col "x").sum (.cons "m" (col "b").max (.cons "u" (col "a").nUnique (.cons "e" (col "x").std .nil))))
      let ref := (g.aggHash as).1.toRows
      for T in [1, 3, 16] do confere p s!"{nome} {rot} T={T}" (tudoIgual (g.agg as T).toRows ref)
      let r := firstRows g.keyCols g.df.small 1
      for T in [1, 3, 16] do
        for cru in [true, false] do
          if let some q := Parts.ofCols? g.keyCols g.df.small T cru then
            confere p s!"{nome} {rot} números cru={cru} T={T}" (q.1.firsts g.df.small T == r)
            unless cru do confere p s!"{nome} {rot} só os usados T={T}" (q.1.ng == r.size)
    um "a, b" (df.groupBy ["a", "b"])
    um "b, d" (df.groupBy ["b", "d"])
    um "d, b, a" (df.groupBy ["d", "b", "a"])

/-- As trocas de unidade por coluna contra a definição, e o `.dt` de `timestampMs` e `timestampNs`. -/
def testaInstantes (p : IO.Ref Placar) (t : DType) (perSec : Int) (mk : Int64 → t.Val) : IO Unit := do
  let dia : Int := 86400 * perSec
  let perto (xs : List Int) : List Int := xs.flatMap fun x => [x - dia, x - 1, x, x + 1, x + dia]
  let limites : List Int := [0, 1000, -1000, 1000000, -1000000, 2 ^ 63 - 1, -(2 ^ 63), 2 ^ 62, -(2 ^ 62), 8640000000000000, -8640000000000000,
    9223372036854775, -9223372036854775, 9223372036854, -9223372036854, 185542587187199999, -185542587187200000, -9223286400000000000]
  let viradas := [1, 1677, 1678, 1900, 1969, 1970, 2000, 2023, 2024, 2261, 2262, 9999, -400].flatMap fun y =>
    [(1, 1), (2, 28), (3, 1), (12, 31)].map fun (m, d) => Timestamp.daysOf y m d * dia
  let meses := (List.range 300).map fun (i : Nat) => (Timestamp.daysOf 1900 1 1 + 137 * i) * dia + 7919 * i * 1000003 % dia
  let todas := ((perto limites ++ perto viradas ++ meses).filter fun x => -(2 ^ 63) ≤ x && x < 2 ^ 63).toArray
  let comuns := todas.filter fun x => Timestamp.daysOf 1700 1 1 * dia ≤ x && x ≤ Timestamp.daysOf 2200 1 1 * dia
  for (nome, xs) in [("todas", todas), ("comuns", comuns), ("uma", todas.extract 0 1), ("nenhuma", #[])] do
    if h : xs.size * 8 < USize.size then
      let nome := s!"{nomeTipo t} {nome}"
      let c : Column t xs.size := Column.ofFn xs.size (fun i => if mistura i.val 9 1 == 0 then none else some (mk (Int64.ofInt xs[i]))) h
      let d : DataFrame [("t", t)] := ⟨xs.size, .cons "t" c .nil, h⟩
      match t, d with
      | .timestamp, d =>
        let e : Expr [("t", .timestamp)] .timestamp := col "t"
        confere p s!"cast ms {nome}" (colIgual d (e.cast .timestampMs))
        confere p s!"cast ns {nome}" (colIgual d (e.cast .timestampNs))
        confere p s!"cast time {nome}" (colIgual d (e.cast .time) && colIgual d e.dt.time)
      | .timestampMs, d =>
        let e : Expr [("t", .timestampMs)] .timestampMs := col "t"
        confere p s!"cast us {nome}" (colIgual d (e.cast .timestamp))
        confere p s!"cast ns {nome}" (colIgual d (e.cast .timestampNs))
        instante d e nome
      | .timestampNs, d =>
        let e : Expr [("t", .timestampNs)] .timestampNs := col "t"
        confere p s!"cast us {nome}" (colIgual d (e.cast .timestamp))
        confere p s!"cast ms {nome}" (colIgual d (e.cast .timestampMs))
        instante d e nome
      | _, _ => pure ()
where
  instante {t : DType} {u : TimeUnit} [InstantT t u] [CastT t .date] [TimeT t] [CastT t .time] (d : DataFrame [("t", t)]) (e : Expr [("t", t)] t) (nome : String) : IO Unit := do
    let x : InstantExpr t _ := ⟨e⟩
    for (op, f) in [("year", x.year), ("quarter", x.quarter), ("month", x.month), ("day", x.day), ("ordinal_day", x.ordinalDay), ("weekday", x.weekday),
        ("hour", x.hour), ("minute", x.minute), ("second", x.second), ("millisecond", x.millisecond), ("microsecond", x.microsecond),
        ("nanosecond", x.nanosecond)] do
      confere p s!"dt.{op} {nome}" (colIgual d f)
    for k in [0, 1, 2, 3, 7, 12, 90, 1500, 12001, 10 ^ 13, 2 ^ 70] do
      for ev in [Timestamp.Every.us k, .ms k, .s k, .m k, .h k, .d k, .w k, .mo k, .q k, .y k] do
        confere p s!"dt.truncate {ev.toStr} {nome}" (colIgual d (x.truncate ev))
    confere p s!"dt.date {nome}" (colIgual d x.date)
    confere p s!"dt.time {nome}" (colIgual d x.time && colIgual d (e.cast .time))
    confere p s!"separar e juntar {nome}" (d.toRows.all fun r => (x.date.eval r).isNone || ((x.date.dt.combine x.time t).eval r == e.eval r))
    confere p s!"cast date {nome}" (colIgual d (e.cast .date))
    confere p s!"total_days {nome}" (colIgual d (InstantDuration.mk e (x.truncate (.mo 1))).dt.totalDays)

/-- `.dt` por coluna contra a definição: um dia de cada mês e as viradas de ano e de século, datas antes de
1970, os extremos de `Int64` e os limites a partir dos quais `truncate` volta ao cálculo valor a valor. -/
def testaDatas (p : IO.Ref Placar) : IO Unit := do
  let dia : Int := 86400000000
  let limites : List Int := [0, 2 ^ 63 - 1, -(2 ^ 63), 2 ^ 62, -(2 ^ 62), 8640000000000000000, -8640000000000000000]
  let perto (xs : List Int) : List Int := xs.flatMap fun x => [x - dia, x - 1, x, x + 1, x + dia]
  let viradas := [1, 4, 100, 400, 1600, 1899, 1900, 1969, 1970, 1999, 2000, 2023, 2024, 2100, 9999, -1, -4, -400, -5000].flatMap fun y =>
    [(1, 1), (2, 28), (3, 1), (12, 31)].map fun (m, d) => Timestamp.daysOf y m d * dia
  let meses := (List.range 400).map fun (i : Nat) => (Timestamp.daysOf 1900 1 1 + 137 * i) * dia + 7919 * i * 1000003
  let todas := ((perto limites ++ perto viradas ++ meses).filter fun x => -(2 ^ 63) ≤ x && x < 2 ^ 63).toArray
  -- a primeira leva tem os extremos; a segunda fica dentro dos limites e usa o caminho rápido
  for (nome, xs) in [("todas", todas), ("comuns", todas.filter fun x => -(2 ^ 62) ≤ x && x ≤ 2 ^ 62), ("uma", todas.extract 0 1), ("nenhuma", #[])] do
    if h : xs.size * 8 < USize.size then
      let c : Column .timestamp xs.size := Column.ofFn xs.size (fun i => if mistura i.val 9 1 == 0 then none else some ⟨Int64.ofInt xs[i]⟩) h
      let d : DataFrame [("t", .timestamp)] := ⟨xs.size, .cons "t" c .nil, h⟩
      let t : Expr [("t", .timestamp)] .timestamp := col "t"
      for (op, e) in [("hour", t.dt.hour), ("weekday", t.dt.weekday), ("day", t.dt.day), ("month", t.dt.month), ("year", t.dt.year),
          ("minute", t.dt.minute), ("second", t.dt.second), ("millisecond", t.dt.millisecond), ("microsecond", t.dt.microsecond), ("nanosecond", t.dt.nanosecond),
          ("quarter", t.dt.quarter), ("ordinal_day", t.dt.ordinalDay)] do
        confere p s!"dt.{op} {nome}" (colIgual d e)
      for k in [0, 1, 2, 3, 5, 7, 12, 90, 1000, 12001, 10 ^ 13, 2 ^ 70] do
        for e in [Timestamp.Every.us k, .ms k, .s k, .m k, .h k, .d k, .w k, .mo k, .q k, .y k] do
          confere p s!"dt.truncate {e.toStr} {nome}" (colIgual d (t.dt.truncate e))
      confere p s!"dt.date {nome}" (colIgual d t.dt.date)
      confere p s!"cast[date] {nome}" (colIgual d (t.cast .date))
  testaInstantes p .timestampMs 1000 fun x => ⟨x⟩
  testaInstantes p .timestampNs 1000000000 fun x => ⟨x⟩
  testaInstantes p .timestamp 1000000 fun x => ⟨x⟩
  -- horas: o dia todo de passo em passo, as viradas, e números que não são hora do dia
  let um : Int := 86400000000000
  let horas := ((List.range 500).map (fun (i : Nat) => (i : Int) * 172800000007) ++ (List.range 25).flatMap (fun (h : Nat) => [(h : Int) * 3600000000000 - 1, h * 3600000000000]) ++
    [1, 999, 1000, um - 1, um, -1, -um, 2 ^ 63 - 1, -(2 ^ 63)]).toArray
  for (nome, xs) in [("todas", horas), ("do dia", horas.filter fun x => 0 ≤ x && x < um), ("nenhuma", #[])] do
    if h : xs.size * 8 < USize.size then
      let nulo (i k : Nat) : Bool := mistura i k 1 == 0
      let c : Column .time xs.size := Column.ofFn xs.size (fun i => if nulo i.val 9 then none else some ⟨Int64.ofInt xs[i]⟩) h
      let n : Column .int64 xs.size := Column.ofFn xs.size (fun i => if nulo i.val 8 then none else some (Int64.ofInt xs[i])) h
      let dd : Column .date xs.size := Column.ofFn xs.size (fun i => if nulo i.val 7 then none else some ⟨Int32.ofInt (xs[i] % 200000 - 100000)⟩) h
      let d : DataFrame [("t", .time), ("n", .int64), ("d", .date)] := ⟨xs.size, .cons "t" c (.cons "n" n (.cons "d" dd .nil)), h⟩
      let t : Expr [("t", .time), ("n", .int64), ("d", .date)] .time := col "t"
      let n : Expr [("t", .time), ("n", .int64), ("d", .date)] .int64 := col "n"
      let dia : Expr [("t", .time), ("n", .int64), ("d", .date)] .date := col "d"
      for (op, e) in [("hour", t.dt.hour), ("minute", t.dt.minute), ("second", t.dt.second), ("millisecond", t.dt.millisecond),
          ("microsecond", t.dt.microsecond), ("nanosecond", t.dt.nanosecond)] do
        confere p s!"time.{op} {nome}" (colIgual d e)
      confere p s!"cast[int64] de time {nome}" (colIgual d (t.cast .int64))
      confere p s!"cast[time] de int64 {nome}" (colIgual d (n.cast .time))
      confere p s!"combine {nome}" (colIgual d (dia.dt.combine t .timestamp) && colIgual d (dia.dt.combine t .timestampMs) && colIgual d (dia.dt.combine t .timestampNs))
  -- datas: os dias dessas viradas, os extremos de `Int32` e os limites da conta rápida
  let dias := ((perto limites ++ perto viradas ++ meses).map (· / dia) ++
    [2 ^ 31 - 1, -(2 ^ 31), 100000000, 100000001, -100000000, -100000001, 106751991, 106751992, -106751992, -106751993]).filter
      fun x => -(2 ^ 31) ≤ x && x < 2 ^ 31
  for (nome, xs) in [("todas", dias.toArray), ("nenhuma", #[])] do
    if h : xs.size * 8 < USize.size then
      let c : Column .date xs.size := Column.ofFn xs.size (fun i => if mistura i.val 9 1 == 0 then none else some ⟨Int32.ofInt xs[i]⟩) h
      let d : DataFrame [("d", .date)] := ⟨xs.size, .cons "d" c .nil, h⟩
      let t : Expr [("d", .date)] .date := col "d"
      for (op, e) in [("year", t.dt.year), ("month", t.dt.month), ("day", t.dt.day), ("weekday", t.dt.weekday), ("quarter", t.dt.quarter),
          ("ordinal_day", t.dt.ordinalDay)] do
        confere p s!"date.{op} {nome}" (colIgual d e)
      confere p s!"cast[timestamp] {nome}" (colIgual d (t.cast .timestamp))
      for e in [Timestamp.Every.h 1, .d 1, .d 10, .w 1, .mo 1, .q 1, .y 1, .y 100] do
        confere p s!"date.truncate {e.toStr} {nome}" (colIgual d (t.dt.truncate e))

/-! ## sort -/

/-- `sort` com uma, duas e três chaves contra o `mergeSort` das linhas. Nas chaves de largura fixa
confere também que `sortPerm` serve, com uma conferência independente da prova (`Tests/Conferencia.lean`). -/
def testaSort (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] :=
      ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "f" (coluna .float64 n 9 5 true h)
        (.cons "i" (coluna .int32 n 3 7 nulos h) (.cons "v" (coluna .int64 n n 1 false h) .nil))), h⟩
    let ls := d.toRows
    let k : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] t := col "k"
    let f : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] .float64 := col "f"
    let i : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] .int32 := col "i"
    for d1 in [false, true] do
      for l1 in [false, true] do
        let a : DataFrame.SortKey _ := if d1 then DataFrame.desc k l1 else DataFrame.asc k l1
        for (q, ks) in [("k", [a]), ("k f", [a, DataFrame.desc f (!l1)]), ("i f k", [DataFrame.asc i l1, DataFrame.asc f, a])] do
          let nome := s!"{nomeTipo t} n={n} m={m} nulos={nulos} [{q}] desc={d1} nulosNoFim={l1}"
          let ref := ls.mergeSort (DataFrame.SortKey.leRows ks)
          for T in [1, 3, 16] do
            confere p s!"sort T={T} {nome}" (tudoIgual (d.sort ks T).toRows ref)
          let cs := ks.map fun k => k.col d
          let rapido := match sortPerm cs with
            | some perm => checkPerm cs perm 4
            | none => false
          confere p s!"sort pelo radix {nome}" rapido
        for q in [0, 1, 7, n / 2, n + 1] do
          let a : DataFrame.TopKey _ := DataFrame.key k (reverse := l1)
          let ks := if d1 then [a] else [DataFrame.key i, a]
          let ref (top : Bool) := (ls.mergeSort (DataFrame.SortKey.leRows (ks.map (·.sortKey top)))).take q
          confere p s!"topK {q} {nomeTipo t} n={n} m={m} nulos={nulos}" (tudoIgual (d.topK q ks).toRows (ref true))
          confere p s!"bottomK {q} {nomeTipo t} n={n} m={m} nulos={nulos}" (tudoIgual (d.bottomK q ks).toRows (ref false))

/-- A conferência dos testes (`checkPerm`), contra a comparação das linhas: a ordem do radix passa, e trocas e repetições são recusadas, com uma, duas e três chaves. Em `float64` e `float32`, com infinitos, zeros dos dois sinais e vários `NaN`. -/
def testaConfereCodigos (p : IO.Ref Placar) (t : DType) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let esp64 : Array UInt64 := #[0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000001, 0x7FF0000000000001, 1]
    let esp32 : Array UInt32 := #[0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001, 0x7F800001, 1]
    let base : Column t n := coluna t n m 11 nulos h
    let c : Column t n := match t, base with
      | .float64, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then esp64[mistura i.val 8 3]! else Buf.get c.data i) h, c.valid⟩
      | .float32, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then esp32[mistura i.val 8 3]! else Buf.get c.data i) (by show n * 4 < _; omega), c.valid⟩
      | _, c => c
    let g : Column .int32 n := coluna .int32 n 3 7 nulos h
    let x : Column .float64 n := coluna .float64 n 5 5 true h
    for d in [false, true] do
      for l in [false, true] do
        let k : SortCol n := ⟨c, d, l⟩
        for (rot, ks) in [("uma", [k]), ("grupo e valor", [⟨g, false, l⟩, k]), ("três", [⟨g, true, !l⟩, k, ⟨x, d, true⟩])] do
          let nome := s!"conferência por códigos {nomeTipo t} n={n} m={m} nulos={nulos} desc={d} nulosNoFim={l} {rot}"
          let cmp := lexCmp (ks.map (·.cmp))
          let certo (a : ByteArray) : Bool := n == 0 || (List.range (n - 1)).all fun q =>
            if hq : q + 1 < n then before cmp (permAt (n := n) a ⟨q, by omega⟩) (permAt a ⟨q + 1, hq⟩) else true
          let bom := (sortPerm ks 1).getD .empty
          let troca (a : ByteArray) (x y : Nat) : ByteArray := Raw.wr32 (Raw.wr32 a (USize.ofNat x) (Raw.rd32 a (USize.ofNat y))) (USize.ofNat y) (Raw.rd32 a (USize.ofNat x))
          let perms := [bom, troca bom 0 (n - 1), troca bom (n / 2 - 1) (n / 2), troca bom (n / 3) (n / 3 + 1),
            Raw.wr32 bom (USize.ofNat (n / 2)) (Raw.rd32 bom (USize.ofNat (n / 2 - 1)))]
          confere p s!"{nome} sort" (n < 2 || certo bom)
          for a in perms do
            let ref := certo a
            for T in [1, 3, 16] do confere p s!"{nome} T={T}" (checkPerm ks a T == ref)

/-- `sort` de tabelas já em ordem ou quase: a conferência (`inOrder`) diz o mesmo que a comparação de cada par de linhas vizinhas, e o
resultado é o do `mergeSort`, com os empates na ordem de entrada (`v` numera as linhas). As trocas caem no começo, no fim e nas divisas da
primeira olhada (64 linhas), dos blocos (4096) e das tarefas. -/
def testaEmOrdem (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let esp : Array UInt64 := #[0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000001, 1]
    let c : Column t n := match t, coluna t n m 11 nulos h with
      | .float64, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then esp[mistura i.val 7 3]! else Buf.get c.data i) h, c.valid⟩
      | .float32, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then #[0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001, 1][mistura i.val 7 3]! else Buf.get c.data i) (by show n * 4 < _; omega), c.valid⟩
      | _, c => c
    let d0 : DataFrame [("k", t), ("f", .float64), ("i", .int32)] :=
      ⟨n, .cons "k" c (.cons "f" (coluna .float64 n 3 5 true h) (.cons "i" (coluna .int32 n 3 7 nulos h) .nil)), h⟩
    let k : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] t := col "k"
    let f : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] .float64 := col "f"
    let i : Expr [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] .int32 := col "i"
    let numera (d : DataFrame [("k", t), ("f", .float64), ("i", .int32)]) : DataFrame [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)] :=
      ⟨d.nrows, match d.cols with
        | .cons _ a (.cons _ b (.cons _ e .nil)) => .cons "k" a (.cons "f" b (.cons "i" e (.cons "v" (Column.ofFnDense d.nrows (fun i => Int64.ofNat i.val) d.small) .nil))), d.small⟩
    let semV (d : DataFrame [("k", t), ("f", .float64), ("i", .int32), ("v", .int64)]) : DataFrame [("k", t), ("f", .float64), ("i", .int32)] :=
      ⟨d.nrows, match d.cols with | .cons _ a (.cons _ b (.cons _ e _)) => .cons "k" a (.cons "f" b (.cons "i" e .nil)), d.small⟩
    for d1 in [false, true] do
      for l1 in (if n < 5000 then [false, true] else [d1]) do
        let a : DataFrame.SortKey _ := if d1 then DataFrame.desc k l1 else DataFrame.asc k l1
        for (q, ks) in ([("k", [a]), ("i k", [DataFrame.asc i l1, a]), ("i k f", [DataFrame.desc i l1, a, DataFrame.asc f (!l1)]), ("", [])] : List _).take (if n < 5000 then 4 else 2) do
          let o := numera (semV ((numera d0).sort ks))
          let N := o.nrows
          let trocas := [(0, 0), (0, 1), (0, N - 1), (N - 2, N - 1), (N / 2, N / 2 + 1), (63, 64), (64, 65), (4095, 4096), (4096, 4097), (4159, 4160),
            ((N - 1) / 3, (N - 1) / 3 + 1), ((N - 1) / 16, (N - 1) / 16 + 1), ((N - 1) / 16 - 1, (N - 1) / 16)]
          let trocadas := (trocas.filter fun x => x.1 < N && x.2 < N).map fun x => (s!"troca {x}", numera (semV (o.takeFn (m := N)
            (fun j => if hx : x.1 < N ∧ x.2 < N then (if j.val == x.1 then ⟨x.2, hx.2⟩ else if j.val == x.2 then ⟨x.1, hx.1⟩ else j) else j) o.small 1)))
          let inverso := numera (semV (o.takeFn (m := N) (fun j => ⟨N - 1 - j.val, by omega⟩) o.small 1))
          for (rot, e) in ("inverso", inverso) :: trocadas do
            let nome := s!"em ordem {nomeTipo t} n={n} m={m} nulos={nulos} [{q}] desc={d1} nulosNoFim={l1} {rot}"
            let cs := ks.map fun k => k.col e
            let cmp := lexCmp (cs.map (·.cmp))
            let certo := (List.range (e.nrows - 1)).all fun j => if hj : j + 1 < e.nrows then cmp ⟨j, by omega⟩ ⟨j + 1, hj⟩ != .gt else true
            if rot == "troca (0, 0)" then confere p s!"{nome} é ordenado" certo
            for T in [1, 3, 16] do confere p s!"{nome} T={T}" (inOrder cs T == certo)
            if n < 200 then
              let ref := e.toRows.mergeSort (DataFrame.SortKey.leRows ks)
              for T in [1, 16] do confere p s!"{nome} sort T={T}" (tudoIgual (e.sort ks T).toRows ref)
            else if certo then
              confere p s!"{nome} sort" (((e.sort ks).col "v").toList == (e.col "v").toList)

/-- `topK` acima do tamanho em que há corte: o resultado é o do `sort`, e o corte deixa passar ao menos `k` linhas e poucas a mais. -/
def testaTopK (p : IO.Ref Placar) (t : DType) [OrdT t] (n m : Nat) (nulos muitos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("k", t), ("v", .int64)] := ⟨n, .cons "k" (coluna t n m 11 nulos h) (.cons "v" (coluna .int64 n n 1 false h) .nil), h⟩
    let k : Expr [("k", t), ("v", .int64)] t := col "k"
    let v : Expr [("k", t), ("v", .int64)] .int64 := col "v"
    for q in [0, 1, 10, 1000, n / 8, n / 8 + 1] do
      for r in [false, true] do
        let ks := [DataFrame.key k r, DataFrame.key v]
        for top in [false, true] do
          let sk := ks.map (·.sortKey top)
          let ref := ((d.sort sk).head' q).toRows
          for T in [1, 16] do
            confere p s!"topK grande {nomeTipo t} n={n} m={m} k={q} top={top} r={r}" (tudoIgual (if top then d.topK q ks T else d.bottomK q ks T).toRows ref)
          let k0 := (DataFrame.key k r).sortKey top
          if muitos && q > 0 then
            confere p s!"corte {nomeTipo t} n={n} m={m} k={q} top={top} r={r}" (match d.topCut k0 q with
              | some x => let s := (d.filterE (k0.upTo x)).nrows; q ≤ s && s ≤ 2 * q + n / 100
              | none => false)

/-- Textos que diferem só no comprimento, em zeros no fim ou depois do 8º byte, e bytes fora de UTF-8.
Nesses últimos a ordem é a do texto decodificado, e o radix ordena por uma cópia dele. -/
def testaSortTexto (p : IO.Ref Placar) (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let letras := #['a', '\x00', 'b', 'é', '😀', '\x7f']
    let texto (i : Nat) : String :=
      String.ofList ((List.range (mistura i 27 3)).map fun k => if k < mistura i 20 5 then 'a' else letras[mistura (i * 31 + k) 6 9]!)
    let c : Column .utf8 n := Column.ofFn n (fun i => if mistura i.val 7 1 == 0 then none else some (texto i.val)) h
    let sb : TextBuf n := buffers c.data h
    let bytes := (List.range sb.data.size).foldl (fun (b : ByteArray) i => if i % 5 == 0 then b.set! i 0xF0 else b) sb.data
    let ruim : Column .utf8 n := ⟨(.plain ⟨sb.offsets, bytes, .unknown⟩ : StrBuf n), c.valid⟩
    for (nome, c) in [("válido", c), ("inválido", ruim)] do
      let d : DataFrame [("k", .utf8), ("v", .int64)] := ⟨n, .cons "k" c (.cons "v" (coluna .int64 n 3 1 false h) .nil), h⟩
      let ls := d.toRows
      let k : Expr [("k", .utf8), ("v", .int64)] .utf8 := col "k"
      let v : Expr [("k", .utf8), ("v", .int64)] .int64 := col "v"
      for ks in [[DataFrame.asc k], [DataFrame.desc k true], [DataFrame.asc v, DataFrame.desc k], [DataFrame.asc k true, DataFrame.desc v]] do
        let ref := ls.mergeSort (DataFrame.SortKey.leRows ks)
        for T in [1, 4] do confere p s!"sort texto {nome} n={n} T={T}" (tudoIgual (d.sort ks T).toRows ref)
        let o := d.sort ks
        let cs := ks.map fun k => k.col o
        let cmp := lexCmp (cs.map (·.cmp))
        confere p s!"sort texto {nome} em ordem n={n}" ((List.range (o.nrows - 1)).all fun j => if hj : j + 1 < o.nrows then cmp ⟨j, by omega⟩ ⟨j + 1, hj⟩ != .gt else true)
        for T in [1, 4] do confere p s!"sort texto {nome} de novo n={n} T={T}" (inOrder cs T && tudoIgual (o.sort ks T).toRows ref)
        let cs := ks.map fun k => k.col d
        confere p s!"sort texto {nome} pelo radix n={n}" ((sortPerm cs).any fun perm => checkPerm cs perm 4)

/-- As ligações do `rank` (`RankKern.marks`): cada byte contra a comparação das linhas, na ordem do `sort`. Em `float64` e `float32`, com infinitos, zeros dos dois sinais e vários `NaN`. -/
def testaMarcas (p : IO.Ref Placar) (t : DType) (n m : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let esp64 : Array UInt64 := #[0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000001, 0x7FF0000000000001, 1]
    let esp32 : Array UInt32 := #[0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001, 0x7F800001, 1]
    let base : Column t n := coluna t n m 11 nulos h
    let c : Column t n := match t, base with
      | .float64, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then esp64[mistura i.val 8 3]! else Buf.get c.data i) h, c.valid⟩
      | .float32, c => ⟨Buf.ofFn n (fun i => if i.val % 5 == 0 then esp32[mistura i.val 8 3]! else Buf.get c.data i) (by show n * 4 < _; omega), c.valid⟩
      | _, c => c
    let g : Column .int64 n := coluna .int64 n 7 4 nulos h
    for umaSo in [true, false] do
      if let some pt := if umaSo then some (Parts.one n h) else partsOf (.cons "g" g .nil : Cols [("g", .int64)] n) h 1 then
        for d in [false, true] do
          let nome := s!"marcas {nomeTipo t} n={n} m={m} nulos={nulos} uma={umaSo} desc={d}"
          let k := RankKern.vkey c d
          -- a comparação, linha a linha, pelos valores
          let certo (a : ByteArray) (q : Nat) (hq : q + 1 < n) : UInt8 :=
            let i : Fin n := permAt a ⟨q, by omega⟩
            let j : Fin n := permAt a ⟨q + 1, hq⟩
            if pt.g i != pt.g j then 2 else match SortCol.cmpOpt t d true (c.get i) (c.get j) with | .eq => 0 | _ => 1
          let bom := (sortPerm [RankKern.gkey pt, k] 1).getD .empty
          for T in [1, 3, 16] do
            let b := RankKern.marks c d pt bom h T
            let iguais := (List.range (n - 1)).all fun q => if hq : q + 1 < n then Bytes.get b q == certo bom q hq else true
            confere p s!"{nome} T={T}" (b.size == n && iguais)
          for T in [1, 16] do confere p s!"{nome} ordem T={T}" (RankKern.ordered c d pt h T).isSome

/-- A conferência recusa permutações erradas: fora de ordem, instável, com repetição e fora de faixa. -/
def testaConferencia (p : IO.Ref Placar) : IO Unit := do
  let c : Column .int64 4 := Column.ofFn 4 (fun i => [some 2, some 1, some 1, none][i.val]?.join) (by have := USize.le_size; omega)
  let k : SortCol 4 := ⟨c, false, false⟩
  let ct : Column .utf8 4 := Column.ofFn 4 (fun i => [some "ação", some "abc", some "abc", none][i.val]?.join) (by have := USize.le_size; omega)
  let kt : SortCol 4 := ⟨ct, false, false⟩
  let perm (l : List UInt32) : ByteArray := (l.zipIdx).foldl (fun a x => Raw.wr32 a (USize.ofNat x.2) x.1) (Raw.zeros32 4)
  for (l, ok) in [([3, 1, 2, 0], true), ([3, 2, 1, 0], false), ([1, 2, 0, 3], false), ([3, 1, 1, 0], false),
      ([3, 1, 2, 2], false), ([3, 1, 9, 0], false), ([9, 1, 2, 0], false)] do
    for T in [1, 3] do
      confere p s!"conferência {l} T={T}" (checkPerm [k] (perm l) T == ok)
      confere p s!"conferência de texto {l} T={T}" (checkPerm [kt] (perm l) T == ok)

/-- `nUnique` de inteiros de faixa pequena, por grupo e com `over`, contra a definição. Com poucos grupos a tabela de presença tem de servir. -/
def testaPresenca (p : IO.Ref Placar) (n m v : Nat) (nulos : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let nulo (i s : Nat) := nulos && mistura i 6 s == 0
    let d : DataFrame [("k", .int64), ("s", .utf8), ("a", .int64), ("b", .int32), ("c", .bool), ("t", .timestamp)] :=
      ⟨n, .cons "k" (Column.ofFn n (fun i => if nulo i 1 then none else some (Int64.ofNat (mistura i m 3) - 5)) h)
        (.cons "s" (coluna .utf8 n m 4 nulos h)
        (.cons "a" (Column.ofFn n (fun i => if nulo i 2 then none else some (Int64.minValue + Int64.ofNat (mistura i v 9))) h)
        (.cons "b" (Column.ofFn n (fun i => if nulo i 5 then none else some (Int32.ofNat (mistura i v 11) - 3)) h)
        (.cons "c" (coluna .bool n 2 6 nulos h)
        (.cons "t" (Column.ofFn n (fun i => if nulo i 8 then none else some ⟨Int64.ofNat (mistura i v 12)⟩) h) .nil))))), h⟩
    let as := Aggs.cons "a" (col "a" : Expr _ .int64).nUnique (.cons "b" (col "b" : Expr _ .int32).nUnique
      (.cons "c" (col "c" : Expr _ .bool).nUnique (.cons "t" (col "t" : Expr _ .timestamp).nUnique (.cons "l" len .nil))))
    let nome := s!"presença n={n} m={m} v={v} nulos={nulos}"
    let r1 := ((d.groupBy ["k"]).aggHash as).1.toRows
    let r2 := ((d.groupBy ["s"]).aggHash as).1.toRows
    for T in [1, 3, 16, 40] do
      confere p s!"{nome} por inteiro T={T}" (tudoIgual ((d.groupBy ["k"]).agg as T).toRows r1)
      confere p s!"{nome} por texto T={T}" (tudoIgual ((d.groupBy ["s"]).agg as T).toRows r2)
      if 16 * (m + 2) ≤ n && 16 * (v + 2) ≤ n && m * v ≤ n then
        confere p s!"{nome} serve T={T}" <| match partsOfCol (d.col "k") h T, Parts.ofCol? (d.col "a") h T with
          | some q, some w => (q.1.nUniq (d.col "a") w h T).isSome
          | _, _ => false
    testaJanela p s!"{nome} over k" d ((col "a" : Expr _ .int64).nUnique.over ["k"])
    testaJanela p s!"{nome} over s" d ((col "b" : Expr _ .int32).nUnique.over ["s"])

/-- O radix em paralelo dá a mesma permutação que o radix em série, byte por byte, em colunas grandes:
um valor só, poucos, quase todos iguais e todos diferentes. -/
def testaRadixPar (p : IO.Ref Placar) (t : DType) (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let torta : Column t n := Column.ofFn n (fun i =>
      some (valor t (if mistura i.val 10 4 == 0 then mistura i.val 5000 8 else 7))) h
    for (nome, c) in [("m=1", coluna t n 1 5 false h), ("m=2", coluna t n 2 5 true h), ("m=300", coluna t n 300 5 true h),
        ("m=n", coluna t n n 5 false h), ("torta", torta)] do
      for (d, l) in [(false, true), (true, false)] do
        let ks : List (SortCol n) := [⟨c, d, l⟩]
        match sortPerm ks with
        | none => confere p s!"radix em série {nomeTipo t} {nome}" false
        | some a =>
          confere p s!"radix em série {nomeTipo t} {nome} desc={d}" (checkPerm ks a 4)
          for T in [2, 3, 16] do
            confere p s!"radix paralelo {nomeTipo t} n={n} {nome} desc={d} T={T}" ((sortPerm ks T).any (· == a))

/-- A conversão sem `Int` contra a da biblioteca padrão, em volta dos limites. -/
def testaInteiroFloat (p : IO.Ref Placar) : IO Unit := do
  for e in [0, 1, 31, 52, 53, 54, 62, 63] do
    for d in [(-2 : Int), -1, 0, 1, 2] do
      for s in [(1 : Int), -1] do
        let x := Int64.ofInt (s * (2 ^ e + d))
        confere p s!"f64OfI64 {x}" ((f64OfI64 x).toBits == (Float.ofInt x.toInt).toBits)

set_option maxHeartbeats 1000000 in
def testes : IO UInt32 := do
  let p ← IO.mkRef ({} : Placar)
  let (parte, de) ← parteDe.get
  p.modify ({ · with parte, de })
  porPartes% do
  testaQuantis p
  for (n, m) in [(1, 1), (30, 5), (1000, 400), (9000, 3000)] do
    testaQuantisGrandes p n m true
    testaQuantisGrandes p n m false
  testaQuantisGrandes p 70000 1000 true
  testaDireta p
  for (n, m) in [(1, 3), (50, 7), (3000, 5), (3000, 900), (70000, 3), (70000, 265), (70000, 20000)] do
    testaQuantisPartes p n m true
    testaQuantisPartes p n m false
  testaSemiTexto p
  testaBuscas p
  testaAbsClip p
  for nulos in [false, true] do
    for n in [0, 1, 9, 4913, 9001] do testaFuse p n nulos
  testaCeil p
  testaNaN p
  for (n, m, v) in [(0, 1, 1), (1, 1, 1), (40, 1, 1), (600, 5, 3), (600, 30, 30), (600, 600, 2), (5000, 3, 300), (70000, 20, 60), (70000, 3000, 9), (70000, 60000, 2)] do
    testaPresenca p n m v true
    testaPresenca p n m v false
  testaMelhor32 p
  testaExprs p
  for (n, m) in [(0, 1), (1, 1), (7, 3), (600, 1), (600, 9), (5000, 12), (5000, 4999), (70000, 20), (70000, 800), (70000, 60000)] do
    testaPrimeiras p n m true
    testaPrimeiras p n m false
  for t in tipos do
    for n in [0, 1, 7, 8, 9, 17, 64, 100, 1003] do
      testaDesloca p t n true
      testaDesloca p t n false
    for n in [0, 1, 2, 9, 600] do
      for nulos in [true, false] do testaDeslocaOver p t n nulos
  for n in [0, 1, 2, 9, 600] do testaTextoBytes p n
  for n in [0, 1, 9, 17, 700, 70001] do
    for nulos in [true, false] do testaFatias p n nulos
  testaTextoLiteral p
  for nulos in [true, false] do
    for n in [0, 1, 2, 9, 64, 301] do testaRola p n nulos [0, 1, 2, 3, 7, 8, 63, 100, n, n + 5]
    testaRola p 140001 nulos [5]
  for (n, m) in [(0, 1), (1, 1), (500, 300), (200000, 12), (200000, 100000)] do
    testaPartes p n m true
    testaPartes p n m false
  for (n, m) in [(0, 1), (1, 1), (2, 1), (50, 7), (5000, 1), (5000, 17), (5000, 4000), (70000, 20), (70000, 3000), (70000, 50000)] do
    testaMomentos p n m true
    testaMomentos p n m false
  for nulos in [false, true] do
    for (rot, g, ped) in [("265 partições", fun i => Int64.ofNat (mistura i 265 3), (true, true)),
        ("5 partições", fun i => Int64.ofNat (mistura i 5 3), (true, true)),
        ("30000 partições", fun i => Int64.ofNat (mistura i 30000 3), (true, true)),
        ("uma grande", fun i => if i % 10 < 8 then 0 else Int64.ofNat i, (true, false)),
        ("em ordem", fun i => Int64.ofNat (i / 1000), (true, true))] do
      testaRankPedacos p .int64 65536 40 nulos rot g ped
      testaRankPedacos p .float64 70000 50000 nulos rot g ped
    for t in [DType.bool, .int32, .float32, .timestamp] do
      match t with
      | .bool => testaRankPedacos p .bool 70000 2 nulos "900 partições" (fun i => Int64.ofNat (mistura i 900 3)) (true, true)
      | .int32 => testaRankPedacos p .int32 70000 60 nulos "900 partições" (fun i => Int64.ofNat (mistura i 900 3)) (true, true)
      | .float32 => testaRankPedacos p .float32 70000 60 nulos "900 partições" (fun i => Int64.ofNat (mistura i 900 3)) (true, true)
      | _ => testaRankPedacos p .timestamp 70000 60 nulos "900 partições" (fun i => Int64.ofNat (mistura i 900 3)) (true, true)
  testaNumeros p
  testaCurtos p
  testaCurtos32 p
  testaSequencias p
  for (n, m) in [(1, 1), (100, 3), (70000, 100), (70000, 30000)] do testaMediaInteira p n m
  for (n, m) in [(0, 1), (1, 1), (700, 1), (5000, 4999), (70000, 12), (150000, 140000)] do testaGroupFind p n m
  for nulos in [false, true] do
    for n in [0, 1, 2, 700, 70003] do
      testaChaveJunta p n 1000000 5000000000 nulos true
      testaChaveJunta p n 1 1 nulos true
    for n in [2, 700, 70003] do
      testaChaveJunta p n (2 ^ 40) (2 ^ 40) nulos false
      testaChaveJunta p n (2 ^ 64 - 1) 1 nulos (!nulos)
      testaChaveJunta p n (2 ^ 32) (2 ^ 32) nulos false
      testaChaveJunta p n (2 ^ 32) (2 ^ 32 - 1) nulos (!nulos)
  for (n, m) in [(600, 500), (9000, 9000), (150000, 140000)] do
    testaMuitosGrupos p n m true
    testaMuitosGrupos p n m false
  testaChave32 p
  testaInteiroFloat p
  testaDatas p
  for nulos in [true, false] do
    for (n, ma, mb, passo) in [(0, 1, 1, 1), (1, 1, 1, 1), (511, 3, 3, 1), (5000, 1, 1, 1), (5000, 9, 11, 1), (70000, 20, 30, 1), (70000, 130, 130, 1),
        (70000, 140, 140, 1), (70000, 40, 30, 1000), (200000, 265, 180, 1), (200000, 50000, 3, 1), (200000, 3, 50000, 1), (200000, 70, 40, 1000000007)] do
      testaVariasChaves p n ma mb passo nulos
  for n in [0, 1, 9, 600, 70003] do
    for nulos in [false, true] do
      testaPequenos p .int8 (-128) 127 n nulos
      testaPequenos p .int16 (-32768) 32767 n nulos
      testaPequenos p .uint8 (0) 255 n nulos
      testaPequenos p .uint16 (0) 65535 n nulos
      testaSemSinal p .uint32 4294967295 n nulos
      testaSemSinal p .uint64 18446744073709551615 n nulos
  testaPalpites p
  testaPassadas p .bool
  testaPassadas p .int32
  testaPassadas p .int8
  testaPassadas p .int16
  testaPassadas p .uint8
  testaPassadas p .uint16
  testaPassadas p .uint32
  testaPassadas p .uint64
  testaPassadas p .int64
  testaPassadas p .float64
  testaPassadas p .float32
  testaPassadas p .timestamp
  testaPassadas p .timestampNs
  testaPassadas p .date
  testaPassadas p .utf8
  testaEscolha p
  testaRestoDivisao p .int32 Int32.ofInt (-2147483648) 2147483647
  testaRestoDivisao p .uint16 UInt16.ofInt (0) 65535
  testaRestoDivisao p .uint32 UInt32.ofInt (0) 4294967295
  testaRestoDivisao p .uint64 UInt64.ofInt (0) 18446744073709551615
  testaRestoDivisao p .uint8 UInt8.ofInt (0) 255
  testaRestoDivisao p .int16 Int16.ofInt (-32768) 32767
  testaRestoDivisao p .int8 Int8.ofInt (-128) 127
  testaRestoDivisao p .int64 Int64.ofInt (-9223372036854775808) 9223372036854775807
  testaTextoColunas p
  for (na, nb) in [(false, false), (true, false), (false, true), (true, true)] do
    for t in tipos do
      for (n, m) in [(0, 1), (1, 1), (9, 3), (600, 40)] do testaHorizontal p t n m na nb
    testaHorizontal p .int64 70003 900 na nb
    testaHorizontal p .utf8 70003 5 na nb
    for n in [0, 1, 9, 600, 70003] do testaDiasEntre p n na nb
  testaOrdem p .float64 id
  testaOrdem p .float32 Float.toFloat32
  testaConferencia p
  for t in tipos do
    for nulos in [true, false] do
      for (n, m) in [(0, 1), (1, 1), (2, 2), (9, 3), (600, 40)] do testaMarcas p t n m nulos
      testaMarcas p t 70003 900 nulos
  for n in [65535, 65536, 150001] do
    testaRadixPar p .bool n
    testaRadixPar p .int32 n
    testaRadixPar p .int8 n
    testaRadixPar p .int16 n
    testaRadixPar p .uint8 n
    testaRadixPar p .uint16 n
    testaRadixPar p .uint32 n
    testaRadixPar p .uint64 n
    testaRadixPar p .int64 n
    testaRadixPar p .float64 n
    testaRadixPar p .float32 n
    testaRadixPar p .timestamp n
    testaRadixPar p .timestampNs n
    testaRadixPar p .date n
    testaRadixPar p .utf8 n
  for (n, m, v) in [(0, 1, 1), (1, 1, 1), (2, 1, 2), (300, 7, 9), (300, 1, 300), (4000, 1500, 12), (70000, 40, 9), (140000, 3000, 50000)] do
    for nulos in [false, true] do
      testaMinMax p .bool n m v nulos
      testaMinMax p .int32 n m v nulos
      testaMinMax p .int8 n m v nulos
      testaMinMax p .int16 n m v nulos
      testaMinMax p .uint8 n m v nulos
      testaMinMax p .uint16 n m v nulos
      testaMinMax p .uint32 n m v nulos
      testaMinMax p .uint64 n m v nulos
      testaMinMax p .int64 n m v nulos
      testaMinMax p .float64 n m v nulos
      testaMinMax p .float32 n m v nulos
      testaMinMax p .timestamp n m v nulos
      testaMinMax p .timestampNs n m v nulos
      testaMinMax p .date n m v nulos
      testaMinMax p .utf8 n m v nulos
      testaMinMax p .utf8 n m v nulos (sujo := true)
  for n in [0, 1, 2, 50, 3000] do testaSortTexto p n
  for nulos in [true, false] do
    for (n, m) in [(0, 1), (1, 1), (2, 2), (9, 3), (66, 5), (4300, 40)] do
      testaEmOrdem p .bool n m nulos
      testaEmOrdem p .int8 n m nulos
      testaEmOrdem p .int16 n m nulos
      testaEmOrdem p .int32 n m nulos
      testaEmOrdem p .int64 n m nulos
      testaEmOrdem p .uint8 n m nulos
      testaEmOrdem p .uint16 n m nulos
      testaEmOrdem p .uint32 n m nulos
      testaEmOrdem p .uint64 n m nulos
      testaEmOrdem p .float32 n m nulos
      testaEmOrdem p .float64 n m nulos
      testaEmOrdem p .date n m nulos
      testaEmOrdem p .timestamp n m nulos
      testaEmOrdem p .timestampNs n m nulos
      testaEmOrdem p .utf8 n m nulos
    testaEmOrdem p .int64 70003 30000 nulos
    testaEmOrdem p .float64 70003 900 nulos
    testaEmOrdem p .utf8 70003 900 nulos
  for (n, passo) in [(0, 1), (1, 1), (5, 3), (400, 1), (70000, 7), (140000, 2)] do
    for nulos in [false, true] do
      for corte in [false, true] do testaMinMaxTexto p n passo nulos corte
  for nulos in [false, true] do
    testaTopK p .int64 140000 130000 nulos true
    testaTopK p .float64 140000 130000 nulos true
    testaTopK p .int32 140000 3 nulos false
    testaTopK p .utf8 100000 70000 nulos false
  for t in tipos do
    for nulos in [true, false] do
      for (n, m) in [(0, 1), (1, 1), (2, 2), (9, 3), (700, 40), (70003, 900)] do testaConfereCodigos p t n m nulos
  for n in [0, 1, 2, 300, 70000] do
    for nulos in [false, true] do
      testaUnpivot p .bool n nulos
      testaUnpivot p .int32 n nulos
      testaUnpivot p .int8 n nulos
      testaUnpivot p .int16 n nulos
      testaUnpivot p .uint8 n nulos
      testaUnpivot p .uint16 n nulos
      testaUnpivot p .uint32 n nulos
      testaUnpivot p .uint64 n nulos
      testaUnpivot p .int64 n nulos
      testaUnpivot p .float64 n nulos
      testaUnpivot p .float32 n nulos
      testaUnpivot p .timestamp n nulos
      testaUnpivot p .timestampNs n nulos
      testaUnpivot p .date n nulos
      testaUnpivot p .utf8 n nulos
  for (n, m) in [(0, 1), (1, 1), (2, 2), (9, 4), (400, 12), (600, 900), (70000, 300)] do
    for nulos in (if n < 70000 then [true, false] else [true]) do
      testaSort p .bool n m nulos
      testaSort p .int32 n m nulos
      testaSort p .int8 n m nulos
      testaSort p .int16 n m nulos
      testaSort p .uint8 n m nulos
      testaSort p .uint16 n m nulos
      testaSort p .uint32 n m nulos
      testaSort p .uint64 n m nulos
      testaSort p .int64 n m nulos
      testaSort p .float64 n m nulos
      testaSort p .float32 n m nulos
      testaSort p .timestamp n m nulos
      testaSort p .timestampNs n m nulos
      testaSort p .date n m nulos
      testaSort p .utf8 n m nulos
  for (n, m) in [(0, 1), (1, 1), (2, 2), (9, 4), (400, 12), (600, 900), (70000, 300)] do
    for nulos in (if n < 70000 then [true, false] else [true]) do
      testaRank p .bool n m nulos
      testaRank p .int32 n m nulos
      testaRank p .int8 n m nulos
      testaRank p .int16 n m nulos
      testaRank p .uint8 n m nulos
      testaRank p .uint16 n m nulos
      testaRank p .uint32 n m nulos
      testaRank p .uint64 n m nulos
      testaRank p .int64 n m nulos
      testaRank p .float64 n m nulos
      testaRank p .float32 n m nulos
      testaRank p .timestamp n m nulos
      testaRank p .timestampNs n m nulos
      testaRank p .date n m nulos
      if n < 70000 then testaRank p .utf8 n m nulos
  testaBytes p
  for (k, t) in [(DType.int64, DType.int64), (.int32, .float64), (.int64, .int32), (.date, .timestamp), (.float64, .bool), (.timestamp, .float32), (.bool, .date)] do
    for (n, m, v) in [(0, 1, 1), (1, 1, 1), (900, 1, 50), (900, 5, 400), (900, 20, 30), (900, 300, 4), (900, 100000, 100000)] do
      for nulos in [false, true] do testaDistintosPorGrupo p k t n m v nulos
  -- poucos grupos (uma tabela por tarefa e, na soma, por bloco), muitos (por partição) e quase um por linha
  for (n, m, v) in [(0, 1, 1), (1, 1, 1), (400, 5, 30), (400, 300, 9), (150000, 50, 5000), (150000, 13000, 40), (200000, 30000, 200000), (200000, 1000000, 7)] do
    for nulos in [false, true] do
      testaNumerados p .int32 n m v nulos
      testaNumerados p .int64 n m v nulos
  for t in tipos do
    for (n, m) in [(0, 1), (1, 1), (9, 4), (400, 12), (600, 900)] do
      testaChaves p t n m true
      testaChaves p t n m false
    testaChaves p t 70000 4 true
    for (n, m) in [(0, 1), (1, 1), (9, 20), (400, 12), (600, 900)] do
      testaUnique p t n m true
      testaUnique p t n m false
    testaUnique p t 70000 12 true
    for (n, m) in [(0, 1), (1, 1), (9, 4), (400, 12), (600, 900)] do
      for v in [5, 300] do
        testaAgg p t n m v true
        testaAgg p t n m v false
    for (n, m) in [(0, 1), (1, 1), (9, 4), (400, 12), (600, 20), (600, 900)] do
      for v in [3, 200] do
        testaPorGrupo p t n m v true
        testaPorGrupo p t n m v false
    testaPorGrupo p t 70000 300 40 true
    testaPorGrupo p t 140000 40000 5 false
    for (n, m) in [(0, 1), (1, 1), (9, 4), (400, 12), (600, 900)] do
      testaJanelas p t n m true
      testaJanelas p t n m false
    testaJanelas p t 70000 300 true
    for (nl, nr) in [(0, 3), (3, 0), (1, 1), (4098, 1), (9000, 2), (700, 13), (4, 5000), (5, 4096), (3, 2049)] do
      testaCross p t nl nr true
      testaCross p t nl nr false
    testaAgg p t 140000 12 300 true
    testaAgg p t 140000 90000 5 false
    for (nl, nr, m) in [(0, 0, 4), (0, 5, 4), (5, 0, 4), (1, 1, 1), (60, 50, 12), (90, 300, 400), (300, 70, 100)] do
      testaJoin p t nl nr m true true
      testaJoin p t nl nr m false false
      testaJoinVarias p t nl nr m true true
      testaJoinVarias p t nl nr m false false
      testaJoinVarias p t nl nr m false true
      testaJoinCom p t nl nr m true true
      testaJoinCom p t nl nr m true false
      testaJoinCom p t nl nr m false true
    -- acima do limite de paralelismo e com vários blocos
    testaJoin p t 70000 12 40 true false
    testaJoinVarias p t 70000 12 4 true false
    testaJoinCom p t 70000 12 40 true true
    -- a esquerda bem menor: só as linhas direitas de hash marcado entram na tabela (`Compute/ChainSide.lean`)
    if t == .int64 || t == .float64 || t == .utf8 then
      testaJoin p t 0 70000 40 true false
      testaJoin p t 12 70000 400 true false
      testaJoin p t 12 70000 90000 false true
      testaJoinVarias p t 8 66000 900 true true
      testaJoinCom p t 8 66000 900 true true
      for ini in [0, 8] do
        testaJoinUm p t 9 70000 ini true true none
      testaJoinUm p t 9 70000 8 false false (some 4)
    for ini in [0, 8] do
      for (nl, nr) in [(0, 0), (0, 3), (5, 0), (1, 1), (8, 2), (100, 25), (2000, 7), (65536, 9), (70000, 12)] do
        testaJoinUm p t nl nr ini true true none
        testaJoinUm p t nl nr ini false false none
      testaJoinUm p t 3000 9 ini false false (some 2000)
      testaJoinUm p t 70000 9 ini true false (some 66000)
  let s ← p.get
  if de > 1 then IO.println s!"parte={parte + 1}/{de} chamadas={s.chamadas}"
  IO.println s!"casos={s.casos} falhas={s.falhas}"
  if s.casos == 0 then IO.println "FALHOU: nenhum caso rodou"
  return if s.falhas == 0 && s.casos > 0 then 0 else 1

/-! ## Medição -/

/-- Melhor tempo (ms) de `reps` execuções. -/
def melhor {α : Type} (reps : Nat) (f : Nat → α) (tam : α → Nat) : IO String := do
  let mut b := 1000000000000000
  let mut s := 0
  for r in [0:reps] do
    let t0 ← IO.monoNanosNow
    let x ← (pure (f r) : IO α)
    s := tam x
    let t1 ← IO.monoNanosNow
    b := min b (t1 - t0)
  return s!"{(b / 10000).toFloat / 100.0} ms ({s} linhas)"

def mede (nome : String) {σ : Schema} (antes : Option (Nat → DataFrame σ)) (depois : Nat → Nat → DataFrame σ) : IO Unit := do
  if let some f := antes then IO.println s!"{nome}: definição {← melhor 1 f (·.nrows)}"
  for T in [1, 16] do IO.println s!"{nome}: T={T} {← melhor 7 (depois T) (·.nrows)}"
  (← IO.getStdout).flush

/-- Sem a coluna de texto `s` à esquerda: o gather de `utf8` (~200 ms por milhão de linhas) esconderia o join. -/
def benchJoin (t : DType) (nl nr m : Nat) (ref : Bool) : IO Unit := do
  if h : nl * 8 < USize.size ∧ nr * 8 < USize.size then
    let l := (esq t nl m 11 false h.1).drop "s"
    let r := dir t nr m 5 false h.2
    let nome := s!"{nomeTipo t} {nl}x{nr}"
    let o {α : Type} (f : Nat → α) : Option (Nat → α) := if ref then some f else none
    mede s!"inner {nome}" (o fun _ => DataFrame.ofRows _ (l.joinList r "k" .inner)) (fun T _ => l.joinT r "k" .inner T)
    mede s!"left  {nome}" (o fun _ => DataFrame.ofRows _ (l.joinList r "k" .left)) (fun T _ => l.joinT r "k" .left T)
    mede s!"semi  {nome}" (o fun _ => l.filter fun x =>
      !(joinMatches (·.getIdx (HasIdx.idx "k")) (·.getIdx (HasIdx.idx "k")) x r.toRows).isEmpty) (fun T _ => l.semiAntiT r "k" true T)

def benchUnique (t : DType) (n m : Nat) (ref : Bool) : IO Unit := do
  if h : n * 8 < USize.size then
    let d1 : DataFrame [("k", t)] := ⟨n, .cons "k" (coluna t n m 11 false h) .nil, h⟩
    let d2 : DataFrame [("k", t), ("g", .int64)] := ⟨n, .cons "k" (coluna t n m 11 false h) (.cons "g" (coluna .int64 n 5 3 false h) .nil), h⟩
    let nome := s!"{nomeTipo t} {n} linhas, {m} valores"
    let o {α : Type} (f : Nat → α) : Option (Nat → α) := if ref then some f else none
    mede s!"unique {nome}" (o fun _ => DataFrame.ofRows _ (distinct d1.toRows)) (fun T _ => d1.uniqueT T)
    mede s!"unique 2 colunas {nome}" (o fun _ => DataFrame.ofRows _ (distinct d2.toRows)) (fun T _ => d2.uniqueT T)
    mede s!"valueCounts {nome}" (o fun _ => DataFrame.ofRows _ (d1.countRows "k")) (fun T _ => d1.countFrame "k" T)

/-- Expressões: a função da linha (a definição, usada antes) e a versão por coluna. -/
def benchExpr (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    for nulos in [false, true] do
      let d : DataFrame [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] :=
        ⟨n, .cons "f" (coluna .float64 n n 5 nulos h) (.cons "g" (coluna .float64 n 1000 8 nulos h) (.cons "i" (coluna .int64 n n 3 nulos h)
          (.cons "s" (coluna .utf8 n 265 3 nulos h) .nil))), h⟩
      let f : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] .float64 := col "f"
      let g : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] .float64 := col "g"
      let i : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] .int64 := col "i"
      let s : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] .utf8 := col "s"
      let lin (x : Float) : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] .float64 := .lit (some x)
      let nome := s!"{n} linhas{if nulos then ", nulos" else ""}"
      let um {t : DType} (op : String) (e : Expr [("f", .float64), ("g", .float64), ("i", .int64), ("s", .utf8)] t) (ref := true) : IO Unit :=
        mede s!"{op} {nome}" (if ref then some fun _ => (⟨n, .cons "x" (Column.ofFn n (e.evalFn d) h) .nil, h⟩ : DataFrame [("x", t)]) else none)
          (fun _ _ => d.select (.cons "x" e .nil))
      um "f - g * 0.5" (f - g * lin 0.5)
      um "i + i" (i + i)
      um "f < g" (f.lt g)
      um "f < 1000" (f.lt (lin 1000))
      um "f < g && i > 1000" (f.lt g &&& i.gt (.lit (some 1000)))
      um "when f < g" (.cond (f.lt g) f g)
      um "fill_null" (f.fillNull (lin 0))
      um "is_null" f.isNull
      um "cast (i == i) int64 float64" (((i.eq i).cast .int64).cast .float64)
      um "cast f int64" (f.cast .int64) false
      um "s == chave-7" (s.eq (.lit (some "chave-7")))
      um "s < chave-7" (s.lt (.lit (some "chave-7")))
      um "s < s" (s.lt s)
      let e2 : DataFrame [("f", .float64), ("i", .int64)] := d.selectCols ["f", "i"]
      let e3 : Expr [("f", .float64), ("i", .int64)] .bool := (col "f" : Expr _ .float64).lt (.lit (some 100000.0)) &&& (col "i" : Expr _ .int64).gt (.lit (some 1000))
      mede s!"filter f < 100000 && i > 1000 {nome}" (some fun _ => e2.filterIdx (fun i => e3.evalFn e2 i == some true)) (fun T _ => e2.filterE e3 T)

/-- A mesma agregação sem o cálculo por grupo: pelas listas de valores, como antes. -/
def pelasListas {σ : Schema} {u : DType} (a : AggExpr σ u) : AggExpr σ u := { a with group := none, direct := none }

/-- `first`, `last`, `nUnique`, `mean` de inteiros e `std`, por grupo e no frame todo. `antes`: pelas listas. -/
def benchPorGrupo (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    for m in [265, n / 8] do
      let d : DataFrame [("k", .int64), ("i", .int64), ("f", .float64), ("s", .utf8)] :=
        ⟨n, .cons "k" (coluna .int64 n m 11 false h) (.cons "i" (coluna .int64 n 1000 3 false h)
          (.cons "f" (coluna .float64 n 1000 5 true h) (.cons "s" (coluna .utf8 n 265 5 true h) .nil))), h⟩
      let i : Expr [("k", .int64), ("i", .int64), ("f", .float64), ("s", .utf8)] .int64 := col "i"
      let f : Expr [("k", .int64), ("i", .int64), ("f", .float64), ("s", .utf8)] .float64 := col "f"
      let s : Expr [("k", .int64), ("i", .int64), ("f", .float64), ("s", .utf8)] .utf8 := col "s"
      let um {u : DType} (rot : String) (a : AggExpr _ u) (todo : Bool := true) : IO Unit := do
        mede s!"{rot} {n} linhas, {m} grupos" (some fun _ => (d.groupBy ["k"]).agg (.cons "x" (pelasListas a) .nil)) (fun T _ => (d.groupBy ["k"]).agg (.cons "x" a .nil) T)
        if todo && m == 265 then
          mede s!"{rot} {n} linhas, tudo" (some fun _ => d.agg (.cons "x" (pelasListas a) .nil)) (fun T _ => d.agg (.cons "x" a .nil) T)
      um "first" f.first
      um "last" f.last
      um "nUnique int64" i.nUnique
      um "nUnique float64" f.nUnique
      um "nUnique utf8" s.nUnique
      um "mean int64" i.mean
      um "std float64" f.std
      um "std int64" i.std
      um "median float64" f.median
      um "quantile int64" (i.quantile 0.9)
      mede s!"std, first e sum {n} linhas, {m} grupos" (some fun _ => (d.groupBy ["k"]).agg (.cons "x" (pelasListas f.std) (.cons "y" i.first (.cons "z" f.sum .nil))))
        (fun T _ => (d.groupBy ["k"]).agg (.cons "x" f.std (.cons "y" i.first (.cons "z" f.sum .nil))) T)

/-- `group_by(k)` com uma agregação por vez. -/
def benchAgg (n m : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("k", .int64), ("i", .int64), ("j", .int32), ("f", .float64)] :=
      ⟨n, .cons "k" (coluna .int64 n m 11 false h) (.cons "i" (coluna .int64 n 1000 3 false h)
        (.cons "j" (coluna .int32 n 1000 4 true h) (.cons "f" (coluna .float64 n 1000 5 true h) .nil))), h⟩
    let g := d.groupBy ["k"]
    let nome := s!"{n} linhas, {m} grupos"
    mede s!"len {nome}" none (fun T _ => g.agg (.cons "x" len .nil) T)
    mede s!"sum float64 {nome}" none (fun T _ => g.agg (.cons "x" (col "f" : Expr _ .float64).sum .nil) T)
    mede s!"sum int64 {nome}" none (fun T _ => g.agg (.cons "x" (col "i" : Expr _ .int64).sum .nil) T)
    mede s!"sum int32 {nome}" none (fun T _ => g.agg (.cons "x" (col "j" : Expr _ .int32).sum .nil) T)
    mede s!"max int64 {nome}" none (fun T _ => g.agg (.cons "x" (col "i" : Expr _ .int64).max .nil) T)
    mede s!"max float64 {nome}" none (fun T _ => g.agg (.cons "x" (col "f" : Expr _ .float64).max .nil) T)

/-- `group_by` com duas chaves e com texto. -/
def benchChaves (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("a", .int64), ("b", .int64), ("s", .utf8), ("u", .utf8), ("w", .int64), ("f", .float64)] :=
      ⟨n, .cons "a" (coluna .int64 n 265 11 false h) (.cons "b" (Column.ofFnDense n (fun i => Int64.ofNat (mistura i.val 7 13)) h)
        (.cons "s" (coluna .utf8 n 265 3 true h) (.cons "u" (coluna .utf8 n (n / 8) 4 false h) (.cons "w" (coluna .int64 n (n / 8) 6 false h)
          (.cons "f" (coluna .float64 n 1000 5 true h) .nil))))), h⟩
    let as : Aggs _ [("x", .float64)] := .cons "x" (col "f" : Expr _ .float64).sum .nil
    let m := s!"{n} linhas"
    mede s!"a,b {m}" none (fun T _ => (d.groupBy ["a", "b"]).agg as T)
    mede s!"a,s {m}" none (fun T _ => (d.groupBy ["a", "s"]).agg as T)
    mede s!"s {m}" none (fun T _ => (d.groupBy ["s"]).agg as T)
    mede s!"u {m}" none (fun T _ => (d.groupBy ["u"]).agg as T)
    mede s!"w,b {m}" none (fun T _ => (d.groupBy ["w", "b"]).agg as T)
/-- `agg` no frame todo, uma agregação por vez. `antes`: materializa as linhas, como a definição. -/
def benchTodo (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    for nulos in [false, true] do
      let d : DataFrame [("i", .int64), ("j", .int32), ("f", .float64)] :=
        ⟨n, .cons "i" (coluna .int64 n 1000 3 nulos h) (.cons "j" (coluna .int32 n 1000 4 nulos h)
          (.cons "f" (coluna .float64 n 1000 5 nulos h) .nil)), h⟩
      let i : Expr [("i", .int64), ("j", .int32), ("f", .float64)] .int64 := col "i"
      let j : Expr [("i", .int64), ("j", .int32), ("f", .float64)] .int32 := col "j"
      let f : Expr [("i", .int64), ("j", .int32), ("f", .float64)] .float64 := col "f"
      let um {α : Schema} (rot : String) (as : Aggs _ α) (ref : Bool := false) : IO Unit :=
        mede s!"todo {rot} {n} linhas nulos={nulos}" (if ref then some fun _ => DataFrame.ofRows α [as.eval d.toRows.zipIdx] else none)
          (fun T _ => d.agg as T)
      um "sum e mean float64" (.cons "a" f.sum (.cons "b" f.mean .nil)) true
      um "sum float64" (.cons "a" f.sum .nil)
      um "sum int64" (.cons "a" i.sum .nil)
      um "sum int32" (.cons "a" j.sum .nil)
      um "max int64" (.cons "a" i.max .nil)
      um "min int32" (.cons "a" j.min .nil)
      um "max float64" (.cons "a" f.max .nil)
      um "min float64" (.cons "a" f.min .nil)
      um "count" (.cons "a" f.count .nil)
      um "mean int64" (.cons "a" i.mean .nil)
      um "std float64" (.cons "a" f.std .nil)

/-- Filtro e `sort` de `float64`: comparam com a ordem do polars. -/
def benchOrdem (n : Nat) : IO Unit := do
  if h : n * 8 < USize.size then
    let d : DataFrame [("f", .float64), ("i", .int64)] :=
      ⟨n, .cons "f" (coluna .float64 n n 5 true h) (.cons "i" (coluna .int64 n n 3 false h) .nil), h⟩
    let f : Expr [("f", .float64), ("i", .int64)] .float64 := col "f"
    let i : Expr [("f", .float64), ("i", .int64)] .int64 := col "i"
    let nome := s!"{n} linhas"
    mede s!"filter f < 1000 {nome}" none (fun _ _ => d.filterE (f.lt (.lit (some 1000.0))))
    mede s!"filter f > 1000 {nome}" none (fun _ _ => d.filterE (f.gt (.lit (some 1000.0))))
    mede s!"filter i > 1000 {nome}" none (fun _ _ => d.filterE (i.gt (.lit (some 1000))))
    mede s!"sort f {nome}" none (fun T _ => d.sort [DataFrame.asc f] T)
    mede s!"sort f desc {nome}" none (fun T _ => d.sort [DataFrame.desc f] T)
    mede s!"sort i {nome}" none (fun T _ => d.sort [DataFrame.asc i] T)
    let e : DataFrame [("f", .float64), ("i", .int64), ("g", .int64)] :=
      ⟨n, .cons "f" (coluna .float64 n n 5 true h) (.cons "i" (coluna .int64 n n 3 false h) (.cons "g" (coluna .int64 n 265 9 false h) .nil)), h⟩
    mede s!"sort g, f desc {nome}" none (fun T _ => e.sort [DataFrame.asc (col "g" : Expr _ .int64), DataFrame.desc (col "f" : Expr _ .float64)] T)
    for m in [265, n / 4] do
      let u : DataFrame [("s", .utf8), ("i", .int64)] := ⟨n, .cons "s" (coluna .utf8 n m 5 true h) (.cons "i" (coluna .int64 n n 3 false h) .nil), h⟩
      mede s!"sort s ({m} textos) {nome}" none (fun T _ => u.sort [DataFrame.asc (col "s" : Expr _ .utf8)] T)

def bench (n : Nat) : IO Unit := do
  for t in [DType.int64, .utf8] do
    benchUnique t 10000 1000 true
    benchUnique t n 265 false
    benchUnique t n (n / 4) false
  for t in [DType.int64, .utf8] do
    benchJoin t 4000 500 500 true
    benchJoin t n (n / 8) (n / 8) false

def main (args : List String) : IO UInt32 := do
  match args with
  | "--bench-agg" :: rest =>
    let n := (rest.head?.bind (·.toNat?)).getD 1000000
    for m in [265, 20000, n / 8, n / 2] do benchAgg n m
    return 0
  | "--bench-grupo" :: rest => benchPorGrupo ((rest.head?.bind (·.toNat?)).getD 1000000); return 0
  | "--bench-chaves" :: rest => benchChaves ((rest.head?.bind (·.toNat?)).getD 1000000); return 0
  | "--bench-todo" :: rest => benchTodo ((rest.head?.bind (·.toNat?)).getD 3000000); return 0
  | "--bench-ordem" :: rest => benchOrdem ((rest.head?.bind (·.toNat?)).getD 1000000); return 0
  | "--bench-expr" :: rest => benchExpr ((rest.head?.bind (·.toNat?)).getD 1000000); return 0
  | "--bench" :: rest => bench ((rest.head?.bind (·.toNat?)).getD 1000000); return 0
  | "--parte" :: resto =>
    if let [s] := resto then
      if let [some i, some k] := (s.splitOn "/").map (·.toNat?) then
        if 1 ≤ i && i ≤ k then
          parteDe.set (i - 1, k)
          return ← testes
    IO.eprintln "uso: execucao --parte i/k, com 1 ≤ i ≤ k"
    return 2
  | _ => testes
