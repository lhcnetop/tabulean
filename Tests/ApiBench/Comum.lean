import Tabulean
open Tabulean DataFrame

/-! O que as medições de `api-bench` têm em comum: o cronômetro e os resumos conferidos por `scripts/bench.py`. -/

def pedida (nome : String) : IO Bool := do
  match ← IO.getEnv "API_BENCH_SO" with
  | some so => return (so.splitOn ",").contains nome
  | none => return true

/-- Mantém `x` vivo até aqui. O Lean solta cada tabela depois do último uso, e o Python, só no fim: sem isto, a memória
de antes de cada consulta não se compara. -/
@[noinline, nospecialize] def vivoAteAqui {α : Type} (x : α) : IO Unit := do
  let r ← IO.mkRef (none : Option α)
  r.set (some x)

/-- Faz `f k` inteiro aqui. Um `let` puro poderia ser movido pelo compilador para depois do cronômetro. -/
@[noinline, nospecialize] def faz {α : Type} (f : Nat → α) (k : Nat) : IO α := IO.lazyPure fun _ => f k

/-- Faz `f` uma vez, para `scripts/bench_mem.py` medir a memória de fora: o protocolo está lá. As entradas da consulta,
presas em `f`, e o resultado continuam vivos até a segunda espera. -/
@[noinline, nospecialize] def medirMemoria {α : Type} (nome : String) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit := do
  let entrada ← IO.getStdin
  let saida ← IO.getStdout
  let vivos ← IO.mkRef (none : Option ((Nat → α) × α))
  saida.putStrLn s!"pronto;{nome};{← IO.Process.getPID}"
  saida.flush
  let _ ← entrada.getLine
  let x ← faz f 0
  let r := resumo x
  saida.putStrLn s!"fim;{nome};{r.1};{r.2}"
  saida.flush
  let _ ← entrada.getLine
  vivos.set (some (f, x))

/-- Repete `f` por `segundos`, para `scripts/bench_perfil.py` ver de fora onde o tempo é gasto: o protocolo está lá. A primeira
execução, que ainda pede memória ao sistema, fica antes. -/
@[noinline, nospecialize] def perfilar {α : Type} (nome : String) (segundos : Nat) (f : Nat → α) : IO Unit := do
  let entrada ← IO.getStdin
  let saida ← IO.getStdout
  let _ ← faz f 0
  saida.putStrLn s!"pronto;{nome};{← IO.Process.getPID}"
  saida.flush
  let _ ← entrada.getLine
  let a ← IO.monoNanosNow
  let mut k := 0
  let mut b := a
  repeat
    k := k + 1
    let _ ← faz f k
    b ← IO.monoNanosNow
    if b - a ≥ segundos * 1000000000 then break
  saida.putStrLn s!"fim;{nome};{k};{(b - a).toFloat / 1e6 / k.toFloat}"
  saida.flush
  let _ ← entrada.getLine

/-- Mede cada modo da consulta `nome`, até o resultado inteiro estar pronto, e imprime `nome;modo;ms;linhas;soma`. Os modos se
alternam a cada repetição, e um para quando passa de 4 s. O resumo, que só confere, fica fora do tempo: do outro lado também
(`scripts/bench_modos.py`). O índice da repetição impede que o compilador tire o cálculo do laço.

Os modos da API pública são `eager`, os verbos do `DataFrame`; `lazy`, o plano (`df.lazy … run`, ou `scanParquet`); e
`readWhere`, a leitura que pula grupos de linhas. `teto` é outra coisa: um kernel interno, que o usuário da API não alcança. -/
@[noinline, nospecialize] def medirModos {α : Type} (nome : String) (reps : Nat) (fs : List (String × (Nat → α)))
    (resumo : α → Nat × Float) : IO Unit := do
  unless ← pedida nome do return
  if (← IO.getEnv "API_BENCH_MEM").isSome then
    let modo := (← IO.getEnv "API_BENCH_MODO").getD "eager"
    if let some (_, f) := fs.find? (·.1 == modo) then medirMemoria nome f resumo
    return
  if let some seg := (← IO.getEnv "API_BENCH_PERFIL").bind String.toNat? then
    let modo := (← IO.getEnv "API_BENCH_MODO").getD "eager"
    if let some (_, f) := fs.find? (·.1 == modo) then perfilar nome seg f
    return
  let todas := (← IO.getEnv "API_BENCH_TODAS").isSome
  let mut ms : Array (Nat × Nat × Nat × Float) := (fs.map fun _ => (0, 0, 0, 0)).toArray
  for k in [0:reps] do
    let mut i := 0
    for (modo, f) in fs do
      let (melhor, total, _) := ms[i]!
      unless k > 0 && total > 4000000000 do
        let a ← IO.monoNanosNow
        let x ← faz f k
        let b ← IO.monoNanosNow
        if todas then IO.eprintln s!"{nome} {modo} #{k}: {(b - a).toFloat / 1e6} ms"
        ms := ms.set! i (if k == 0 then b - a else min melhor (b - a), total + (b - a), resumo x)
      i := i + 1
  for ((modo, _), melhor, _, n, s) in fs.zip ms.toList do
    IO.println s!"{nome};{modo};{melhor.toFloat / 1e6};{n};{s}"

/-- Uma consulta que só tem o modo `eager`. -/
@[inline] def medir {α : Type} (nome : String) (reps : Nat) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit :=
  medirModos nome reps [("eager", f)] resumo

/-- O tempo de um kernel interno que faz a mesma consulta numa passada. Não conta como tempo do Tabulean. -/
@[noinline, nospecialize] def medirTeto {α : Type} (nome : String) (reps : Nat) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit := do
  if (← IO.getEnv "API_BENCH_MEM").isSome || (← IO.getEnv "API_BENCH_PERFIL").isSome || (← IO.getEnv "API_BENCH_GRAVA").isSome then return
  medirModos nome reps [("teto", f)] resumo

/-- Como `medirModos`. Com a variável `API_BENCH_GRAVA`, não mede: grava o resultado de cada modo em
`PASTA/nome.modo.parquet`, para `bench.py confere` comparar linha a linha com o do polars. -/
@[noinline, nospecialize] def medirModosDF {σ : Schema} (nome : String) (reps : Nat) (fs : List (String × (Nat → DataFrame σ)))
    (resumo : DataFrame σ → Nat × Float) (distinct : σ.Distinct := by distinct_columns) : IO Unit := do
  match ← IO.getEnv "API_BENCH_GRAVA" with
  | none => medirModos nome reps fs resumo
  | some pasta => if ← pedida nome then
      for (modo, f) in fs do (f 0).writeParquet s!"{pasta}/{nome}.{modo}.parquet" {} distinct

@[inline] def medirDF {σ : Schema} (nome : String) (reps : Nat) (f : Nat → DataFrame σ)
    (resumo : DataFrame σ → Nat × Float) (distinct : σ.Distinct := by distinct_columns) : IO Unit :=
  medirModosDF nome reps [("eager", f)] resumo distinct

/-- `os_dois! df p corpo`: a mesma consulta nos modos `eager` e `lazy`. Em `corpo`, `p` é o frame ou o plano dele. -/
macro "os_dois! " d:term:max ppSpace p:ident ppSpace b:term:max : term =>
  `([("eager", fun _ => let $p := $d; $b), ("lazy", fun _ => let $p := DataFrame.lazy $d; PlanOf.run $b)])

/-- `filtra! df e`: o `filter`, que tem outro nome no `DataFrame`, nos dois modos. -/
macro "filtra! " d:term:max ppSpace e:term:max : term =>
  `([("eager", fun _ => DataFrame.filterE $d $e), ("lazy", fun _ => PlanOf.run (PlanOf.filter (DataFrame.lazy $d) $e))])

/-- O arquivo, dependendo de `k`: sem isto o compilador reaproveita a leitura feita fora da medição. -/
@[noinline] def deNovo (k : Nat) (bs : ByteArray) : ByteArray := if k == 123456789 then .empty else bs

/-- Roda um plano de `scanParquet` sobre um arquivo que já está na memória, como `collectIO` faz depois de ler o disco. -/
def daMemoria {σ : Schema} (bs : ByteArray) (p : ScanPlan σ) : Except String (DataFrame σ) := p.exec fun _ => .ok bs

/-- O resumo de uma leitura, que pode falhar. -/
def seLeu {α : Type} (r : α → Nat × Float) : Except String α → Nat × Float
  | .ok d => r d
  | .error _ => (0, 0)

/-- As consultas que começam num arquivo, já na memória: o `eager` lê as colunas usadas de todos os grupos de linhas; `readWhere`, só
os grupos em que `keep` diz que o filtro pode passar; e `lazy` é o plano de `scanParquet`. `fim` é o que o plano não tem. -/
def doArquivo {σ τ ρ : Schema} (bs : ByteArray) (keep : Option (Parquet.GroupStats σ → Bool)) (f : DataFrame σ → DataFrame ρ)
    (plano : ScanPlan σ → ScanPlan τ) (fim : DataFrame τ → DataFrame ρ) : List (String × (Nat → Except String (DataFrame ρ))) :=
  [("eager", fun k => (Parquet.readBytes σ (deNovo k bs)).map f)] ++
  (keep.map fun kp => ("readWhere", fun k => (Parquet.readWhereBytes σ (deNovo k bs) kp).map f)).toList ++
  [("lazy", fun k => (daMemoria (deNovo k bs) (plano (scanParquet σ "da memória"))).map fim)]

/-- `medirModosDF` para `doArquivo`. -/
def lidoDF {σ : Schema} (nome : String) (reps : Nat) (fs : List (String × (Nat → Except String (DataFrame σ))))
    (resumo : DataFrame σ → Nat × Float) (distinct : σ.Distinct := by distinct_columns) : IO Unit := do
  match ← IO.getEnv "API_BENCH_GRAVA" with
  | none => medirModos nome reps fs (seLeu resumo)
  | some pasta => if ← pedida nome then
      for (modo, f) in fs do (← IO.ofExcept (f 0)).writeParquet s!"{pasta}/{nome}.{modo}.parquet" {} distinct

/-- Linhas e soma de uma coluna. -/
def somaF {σ : Schema} (nm : String) [HasCol σ nm .float64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (df.col nm).sumF64 16)

def somaI {σ : Schema} (nm : String) [HasCol σ nm .int64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, Float.ofInt ((df.col nm).sumI64 16).toInt)

def somaI32 {σ : Schema} (nm : String) [HasIdx σ nm .int32] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (somaI "s" (df.select sel![s := (Tabulean.col nm : Expr σ .int32).cast .int64])).2)

def ok {α : Type} (x : Except String α) : IO α := IO.ofExcept x
