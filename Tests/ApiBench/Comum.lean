import Tabulean
open Tabulean DataFrame

/-! O que as medições de `api-bench` têm em comum: o cronômetro e os resumos conferidos por `scripts/bench.py`. -/

def pedida (nome : String) : IO Bool := do
  match ← IO.getEnv "API_BENCH_SO" with
  | some so => return (so.splitOn ",").contains nome
  | none => return true

/-- Mede `f`. O índice da repetição impede que o compilador tire o cálculo do laço. -/
@[noinline, nospecialize] def medir {α : Type} (nome : String) (reps : Nat) (f : Nat → α)
    (resumo : α → Nat × Float) : IO Unit := do
  unless ← pedida nome do return
  let mut melhor := 0
  let mut total := 0
  let mut r : Nat × Float := (0, 0)
  for k in [0:reps] do
    if k > 0 && total > 4000000000 then break
    let a ← IO.monoNanosNow
    let x := f k
    if (resumo x).1 == 123456789 then IO.println ""   -- força a avaliação
    let b ← IO.monoNanosNow
    melhor := if k == 0 then b - a else min melhor (b - a)
    total := total + (b - a)
    if (← IO.getEnv "API_BENCH_TODAS").isSome then IO.eprintln s!"{nome} #{k}: {(b - a).toFloat / 1e6} ms"
    r := resumo x
  IO.println s!"{nome};{melhor.toFloat / 1e6};{r.1};{r.2}"

/-- Como `medir`. Com a variável `API_BENCH_GRAVA`, não mede: grava o resultado em `PASTA/nome.parquet`, para
`bench.py confere` comparar linha a linha com o do polars. -/
@[noinline, nospecialize] def medirDF {σ : Schema} (nome : String) (reps : Nat) (f : Nat → DataFrame σ)
    (resumo : DataFrame σ → Nat × Float) (distinct : σ.Distinct := by distinct_columns) : IO Unit := do
  match ← IO.getEnv "API_BENCH_GRAVA" with
  | none => medir nome reps f resumo
  | some pasta => if ← pedida nome then (f 0).writeParquet s!"{pasta}/{nome}.parquet" {} distinct

/-- Linhas e soma de uma coluna, pelo kernel paralelo: acrescenta pouco ao tempo. -/
def somaF {σ : Schema} (nm : String) [HasCol σ nm .float64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (df.col nm).sumF64 16)

def somaI {σ : Schema} (nm : String) [HasCol σ nm .int64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, Float.ofInt ((df.col nm).sumI64 16).toInt)

def somaI32 {σ : Schema} (nm : String) [HasIdx σ nm .int32] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (somaI "s" (df.select sel![s := (Tabulean.col nm : Expr σ .int32).cast .int64])).2)

def ok {α : Type} (x : Except String α) : IO α := IO.ofExcept x
