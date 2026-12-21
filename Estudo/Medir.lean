import Tabulean
open Tabulean DataFrame

/-! O que os dois bancos de medidas do estudo têm em comum. -/

def ok {α : Type} (x : Except String α) : IO α := IO.ofExcept x

@[noinline, nospecialize] def medir {α : Type} (nome : String) (reps : Nat) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit := do
  if let some so ← IO.getEnv "MEM" then
    unless so == nome do return
    IO.println s!"pronto;{nome};{← IO.Process.getPID}"; (← IO.getStdout).flush
    let _ ← (← IO.getStdin).getLine
    let vivos ← IO.mkRef (none : Option ((Nat → α) × α))
    let x := f 0
    let r := resumo x
    vivos.set (some (f, x))
    IO.println s!"fim;{nome};{r.1};{r.2}"; (← IO.getStdout).flush
    let _ ← (← IO.getStdin).getLine
    vivos.set none
    IO.Process.exit 0
  if let some so ← IO.getEnv "SO" then unless (so.splitOn ",").any (nome.startsWith ·) do return
  let mut melhor := 0
  let mut gasto := 0
  let mut r : Nat × Float := (0, 0)
  for k in [0:reps] do
    let a ← IO.monoNanosNow
    let x ← IO.lazyPure fun _ => f k
    let b ← IO.monoNanosNow
    melhor := if k == 0 then b - a else min melhor (b - a)
    gasto := gasto + (b - a)
    if k + 1 == reps || gasto > 8000000000 then r := resumo x; break   -- o que passa de 8 s não se repete
  IO.println s!"{nome};{melhor.toFloat / 1e6};{r.1};{r.2}"
  (← IO.getStdout).flush

def medirE {α : Type} (nome : String) (reps : Nat) (f : Nat → Except String α) (resumo : α → Nat × Float) : IO Unit :=
  medir nome reps f fun | .ok x => resumo x | .error e => dbgTrace e fun _ => (0, 0)

def somaF {σ : Schema} (nm : String) [HasCol σ nm .float64] (df : DataFrame σ) : Nat × Float := (df.nrows, (df.col nm).sumF64 16)
def somaI {σ : Schema} (nm : String) [HasCol σ nm .int64] (df : DataFrame σ) : Nat × Float := (df.nrows, Float.ofInt ((df.col nm).sumI64 16).toInt)

def coluna (t : DType) (n : Nat) (b : ByteArray) : Except String (Column t n) := Parquet.mkColumn t n { vals := b, offs := .empty, valid := none }
def quadro1 {a : DType} {n : Nat} (x : String) (c : Column a n) : Except String (DataFrame [(x, a)]) :=
  if h : n * 8 < USize.size then .ok ⟨n, .cons x c .nil, h⟩ else .error "grande demais"
def quadro2 {a b : DType} {n : Nat} (x y : String) (c : Column a n) (d : Column b n) : Except String (DataFrame [(x, a), (y, b)]) :=
  if h : n * 8 < USize.size then .ok ⟨n, .cons x c (.cons y d .nil), h⟩ else .error "grande demais"
