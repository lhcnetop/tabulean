import Tabulean

/-! # Medições do modelo de custo de `Proof/ConcGain.lean`

uso: `conc-bench [repetições]`

Mede `parCombine` com 1, 2, 4, 8 e 16 tarefas e compara com `parTime`, calculado com custos medidos aqui mesmo: o bloco, do tempo
com uma thread; e o custo de criar, começar e esperar uma tarefa, de `parCombine` com blocos vazios. O modelo supõe processadores
iguais e livres e memória sem limite de vazão, então a diferença mostra onde ele erra. -/

open Tabulean

/-- `k` passos que não tocam a memória. -/
def spin (x : UInt64) : Nat → UInt64
  | 0 => x
  | k + 1 => spin (x * 6364136223846793005 + 1442695040888963407) k

/-- Menor tempo de `reps` execuções, em ns. A semente muda a cada vez, para o compilador não guardar o resultado. -/
@[noinline] def best (reps : Nat) (f : UInt64 → UInt64) : IO Nat := do
  let mut b := 1000000000000
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    let t0 ← IO.monoNanosNow
    let v := f (r.toUInt64 + t0.toUInt64)
    if v == 12345678 then IO.println "!"
    let t1 ← IO.monoNanosNow
    acc := acc + v
    b := min b (t1 - t0)
  if acc == 42 then IO.println "!"
  return b

/-- `nb` blocos de `k` passos. -/
def cpu (nb k T : Nat) (seed : UInt64) : UInt64 := parCombine nb (fun b => spin (seed + b.val.toUInt64) k) (· + ·) 0 T

def us (ns : Nat) : String := let d := ns / 10; s!"{d / 100}.{if d % 100 < 10 then "0" else ""}{d % 100}"

def ratio (a b : Nat) : String := let r := a * 100 / max b 1; s!"{r / 100}.{if r % 100 < 10 then "0" else ""}{r % 100}"

def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind (·.toNat?)).getD 30
  -- custo de `T` tarefas vazias
  let mut over : List (Nat × Nat) := []
  for T in [2, 4, 8, 16] do over := over ++ [(T, ← best (reps * 20) (cpu T 0 T))]
  IO.println s!"tarefas vazias (us): {over.map fun (T, o) => s!"T={T}: {us o}"}"
  let linha (nome : String) (nb : Nat) (f : Nat → UInt64 → UInt64) : IO Unit := do
    let t1 ← best reps (f 1)
    for T in [1, 2, 4, 8, 16] do
      let t ← if T == 1 then pure t1 else best reps (f T)
      let o := ((over.find? (·.1 == T)).map (·.2)).getD 0
      -- `parTime`: custo das tarefas mais os blocos da mais carregada
      let pred := if T == 1 then t1 else o + (nb + T - 1) / T * t1 / nb
      IO.println s!"{nome} T={T}: medido {us t} us, modelo {us pred} us, ganho {ratio t1 t}x (modelo {ratio t1 pred}x)"
  for k in [10, 100, 1000, 100000] do linha s!"cpu, 256 blocos de {k} passos" 256 (cpu 256 k)
  let soma (nome : String) (n : Nat) : IO Unit := do
    if h : n * 8 < USize.size then
      let c : Column .int64 n := Column.ofFn n (fun i => some (Int64.ofNat i.val)) h
      linha nome (nBlocks n) fun T s => (c.sumI64 T).toUInt64 + s
  soma "soma, 1 mi de int64 (8 MB)" 1000000
  soma "soma, 50 mi de int64 (400 MB)" 50000000
