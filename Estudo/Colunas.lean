import Tabulean

/-! # Copiar linhas de várias colunas: uma coluna por vez ou várias juntas?

Hoje, acima de 262.144 linhas, `Cols.takeFn` faz uma coluna por vez, em `T` tarefas, e uma tarefa só junta os pedaços de todas. Aqui cada
coluna é uma tarefa que usa `q` tarefas; com `q = 1`, ela escreve direto no destino, sem pedaços. -/

open Tabulean

@[specialize] def Tabulean.Cols.takeQ : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Fin n) → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _ => .nil
  | _ :: _, _, _, .cons nm c rest, idx, h, q =>
    let tk := Task.spawn fun _ => c.takeFn idx h q
    let rest' := rest.takeQ idx h q
    .cons nm tk.get rest'

def mk (n : Nat) (h : n * 8 < USize.size) : (k : Nat) → (σ : Schema) × Cols σ n
  | 0 => ⟨[], .nil⟩
  | k + 1 =>
    let r := mk n h k
    ⟨(s!"c{k}", .int64) :: r.1, .cons s!"c{k}" ⟨Buf.ofFn n (fun i => UInt64.ofNat (i.val * (2 * k + 3))) h, none⟩ r.2⟩

def olhaC : {σ : Schema} → {n : Nat} → Cols σ n → UInt64
  | _, _, .nil => 0
  | (_, .int64) :: _, n, .cons _ c rest =>
    (match n, c with | 0, _ => 0 | n + 1, c => (c.get ⟨n / 2, by omega⟩).elim 0 Int64.toUInt64) + olhaC rest
  | _, _, .cons _ _ rest => olhaC rest

@[noinline] def hoje {σ : Schema} {n m : Nat} (hn : 0 < n) (cs : Cols σ n) (b : Buf UInt32 m) (h : m * 8 < USize.size) (T : Nat) : UInt64 :=
  olhaC (cs.takeFn (selAt hn b) h T)

@[noinline] def juntas {σ : Schema} {n m : Nat} (hn : 0 < n) (cs : Cols σ n) (b : Buf UInt32 m) (h : m * 8 < USize.size) (q : Nat) : UInt64 :=
  olhaC (cs.takeQ (selAt hn b) h q)

def mede (k : Nat) (f : Unit → UInt64) : IO (Float × UInt64) := do
  let mut best := 1e18
  let mut s := 0
  for _ in [0:k] do
    let t0 ← IO.monoNanosNow
    let x ← (fun _ => pure (f ()) : Unit → IO UInt64) ()
    let t1 ← IO.monoNanosNow
    s := s + x
    best := min best ((t1 - t0).toFloat / 1e6)
  return (best, s)

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 3000000
  let reps := (args[1]?.bind String.toNat?).getD 7
  if h : n * 8 < USize.size ∧ 0 < n then
    for k in [1, 2, 4, 8, 12, 19] do
      let ⟨σ, cs⟩ := mk n h.1 k
      -- quais linhas: `p` em 100, em ordem; ou todas, fora de ordem
      for (nome, p) in [("10%", 10), ("50%", 50), ("99%", 99), ("espalhadas", 0)] do
        let a : Array UInt32 := if p = 0 then (Array.range n).map fun i => UInt32.ofNat (i * 1000003 % n)
          else ((Array.range n).filter fun i => (i * 7919) % 100 < p).map UInt32.ofNat
        let m := a.size
        if hm : m * 8 < USize.size then
          let b : Buf UInt32 m := Buf.ofFn m (fun j => a[j]) (by show m * 4 < _; omega)
          let mut linha := s!"{k} colunas; {nome}"
          let (t, s) ← mede reps fun _ => hoje h.2 cs b hm 16
          linha := linha ++ s!"; hoje {t}"
          for q in [1, 2, 4, 8, 16] do
            let (t, s') ← mede reps fun _ => juntas h.2 cs b hm q
            if s' != s then throw (IO.userError "diferente")
            linha := linha ++ s!"; q{q} {t}"
          IO.println linha
          (← IO.getStdout).flush
