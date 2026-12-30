import Tabulean.Compute.Lanes
import Tabulean.Compute.BufPar

/-! # Várias tarefas podem escrever no mesmo buffer?

Não. O Lean só escreve no lugar quando o objeto tem um dono só **e** nunca foi visto por outra tarefa: `lean_is_exclusive` (`lean.h`) exige
o contador de uma thread, e tudo o que entra ou sai de um `Task` passa a ter o contador atômico, para sempre. Uma escrita depois disso copia
o buffer inteiro. Este programa mede:

| caso | o que faz |
|---|---|
| `direto` | uma tarefa só escreve `n` palavras num buffer novo |
| `bastao` | o buffer passa de tarefa em tarefa, e cada uma escreve o seu trecho |
| `junta` | os trechos são calculados em `T` tarefas e copiados pela principal (`Cat.catT?`, como hoje) |
| `so_junta` | só a cópia: os trechos já estão prontos |
| `misto` | a principal calcula os primeiros trechos direto no destino, e copia os das outras tarefas |
-/

open Tabulean

def ms (k : Nat) (f : Nat → IO UInt64) : IO (Float × UInt64) := do
  let mut best := 1e18
  let mut s := 0
  for r in [0:k] do
    let t0 ← IO.monoNanosNow
    let x ← f r
    let t1 ← IO.monoNanosNow
    s := s + x
    best := min best ((t1 - t0).toFloat / 1e6)
  return (best, s)

/-- Escreve `lo ≤ i < hi`. -/
@[specialize] def enche (g : USize → UInt64) (a : ByteArray) (i hi : USize) : Nat → ByteArray
  | 0 => a
  | k + 1 => if i < hi then enche g (Raw.wr64 a i (g i)) (i + 1) hi k else a

@[inline] def conta (r : USize) (i : USize) : UInt64 := ((i + r) * (0x9E3779B97F4A7C15 : USize) ^^^ (i >>> (7 : USize))).toUInt64

@[noinline] def direto (n : Nat) (r : USize) : ByteArray := enche (conta r) (ByteArray.replicate (8 * n) 0) 0 (USize.ofNat n) n

/-- O buffer vai de uma tarefa para a outra. -/
@[noinline] def bastao (n T : Nat) (r : USize) : ByteArray :=
  let q := n / T
  ((List.range T).foldl (fun (tk : Task ByteArray) t => tk.map fun a => enche (conta r) a (USize.ofNat (t * q)) (USize.ofNat ((t + 1) * q)) q)
    (Task.pure (ByteArray.replicate (8 * n) 0))).get

@[noinline] def junta (n T : Nat) (h : n * 8 < USize.size) (r : USize) : ByteArray :=
  (Buf.ofFnT (α := UInt64) n (fun i => conta r (USize.ofNat i.val)) h T).bytes

@[noinline] def trechos (n T : Nat) (h : n * 8 < USize.size) (r : USize) : List (Task ((m : Nat) × Buf UInt64 m)) :=
  lanes (nBlocks n) T fun b => Buf.blockFn (fun i : Fin n => conta r (USize.ofNat i.val)) h b

@[noinline] def soJunta (n : Nat) (ts : List (Task ((m : Nat) × Buf UInt64 m))) : ByteArray :=
  match Cat.catT? ts n with | some b => b.bytes | none => .empty

/-- A principal faz `k` blocos direto no destino, e copia os outros. -/
@[noinline] def misto (n T k : Nat) (h : n * 8 < USize.size) (r : USize) : ByteArray :=
  let ts := (lanes (nBlocks n) T fun b => if b.val < k then ⟨0, Buf.ofFn 0 (fun i => i.elim0) (by omega)⟩ else
    Buf.blockFn (fun i : Fin n => conta r (USize.ofNat i.val)) h b)
  let a := (List.range (k * blockSize)).foldl (fun (a : ByteArray) _ => a) (ByteArray.emptyWithCapacity (8 * n))
  let a := empurra (conta r) a 0 (USize.ofNat (k * blockSize)) (k * blockSize)
  (ts.drop k).foldl (fun (a : ByteArray) t => a ++ t.get.2.bytes) a
where
  @[specialize] empurra (g : USize → UInt64) (a : ByteArray) (i hi : USize) : Nat → ByteArray
    | 0 => a
    | k + 1 => if i < hi then
        let w := g i
        empurra g ((((((((a.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8) (i + 1) hi k
      else a

@[noinline] def olha (a : ByteArray) : UInt64 := a.size.toUInt64 + Raw.rd64 a (a.size / 16).toUSize + Raw.rd64 a (a.size / 8 - 1).toUSize

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 3000000
  if h : n * 8 < USize.size then
    let k := 9
    let mostra (nome : String) (x : Float × UInt64) := IO.println s!"{nome};{x.1};{x.2}"
    mostra "direto" (← ms k fun r => return olha (direto n r.toUSize))
    for T in [2, 4, 16] do
      mostra s!"bastao {T}" (← ms 3 fun r => return olha (bastao n T r.toUSize))
      mostra s!"junta {T}" (← ms k fun r => return olha (junta n T h r.toUSize))
    let ts := trechos n 16 h 0
    let mut s := 0
    for t in ts do s := s + t.get.1
    mostra s!"so_junta ({s})" (← ms k fun _ => return olha (soJunta n ts))
    -- quanto é memória nova: a mesma cópia para um destino que já existe
    let a := soJunta n ts
    let mut dest := ByteArray.replicate (8 * n) 1
    let mut best := 1e18
    for _ in [0:k] do
      let t0 ← IO.monoNanosNow
      dest := a.copySlice 0 dest 0 (8 * n)
      let t1 ← IO.monoNanosNow
      best := min best ((t1 - t0).toFloat / 1e6)
    mostra "copia_sem_memoria_nova" (best, olha dest)
