import Tests.ApiBench.Comum
open Tabulean DataFrame

/-! Quanto custa achar as linhas do `semiJoin` e do `join` por uma chave inteira, com a tabela encadeada (`antes`) e com o que a API usa
hoje (`agora`), em chaves sintéticas. Mostra onde ficam os limites de `Compute/KeyTab.lean` e de `Compute/ChainFilter.lean`.

  lake build join-bench
  LEAN_NUM_THREADS=1 .lake/build/bin/join-bench TAREFAS REPS [faixa | formas | repetidas]

* `faixa`: a direita tem `nr` chaves, uma a cada `f` valores, e a esquerda sorteia na faixa toda; com `ordem`, a esquerda está em ordem.
* `formas`: chaves espalhadas em 64 bits, com muitos, metade e poucos pares; direita bem maior que a esquerda; direita minúscula.

Cada linha é `caso|medida;eager;ms;linhas;0`. -/

namespace JoinBench

@[noinline] def chaves (n : Nat) (h : n * 8 < USize.size) (f : UInt64 → UInt64) : Buf UInt64 n := Buf.ofFn n (fun i => f (UInt64.ofNat i.val)) h

def mistura (x : UInt64) : UInt64 :=
  let h := (x + 0x1234567) * 0x9E3779B97F4A7C15
  let h := (h ^^^ (h >>> 31)) * 0xD6E8FEB86659FD93
  h ^^^ (h >>> 29)

@[noinline] def semiAntes {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  Chain.selS (fun _ => true) (fun i => cl.get i) (fun _ => true) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) hr T (fun _ b => b) false

@[noinline] def semiAgora {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  matchIdxU64 none cl none cr false true hr T

@[noinline] def joinAntes {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hl : nl * 8 < USize.size) (hr : nr < USize.size) (T : Nat) :
    Option (Buf UInt32 nl) :=
  Chain.lookS? (fun _ => true) (fun i => cl.get i) (fun _ => true) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) hr hl T false

@[noinline] def joinAgora {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hl : nl * 8 < USize.size) (hr : nr < USize.size) (T : Nat) :
    Option (Buf UInt32 nl) := lookU64 none cl none cr hl hr T

@[noinline] def paresAntes {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) :
    Array (Fin nl) × Array (Fin nr) :=
  Chain.pairsS (fun _ => true) (fun i => cl.get i) (fun _ => true) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) (fun r => r) none
    (by omega) (by omega) T false

@[noinline] def paresAgora {nl nr : Nat} (cl : Buf UInt64 nl) (cr : Buf UInt64 nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) :
    Array (Fin nl) × Array (Fin nr) := pairsU64 none cl none cr (fun r => r) none (by omega) (by omega) T

def linhas {n : Nat} (a : Array (Fin n)) : Nat × Float := (a.size, 0)
def pares {n : Nat} : Option (Buf UInt32 n) → Nat × Float
  | none => (0, 0)
  | some b => (foldR (fun (a : Nat) i => if b.get i == 0 then a else a + 1) 0 n 0, 0)

/-- `esq` e `dir`: a chave de cada linha. -/
def caso (nome : String) (nl nr : Nat) (esq dir : UInt64 → UInt64) (T reps : Nat) : IO Unit := do
  if hl : nl * 8 < USize.size then
  if hr : nr * 8 < USize.size then
    let cl := chaves nl hl esq
    let cr := chaves nr hr dir
    medir s!"{nome}|semi antes" reps (fun _ => semiAntes cl cr (by omega) T) linhas
    medir s!"{nome}|semi agora" reps (fun _ => semiAgora cl cr (by omega) T) linhas
    medir s!"{nome}|join antes" reps (fun _ => joinAntes cl cr hl (by omega) T) pares
    medir s!"{nome}|join agora" reps (fun _ => joinAgora cl cr hl (by omega) T) pares

/-- Um join em que há chaves repetidas à direita: a busca de uma linha só desiste, e os pares são montados. -/
def repetidas (nome : String) (nl nr : Nat) (esq dir : UInt64 → UInt64) (T reps : Nat) : IO Unit := do
  if hl : nl * 8 < USize.size then
  if hr : nr * 8 < USize.size then
    let cl := chaves nl hl esq
    let cr := chaves nr hr dir
    let conta := fun (p : Array (Fin nl) × Array (Fin nr)) => (p.1.size, 0.0)
    medir s!"{nome}|busca antes" reps (fun _ => joinAntes cl cr hl (by omega) T) pares
    medir s!"{nome}|busca agora" reps (fun _ => joinAgora cl cr hl (by omega) T) pares
    medir s!"{nome}|pares antes" reps (fun _ => paresAntes cl cr hl hr T) conta
    medir s!"{nome}|pares agora" reps (fun _ => paresAgora cl cr hl hr T) conta

/-- A direita vai da última para a primeira: não está na ordem da esquerda. -/
def inversa (nr f : Nat) (r : UInt64) : UInt64 := UInt64.ofNat f * (UInt64.ofNat nr - 1 - r)

def faixa (T reps : Nat) : IO Unit := do
  let nl := 6000000
  for (nr, f) in [(200, 1000), (1000, 1), (1000, 1000), (1000, 60000), (100000, 1), (100000, 8), (100000, 64), (100000, 512),
      (1000000, 1), (1000000, 4), (1000000, 16), (1000000, 64), (1000000, 256)] do
    let q := UInt64.ofNat (nr * f)
    caso s!"{nr} x{f}" nl nr (fun i => mistura i % q) (inversa nr f) T reps
    caso s!"{nr} x{f} ordem" nl nr (fun i => i * q / UInt64.ofNat nl) (inversa nr f) T reps

def formas (T reps : Nat) : IO Unit := do
  let nl := 6000000
  for nr in [200, 45000, 1000000, 3000000] do
    for par in [1, 2, 3, 5, 30] do
      caso s!"espalhadas {nr}, par 1/{par}" nl nr (fun i => mistura (mistura i % UInt64.ofNat (nr * par))) mistura T reps
  for (nl, nr) in [(1000, 6000000), (100000, 6000000), (1000000, 6000000), (3000000, 6000000), (6000000, 6000000)] do
    caso s!"{nl} em {nr}" nl nr (fun i => mistura i % UInt64.ofNat nr) (inversa nr 1) T reps
  for (nl, nr, f) in [(10, 10, 1), (100, 100, 10), (1000, 10, 100), (1000, 1000, 1), (10000, 1000, 10)] do
    caso s!"pequena {nl} e {nr} x{f}" nl nr (fun i => mistura i % UInt64.ofNat (nr * f)) (inversa nr f) T (reps * 100)

/-- Os `join` das consultas 14, 9 e 3 do TPC-H, que têm chaves repetidas à direita. -/
def muitos (T reps : Nat) : IO Unit := do
  repetidas "200k em 75k x200k" 200000 75000 (· + 1) (fun r => mistura r % 200000 + 1) T reps
  repetidas "2M em 750k x2M" 2000000 750000 (· + 1) (fun r => mistura r % 2000000 + 1) T reps
  repetidas "1,5M em 320k x6M" 1500000 320000 (· * 4) (fun r => mistura r % 1500000 * 4) T reps
  repetidas "1,5M em 3M x6M" 1500000 3000000 (· * 4) (fun r => mistura r % 1500000 * 4) T reps
  repetidas "6M em 1M x100k" 6000000 200000 (fun i => mistura i % 1000000) (fun r => mistura r % 100000) T reps

end JoinBench

def main (args : List String) : IO Unit := do
  let T := (args.getD 0 "1").toNat!
  let reps := (args.getD 1 "3").toNat!
  if args.getD 2 "faixa" == "faixa" then JoinBench.faixa T reps
  if args.getD 2 "formas" == "formas" then JoinBench.formas T reps
  if args.getD 2 "repetidas" == "repetidas" then JoinBench.muitos T reps
