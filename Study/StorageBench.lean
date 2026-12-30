import Tabulean

/-! O que muda se a coluna `float64` for guardada em `FloatArray`, e não em bytes: quanto custa ler do Parquet (os valores chegam em bytes),
quanto custa uma chave de hash ou de ordenação (que precisa dos bits), e quanto se ganha na conta. 3 milhões de linhas, uma thread. -/

open Tabulean

axiom semLimite {p : Prop} : p  -- medida descartável: o axioma só dispensa os limites

@[inline] def rd (a : ByteArray) (i : USize) : UInt64 := a.ugetUInt64LE (i * 8) semLimite
@[inline] def wr (a : ByteArray) (i : USize) (v : UInt64) : ByteArray := a.usetUInt64LE (i * 8) v semLimite

@[specialize] partial def laco {α : Type} (f : USize → α → α) (n i : USize) (s : α) : α := if i < n then laco f n (i + 1) (f i s) else s

@[noinline] def leBytes (a : ByteArray) (n : Nat) (o : ByteArray) : ByteArray := a.copySlice 0 o 0 (n * 8)
@[noinline] def leFloats (a : ByteArray) (n : Nat) (o : FloatArray) : FloatArray := laco (fun i o => o.uset i (Float.ofBits (rd a i)) semLimite) n.toUSize 0 o
@[noinline] def leDecode (a : ByteArray) (n : Nat) (o : FloatArray) : FloatArray := laco (fun i o => o.uset i (FloatDecode.decode (rd a i)) semLimite) n.toUSize 0 o
@[noinline] def gravaBytes (a : FloatArray) (n : Nat) (o : ByteArray) : ByteArray := laco (fun i o => wr o i (a.uget i semLimite).toBits) n.toUSize 0 o
@[noinline] def chaveBytes (a : ByteArray) (n : Nat) (s : UInt64) : UInt64 := laco (fun i s => (s ^^^ rd a i) * 0x9E3779B97F4A7C15) n.toUSize 0 s
@[noinline] def chaveFloats (a : FloatArray) (n : Nat) (s : UInt64) : UInt64 := laco (fun i s => (s ^^^ (a.uget i semLimite).toBits) * 0x9E3779B97F4A7C15) n.toUSize 0 s
@[noinline] def somaBytes (a : ByteArray) (n : Nat) (s : Float) : Float := laco (fun i s => s + FloatDecode.decode (rd a i)) n.toUSize 0 s
@[noinline] def somaFloats (a : FloatArray) (n : Nat) (s : Float) : Float := laco (fun i s => s + a.uget i semLimite) n.toUSize 0 s

def mede {α : Type} (nome : String) (o : α) (f : α → α) : IO Unit := do
  let mut o := o
  let mut melhor := 1000000000
  for _ in [0:30] do
    let t0 ← IO.monoNanosNow
    o ← pure (f o)
    let t1 ← IO.monoNanosNow
    melhor := min melhor (t1 - t0)
  IO.println s!"{nome}: {(melhor / 10000).toFloat / 100} ms"

def main : IO Unit := do
  let n := 3000000
  let mut a := ByteArray.mk (Array.replicate (n * 8) 0)
  let mut f := FloatArray.mk (Array.replicate n 0.0)
  for i in [0:n] do
    let x := (i * 7919 % 100003).toFloat / 100 - 300
    a := wr a i.toUSize x.toBits; f := f.uset i.toUSize x semLimite
  let ob := ByteArray.mk (Array.replicate (n * 8) 0)
  let of' := FloatArray.mk (Array.replicate n 0.0)
  mede "ler do Parquet para bytes (cópia de blocos)     " ob (leBytes a n)
  mede "ler do Parquet para FloatArray, ofBits          " of' (leFloats a n)
  mede "ler do Parquet para FloatArray, decode          " of' (leDecode a n)
  mede "gravar no Parquet a partir de FloatArray        " ob (gravaBytes f n)
  mede "chave de hash, bytes                            " 0 (chaveBytes a n)
  mede "chave de hash, FloatArray                       " 0 (chaveFloats f n)
  mede "soma, bytes com decode                          " 0 (somaBytes a n)
  mede "soma, FloatArray                                " 0 (somaFloats f n)
