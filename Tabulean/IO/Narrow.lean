import Tabulean.IO.Kernels

/-! # Decimais gravados em 4 bytes ou em bytes *big-endian*

Na memória um decimal ocupa 8 bytes. O Parquet também o guarda em INT32 (até 9 dígitos) e em FIXED_LEN_BYTE_ARRAY, um inteiro com sinal de
`k` bytes com o mais significativo na frente, que é como o pyarrow grava. Estes laços devolvem a página como se fosse de INT64. -/

namespace Tabulean.IO.K

/-- Os 8 bytes de `x` na ordem contrária. -/
@[inline] def swapBytes (x : UInt64) : UInt64 :=
  let x := ((x >>> 8) &&& (0x00FF00FF00FF00FF : UInt64)) ||| ((x &&& (0x00FF00FF00FF00FF : UInt64)) <<< 8)
  let x := ((x >>> 16) &&& (0x0000FFFF0000FFFF : UInt64)) ||| ((x &&& (0x0000FFFF0000FFFF : UInt64)) <<< 16)
  (x >>> 32) ||| (x <<< 32)

/-- Deslocamento à direita que repete o bit de sinal. -/
@[inline] def sar (x n : UInt64) : UInt64 := (x.toInt64 >>> n.toInt64).toUInt64

def widen4Loop (b : ByteArray) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => widen4Loop b (p + 4) (o + 8) (wru64 out o (rdu32 b p).toInt32.toInt64.toUInt64) f

/-- `n` inteiros de 4 bytes de `b`, a partir de `s`, em 8 bytes cada. -/
def widen4 (b : ByteArray) (s n : Nat) : ByteArray := widen4Loop b s.toUSize 0 (ByteArray.replicate (n * 8) 0) n

/-- Valores de até 8 bytes: lidos 8 bytes e trocada a ordem, o valor está em cima, e `drop` bits abaixo dele sobram. -/
def big8Loop (b : ByteArray) (k : USize) (drop : UInt64) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => big8Loop b k drop (p + k) (o + 8) (wru64 out o (sar (swapBytes (rdu64 b p)) drop)) f

/-- Valores de 9 a 16 bytes. `bad` acumula os bits em que a parte alta difere da extensão do sinal: se não for 0, algum valor não cabe em 8
bytes. -/
def big16Loop (b : ByteArray) (k : USize) (drop : UInt64) (p o : USize) (bad : UInt64) (out : ByteArray) : Nat → UInt64 × ByteArray
  | 0 => (bad, out)
  | f + 1 =>
    let lo := swapBytes (rdu64 b (p + k - 8))
    let hi := sar (swapBytes (rdu64 b p)) drop
    big16Loop b k drop (p + k) (o + 8) (bad ||| (hi ^^^ sar lo 63)) (wru64 out o lo) f

/-- `n` inteiros *big-endian* de `k` bytes de `b`, a partir de `s`, em 8 bytes cada. -/
def bigEndian (b : ByteArray) (s n k : Nat) : Except String ByteArray :=
  let out := ByteArray.replicate (n * 8) 0
  if k = 0 ∨ 16 < k then .error s!"DECIMAL em {k} bytes não suportado"
  else if k ≤ 8 then .ok (big8Loop b k.toUSize (64 - 8 * k.toUInt64) s.toUSize 0 out n)
  else
    let (bad, out) := big16Loop b k.toUSize (128 - 8 * k.toUInt64) s.toUSize 0 0 out n
    if bad == 0 then .ok out else .error "DECIMAL com mais de 18 dígitos"

/-- `n` inteiros *big-endian* de `k` bytes de `b` (`1 ≤ k ≤ 16`), a partir de `s`, em 16 bytes *big-endian* cada: o byte de sinal se repete na
frente. -/
def bigEndian16 (b : ByteArray) (s n k : Nat) : Except String ByteArray :=
  if k = 0 ∨ 16 < k then .error s!"DECIMAL em {k} bytes não suportado"
  else .ok ⟨Array.ofFn (n := n * 16) fun j =>
    let i := j.val / 16
    let m := j.val % 16
    if m + k < 16 then (if gb b (s + i * k) < 128 then 0 else 255) else gb b (s + i * k + (m + k - 16))⟩

/-- `unsplit` para valores de `k` bytes, qualquer `k`. -/
def unsplitAny (b : ByteArray) (s n k : Nat) : ByteArray :=
  Nat.fold k (fun j _ out => col (s + j * n).toUSize j.toUSize out n) (ByteArray.replicate (n * k) 0)
where
  col (p o : USize) (out : ByteArray) : Nat → ByteArray
    | 0 => out
    | f + 1 => col (p + 1) (o + k.toUSize) (wru8 out o (gbu b p)) f

end Tabulean.IO.K
