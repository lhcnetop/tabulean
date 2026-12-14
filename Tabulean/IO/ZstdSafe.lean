import Tabulean.IO.ZstdEnc

/-! Compressão Zstandard com conferência: o que sai daqui sempre volta igual (`Proof/ZstdSafe.lean`).

`compress` comprime com `Enc.encode`, descomprime e compara. Se algo não bate, a página vai num frame de blocos sem
compressão (`stored`), que qualquer leitor de ZSTD lê. Assim a prova não depende do compressor, que é grande, e sim de
um teste feito em cada página e de um formato simples. -/

namespace Tabulean.IO.Zstd

/-- Cabeçalho de um bloco sem compressão de `n` bytes. -/
def rawHeader (n : Nat) (last : Bool) : ByteArray :=
  let v := 8 * n + if last then 1 else 0
  ⟨#[(v % 256).toUInt8, (v / 256 % 256).toUInt8, (v / 65536).toUInt8]⟩

/-- Blocos sem compressão com `b[i..]`. -/
def storedBlocks (b : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => .empty
  | f + 1 =>
    let n := min 131072 (b.size - i)
    if b.size ≤ i + n then rawHeader n true ++ b.extract i (i + n)
    else rawHeader n false ++ b.extract i (i + n) ++ storedBlocks b (i + n) f

/-- Início do frame: número mágico, sem tamanho nem checksum, janela de 128 KiB. -/
def storedHeader : ByteArray := ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x00, 0x38]⟩

/-- `b` num frame sem compressão. -/
def stored (b : ByteArray) : ByteArray := storedHeader ++ storedBlocks b 0 (b.size / 131072 + 1)

/-- `z` volta a `b`, e não encolhe mais de 64 vezes (o limite com que o arquivo é provado). -/
def checked (b z : ByteArray) : Bool :=
  decide (b.size ≤ 64 * z.size) && match decompress z 0 z.size b.size with
    | .ok t => t == b
    | .error _ => false

/-- Comprime `b` num frame e confere. -/
def compress (b : ByteArray) : ByteArray :=
  let z := Enc.encode b
  -- muito repetitivo: o fim vai sem compressão, para respeitar o limite de 64 vezes
  let z := if b.size ≤ 64 * z.size then z else Enc.encode b (b.size / 64 + 1)
  if checked b z then z else stored b

end Tabulean.IO.Zstd
