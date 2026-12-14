import Tabulean.Compute.Sort
import Tabulean.Utf8

/-! # Permutação por uma chave de texto

A ordem de `String` é a dos bytes UTF-8, então o texto vira uma sequência de chaves de 64 bits: 8 bytes
por vez, do começo para o fim, completados com zeros. O radix LSD vai do último pedaço para o primeiro,
e cada pedaço só mexe nas linhas que chegam até ele: o trabalho é proporcional ao total de bytes.

Começa pelas linhas em ordem de comprimento, que desempata `"a"` de `"a\x00"` e deixa juntas as linhas
que chegam ao pedaço `q`.

Nada aqui é provado nem precisa ser: `checkPerm` (`Api/SortFast.lean`) confere a permutação. -/

namespace Tabulean.Radix
open Raw

/-- Comprimento em bytes do texto da linha `r`. -/
@[inline] def textLen (offs : ByteArray) (r : USize) : UInt64 := (rd32 offs (r + 1) - rd32 offs r).toUInt64

/-- Troca grupos vizinhos de `sh` bits; `mask` marca os grupos baixos. -/
@[inline] def swapBy (x mask sh : UInt64) : UInt64 := ((x >>> sh) &&& mask) ||| ((x &&& mask) <<< sh)

/-- Inverte a ordem dos 8 bytes. -/
@[inline] def bswap64 (x : UInt64) : UInt64 :=
  swapBy (swapBy (swapBy x 0x00FF00FF00FF00FF 8) 0x0000FFFF0000FFFF 16) 0x00000000FFFFFFFF 32

/-- Bytes `[p, e)` (até 8), um por vez, como número big-endian. -/
def tailChunk (data : ByteArray) (p e : Nat) (k : Nat) (acc : UInt64) : UInt64 :=
  match k with
  | 0 => acc
  | k + 1 => tailChunk data (p + 1) e k ((acc <<< 8) ||| (if p < e then Utf8.byteAt data p else 0).toUInt64)

/-- O pedaço de 8 bytes que começa em `off` no texto da linha `r`, com zeros depois do fim. -/
@[inline] def chunk (offs data : ByteArray) (r : USize) (off : UInt64) : UInt64 :=
  let a := (rd32 offs r).toUInt64
  let e := (rd32 offs (r + 1)).toUInt64
  let p := a + off
  if p < e then
    if h : p.toUSize.toNat + 8 ≤ data.size then
      let v := bswap64 (data.ugetUInt64LE p.toUSize h)
      let rest := e - p
      if rest ≥ 8 then v else (v >>> (64 - 8 * rest)) <<< (64 - 8 * rest)
    else tailChunk data p.toNat e.toNat 8 0
  else 0

/-- Chaves do pedaço `off` para as linhas `idx[a + j]`, e cópia dessas linhas. -/
def fillChunk (offs data idx : ByteArray) (off flip : UInt64) (a j m : USize) (keys seg : ByteArray) :
    ByteArray × ByteArray :=
  if j < m then
    let r := rd32 idx (a + j)
    fillChunk offs data idx off flip a (j + 1) m (wr64 keys j (chunk offs data r.toUSize off ^^^ flip)) (wr32 seg j r)
  else (keys, seg)
termination_by m.toNat - j.toNat
decreasing_by
  have h : j < m := by assumption
  rw [usize_toNat_succ j m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Ordena `idx[a, b)` pelo pedaço `off`. -/
def sortChunk (offs data idx : ByteArray) (off flip : UInt64) (a b : USize) : ByteArray :=
  let m := b - a
  if m ≤ 1 then idx else
    let (keys, seg) := fillChunk offs data idx off flip a 0 m (zeros64 m.toNat) (zeros32 m.toNat)
    let (mn, mx) := minMax keys 0 m 0xFFFFFFFFFFFFFFFF 0
    if mn == mx then idx
    else (passes 6 keys seg (zeros64 m.toNat) (zeros32 m.toNat) m mn (mx - mn) 0).copySlice 0 idx (a.toNat * 4) (m.toNat * 4)

/-- Recua `a` enquanto a linha anterior passa de `off` bytes. -/
def longFrom (offs idx : ByteArray) (off : UInt64) : Nat → Nat
  | 0 => 0
  | a + 1 => if textLen offs (rd32 idx (USize.ofNat a)).toUSize > off then longFrom offs idx off a else a + 1

/-- Avança `b` enquanto a linha passa de `off` bytes. -/
def longTo (offs idx : ByteArray) (off : UInt64) (nv b : Nat) : Nat :=
  if b < nv then if textLen offs (rd32 idx (USize.ofNat b)).toUSize > off then longTo offs idx off nv (b + 1) else b else b
termination_by nv - b

/-- Do pedaço `q - 1` até o 0. `idx` está em ordem de comprimento: crescente, com as linhas que chegam ao
pedaço em `[p, nv)`, ou decrescente, com elas em `[0, p)`. -/
def chunks (offs data : ByteArray) (descending : Bool) (nv : Nat) : (q p : Nat) → ByteArray → ByteArray
  | 0, _, idx => idx
  | q + 1, p, idx =>
    let off := (q * 8).toUInt64
    if descending then
      let p := longTo offs idx off nv p
      chunks offs data descending nv q p (sortChunk offs data idx off 0xFFFFFFFFFFFFFFFF 0 (USize.ofNat p))
    else
      let p := longFrom offs idx off p
      chunks offs data descending nv q p (sortChunk offs data idx off 0 (USize.ofNat p) (USize.ofNat nv))

/-- Ordena por texto as linhas `idx[0, nv)`, que já vêm em ordem de comprimento. -/
def textOrder (offs data : ByteArray) (descending : Bool) (nv : Nat) (idx : ByteArray) : ByteArray :=
  if nv = 0 then idx else
    let longest := (textLen offs (rd32 idx (USize.ofNat (if descending then 0 else nv - 1))).toUSize).toNat
    chunks offs data descending nv ((longest + 7) / 8) (if descending then 0 else nv) idx

end Tabulean.Radix
