import Tabulean.IO.Kernels

/-! # `BYTE_STREAM_SPLIT`

A página guarda primeiro o byte 0 de todos os valores, depois o byte 1 de todos, e assim por diante. `unsplit` junta os bytes
de cada valor e devolve uma página PLAIN. Os valores vão de oito em oito: lidos os oito próximos bytes de cada sequência, falta transpor
uma matriz de bytes. -/

namespace Tabulean.IO.K

/-- Um valor por vez: o byte `j` do valor `i` está em `s + j * n + i`. -/
def unsplit1 (b : ByteArray) (n w : USize) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let out := if w == 8 then
        wru64 out o ((gbu b p).toUInt64 ||| ((gbu b (p + n)).toUInt64 <<< 8) ||| ((gbu b (p + 2 * n)).toUInt64 <<< 16) |||
          ((gbu b (p + 3 * n)).toUInt64 <<< 24) ||| ((gbu b (p + 4 * n)).toUInt64 <<< 32) ||| ((gbu b (p + 5 * n)).toUInt64 <<< 40) |||
          ((gbu b (p + 6 * n)).toUInt64 <<< 48) ||| ((gbu b (p + 7 * n)).toUInt64 <<< 56))
      else
        wru32 out o ((gbu b p).toUInt32 ||| ((gbu b (p + n)).toUInt32 <<< 8) ||| ((gbu b (p + 2 * n)).toUInt32 <<< 16) |||
          ((gbu b (p + 3 * n)).toUInt32 <<< 24))
    unsplit1 b n w (p + 1) (o + w) out f

/-- O que muda de lado quando a metade alta de cada grupo de `2s` bits de `x` troca com a metade baixa do grupo em `y`. -/
@[inline] def swapBits (x y s m : UInt64) : UInt64 := ((x >>> s) ^^^ y) &&& m

/-- Oito valores de 8 bytes por volta. -/
def unsplit8 (b : ByteArray) (n : USize) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let a0 := rdu64 b p
    let a1 := rdu64 b (p + n)
    let a2 := rdu64 b (p + 2 * n)
    let a3 := rdu64 b (p + 3 * n)
    let a4 := rdu64 b (p + 4 * n)
    let a5 := rdu64 b (p + 5 * n)
    let a6 := rdu64 b (p + 6 * n)
    let a7 := rdu64 b (p + 7 * n)
    let t0 := swapBits a0 a4 32 0xFFFFFFFF
    let t1 := swapBits a1 a5 32 0xFFFFFFFF
    let t2 := swapBits a2 a6 32 0xFFFFFFFF
    let t3 := swapBits a3 a7 32 0xFFFFFFFF
    let a0 := a0 ^^^ (t0 <<< 32)
    let a1 := a1 ^^^ (t1 <<< 32)
    let a2 := a2 ^^^ (t2 <<< 32)
    let a3 := a3 ^^^ (t3 <<< 32)
    let a4 := a4 ^^^ t0
    let a5 := a5 ^^^ t1
    let a6 := a6 ^^^ t2
    let a7 := a7 ^^^ t3
    let t0 := swapBits a0 a2 16 0xFFFF0000FFFF
    let t1 := swapBits a1 a3 16 0xFFFF0000FFFF
    let t2 := swapBits a4 a6 16 0xFFFF0000FFFF
    let t3 := swapBits a5 a7 16 0xFFFF0000FFFF
    let a0 := a0 ^^^ (t0 <<< 16)
    let a1 := a1 ^^^ (t1 <<< 16)
    let a2 := a2 ^^^ t0
    let a3 := a3 ^^^ t1
    let a4 := a4 ^^^ (t2 <<< 16)
    let a5 := a5 ^^^ (t3 <<< 16)
    let a6 := a6 ^^^ t2
    let a7 := a7 ^^^ t3
    let t0 := swapBits a0 a1 8 0xFF00FF00FF00FF
    let t1 := swapBits a2 a3 8 0xFF00FF00FF00FF
    let t2 := swapBits a4 a5 8 0xFF00FF00FF00FF
    let t3 := swapBits a6 a7 8 0xFF00FF00FF00FF
    let out := wru64 out o (a0 ^^^ (t0 <<< 8))
    let out := wru64 out (o + 8) (a1 ^^^ t0)
    let out := wru64 out (o + 16) (a2 ^^^ (t1 <<< 8))
    let out := wru64 out (o + 24) (a3 ^^^ t1)
    let out := wru64 out (o + 32) (a4 ^^^ (t2 <<< 8))
    let out := wru64 out (o + 40) (a5 ^^^ t2)
    let out := wru64 out (o + 48) (a6 ^^^ (t3 <<< 8))
    let out := wru64 out (o + 56) (a7 ^^^ t3)
    unsplit8 b n (p + 8) (o + 64) out f

/-- Oito valores de 4 bytes por volta. -/
def unsplit4 (b : ByteArray) (n : USize) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let a0 := rdu64 b p
    let a1 := rdu64 b (p + n)
    let a2 := rdu64 b (p + 2 * n)
    let a3 := rdu64 b (p + 3 * n)
    let t0 := swapBits a0 a2 16 0xFFFF0000FFFF
    let t1 := swapBits a1 a3 16 0xFFFF0000FFFF
    let a0 := a0 ^^^ (t0 <<< 16)
    let a1 := a1 ^^^ (t1 <<< 16)
    let a2 := a2 ^^^ t0
    let a3 := a3 ^^^ t1
    let t0 := swapBits a0 a1 8 0xFF00FF00FF00FF
    let t1 := swapBits a2 a3 8 0xFF00FF00FF00FF
    -- cada palavra tem os valores `i` e `i + 4`
    let v0 := a0 ^^^ (t0 <<< 8)
    let v1 := a1 ^^^ t0
    let v2 := a2 ^^^ (t1 <<< 8)
    let v3 := a3 ^^^ t1
    let out := wru64 out o ((v0 &&& (0xFFFFFFFF : UInt64)) ||| (v1 <<< 32))
    let out := wru64 out (o + 8) ((v2 &&& (0xFFFFFFFF : UInt64)) ||| (v3 <<< 32))
    let out := wru64 out (o + 16) ((v0 >>> 32) ||| (v1 &&& (0xFFFFFFFF00000000 : UInt64)))
    let out := wru64 out (o + 24) ((v2 >>> 32) ||| (v3 &&& (0xFFFFFFFF00000000 : UInt64)))
    unsplit4 b n (p + 8) (o + 32) out f

/-- `n` valores de `w` bytes (4 ou 8) de `b[s, e)`, como em PLAIN. -/
def unsplit (b : ByteArray) (s e n w : Nat) : Except String ByteArray :=
  let m := (e - s) / w   -- valores na página, e o passo entre os bytes de um valor
  if e > b.size ∨ b.size ≥ USize.size ∨ (e - s) % w ≠ 0 ∨ m < n then .error "página BYTE_STREAM_SPLIT truncada"
  else
    let out := ByteArray.replicate (n * w) 0
    let g := n / 8
    let out := if w == 8 then unsplit8 b m.toUSize s.toUSize 0 out g else unsplit4 b m.toUSize s.toUSize 0 out g
    .ok (unsplit1 b m.toUSize w.toUSize (s + 8 * g).toUSize (8 * g * w).toUSize out (n - 8 * g))

end Tabulean.IO.K
