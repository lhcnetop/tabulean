import Frame.IO.Bytes

/-! Snappy (formato de bloco, sem framing), Lean puro e total.

Saída pré-alocada (tamanho declarado no preâmbulo) e escrita por cursor; o buffer é
exclusivo, então `copySlice`/escritas acontecem in-place. -/

namespace Frame.IO.Snappy

/-- ULEB128 (no máximo 5 bytes para 32 bits; aceitamos 10): (valor, nova posição). -/
def uleb (b : ByteArray) (p : Nat) : Nat × Nat :=
  go p 0 0 10
where
  go (q acc sh : Nat) : Nat → Nat × Nat
    | 0 => (acc, q)
    | f + 1 =>
      let x := gb b q
      let acc := acc ||| ((x &&& 0x7f).toNat <<< sh)
      if x &&& 0x80 == 0 then (acc, q + 1) else go (q + 1) acc (sh + 7) f

/-- Copia um literal: até 16 bytes com duas palavras (sobra sobrescrita depois), senão `copySlice`. -/
@[inline] def lit (src : ByteArray) (q : USize) (out : ByteArray) (o len osz : USize) : ByteArray :=
  if len ≤ 16 && o + 16 ≤ osz then wru64 (wru64 out o (rdu64 src q)) (o + 8) (rdu64 src (q + 8))
  else src.copySlice q.toNat out o.toNat len.toNat false

def loop (src : ByteArray) (stop osz : USize) : Nat → USize → USize → ByteArray → Except String ByteArray
  | 0, _, _, _ => .error "snappy: combustível esgotado"
  | fuel + 1, p, o, out =>
    if p ≥ stop then (if o == osz then .ok out else .error "snappy: saída incompleta") else
    let tag := gbu src p
    let kind := tag &&& 3
    if kind == 0 then
      let l := (tag >>> 2).toUSize
      let (len, q) := if l < 60 then (l + 1, p + 1)
        else let nb := l - 59; (((rdu32 src (p + 1)).toUSize &&& ((1 <<< (8 * nb)) - 1)) + 1, p + 1 + nb)
      if q > stop || len > stop - q || len > osz - o then .error "snappy: literal além do fim" else
      loop src stop osz fuel (q + len) (o + len) (lit src q out o len osz)
    else
      let len := if kind == 1 then ((tag >>> 2) &&& 7).toUSize + 4 else (tag >>> 2).toUSize + 1
      let off := if kind == 1 then ((tag >>> 5).toUSize <<< 8) ||| (gbu src (p + 1)).toUSize
                 else if kind == 2 then (gbu src (p + 1)).toUSize ||| ((gbu src (p + 2)).toUSize <<< 8)
                 else (rdu32 src (p + 1)).toUSize
      let q := if kind == 1 then p + 2 else if kind == 2 then p + 3 else p + 5
      if q > stop then .error "snappy: cópia truncada"
      else if off == 0 || off > o || len > osz - o then .error "snappy: cópia inválida" else
      let out := if off ≥ 8 && len ≤ 16 && o + 16 ≤ osz then
          let out := wru64 out o (rdu64 out (o - off))
          wru64 out (o + 8) (rdu64 out (o + 8 - off))
        else lzCopyU out o off len
      loop src stop osz fuel q (o + len) out

/-- Descomprime `src[start, stop)`; `expected` (se dado) deve bater com o preâmbulo. -/
def decompress (src : ByteArray) (start stop : Nat) (expected : Option Nat := none) : Except String ByteArray := do
  let stop := min stop src.size
  let (n, p) := uleb src start
  if let some e := expected then
    if e != n then throw s!"snappy: tamanho declarado {n} ≠ esperado {e}"
  if n > 8 * (stop - start) * 32 + 64 then throw "snappy: tamanho declarado implausível"
  loop src stop.toUSize n.toUSize (stop - p + 1) p.toUSize 0 (ByteArray.replicate n 0)

end Frame.IO.Snappy
