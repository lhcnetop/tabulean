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

def loop (src : ByteArray) (stop : Nat) : Nat → Nat → Nat → ByteArray → Except String ByteArray
  | 0, _, _, _ => .error "snappy: combustível esgotado"
  | fuel + 1, p, o, out =>
    if p ≥ stop then (if o == out.size then .ok out else .error "snappy: saída incompleta") else
    let tag := gb src p
    let kind := tag &&& 3
    if kind == 0 then
      let l := (tag >>> 2).toNat
      if l < 60 then
        let len := l + 1
        let q := p + 1
        if q + len > stop || o + len > out.size then .error "snappy: literal além do fim" else
        loop src stop fuel (q + len) (o + len) (src.copySlice q out o len false)
      else
        let nb := l - 59
        let len := ((rd32 src (p + 1)).toNat &&& ((1 <<< (8 * nb)) - 1)) + 1
        let q := p + 1 + nb
        if q + len > stop || o + len > out.size then .error "snappy: literal além do fim" else
        loop src stop fuel (q + len) (o + len) (src.copySlice q out o len false)
    else
      let len := if kind == 1 then ((tag >>> 2) &&& 7).toNat + 4 else (tag >>> 2).toNat + 1
      let off := if kind == 1 then ((tag >>> 5).toNat <<< 8) ||| (gb src (p + 1)).toNat
                 else if kind == 2 then (gb src (p + 1)).toNat ||| ((gb src (p + 2)).toNat <<< 8)
                 else (rd32 src (p + 1)).toNat
      let q := if kind == 1 then p + 2 else if kind == 2 then p + 3 else p + 5
      if q > stop then .error "snappy: cópia truncada"
      else if off == 0 || off > o || o + len > out.size then .error "snappy: cópia inválida" else
      loop src stop fuel q (o + len) (lzCopy out o off len)

/-- Descomprime `src[start, stop)`; `expected` (se dado) deve bater com o preâmbulo. -/
def decompress (src : ByteArray) (start stop : Nat) (expected : Option Nat := none) : Except String ByteArray := do
  let stop := min stop src.size
  let (n, p) := uleb src start
  if let some e := expected then
    if e != n then throw s!"snappy: tamanho declarado {n} ≠ esperado {e}"
  if n > 8 * (stop - start) * 32 + 64 then throw "snappy: tamanho declarado implausível"
  loop src stop (stop - p + 1) p 0 (ByteArray.replicate n 0)

end Frame.IO.Snappy
