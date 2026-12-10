import Frame.Word

/-! Utilidades de bytes compartilhadas pelos codecs (total: fora do intervalo lê 0 / não escreve). -/

namespace Frame.IO

/-- Byte `i`, ou 0 além do fim. -/
@[inline] def gb (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- 8 bytes LE a partir do byte `i`; além do fim completa com zeros (byte a byte, caminho lento). -/
@[inline] def rd64 (a : ByteArray) (i : Nat) : UInt64 :=
  let u := USize.ofNat i
  if h : u.toNat + 8 ≤ a.size ∧ u.toNat = i then a.ugetUInt64LE u h.1
  else
    (gb a i).toUInt64 ||| ((gb a (i+1)).toUInt64 <<< 8) ||| ((gb a (i+2)).toUInt64 <<< 16) |||
    ((gb a (i+3)).toUInt64 <<< 24) ||| ((gb a (i+4)).toUInt64 <<< 32) ||| ((gb a (i+5)).toUInt64 <<< 40) |||
    ((gb a (i+6)).toUInt64 <<< 48) ||| ((gb a (i+7)).toUInt64 <<< 56)

/-- 4 bytes LE a partir do byte `i` (zeros além do fim). -/
@[inline] def rd32 (a : ByteArray) (i : Nat) : UInt32 :=
  let u := USize.ofNat i
  if h : u.toNat + 4 ≤ a.size ∧ u.toNat = i then a.ugetUInt32LE u h.1
  else
    (gb a i).toUInt32 ||| ((gb a (i+1)).toUInt32 <<< 8) ||| ((gb a (i+2)).toUInt32 <<< 16) |||
    ((gb a (i+3)).toUInt32 <<< 24)

/-- Escreve 8 bytes LE no byte `i` (nada se não couber). -/
@[inline] def wr64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  let u := USize.ofNat i
  if h : u.toNat + 8 ≤ a.size ∧ u.toNat = i then a.usetUInt64LE u v h.1 else a

@[inline] def wr32 (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  let u := USize.ofNat i
  if h : u.toNat + 4 ≤ a.size ∧ u.toNat = i then a.usetUInt32LE u v h.1 else a

@[inline] def wr8 (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < a.size then a.set i v h else a

/-! ### Variantes com índice `USize` (laços quentes: aritmética de máquina, sem `Nat`) -/

@[inline] def gbu (a : ByteArray) (i : USize) : UInt8 := if h : i.toNat < a.size then a.uget i h else 0
@[inline] def wru8 (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i.toNat < a.size then a.uset i v h else a
@[inline] def rdu64 (a : ByteArray) (i : USize) : UInt64 :=
  if h : i.toNat + 8 ≤ a.size then a.ugetUInt64LE i h else rd64 a i.toNat
@[inline] def rdu32 (a : ByteArray) (i : USize) : UInt32 :=
  if h : i.toNat + 4 ≤ a.size then a.ugetUInt32LE i h else rd32 a i.toNat
@[inline] def wru64 (a : ByteArray) (i : USize) (v : UInt64) : ByteArray :=
  if h : i.toNat + 8 ≤ a.size then a.usetUInt64LE i v h else a
@[inline] def wru32 (a : ByteArray) (i : USize) (v : UInt32) : ByteArray :=
  if h : i.toNat + 4 ≤ a.size then a.usetUInt32LE i v h else a

/-- Cópia LZ77 de `len` bytes de `o - off` para `o` em `out` (sobreposição permitida).
Pré-condição verificada pelo chamador: `1 ≤ off ≤ o` e `o + len ≤ out.size`.
Para `off < 8`, copia byte a byte até a distância efetiva (múltiplo de `off` ≥ 8) e depois
anda 8 bytes por vez. Pode escrever até 7 bytes além de `o + len` (dentro do buffer): o
fluxo é sequencial, então esses bytes são sobrescritos depois. -/
def lzCopy (out : ByteArray) (o off len : Nat) : ByteArray :=
  if off ≥ 8 then go8 out o off 0 len
  else
    let d' := off * ((8 + off - 1) / off)
    let pre := min len (d' - off)
    go8 (go1 out o off 0 pre) o d' pre len
where
  go8 (out : ByteArray) (o off j len : Nat) : ByteArray :=
    if j < len then
      if o + j + 8 ≤ out.size then go8 (wr64 out (o + j) (rd64 out (o + j - off))) o off (j + 8) len
      else go1 out o off j len
    else out
  termination_by len - j
  go1 (out : ByteArray) (o off j len : Nat) : ByteArray :=
    if j < len then go1 (wr8 out (o + j) (gb out (o + j - off))) o off (j + 1) len else out
  termination_by len - j

/-! ## CRC-32 (IEEE, refletido), slicing-by-8 -/

def crcTable : ByteArray := Id.run do
  let mut t := ByteArray.replicate (8 * 256 * 4) 0
  for i in [0:256] do
    let mut c : UInt32 := i.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 != 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    t := wr32 t (4 * i) c
  for k in [1:8] do
    for i in [0:256] do
      let prev := rd32 t (4 * ((k - 1) * 256 + i))
      t := wr32 t (4 * (k * 256 + i)) ((prev >>> 8) ^^^ rd32 t (4 * (prev &&& 255).toNat))
  return t

@[inline] def ct (k : Nat) (x : UInt32) : UInt32 := rd32 crcTable (4 * (k * 256 + (x &&& 255).toNat))

/-- CRC-32 de `b[i, stop)` continuando de `crc` (já invertido). -/
def crcGo (b : ByteArray) (stop : Nat) (i : Nat) (crc : UInt32) : UInt32 :=
  if i + 8 ≤ stop then
    let lo := crc ^^^ rd32 b i
    let hi := rd32 b (i + 4)
    let c := ct 7 lo ^^^ ct 6 (lo >>> 8) ^^^ ct 5 (lo >>> 16) ^^^ ct 4 (lo >>> 24) ^^^
             ct 3 hi ^^^ ct 2 (hi >>> 8) ^^^ ct 1 (hi >>> 16) ^^^ ct 0 (hi >>> 24)
    crcGo b stop (i + 8) c
  else if i < stop then
    crcGo b stop (i + 1) ((crc >>> 8) ^^^ ct 0 (crc ^^^ (gb b i).toUInt32))
  else crc
termination_by stop - i

def crc32 (b : ByteArray) (start stop : Nat) : UInt32 :=
  crcGo b (min stop b.size) start 0xFFFFFFFF ^^^ 0xFFFFFFFF

end Frame.IO
