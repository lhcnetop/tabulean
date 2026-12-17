import Tabulean.Word

/-! Utilidades de bytes compartilhadas pelos codecs (total: fora do intervalo lê 0 / não escreve). -/

namespace Tabulean.IO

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

/-- Um valor de 8 bits na palavra de 32 bits do Parquet, com a extensão de sinal se o tipo tem sinal. -/
@[inline] def wide8 (signed : Bool) (x : UInt8) : UInt32 := if signed then x.toInt8.toInt32.toUInt32 else x.toUInt32
@[inline] def wide16 (signed : Bool) (x : UInt16) : UInt32 := if signed then x.toInt16.toInt32.toUInt32 else x.toUInt32

/-- Escreve 8 bytes LE no byte `i` (nada se não couber). -/
@[inline] def wr64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  let u := USize.ofNat i
  if h : u.toNat + 8 ≤ a.size ∧ u.toNat = i then a.usetUInt64LE u v h.1 else a

@[inline] def wr32 (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  let u := USize.ofNat i
  if h : u.toNat + 4 ≤ a.size ∧ u.toNat = i then a.usetUInt32LE u v h.1 else a

@[inline] def wr8 (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < a.size then a.set i v h else a

/-! ### Variantes com índice `USize` (laços quentes)

A checagem de limites é feita só em `USize` (`i + k ≤ a.usize` e `i ≤ i + k`, sem
`Nat`/boxing); o lema `fits` transforma isso na prova `i.toNat + k ≤ a.size` exigida por
`ugetUInt64LE` & cia. -/

theorem usize_le_size (a : ByteArray) : a.usize.toNat ≤ a.size := by
  simp [ByteArray.usize, Nat.toUSize]
  exact Nat.mod_le _ _

theorem fits (a : ByteArray) (i k : USize) (hk : k.toNat ≤ 8) (h1 : i + k ≤ a.usize) (h2 : i ≤ i + k) :
    i.toNat + k.toNat ≤ a.size := by
  rw [USize.le_iff_toNat_le, USize.toNat_add] at h1 h2
  have hu := usize_le_size a
  have hi : i.toNat < 2 ^ System.Platform.numBits := i.toNat_lt_size
  have hm : 8 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  by_cases hlt : i.toNat + k.toNat < 2 ^ System.Platform.numBits
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

theorem lit_toNat (n : Nat) (hn : n ≤ 8) : (OfNat.ofNat n : USize).toNat = n := by
  rw [USize.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem fitsN (a : ByteArray) (i : USize) (n : Nat) (hn : n ≤ 8) (h1 : i + OfNat.ofNat n ≤ a.usize)
    (h2 : i ≤ i + OfNat.ofNat n) : i.toNat + n ≤ a.size := by
  have := fits a i (OfNat.ofNat n) (by rw [lit_toNat n hn]; exact hn) h1 h2
  rwa [lit_toNat n hn] at this

theorem fits1 (a : ByteArray) (i : USize) (h : i < a.usize) : i.toNat < a.size := by
  rw [USize.lt_iff_toNat_lt] at h; have := usize_le_size a; omega

/-- Caminhos lentos (perto do fim do buffer) fora de linha: embutidos, inchavam os laços
quentes com a leitura byte a byte. -/
@[noinline] def rd64Slow (a : ByteArray) (i : USize) : UInt64 := rd64 a i.toNat
@[noinline] def rd32Slow (a : ByteArray) (i : USize) : UInt32 := rd32 a i.toNat

@[inline] def gbu (a : ByteArray) (i : USize) : UInt8 := if h : i < a.usize then a.uget i (fits1 a i h) else 0
@[inline] def wru8 (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < a.usize then a.uset i v (fits1 a i h) else a
@[inline] def rdu64 (a : ByteArray) (i : USize) : UInt64 :=
  if h : i + 8 ≤ a.usize ∧ i ≤ i + 8 then a.ugetUInt64LE i (fitsN a i 8 (by decide) h.1 h.2) else rd64Slow a i
@[inline] def rdu32 (a : ByteArray) (i : USize) : UInt32 :=
  if h : i + 4 ≤ a.usize ∧ i ≤ i + 4 then a.ugetUInt32LE i (fitsN a i 4 (by decide) h.1 h.2) else rd32Slow a i
@[inline] def wru64 (a : ByteArray) (i : USize) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.usize ∧ i ≤ i + 8 then a.usetUInt64LE i v (fitsN a i 8 (by decide) h.1 h.2) else a
@[inline] def wru32 (a : ByteArray) (i : USize) (v : UInt32) : ByteArray :=
  if h : i + 4 ≤ a.usize ∧ i ≤ i + 4 then a.usetUInt32LE i v (fitsN a i 4 (by decide) h.1 h.2) else a

/-- Cópia LZ77 de `len` bytes de `o - off` para `o` em `out` (sobreposição permitida).
Pré-condição verificada pelo chamador: `1 ≤ off ≤ o` e `o + len ≤ out.size`.
Para `off < 8`, copia byte a byte até a distância efetiva (múltiplo de `off` ≥ 8) e depois
anda 8 bytes por vez. Pode escrever até 7 bytes além de `o + len` (dentro do buffer): o
fluxo é sequencial, então esses bytes são sobrescritos depois. -/
@[inline] def lzCopyU (out : ByteArray) (o off len : USize) : ByteArray :=
  if off ≥ 8 then go8 out o off 0 len (len.toNat / 8 + 2)
  else
    let d' := off * ((8 + off - 1) / off)
    let pre := min len (d' - off)
    go8 (go1 out o off 0 pre 8) o d' pre len (len.toNat / 8 + 2)
where
  go8 (out : ByteArray) (o off j len : USize) : Nat → ByteArray
    | 0 => out
    | f + 1 =>
      if j < len then
        if (o + j + 8).toNat ≤ out.size then go8 (wru64 out (o + j) (rdu64 out (o + j - off))) o off (j + 8) len f
        else go1 out o off j len 8
      else out
  go1 (out : ByteArray) (o off j len : USize) : Nat → ByteArray
    | 0 => out
    | f + 1 => if j < len then go1 (wru8 out (o + j) (gbu out (o + j - off))) o off (j + 1) len f else out

@[inline] def lzCopy (out : ByteArray) (o off len : Nat) : ByteArray :=
  lzCopyU out o.toUSize off.toUSize len.toUSize

/-! ## CRC-32 (IEEE, refletido), slicing-by-16 -/

def crcTable : ByteArray := Id.run do
  let mut t := ByteArray.replicate (16 * 256 * 4) 0
  for i in [0:256] do
    let mut c : UInt32 := i.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 != 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    t := wr32 t (4 * i) c
  for k in [1:16] do
    for i in [0:256] do
      let prev := rd32 t (4 * ((k - 1) * 256 + i))
      t := wr32 t (4 * (k * 256 + i)) ((prev >>> 8) ^^^ rd32 t (4 * (prev &&& 255).toNat))
  return t

@[inline] def ct (t : ByteArray) (k : USize) (x : UInt32) : UInt32 := rdu32 t ((k <<< 10) + ((x &&& 255).toUSize <<< 2))

/-- CRC-32 de `b[i, stop)` continuando de `crc` (já invertido). -/
def crcGo (t b : ByteArray) (stop : USize) (i : USize) (crc : UInt32) : Nat → UInt32
  | 0 => crc
  | f + 1 =>
    if i + 16 ≤ stop then
      let w0 := crc ^^^ rdu32 b i
      let w1 := rdu32 b (i + 4)
      let w2 := rdu32 b (i + 8)
      let w3 := rdu32 b (i + 12)
      let c := ct t 15 w0 ^^^ ct t 14 (w0 >>> 8) ^^^ ct t 13 (w0 >>> 16) ^^^ ct t 12 (w0 >>> 24) ^^^
               ct t 11 w1 ^^^ ct t 10 (w1 >>> 8) ^^^ ct t 9 (w1 >>> 16) ^^^ ct t 8 (w1 >>> 24) ^^^
               ct t 7 w2 ^^^ ct t 6 (w2 >>> 8) ^^^ ct t 5 (w2 >>> 16) ^^^ ct t 4 (w2 >>> 24) ^^^
               ct t 3 w3 ^^^ ct t 2 (w3 >>> 8) ^^^ ct t 1 (w3 >>> 16) ^^^ ct t 0 (w3 >>> 24)
      crcGo t b stop (i + 16) c f
    else if i + 8 ≤ stop then
      let lo := crc ^^^ rdu32 b i
      let hi := rdu32 b (i + 4)
      let c := ct t 7 lo ^^^ ct t 6 (lo >>> 8) ^^^ ct t 5 (lo >>> 16) ^^^ ct t 4 (lo >>> 24) ^^^
               ct t 3 hi ^^^ ct t 2 (hi >>> 8) ^^^ ct t 1 (hi >>> 16) ^^^ ct t 0 (hi >>> 24)
      crcGo t b stop (i + 8) c f
    else if i < stop then
      crcGo t b stop (i + 1) ((crc >>> 8) ^^^ ct t 0 (crc ^^^ (gbu b i).toUInt32)) f
    else crc

def crc32 (b : ByteArray) (start stop : Nat) : UInt32 :=
  let stop := min stop b.size
  crcGo crcTable b stop.toUSize start.toUSize 0xFFFFFFFF (stop - start + 1) ^^^ 0xFFFFFFFF

/-- CRC-32 da concatenação de vários pedaços (sem concatená-los). -/
def crc32Pieces (ps : Array ByteArray) : UInt32 :=
  let t := crcTable
  ps.foldl (fun c b => crcGo t b b.size.toUSize 0 c (b.size + 1)) 0xFFFFFFFF ^^^ 0xFFFFFFFF

end Tabulean.IO
