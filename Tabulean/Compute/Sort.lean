import Tabulean.Ops
import Tabulean.Compute.Raw

/-! Peças do radix LSD (estável) sobre chaves de 64 bits, usado pelo `sort` da API (`Api/SortPerm.lean`).

* Cada valor vira uma chave `UInt64` cuja ordem sem sinal é a do tipo (inteiros: inverte o bit de sinal;
  float: truque IEEE — negativos têm todos os bits invertidos, positivos só o de sinal; `-0.0` é
  normalizado para `+0.0` e todo `NaN`, para o canônico, depois de `+∞`, como no polars).
* As passadas são de 11 bits, só as necessárias para `max - min`, e passadas em que todas as chaves
  caem no mesmo dígito são puladas.

**Prova:** `Proof/RadixSeq.lean`, em série, e `Proof/RadixPar.lean`, em paralelo. A chave do `sort` é `code` (`Api/SortCode.lean`); as daqui servem ao `group_by`. -/

namespace Tabulean
open Raw

namespace DType

@[inline] def keyBool {n : Nat} (s : Bitmap n) (i : Fin n) : UInt64 := if Bitmap.get s i then 1 else 0
@[inline] def keyI32 {n : Nat} (s : Buf UInt32 n) (i : Fin n) : UInt64 :=
  (Buf.get s i).toInt32.toInt64.toUInt64 ^^^ 0x8000000000000000
@[inline] def keyI8 {n : Nat} (s : Buf UInt8 n) (i : Fin n) : UInt64 := (Buf.get s i).toInt8.toInt64.toUInt64 ^^^ 0x8000000000000000
@[inline] def keyI16 {n : Nat} (s : Buf UInt16 n) (i : Fin n) : UInt64 := (Buf.get s i).toInt16.toInt64.toUInt64 ^^^ 0x8000000000000000
@[inline] def keyU8 {n : Nat} (s : Buf UInt8 n) (i : Fin n) : UInt64 := (Buf.get s i).toUInt64
@[inline] def keyU16 {n : Nat} (s : Buf UInt16 n) (i : Fin n) : UInt64 := (Buf.get s i).toUInt64
@[inline] def keyU32 {n : Nat} (s : Buf UInt32 n) (i : Fin n) : UInt64 := (Buf.get s i).toUInt64
@[inline] def keyU64 {n : Nat} (s : Buf UInt64 n) (i : Fin n) : UInt64 := Buf.get s i
@[inline] def keyI64 {n : Nat} (s : Buf UInt64 n) (i : Fin n) : UInt64 := Buf.get s i ^^^ 0x8000000000000000
/-- `float64`: `-0.0` vira `+0.0` e todo `NaN` vira o canônico (igualdade do polars:
`NaN == NaN`, `-0.0 == 0.0`; `NaN` maior que tudo). -/
@[inline] def keyF64 {n : Nat} (s : Buf UInt64 n) (i : Fin n) : UInt64 :=
  let b := Buf.get s i
  let b := if b == 0x8000000000000000 then 0
    else if b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else b
  if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000

/-- `float32`: mesmo truque de bits que `keyF64`, em 32 bits (−0 vira +0, `NaN` canônico). -/
@[inline] def keyF32 {n : Nat} (s : Buf UInt32 n) (i : Fin n) : UInt64 :=
  let b := Buf.get s i
  let b := if b == 0x80000000 then 0
    else if b &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else b
  (if b >>> 31 == 1 then ~~~b else b ||| 0x80000000).toUInt64

end DType

/-- Chave de ordenação de 64 bits (`none` = textos, que usam `sortBy`). -/
def Prim.sortKey : (p : Prim) → Option ({n : Nat} → p.layout.Store n → Fin n → UInt64)
  | .bool => some DType.keyBool
  | .int32 => some DType.keyI32
  | .int8 => some DType.keyI8
  | .int16 => some DType.keyI16
  | .uint8 => some DType.keyU8
  | .uint16 => some DType.keyU16
  | .uint32 => some DType.keyU32
  | .uint64 => some DType.keyU64
  | .int64 => some DType.keyI64
  | .float64 => some DType.keyF64
  | .float32 => some DType.keyF32
  | .utf8 => none

def DType.sortKey (t : DType) : Option ({n : Nat} → t.Store n → Fin n → UInt64) := t.prim.sortKey

/-- `f` aplicada à chave, com um ramo para cada uma: num laço especializado em `f`, a chave fica dentro do laço. `none` em textos. -/
@[inline] def Prim.withKey {β : Type} {n : Nat} (p : Prim) (s : p.layout.Store n) (f : (Fin n → UInt64) → β) : Option β :=
  match p, s with
  | .bool, s => some (f fun i => DType.keyBool s i)
  | .int32, s => some (f fun i => DType.keyI32 s i)
  | .int8, s => some (f fun i => DType.keyI8 s i)
  | .int16, s => some (f fun i => DType.keyI16 s i)
  | .uint8, s => some (f fun i => DType.keyU8 s i)
  | .uint16, s => some (f fun i => DType.keyU16 s i)
  | .uint32, s => some (f fun i => DType.keyU32 s i)
  | .uint64, s => some (f fun i => DType.keyU64 s i)
  | .int64, s => some (f fun i => DType.keyI64 s i)
  | .float64, s => some (f fun i => DType.keyF64 s i)
  | .float32, s => some (f fun i => DType.keyF32 s i)
  | .utf8, _ => none

/-- `f` aplicada à chave e à validade de uma coluna. `none` em textos. -/
@[inline] def Column.withKey {β : Type} {t : DType} {n : Nat} (c : Column t n) (f : (Fin n → UInt64) → (Fin n → Bool) → β) : Option β :=
  match c.valid with
  | none => t.prim.withKey c.data fun key => f key fun _ => true
  | some v => t.prim.withKey c.data fun key => f key fun i => v.get i

namespace Radix

/-- Histograma do dígito `((k - mn) >>> sh) &&& 2047`. -/
def hist (keys : ByteArray) (i m : USize) (mn : UInt64) (sh : UInt64) (cnt : ByteArray) : ByteArray :=
  if i < m then
    let d := (((rd64 keys i - mn) >>> sh) &&& 2047).toUSize
    hist keys (i + 1) m mn sh (wr64 cnt d (rd64 cnt d + 1))
  else cnt
termination_by m.toNat - i.toNat
decreasing_by
  have h : i < m := by assumption
  rw [usize_toNat_succ i m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Soma de prefixos exclusiva (contagens → posições iniciais); devolve também a maior contagem. -/
def scan (cnt : ByteArray) (d : USize) (acc : UInt64) (big : UInt64) : ByteArray × UInt64 :=
  if d < 2048 then
    let c := rd64 cnt d
    scan (wr64 cnt d acc) (d + 1) (acc + c) (if c > big then c else big)
  else (cnt, big)
termination_by 2048 - d.toNat
decreasing_by
  have h : d < 2048 := by assumption
  have h2 : (2048 : USize).toNat = 2048 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  rw [usize_toNat_succ d 2048 h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Espalha (chave, índice) de `src` para `dst` nas posições do dígito (estável). -/
def scatter (sk si : ByteArray) (i m : USize) (mn sh : UInt64) (pos dk di : ByteArray) :
    ByteArray × ByteArray × ByteArray :=
  if i < m then
    let k := rd64 sk i
    let d := (((k - mn) >>> sh) &&& 2047).toUSize
    let p := rd64 pos d
    let pu := p.toUSize
    scatter sk si (i + 1) m mn sh (wr64 pos d (p + 1)) (wr64 dk pu k) (wr32 di pu (rd32 si i))
  else (pos, dk, di)
termination_by m.toNat - i.toNat
decreasing_by
  have h : i < m := by assumption
  rw [usize_toNat_succ i m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Passadas LSD a partir do deslocamento `sh`; devolve o array de índices ordenado. -/
def passes (fuel : Nat) (sk si dk di : ByteArray) (m : USize) (mn range : UInt64) (sh : UInt64) : ByteArray :=
  match fuel with
  | 0 => si
  | fuel + 1 =>
    if sh ≥ 64 || (sh > 0 && (range >>> sh) == 0) then si
    else
      let cnt := hist sk 0 m mn sh (zeros64 2048)
      let (pos, big) := scan cnt 0 0 0
      if big.toUSize == m then
        passes fuel sk si dk di m mn range (sh + 11)
      else
        let (_, dk', di') := scatter sk si 0 m mn sh pos dk di
        passes fuel dk' di' sk si m mn range (sh + 11)

/-- Acrescenta os `nn` índices de `nulls` a partir da posição `off` de `dst`. -/
def appendNulls (dst nulls : ByteArray) (j nn off : USize) : ByteArray :=
  if j < nn then appendNulls (wr32 dst (off + j) (rd32 nulls j)) nulls (j + 1) nn off
  else dst
termination_by nn.toNat - j.toNat
decreasing_by
  have h : j < nn := by assumption
  rw [usize_toNat_succ j nn h]; have := USize.lt_iff_toNat_lt.mp h; omega

end Radix
end Tabulean
