import Tabulean.Ops
import Tabulean.Compute.Raw

/-! Ordenação rápida: argsort por radix LSD (estável) sobre chaves de 64 bits.

* Cada valor vira uma chave `UInt64` cuja ordem sem sinal é a ordem de `DType.le`
  (inteiros: inverte o bit de sinal; float: truque IEEE — negativos têm todos os bits
  invertidos, positivos só o de sinal; `-0.0` é normalizado para `+0.0`).
  Descendente = complemento da chave (mantém a estabilidade).
* Nulos vão para o fim, na ordem original (como `sortBy`).
* Chaves são reduzidas por `k - min`; só se fazem as passadas de 11 bits necessárias para
  `max - min`, e passadas em que todas as chaves caem no mesmo dígito são puladas.

**Dívida de prova**: `sortByFast` não está ligado a `sortBy` por teorema (a prova de que o
radix LSD é uma ordenação estável sobre `ByteArray` é longa). Há teste diferencial contra
`sortBy` (`Tests/MemCheck.lean`) e checksum contra polars/pyarrow no benchmark.
Diferenças conhecidas em relação a `sortBy`: só com `NaN` (onde `≤` de `Float` não é uma
ordem); aqui todo `NaN` (qualquer sinal ou payload) é normalizado para o `NaN` canônico e
vai depois de `+∞`, como no polars. -/

namespace Tabulean
open Raw

namespace DType

@[inline] def keyBool {n : Nat} (s : Bitmap n) (i : Fin n) : UInt64 := if Bitmap.get s i then 1 else 0
@[inline] def keyI32 {n : Nat} (s : Buf UInt32 n) (i : Fin n) : UInt64 :=
  (Buf.get s i).toInt32.toInt64.toUInt64 ^^^ 0x8000000000000000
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

/-- Chave de ordenação de 64 bits (`none` = tipo sem chave numérica: usa `sortBy`). -/
def sortKey : (t : DType) → Option ({n : Nat} → t.Store n → Fin n → UInt64)
  | .bool => some keyBool
  | .int32 => some keyI32
  | .int64 => some keyI64
  | .float64 => some keyF64
  | .float32 => some keyF32
  | .timestamp => some keyI64
  | .date => some keyI32
  | .utf8 => none

end DType

namespace Radix

/-- Fase 1: separa válidos (chave, índice) e nulos (índice). -/
@[specialize] def build {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (desc : Bool)
    (i nU : USize) (hn : nU.toNat = n) (keys idx nulls : ByteArray) (nv nn : USize) :
    ByteArray × ByteArray × ByteArray × USize × USize :=
  if h : i < nU then
    have hi : i.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    let fi : Fin n := ⟨i.toNat, hi⟩
    if valid fi then
      let k := key fi
      let k := if desc then ~~~k else k
      build key valid desc (i + 1) nU hn (wr64 keys nv k) (wr32 idx nv i.toUInt32) nulls (nv + 1) nn
    else
      build key valid desc (i + 1) nU hn keys idx (wr32 nulls nn i.toUInt32) nv (nn + 1)
  else (keys, idx, nulls, nv, nn)
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i nU h]; omega)

/-- Mínimo e máximo das chaves `[i, m)`. -/
def minMax (keys : ByteArray) (i m : USize) (mn mx : UInt64) : UInt64 × UInt64 :=
  if i < m then
    let k := rd64 keys i
    minMax keys (i + 1) m (if k < mn then k else mn) (if k > mx then k else mx)
  else (mn, mx)
termination_by m.toNat - i.toNat
decreasing_by
  have h : i < m := by assumption
  rw [usize_toNat_succ i m h]; have := USize.lt_iff_toNat_lt.mp h; omega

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

/-- Permutação estável que ordena (como `ByteArray` de índices `UInt32`, nulos no fim). -/
@[specialize] def argsort {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (desc : Bool) (h : n < 2 ^ 32) :
    ByteArray :=
  let nU := USize.ofNat n
  have hn : nU.toNat = n := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)
  let (keys, idx, nulls, nv, nn) := build key valid desc 0 nU hn (zeros64 n) (zeros32 n) (zeros32 n) 0 0
  let (mn, mx) := minMax keys 0 nv 0xFFFFFFFFFFFFFFFF 0
  let sorted := if nv ≤ 1 || mn == mx then idx
    else passes 6 keys idx (zeros64 n) (zeros32 n) nv mn (mx - mn) 0
  -- acrescenta os nulos depois dos válidos
  appendNulls sorted nulls 0 nn nv
where
  appendNulls (dst nulls : ByteArray) (j nn off : USize) : ByteArray :=
    if j < nn then appendNulls (wr32 dst (off + j) (rd32 nulls j)) nulls (j + 1) nn off
    else dst
  termination_by nn.toNat - j.toNat
  decreasing_by
    have h : j < nn := by assumption
    rw [usize_toNat_succ j nn h]; have := USize.lt_iff_toNat_lt.mp h; omega

end Radix

namespace Column
variable {t : DType} {n : Nat}

/-- Permutação que ordena a coluna (estável; nulos no fim), se o tipo tiver chave numérica. -/
def argsortFast (c : Column t n) (descending : Bool := false) : Option ByteArray :=
  if h : n < 2 ^ 32 then
    -- um ramo por (tipo, validade): o laço de chaves é especializado (sem closure por elemento)
    match t, c.data, c.valid with
    | .bool, d, none => some (Radix.argsort (fun i => DType.keyBool d i) (fun _ => true) descending h)
    | .bool, d, some v => some (Radix.argsort (fun i => DType.keyBool d i) (fun i => v.get i) descending h)
    | .int32, d, none => some (Radix.argsort (fun i => DType.keyI32 d i) (fun _ => true) descending h)
    | .int32, d, some v => some (Radix.argsort (fun i => DType.keyI32 d i) (fun i => v.get i) descending h)
    | .int64, d, none => some (Radix.argsort (fun i => DType.keyI64 d i) (fun _ => true) descending h)
    | .int64, d, some v => some (Radix.argsort (fun i => DType.keyI64 d i) (fun i => v.get i) descending h)
    | .float64, d, none => some (Radix.argsort (fun i => DType.keyF64 d i) (fun _ => true) descending h)
    | .float64, d, some v => some (Radix.argsort (fun i => DType.keyF64 d i) (fun i => v.get i) descending h)
    | .float32, d, some v => some (Radix.argsort (fun i => DType.keyF32 d i) (fun i => v.get i) descending h)
    | .float32, d, none => some (Radix.argsort (fun i => DType.keyF32 d i) (fun _ => true) descending h)
    | .timestamp, d, some v => some (Radix.argsort (fun i => DType.keyI64 d i) (fun i => v.get i) descending h)
    | .date, d, some v => some (Radix.argsort (fun i => DType.keyI32 d i) (fun i => v.get i) descending h)
    | .timestamp, d, none => some (Radix.argsort (fun i => DType.keyI64 d i) (fun _ => true) descending h)
    | .date, d, none => some (Radix.argsort (fun i => DType.keyI32 d i) (fun _ => true) descending h)
    | .utf8, _, _ => none
  else none

end Column

namespace DataFrame
variable {σ : Schema}

/-- Linhas na ordem dada por uma permutação em `UInt32` (índices fora de faixa viram 0). -/
@[inline] def takePerm (df : DataFrame σ) (perm : ByteArray) (T : Nat := 1) : DataFrame σ :=
  df.takeT (m := df.nrows) (fun j =>
    let v := (rd32 perm (USize.ofNat j.val)).toNat
    if h : v < df.nrows then ⟨v, h⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩) df.small T

/-- Ordenação estável por uma coluna, nulos no fim — radix sort para tipos numéricos
(cai em `sortBy` para os demais). Mesmo resultado de `sortBy` (teste diferencial; ver
dívida de prova no topo do arquivo). -/
def sortByFast (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (descending : Bool := false)
    (T : Nat := 1) : DataFrame σ :=
  match (df.col nm).argsortFast descending with
  | some perm => df.takePerm perm T
  | none => df.sortBy nm descending

end DataFrame
end Tabulean
