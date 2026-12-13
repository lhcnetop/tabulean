import Tabulean.IO.Bytes

/-! Kernels de decodificação Parquet → buffers Arrow.

Estilo: laços por recursão de cauda (viram `goto` em C) com cursores `USize`/`UInt64`
(aritmética de máquina) e um combustível `Nat` que decresce de 1 por iteração (só para a
terminação). Sem alocação por elemento (nada de tuplas/`Option` no laço). Todos os acessos
são checados (`rdu64`/`wru64`…: fora do buffer lê 0 / não escreve), e índices de dicionário
fora do intervalo viram `Except.error`. -/

namespace Tabulean.IO.K

/-- ULEB128: (valor, nova posição); no máximo 10 bytes. -/
def uleb (b : ByteArray) (p : Nat) : Nat × Nat :=
  go p 0 0 10
where
  go (q acc sh : Nat) : Nat → Nat × Nat
    | 0 => (acc, q)
    | f + 1 =>
      let x := gb b q
      let acc := acc ||| ((x &&& 0x7f).toNat <<< sh)
      if x &&& 0x80 == 0 then (acc, q + 1) else go (q + 1) acc (sh + 7) f

/-! ## Bits -/

@[inline] def bitAt (b : ByteArray) (i : Nat) : Bool := (gb b (i / 8) >>> (i % 8).toUInt8) &&& 1 != 0
@[inline] def bitAtU (b : ByteArray) (i : USize) : Bool := (gbu b (i >>> 3) >>> (i &&& 7).toUInt8) &&& 1 != 0

@[inline] def setBit (bm : ByteArray) (i : Nat) : ByteArray :=
  let q := i / 8
  let old := gb bm q
  wr8 bm q (old ||| ((1 : UInt8) <<< (i % 8).toUInt8))

@[inline] def setBitU (bm : ByteArray) (i : USize) : ByteArray :=
  let q := i >>> 3
  let old := gbu bm q
  wru8 bm q (old ||| ((1 : UInt8) <<< (i &&& 7).toUInt8))

/-- Liga os bits `[r, stop)`. -/
def setRange (bm : ByteArray) (r stop : Nat) : ByteArray :=
  if r < stop then
    if r % 8 == 0 && r + 64 ≤ stop then setRange (wr64 bm (r / 8) 0xFFFFFFFFFFFFFFFF) (r + 64) stop
    else if r % 8 == 0 && r + 8 ≤ stop then setRange (wr8 bm (r / 8) 0xff) (r + 8) stop
    else setRange (setBit bm r) (r + 1) stop
  else bm
termination_by stop - r

/-- OR de `c` bits de `src` (a partir do bit 0 do byte `sb`) em `dst` a partir do bit `row`
(bits de destino zerados). Byte a byte; se `row` é múltiplo de 8, palavra a palavra. -/
def orBitsGo (src dst : ByteArray) (sb q : USize) (s : UInt8) (c j : UInt64) : Nat → ByteArray
  | 0 => dst
  | f + 1 =>
    if j * 8 < c then
      let raw := gbu src (sb + j.toUSize)
      let rem := c - j * 8
      let v : UInt8 := if rem ≥ 8 then raw else raw &&& ((1 <<< rem.toUInt8) - 1)
      let qj := q + j.toUSize
      if s == 0 then
        let o0 := gbu dst qj
        orBitsGo src (wru8 dst qj (o0 ||| v)) sb q s c (j + 1) f
      else
        let o0 := gbu dst qj
        let o1 := gbu dst (qj + 1)
        let dst := wru8 dst qj (o0 ||| (v <<< s))
        orBitsGo src (wru8 dst (qj + 1) (o1 ||| (v >>> (8 - s)))) sb q s c (j + 1) f
    else dst

def orBits (src : ByteArray) (sb : Nat) (dst : ByteArray) (row c : Nat) (_j : Nat := 0) : ByteArray :=
  if row % 8 == 0 && c % 8 == 0 then src.copySlice sb dst (row / 8) (c / 8) false
  else orBitsGo src dst sb.toUSize (row / 8).toUSize (row % 8).toUInt8 c.toUInt64 0 ((c + 7) / 8 + 1)

@[inline] def popcount64 (x : UInt64) : Nat :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((x * (0x0101010101010101 : UInt64)) >>> 56).toNat

/-- Bits ligados em `[0, n)` de `bm`. -/
def popcount (bm : ByteArray) (n : Nat) : Nat :=
  go 0 0
where
  go (i acc : Nat) : Nat :=
    if i + 64 ≤ n then go (i + 64) (acc + popcount64 (rd64 bm (i / 8)))
    else if i < n then go (i + 1) (acc + (if bitAt bm i then 1 else 0))
    else acc
  termination_by n - i

/-! ## Híbrido RLE / bit-packed -/

/-- `out[o, stop)` ← `v` repetido (8 bytes por vez; o resto, 4). -/
def fillU (out : ByteArray) (v : UInt64) (o stop : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if o + 8 ≤ stop then fillU (wru64 out o v) v (o + 8) stop f
    else if o < stop then wru32 out o v.toUInt32
    else out

/-- Desempacota `fuel` valores de `bw` bits a partir do bit `bit` de `b` para `out` (u32 em `o`). -/
def unpackU (b : ByteArray) (bw mask : UInt64) (out : ByteArray) (bit : UInt64) (o : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let v := (rdu64 b (bit >>> 3).toUSize >>> (bit &&& 7)) &&& mask
    unpackU b bw mask (wru32 out o v.toUInt32) (bit + bw) (o + 4) f

/-- `n` valores do híbrido (`bw ≤ 32`) em `b[p, stop)` → `out[k..n)` como `UInt32` LE. -/
def hybU32 (b : ByteArray) (stop bw : Nat) (mask : UInt64) : (fuel p k n : Nat) → ByteArray → Except String ByteArray
  | 0, _, _, _, _ => .error "híbrido RLE: combustível esgotado"
  | fuel + 1, p, k, n, out =>
    if k ≥ n then .ok out
    else if p ≥ stop then .error "híbrido RLE: dados acabaram"
    else
      let (h, q) := uleb b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) (n - k)
        let byteW := (bw + 7) / 8
        if q + byteW > stop then .error "híbrido RLE: run truncado" else
        let v := (rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * byteW).toUInt64) - 1)
        if v > mask then .error "híbrido RLE: valor maior que o bit width" else
        hybU32 b stop bw mask fuel (q + byteW) (k + c) n
          (fillU out (v ||| (v <<< 32)) (4 * k).toUSize (4 * (k + c)).toUSize ((c + 1) / 2 + 1))
      else
        let groups := h >>> 1
        let c := min (groups * 8) (n - k)
        if q + (c * bw + 7) / 8 > stop then .error "híbrido RLE: run bit-packed truncado" else
        hybU32 b stop bw mask fuel (q + groups * bw) (k + c) n
          (unpackU b bw.toUInt64 mask out (8 * q).toUInt64 (4 * k).toUSize c)

/-- Decodifica `n` índices; devolve buffer de `4n` bytes. -/
def indices (b : ByteArray) (p stop bw n : Nat) : Except String ByteArray :=
  if bw > 32 then .error s!"bit width inválido: {bw}"
  else hybU32 b stop bw (((1 : UInt64) <<< bw.toUInt64) - 1) (stop - p + 1) p 0 n (ByteArray.replicate (4 * n) 0)

/-! ## Dicionário denso: híbrido → gather direto (sem buffer de índices) -/

@[inline] def dictVal (d : ByteArray) (w : USize) (ix : USize) : UInt64 :=
  if w == 8 then rdu64 d (ix <<< 3) else (rdu32 d (ix <<< 2)).toUInt64

@[inline] def putVal (out : ByteArray) (w : USize) (o : USize) (v : UInt64) : ByteArray :=
  if w == 8 then wru64 out o v else wru32 out o v.toUInt32

def bpGather (b : ByteArray) (bw mask : UInt64) (d : ByteArray) (dn : UInt64) (w : USize)
    (out : ByteArray) (bit : UInt64) (o : USize) : Nat → Except String ByteArray
  | 0 => .ok out
  | f + 1 =>
    let ix := (rdu64 b (bit >>> 3).toUSize >>> (bit &&& 7)) &&& mask
    if ix < dn then bpGather b bw mask d dn w (putVal out w o (dictVal d w ix.toUSize)) (bit + bw) (o + w) f
    else .error "índice de dicionário fora do intervalo"

def rleFill (out : ByteArray) (w : USize) (v : UInt64) (o stop : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 => if o < stop then rleFill (putVal out w o v) w v (o + w) stop f else out

def hybGather (b : ByteArray) (stop bw : Nat) (mask : UInt64) (d : ByteArray) (dn : Nat) (w : Nat) :
    (fuel p k n : Nat) → ByteArray → Except String ByteArray
  | 0, _, _, _, _ => .error "híbrido RLE: combustível esgotado"
  | fuel + 1, p, k, n, out =>
    if k ≥ n then .ok out
    else if p ≥ stop then .error "híbrido RLE: dados acabaram"
    else
      let (h, q) := uleb b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) (n - k)
        let byteW := (bw + 7) / 8
        if q + byteW > stop then .error "híbrido RLE: run truncado" else
        let v := ((rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * byteW).toUInt64) - 1)).toNat
        if v ≥ dn then .error "índice de dicionário fora do intervalo" else
        let dv := dictVal d w.toUSize v.toUSize
        let out := if w == 4 then fillU out (dv ||| (dv <<< 32)) (4 * k).toUSize (4 * (k + c)).toUSize ((c + 1) / 2 + 1)
                   else fillU out dv (8 * k).toUSize (8 * (k + c)).toUSize (c + 1)
        hybGather b stop bw mask d dn w fuel (q + byteW) (k + c) n out
      else
        let groups := h >>> 1
        let c := min (groups * 8) (n - k)
        if q + (c * bw + 7) / 8 > stop then .error "híbrido RLE: run bit-packed truncado" else
        match bpGather b bw.toUInt64 mask d dn.toUInt64 w.toUSize out (8 * q).toUInt64 (w * k).toUSize c with
        | .ok out => hybGather b stop bw mask d dn w fuel (q + groups * bw) (k + c) n out
        | .error e => .error e

/-- Página densa com dicionário (`w ∈ {4, 8}`): `n` linhas escritas em `out` a partir da linha `row`. -/
def gatherDict (b : ByteArray) (p stop bw : Nat) (d : ByteArray) (dn w : Nat) (out : ByteArray) (row n : Nat) :
    Except String ByteArray :=
  if bw > 32 then .error s!"bit width inválido: {bw}"
  else hybGather b stop bw (((1 : UInt64) <<< bw.toUInt64) - 1) d dn w (stop - p + 1) p row (row + n) out

/-! ## Níveis de definição (maxDef = 1) → bitmap de validade -/

def defRuns (b : ByteArray) (stop : Nat) : (fuel p row n : Nat) → ByteArray → Except String ByteArray
  | 0, _, _, _, _ => .error "níveis de definição: combustível esgotado"
  | fuel + 1, p, row, n, bm =>
    if row ≥ n then .ok bm
    else if p ≥ stop then .error "níveis de definição: dados acabaram"
    else
      let (h, q) := uleb b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) (n - row)
        let v := gb b q
        if q + 1 > stop then .error "níveis de definição: run truncado"
        else if v > 1 then .error "nível de definição > 1 (aninhamento não suportado)"
        else defRuns b stop fuel (q + 1) (row + c) n (if v == 1 then setRange bm row (row + c) else bm)
      else
        let groups := h >>> 1
        let c := min (groups * 8) (n - row)
        if q + (c + 7) / 8 > stop then .error "níveis de definição: run truncado" else
        defRuns b stop fuel (q + groups) (row + c) n (orBits b q bm row c)

/-- Bitmap de `n` linhas a partir dos níveis em `b[p, stop)`; devolve (bitmap, presentes). -/
def defLevels (b : ByteArray) (p stop n : Nat) : Except String (ByteArray × Nat) := do
  let bm ← defRuns b stop (stop - p + 1) p 0 n (ByteArray.replicate ((n + 7) / 8 + 8) 0)
  let bm := bm.extract 0 ((n + 7) / 8)
  pure (bm, popcount bm n)

/-! ## Com nulos: gather esparso e expansão -/

/-- Linhas válidas recebem `d[idx[k]]` (k = k-ésimo presente). Pula bytes de validade zerados. -/
def gatherSparse (w : USize) (d : ByteArray) (dn : UInt64) (idx valid out : ByteArray) (ob r k n : USize) :
    Nat → Except String ByteArray
  | 0 => .ok out
  | f + 1 =>
    if r < n then
      if r &&& 7 == 0 && gbu valid (r >>> 3) == 0 then gatherSparse w d dn idx valid out ob (r + 8) k n f
      else if bitAtU valid r then
        let ix := (rdu32 idx (k <<< 2)).toUInt64
        if ix < dn then gatherSparse w d dn idx valid (putVal out w (ob + r * w) (dictVal d w ix.toUSize)) ob (r + 1) (k + 1) n f
        else .error "índice de dicionário fora do intervalo"
      else gatherSparse w d dn idx valid out ob (r + 1) k n f
    else .ok out

/-- PLAIN com nulos: valores presentes contíguos a partir do byte `s` de `src`, espalhados
nas linhas válidas. -/
def expand (w : USize) (src : ByteArray) (s : USize) (valid out : ByteArray) (ob r k n : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if r < n then
      if r &&& 7 == 0 && gbu valid (r >>> 3) == 0 then expand w src s valid out ob (r + 8) k n f
      else if bitAtU valid r then
        expand w src s valid (putVal out w (ob + r * w) (if w == 8 then rdu64 src (s + k * w) else (rdu32 src (s + k * w)).toUInt64))
          ob (r + 1) (k + 1) n f
      else expand w src s valid out ob (r + 1) k n f
    else out

/-- Booleanos: bit `k` de `src` (a partir do byte `s`) vai para a linha do k-ésimo válido. -/
def expandBits (src : ByteArray) (s : USize) (valid out : ByteArray) (r k n : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if r < n then
      if bitAtU valid r then
        expandBits src s valid (if bitAtU src ((s <<< 3) + k) then setBitU out r else out) (r + 1) (k + 1) n f
      else expandBits src s valid out (r + 1) k n f
    else out

/-- Empacota `n` valores `UInt32` (0/1) em bits. -/
def packBits (idx out : ByteArray) (k n : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 => if k < n then packBits idx (if rdu32 idx (k <<< 2) != 0 then setBitU out k else out) (k + 1) n f else out

/-! ## Strings (BYTE_ARRAY) -/

/-- Total de bytes de `pres` valores PLAIN (`len u32 LE` + bytes) a partir de `p`; erro se passar de `stop`. -/
def plainStrTotal (b : ByteArray) (stop : UInt64) (p tot : UInt64) : Nat → Except String Nat
  | 0 => .ok tot.toNat
  | f + 1 =>
    let len := (rdu32 b p.toUSize).toUInt64
    if p + 4 + len > stop then .error "BYTE_ARRAY PLAIN: valor além do fim da página"
    else plainStrTotal b stop (p + 4 + len) (tot + len) f

/-- Copia `len` bytes (valores curtos: uma palavra de 8, com sobra dentro do buffer). -/
@[inline] def copyBytes (src : ByteArray) (s : USize) (dst : ByteArray) (o len : USize) : ByteArray :=
  if len ≤ 8 && (o + 8).toNat ≤ dst.size then wru64 dst o (rdu64 src s)
  else src.copySlice s.toNat dst o.toNat len.toNat false

/-- Offsets (n+1) e dados a partir de valores PLAIN; linhas nulas = string vazia.
`bad` registra valor não vazio que começa no meio de um caractere UTF-8. -/
def plainStrs (b : ByteArray) (valid : ByteArray) (allValid : Bool)
    (p r n o : USize) (offs data : ByteArray) (bad : Bool) : Nat → ByteArray × ByteArray × Bool
  | 0 => (offs, data, bad)
  | f + 1 =>
    if r < n then
      if allValid || bitAtU valid r then
        let len := (rdu32 b p).toUSize
        let bad := bad || (len > 0 && (gbu b (p + 4)) &&& 0xC0 == 0x80)
        let data := copyBytes b (p + 4) data o len
        plainStrs b valid allValid (p + 4 + len) (r + 1) n (o + len) (wru32 offs ((r + 1) <<< 2) (o + len).toUInt32) data bad f
      else plainStrs b valid allValid p (r + 1) n o (wru32 offs ((r + 1) <<< 2) o.toUInt32) data bad f
    else (offs, data, bad)

/-- Tamanho total dos valores de dicionário escolhidos. -/
def dictStrTotal (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) (k : USize) (tot : UInt64) : Nat → Except String Nat
  | 0 => .ok tot.toNat
  | f + 1 =>
    let ix := (rdu32 idx (k <<< 2)).toUInt64
    if ix < dn then
      let a := rdu32 doffs (ix.toUSize <<< 2)
      let z := rdu32 doffs ((ix.toUSize + 1) <<< 2)
      dictStrTotal doffs dn idx (k + 1) (tot + (z - a).toUInt64) f
    else .error "índice de dicionário fora do intervalo"

def dictStrs (doffs ddata : ByteArray) (idx valid : ByteArray) (allValid : Bool)
    (r k n o : USize) (offs data : ByteArray) : Nat → ByteArray × ByteArray
  | 0 => (offs, data)
  | f + 1 =>
    if r < n then
      if allValid || bitAtU valid r then
        let ix := (rdu32 idx (k <<< 2)).toUSize
        let a := (rdu32 doffs (ix <<< 2)).toUSize
        let len := (rdu32 doffs ((ix + 1) <<< 2)).toUSize - a
        dictStrs doffs ddata idx valid allValid (r + 1) (k + 1) n (o + len)
          (wru32 offs ((r + 1) <<< 2) (o + len).toUInt32) (copyBytes ddata a data o len) f
      else dictStrs doffs ddata idx valid allValid (r + 1) k n o (wru32 offs ((r + 1) <<< 2) o.toUInt32) data f
    else (offs, data)

/-- `dst[d + j] ← src[j] + base` para `j ∈ [j0, n)` (offsets u32). -/
def shiftOffs (src dst : ByteArray) (d : USize) (base : UInt32) (j n : USize) : Nat → ByteArray
  | 0 => dst
  | f + 1 =>
    if j < n then shiftOffs src (wru32 dst ((d + j) <<< 2) (rdu32 src (j <<< 2) + base)) d base (j + 1) n f
    else dst

end Tabulean.IO.K
