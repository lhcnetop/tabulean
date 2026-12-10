import Frame.IO.Bytes

/-! Kernels de decodificação Parquet → buffers Arrow (laços de cauda, sem alocação por
elemento). Todos totais; índices fora do intervalo viram `Except.error`. -/

namespace Frame.IO.K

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

@[inline] def setBit (bm : ByteArray) (i : Nat) : ByteArray :=
  wr8 bm (i / 8) (gb bm (i / 8) ||| ((1 : UInt8) <<< (i % 8).toUInt8))

/-- Liga os bits `[r, stop)` (byte a byte no miolo). -/
def setRange (bm : ByteArray) (r stop : Nat) : ByteArray :=
  if r < stop then
    if r % 8 == 0 && r + 64 ≤ stop then setRange (wr64 bm (r / 8) 0xFFFFFFFFFFFFFFFF) (r + 64) stop
    else if r % 8 == 0 && r + 8 ≤ stop then setRange (wr8 bm (r / 8) 0xff) (r + 8) stop
    else setRange (setBit bm r) (r + 1) stop
  else bm
termination_by stop - r

/-- OR de `c` bits de `src` (a partir do bit 0 do byte `sb`) em `dst` a partir do bit `row`.
Os bits de destino precisam estar zerados. -/
def orBits (src : ByteArray) (sb : Nat) (dst : ByteArray) (row c : Nat) (j : Nat) : ByteArray :=
  if 8 * j < c then
    let raw := gb src (sb + j)
    let rem := c - 8 * j
    let v : UInt8 := if rem ≥ 8 then raw else raw &&& ((1 <<< rem.toUInt8) - 1)
    let q := row / 8 + j
    let s := (row % 8).toUInt8
    let dst := if s == 0 then wr8 dst q (gb dst q ||| v)
      else wr8 (wr8 dst q (gb dst q ||| (v <<< s))) (q + 1) (gb dst (q + 1) ||| (v >>> (8 - s)))
    orBits src sb dst row c (j + 1)
  else dst
termination_by c - 8 * j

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

/-! ## Híbrido RLE / bit-packed → `UInt32` -/

def fill32 (out : ByteArray) (v : UInt32) (k stop : Nat) : ByteArray :=
  if k + 2 ≤ stop then fill32 (wr64 out (4 * k) (v.toUInt64 ||| (v.toUInt64 <<< 32))) v (k + 2) stop
  else if k < stop then fill32 (wr32 out (4 * k) v) v (k + 1) stop
  else out
termination_by stop - k

def unpack32 (b : ByteArray) (base bw : Nat) (mask : UInt64) (out : ByteArray) (k j c : Nat) : ByteArray :=
  if j < c then
    let bit := j * bw
    let v := (rd64 b (base + bit / 8) >>> (bit % 8).toUInt64) &&& mask
    unpack32 b base bw mask (wr32 out (4 * (k + j)) v.toUInt32) k (j + 1) c
  else out
termination_by c - j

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
        hybU32 b stop bw mask fuel (q + byteW) (k + c) n (fill32 out v.toUInt32 k (k + c))
      else
        let groups := h >>> 1
        let c := min (groups * 8) (n - k)
        if q + (c * bw + 7) / 8 > stop then .error "híbrido RLE: run bit-packed truncado" else
        hybU32 b stop bw mask fuel (q + groups * bw) (k + c) n (unpack32 b q bw mask out k 0 c)

/-- Decodifica `n` índices; devolve buffer de `4n` bytes. -/
def indices (b : ByteArray) (p stop bw n : Nat) : Except String ByteArray :=
  if bw > 32 then .error s!"bit width inválido: {bw}"
  else hybU32 b stop bw (((1 : UInt64) <<< bw.toUInt64) - 1) (stop - p + 1) p 0 n (ByteArray.replicate (4 * n) 0)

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
        defRuns b stop fuel (q + groups) (row + c) n (orBits b q bm row c 0)

/-- Bitmap de `n` linhas a partir dos níveis em `b[p, stop)`; devolve (bitmap, presentes). -/
def defLevels (b : ByteArray) (p stop n : Nat) : Except String (ByteArray × Nat) := do
  let bm ← defRuns b stop (stop - p + 1) p 0 n (ByteArray.replicate ((n + 7) / 8) 0)
  pure (bm, popcount bm n)

/-! ## Gather de dicionário e expansão de nulos (larguras 4 e 8) -/

def gatherDense8 (d : ByteArray) (dn : Nat) (idx out : ByteArray) (r n : Nat) : Except String ByteArray :=
  if r < n then
    let ix := (rd32 idx (4 * r)).toNat
    if ix < dn then gatherDense8 d dn idx (wr64 out (8 * r) (rd64 d (8 * ix))) (r + 1) n
    else .error "índice de dicionário fora do intervalo"
  else .ok out
termination_by n - r

def gatherDense4 (d : ByteArray) (dn : Nat) (idx out : ByteArray) (r n : Nat) : Except String ByteArray :=
  if r < n then
    let ix := (rd32 idx (4 * r)).toNat
    if ix < dn then gatherDense4 d dn idx (wr32 out (4 * r) (rd32 d (4 * ix))) (r + 1) n
    else .error "índice de dicionário fora do intervalo"
  else .ok out
termination_by n - r

/-- Linhas válidas recebem `d[idx[k]]` (k = k-ésimo presente). `w ∈ {4, 8}`. -/
def gatherSparse (w : Nat) (d : ByteArray) (dn : Nat) (idx valid out : ByteArray) (r k n : Nat) : Except String ByteArray :=
  if r < n then
    if r % 8 == 0 && r + 8 ≤ n && gb valid (r / 8) == 0 then gatherSparse w d dn idx valid out (r + 8) k n
    else if bitAt valid r then
      let ix := (rd32 idx (4 * k)).toNat
      if ix < dn then
        let out := if w == 8 then wr64 out (8 * r) (rd64 d (8 * ix)) else wr32 out (4 * r) (rd32 d (4 * ix))
        gatherSparse w d dn idx valid out (r + 1) (k + 1) n
      else .error "índice de dicionário fora do intervalo"
    else gatherSparse w d dn idx valid out (r + 1) k n
  else .ok out
termination_by n - r

/-- PLAIN com nulos: valores presentes contíguos em `src[s..]` espalhados nas linhas válidas. -/
def expand (w : Nat) (src : ByteArray) (s : Nat) (valid out : ByteArray) (r k n : Nat) : ByteArray :=
  if r < n then
    if r % 8 == 0 && r + 8 ≤ n && gb valid (r / 8) == 0xff then
      expand w src s valid (src.copySlice (s + k * w) out (r * w) (8 * w) false) (r + 8) (k + 8) n
    else if r % 8 == 0 && r + 8 ≤ n && gb valid (r / 8) == 0 then expand w src s valid out (r + 8) k n
    else if bitAt valid r then
      let out := if w == 8 then wr64 out (8 * r) (rd64 src (s + 8 * k)) else wr32 out (4 * r) (rd32 src (s + 4 * k))
      expand w src s valid out (r + 1) (k + 1) n
    else expand w src s valid out (r + 1) k n
  else out
termination_by n - r

/-- Booleanos: bit `k` de `src` (a partir do byte `s`) vai para a linha do k-ésimo válido. -/
def expandBits (src : ByteArray) (s : Nat) (valid out : ByteArray) (r k n : Nat) : ByteArray :=
  if r < n then
    if bitAt valid r then
      expandBits src s valid (if bitAt src (8 * s + k) then setBit out r else out) (r + 1) (k + 1) n
    else expandBits src s valid out (r + 1) k n
  else out
termination_by n - r

/-- Empacota `n` valores `UInt32` (0/1) em bits. -/
def packBits (idx out : ByteArray) (k n : Nat) : ByteArray :=
  if k < n then packBits idx (if rd32 idx (4 * k) != 0 then setBit out k else out) (k + 1) n else out
termination_by n - k

/-! ## Strings (BYTE_ARRAY) -/

/-- Varre `pres` valores PLAIN (`len u32 LE` + bytes) a partir de `p`; devolve o total de bytes
de dados ou erro se passar de `stop`. -/
def plainStrTotal (b : ByteArray) (stop : Nat) (p k pres tot : Nat) : Except String Nat :=
  if k < pres then
    let len := (rd32 b p).toNat
    if p + 4 + len > stop then .error "BYTE_ARRAY PLAIN: valor além do fim da página"
    else plainStrTotal b stop (p + 4 + len) (k + 1) pres (tot + len)
  else .ok tot
termination_by pres - k

/-- Copia `len` bytes (cópia de 8 em 8 para valores curtos, com sobra dentro do buffer). -/
@[inline] def copyBytes (src : ByteArray) (s : Nat) (dst : ByteArray) (o len : Nat) : ByteArray :=
  if len ≤ 8 && o + 8 ≤ dst.size then wr64 dst o (rd64 src s)
  else src.copySlice s dst o len false

/-- Constrói offsets (n+1) e dados a partir de valores PLAIN; linhas nulas = string vazia.
Também confere que todo valor não vazio começa numa fronteira de caractere UTF-8. -/
def plainStrs (b : ByteArray) (valid : ByteArray) (allValid : Bool)
    (p r n o : Nat) (offs data : ByteArray) (bad : Bool) : ByteArray × ByteArray × Bool :=
  if r < n then
    if allValid || bitAt valid r then
      let len := (rd32 b p).toNat
      let bad := bad || (len > 0 && (gb b (p + 4)) &&& 0xC0 == 0x80)
      let data := copyBytes b (p + 4) data o len
      plainStrs b valid allValid (p + 4 + len) (r + 1) n (o + len) (wr32 offs (4 * (r + 1)) (o + len).toUInt32) data bad
    else plainStrs b valid allValid p (r + 1) n o (wr32 offs (4 * (r + 1)) o.toUInt32) data bad
  else (offs, data, bad)
termination_by n - r

/-- Tamanho total dos valores de dicionário escolhidos. -/
def dictStrTotal (doffs : ByteArray) (dn : Nat) (idx : ByteArray) (k pres tot : Nat) : Except String Nat :=
  if k < pres then
    let ix := (rd32 idx (4 * k)).toNat
    if ix < dn then
      dictStrTotal doffs dn idx (k + 1) pres (tot + ((rd32 doffs (4 * (ix + 1))).toNat - (rd32 doffs (4 * ix)).toNat))
    else .error "índice de dicionário fora do intervalo"
  else .ok tot
termination_by pres - k

def dictStrs (doffs ddata : ByteArray) (idx valid : ByteArray) (allValid : Bool)
    (r k n o : Nat) (offs data : ByteArray) : ByteArray × ByteArray :=
  if r < n then
    if allValid || bitAt valid r then
      let ix := (rd32 idx (4 * k)).toNat
      let a := (rd32 doffs (4 * ix)).toNat
      let len := (rd32 doffs (4 * (ix + 1))).toNat - a
      dictStrs doffs ddata idx valid allValid (r + 1) (k + 1) n (o + len)
        (wr32 offs (4 * (r + 1)) (o + len).toUInt32) (copyBytes ddata a data o len)
    else dictStrs doffs ddata idx valid allValid (r + 1) k n o (wr32 offs (4 * (r + 1)) o.toUInt32) data
  else (offs, data)
termination_by n - r

/-- Soma `base` a `n` offsets de `src` (a partir do índice `j`), escrevendo em `dst[d + j]`. -/
def shiftOffs (src : ByteArray) (dst : ByteArray) (d base : Nat) (j n : Nat) : ByteArray :=
  if j < n then shiftOffs src (wr32 dst (4 * (d + j)) ((rd32 src (4 * j)).toNat + base).toUInt32) d base (j + 1) n
  else dst
termination_by n - j

end Frame.IO.K
