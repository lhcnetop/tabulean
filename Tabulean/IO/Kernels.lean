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

/-- `uleb` com atalho para cabeçalhos de um byte, o caso comum em runs curtos (`ulebF_eq`). -/
@[inline] def ulebF (b : ByteArray) (p : Nat) : Nat × Nat :=
  let x := gb b p
  if x < 128 then (x.toNat, p + 1) else uleb b p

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

theorem lit8 (n : Nat) (hn : n ≤ 56) : (OfNat.ofNat n : USize).toNat ≤ 56 := by
  rw [USize.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) hn

theorem fits8 {a : ByteArray} {o : USize} (h : o + 64 ≤ a.usize ∧ o ≤ o + 64) (k : USize) (hk : k.toNat ≤ 56) : (o + k).toNat + 8 ≤ a.size := by
  have hu := usize_le_size a
  have e : (64 : USize).toNat = 64 := by
    rw [USize.toNat_ofNat]; apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have h1 := USize.le_iff_toNat_le.1 h.1
  have h2 := USize.le_iff_toNat_le.1 h.2
  rw [USize.toNat_add, e] at h1 h2
  rw [USize.toNat_add]
  have hb : 64 < 2 ^ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have ho : o.toNat < 2 ^ System.Platform.numBits := o.toNat_lt_size
  by_cases c : o.toNat + 64 < 2 ^ System.Platform.numBits
  · rw [Nat.mod_eq_of_lt c] at h1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- Oito palavras seguidas a partir do byte `o`, com uma só checagem de limite (`wr8x64_eq`). -/
@[inline] def wr8x64 (a : ByteArray) (o : USize) (v0 v1 v2 v3 v4 v5 v6 v7 : UInt64) : ByteArray :=
  if h : o + 64 ≤ a.usize ∧ o ≤ o + 64 then
    let a0 := a.usetUInt64LE (o + 0) v0 (fits8 h 0 (by simp))
    let a1 := a0.usetUInt64LE (o + 8) v1 (by simp only [a0, W64.size_uset]; exact fits8 h 8 (lit8 _ (by decide)))
    let a2 := a1.usetUInt64LE (o + 16) v2 (by simp only [a0, a1, W64.size_uset]; exact fits8 h 16 (lit8 _ (by decide)))
    let a3 := a2.usetUInt64LE (o + 24) v3 (by simp only [a0, a1, a2, W64.size_uset]; exact fits8 h 24 (lit8 _ (by decide)))
    let a4 := a3.usetUInt64LE (o + 32) v4 (by simp only [a0, a1, a2, a3, W64.size_uset]; exact fits8 h 32 (lit8 _ (by decide)))
    let a5 := a4.usetUInt64LE (o + 40) v5 (by simp only [a0, a1, a2, a3, a4, W64.size_uset]; exact fits8 h 40 (lit8 _ (by decide)))
    let a6 := a5.usetUInt64LE (o + 48) v6 (by simp only [a0, a1, a2, a3, a4, a5, W64.size_uset]; exact fits8 h 48 (lit8 _ (by decide)))
    a6.usetUInt64LE (o + 56) v7 (by simp only [a0, a1, a2, a3, a4, a5, a6, W64.size_uset]; exact fits8 h 56 (lit8 _ (by decide)))
  else wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 a (o + 0) v0) (o + 8) v1) (o + 16) v2) (o + 24) v3) (o + 32) v4) (o + 40) v5) (o + 48) v6) (o + 56) v7

/-- `n` blocos de 64 bytes com a palavra `v`, a partir do byte `o`. -/
def fill64 (v : UInt64) (out : ByteArray) (o : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 => fill64 v (wr8x64 out o v v v v v v v v) (o + 64) f

/-- `fillU` com 64 bytes por volta enquanto dá; é sempre igual a `fillU` (`fillF_eq`). -/
def fillF (out : ByteArray) (v : UInt64) (o stop : USize) (f : Nat) : ByteArray :=
  let k := min ((stop - o).toNat / 64) (f / 8)
  if o ≤ stop then fillU (fill64 v out o k) v (o + 64 * k.toUSize) stop (f - 8 * k) else fillU out v o stop f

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
      let (h, q) := ulebF b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) (n - k)
        let byteW := (bw + 7) / 8
        if q + byteW > stop then .error "híbrido RLE: run truncado" else
        let v := (rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * byteW).toUInt64) - 1)
        if v > mask then .error "híbrido RLE: valor maior que o bit width" else
        hybU32 b stop bw mask fuel (q + byteW) (k + c) n
          (fillF out (v ||| (v <<< 32)) (4 * k).toUSize (4 * (k + c)).toUSize ((c + 1) / 2 + 1))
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

/-- Como `bpGather`, com 8 valores por volta: `bw ≤ 16`, valores de 8 bytes. Um grupo de 8 ocupa `bw` bytes; `x` traz os
quatro primeiros e `y`, lido `h = bw / 2` bytes adiante (e `s = 4` bits, se `bw` é ímpar), os outros. -/
def bp8 (b : ByteArray) (bw : UInt64) (h : USize) (s mask : UInt64) (d : ByteArray) (dn : UInt64) (out : ByteArray) (p o : USize) :
    Nat → Except String ByteArray
  | 0 => .ok out
  | f + 1 =>
    let x := rdu64 b p
    let y := rdu64 b (p + h) >>> s
    let i0 := x &&& mask
    let i1 := (x >>> bw) &&& mask
    let i2 := (x >>> (2 * bw)) &&& mask
    let i3 := (x >>> (3 * bw)) &&& mask
    let i4 := y &&& mask
    let i5 := (y >>> bw) &&& mask
    let i6 := (y >>> (2 * bw)) &&& mask
    let i7 := (y >>> (3 * bw)) &&& mask
    if i0 < dn && i1 < dn && i2 < dn && i3 < dn && i4 < dn && i5 < dn && i6 < dn && i7 < dn then
      bp8 b bw h s mask d dn (wr8x64 out o (rdu64 d (i0.toUSize <<< 3)) (rdu64 d (i1.toUSize <<< 3)) (rdu64 d (i2.toUSize <<< 3))
        (rdu64 d (i3.toUSize <<< 3)) (rdu64 d (i4.toUSize <<< 3)) (rdu64 d (i5.toUSize <<< 3)) (rdu64 d (i6.toUSize <<< 3))
        (rdu64 d (i7.toUSize <<< 3))) (p + bw.toUSize) (o + 64) f
    else .error "índice de dicionário fora do intervalo"

/-- Um run bit-packed que começa no byte `q`: `bp8` nos grupos de 8 quando dá, `bpGather` no resto. É sempre igual a
`bpGather` (`bpRun_eq`). -/
def bpRun (b : ByteArray) (bw mask : UInt64) (d : ByteArray) (dn : UInt64) (w : USize) (out : ByteArray) (q : Nat) (o : USize) (c : Nat) :
    Except String ByteArray :=
  let z := q + c * bw.toNat + 8
  if w == 8 && bw ≤ 16 && mask == ((1 : UInt64) <<< bw) - 1 && z < 2 ^ 60 && z.toUSize.toNat == z then
    match bp8 b bw (bw >>> 1).toUSize ((bw &&& 1) <<< 2) mask d dn out q.toUSize o (c / 8) with
    | .ok out => bpGather b bw mask d dn w out (8 * (q + c / 8 * bw.toNat)).toUInt64 (o + 64 * (c / 8).toUSize) (c % 8)
    | .error e => .error e
  else bpGather b bw mask d dn w out (8 * q).toUInt64 o c

def hybGather (b : ByteArray) (stop bw : Nat) (mask : UInt64) (d : ByteArray) (dn : Nat) (w : Nat) :
    (fuel p k n : Nat) → ByteArray → Except String ByteArray
  | 0, _, _, _, _ => .error "híbrido RLE: combustível esgotado"
  | fuel + 1, p, k, n, out =>
    if k ≥ n then .ok out
    else if p ≥ stop then .error "híbrido RLE: dados acabaram"
    else
      let (h, q) := ulebF b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) (n - k)
        let byteW := (bw + 7) / 8
        if q + byteW > stop then .error "híbrido RLE: run truncado" else
        let v := ((rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * byteW).toUInt64) - 1)).toNat
        if v ≥ dn then .error "índice de dicionário fora do intervalo" else
        let dv := dictVal d w.toUSize v.toUSize
        let out := if w == 4 then fillF out (dv ||| (dv <<< 32)) (4 * k).toUSize (4 * (k + c)).toUSize ((c + 1) / 2 + 1)
                   else fillF out dv (8 * k).toUSize (8 * (k + c)).toUSize (c + 1)
        hybGather b stop bw mask d dn w fuel (q + byteW) (k + c) n out
      else
        let groups := h >>> 1
        let c := min (groups * 8) (n - k)
        if q + (c * bw + 7) / 8 > stop then .error "híbrido RLE: run bit-packed truncado" else
        match bpRun b bw.toUInt64 mask d dn.toUInt64 w.toUSize out q (w * k).toUSize c with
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

/-- Os valores de um dicionário de largura `w`, um por índice, em sequência. -/
def dictCompact (w : Nat) (d : ByteArray) (dn : Nat) (idx : ByteArray) (n : Nat) : Except String ByteArray :=
  let ix (k : Nat) : Nat := (rd32 idx (4 * k)).toNat
  if (List.range n).all (fun k => ix k < dn) then
    .ok ⟨Array.ofFn (n := n * w) fun j => gb d (ix (j.val / w) * w + j.val % w)⟩
  else .error "índice de dicionário fora do intervalo"

/-- Copia o valor de `w` bytes (4, 8 ou 16) de `src[p..]` para `out[o..]`. -/
@[inline] def putW (out : ByteArray) (w o : USize) (src : ByteArray) (p : USize) : ByteArray :=
  if w == 16 then wru64 (wru64 out o (rdu64 src p)) (o + 8) (rdu64 src (p + 8))
  else putVal out w o (if w == 8 then rdu64 src p else (rdu32 src p).toUInt64)

/-- PLAIN com nulos: valores presentes contíguos a partir do byte `s` de `src`, espalhados
nas linhas válidas. -/
def expand (w : USize) (src : ByteArray) (s : USize) (valid out : ByteArray) (ob r k n : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if r < n then
      if r &&& 7 == 0 && gbu valid (r >>> 3) == 0 then expand w src s valid out ob (r + 8) k n f
      else if bitAtU valid r then
        expand w src s valid (putW out w (ob + r * w) src (s + k * w)) ob (r + 1) (k + 1) n f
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

/-! ## Strings: laços de 16 linhas por volta -/

/-- Soma `base` às duas metades de 32 bits de `x`, cada uma com a sua volta. -/
@[inline] def add2 (x : UInt64) (base : UInt32) : UInt64 :=
  (x.toUInt32 + base).toUInt64 ||| (((x >>> 32).toUInt32 + base).toUInt64 <<< 32)

/-- `shiftOffs` em blocos de 16: lê 64 bytes a partir de `s` e escreve a partir de `d`. -/
def shift16 (src dst : ByteArray) (base : UInt32) (s d : USize) : Nat → ByteArray
  | 0 => dst
  | f + 1 => shift16 src (wr8x64 dst d (add2 (rdu64 src s) base) (add2 (rdu64 src (s + 8)) base) (add2 (rdu64 src (s + 16)) base)
      (add2 (rdu64 src (s + 24)) base) (add2 (rdu64 src (s + 32)) base) (add2 (rdu64 src (s + 40)) base)
      (add2 (rdu64 src (s + 48)) base) (add2 (rdu64 src (s + 56)) base)) base (s + 64) (d + 64) f

/-- `shiftOffs` a partir de `j = 1`, 16 offsets por volta e o resto um a um (`shiftOffsF_eq`). -/
def shiftOffsF (src dst : ByteArray) (d : Nat) (base : UInt32) (n : Nat) : ByteArray :=
  let k := (n - 1) / 16
  if d + n < 0x20000000 && 4 * (d + n) ≤ dst.size && dst.size.toUSize.toNat == dst.size then
    shiftOffs src (shift16 src dst base 4 (4 * (d + 1)).toUSize k) d.toUSize base (1 + 16 * k).toUSize n.toUSize (n - 16 * k)
  else shiftOffs src dst d.toUSize base 1 n.toUSize n

/-- Os 16 índices a partir do byte `p` de `idx` são iguais (`x` são os dois primeiros). -/
@[inline] def same16 (idx : ByteArray) (p : USize) (x : UInt64) : Bool :=
  x == ((x >>> 32) ||| (x <<< 32)) && x == rdu64 idx (p + 8) && x == rdu64 idx (p + 16) && x == rdu64 idx (p + 24) && x == rdu64 idx (p + 32)
    && x == rdu64 idx (p + 40) && x == rdu64 idx (p + 48) && x == rdu64 idx (p + 56)

/-- O mesmo valor copiado `fuel` vezes em seguida. -/
def repCopy (src : ByteArray) (s : USize) (len : USize) (dst : ByteArray) (o : USize) : Nat → ByteArray
  | 0 => dst
  | f + 1 => repCopy src s len (copyBytes src s dst o len) (o + len) f

/-- `dictStrTotal` com um atalho para 16 índices iguais (`total16_eq`). -/
def total16 (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) (k n : USize) (tot : UInt64) : Nat → Except String Nat
  | 0 => .ok tot.toNat
  | f + 1 =>
    if k < n then
      let x := rdu64 idx (k <<< 2)
      let ix := x.toUInt32.toUInt64
      if ix < dn then
        let a := rdu32 doffs (ix.toUSize <<< 2)
        let z := rdu32 doffs ((ix.toUSize + 1) <<< 2)
        if k &&& 15 == 0 && n - k ≥ 16 && same16 idx (k <<< 2) x then total16 doffs dn idx (k + 16) n (tot + 16 * (z - a).toUInt64) f
        else total16 doffs dn idx (k + 1) n (tot + (z - a).toUInt64) f
      else .error "índice de dicionário fora do intervalo"
    else .ok tot.toNat

/-- Linhas de texto sem nulos, com um atalho para 16 índices iguais. `none`: o caso sai do que a prova cobre (dicionário com
offsets fora de ordem, buffer de tamanho errado), e quem chama usa `dictStrs`. -/
def dictRuns (doffs ddata idx : ByteArray) (r n o : USize) (offs data : ByteArray) : Nat → Option (ByteArray × ByteArray)
  | 0 => none
  | f + 1 =>
    if r < n then
      let x := rdu64 idx (r <<< 2)
      let ix := x.toUInt32.toUSize
      let a := (rdu32 doffs (ix <<< 2)).toUSize
      let z := (rdu32 doffs ((ix + 1) <<< 2)).toUSize
      let len := z - a
      if a ≤ z && z ≤ ddata.usize then
        if r &&& 15 == 0 && n - r ≥ 16 && same16 idx (r <<< 2) x && len < 65536 && o + 16 * len ≤ data.usize && o + 16 * len < 0x80000000 then
          let l := len.toUInt64
          let t := l * 0x200000002
          let v := (o.toUInt64 + l) + ((o.toUInt64 + 2 * l) <<< 32)
          let offs := wr8x64 offs ((r + 1) <<< 2) v (v + t) (v + 2 * t) (v + 3 * t) (v + 4 * t) (v + 5 * t) (v + 6 * t) (v + 7 * t)
          let data := if len == 1 then
              let w := (gbu ddata a).toUInt64 * 0x0101010101010101
              wru64 (wru64 data o w) (o + 8) w
            else repCopy ddata a len data o 16
          dictRuns doffs ddata idx (r + 16) n (o + 16 * len) offs data f
        else if len ≤ data.usize - o then
          dictRuns doffs ddata idx (r + 1) n (o + len) (wru32 offs ((r + 1) <<< 2) (o + len).toUInt32) (copyBytes ddata a data o len) f
        else none
      else none
    else if o == data.usize then some (offs, data) else none

/-- Total de bytes de `pres` textos; `runs` pede o laço com atalho. É sempre igual a `dictStrTotal` (`dictTotF_eq`). -/
def dictTotF (runs : Bool) (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) (pres : Nat) : Except String Nat :=
  if runs && pres < 0x10000000 then total16 doffs dn idx 0 pres.toUSize 0 pres else dictStrTotal doffs dn idx 0 0 pres

/-- Offsets e dados das `n` linhas de uma página; `runs` pede o laço com atalho. É sempre igual a `dictStrs` (`dictStrsF_eq`). -/
def dictStrsF (runs : Bool) (doffs ddata idx valid : ByteArray) (dense : Bool) (n tot : Nat) : ByteArray × ByteArray :=
  match if runs && dense && n < 0x10000000 && tot < 0x80000000 && ddata.size.toUSize.toNat == ddata.size then dictRuns doffs ddata idx 0 n.toUSize 0 (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate tot 0) (n + 1) else none with
  | some r => r
  | none => dictStrs doffs ddata idx valid dense 0 0 n.toUSize 0 (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate tot 0) n

end Tabulean.IO.K
