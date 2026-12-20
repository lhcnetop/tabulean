import Tabulean.IO.Bytes
import Tabulean.IO.Kernels

/-! Kernels do escritor Parquet: compactação de não-nulos, dicionários com hash aberto,
híbrido RLE/bit-packed, PLAIN de strings, estatísticas min/max.

Convenções: laços quentes em `USize` com combustível `Nat` (totais, viram laços em C);
saídas pré-alocadas no tamanho exato quando ele é conhecido, `push` quando não é.
Bitmaps de validade seguem o Arrow (bit `i` = byte `i/8`, bit `i%8`). -/

namespace Tabulean.IO.E
open Tabulean.IO

/-! ## Bitmaps -/

@[inline] def bitU (bm : ByteArray) (r : USize) : Bool := (gbu bm (r >>> 3) >>> (r &&& 7).toUInt8) &&& 1 != 0

/-- Bits ligados em `[a, b)`, `a` múltiplo de 8. -/
def rangePop (bm : ByteArray) (a b : Nat) : Nat :=
  go (a / 8).toUSize a.toUSize b.toUSize 0 (b - a + 1)
where
  go (q : USize) (r b : USize) (acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 =>
      if r + 64 ≤ b then go (q + 8) (r + 64) b (acc + K.popcount64 (rdu64 bm q)) f
      else if r < b then go q (r + 1) b (acc + (if bitU bm r then 1 else 0)) f
      else acc

def countValid (valid : Option ByteArray) (a b : Nat) : Nat :=
  match valid with
  | none => b - a
  | some bm => rangePop bm a b

/-! ## Compactação dos valores não nulos (largura fixa 4 ou 8) -/

/-- Copia o valor da linha `r` para `out[o..]`. -/
@[inline] def mv (w : USize) (src out : ByteArray) (r o : USize) : ByteArray :=
  if w == 8 then wru64 out o (rdu64 src (r <<< 3)) else wru32 out o (rdu32 src (r <<< 2))

/-- Linhas `[r, b)` (`r` múltiplo de 8): bytes de validade `0xff` copiam 8 valores de uma vez,
`0x00` pulam, os demais vão bit a bit. -/
def compactGo (w : USize) (src valid out : ByteArray) (r b o : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if r ≥ b then out else
    let byte := gbu valid (r >>> 3)
    if r + 8 ≤ b && byte == 0xff then
      compactGo w src valid (src.copySlice (r * w).toNat out o.toNat (8 * w).toNat false) (r + 8) b (o + 8 * w) f
    else if r + 8 ≤ b && byte == 0 then compactGo w src valid out (r + 8) b o f
    else
      let v := bitU valid r
      compactGo w src valid (if v then mv w src out r o else out) (r + 1) b (if v then o + w else o) f

/-- `compactGo` para valores de mais de 8 bytes (decimais de 38 dígitos), um a um: as `k` linhas a partir de `r`. -/
def compactWide (w : Nat) (src bm : ByteArray) (r : Nat) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | k + 1 => compactWide w src bm (r + 1) (if bitU bm r.toUSize then src.copySlice (r * w) out out.size w else out) k

/-- Valores não nulos das linhas `[a, b)`, empacotados (`cnt` = quantos). -/
def compactFixed (w : Nat) (src : ByteArray) (valid : Option ByteArray) (a b cnt : Nat) : ByteArray :=
  match valid with
  | none => src.extract (a * w) (b * w)
  | some bm =>
    if w ≤ 8 then compactGo w.toUSize src bm (ByteArray.replicate (cnt * w) 0) a.toUSize b.toUSize 0 (b - a + 1)
    else compactWide w src bm a (ByteArray.emptyWithCapacity (cnt * w)) (b - a)

/-- Booleanos: bits das linhas válidas de `[a, b)`, empacotados LSB primeiro. -/
def compactBits (src : ByteArray) (valid : Option ByteArray) (a b cnt : Nat) : ByteArray :=
  go (ByteArray.replicate ((cnt + 7) / 8) 0) a.toUSize b.toUSize 0 (b - a + 1)
where
  go (out : ByteArray) (r b o : USize) : Nat → ByteArray
    | 0 => out
    | f + 1 =>
      if r ≥ b then out else
      let ok := match valid with | none => true | some bm => bitU bm r
      if !ok then go out (r + 1) b o f else
      let out := if bitU src r then
          let q := o >>> 3
          wru8 out q (gbu out q ||| ((1 : UInt8) <<< (o &&& 7).toUInt8))
        else out
      go out (r + 1) b (o + 1) f

/-! ## Saída com `push` -/

def pushVarint (out : ByteArray) (n : Nat) : ByteArray :=
  go out n 10
where
  go (out : ByteArray) (v : Nat) : Nat → ByteArray
    | 0 => out
    | f + 1 => if v < 128 then out.push v.toUInt8 else go (out.push ((v % 128) + 128).toUInt8) (v / 128) f

/-! ## Níveis de definição (largura 1) -/

/-- Níveis de definição das linhas `[a, b)` (`a` múltiplo de 8) no híbrido RLE/bit-packed:
um run RLE se todas válidas, senão um único run bit-packed que é o próprio bitmap. -/
def defLevels (valid : Option ByteArray) (a b cnt : Nat) : ByteArray :=
  let n := b - a
  match valid with
  | some bm =>
    if cnt != n then
      let g := (n + 7) / 8
      let out := pushVarint (ByteArray.emptyWithCapacity (g + 8)) (g * 2 + 1)
      let o := out.size
      let out := bm.copySlice (a / 8) (out ++ ByteArray.replicate g 0) o g false
      -- zera os bits além de `b` no último byte
      if n % 8 == 0 then out else wr8 out (o + g - 1) (gb out (o + g - 1) &&& ((1 <<< (n % 8).toUInt8) - 1))
    else (pushVarint .empty (n * 2)).push 1
  | none => (pushVarint .empty (n * 2)).push 1

/-! ## Híbrido RLE/bit-packed para índices de dicionário (u32) -/

/-- Empacota 8 valores a partir de `i` (zeros além de `e`) em `bw` bytes, escritos em `out[o..]`.
Acumulador de 64 bits descarregado de 4 em 4 bytes; o resto (múltiplo de 8 bits) no fim.
Precisa de 8 bytes de folga após `o + bw`. -/
def pack8 (idx : ByteArray) (i e : USize) (bw : UInt64) (out : ByteArray) (o : USize) : ByteArray :=
  go out o 0 0 0 9
where
  go (out : ByteArray) (o j : USize) (acc nb : UInt64) : Nat → ByteArray
    | 0 => out
    | f + 1 =>
      if j ≥ 8 then (if nb == 0 then out else wru64 out o acc) else
      let p := i + j
      let v := if p < e then (rdu32 idx (p <<< 2)).toUInt64 else 0
      let acc := acc ||| (v <<< nb)
      let nb := nb + bw
      if nb ≥ 32 then go (wru32 out o acc.toUInt32) (o + 4) (j + 1) (acc >>> 32) (nb - 32) f
      else go out o (j + 1) acc nb f

/-- Tamanho do run de valores iguais a `idx[i]` a partir de `i` (até `e`). -/
def runLen (idx : ByteArray) (i e : USize) (v : UInt32) (k : USize) : Nat → USize
  | 0 => k
  | f + 1 => if i + k < e && rdu32 idx ((i + k) <<< 2) == v then runLen idx i e v (k + 1) f else k

/-- varint em `out[o..]`; devolve o buffer (o tamanho sai de `varintLen`). -/
def putVarint (out : ByteArray) (o : USize) (v : UInt64) : Nat → ByteArray
  | 0 => out
  | f + 1 => if v < 128 then wru8 out o v.toUInt8 else putVarint (wru8 out o (v.toUInt8 ||| 128)) (o + 1) (v >>> 7) f

def varintLen (v : UInt64) : USize :=
  if v < 0x80 then 1 else if v < 0x4000 then 2 else if v < 0x200000 then 3 else if v < 0x10000000 then 4 else 5

/-- Codifica `idx[s, e)` (u32) com largura `bw`. Runs ≥ 8 viram RLE; o resto vai em runs
bit-packed de até 63 grupos (cabeçalho de 1 byte, escrito ao fechar o run). Saída
pré-alocada com a cota máxima e cortada no fim. -/
def hybrid (idx : ByteArray) (s e : Nat) (bw : Nat) : ByteArray :=
  let n := e - s
  let cap := (n / 8 + 2) * (bw + 10) + 16
  let (out, o) := go (ByteArray.replicate cap 0) 0 s.toUSize 0 0 (n + 1)
  out.extract 0 o.toNat
where
  vb : USize := ((bw + 7) / 8).toUSize
  /-- `hp` = posição do cabeçalho do run bit-packed aberto, `ng` = grupos nele (0 = nenhum). -/
  go (out : ByteArray) (o i hp : USize) (ng : UInt8) : Nat → ByteArray × USize
    | 0 => (out, o)
    | f + 1 =>
      let out := if i ≥ e.toUSize || ng == 63 then (if ng == 0 then out else wru8 out hp ((ng <<< 1) ||| 1)) else out
      if i ≥ e.toUSize then (out, o) else
      let ng := if ng == 63 then 0 else ng
      let v := rdu32 idx (i <<< 2)
      let r := runLen idx i e.toUSize v 1 (e - i.toNat)
      if r ≥ 8 then
        let out := if ng == 0 then out else wru8 out hp ((ng <<< 1) ||| 1)
        let h := (r <<< 1).toUInt64
        let out := putVarint out o h 10
        let o := o + varintLen h
        let out := wru32 out o v
        go out (o + vb) (i + r) 0 0 f
      else
        let (hp, o) := if ng == 0 then (o, o + 1) else (hp, o)
        go (pack8 idx i e.toUSize bw.toUInt64 out o) (o + bw.toUSize) (i + 8) hp (ng + 1) f

/-- Bits necessários para representar `0 .. n-1` (no mínimo 1). -/
def bitWidth (n : Nat) : Nat := max 1 (Nat.log2 (n - 1) + 1)

/-! ## Dicionários de largura fixa -/

@[inline] def hashU (k : UInt64) (bits : UInt64) : USize := ((k * 0x9E3779B97F4A7C15) >>> (64 - bits)).toUSize

@[inline] def keyAt (w : USize) (b : ByteArray) (j : USize) : UInt64 :=
  if w == 8 then rdu64 b (j <<< 3) else (rdu32 b (j <<< 2)).toUInt64

/-- Slot de `k` (achado ou vazio). Entrada da tabela = índice + 1 (0 = vazio). -/
def probe (tab vals : ByteArray) (w : USize) (k : UInt64) (mask h : USize) : Nat → USize
  | 0 => h
  | f + 1 =>
    let e := rdu32 tab (h <<< 2)
    if e == 0 || keyAt w vals (e - 1).toUSize == k then h
    else probe tab vals w k mask ((h + 1) &&& mask) f

structure DictOut where
  vals : ByteArray     -- valores distintos (PLAIN)
  n : Nat              -- quantos
  idx : ByteArray      -- u32 por valor não nulo, na ordem
  deriving Inhabited

/-- Dicionário das linhas válidas de `[r, b)`; `none` se passar de `limit` entradas. -/
def dictGo (w : USize) (src : ByteArray) (valid : Option ByteArray) (bits : UInt64) (mask limit : USize)
    (tab vals idx : ByteArray) (nd o r b : USize) : Nat → Option DictOut
  | 0 => none
  | f + 1 =>
    if r ≥ b then some { vals := vals.extract 0 (nd * w).toNat, n := nd.toNat, idx } else
    let ok := match valid with | none => true | some bm => bitU bm r
    if !ok then dictGo w src valid bits mask limit tab vals idx nd o (r + 1) b f else
    let k := keyAt w src r
    let h := probe tab vals w k mask (hashU k bits) (mask.toNat + 1)
    let e := rdu32 tab (h <<< 2)
    if e != 0 then
      dictGo w src valid bits mask limit tab vals (wru32 idx (o <<< 2) (e - 1)) nd (o + 1) (r + 1) b f
    else if nd ≥ limit then none
    else
      let tab := wru32 tab (h <<< 2) (nd + 1).toUInt32
      let vals := if w == 8 then wru64 vals (nd <<< 3) k else wru32 vals (nd <<< 2) k.toUInt32
      dictGo w src valid bits mask limit tab vals (wru32 idx (o <<< 2) nd.toUInt32) (nd + 1) (o + 1) (r + 1) b f

def dictFixed (w : Nat) (src : ByteArray) (valid : Option ByteArray) (a b cnt limit : Nat) : Option DictOut :=
  let bits := Nat.log2 (2 * limit + 1) + 1
  let size := 1 <<< bits
  dictGo w.toUSize src valid bits.toUInt64 (size - 1).toUSize limit.toUSize (ByteArray.replicate (4 * size) 0)
    (ByteArray.replicate (w * limit) 0) (ByteArray.replicate (4 * cnt) 0) 0 0 a.toUSize b.toUSize (b - a + 1)

/-! ## Strings -/

@[inline] def sOff (offs : ByteArray) (r : USize) : USize := (rdu32 offs (r <<< 2)).toUSize

/-- Hash de `d[s, e)` (palavras de 8 bytes; a última parcial é mascarada). -/
def hashBytes (d : ByteArray) (s e : USize) (h : UInt64) : Nat → UInt64
  | 0 => h
  | f + 1 =>
    if s + 8 ≤ e then hashBytes d (s + 8) e (((h ^^^ rdu64 d s) * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (h >>> (29 : UInt64))) f
    else if s < e then
      let m : UInt64 := ((1 : UInt64) <<< (8 * (e - s)).toUInt64) - 1
      ((h ^^^ (rdu64 d s &&& m)) * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (h >>> (29 : UInt64))
    else h

/-- `a[i, i+n) == b[j, j+n)`. -/
def eqBytes (a b : ByteArray) (i j n : USize) : Nat → Bool
  | 0 => true
  | f + 1 =>
    if n ≥ 8 then rdu64 a i == rdu64 b j && eqBytes a b (i + 8) (j + 8) (n - 8) f
    else if n > 0 then gbu a i == gbu b j && eqBytes a b (i + 1) (j + 1) (n - 1) f
    else true

/-- Compara `a[i, i+n)` com `b[j, j+m)` (lexicográfica, bytes sem sinal): `true` se `<`. -/
def ltBytes (a b : ByteArray) (i j n m : USize) : Nat → Bool
  | 0 => n < m
  | f + 1 =>
    if n == 0 then m > 0
    else if m == 0 then false
    else
      let x := gbu a i
      let y := gbu b j
      if x < y then true else if x > y then false else ltBytes a b (i + 1) (j + 1) (n - 1) (m - 1) f

def sprobe (tab doffs ddata : ByteArray) (src : ByteArray) (s len : USize) (mask h : USize) : Nat → USize
  | 0 => h
  | f + 1 =>
    let e := rdu32 tab (h <<< 2)
    if e == 0 then h else
    let j := (e - 1).toUSize
    let ds := sOff doffs j
    let dl := sOff doffs (j + 1) - ds
    if dl == len && eqBytes ddata src ds s len (len.toNat + 1) then h
    else sprobe tab doffs ddata src s len mask ((h + 1) &&& mask) f

structure SDictOut where
  offs : ByteArray     -- u32, n+1
  data : ByteArray
  n : Nat
  idx : ByteArray

def sdictGo (offs data : ByteArray) (valid : Option ByteArray) (bits : UInt64) (mask limit maxBytes : USize)
    (tab doffs ddata idx : ByteArray) (nd dpos o r b : USize) : Nat → Option SDictOut
  | 0 => none
  | f + 1 =>
    if r ≥ b then some { offs := doffs.extract 0 ((nd + 1) * 4).toNat, data := ddata.extract 0 dpos.toNat, n := nd.toNat, idx } else
    let ok := match valid with | none => true | some bm => bitU bm r
    if !ok then sdictGo offs data valid bits mask limit maxBytes tab doffs ddata idx nd dpos o (r + 1) b f else
    let s := sOff offs r
    let len := sOff offs (r + 1) - s
    let h := probe' s len
    let e := rdu32 tab (h <<< 2)
    if e != 0 then
      sdictGo offs data valid bits mask limit maxBytes tab doffs ddata (wru32 idx (o <<< 2) (e - 1)) nd dpos (o + 1) (r + 1) b f
    else if nd ≥ limit || dpos + len > maxBytes then none
    else
      let tab := wru32 tab (h <<< 2) (nd + 1).toUInt32
      let ddata := data.copySlice s.toNat ddata dpos.toNat len.toNat false
      let doffs := wru32 doffs ((nd + 1) <<< 2) (dpos + len).toUInt32
      sdictGo offs data valid bits mask limit maxBytes tab doffs ddata (wru32 idx (o <<< 2) nd.toUInt32)
        (nd + 1) (dpos + len) (o + 1) (r + 1) b f
where
  probe' (s len : USize) : USize :=
    let hv := hashBytes data s (s + len) (len.toUInt64 * 0x100000001B3) (len.toNat / 8 + 2)
    sprobe tab doffs ddata data s len mask (hashU hv bits) (mask.toNat + 1)

def dictStr (offs data : ByteArray) (valid : Option ByteArray) (a b cnt limit maxBytes : Nat) : Option SDictOut :=
  let bits := Nat.log2 (2 * limit + 1) + 1
  let size := 1 <<< bits
  sdictGo offs data valid bits.toUInt64 (size - 1).toUSize limit.toUSize maxBytes.toUSize
    (ByteArray.replicate (4 * size) 0) (ByteArray.replicate (4 * (limit + 1)) 0) (ByteArray.replicate maxBytes 0)
    (ByteArray.replicate (4 * cnt) 0) 0 0 0 a.toUSize b.toUSize (b - a + 1)

/-- PLAIN de strings: `len u32 ‖ bytes` das linhas válidas de `[a, b)`. -/
def plainStr (offs data : ByteArray) (valid : Option ByteArray) (a b cnt : Nat) : ByteArray :=
  let total := (sOff offs b.toUSize - sOff offs a.toUSize).toNat   -- cota superior (inclui nulos)
  go (ByteArray.replicate (4 * cnt + total) 0) a.toUSize b.toUSize 0 (b - a + 1)
where
  go (out : ByteArray) (r b o : USize) : Nat → ByteArray
    | 0 => out.extract 0 o.toNat
    | f + 1 =>
      if r ≥ b then out.extract 0 o.toNat else
      let ok := match valid with | none => true | some bm => bitU bm r
      if !ok then go out (r + 1) b o f else
      let s := sOff offs r
      let len := sOff offs (r + 1) - s
      let out := wru32 out o len.toUInt32
      go (data.copySlice s.toNat out (o + 4).toNat len.toNat false) (r + 1) b (o + 4 + len) f

/-- PLAIN de um dicionário de strings (offsets + bytes). -/
def plainDictStr (offs data : ByteArray) (n : Nat) : ByteArray :=
  go (ByteArray.replicate (4 * n + data.size) 0) 0 n.toUSize 0 (n + 1)
where
  go (out : ByteArray) (j n o : USize) : Nat → ByteArray
    | 0 => out
    | f + 1 =>
      if j ≥ n then out else
      let s := sOff offs j
      let len := sOff offs (j + 1) - s
      go (data.copySlice s.toNat (wru32 out o len.toUInt32) (o + 4).toNat len.toNat false) (j + 1) n (o + 4 + len) f

/-! ## Estatísticas -/

/-- Tipo numérico para min/max: 0 int32, 1 int64, 2 float32, 3 float64, 4 uint32, 5 uint64. -/
def statsFixed (kind : Nat) (vals : ByteArray) (cnt : Nat) : Option (ByteArray × ByteArray) :=
  let w := if kind == 0 || kind == 2 || kind == 4 then 4 else 8
  let enc (v : UInt64) : ByteArray := if w == 8 then wr64 (ByteArray.replicate 8 0) 0 v else wr32 (ByteArray.replicate 4 0) 0 v.toUInt32
  let n := cnt.toUSize
  match kind with
  | 0 =>
    if cnt == 0 then none else
    let x := (rdu32 vals 0).toInt32
    let (lo, hi) := go32 0 n x x (cnt + 1)
    some (enc lo.toUInt32.toUInt64, enc hi.toUInt32.toUInt64)
  | 1 =>
    if cnt == 0 then none else
    let x := (rdu64 vals 0).toInt64
    let (lo, hi) := go64 0 n x x (cnt + 1)
    some (enc lo.toUInt64, enc hi.toUInt64)
  | 4 =>
    if cnt == 0 then none else
    let x := rdu32 vals 0
    let (lo, hi) := goU32 0 n x x (cnt + 1)
    some (enc lo.toUInt64, enc hi.toUInt64)
  | 5 =>
    if cnt == 0 then none else
    let x := rdu64 vals 0
    let (lo, hi) := goU64 0 n x x (cnt + 1)
    some (enc lo, enc hi)
  | k =>
    let r := if k == 3 then goD 0 n false 0 0 (cnt + 1) else goS 0 n false 0 0 (cnt + 1)
    match r with
    | none => none
    | some (lo, hi) =>
      -- zeros: min = -0.0, max = +0.0 (recomendação da especificação)
      let lo := if lo == 0 then -0.0 else lo
      let hi := if hi == 0 then 0.0 else hi
      if w == 8 then some (enc lo.toBits, enc hi.toBits)
      else some (enc lo.toFloat32.toBits.toUInt64, enc hi.toFloat32.toBits.toUInt64)
where
  go32 (j n : USize) (lo hi : Int32) : Nat → Int32 × Int32
    | 0 => (lo, hi)
    | f + 1 =>
      if j ≥ n then (lo, hi) else
      let v := (rdu32 vals (j <<< 2)).toInt32
      go32 (j + 1) n (if v < lo then v else lo) (if v > hi then v else hi) f
  go64 (j n : USize) (lo hi : Int64) : Nat → Int64 × Int64
    | 0 => (lo, hi)
    | f + 1 =>
      if j ≥ n then (lo, hi) else
      let v := (rdu64 vals (j <<< 3)).toInt64
      go64 (j + 1) n (if v < lo then v else lo) (if v > hi then v else hi) f
  goU32 (j n : USize) (lo hi : UInt32) : Nat → UInt32 × UInt32
    | 0 => (lo, hi)
    | f + 1 =>
      if j ≥ n then (lo, hi) else
      let v := rdu32 vals (j <<< 2)
      goU32 (j + 1) n (if v < lo then v else lo) (if v > hi then v else hi) f
  goU64 (j n : USize) (lo hi : UInt64) : Nat → UInt64 × UInt64
    | 0 => (lo, hi)
    | f + 1 =>
      if j ≥ n then (lo, hi) else
      let v := rdu64 vals (j <<< 3)
      goU64 (j + 1) n (if v < lo then v else lo) (if v > hi then v else hi) f
  goD (j n : USize) (seen : Bool) (lo hi : Float) : Nat → Option (Float × Float)
    | 0 => if seen then some (lo, hi) else none
    | f + 1 =>
      if j ≥ n then (if seen then some (lo, hi) else none) else
      let v := Float.ofBits (rdu64 vals (j <<< 3))
      if v.isNaN then goD (j + 1) n seen lo hi f
      else if !seen then goD (j + 1) n true v v f
      else goD (j + 1) n true (if v < lo then v else lo) (if v > hi then v else hi) f
  goS (j n : USize) (seen : Bool) (lo hi : Float32) : Nat → Option (Float × Float)
    | 0 => if seen then some (lo.toFloat, hi.toFloat) else none
    | f + 1 =>
      if j ≥ n then (if seen then some (lo.toFloat, hi.toFloat) else none) else
      let v := Float32.ofBits (rdu32 vals (j <<< 2))
      if v.isNaN then goS (j + 1) n seen lo hi f
      else if !seen then goS (j + 1) n true v v f
      else goS (j + 1) n true (if v < lo then v else lo) (if v > hi then v else hi) f

/-- Min/max de strings dadas por offsets (índices `[0, n)`). -/
def statsStr (offs data : ByteArray) (n : Nat) : Option (ByteArray × ByteArray) :=
  if n == 0 then none else
  let (lo, hi) := go 1 n.toUSize 0 0 n
  let sl (j : USize) := data.extract (sOff offs j).toNat (sOff offs (j + 1)).toNat
  some (sl lo, sl hi)
where
  lt (i j : USize) : Bool :=
    let si := sOff offs i
    let sj := sOff offs j
    let ni := sOff offs (i + 1) - si
    let nj := sOff offs (j + 1) - sj
    ltBytes data data si sj ni nj (ni.toNat + 1)
  go (j n lo hi : USize) : Nat → USize × USize
    | 0 => (lo, hi)
    | f + 1 =>
      if j ≥ n then (lo, hi) else
      go (j + 1) n (if lt j lo then j else lo) (if lt hi j then j else hi) f

/-- Offsets (u32) de valores PLAIN `len ‖ bytes` já compactados — para estatísticas sem dicionário. -/
def plainOffsets (plain : ByteArray) (cnt : Nat) : ByteArray × ByteArray :=
  go (ByteArray.replicate (4 * (cnt + 1)) 0) (ByteArray.replicate (plain.size - 4 * cnt) 0) 0 0 0 (cnt + 1)
where
  go (offs data : ByteArray) (j p d : USize) : Nat → ByteArray × ByteArray
    | 0 => (offs, data)
    | f + 1 =>
      if j ≥ cnt.toUSize then (offs, data) else
      let len := (rdu32 plain p).toUSize
      let data := plain.copySlice (p + 4).toNat data d.toNat len.toNat false
      go (wru32 offs ((j + 1) <<< 2) (d + len).toUInt32) data (j + 1) (p + 4 + len) (d + len) f

end Tabulean.IO.E
