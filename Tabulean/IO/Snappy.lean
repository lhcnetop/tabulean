import Tabulean.IO.Bytes

/-! Snappy (formato de bloco, sem framing), Lean puro e total.

Saída pré-alocada (tamanho declarado no preâmbulo) e escrita por cursor; o buffer é
exclusivo, então `copySlice`/escritas acontecem in-place. -/

namespace Tabulean.IO.Snappy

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

/-- Um passo do descompressor: lê um elemento em `p`, escreve a partir de `o` e continua com `k`. -/
@[inline] def step (src : ByteArray) (stop osz : USize) (k : USize → USize → ByteArray → Except String ByteArray)
    (p o : USize) (out : ByteArray) : Except String ByteArray :=
  if p ≥ stop then (if o == osz then .ok out else .error "snappy: saída incompleta") else
  let tag := gbu src p
  let kind := tag &&& 3
  if kind == 0 then
    let l := (tag >>> 2).toUSize
    let (len, q) := if l < 60 then (l + 1, p + 1)
      else
        -- a máscara é em 32 bits: com `nb = 4`, `1 <<< 32` em `USize` de 32 bits zeraria o tamanho
        let nb := l - 59; let v := rdu32 src (p + 1)
        ((if nb == 4 then v else v &&& ((1 <<< (8 * nb.toUInt32)) - 1)).toUSize + 1, p + 1 + nb)
    if q > stop || len > stop - q || len > osz - o then .error "snappy: literal além do fim" else
    k (q + len) (o + len) (lit src q out o len osz)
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
    k q (o + len) out

def loop (src : ByteArray) (stop osz : USize) : Nat → USize → USize → ByteArray → Except String ByteArray
  | 0, _, _, _ => .error "snappy: combustível esgotado"
  | fuel + 1, p, o, out => step src stop osz (fun p o out => loop src stop osz fuel p o out) p o out

/-- O mesmo que `loop` (`loopF_eq`), com um caminho que trata de uma vez um literal curto e a cópia que vem depois, o
caso comum em colunas de números. Se não há literal, ele vale zero bytes, e a cópia cobre as duas palavras escritas em
`o`. As máscaras `m` e `m1` (tudo um ou zero) evitam desvios que o processador não consegue prever. -/
def loopF (src : ByteArray) (stop osz : USize) : Nat → USize → USize → ByteArray → Except String ByteArray
  | 0, _, _, _ => .error "snappy: combustível esgotado"
  | fuel + 1, p, o, out =>
    let t := (gbu src p).toUSize
    let m := (((t &&& 3) + 3) >>> 2) - 1                        -- `t` é literal?
    let ln := ((t >>> 2) + 1) &&& m
    let p1 := p + (((t >>> 2) + 2) &&& m)
    let c := (gbu src p1).toUSize
    let kd := c &&& 3
    let m1 := kd - 2                                            -- cópia com deslocamento de 11 bits?
    let a1 : USize := 63 ^^^ (m1 &&& 56)
    let len : USize := ((c >>> 2) &&& a1) + 1 + (m1 &&& 3)
    let a2 : USize := 255 ^^^ (m1 &&& 255)
    let hi : USize := ((gbu src (p1 + 2)).toUSize &&& a2) ||| ((c >>> 5) &&& m1)
    let off : USize := (hi <<< 8) ||| (gbu src (p1 + 1)).toUSize
    let o1 := o + ln
    if p < stop && stop - p ≥ 24 && o < osz && osz - o ≥ 48 && ln ≤ 16 && kd - 1 < 2 && len ≤ 16 && off ≥ 8 && off ≤ o1 then
      let out := wru64 (wru64 out o (rdu64 src (p + 1))) (o + 8) (rdu64 src (p + 9))
      let out := wru64 out o1 (rdu64 out (o1 - off))
      let out := wru64 out (o1 + 8) (rdu64 out (o1 + 8 - off))
      loopF src stop osz fuel (p1 + 1 + kd) (o1 + len) out
    else step src stop osz (fun p o out => loopF src stop osz fuel p o out) p o out

/-- `loopF`, se os tamanhos cabem com folga em `USize`; sempre cabem num arquivo de verdade. Dá o mesmo que `loop`
(`run_eq`). -/
def run (src : ByteArray) (stop n p : Nat) : Except String ByteArray :=
  if src.size + 64 < USize.size ∧ n + 64 < USize.size then
    loopF src stop.toUSize n.toUSize (stop - p + 1) p.toUSize 0 (ByteArray.replicate n 0)
  else loop src stop.toUSize n.toUSize (stop - p + 1) p.toUSize 0 (ByteArray.replicate n 0)

/-- Descomprime `src[start, stop)`; `expected` (se dado) deve bater com o preâmbulo. -/
def decompress (src : ByteArray) (start stop : Nat) (expected : Option Nat := none) : Except String ByteArray := do
  let stop := min stop src.size
  let (n, p) := uleb src start
  if let some e := expected then
    if e != n then throw s!"snappy: tamanho declarado {n} ≠ esperado {e}"
  if n > 8 * (stop - start) * 32 + 64 then throw "snappy: tamanho declarado implausível"
  run src stop n p

/-! ## Compressor (guloso, tabela de hash de 2^14 posições, offsets < 64 KiB)

Tudo em `USize`, sem tuplas: cada `emit*` devolve só o buffer e a nova posição é calculada
à parte (`litLen`, `copyLen`). O buffer de saída é pré-alocado com a cota máxima do snappy
(`32 + n + n/6`), então as escritas nunca caem fora. -/

/-- Bytes ocupados por um literal de `n` bytes (cabeçalho + dados). -/
@[inline] def litLen (n : USize) : USize :=
  if n == 0 then 0 else if n ≤ 60 then n + 1 else if n ≤ 256 then n + 2 else if n ≤ 65536 then n + 3 else n + 5

@[inline] def emitLit (src : ByteArray) (a n : USize) (out : ByteArray) (o : USize) : ByteArray :=
  if n == 0 then out else
  let m := n - 1
  let (out, h) :=
    if n ≤ 60 then (wru8 out o (m <<< 2).toUInt8, (1 : USize))
    else if n ≤ 256 then (wru8 (wru8 out o 240) (o + 1) m.toUInt8, 2)
    else if n ≤ 65536 then (wru8 (wru8 (wru8 out o 244) (o + 1) m.toUInt8) (o + 2) (m >>> 8).toUInt8, 3)
    else (wru32 (wru8 out o 252) (o + 1) m.toUInt32, 5)
  if n ≤ 16 && o + h + 16 ≤ out.usize then
    wru64 (wru64 out (o + h) (rdu64 src a)) (o + h + 8) (rdu64 src (a + 8))
  else src.copySlice a.toNat out (o + h).toNat n.toNat false

/-- Bytes ocupados pelas cópias (kind 2, até 64 bytes cada). -/
@[inline] def copyLen (len : USize) : USize := 3 * ((len + 63) / 64)

def emitCopy (out : ByteArray) (o off len : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if len == 0 then out else
    let l := if len < 64 then len else 64
    let out := wru8 out o (((l - 1) <<< 2) ||| 2).toUInt8
    let out := wru8 (wru8 out (o + 1) off.toUInt8) (o + 2) (off >>> 8).toUInt8
    emitCopy out (o + 3) off (len - l) f

/-- Índice do primeiro byte não nulo de `x ≠ 0` (little-endian). -/
@[inline] def firstByte (x : UInt64) : USize :=
  let (x, t) := if x &&& 0xffffffff == 0 then (x >>> 32, (4 : USize)) else (x, 0)
  let (x, t) := if x &&& 0xffff == 0 then (x >>> 16, t + 2) else (x, t)
  if x &&& 0xff == 0 then t + 1 else t

/-- Comprimento do casamento entre `c` e `i` (`c < i`), a partir de `k`, até `n`. -/
def matchLen (src : ByteArray) (c i n k : USize) : Nat → USize
  | 0 => k
  | f + 1 =>
    if i + k + 8 ≤ n then
      let x := rdu64 src (c + k) ^^^ rdu64 src (i + k)
      if x == 0 then matchLen src c i n (k + 8) f else k + firstByte x
    else if i + k < n && gbu src (c + k) == gbu src (i + k) then matchLen src c i n (k + 1) f
    else k

@[inline] def hash4 (v : UInt32) : USize := ((v * 0x1e35a7bd) >>> 18).toUSize

def compressLoop (src : ByteArray) (n : USize) (tab out : ByteArray) (o i litStart skip : USize) :
    Nat → ByteArray × USize
  | 0 => (emitLit src litStart (n - litStart) out o, o + litLen (n - litStart))
  | f + 1 =>
    if i + 4 > n then (emitLit src litStart (n - litStart) out o, o + litLen (n - litStart))
    else
      let v := rdu32 src i
      let h := hash4 v <<< 2
      let cand := (rdu32 tab h).toUSize
      let tab := wru32 tab h (i + 1).toUInt32
      if cand != 0 && i + 1 - cand < 65536 && rdu32 src (cand - 1) == v then
        let c := cand - 1
        let len := matchLen src c i n 4 n.toNat
        let ln := i - litStart
        let out := emitLit src litStart ln out o
        let o := o + litLen ln
        let out := emitCopy out o (i - c) len (len.toNat / 64 + 2)
        let o := o + copyLen len
        -- registra também a posição anterior ao fim do casamento
        let j := i + len - 1
        let tab := if j + 4 ≤ n then wru32 tab (hash4 (rdu32 src j) <<< 2) (j + 1).toUInt32 else tab
        compressLoop src n tab out o (i + len) (i + len) 32 f
      else compressLoop src n tab out o (i + (skip >>> 5)) litStart (skip + 1) f

/-- Comprime `src` em um bloco snappy (formato bruto, sem framing). -/
def compress (src : ByteArray) : ByteArray :=
  let n := src.size
  let pre := Id.run do
    let mut o := ByteArray.empty
    let mut v := n
    for _ in [0:10] do
      if v < 128 then o := o.push v.toUInt8; break
      o := o.push ((v % 128) + 128).toUInt8; v := v / 128
    return o
  let out := pre ++ ByteArray.replicate (n + n / 6 + 64) 0
  let (out, o) := compressLoop src n.toUSize (ByteArray.replicate (4 <<< 14) 0) out pre.size.toUSize 0 0 32 (n + 1)
  out.extract 0 o.toNat

end Tabulean.IO.Snappy
