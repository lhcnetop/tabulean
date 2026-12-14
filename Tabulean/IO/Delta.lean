import Tabulean.IO.Kernels

/-! # Encodings DELTA do Parquet

`deltaInts` lê `DELTA_BINARY_PACKED` e devolve os valores como numa página PLAIN, um depois do outro: o resto do leitor
não muda. Os dois encodings de texto guardam os tamanhos desse jeito. O formato guarda o primeiro valor e as diferenças, em blocos; cada bloco tem a menor diferença e alguns
miniblocos, e cada minibloco guarda o que passa dela em `bw` bits por valor.

As contas são módulo 2⁶⁴, e em colunas de 32 bits só a metade de baixo é gravada: é o que o formato pede quando a
diferença não cabe no tipo. Os laços seguem o estilo de `Kernels`. -/

namespace Tabulean.IO.K

/-- ULEB128 de até 64 bits em `b[p, stop)`: valor e posição seguinte. -/
def varint (b : ByteArray) (stop : Nat) (p : Nat) (acc sh : UInt64) : Nat → Except String (UInt64 × Nat)
  | 0 => .error "DELTA: inteiro com mais de 10 bytes"
  | f + 1 =>
    if p < stop then
      let x := gb b p
      let acc := acc ||| ((x &&& 0x7f).toUInt64 <<< sh)
      if x &&& 0x80 == 0 then .ok (acc, p + 1) else varint b stop (p + 1) acc (sh + 7) f
    else .error "DELTA: página truncada no cabeçalho"

@[inline] def unzigzag (x : UInt64) : UInt64 := (x >>> 1) ^^^ (0 - (x &&& 1))

/-- `n` valores de `bw ≤ 56` bits a partir do bit `bit`: soma cada um, mais `mn`, a `acc` e grava a soma. -/
@[specialize] def deltaRun (b : ByteArray) (bw mask mn : UInt64) (w : USize) (out : ByteArray) (bit : UInt64) (o : USize) (acc : UInt64) :
    Nat → ByteArray × UInt64
  | 0 => (out, acc)
  | f + 1 =>
    let acc := acc + mn + ((rdu64 b (bit >>> 3).toUSize >>> (bit &&& 7)) &&& mask)
    deltaRun b bw mask mn w (putVal out w o acc) (bit + bw) (o + w) acc f

/-- Como `deltaRun`, para `bw` até 64: o valor pode ocupar nove bytes. -/
def deltaWide (b : ByteArray) (bw mask mn : UInt64) (w : USize) (out : ByteArray) (bit : UInt64) (o : USize) (acc : UInt64) :
    Nat → ByteArray × UInt64
  | 0 => (out, acc)
  | f + 1 =>
    let q := (bit >>> 3).toUSize
    let s := bit &&& 7
    let x := (rdu64 b q >>> s) ||| (((gbu b (q + 8)).toUInt64 <<< 1) <<< (63 - s))
    let acc := acc + mn + (x &&& mask)
    deltaWide b bw mask mn w (putVal out w o acc) (bit + bw) (o + w) acc f

/-- Minibloco com todas as diferenças iguais a `mn`. -/
def deltaConst (mn : UInt64) (w : USize) (out : ByteArray) (o : USize) (acc : UInt64) : Nat → ByteArray × UInt64
  | 0 => (out, acc)
  | f + 1 => let acc := acc + mn; deltaConst mn w (putVal out w o acc) (o + w) acc f

structure DeltaSt where
  out : ByteArray
  acc : UInt64
  /-- Valores já gravados. -/
  k : Nat
  /-- Próximo byte da página. -/
  p : Nat

/-- Os miniblocos de um bloco, com as larguras em `b[ws, …)`. Para quando chega a `n` valores. Cada minibloco tem `vpm` valores;
no último, o que sobra é enchimento, e alguns escritores não o gravam. -/
def deltaMinis (b : ByteArray) (stop vpm n w : Nat) (mn : UInt64) (ws : Nat) : Nat → DeltaSt → Except String DeltaSt
  | 0, s => .ok s
  | m + 1, ⟨out, acc, k, p⟩ =>
    if k < n then
      let bw := (gb b ws).toNat
      let c := min vpm (n - k)
      if bw > 8 * w then .error s!"DELTA: largura {bw} num tipo de {8 * w} bits"
      else if p + (c * bw + 7) / 8 > stop then .error "DELTA: página truncada"
      else
        let bwu := bw.toUInt64
        let mask := if bw == 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< bwu) - 1
        let bit := (8 * p).toUInt64
        let o := (k * w).toUSize
        let (out, acc) :=
          if bw == 0 then deltaConst mn w.toUSize out o acc c
          else if bw ≤ 56 then
            if w == 8 then deltaRun b bwu mask mn 8 out bit o acc c else deltaRun b bwu mask mn 4 out bit o acc c
          else deltaWide b bwu mask mn w.toUSize out bit o acc c
        deltaMinis b stop vpm n w mn (ws + 1) m ⟨out, acc, k + c, min stop (p + vpm * bw / 8)⟩
    else .ok ⟨out, acc, k, p⟩

/-- Os blocos. Cada um grava ao menos um valor, e por isso `n` voltas bastam. -/
def deltaBlocks (b : ByteArray) (stop vpm mpb n w : Nat) : Nat → DeltaSt → Except String DeltaSt
  | 0, s => .ok s
  | f + 1, s =>
    if s.k < n then do
      let (md, q) ← varint b stop s.p 0 0 10
      if q + mpb > stop then throw "DELTA: página truncada nas larguras"
      deltaBlocks b stop vpm mpb n w f (← deltaMinis b stop vpm n w (unzigzag md) q mpb { s with p := q + mpb })
    else .ok s

/-- `n` inteiros de `w` bytes (4 ou 8) em `DELTA_BINARY_PACKED` a partir do byte `p`: os valores como em PLAIN e onde o
trecho termina. O total do cabeçalho tem de ser `n`, e é o `n` de quem chama que define a memória reservada. -/
def deltaInts (b : ByteArray) (p stop n w : Nat) : Except String (ByteArray × Nat) := do
  if stop > b.size ∨ b.size ≥ 2 ^ 60 ∨ b.size ≥ USize.size ∨ n ≥ 2 ^ 31 then throw "DELTA: página grande demais"
  let (block, p) ← varint b stop p 0 0 10
  let (mpb, p) ← varint b stop p 0 0 10
  let (total, p) ← varint b stop p 0 0 10
  let (first, p) ← varint b stop p 0 0 10
  let block := block.toNat
  let mpb := mpb.toNat
  if block == 0 || mpb == 0 || block ≥ 2 ^ 31 || block % 128 != 0 || block % mpb != 0 || block / mpb % 32 != 0 then
    throw s!"DELTA: blocos de {block} valores em {mpb} miniblocos"
  if total.toNat != n then throw s!"DELTA: a página tem {total} valores, e eram esperados {n}"
  if n == 0 then return (.empty, p)
  let acc := unzigzag first
  let s ← deltaBlocks b stop (block / mpb) mpb n w n ⟨putVal (ByteArray.replicate (n * w) 0) w.toUSize 0 acc, acc, 1, p⟩
  return (s.out, s.p)

/-! ## Texto

`DELTA_LENGTH_BYTE_ARRAY` guarda os tamanhos e, depois, os textos um atrás do outro. `DELTA_BYTE_ARRAY` guarda também quantos bytes
cada texto repete do começo do anterior. `deltaText` devolve nos dois casos os tamanhos e os textos juntos, e `lenOffs` soma os
tamanhos para dar os offsets. Os dados vêm do arquivo: `textRows` confere o resultado, e a prova de que a coluna é bem formada
usa só essa conferência (`textRows_ok`). -/

/-- Soma `n` tamanhos. -/
def deltaTotal (lens : ByteArray) (i : USize) (tot : UInt64) : Nat → Except String UInt64
  | 0 => .ok tot
  | f + 1 =>
    let a := (rdu32 lens (i <<< 2)).toUInt64
    if a ≥ 0x80000000 then .error "DELTA: tamanho de texto negativo"
    else deltaTotal lens (i + 1) (tot + a) f

/-- Confere os prefixos de `n` textos (nenhum passa do tamanho do texto anterior, `last`) e soma os tamanhos: o total e o que vem da página. -/
def deltaSizes (pre suf : ByteArray) (i : USize) (last tot fresh : UInt64) : Nat → Except String (UInt64 × UInt64)
  | 0 => .ok (tot, fresh)
  | f + 1 =>
    let a := (rdu32 pre (i <<< 2)).toUInt64
    let b := (rdu32 suf (i <<< 2)).toUInt64
    if a > last then .error "DELTA: prefixo maior que o texto anterior"
    else if b ≥ 0x80000000 then .error "DELTA: tamanho de texto negativo"
    else deltaSizes pre suf (i + 1) (a + b) (tot + a + b) (fresh + b) f

/-- Monta os textos e troca cada tamanho em `suf` pelo do texto inteiro. `p` anda nos bytes da página, `o` na saída, e `q` é onde
começa o texto anterior. -/
def deltaStrs (b pre suf : ByteArray) (i p o q : USize) (out : ByteArray) : Nat → ByteArray × ByteArray
  | 0 => (suf, out)
  | f + 1 =>
    let x := (rdu32 pre (i <<< 2)).toUSize
    let y := (rdu32 suf (i <<< 2)).toUSize
    -- `x` não passa do tamanho do texto anterior: os `x` bytes a partir de `q` já estão prontos
    let out := if x ≤ 8 && (o + 8).toNat ≤ out.size then wru64 out o (rdu64 out q) else if x == 0 then out else lzCopyU out o (o - q) x
    deltaStrs b pre (wru32 suf (i <<< 2) (x + y).toUInt32) (i + 1) (p + y) (o + x + y) o (copyBytes b p out (o + x) y) f

def deltaTooBig (tot : UInt64) : Except String Unit :=
  if tot ≥ 0x80000000 then .error "coluna utf8 com mais de 2 GiB (offsets int32)" else .ok ()

/-- `n` textos em `DELTA_BYTE_ARRAY` (com `prefixes`) ou `DELTA_LENGTH_BYTE_ARRAY`: os tamanhos, em 32 bits, e os textos. -/
def deltaText (prefixes : Bool) (b : ByteArray) (p stop n : Nat) : Except String (ByteArray × ByteArray) := do
  if n == 0 then return (.empty, .empty)  -- nem todo escritor grava o cabeçalho
  if prefixes then
    let (pre, p) ← deltaInts b p stop n 4
    let (suf, p) ← deltaInts b p stop n 4
    let (tot, fresh) ← deltaSizes pre suf 0 0 0 0 n
    deltaTooBig tot
    if p + fresh.toNat > stop then throw "DELTA: página de texto truncada"
    return deltaStrs b pre suf 0 p.toUSize 0 0 (ByteArray.replicate tot.toNat 0) n
  else
    let (lens, p) ← deltaInts b p stop n 4
    let tot ← deltaTotal lens 0 0 n
    deltaTooBig tot
    if p + tot.toNat > stop then throw "DELTA: página de texto truncada"
    return (lens, b.extract p (p + tot.toNat))

/-- Os offsets das linhas `[r, n)`: as válidas pegam o próximo tamanho, as nulas ficam vazias. -/
def lenOffs (lens valid : ByteArray) (dense : Bool) (r k : USize) (o : UInt32) (offs : ByteArray) : Nat → ByteArray
  | 0 => offs
  | f + 1 =>
    if dense || bitAtU valid r then
      let o := o + rdu32 lens (k <<< 2)
      lenOffs lens valid dense (r + 1) (k + 1) o (wru32 offs ((r + 1) <<< 2) o) f
    else lenOffs lens valid dense (r + 1) k o (wru32 offs ((r + 1) <<< 2) o) f

/-- Os offsets crescem de `prev` até `tot`, e nenhum cai no meio de um caractere UTF-8. -/
def textRows (offs data : ByteArray) (tot : UInt32) (i : USize) (prev : UInt32) : Nat → Bool
  | 0 => prev == tot
  | f + 1 =>
    let z := rdu32 offs (i <<< 2)
    (prev == tot || gbu data prev.toUSize &&& 0xC0 != 0x80) && prev ≤ z && textRows offs data tot (i + 1) z f

end Tabulean.IO.K
