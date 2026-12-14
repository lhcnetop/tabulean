import Tabulean.IO.Zstd
import Tabulean.IO.Snappy

/-! Compressor Zstandard (RFC 8878) em Lean puro.

Um frame por página, com o tamanho do conteúdo no cabeçalho e blocos de até 128 KiB. Em cada bloco:

1. `matchLoop` procura repetições com duas tabelas de hash (8 e 5 bytes) e as distâncias recentes, e separa os
   literais das sequências (literais, comprimento, distância);
2. os literais vão em Huffman, em 1 ou 4 fluxos (`literalsW`), e as sequências em FSE, com tabelas do próprio bloco
   ou as predefinidas (`sequencesW`);
3. se o bloco comprimido não fica menor, vai sem compressão.

A segurança dos dados não depende deste arquivo: quem grava descomprime a página e compara. -/

namespace Tabulean.IO.Zstd.Enc

/-- Bloco máximo do formato. -/
def blockMax : Nat := 131072

/-! ## Contas -/

/-- Posição do bit mais alto de `x` (0 para `x = 0`). -/
@[inline] def hb32 (x : UInt32) : UInt32 :=
  let (x, r) := if x ≥ 0x10000 then (x >>> 16, (16 : UInt32)) else (x, 0)
  let (x, r) := if x ≥ 0x100 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x ≥ 0x10 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x ≥ 4 then (x >>> 2, r + 2) else (x, r)
  if x ≥ 2 then r + 1 else r

/-- Código de cada valor pequeno: o último cuja base não passa dele. -/
def codeTab (base : Array Nat) (sub n : Nat) : ByteArray := Id.run do
  let mut t := ByteArray.replicate n 0
  for v in [0:n] do
    let mut c := 0
    for k in [0:base.size] do
      if base[k]! ≤ v + sub then c := k
    t := wr8 t v c.toUInt8
  return t

def llTab : ByteArray := codeTab llBase 0 64
def mlTab : ByteArray := codeTab mlBase 3 128

@[inline] def llCode (tab : ByteArray) (ll : UInt32) : UInt32 :=
  if ll < 64 then (gbu tab ll.toUSize).toUInt32 else hb32 ll + 19

/-- `m` é o comprimento menos 3. -/
@[inline] def mlCode (tab : ByteArray) (m : UInt32) : UInt32 :=
  if m < 128 then (gbu tab m.toUSize).toUInt32 else hb32 m + 36

/-- Base e bits extras de cada código, juntos: `base | bits << 32`. -/
def packTab (base bits : Array Nat) : ByteArray := Id.run do
  let mut t := ByteArray.replicate (8 * base.size) 0
  for k in [0:base.size] do
    t := wr64 t (8 * k) (base[k]!.toUInt64 ||| (bits[k]!.toUInt64 <<< 32))
  return t

def llPack : ByteArray := packTab llBase llBits
def mlPack : ByteArray := packTab mlBase mlBits

/-- Os `n` bytes baixos de `v` em `out[o..]`. -/
def putN (out : ByteArray) (o v n : Nat) : ByteArray := Id.run do
  let mut out := out
  for k in [0:n] do out := wr8 out (o + k) (v >>> (8 * k)).toUInt8
  return out

/-! ## Casamentos -/

/-- O que fica de um bloco para o outro, e os buffers reaproveitados. -/
structure St where
  /-- hash de 8 bytes ↦ posição + 1 -/
  tl : ByteArray
  /-- hash de 5 bytes ↦ posição + 1 -/
  ts : ByteArray
  /-- 16 bytes por sequência: literais, comprimento, distância codificada e códigos -/
  seq : ByteArray
  lit : ByteArray
  r1 : USize := 1
  r2 : USize := 4
  r3 : USize := 8
  ns : USize := 0
  nl : USize := 0

@[inline] def hashL (v sh : UInt64) : USize := (((v * 0xcf1bbcdcb7a56463) >>> sh) <<< 2).toUSize
@[inline] def hashS (v sh : UInt64) : USize := ((((v <<< 24) * 889523592379) >>> sh) <<< 2).toUSize

/-- Copia `src[a, a+n)` para o fim dos literais (`lit[o..]`). -/
@[inline] def putLit (src : ByteArray) (a n : USize) (lit : ByteArray) (o : USize) : ByteArray :=
  if n == 0 then lit
  else if n ≤ 16 && o + 16 ≤ lit.usize then wru64 (wru64 lit o (rdu64 src a)) (o + 8) (rdu64 src (a + 8))
  else src.copySlice a.toNat lit o.toNat n.toNat false

/-- A distância `off` como o formato a guarda: 1 a 3 para as recentes, senão `off + 3`. -/
@[inline] def offVal (ll off r1 r2 r3 : USize) : USize :=
  if ll != 0 then if off == r1 then 1 else if off == r2 then 2 else if off == r3 then 3 else off + 3
  else if off == r2 then 1 else if off == r3 then 2 else if off + 1 == r1 then 3 else off + 3

@[inline] def putSeq (seq : ByteArray) (ns ll ml ofv : USize) : ByteArray :=
  let p := ns <<< 4
  wru64 (wru64 seq p (ll.toUInt64 ||| (ml.toUInt64 <<< 32))) (p + 8) ofv.toUInt64

/-- Quantos bytes antes de `i` e `c` também casam, sem passar de `anchor`. -/
def backLen (src : ByteArray) (anchor c i k : USize) : Nat → USize
  | 0 => k
  | f + 1 =>
    if k < c && k < i - anchor && gbu src (c - k - 1) == gbu src (i - k - 1) then backLen src anchor c i (k + 1) f
    else k

/-- Sequências do bloco que termina em `be`, a partir de `i`; `[anchor, i)` ainda não foi emitido. -/
def matchLoop (src : ByteArray) (be : USize) (shL shS : UInt64) :
    (tl ts seq lit : ByteArray) → (i anchor ns lp r1 r2 r3 : USize) → Nat → St
  | tl, ts, seq, lit, _, anchor, ns, lp, r1, r2, r3, 0 =>
    { tl, ts, seq, lit := putLit src anchor (be - anchor) lit lp, r1, r2, r3, ns, nl := lp + (be - anchor) }
  | tl, ts, seq, lit, i, anchor, ns, lp, r1, r2, r3, f + 1 =>
    if i + 9 > be then
      { tl, ts, seq, lit := putLit src anchor (be - anchor) lit lp, r1, r2, r3, ns, nl := lp + (be - anchor) }
    else
      let v := rdu64 src i
      let hl := hashL v shL
      let hs := hashS v shS
      let cl := (rdu32 tl hl).toUSize
      let cs := (rdu32 ts hs).toUSize
      let tl := wru32 tl hl (i + 1).toUInt32
      let ts := wru32 ts hs (i + 1).toUInt32
      -- logo depois de um casamento (sem literais), a segunda distância recente
      if i == anchor && i != 0 && r2 ≤ i && rdu32 src (i - r2) == v.toUInt32 then
        let len := Snappy.matchLen src (i - r2) i be 4 (be - i).toNat
        matchLoop src be shL shS tl ts (putSeq seq ns 0 len 1) lit (i + len) (i + len) (ns + 1) lp r2 r1 r3 f
      else if r1 ≤ i + 1 && rdu32 src (i + 1 - r1) == rdu32 src (i + 1) then
        let i := i + 1
        let len := Snappy.matchLen src (i - r1) i be 4 (be - i).toNat
        let ll := i - anchor
        matchLoop src be shL shS tl ts (putSeq seq ns ll len 1) (putLit src anchor ll lit lp) (i + len) (i + len)
          (ns + 1) (lp + ll) r1 r2 r3 f
      else
        let long := cl != 0 && rdu64 src (cl - 1) == v
        if long || (cs != 0 && rdu32 src (cs - 1) == v.toUInt32) then
          -- antes de aceitar um casamento curto, tenta um longo na posição seguinte
          let v1 := rdu64 src (i + 1)
          let h1 := hashL v1 shL
          let c1 := if long then 0 else (rdu32 tl h1).toUSize
          let next := c1 != 0 && rdu64 src (c1 - 1) == v1
          let tl := if next then wru32 tl h1 (i + 2).toUInt32 else tl
          let c := if long then cl - 1 else if next then c1 - 1 else cs - 1
          let i := if next then i + 1 else i
          let len := Snappy.matchLen src c i be 4 (be - i).toNat
          let b := backLen src anchor c i 0 (i - anchor).toNat
          let off := i - c
          let i := i - b
          let len := len + b
          let ll := i - anchor
          let seq := putSeq seq ns ll len (offVal ll off r1 r2 r3)
          let lit := putLit src anchor ll lit lp
          let same := off == r1 && ll != 0
          let swap := !same && off == r2
          let e := i + len
          -- registra posições de dentro do casamento
          let more := e + 8 ≤ be
          let a := if more then rdu64 src (i + 2) else 0
          let z := if more then rdu64 src (e - 2) else 0
          let tl := if more then wru32 (wru32 tl (hashL a shL) (i + 3).toUInt32) (hashL z shL) (e - 1).toUInt32 else tl
          let ts := if more then wru32 (wru32 ts (hashS a shS) (i + 3).toUInt32) (hashS z shS) (e - 1).toUInt32 else ts
          matchLoop src be shL shS tl ts seq lit e e (ns + 1) (lp + ll) off (if same then r2 else r1)
            (if same || swap then r3 else r2) f
        else matchLoop src be shL shS tl ts seq lit (i + 1 + ((i - anchor) >>> (8 : USize))) anchor ns lp r1 r2 r3 f

/-! ## Contagens e FSE -/

/-- Bits acrescentados a um buffer pequeno (cabeçalhos de tabela). -/
structure Bits where
  buf : ByteArray := .empty
  acc : UInt64 := 0
  nb : Nat := 0

def Bits.add (b : Bits) (v n : Nat) : Bits := Id.run do
  let mut b : Bits := { b with acc := b.acc ||| (v.toUInt64 <<< b.nb.toUInt64), nb := b.nb + n }
  for _ in [0:4] do
    if b.nb ≥ 8 then b := { buf := b.buf.push b.acc.toUInt8, acc := b.acc >>> 8, nb := b.nb - 8 }
  return b

def Bits.done (b : Bits) : ByteArray := if b.nb > 0 then b.buf.push b.acc.toUInt8 else b.buf

/-- Último símbolo que aparece. -/
def lastSym (cnt : Array Nat) : Nat := (List.range cnt.size).foldl (fun a s => if cnt[s]! > 0 then s else a) 0

/-- Contagens ajustadas para somar `2^al`, com ao menos 1 para todo símbolo que aparece. -/
def normalize (cnt : Array Nat) (total al : Nat) : Array Nat := Id.run do
  let size := 1 <<< al
  let mut norm := cnt.map fun c => if c == 0 then 0 else max 1 ((2 * c * size + total) / (2 * total))
  let mut sum := norm.foldl (· + ·) 0
  -- acerta a soma no maior símbolo, um pouco de cada vez se faltar espaço
  for _ in [0:size + cnt.size] do
    if sum == size then break
    let mut b := 0
    for k in [0:norm.size] do
      if norm[k]! > norm[b]! then b := k
    if sum < size then
      norm := norm.modify b (· + (size - sum)); sum := size
    else
      let d := min (sum - size) (max 1 (norm[b]! / 4))
      norm := norm.modify b (· - d); sum := sum - d
  return norm

/-- Descrição da distribuição (o que `readNCount` lê). -/
def writeNCount (norm : Array Nat) (al : Nat) : ByteArray := Id.run do
  let mut b := ({} : Bits).add (al - 5) 4
  let mut nb := al + 1
  let mut remaining := (1 <<< al) + 1
  let mut threshold := 1 <<< al
  let mut prev0 := false
  let mut s := 0
  for _ in [0:norm.size + 1] do
    if s ≥ norm.size || remaining ≤ 1 then break
    if prev0 then
      let mut z := 0
      for k in [s:norm.size] do
        if norm[k]! == 0 then z := z + 1 else break
      s := s + z
      for _ in [0:z / 3] do b := b.add 3 2
      b := b.add (z % 3) 2
    let c := norm[s]!
    let mx := 2 * threshold - 1 - remaining
    remaining := remaining - c
    let v := if c + 1 ≥ threshold then c + 1 + mx else c + 1
    b := b.add v (if v < mx then nb - 1 else nb)
    prev0 := c == 0
    s := s + 1
    for _ in [0:16] do
      if remaining < threshold && nb > 1 then nb := nb - 1; threshold := threshold >>> 1 else break
  return b.done

/-- Tabela para codificar: `tt` diz, por símbolo, quantos bits saem do estado e onde procurar o próximo em `st`. -/
structure FseEnc where
  tt : ByteArray
  st : ByteArray
  al : Nat

/-- `norm` soma `2^al`; `dec` é a tabela de decodificação da mesma distribuição. -/
def fseEncOf (norm : Array Nat) (al : Nat) (dec : ByteArray) : FseEnc := Id.run do
  let size := 1 <<< al
  let mut tt := ByteArray.replicate (8 * norm.size) 0
  let mut cum : Array Nat := #[]
  let mut acc := 0
  for s in [0:norm.size] do
    let c := norm[s]!
    cum := cum.push acc
    if c > 0 then
      let mb := if c == 1 then al else al - highBit (c - 1)
      let dnb : UInt32 := (mb <<< 16).toUInt32 - (c <<< mb).toUInt32
      let dfs : UInt32 := acc.toUInt32 - c.toUInt32
      tt := wr64 tt (8 * s) (dnb.toUInt64 ||| (dfs.toUInt64 <<< 32))
    acc := acc + c
  let mut st := ByteArray.replicate (4 * size) 0
  for u in [0:size] do
    let s := (rd32 dec (4 * u) &&& 0xff).toNat
    st := wr32 st (4 * cum[s]!) (size + u).toUInt32
    cum := cum.modify s (· + 1)
  return { tt, st, al }

def fseEnc (norm : Array Nat) (al : Nat) : FseEnc :=
  fseEncOf norm al (match buildFSE (norm.map Int.ofNat) al with | .ok t => t | .error _ => .empty)

/-- Um símbolo só: nenhum bit. -/
def rleEnc : FseEnc := { tt := ByteArray.replicate (8 * 64) 0, st := ByteArray.replicate 4 0, al := 0 }

/-- O estado que começa (na ordem de escrita) no símbolo `s`. -/
@[inline] def stIni (tt st : ByteArray) (s : UInt32) : UInt32 :=
  let e := rdu64 tt (s.toUSize <<< 3)
  let d := e.toUInt32
  let nb := (d + 0x8000) >>> 16
  let v := (nb <<< 16) - d
  rdu32 st (((v >>> nb) + (e >>> 32).toUInt32).toUSize <<< 2)

@[inline] def stBits (e : UInt64) (x : UInt32) : UInt32 := (x + e.toUInt32) >>> 16
@[inline] def stNext (e : UInt64) (st : ByteArray) (x nb : UInt32) : UInt32 :=
  rdu32 st (((x >>> nb) + (e >>> 32).toUInt32).toUSize <<< 2)
@[inline] def low (x nb : UInt32) : UInt64 := (x &&& ((1 <<< nb) - 1)).toUInt64

/-- Bits gastos por `cnt` com as probabilidades `norm / 2^al`. -/
def cost (cnt : Array Nat) (norm : Array Nat) (al : Nat) : Float := Id.run do
  let mut r : Float := 0
  for s in [0:cnt.size] do
    let c := cnt[s]!
    if c > 0 then
      let p := norm.getD s 0
      if p == 0 then return 1e30
      r := r + c.toFloat * (al.toFloat - Float.log2 p.toFloat)
  return r

/-! ## Huffman -/

/-- Comprimentos de código para `cnt` (ao menos dois símbolos), até `maxBits`, com a soma exata que o formato pede. -/
def hufLens (cnt : Array Nat) (maxBits : Nat) : Array Nat := Id.run do
  let syms := ((List.range cnt.size).toArray.filter fun s => cnt[s]! > 0).qsort fun a b =>
    cnt[a]! < cnt[b]! || (cnt[a]! == cnt[b]! && a < b)
  let n := syms.size
  -- árvore por duas filas: folhas em ordem e nós internos, que também nascem em ordem
  let mut w : Array Nat := syms.map (cnt[·]!)
  let mut par : Array Nat := Array.replicate (2 * n) 0
  let mut a := 0
  let mut b := n
  for k in [n:2 * n - 1] do
    let mut sum := 0
    for _ in [0:2] do
      let leaf := a < n && (b ≥ k || w[a]! ≤ w[b]!)
      let x := if leaf then a else b
      if leaf then a := a + 1 else b := b + 1
      sum := sum + w[x]!
      par := par.set! x k
    w := w.push sum
  let mut dep : Array Nat := Array.replicate (2 * n) 0
  let mut num : Array Nat := Array.replicate (maxBits + 2) 0
  for j in [1:2 * n - 1] do
    let x := 2 * n - 2 - j
    let d := dep[par[x]!]! + 1
    dep := dep.set! x d
    if x < n then num := num.modify (min d maxBits) (· + 1)
  -- acerta a soma depois do corte em `maxBits`
  let mut total := 0
  for l in [1:maxBits + 1] do total := total + (num[l]! <<< (maxBits - l))
  for _ in [0:total] do
    if total ≤ 1 <<< maxBits then break
    num := num.modify maxBits (· - 1)
    for j in [1:maxBits] do
      let l := maxBits - j
      if num[l]! > 0 then
        num := (num.modify l (· - 1)).modify (l + 1) (· + 2)
        break
    total := total - 1
  -- os mais raros ficam com os códigos mais longos
  let mut lens : Array Nat := Array.replicate cnt.size 0
  let mut i := 0
  for j in [0:maxBits] do
    let l := maxBits - j
    for _ in [0:num[l]!] do
      lens := lens.set! syms[i]! l
      i := i + 1
  return lens

/-- Pesos em FSE, dois estados alternados. `none` se não valer. -/
def weightsFse (ws : Array Nat) : Option ByteArray := Id.run do
  let n := ws.size
  let mut cnt : Array Nat := Array.replicate 13 0
  for w in ws do cnt := cnt.modify w (· + 1)
  if n < 4 || cnt.any (· ≥ n) then return none
  cnt := cnt.extract 0 (lastSym cnt + 1)
  let al := if n > 64 then 6 else 5
  let norm := normalize cnt n al
  let t := fseEnc norm al
  let mut b : Bits := {}
  let mut x1 : UInt32 := 0
  let mut x2 : UInt32 := 0
  for j in [0:n] do
    let k := n - 1 - j
    let s := ws[k]!.toUInt32
    let x := if k % 2 == 0 then x1 else x2
    let mut y := x
    if x == 0 then y := stIni t.tt t.st s
    else
      let e := rdu64 t.tt (s.toUSize <<< 3)
      let nb := stBits e x
      b := b.add (low x nb).toNat nb.toNat
      y := stNext e t.st x nb
    if k % 2 == 0 then x1 := y else x2 := y
  b := b.add (low x2 al.toUInt32).toNat al
  b := b.add (low x1 al.toUInt32).toNat al
  let z := writeNCount norm al ++ (b.add 1 1).done
  return if z.size < 128 then some z else none

/-- Descrição da árvore e tabela de códigos (`código | bits << 16` por símbolo). -/
def hufTab (cnt : Array Nat) : Option (ByteArray × ByteArray) := Id.run do
  let lens := hufLens cnt 11
  let mx := lens.foldl max 0
  let last := lastSym cnt
  let w := lens.map fun l => if l == 0 then 0 else mx + 1 - l
  -- códigos: por peso crescente e, no mesmo peso, por símbolo
  let mut num : Array Nat := Array.replicate 13 0
  for x in w do num := num.modify x (· + 1)
  let mut pos : Array Nat := Array.replicate 13 0
  let mut p := 0
  for x in [1:mx + 1] do
    pos := pos.set! x p
    p := p + (num[x]! <<< (x - 1))
  let mut ct := ByteArray.replicate 1024 0
  for s in [0:w.size] do
    let x := w[s]!
    if x > 0 then
      ct := wr32 ct (4 * s) ((pos[x]! >>> (x - 1)) ||| ((mx + 1 - x) <<< 16)).toUInt32
      pos := pos.modify x (· + (1 <<< (x - 1)))
  let ws := w.extract 0 last
  let mut direct : Option ByteArray := none
  if last ≤ 128 then
    let mut d := ByteArray.empty.push (127 + last).toUInt8
    for k in [0:(last + 1) / 2] do
      d := d.push ((ws[2 * k]! <<< 4) ||| ws.getD (2 * k + 1) 0).toUInt8
    direct := some d
  let packed := (weightsFse ws).map fun z => ByteArray.empty.push z.size.toUInt8 ++ z
  return match direct, packed with
    | some d, some q => some (if q.size < d.size then q else d, ct)
    | some d, none => some (d, ct)
    | none, some q => some (q, ct)
    | none, none => none

/-- Escreve `lit[a, i)` de trás para a frente em `out[o..]`, com a marca final. Devolve a posição depois do último byte. -/
def hufEnc (lit ct : ByteArray) (a : USize) : (out : ByteArray) → (i o : USize) → (acc nb : UInt64) → Nat → ByteArray × USize
  | out, _, o, acc, nb, 0 => (wru64 out o (acc ||| (1 <<< nb)), o + ((nb + 8) >>> 3).toUSize)
  | out, i, o, acc, nb, f + 1 =>
    if a + 4 ≤ i then
      let e1 := (rdu32 ct ((gbu lit (i - 1)).toUSize <<< 2)).toUInt64
      let e2 := (rdu32 ct ((gbu lit (i - 2)).toUSize <<< 2)).toUInt64
      let e3 := (rdu32 ct ((gbu lit (i - 3)).toUSize <<< 2)).toUInt64
      let e4 := (rdu32 ct ((gbu lit (i - 4)).toUSize <<< 2)).toUInt64
      let acc := acc ||| ((e1 &&& 0xffff) <<< nb)
      let nb := nb + (e1 >>> 16)
      let acc := acc ||| ((e2 &&& 0xffff) <<< nb)
      let nb := nb + (e2 >>> 16)
      let acc := acc ||| ((e3 &&& 0xffff) <<< nb)
      let nb := nb + (e3 >>> 16)
      let acc := acc ||| ((e4 &&& 0xffff) <<< nb)
      let nb := nb + (e4 >>> 16)
      hufEnc lit ct a (wru64 out o acc) (i - 4) (o + (nb >>> 3).toUSize) (acc >>> (nb &&& 0x38)) (nb &&& 7) f
    else if a < i then
      let e1 := (rdu32 ct ((gbu lit (i - 1)).toUSize <<< 2)).toUInt64
      let acc := acc ||| ((e1 &&& 0xffff) <<< nb)
      let nb := nb + (e1 >>> 16)
      hufEnc lit ct a (wru64 out o acc) (i - 1) (o + (nb >>> 3).toUSize) (acc >>> (nb &&& 0x38)) (nb &&& 7) f
    else (wru64 out o (acc ||| (1 <<< nb)), o + ((nb + 8) >>> 3).toUSize)

/-- Conta os bytes de `b[i, n)`. -/
def histGo (b : ByteArray) (n : USize) : (h : ByteArray) → USize → Nat → ByteArray
  | h, _, 0 => h
  | h, i, f + 1 =>
    if i < n then
      let p := (gbu b i).toUSize <<< 2
      histGo b n (wru32 h p (rdu32 h p + 1)) (i + 1) f
    else h

def hist (b : ByteArray) (n : USize) : Array Nat :=
  let h := histGo b n (ByteArray.replicate 1024 0) 0 (n.toNat + 1)
  Array.ofFn (n := 256) fun k => (rd32 h (4 * k.val)).toNat

/-- Cabeçalho de literais sem Huffman (`ty` 0: como estão; 1: um byte repetido). -/
def litHeader (out : ByteArray) (o ty n : Nat) : ByteArray × Nat :=
  if n < 32 then (putN out o (ty ||| (n <<< 3)) 1, o + 1)
  else if n < 4096 then (putN out o (ty ||| 4 ||| (n <<< 4)) 2, o + 2)
  else (putN out o (ty ||| 12 ||| (n <<< 4)) 3, o + 3)

def literalsRaw (lit : ByteArray) (n : Nat) (out : ByteArray) (o : Nat) : ByteArray × Nat :=
  let (out, o) := litHeader out o 0 n
  (lit.copySlice 0 out o n false, o + n)

/-- Literais em Huffman, com a árvore `desc` e os códigos `ct`. -/
def literalsHuf (lit : ByteArray) (n : Nat) (desc ct out : ByteArray) (o : Nat) : ByteArray × Nat := Id.run do
  let one := n < 256
  let hl := if n < 1024 then 3 else if n < 16384 then 4 else 5
  let s0 := o + hl
  let mut out := desc.copySlice 0 out s0 desc.size false
  let mut p := s0 + desc.size
  if one then
    let (x, q) := hufEnc lit ct 0 out n.toUSize p.toUSize 0 0 (n + 1)
    out := x; p := q.toNat
  else
    let per := (n + 3) / 4
    let j := p
    p := p + 6
    for k in [0:4] do
      let (x, q) := hufEnc lit ct (k * per).toUSize out (min n ((k + 1) * per)).toUSize p.toUSize 0 0 (per + 1)
      out := if k < 3 then putN x (j + 2 * k) (q.toNat - p) 2 else x
      p := q.toNat
  let (sf, bs) := if one then (0, 10) else if hl == 3 then (1, 10) else if hl == 4 then (2, 14) else (3, 18)
  return (putN out o (2 ||| (sf <<< 2) ||| (n <<< 4) ||| ((p - s0) <<< (4 + bs))) hl, p)

/-- Seção de literais. -/
def literalsW (lit : ByteArray) (nl : USize) (out : ByteArray) (o : Nat) : ByteArray × Nat :=
  let n := nl.toNat
  if n < 32 then literalsRaw lit n out o
  else
    let cnt := hist lit nl
    let mx := cnt.foldl max 0
    if mx == n then
      let (out, o) := litHeader out o 1 n
      (wr8 out o (gb lit 0), o + 1)
    -- quase uniforme: nem tenta
    else if mx ≤ n / 128 + 4 then literalsRaw lit n out o
    else match hufTab cnt with
      | none => literalsRaw lit n out o
      | some (desc, ct) =>
        let bits := (List.range 256).foldl (fun a s => a + cnt[s]! * (rd32 ct (4 * s) >>> 16).toNat) 0
        if desc.size + bits / 8 + n / 64 + 16 ≥ n then literalsRaw lit n out o
        else literalsHuf lit n desc ct out o

/-! ## Sequências -/

/-- Grava os códigos de cada sequência e conta: 64 posições para literais, 64 para distâncias, 64 para comprimentos. -/
def codesGo (lt mt : ByteArray) (ns : USize) : (seq h : ByteArray) → USize → Nat → ByteArray × ByteArray
  | seq, h, _, 0 => (seq, h)
  | seq, h, i, f + 1 =>
    if i < ns then
      let p := i <<< 4
      let a := rdu64 seq p
      let cl := llCode lt a.toUInt32
      let cm := mlCode mt ((a >>> 32).toUInt32 - 3)
      let co := hb32 (rdu32 seq (p + 8))
      let seq := wru32 seq (p + 12) (cl ||| (co <<< 8) ||| (cm <<< 16))
      let pl := cl.toUSize <<< 2
      let po := (co.toUSize <<< 2) + 256
      let pm := (cm.toUSize <<< 2) + 512
      let h := wru32 h pl (rdu32 h pl + 1)
      let h := wru32 h po (rdu32 h po + 1)
      let h := wru32 h pm (rdu32 h pm + 1)
      codesGo lt mt ns seq h (i + 1) f
    else (seq, h)

/-- Distribuição predefinida sem o `-1` (que conta como 1). -/
def defNorm (d : Array Int) : Array Nat := d.map fun x => if x < 0 then 1 else x.toNat

/-- Tabela predefinida, para codificar. -/
def defEnc (d : Array Int) (al : Nat) : FseEnc :=
  fseEncOf (defNorm d) al (match buildFSE d al with | .ok t => t | .error _ => .empty)

def llDefE : FseEnc := defEnc llDefault 6
def ofDefE : FseEnc := defEnc ofDefault 5
def mlDefE : FseEnc := defEnc mlDefault 6

/-- Escolhe a tabela de um dos três campos: (modo, descrição, tabela). -/
def pickTab (cnt : Array Nat) (n maxAL : Nat) (dflt : Array Int) (dAL : Nat) (dE : FseEnc) : Nat × ByteArray × FseEnc :=
  let last := lastSym cnt
  let cnt := cnt.extract 0 (last + 1)
  if cnt[last]! == n && (n > 2 || last ≥ dflt.size) then (1, ByteArray.empty.push last.toUInt8, rleEnc)
  else
    let dCost := if last < dflt.size then cost cnt (defNorm dflt) dAL else 1e30
    let kinds := cnt.foldl (fun a c => if c > 0 then a + 1 else a) 0
    let al := max (max 5 (highBit kinds + 1)) (min maxAL (highBit (n - 1) - 2))
    let norm := normalize cnt n al
    let desc := writeNCount norm al
    if kinds ≥ 2 && cost cnt norm al + 8 * desc.size.toFloat < dCost then (2, desc, fseEnc norm al) else (0, .empty, dE)

/-- Escreve as sequências `i - 1, …, 0`, depois da última, que já foi. -/
def seqEnc (seq lp mp tl sl tof sof tm sm : ByteArray) : (out : ByteArray) → (i o : USize) → (xl xo xm : UInt32) →
    (acc nb : UInt64) → Nat → ByteArray × USize × UInt32 × UInt32 × UInt32 × UInt64 × UInt64
  | out, _, o, xl, xo, xm, acc, nb, 0 => (out, o, xl, xo, xm, acc, nb)
  | out, i, o, xl, xo, xm, acc, nb, f + 1 =>
    if i == 0 then (out, o, xl, xo, xm, acc, nb) else
    let i := i - 1
    let p := i <<< 4
    let a := rdu64 seq p
    let b := rdu64 seq (p + 8)
    let cs := (b >>> 32).toUInt32
    let cl := cs &&& 0xff
    let co := (cs >>> 8) &&& 0xff
    let cm := cs >>> 16
    -- estados: distância, comprimento, literais
    let eo := rdu64 tof (co.toUSize <<< 3)
    let no := stBits eo xo
    let acc := acc ||| (low xo no <<< nb)
    let nb := nb + no.toUInt64
    let em := rdu64 tm (cm.toUSize <<< 3)
    let nm := stBits em xm
    let acc := acc ||| (low xm nm <<< nb)
    let nb := nb + nm.toUInt64
    let el := rdu64 tl (cl.toUSize <<< 3)
    let nl := stBits el xl
    let acc := acc ||| (low xl nl <<< nb)
    let nb := nb + nl.toUInt64
    let out := wru64 out o acc
    let o := o + (nb >>> 3).toUSize
    let acc := acc >>> (nb &&& 0x38)
    let nb := nb &&& 7
    -- bits extras: literais, comprimento, distância
    let bl := rdu64 lp (cl.toUSize <<< 3)
    let bm := rdu64 mp (cm.toUSize <<< 3)
    let acc := acc ||| (((a &&& 0xffffffff) - (bl &&& 0xffffffff)) <<< nb)
    let nb := nb + (bl >>> 32)
    let acc := acc ||| (((a >>> 32) - (bm &&& 0xffffffff)) <<< nb)
    let nb := nb + (bm >>> 32)
    let out := wru64 out o acc
    let o := o + (nb >>> 3).toUSize
    let acc := acc >>> (nb &&& 0x38)
    let nb := nb &&& 7
    let acc := acc ||| (((b &&& 0xffffffff) - ((1 : UInt64) <<< co.toUInt64)) <<< nb)
    let nb := nb + co.toUInt64
    let out := wru64 out o acc
    seqEnc seq lp mp tl sl tof sof tm sm out i (o + (nb >>> 3).toUSize) (stNext el sl xl nl) (stNext eo sof xo no)
      (stNext em sm xm nm) (acc >>> (nb &&& 0x38)) (nb &&& 7) f

/-- Quantidade de sequências. -/
def seqCount (out : ByteArray) (o n : Nat) : ByteArray × Nat :=
  if n < 128 then (putN out o n 1, o + 1)
  else if n < 0x7F00 then (putN out o ((n >>> 8) + 128 + ((n &&& 255) <<< 8)) 2, o + 2)
  else (putN out o (255 + ((n - 0x7F00) <<< 8)) 3, o + 3)

/-- Seção de sequências. Devolve também o buffer das sequências, para o próximo bloco. -/
def sequencesW (seq : ByteArray) (ns : USize) (out : ByteArray) (o : Nat) : ByteArray × Nat × ByteArray :=
  let n := ns.toNat
  let (out, o) := seqCount out o n
  if n == 0 then (out, o, seq) else
  let (seq, h) := codesGo llTab mlTab ns seq (ByteArray.replicate 768 0) 0 (n + 1)
  let cnt (k : Nat) : Array Nat := Array.ofFn (n := 64) fun i => (rd32 h (256 * k + 4 * i.val)).toNat
  let (ml, dl, tl) := pickTab (cnt 0) n 9 llDefault 6 llDefE
  let (mo, d2, tof) := pickTab (cnt 1) n 8 ofDefault 5 ofDefE
  let (mm, dm, tm) := pickTab (cnt 2) n 9 mlDefault 6 mlDefE
  let out := putN out o ((ml <<< 6) ||| (mo <<< 4) ||| (mm <<< 2)) 1
  let d := dl ++ d2 ++ dm
  let out := d.copySlice 0 out (o + 1) d.size false
  let o := o + 1 + d.size
  -- a última sequência começa os estados e só escreve os bits extras
  let p := 16 * (n - 1)
  let cs := rd32 seq (p + 12)
  let cl := cs &&& 0xff
  let co := (cs >>> 8) &&& 0xff
  let cm := cs >>> 16
  let bl := rd64 llPack (8 * cl.toNat)
  let bm := rd64 mlPack (8 * cm.toNat)
  let acc := (rd32 seq p).toUInt64 - (bl &&& 0xffffffff)
  let nb := bl >>> 32
  let acc := acc ||| (((rd32 seq (p + 4)).toUInt64 - (bm &&& 0xffffffff)) <<< nb)
  let nb := nb + (bm >>> 32)
  let out := wr64 out o acc
  let q := o.toUSize + (nb >>> 3).toUSize
  let acc := (acc >>> (nb &&& 0x38)) ||| (((rd32 seq (p + 8)).toUInt64 - ((1 : UInt64) <<< co.toUInt64)) <<< (nb &&& 7))
  let nb := (nb &&& 7) + co.toUInt64
  let out := wru64 out q acc
  let (out, q, xl, xo, xm, acc, nb) := seqEnc seq llPack mlPack tl.tt tl.st tof.tt tof.st tm.tt tm.st out (ns - 1)
    (q + (nb >>> 3).toUSize) (stIni tl.tt tl.st cl) (stIni tof.tt tof.st co) (stIni tm.tt tm.st cm)
    (acc >>> (nb &&& 0x38)) (nb &&& 7) n
  let acc := acc ||| (low xm tm.al.toUInt32 <<< nb)
  let nb := nb + tm.al.toUInt64
  let acc := acc ||| (low xo tof.al.toUInt32 <<< nb)
  let nb := nb + tof.al.toUInt64
  let acc := acc ||| (low xl tl.al.toUInt32 <<< nb)
  let nb := nb + tl.al.toUInt64
  (wru64 out q (acc ||| (1 <<< nb)), q.toNat + ((nb + 8) >>> 3).toNat, seq)

/-! ## Blocos e frame -/

/-- Cabeçalho de bloco: último?, tipo e tamanho. -/
def blockHeader (out : ByteArray) (o : Nat) (last : Bool) (ty size : Nat) : ByteArray :=
  putN out o ((if last then 1 else 0) ||| (ty <<< 1) ||| (size <<< 3)) 3

/-- `src[i, b)` é só o byte de `v`, repetido? -/
def allSame (src : ByteArray) (v : UInt64) (b : USize) : USize → Nat → Bool
  | _, 0 => false
  | i, f + 1 =>
    if i + 8 ≤ b then if rdu64 src i == v then allSame src v b (i + 8) f else false
    else if i < b then if gbu src i == v.toUInt8 then allSame src v b (i + 1) f else false
    else true

/-- Um bloco `src[a, b)` em `out[o..]`. -/
def blockW (src : ByteArray) (a b : Nat) (last : Bool) (shL shS : UInt64) (s : St) (out : ByteArray) (o : Nat) : St × ByteArray × Nat :=
  let n := b - a
  if n > 3 && allSame src ((gb src a).toUInt64 * 0x0101010101010101) b.toUSize a.toUSize (n + 1) then
    (s, wr8 (blockHeader out o last 1 n) (o + 3) (gb src a), o + 4)
  else
    let { tl, ts, seq, lit, r1, r2, r3, .. } := s
    let { tl, ts, seq, lit, r1 := q1, r2 := q2, r3 := q3, ns, nl } :=
      matchLoop src b.toUSize shL shS tl ts seq lit a.toUSize a.toUSize 0 0 r1 r2 r3 (n + 1)
    let (out, p) := literalsW lit nl out (o + 3)
    let (out, p, seq) := sequencesW seq ns out p
    let z := p - (o + 3)
    if z ≥ n then
      -- sem ganho: os bytes como estão, e as distâncias recentes de antes
      ({ tl, ts, seq, lit, r1, r2, r3 }, blockHeader (src.copySlice a out (o + 3) n false) o last 0 n, o + 3 + n)
    else ({ tl, ts, seq, lit, r1 := q1, r2 := q2, r3 := q3 }, blockHeader out o last 2 z, p)

/-- Cabeçalho do frame: segmento único, com o tamanho do conteúdo em 4 bytes. -/
def frameHeader (n : Nat) : ByteArray :=
  wr32 (wr8 (wr32 (ByteArray.replicate 9 0) 0 0xFD2FB528) 4 0xA0) 5 n.toUInt32

/-- O frame de `src` (menos de 512 MiB), com os últimos `tail` bytes sem compressão. -/
def encode (src : ByteArray) (tail : Nat := 0) : ByteArray := Id.run do
  let n := src.size
  let m := n - tail
  let logL := min 17 (highBit n + 1)
  let logS := min 16 (highBit n + 1)
  let bm := min blockMax n
  let mut s : St := { tl := ByteArray.replicate (4 <<< logL) 0, ts := ByteArray.replicate (4 <<< logS) 0,
                      seq := ByteArray.replicate (16 * (bm / 4 + 2)) 0, lit := ByteArray.replicate (bm + 32) 0 }
  let mut out := frameHeader n ++ ByteArray.replicate (n + 4 * (n / blockMax + 4) + bm / 2 + 1024) 0
  let mut o := 9
  for k in [0:(m + blockMax - 1) / blockMax] do
    let a := k * blockMax
    let b := min m (a + blockMax)
    let (s', out', o') := blockW src a b (b == n) (64 - logL.toUInt64) (64 - logS.toUInt64) s out o
    s := s'; out := out'; o := o'
  for k in [0:(n - m + blockMax - 1) / blockMax] do
    let a := m + k * blockMax
    let b := min n (a + blockMax)
    out := blockHeader (src.copySlice a out (o + 3) (b - a) false) o (b == n) 0 (b - a)
    o := o + 3 + (b - a)
  if n == 0 then
    out := blockHeader out o true 0 0
    o := o + 3
  return out.extract 0 o

end Tabulean.IO.Zstd.Enc
