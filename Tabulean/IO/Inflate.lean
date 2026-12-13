import Tabulean.IO.Bytes

/-! DEFLATE (RFC 1951) e GZIP (RFC 1952) em Lean puro, total.

* Saída pré-alocada com o tamanho esperado (no Parquet, `uncompressed_page_size`):
  escrever além dela, ou terminar antes de enchê-la, é erro.
* Leitor de bits com buffer de 64 bits recarregado 8 bytes por vez (`ugetUInt64LE`);
  depois de recarregar há ≥ 56 bits, o bastante para um par comprimento+distância inteiro
  (15+5+15+13 = 48 bits) sem nova recarga.
* Huffman: tabela primária de 2^10 entradas `UInt32` (símbolo + bits + tipo + bits extras
  já resolvidos); códigos de 11–15 bits (raros) caem num decodificador canônico bit a bit.
* Leituras além do fim da entrada devolvem zeros; no fim de cada membro conferimos que os
  bits consumidos não passaram de `stop`, e o CRC-32 e o ISIZE do trailer gzip. Dados
  corrompidos viram `Except.error`, nunca pânico nem saída silenciosamente errada. -/

namespace Tabulean.IO.Inflate

/-! ## Tabelas de decodificação

Entrada (`UInt32`): bits 0–4 = bits do código; 5–7 = tipo; 8–15 = nº de bits extras;
16–31 = valor (literal, base do comprimento ou base da distância).
Tipos: 0 literal/distância/símbolo cru, 1 comprimento, 2 fim de bloco, 3 código longo, 4 inválido. -/

@[inline] def mkE (len kind ex val : Nat) : UInt32 :=
  (len ||| (kind <<< 5) ||| (ex <<< 8) ||| (val <<< 16)).toUInt32

def lbase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lext : Array Nat := #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def dbase : Array Nat := #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,
  4097,6145,8193,12289,16385,24577]
def dext : Array Nat := #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

/-- Modo da tabela: 0 = literal/comprimento, 1 = distância, 2 = símbolo cru (comprimentos de código). -/
def symEntry (mode sym len : Nat) : UInt32 :=
  if mode == 0 then
    if sym < 256 then mkE len 0 0 sym
    else if sym == 256 then mkE len 2 0 0
    else if sym ≤ 285 then mkE len 1 lext[sym - 257]! lbase[sym - 257]!
    else mkE len 4 0 0
  else if mode == 1 then
    if sym < 30 then mkE len 0 dext[sym]! dbase[sym]! else mkE len 4 0 0
  else mkE len 0 0 sym

structure Huff where
  tab : ByteArray        -- 1024 entradas
  cnt : Array Nat        -- códigos por comprimento (0..15)
  syms : Array Nat       -- símbolos em ordem canônica
  mode : Nat

def TB : Nat := 10

/-- Inverte os `len` bits baixos de `c`. -/
def rev (c len : Nat) : Nat := Id.run do
  let mut r := 0
  let mut x := c
  for _ in [0:len] do
    r := (r <<< 1) ||| (x &&& 1)
    x := x >>> 1
  return r

/-- Constrói a tabela canônica a partir dos comprimentos de código. -/
def build (lens : Array Nat) (mode : Nat) : Except String Huff := do
  let mut cnt : Array Nat := Array.replicate 16 0
  for l in lens do
    if l > 15 then throw "inflate: comprimento de código > 15"
    cnt := cnt.modify l (· + 1)
  cnt := cnt.set! 0 0
  -- sobre-subscrito?
  let mut left : Int := 1
  for l in [1:16] do
    left := left * 2 - (cnt[l]! : Int)
    if left < 0 then throw "inflate: código Huffman sobre-subscrito"
  let mut offs : Array Nat := Array.replicate 17 0
  for l in [1:16] do
    offs := offs.set! (l + 1) (offs[l]! + cnt[l]!)
  let mut syms := Array.replicate (offs[16]!) 0
  let mut next : Array Nat := Array.replicate 16 0
  let mut code : Nat := 0
  for l in [1:16] do
    code := (code + cnt[l - 1]!) <<< 1
    next := next.set! l code
  -- códigos (bits invertidos) por símbolo; subtabelas para prefixos com códigos > TB bits
  let mut codes : Array Nat := Array.replicate lens.size 0
  let mut maxl : Array Nat := Array.replicate (1 <<< TB) 0
  for h : s in [0:lens.size] do
    let l := lens[s]
    if l > 0 then
      syms := syms.set! offs[l]! s
      offs := offs.modify l (· + 1)
      let c := next[l]!
      next := next.set! l (c + 1)
      let r := rev c l
      codes := codes.set! s r
      if l > TB then
        let pfx := r &&& ((1 <<< TB) - 1)
        maxl := maxl.set! pfx (max maxl[pfx]! l)
  let mut subOff : Array Nat := Array.replicate (1 <<< TB) 0
  let mut total := 1 <<< TB
  for pfx in [0:1 <<< TB] do
    if maxl[pfx]! > 0 then
      subOff := subOff.set! pfx total
      total := total + (1 <<< (maxl[pfx]! - TB))
  if total ≥ 65536 then throw "inflate: tabela Huffman grande demais"
  let mut tab := ByteArray.replicate (4 * total) 0
  for i in [0:total] do
    tab := wr32 tab (4 * i) (mkE 0 4 0 0)   -- inválido por padrão
  for pfx in [0:1 <<< TB] do
    if maxl[pfx]! > 0 then
      tab := wr32 tab (4 * pfx) (mkE TB 3 (maxl[pfx]! - TB) subOff[pfx]!)
  for h : s in [0:lens.size] do
    let l := lens[s]
    if l > 0 then
      let r := codes[s]!
      let e := symEntry mode s l
      if l ≤ TB then
        for k in [0:1 <<< (TB - l)] do
          tab := wr32 tab (4 * (r ||| (k <<< l))) e
      else
        let pfx := r &&& ((1 <<< TB) - 1)
        let sb := maxl[pfx]! - TB
        let hi := r >>> TB
        for k in [0:1 <<< (sb - (l - TB))] do
          tab := wr32 tab (4 * (subOff[pfx]! + (hi ||| (k <<< (l - TB))))) e
  pure { tab, cnt, syms, mode }

/-- Consulta em dois níveis: primária de `TB` bits; códigos mais longos vão a uma subtabela
indexada pelos bits seguintes (a entrada final traz o comprimento total do código). -/
@[inline] def look (h : Huff) (bb : UInt64) : UInt32 :=
  let e := rdu32 h.tab ((bb &&& 1023).toUSize <<< 2)
  if (e >>> 5) &&& 7 == 3 then
    let sb := ((e >>> 8) &&& 0xff).toUInt64
    rdu32 h.tab (((e >>> 16).toUSize + ((bb >>> 10) &&& ((1 <<< sb) - 1)).toUSize) <<< 2)
  else e

/-! ## Estado do leitor de bits -/

structure St where
  p : Nat          -- próximo byte a carregar
  bb : UInt64      -- bits pendentes (LSB primeiro)
  bc : UInt64      -- quantos bits de `bb` são válidos
  out : ByteArray
  o : Nat          -- bytes escritos

/-- Recarrega para ≥ 56 bits válidos. -/
@[inline] def refill (src : ByteArray) (s : St) : St :=
  let nb := (63 - s.bc) >>> 3
  { s with bb := s.bb ||| (rd64 src s.p <<< s.bc), p := s.p + nb.toNat, bc := s.bc + (nb <<< 3) }

/-- Lê `n ≤ 32` bits (após `refill`). -/
@[inline] def take (s : St) (n : UInt64) : UInt64 × St :=
  (s.bb &&& ((1 <<< n) - 1), { s with bb := s.bb >>> n, bc := s.bc - n })

/-- Cópia LZ77 com caminho rápido para matches curtos e distantes (o caso comum): duas
cópias de 8 bytes sem chamada (pode escrever lixo até `o+16`, sobrescrito depois). -/
@[inline] def matchCopy (out : ByteArray) (o d l : USize) : ByteArray :=
  if l ≤ 16 && d ≥ 8 && o + 16 ≤ out.usize && o ≤ o + 16 then
    let a := rdu64 out (o - d)
    let out := wru64 out o a
    let b := rdu64 out (o - d + 8)
    wru64 out (o + 8) b
  else lzCopyU out o d l

/-- Laço de um bloco Huffman; estado desmontado em argumentos `USize`/`UInt64` (sem
alocação por símbolo). `p` = próximo byte a carregar, `o` = bytes escritos. -/
def huffLoop (src : ByteArray) (lit dist : Huff) (osz : USize) : (fuel : Nat) → (p : USize) → (bb bc : UInt64) →
    (out : ByteArray) → (o : USize) → Except String St
  | 0, _, _, _, _, _ => .error "inflate: combustível esgotado"
  | fuel + 1, p, bb, bc, out, o =>
    let nb := (63 - bc) >>> 3
    let bb := bb ||| (rdu64 src p <<< bc)
    let p := p + nb.toUSize
    let bc := bc + (nb <<< 3)
    let e := look lit bb
    let len := (e &&& 31).toUInt64
    let kind := (e >>> 5) &&& 7
    if kind == 0 then
      if h : o < out.usize then
        let out := out.uset o (e >>> 16).toUInt8 (fits1 out o h)
        let bb := bb >>> len
        let bc := bc - len
        -- segundo literal sem recarregar: restam ≥ 56 - 15 = 41 bits, o bastante para um código
        let e2 := look lit bb
        let len2 := (e2 &&& 31).toUInt64
        if (e2 >>> 5) &&& 7 == 0 then
          if h2 : o + 1 < out.usize then
            huffLoop src lit dist osz fuel p (bb >>> len2) (bc - len2)
              (out.uset (o + 1) (e2 >>> 16).toUInt8 (fits1 out (o + 1) h2)) (o + 2)
          else huffLoop src lit dist osz fuel p bb bc out (o + 1)
        else huffLoop src lit dist osz fuel p bb bc out (o + 1)
      else .error "inflate: saída maior que o esperado"
    else if kind == 1 then
      let bb1 := bb >>> len
      let ex := ((e >>> 8) &&& 0xff).toUInt64
      let l := (e >>> 16).toUSize + (bb1 &&& ((1 <<< ex) - 1)).toUSize
      let bb2 := bb1 >>> ex
      let de := look dist bb2
      if (de >>> 5) &&& 7 != 0 then .error "inflate: código de distância inválido" else
      let dlen := (de &&& 31).toUInt64
      let bb3 := bb2 >>> dlen
      let dex := ((de >>> 8) &&& 0xff).toUInt64
      let d := (de >>> 16).toUSize + (bb3 &&& ((1 <<< dex) - 1)).toUSize
      let bb4 := bb3 >>> dex
      if d > o then .error "inflate: distância antes do início da saída"
      else if l > osz - o then .error "inflate: saída maior que o esperado"
      else huffLoop src lit dist osz fuel p bb4 (bc - (len + ex + dlen + dex)) (matchCopy out o d l) (o + l)
    else if kind == 2 then .ok { p := p.toNat, bb := bb >>> len, bc := bc - len, out, o := o.toNat }
    else .error "inflate: código Huffman inválido"

def fixedLit : Huff :=
  match build ((Array.replicate 144 8) ++ (Array.replicate 112 9) ++ (Array.replicate 24 7) ++ (Array.replicate 8 8)) 0 with
  | .ok h => h | .error _ => default
where default : Huff := { tab := ByteArray.empty, cnt := #[], syms := #[], mode := 0 }

def fixedDist : Huff :=
  match build (Array.replicate 30 5) 1 with
  | .ok h => h | .error _ => { tab := ByteArray.empty, cnt := #[], syms := #[], mode := 1 }

def clOrder : Array Nat := #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Lê os comprimentos de código de um bloco dinâmico. -/
def readLens (src : ByteArray) (cl : Huff) (total : Nat) : Nat → St → Array Nat → Except String (St × Array Nat)
  | 0, _, _ => .error "inflate: combustível esgotado (comprimentos)"
  | fuel + 1, s, acc =>
    if acc.size ≥ total then
      if acc.size == total then .ok (s, acc) else .error "inflate: repetição além do total de códigos"
    else
      let s := refill src s
      let e := look cl s.bb
      if (e >>> 5) &&& 7 != 0 then .error "inflate: código de comprimento inválido" else
      let (_, s) := take s (e &&& 31).toUInt64
      let sym := (e >>> 16).toNat
      if sym < 16 then readLens src cl total fuel s (acc.push sym)
      else if sym == 16 then
        if acc.size == 0 then .error "inflate: repetição sem comprimento anterior" else
        let (r, s) := take s 2
        readLens src cl total fuel s (acc ++ Array.replicate (3 + r.toNat) acc.back!)
      else if sym == 17 then
        let (r, s) := take s 3
        readLens src cl total fuel s (acc ++ Array.replicate (3 + r.toNat) 0)
      else
        let (r, s) := take s 7
        readLens src cl total fuel s (acc ++ Array.replicate (11 + r.toNat) 0)

def dynamicTables (src : ByteArray) (s0 : St) : Except String (St × Huff × Huff) := do
  let s1 := refill src s0
  let (hlit, s2) := take s1 5
  let (hdist, s3) := take s2 5
  let (hclen, s4) := take s3 4
  let nlit := hlit.toNat + 257
  let ndist := hdist.toNat + 1
  if nlit > 286 || ndist > 30 then throw "inflate: contagens HLIT/HDIST inválidas"
  let mut cls := Array.replicate 19 0
  let mut s := s4
  for i in [0:hclen.toNat + 4] do
    s := refill src s
    let (v, s') := take s 3
    s := s'
    cls := cls.set! clOrder[i]! v.toNat
  let cl ← build cls 2
  let (s5, lens) ← readLens src cl (nlit + ndist) (nlit + ndist + 1) s #[]
  let litLens := lens.extract 0 nlit
  if litLens[256]! == 0 then throw "inflate: sem código de fim de bloco"
  let lit ← build litLens 0
  let dist ← build (lens.extract nlit (nlit + ndist)) 1
  pure (s5, lit, dist)

/-- Decodifica um fluxo DEFLATE a partir de `s` até o bloco final. -/
def blocks (src : ByteArray) : Nat → St → Except String St
  | 0, _ => .error "inflate: blocos demais"
  | fuel + 1, s => do
    let (hdr, s) := take (refill src s) 3
    let final := hdr &&& 1 == 1
    let btype := hdr >>> 1
    let s ← if btype == 0 then do
        -- bloco armazenado: alinha ao byte
        let drop : UInt64 := s.bc &&& 7
        let bc : UInt64 := s.bc - drop
        let q : Nat := s.p - (bc >>> 3).toNat
        let len := (gb src q).toNat ||| ((gb src (q + 1)).toNat <<< 8)
        let nlen := (gb src (q + 2)).toNat ||| ((gb src (q + 3)).toNat <<< 8)
        if len != 0xffff - nlen then throw "inflate: LEN/NLEN de bloco armazenado não conferem"
        if q + 4 + len > src.size then throw "inflate: bloco armazenado além do fim"
        if s.o + len > s.out.size then throw "inflate: saída maior que o esperado"
        pure { p := q + 4 + len, bb := 0, bc := 0, out := src.copySlice (q + 4) s.out s.o len false, o := s.o + len }
      else if btype == 1 then
        huffLoop src fixedLit fixedDist s.out.size.toUSize (s.out.size - s.o + 1) s.p.toUSize s.bb s.bc s.out s.o.toUSize
      else if btype == 2 then do
        let (s, lit, dist) ← dynamicTables src s
        huffLoop src lit dist s.out.size.toUSize (s.out.size - s.o + 1) s.p.toUSize s.bb s.bc s.out s.o.toUSize
      else throw "inflate: tipo de bloco 3 (reservado)"
    if final then pure s else blocks src fuel s

/-- Posição (em bytes) logo após os bits consumidos, arredondando para cima. -/
@[inline] def consumedEnd (s : St) : Nat := s.p - (s.bc >>> 3).toNat

/-- DEFLATE cru de `src[start, stop)` para `out[o, …)`; devolve (out, o', fim consumido). -/
def inflateRaw (src : ByteArray) (start stop : Nat) (out : ByteArray) (o : Nat) : Except String (ByteArray × Nat × Nat) := do
  let s ← blocks src (8 * (src.size - start) + 8) { p := start, bb := 0, bc := 0, out, o }
  let e := consumedEnd s
  if e > stop then throw "inflate: fluxo passou do fim da página"
  pure (s.out, s.o, e)

/-- Pula o cabeçalho gzip em `p`; devolve a posição dos dados DEFLATE. -/
def gzipHeader (src : ByteArray) (p stop : Nat) : Except String Nat := do
  if p + 10 > stop then throw "gzip: cabeçalho truncado"
  if gb src p != 0x1f || gb src (p + 1) != 0x8b then throw "gzip: magic inválido"
  if gb src (p + 2) != 8 then throw "gzip: método não é deflate"
  let flg := gb src (p + 3)
  let mut q := p + 10
  if flg &&& 4 != 0 then
    q := q + 2 + ((gb src q).toNat ||| ((gb src (q + 1)).toNat <<< 8))
  for bit in [(8 : UInt8), 16] do   -- FNAME, FCOMMENT: terminados em zero
    if flg &&& bit != 0 then
      let mut found := false
      for _ in [0:stop - q] do
        if found then break
        if gb src q == 0 then found := true
        q := q + 1
      if !found then throw "gzip: nome/comentário sem terminador"
  if flg &&& 2 != 0 then q := q + 2
  if q > stop then throw "gzip: cabeçalho além do fim"
  pure q

def membersLoop (src : ByteArray) (stop : Nat) (checkCrc : Bool) : Nat → Nat → ByteArray → Nat → Except String ByteArray
  | 0, _, _, _ => .error "gzip: membros demais"
  | fuel + 1, p, out, o => do
    let q ← gzipHeader src p stop
    let (out, o', e) ← inflateRaw src q stop out o
    if e + 8 > stop then throw "gzip: trailer truncado"
    let crc := rd32 src e
    let isize := rd32 src (e + 4)
    if isize != (o' - o).toUInt32 then throw "gzip: ISIZE não confere"
    if checkCrc && crc != crc32 out o o' then throw "gzip: CRC-32 não confere"
    if o' < out.size then
      if e + 8 < stop then membersLoop src stop checkCrc fuel (e + 8) out o'
      else throw "gzip: saída menor que o tamanho declarado"
    else pure out

/-- Descomprime GZIP (um ou mais membros) de `src[start, stop)` para exatamente `n` bytes. -/
def gunzip (src : ByteArray) (start stop n : Nat) (checkCrc : Bool := true) : Except String ByteArray :=
  let stop := min stop src.size
  if n == 0 then .ok ByteArray.empty
  else membersLoop src stop checkCrc (stop - start + 1) start (ByteArray.replicate n 0) 0

/-- zlib (RFC 1950): cabeçalho de 2 bytes + deflate + Adler-32 (não verificado; o tamanho é). -/
def zlibDecompress (src : ByteArray) (start stop n : Nat) : Except String ByteArray := do
  let stop := min stop src.size
  let cmf := gb src start
  let flg := gb src (start + 1)
  if cmf &&& 15 != 8 || (cmf.toNat * 256 + flg.toNat) % 31 != 0 then throw "zlib: cabeçalho inválido"
  if flg &&& 32 != 0 then throw "zlib: dicionário predefinido não suportado"
  let (out, o, _) ← inflateRaw src (start + 2) stop (ByteArray.replicate n 0) 0
  if o != n then throw "zlib: tamanho não confere"
  pure out

end Tabulean.IO.Inflate
