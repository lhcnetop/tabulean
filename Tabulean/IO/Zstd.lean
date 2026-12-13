import Tabulean.IO.Bytes

/-! Descompressão Zstandard (RFC 8878) em Lean puro, total.

Suporta: frames (e frames "skippable"), blocos raw/RLE/comprimidos, literais raw/RLE/
Huffman (1 ou 4 streams, árvore com pesos diretos ou FSE, modo "treeless"), sequências com
tabelas FSE predefinidas/RLE/comprimidas/repetidas, offsets de repetição, checksum XXH64 do
conteúdo. Não suporta dicionários (Parquet não os usa).

Leitor de bits "para trás": posição absoluta em bits `q` deslocada de +64 (`q < 64` ⇒ leu
além do início do stream). Cada leitura é um `rdu64` + deslocamentos (acesso aleatório; não
há recarga incremental). Bits abaixo do início leem como zero, e todo stream precisa
terminar exatamente no início (senão: erro). A saída tem tamanho conhecido (tamanho da
página descomprimida); escrever além dela ou não enchê-la é erro. -/

namespace Tabulean.IO.Zstd

@[inline] def mask (n : UInt64) : UInt64 := ((1 : UInt64) <<< n) - 1

def highBit (x : Nat) : Nat := Id.run do
  let mut r := 0
  let mut v := x
  for _ in [0:64] do
    if v ≤ 1 then break
    v := v >>> 1; r := r + 1
  return r

/-! ## Bits -/

/-- Bits `[q-64, q-64+n)` do stream que começa no byte `s` (zeros abaixo do início). -/
@[inline] def getBits (src : ByteArray) (s q : USize) (n : UInt64) : UInt64 :=
  if q ≥ 64 then
    let p := q - 64
    (rdu64 src (s + (p >>> 3)) >>> (p &&& 7).toUInt64) &&& mask n
  else
    let neg := (64 - q).toUInt64
    if neg ≥ n then 0 else (rdu64 src s &&& mask (n - neg)) <<< neg

/-- Posição inicial (com +64) de um stream para trás em `src[s, e)`, pela marca no último byte. -/
def backInit (src : ByteArray) (s e : Nat) : Except String USize :=
  if e ≤ s then .error "zstd: stream vazio"
  else
    let last := gb src (e - 1)
    if last == 0 then .error "zstd: stream sem marca final"
    else .ok (8 * (e - 1 - s) + highBit last.toNat + 64).toUSize

/-- Leitor para frente (descrições de tabela FSE): bit `bp` a partir do byte `s`. -/
@[inline] def fwdBits (src : ByteArray) (s : Nat) (bp : Nat) (n : Nat) : Nat :=
  ((rd64 src (s + bp / 8) >>> (bp % 8).toUInt64) &&& mask n.toUInt64).toNat

/-! ## FSE -/

/-- Lê uma descrição de distribuição FSE (para frente) a partir do byte `s`, até `e`.
Devolve (contagens normalizadas, accuracy log, bytes consumidos). -/
def readNCount (src : ByteArray) (s e maxAL maxSym : Nat) : Except String (Array Int × Nat × Nat) := do
  let al := fwdBits src s 0 4 + 5
  if al > maxAL then throw s!"zstd: accuracy log {al} > {maxAL}"
  let mut bp := 4
  let mut remaining : Int := (1 <<< al) + 1
  let mut threshold : Nat := 1 <<< al
  let mut nb := al + 1
  let mut norm : Array Int := #[]
  let mut prev0 := false
  for _ in [0:600] do
    if remaining ≤ 1 || norm.size > maxSym then break
    if prev0 then
      let mut n0 := 0
      for _ in [0:300] do
        let r := fwdBits src s bp 2
        bp := bp + 2
        n0 := n0 + r
        if r != 3 then break
      for _ in [0:n0] do norm := norm.push 0
      if norm.size > maxSym + 1 then throw "zstd: símbolos demais na tabela FSE"
      prev0 := false
      if norm.size > maxSym then break
    let mx : Nat := 2 * threshold - 1 - remaining.toNat
    let low := fwdBits src s bp (nb - 1)
    let mut count : Nat := 0
    if low < mx then
      count := low; bp := bp + nb - 1
    else
      let v := fwdBits src s bp nb
      count := if v ≥ threshold then v - mx else v
      bp := bp + nb
    let c : Int := (count : Int) - 1
    remaining := remaining - (if c < 0 then -c else c)
    norm := norm.push c
    prev0 := c == 0
    for _ in [0:16] do
      if remaining < (threshold : Int) && nb > 1 then nb := nb - 1; threshold := threshold >>> 1
      else break
  if remaining != 1 then throw "zstd: distribuição FSE inválida"
  if norm.size > maxSym + 1 then throw "zstd: símbolos demais na tabela FSE"
  let used := (bp + 7) / 8
  if s + used > e then throw "zstd: descrição FSE além do fim"
  pure (norm, al, used)

/-- Tabela de decodificação FSE: entrada `u32` = símbolo | nbBits << 8 | newState << 16. -/
def buildFSE (norm : Array Int) (al : Nat) : Except String ByteArray := do
  let size := 1 <<< al
  let mut sym : Array Nat := Array.replicate size 0
  let mut next : Array Nat := Array.replicate norm.size 0
  let mut high := size - 1
  for h : s in [0:norm.size] do
    if norm[s] == -1 then
      sym := sym.set! high s
      high := high - 1
      next := next.set! s 1
    else next := next.set! s norm[s].toNat
  let step := (size >>> 1) + (size >>> 3) + 3
  let m := size - 1
  let mut pos := 0
  for h : s in [0:norm.size] do
    if norm[s] > 0 then
      for _ in [0:norm[s].toNat] do
        sym := sym.set! pos s
        pos := (pos + step) &&& m
        for _ in [0:size] do
          if pos > high then pos := (pos + step) &&& m else break
  if pos != 0 then throw "zstd: espalhamento FSE inválido"
  let mut tab := ByteArray.replicate (4 * size) 0
  for u in [0:size] do
    let s := sym[u]!
    let ns := next[s]!
    next := next.set! s (ns + 1)
    let nb := al - highBit ns
    let newState := (ns <<< nb) - size
    tab := wr32 tab (4 * u) (s ||| (nb <<< 8) ||| (newState <<< 16)).toUInt32
  pure tab

/-- Tabela de um símbolo só (modo RLE). -/
def rleFSE (s : Nat) : ByteArray := wr32 (ByteArray.replicate 4 0) 0 s.toUInt32

/-! ## Huffman dos literais -/

structure HufTab where
  dt : ByteArray     -- 2^log entradas u32: símbolo | nbBits << 8
  log : Nat

/-- Decodifica os pesos FSE (2 estados intercalados) de `src[s, e)` (stream para trás). -/
def fseWeights (src : ByteArray) (tab : ByteArray) (al : Nat) (s e : Nat) : Except String (Array Nat) := do
  let mut q ← backInit src s e
  let su := s.toUSize
  let alu := al.toUInt64
  q := q - al.toUSize
  let mut st1 := getBits src su q alu
  q := q - al.toUSize
  let mut st2 := getBits src su q alu
  if q < 64 then throw "zstd: pesos Huffman truncados"
  let mut out : Array Nat := #[]
  for _ in [0:256] do
    -- estado 1
    let e1 := rdu32 tab (st1.toUSize <<< 2)
    out := out.push (e1 &&& 0xff).toNat
    let nb1 := ((e1 >>> 8) &&& 0xff).toUInt64
    q := q - nb1.toUSize
    st1 := (e1 >>> 16).toUInt64 + getBits src su q nb1
    if q < 64 then
      out := out.push (rdu32 tab (st2.toUSize <<< 2) &&& 0xff).toNat
      break
    let e2 := rdu32 tab (st2.toUSize <<< 2)
    out := out.push (e2 &&& 0xff).toNat
    let nb2 := ((e2 >>> 8) &&& 0xff).toUInt64
    q := q - nb2.toUSize
    st2 := (e2 >>> 16).toUInt64 + getBits src su q nb2
    if q < 64 then
      out := out.push (rdu32 tab (st1.toUSize <<< 2) &&& 0xff).toNat
      break
  if out.size > 255 then throw "zstd: pesos Huffman demais"
  pure out

/-- Lê a descrição da árvore Huffman em `p`; devolve (tabela, bytes consumidos). -/
def readHuf (src : ByteArray) (p e : Nat) : Except String (HufTab × Nat) := do
  let hb := (gb src p).toNat
  let (ws, used) ← if hb < 128 then do
      if p + 1 + hb > e then throw "zstd: árvore Huffman além do fim"
      let (norm, al, c) ← readNCount src (p + 1) (p + 1 + hb) 6 255
      let tab ← buildFSE norm al
      let ws ← fseWeights src tab al (p + 1 + c) (p + 1 + hb)
      pure (ws, 1 + hb)
    else do
      let n := hb - 127
      let nbytes := (n + 1) / 2
      if p + 1 + nbytes > e then throw "zstd: árvore Huffman além do fim"
      let mut ws := #[]
      for i in [0:n] do
        let b := gb src (p + 1 + i / 2)
        ws := ws.push (if i % 2 == 0 then (b >>> 4).toNat else (b &&& 15).toNat)
      pure (ws, 1 + nbytes)
  if ws.any (· > 11) then throw "zstd: peso Huffman > 11"
  let sum := ws.foldl (fun a w => if w > 0 then a + (1 <<< (w - 1)) else a) 0
  if sum == 0 then throw "zstd: árvore Huffman vazia"
  let mx := highBit sum + 1
  if mx > 11 then throw "zstd: árvore Huffman profunda demais"
  let rest := (1 <<< mx) - sum
  if rest &&& (rest - 1) != 0 then throw "zstd: pesos Huffman não completam a árvore"
  let ws := ws.push (highBit rest + 1)
  let mut cnt : Array Nat := Array.replicate 13 0
  for w in ws do cnt := cnt.modify w (· + 1)
  let mut rank : Array Nat := Array.replicate 13 0
  let mut pos := 0
  for w in [1:mx + 1] do
    rank := rank.set! w pos
    pos := pos + (cnt[w]! <<< (w - 1))
  let mut dt := ByteArray.replicate (4 <<< mx) 0
  for h : sy in [0:ws.size] do
    let w := ws[sy]
    if w > 0 then
      let len := 1 <<< (w - 1)
      let e := (sy ||| ((mx + 1 - w) <<< 8)).toUInt32
      for u in [rank[w]!:rank[w]! + len] do
        dt := wr32 dt (4 * u) e
      rank := rank.modify w (· + len)
  pure ({ dt, log := mx }, used)

/-- Decodifica `fuel` símbolos de um stream Huffman para `out[o..]`. -/
def hufStream (src : ByteArray) (su : USize) (dt : ByteArray) (log : UInt64) (out : ByteArray) :
    (q o : USize) → Nat → Except String (ByteArray × USize)
  | q, _, 0 => .ok (out, q)
  | q, o, f + 1 =>
    let idx := if q ≥ 64 + log.toUSize then getBits src su (q - log.toUSize) log
               else if q ≥ 64 then getBits src su 64 (q - 64).toUInt64 <<< (log - (q - 64).toUInt64)
               else 0
    let e := rdu32 dt (idx.toUSize <<< 2)
    let nb := ((e >>> 8) &&& 0xff).toUSize
    if q < 64 + nb then .error "zstd: stream Huffman truncado" else
    if h : o < out.usize then hufStream src su dt log (out.uset o (e &&& 0xff).toUInt8 (fits1 out o h)) (q - nb) (o + 1) f
    else .error "zstd: literais além do tamanho"

/-- Um stream completo em `src[s, e)` com `n` símbolos; tem de consumir todos os bits. -/
def hufDecode (src : ByteArray) (h : HufTab) (s e : Nat) (out : ByteArray) (o n : Nat) : Except String ByteArray := do
  let q ← backInit src s e
  let (out, q) ← hufStream src s.toUSize h.dt h.log.toUInt64 out q o.toUSize n
  if q != 64 then throw "zstd: stream Huffman não consumido por inteiro"
  pure out

/-! ## Sequências -/

def llBase : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,28,32,40,48,64,128,256,512,
  1024,2048,4096,8192,16384,32768,65536]
def llBits : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,3,3,4,6,7,8,9,10,11,12,13,14,15,16]
def mlBase : Array Nat := #[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,
  33,34,35,37,39,41,43,47,51,59,67,83,99,131,259,515,1027,2051,4099,8195,16387,32771,65539]
def mlBits : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,3,3,4,4,5,
  7,8,9,10,11,12,13,14,15,16]

def llDefault : Array Int := #[4,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,2,2,2,2,2,2,2,2,2,3,2,1,1,1,1,1,-1,-1,-1,-1]
def mlDefault : Array Int := #[1,4,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
  1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1]
def ofDefault : Array Int := #[1,1,1,1,1,1,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1]

/-- Tabela de sequência: entrada `u64` = newState | nbBits << 16 | bits extras << 24 | base << 32. -/
structure SeqTab where
  tab : ByteArray
  al : Nat

/-- kind: 0 = LL, 1 = OF, 2 = ML. -/
def seqTab (kind : Nat) (fse : ByteArray) (al : Nat) : Except String SeqTab := do
  let size := 1 <<< al
  let mut t := ByteArray.replicate (8 * size) 0
  for u in [0:size] do
    let e := rd32 fse (4 * u)
    let sym := (e &&& 0xff).toNat
    let (base, xb) ← match kind with
      | 0 => if sym < 36 then pure (llBase[sym]!, llBits[sym]!) else throw "zstd: código de literal inválido"
      | 1 => if sym < 32 then pure (1 <<< sym, sym) else throw "zstd: código de offset inválido"
      | _ => if sym < 53 then pure (mlBase[sym]!, mlBits[sym]!) else throw "zstd: código de match inválido"
    let v : UInt64 := (e >>> 16).toUInt64 ||| (((e >>> 8) &&& 0xff).toUInt64 <<< 16) ||| (xb.toUInt64 <<< 24) |||
      (base.toUInt64 <<< 32)
    t := wr64 t (8 * u) v
  pure { tab := t, al }

def defaultTab (kind : Nat) : SeqTab :=
  let (n, al) := match kind with | 0 => (llDefault, 6) | 1 => (ofDefault, 5) | _ => (mlDefault, 6)
  match buildFSE n al >>= fun f => seqTab kind f al with
  | .ok t => t
  | .error _ => { tab := .empty, al := 0 }

def llDef : SeqTab := defaultTab 0
def ofDef : SeqTab := defaultTab 1
def mlDef : SeqTab := defaultTab 2

/-- Estado entre blocos de um frame. -/
structure FrameSt where
  huf : Option HufTab := none
  ll : Option SeqTab := none
  of : Option SeqTab := none
  ml : Option SeqTab := none
  rep1 : Nat := 1
  rep2 : Nat := 4
  rep3 : Nat := 8

/-- Lê o modo de uma tabela em `p`; devolve (tabela, bytes consumidos). -/
def readSeqTab (src : ByteArray) (p e : Nat) (kind mode : Nat) (prev : Option SeqTab) : Except String (SeqTab × Nat) := do
  let (maxAL, maxSym) := match kind with | 0 => (9, 35) | 1 => (8, 31) | _ => (9, 52)
  match mode with
  | 0 => pure (match kind with | 0 => llDef | 1 => ofDef | _ => mlDef, 0)
  | 1 =>
    if p ≥ e then throw "zstd: modo RLE sem símbolo"
    let s := (gb src p).toNat
    if s > maxSym then throw "zstd: símbolo RLE inválido"
    pure (← seqTab kind (rleFSE s) 0, 1)
  | 2 =>
    let (norm, al, c) ← readNCount src p e maxAL maxSym
    pure (← seqTab kind (← buildFSE norm al) al, c)
  | _ => match prev with
    | some t => pure (t, 0)
    | none => throw "zstd: modo repetido sem tabela anterior"

@[inline] def rd (src : ByteArray) (su : USize) (q : USize) (n : UInt64) : UInt64 := getBits src su q n

/-- Três campos consecutivos (para trás) a partir de `q`: os bits `[q-64-n1, q-64)`, depois os
`n2` abaixo, depois os `n3` abaixo, como três `rd` seguidos. Caminho rápido: uma só carga de 64
bits (≥ 57 bits válidos abaixo de `q-64`) quando `n1+n2+n3 ≤ 56`. Campos de 0 bits valem 0. -/
@[inline] def take3 (src : ByteArray) (su q : USize) (n1 n2 n3 : UInt64) : UInt64 × UInt64 × UInt64 :=
  if q ≥ 128 && n1 + n2 + n3 ≤ 56 then
    let b := q - 64
    let j := ((b + 7) >>> 3) - 8
    let w := rdu64 src (su + j)
    let v := w <<< ((64 : USize) - (b - (j <<< 3))).toUInt64
    let x1 := (v >>> (64 - n1)) &&& mask n1
    let v := v <<< n1
    let x2 := (v >>> (64 - n2)) &&& mask n2
    let v := v <<< n2
    (x1, x2, (v >>> (64 - n3)) &&& mask n3)
  else
    (rd src su (q - n1.toUSize) n1, rd src su (q - n1.toUSize - n2.toUSize) n2,
     rd src su (q - n1.toUSize - n2.toUSize - n3.toUSize) n3)

/-- Executa uma sequência: `ll` literais de `lit[lp..]` em `out[o..]`, depois `ml` bytes de
`out[o+ll-off..]`. Caminho rápido (sequências curtas, o caso comum): cópias de 8 bytes sem
chamada, podendo escrever lixo até 16 bytes além do fim, que as próximas sequências
sobrescrevem (a saída é preenchida em ordem e tem de terminar cheia). Pré-condições
verificadas pelo chamador: `lp + ll ≤ lit.size`, `o + ll + ml ≤ out.size`, `1 ≤ off ≤ o + ll`. -/
@[inline] def seqCopy (lit : ByteArray) (lp : USize) (out : ByteArray) (o ll off ml : USize) : ByteArray :=
  let o2 := o + ll
  if ll ≤ 16 && ml ≤ 16 && off ≥ 8 && lp + 16 ≤ lit.usize && o2 + 16 ≤ out.usize && o + 16 ≤ out.usize then
    let a := rdu64 lit lp
    let b := rdu64 lit (lp + 8)
    let out := wru64 (wru64 out o a) (o + 8) b
    let c := rdu64 out (o2 - off)
    let out := wru64 out o2 c
    let d := rdu64 out (o2 - off + 8)
    wru64 out (o2 + 8) d
  else
    let out := lit.copySlice lp.toNat out o.toNat ll.toNat false
    lzCopyU out o2 off ml

/-- Executa `fuel` sequências. Estado em argumentos; devolve o resultado só no fim. -/
def seqLoop (src : ByteArray) (su : USize) (llT ofT mlT : ByteArray) (lit : ByteArray) (litN : USize)
    (osz : USize) (out : ByteArray) : (q : USize) → (sLL sOF sML : UInt64) → (r1 r2 r3 : USize) →
    (lp o : USize) → (left : Nat) → Except String (ByteArray × USize × USize × USize × USize × USize × USize)
  | q, _, _, _, r1, r2, r3, lp, o, 0 => .ok (out, q, r1, r2, r3, lp, o)
  | q, sLL, sOF, sML, r1, r2, r3, lp, o, left + 1 =>
    let eLL := rdu64 llT (sLL.toUSize <<< 3)
    let eOF := rdu64 ofT (sOF.toUSize <<< 3)
    let eML := rdu64 mlT (sML.toUSize <<< 3)
    -- bits extras: offset, match, literais
    let ofB := (eOF >>> 24) &&& 0xff
    let mlB := (eML >>> 24) &&& 0xff
    let llB := (eLL >>> 24) &&& 0xff
    let (xo, xm, xl) := take3 src su q ofB mlB llB
    let q := q - (ofB + mlB + llB).toUSize
    let ofv := (eOF >>> 32) + xo
    let ml := ((eML >>> 32) + xm).toUSize
    let ll := ((eLL >>> 32) + xl).toUSize
    -- offset com repetições
    let (off, r1, r2, r3) :=
      if ofv > 3 then let off := (ofv - 3).toUSize; (off, off, r1, r2)
      else
        let idx := if ll == 0 then ofv + 1 else ofv
        if idx == 1 then (r1, r1, r2, r3)
        else if idx == 2 then (r2, r2, r1, r3)
        else if idx == 3 then (r3, r3, r1, r2)
        else let off := r1 - 1; (off, off, r1, r2)
    if q < 64 then .error "zstd: stream de sequências truncado"
    else if lp + ll > litN then .error "zstd: literais insuficientes"
    else if ll > osz - o || ml > osz - o - ll then .error "zstd: saída maior que o esperado"
    else if off == 0 || off > o + ll then .error "zstd: offset inválido"
    else
      let out := seqCopy lit lp out o ll off ml
      if left == 0 then .ok (out, q, r1, r2, r3, lp + ll, o + ll + ml)
      else
        -- atualiza estados: LL, ML, OF
        let nLL := (eLL >>> 16) &&& 0xff
        let nML := (eML >>> 16) &&& 0xff
        let nOF := (eOF >>> 16) &&& 0xff
        let (yl, ym, yo) := take3 src su q nLL nML nOF
        let q := q - (nLL + nML + nOF).toUSize
        let sLL := (eLL &&& 0xffff) + yl
        let sML := (eML &&& 0xffff) + ym
        let sOF := (eOF &&& 0xffff) + yo
        if q < 64 then .error "zstd: stream de sequências truncado"
        else seqLoop src su llT ofT mlT lit litN osz out q sLL sOF sML r1 r2 r3 (lp + ll) (o + ll + ml) left

/-! ## Blocos e frames -/

/-- Seção de literais em `p`; devolve (literais, posição após a seção, estado). -/
def literals (src : ByteArray) (p e : Nat) (fs : FrameSt) : Except String (ByteArray × Nat × FrameSt) := do
  let b0 := (gb src p).toNat
  let ty := b0 &&& 3
  let sf := (b0 >>> 2) &&& 3
  if ty ≤ 1 then
    let (n, hl) := if sf == 0 || sf == 2 then (b0 >>> 3, 1)
      else if sf == 1 then ((b0 >>> 4) + ((gb src (p + 1)).toNat <<< 4), 2)
      else ((b0 >>> 4) + ((gb src (p + 1)).toNat <<< 4) + ((gb src (p + 2)).toNat <<< 12), 3)
    if ty == 0 then
      if p + hl + n > e then throw "zstd: literais raw além do bloco"
      pure (src.extract (p + hl) (p + hl + n), p + hl + n, fs)
    else
      if p + hl + 1 > e then throw "zstd: literais RLE além do bloco"
      pure (ByteArray.replicate n (gb src (p + hl)), p + hl + 1, fs)
  else
    let h := (gb src p).toNat ||| ((gb src (p + 1)).toNat <<< 8) ||| ((gb src (p + 2)).toNat <<< 16) |||
             ((gb src (p + 3)).toNat <<< 24) ||| ((gb src (p + 4)).toNat <<< 32)
    let (streams, bits, hl) := if sf == 0 then (1, 10, 3) else if sf == 1 then (4, 10, 3)
      else if sf == 2 then (4, 14, 4) else (4, 18, 5)
    let regen := (h >>> 4) &&& ((1 <<< bits) - 1)
    let csize := (h >>> (4 + bits)) &&& ((1 <<< bits) - 1)
    let start := p + hl
    let stop := start + csize
    if stop > e then throw "zstd: literais comprimidos além do bloco"
    let (huf, ds) ← if ty == 2 then readHuf src start stop
      else match fs.huf with
        | some t => pure (t, 0)
        | none => throw "zstd: literais sem árvore Huffman anterior"
    let fs := { fs with huf := some huf }
    let ds := start + ds
    let out := ByteArray.replicate regen 0
    let out ← if streams == 1 then hufDecode src huf ds stop out 0 regen
      else do
        if ds + 6 > stop then throw "zstd: tabela de saltos truncada"
        let s1 := (gb src ds).toNat ||| ((gb src (ds + 1)).toNat <<< 8)
        let s2 := (gb src (ds + 2)).toNat ||| ((gb src (ds + 3)).toNat <<< 8)
        let s3 := (gb src (ds + 4)).toNat ||| ((gb src (ds + 5)).toNat <<< 8)
        let a := ds + 6
        if a + s1 + s2 + s3 > stop then throw "zstd: streams de literais além do bloco"
        let per := (regen + 3) / 4
        if 3 * per > regen then throw "zstd: literais curtos demais para 4 streams"
        let out ← hufDecode src huf a (a + s1) out 0 per
        let out ← hufDecode src huf (a + s1) (a + s1 + s2) out per per
        let out ← hufDecode src huf (a + s1 + s2) (a + s1 + s2 + s3) out (2 * per) per
        hufDecode src huf (a + s1 + s2 + s3) stop out (3 * per) (regen - 3 * per)
    pure (out, stop, fs)

/-- Bloco comprimido `src[p, e)` → `out[o..]`. -/
def compressedBlock (src : ByteArray) (p e : Nat) (out : ByteArray) (o : Nat) (fs : FrameSt) :
    Except String (ByteArray × Nat × FrameSt) := do
  let (lit, p, fs) ← literals src p e fs
  let b0 := (gb src p).toNat
  let (nseq, p) := if b0 < 128 then (b0, p + 1)
    else if b0 < 255 then (((b0 - 128) <<< 8) + (gb src (p + 1)).toNat, p + 2)
    else ((gb src (p + 1)).toNat + ((gb src (p + 2)).toNat <<< 8) + 0x7F00, p + 3)
  if p > e then throw "zstd: cabeçalho de sequências além do bloco"
  if nseq == 0 then
    if o + lit.size > out.size then throw "zstd: saída maior que o esperado"
    pure (lit.copySlice 0 out o lit.size false, o + lit.size, fs)
  else
    let modes := (gb src p).toNat
    if modes &&& 3 != 0 then throw "zstd: bits reservados nos modos"
    let p := p + 1
    let (llT, c1) ← readSeqTab src p e 0 (modes >>> 6) fs.ll
    let (ofT, c2) ← readSeqTab src (p + c1) e 1 ((modes >>> 4) &&& 3) fs.of
    let (mlT, c3) ← readSeqTab src (p + c1 + c2) e 2 ((modes >>> 2) &&& 3) fs.ml
    let p := p + c1 + c2 + c3
    let fs := { fs with ll := some llT, of := some ofT, ml := some mlT }
    let q0 ← backInit src p e
    let su := p.toUSize
    let q := q0 - llT.al.toUSize
    let sLL := getBits src su q llT.al.toUInt64
    let q := q - ofT.al.toUSize
    let sOF := getBits src su q ofT.al.toUInt64
    let q := q - mlT.al.toUSize
    let sML := getBits src su q mlT.al.toUInt64
    if q < 64 then throw "zstd: stream de sequências truncado"
    let (out, q, r1, r2, r3, lp, o) ← seqLoop src su llT.tab ofT.tab mlT.tab lit lit.size.toUSize out.size.toUSize out
      q sLL sOF sML fs.rep1.toUSize fs.rep2.toUSize fs.rep3.toUSize 0 o.toUSize nseq
    if q != 64 then throw "zstd: stream de sequências não consumido por inteiro"
    let rest := lit.size - lp.toNat
    if o.toNat + rest > out.size then throw "zstd: saída maior que o esperado"
    let out := lit.copySlice lp.toNat out o.toNat rest false
    pure (out, o.toNat + rest, { fs with rep1 := r1.toNat, rep2 := r2.toNat, rep3 := r3.toNat })

/-- `out[o, o+n)` ← byte repetido (`v` = byte · 0x0101…). -/
def lzCopyFill (out : ByteArray) (o n : Nat) (v : UInt64) : ByteArray :=
  go out o.toUSize (o + n).toUSize (n + 1)
where
  go (out : ByteArray) (i stop : USize) : Nat → ByteArray
    | 0 => out
    | f + 1 =>
      if i + 8 ≤ stop then go (wru64 out i v) (i + 8) stop f
      else if i < stop then go (wru8 out i v.toUInt8) (i + 1) stop f
      else out

def blocks (src : ByteArray) (stop : Nat) : Nat → Nat → ByteArray → Nat → FrameSt → Except String (ByteArray × Nat × Nat)
  | 0, _, _, _, _ => .error "zstd: blocos demais"
  | fuel + 1, p, out, o, fs => do
    if p + 3 > stop then throw "zstd: cabeçalho de bloco truncado"
    let h := (gb src p).toNat ||| ((gb src (p + 1)).toNat <<< 8) ||| ((gb src (p + 2)).toNat <<< 16)
    let last := h &&& 1 == 1
    let ty := (h >>> 1) &&& 3
    let size := h >>> 3
    let p := p + 3
    let (out, o, p, fs) ← match ty with
      | 0 =>
        if p + size > stop then throw "zstd: bloco raw além do fim"
        if o + size > out.size then throw "zstd: saída maior que o esperado"
        pure (src.copySlice p out o size false, o + size, p + size, fs)
      | 1 =>
        if p + 1 > stop then throw "zstd: bloco RLE além do fim"
        if o + size > out.size then throw "zstd: saída maior que o esperado"
        let v := (gb src p).toUInt64 * 0x0101010101010101
        let out := lzCopyFill out o size v
        pure (out, o + size, p + 1, fs)
      | 2 =>
        if p + size > stop then throw "zstd: bloco comprimido além do fim"
        let (out, o, fs) ← compressedBlock src p (p + size) out o fs
        pure (out, o, p + size, fs)
      | _ => throw "zstd: tipo de bloco reservado"
    if last then pure (out, o, p) else blocks src stop fuel p out o fs

/-! ## XXH64 -/

def P1 : UInt64 := 11400714785074694791
def P2 : UInt64 := 14029467366897019727
def P3 : UInt64 := 1609587929392839161
def P4 : UInt64 := 9650029242287828579
def P5 : UInt64 := 2870177450012600261

@[inline] def rotl (x : UInt64) (r : UInt64) : UInt64 := (x <<< r) ||| (x >>> (64 - r))
@[inline] def round (acc inp : UInt64) : UInt64 := rotl (acc + inp * P2) 31 * P1
@[inline] def merge (h v : UInt64) : UInt64 := (h ^^^ round 0 v) * P1 + P4

def stripes (b : ByteArray) (i stop : USize) (v1 v2 v3 v4 : UInt64) : Nat → UInt64 × UInt64 × UInt64 × UInt64 × USize
  | 0 => (v1, v2, v3, v4, i)
  | f + 1 =>
    if i + 32 ≤ stop then
      stripes b (i + 32) stop (round v1 (rdu64 b i)) (round v2 (rdu64 b (i + 8))) (round v3 (rdu64 b (i + 16)))
        (round v4 (rdu64 b (i + 24))) f
    else (v1, v2, v3, v4, i)

def xxh64 (b : ByteArray) (start stop : Nat) : UInt64 := Id.run do
  let len := stop - start
  let mut h : UInt64 := 0
  let mut i := start
  if len ≥ 32 then
    let (v1, v2, v3, v4, j) := stripes b start.toUSize stop.toUSize (P1 + P2) P2 0 (0 - P1) (len / 32 + 1)
    h := rotl v1 1 + rotl v2 7 + rotl v3 12 + rotl v4 18
    h := merge (merge (merge (merge h v1) v2) v3) v4
    i := j.toNat
  else h := P5
  h := h + len.toUInt64
  for _ in [0:4] do
    if i + 8 ≤ stop then
      h := rotl (h ^^^ round 0 (rd64 b i)) 27 * P1 + P4
      i := i + 8
  if i + 4 ≤ stop then
    h := rotl (h ^^^ ((rd32 b i).toUInt64 * P1)) 23 * P2 + P3
    i := i + 4
  for _ in [0:4] do
    if i < stop then
      h := rotl (h ^^^ ((gb b i).toUInt64 * P5)) 11 * P1
      i := i + 1
  h := h ^^^ (h >>> 33); h := h * P2; h := h ^^^ (h >>> 29); h := h * P3; h := h ^^^ (h >>> 32)
  return h

/-- Um frame em `p`; devolve (saída, novo `o`, posição após o frame). -/
def frame (src : ByteArray) (p stop : Nat) (out : ByteArray) (o : Nat) (checkSum : Bool) :
    Except String (ByteArray × Nat × Nat) := do
  let magic := (rd32 src p).toNat
  if magic &&& 0xFFFFFFF0 == 0x184D2A50 then
    let sz := (rd32 src (p + 4)).toNat
    if p + 8 + sz > stop then throw "zstd: frame skippable além do fim"
    return (out, o, p + 8 + sz)
  if magic != 0xFD2FB528 then throw "zstd: magic inválido"
  let fhd := (gb src (p + 4)).toNat
  let fcsFlag := fhd >>> 6
  let single := (fhd >>> 5) &&& 1 == 1
  if fhd &&& 8 != 0 then throw "zstd: bit reservado no cabeçalho"
  let hasSum := (fhd >>> 2) &&& 1 == 1
  let didSize := match fhd &&& 3 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4
  let mut q := p + 5
  if !single then q := q + 1
  let mut did := 0
  for i in [0:didSize] do did := did ||| ((gb src (q + i)).toNat <<< (8 * i))
  q := q + didSize
  if did != 0 then throw "zstd: dicionários não suportados"
  let fcsSize := match fcsFlag with | 0 => if single then 1 else 0 | 1 => 2 | 2 => 4 | _ => 8
  let mut fcs := 0
  for i in [0:fcsSize] do fcs := fcs ||| ((gb src (q + i)).toNat <<< (8 * i))
  if fcsSize == 2 then fcs := fcs + 256
  q := q + fcsSize
  if q > stop then throw "zstd: cabeçalho de frame truncado"
  let (out, o', q2) ← blocks src stop (stop - q + 1) q out o {}
  if fcsSize > 0 && o' - o != fcs then throw "zstd: tamanho do conteúdo não confere"
  if hasSum then
    if q2 + 4 > stop then throw "zstd: checksum truncado"
    if checkSum && (rd32 src q2).toUInt64 != (xxh64 out o o' &&& 0xFFFFFFFF) then throw "zstd: checksum XXH64 não confere"
    return (out, o', q2 + 4)
  return (out, o', q2)

def framesLoop (src : ByteArray) (stop : Nat) (checkSum : Bool) : Nat → Nat → ByteArray → Nat → Except String ByteArray
  | 0, _, _, _ => .error "zstd: frames demais"
  | fuel + 1, p, out, o => do
    let (out, o, p) ← frame src p stop out o checkSum
    if p < stop then framesLoop src stop checkSum fuel p out o
    else if o == out.size then pure out
    else throw "zstd: saída menor que o tamanho declarado"

/-- Descomprime `src[start, stop)` (um ou mais frames) para exatamente `n` bytes. -/
def decompress (src : ByteArray) (start stop n : Nat) (checkSum : Bool := true) : Except String ByteArray :=
  let stop := min stop src.size
  framesLoop src stop checkSum (stop - start + 1) start (ByteArray.replicate n 0) 0

end Tabulean.IO.Zstd
