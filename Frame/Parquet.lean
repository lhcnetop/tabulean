import Frame.Ops
import Frame.Thrift

/-! Leitor Parquet (M2, colunas planas): footer Thrift, páginas V1/V2, PLAIN e
RLE_DICTIONARY, níveis de definição → bitmap de validade, codecs UNCOMPRESSED e SNAPPY.

Saída: buffers no layout Arrow, empacotados nas `Column`s do `Frame` (tamanhos checados
uma vez por coluna). Todas as funções são totais (sem `partial`). -/

namespace Frame.Parquet
open Thrift

/-! ## Utilidades de bytes -/

/-- Byte `i`, ou 0 além do fim (sem pânico: janelas de leitura podem passar do fim). -/
@[inline] def gb (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- `f (… (f a k) …) (n-1)`: laço por recursão de cauda (vira `goto` em C, sem alocar lista). -/
@[specialize] def loopN {α : Type} (f : α → Nat → α) (k n : Nat) (a : α) : α :=
  if k < n then loopN f (k + 1) n (f a k) else a
termination_by n - k

@[inline] def u32 (b : ByteArray) (i : Nat) : Nat :=
  (gb b i).toNat ||| ((gb b (i+1)).toNat <<< 8) ||| ((gb b (i+2)).toNat <<< 16) ||| ((gb b (i+3)).toNat <<< 24)

/-- ULEB128: (valor, nova posição). -/
def uleb (b : ByteArray) (p : Nat) : Nat × Nat := Id.run do
  let mut acc := 0
  let mut sh := 0
  let mut q := p
  for _ in [0:10] do
    let x := gb b q
    q := q + 1
    acc := acc ||| ((x &&& 0x7f).toNat <<< sh)
    if x &&& 0x80 == 0 then break
    sh := sh + 7
  return (acc, q)

/-! ## Snappy (formato de bloco), Lean puro

Saída pré-alocada (tamanho declarado no cabeçalho) e escrita por cursor: o buffer é
exclusivo, então `copySlice`/`set` acontecem in-place. Cópias para trás com offset ≥ 8
andam 8 bytes por vez (`ugetUInt64LE`/`usetUInt64LE`). -/

@[inline] def rd64 (a : ByteArray) (i : Nat) : UInt64 :=
  if h : i + 8 ≤ a.size ∧ a.size < USize.size then
    a.ugetUInt64LE (USize.ofNat i) (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else 0

@[inline] def wr64 (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.size ∧ a.size < USize.size then
    a.usetUInt64LE (USize.ofNat i) v (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else a

/-- Copia `len` bytes de `o - off` para `o` (sobreposição permitida se `off < 8`: byte a byte). -/
def backCopy (out : ByteArray) (o off len : Nat) : ByteArray :=
  if off ≥ 8 then go8 out o off 0 len else go1 out o off 0 len
where
  go8 (out : ByteArray) (o off j len : Nat) : ByteArray :=
    if j + 8 ≤ len then go8 (wr64 out (o + j) (rd64 out (o + j - off))) o off (j + 8) len
    else go1 out o off j len
  termination_by len - j
  go1 (out : ByteArray) (o off j len : Nat) : ByteArray :=
    if j < len then go1 (out.set! (o + j) (gb out (o + j - off))) o off (j + 1) len else out
  termination_by len - j

def snappyLoop (src : ByteArray) (stop : Nat) : Nat → Nat → Nat → ByteArray → Except String ByteArray
  | 0, _, _, _ => .error "snappy: combustível esgotado"
  | fuel + 1, p, o, out =>
    if p ≥ stop then (if o == out.size then .ok out else .error "snappy: saída incompleta") else
    let tag := gb src p
    let kind := tag &&& 3
    if kind == 0 then
      let l := (tag >>> 2).toNat
      let nb := if l < 60 then 0 else l - 59
      let len := if l < 60 then l + 1 else loopN (fun acc i => acc ||| ((gb src (p + 1 + i)).toNat <<< (8 * i))) 0 nb 0 + 1
      let q := p + 1 + nb
      if q + len > stop || o + len > out.size then .error "snappy: literal além do fim" else
      snappyLoop src stop fuel (q + len) (o + len) (src.copySlice q out o len false)
    else
      let len := if kind == 1 then ((tag >>> 2) &&& 7).toNat + 4 else (tag >>> 2).toNat + 1
      let off := if kind == 1 then ((tag >>> 5).toNat <<< 8) ||| (gb src (p + 1)).toNat
                 else if kind == 2 then (gb src (p + 1)).toNat ||| ((gb src (p + 2)).toNat <<< 8)
                 else u32 src (p + 1)
      let q := if kind == 1 then p + 2 else if kind == 2 then p + 3 else p + 5
      if off == 0 || off > o || o + len > out.size then .error "snappy: cópia inválida" else
      snappyLoop src stop fuel q (o + len) (backCopy out o off len)

def snappy (src : ByteArray) (start stop : Nat) : Except String ByteArray := do
  let (n, p) := uleb src start
  snappyLoop src stop (stop - p + 1) p 0 (ByteArray.replicate n 0)

def decompress (codec : Nat) (bs : ByteArray) (start stop : Nat) : Except String ByteArray :=
  match codec with
  | 0 => pure (bs.extract start stop)
  | 1 => snappy bs start stop
  | c => throw s!"codec não suportado ainda: {c} (suportados: UNCOMPRESSED, SNAPPY)"

/-! ## RLE / bit-packed hybrid -/

@[inline] def mask (bw : Nat) : UInt64 := ((1 : UInt64) <<< bw.toUInt64) - 1

/-- Valor `j` de um run bit-packed começando no byte `base`. -/
@[inline] def unpackAt (b : ByteArray) (base bw j : Nat) : UInt32 :=
  let bit := j * bw
  let o := base + bit / 8
  let w := (gb b o).toUInt64 ||| ((gb b (o+1)).toUInt64 <<< 8) ||| ((gb b (o+2)).toUInt64 <<< 16) |||
           ((gb b (o+3)).toUInt64 <<< 24) ||| ((gb b (o+4)).toUInt64 <<< 32)
  ((w >>> (bit % 8).toUInt64) &&& mask bw).toUInt32

/-- Decodifica `count` valores do hybrid em `b[p, stop)`, chamando `emit` para cada run:
`emit acc (valor RLE ou none) (início no buffer bit-packed) (quantidade)`. -/
def hybridRuns {σ : Type} (b : ByteArray) (stop bw : Nat) (emit : σ → Option UInt32 → Nat → Nat → σ) :
    (fuel p remaining : Nat) → σ → Except String σ
  | 0, _, _, _ => .error "hybrid: combustível esgotado"
  | fuel + 1, p, remaining, acc =>
    if remaining == 0 then .ok acc
    else if p ≥ stop then .error "hybrid: dados acabaram"
    else
      let (h, q) := uleb b p
      if h &&& 1 == 0 then
        let c := min (h >>> 1) remaining
        let byteW := (bw + 7) / 8
        let v := loopN (fun a i => a ||| ((gb b (q + i)).toNat <<< (8 * i))) 0 byteW 0
        hybridRuns b stop bw emit fuel (q + byteW) (remaining - c) (emit acc (some v.toUInt32) 0 c)
      else
        let groups := h >>> 1
        let c := min (groups * 8) remaining
        hybridRuns b stop bw emit fuel (q + groups * bw) (remaining - c) (emit acc none q c)

/-! ## Escrita em buffers densos -/

@[inline] def setBit (bm : ByteArray) (i : Nat) : ByteArray :=
  bm.set! (i / 8) (gb bm (i / 8) ||| ((1 : UInt8) <<< (i % 8).toUInt8))

@[inline] def popcount8 (x : UInt8) : Nat :=
  let a : UInt8 := x - ((x >>> (1 : UInt8)) &&& (0x55 : UInt8))
  let b : UInt8 := (a &&& (0x33 : UInt8)) + ((a >>> (2 : UInt8)) &&& (0x33 : UInt8))
  ((b + (b >>> (4 : UInt8))) &&& (0x0f : UInt8)).toNat

@[inline] def orByte (bm : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if v == 0 then bm else bm.set! i (gb bm i ||| v)

/-- Liga os bits `[r, stop)` (byte a byte no miolo). -/
def setRange (bm : ByteArray) (r stop : Nat) : ByteArray :=
  if r < stop then
    if r % 8 == 0 && r + 8 ≤ stop then setRange (bm.set! (r / 8) 0xff) (r + 8) stop
    else setRange (setBit bm r) (r + 1) stop
  else bm
termination_by stop - r

/-- OR de `c` bits vindos de `src[base..]` (LSB-first) nas posições `[row, row+c)`; devolve (bitmap, popcount). -/
def orBits (src : ByteArray) (base : Nat) (bm : ByteArray) (row c : Nat) : ByteArray × Nat :=
  let s := row % 8
  loopN (fun (m, pc) j =>
    let raw := gb src (base + j)
    let rem := c - 8 * j
    let v : UInt8 := if rem ≥ 8 then raw else raw &&& ((1 <<< rem.toUInt8) - 1)
    let q := row / 8 + j
    if s == 0 then (orByte m q v, pc + popcount8 v)
    else (orByte (orByte m q (v <<< s.toUInt8)) (q + 1) (v >>> (8 - s).toUInt8), pc + popcount8 v))
    0 ((c + 7) / 8) (bm, 0)

/-- Níveis de definição (maxDef = 1, bit width 1) → bits de validade nas linhas `[row0, row0+n)`.
Devolve (bitmap, nº de presentes). -/
def defsToBitmap (b : ByteArray) (p stop row0 n : Nat) (bm : ByteArray) : Except String (ByteArray × Nat) :=
  hybridRuns b stop 1 (fun (st : ByteArray × Nat × Nat) v base c =>
    let (bm, row, pres) := st
    match v with
    | some x => if x == 0 then (bm, row + c, pres) else (setRange bm row (row + c), row + c, pres + c)
    | none => let (bm', pc) := orBits b base bm row c; (bm', row + c, pres + pc))
    (stop - p + 1) p n (bm, row0, 0) |>.map fun (bm, _, pres) => (bm, pres)

/-- Copia o valor `k` (largura `w`) de `src` para a linha `row` de `dst`. -/
@[inline] def copyVal (src : ByteArray) (k : Nat) (dst : ByteArray) (row w : Nat) : ByteArray :=
  if w == 8 then W64.write dst row (W64.read src k)
  else if w == 4 then W32.write dst row (W32.read src k)
  else src.copySlice (k * w) dst (row * w) w false

structure ColMeta where
  name : String
  physType : Nat
  codec : Nat
  numValues : Nat
  dataPageOffset : Nat
  dictPageOffset : Option Nat
  totalCompressed : Nat

structure FileMeta where
  numRows : Nat
  leaves : Array (String × Nat × Nat)        -- (nome, tipo físico, repetição)
  rowGroups : Array (Nat × Array ColMeta)    -- (linhas, colunas)

def readFooter (bs : ByteArray) : Except String FileMeta := do
  let n := bs.size
  if n < 12 then throw "arquivo pequeno demais"
  if bs.extract (n - 4) n != "PAR1".toUTF8 then throw "não é Parquet (magic)"
  let flen := u32 bs (n - 8)
  let (fm, _) ← readStruct bs (n - 8 - flen)
  let schema := fm.getList 2
  let leaves := schema.foldl (init := #[]) fun acc se =>
    if (se.getNat 5).getD 0 == 0 && (se.getNat 1).isSome then
      acc.push ((se.getStr 4).getD "?", (se.getNat 1).getD 0, (se.getNat 3).getD 0)
    else acc
  let rgs := (fm.getList 4).map fun rg =>
    ((rg.getNat 3).getD 0, (rg.getList 1).filterMap fun cc => do
      let md ← cc.field 3
      let path := (md.getList 3).filterMap Val.str?
      pure { name := ".".intercalate path.toList, physType := (md.getNat 1).getD 0, codec := (md.getNat 4).getD 0,
             numValues := (md.getNat 5).getD 0, dataPageOffset := (md.getNat 9).getD 0,
             dictPageOffset := md.getNat 11, totalCompressed := (md.getNat 7).getD 0 })
  pure { numRows := (fm.getNat 3).getD 0, leaves, rowGroups := rgs }

/-- Tipo físico Parquet → DType (planos). -/
def dtypeOf : Nat → Option DType
  | 0 => some .bool | 1 => some .int32 | 2 => some .int64 | 5 => some .float64 | _ => none

def physName : Nat → String
  | 0 => "BOOLEAN" | 1 => "INT32" | 2 => "INT64" | 3 => "INT96" | 4 => "FLOAT" | 5 => "DOUBLE"
  | 6 => "BYTE_ARRAY" | 7 => "FIXED_LEN_BYTE_ARRAY" | _ => "?"

/-- Estado da decodificação de uma coluna (todas as row groups num único buffer denso). -/
structure Acc where
  vals : ByteArray     -- n * w bytes (bool: bitmap)
  valid : ByteArray    -- bitmap
  nulls : Nat := 0

@[inline] def bitAt (b : ByteArray) (i : Nat) : Bool := (gb b (i / 8) >>> (i % 8).toUInt8) &&& 1 != 0

/-- Escreve os valores presentes de uma página nas linhas válidas `[r, stop)`;
`srcIdx k` é o índice (em `src`) do k-ésimo valor presente. -/
@[specialize] def scatter (src : ByteArray) (w : Nat) (isBool : Bool) (valid : ByteArray)
    (srcIdx : Nat → Nat) (contiguous : Bool) (r stop k : Nat) (d : ByteArray) : ByteArray :=
  if r < stop then
    if contiguous && !isBool && r % 8 == 0 && r + 8 ≤ stop && gb valid (r / 8) == 0xff then
      -- 8 linhas válidas com valores consecutivos na fonte (PLAIN): um memcpy
      scatter src w isBool valid srcIdx contiguous (r + 8) stop (k + 8) (src.copySlice (srcIdx k * w) d (r * w) (8 * w) false)
    else if bitAt valid r then
      let s := srcIdx k
      let d := if isBool then (if bitAt src s then setBit d r else d) else copyVal src s d r w
      scatter src w isBool valid srcIdx contiguous (r + 1) stop (k + 1) d
    else scatter src w isBool valid srcIdx contiguous (r + 1) stop k d
  else d
termination_by stop - r

def decodeColumn (bs : ByteArray) (t : DType) (optional : Bool) (chunks : Array (Nat × ColMeta)) (total : Nat) :
    Except String Acc := do
  let w := match t with | .int32 => 4 | .bool => 0 | _ => 8
  let isBool := t == .bool
  let mut acc : Acc := { vals := ByteArray.replicate (if isBool then (total + 7) / 8 else total * w) 0,
                         valid := ByteArray.replicate ((total + 7) / 8) (if optional then 0 else 0xff) }
  let mut rowBase := 0
  for (rgRows, cm) in chunks do
    let mut pos := cm.dictPageOffset.getD cm.dataPageOffset
    let stopChunk := pos + cm.totalCompressed
    let mut dict : Option ByteArray := none
    let mut row := rowBase
    for _ in [0:cm.totalCompressed] do
      if row ≥ rowBase + rgRows || pos ≥ stopChunk then break
      let (ph, bodyStart) ← readStruct bs pos
      let csize := (ph.getNat 3).getD 0
      let bodyEnd := bodyStart + csize
      let ptype := (ph.getNat 1).getD 0
      if ptype == 2 then
        dict := some (← decompress cm.codec bs bodyStart bodyEnd)
      else if ptype == 0 || ptype == 3 then
        let (nv, pres, enc, page, vstart) ← if ptype == 0 then do
            let dh ← (ph.field 5).elim (throw "sem data_page_header") pure
            let page ← decompress cm.codec bs bodyStart bodyEnd
            let nv := (dh.getNat 1).getD 0
            -- níveis de definição (maxDef ≤ 1)
            if optional then
              let dl := u32 page 0
              let (v, pres) ← defsToBitmap page 4 (4 + dl) row nv acc.valid
              acc := { acc with valid := v, nulls := acc.nulls + (nv - pres) }
              pure (nv, pres, (dh.getNat 2).getD 0, page, 4 + dl)
            else pure (nv, nv, (dh.getNat 2).getD 0, page, 0)
          else do
            let dh ← (ph.field 8).elim (throw "sem data_page_header_v2") pure
            let nv := (dh.getNat 1).getD 0
            let dl := (dh.getNat 5).getD 0
            let rl := (dh.getNat 6).getD 0
            if rl != 0 then throw "colunas repetidas (listas) ainda não suportadas"
            let mut pres := nv
            if optional then
              let (v, p) ← defsToBitmap bs (bodyStart) (bodyStart + dl) row nv acc.valid
              pres := p
              acc := { acc with valid := v, nulls := acc.nulls + (nv - p) }
            let compressed := ((dh.field 7).bind Val.bool?).getD true
            let page ← if compressed then decompress cm.codec bs (bodyStart + dl) bodyEnd
                       else pure (bs.extract (bodyStart + dl) bodyEnd)
            pure (nv, pres, (dh.getNat 4).getD 0, page, 0)
        let dense := pres == nv    -- página sem nulos: caminhos rápidos
        match enc with
        | 0 =>  -- PLAIN
          if dense && !isBool then
            if page.size < vstart + nv * w then throw "página PLAIN truncada"
            acc := { acc with vals := page.copySlice vstart acc.vals (row * w) (nv * w) false }
          else
            let src := page.extract vstart page.size
            acc := { acc with vals := scatter src w isBool acc.valid id true row (row + nv) 0 acc.vals }
        | 2 | 8 =>  -- (PLAIN|RLE)_DICTIONARY
          let some d := dict | throw "página de dicionário ausente"
          let bw := (gb page vstart).toNat
          if bw > 32 then throw s!"bit width inválido {bw}"
          let dn := if isBool then d.size * 8 else d.size / w
          if dense && !isBool then
            -- gather direto do dicionário para as linhas [row, row+nv)
            let (vals, _, bad) ← hybridRuns page page.size bw (fun (st : ByteArray × Nat × Bool) v base c =>
                let (dst, r, bad) := st
                match v with
                | some x =>
                  if x.toNat ≥ dn then (dst, r + c, true)
                  else (loopN (fun o k => copyVal d x.toNat o (r + k) w) 0 c dst, r + c, bad)
                | none =>
                  loopN (fun (o, r, bad) k =>
                    let ix := (unpackAt page base bw k).toNat
                    if ix ≥ dn then (o, r + 1, true) else (copyVal d ix o r w, r + 1, bad)) 0 c (dst, r, bad))
              (page.size - vstart + 1) (vstart + 1) nv (acc.vals, row, false)
            if bad then throw "índice de dicionário fora do intervalo"
            acc := { acc with vals := vals }
          else
            -- índices presentes, depois scatter nas linhas válidas
            let idx ← hybridRuns page page.size bw (fun (a : Array Nat) v base c =>
                match v with
                | some x => loopN (fun a _ => a.push x.toNat) 0 c a
                | none => loopN (fun a k => a.push (unpackAt page base bw k).toNat) 0 c a)
              (page.size - vstart + 1) (vstart + 1) pres (Array.mkEmpty pres)
            if idx.any (· ≥ dn) then throw "índice de dicionário fora do intervalo"
            acc := { acc with vals := scatter d w isBool acc.valid (fun k => idx[k]!) false row (row + nv) 0 acc.vals }
        | 3 =>  -- RLE (booleanos, V2): prefixo de 4 bytes + hybrid bw=1
          if !isBool then throw "RLE só suportado para BOOLEAN"
          let len := u32 page vstart
          let bits ← hybridRuns page (vstart + 4 + len) 1 (fun (a : ByteArray × Nat) v base c =>
              match v with
              | some x => loopN (fun (m, k) _ => (if x != 0 then setBit m k else m, k + 1)) 0 c a
              | none => loopN (fun (m, k) j =>
                  (if unpackAt page base 1 j != 0 then setBit m k else m, k + 1)) 0 c a)
            (len + 1) (vstart + 4) pres (ByteArray.replicate ((nv + 7) / 8) 0, 0)
          acc := { acc with vals := scatter bits.1 w isBool acc.valid id true row (row + nv) 0 acc.vals }
        | e => throw s!"encoding de valores não suportada: {e}"
        row := row + nv
      pos := bodyEnd
    rowBase := rowBase + rgRows
  pure acc

def mkValid (n : Nat) (acc : Acc) : Except String (Option (Bitmap n)) :=
  if acc.nulls == 0 then pure none
  else if hv : acc.valid.size = (n + 7) / 8 * 1 ∧ acc.valid.size < USize.size then
    pure (some ⟨acc.valid, hv.1, hv.2⟩)
  else throw "bitmap de validade com tamanho errado"

def mkStore : (t : DType) → (n : Nat) → ByteArray → Except String (t.Store n)
  | .bool, n, b =>
    if hv : b.size = (n + 7) / 8 * 1 ∧ b.size < USize.size then pure ⟨b, hv.1, hv.2⟩
    else throw "buffer bool com tamanho errado"
  | .int32, n, b =>
    if hv : b.size = n * 4 ∧ b.size < USize.size then pure ⟨b, hv.1, hv.2⟩
    else throw "buffer int32 com tamanho errado"
  | .int64, n, b =>
    if hv : b.size = n * 8 ∧ b.size < USize.size then pure ⟨b, hv.1, hv.2⟩
    else throw "buffer int64 com tamanho errado"
  | .float64, n, b =>
    if hv : b.size = n * 8 ∧ b.size < USize.size then pure ⟨b, hv.1, hv.2⟩
    else throw "buffer float64 com tamanho errado"

/-- Empacota buffers crus numa `Column` (tamanhos checados uma vez). -/
def mkColumn (t : DType) (n : Nat) (acc : Acc) : Except String (Column t n) := do
  pure { data := ← mkStore t n acc.vals, valid := ← mkValid n acc }

/-- Valida a coluna `nm : t` no arquivo e dispara sua decodificação numa `Task`. -/
def spawnColumn (bs : ByteArray) (fm : FileMeta) (n : Nat) (nm : String) (t : DType) :
    Except String (Task (Except String Acc)) := do
  let some (_, pt, rep) := fm.leaves.find? (·.1 == nm) | throw s!"coluna '{nm}' não existe no arquivo"
  let some ft := dtypeOf pt | throw s!"coluna '{nm}': tipo físico {physName pt} ainda não suportado"
  if ft != t then throw s!"coluna '{nm}': arquivo tem {repr ft}, schema pede {repr t}"
  if rep == 2 then throw s!"coluna '{nm}': REPEATED não suportado"
  let chunks := fm.rowGroups.filterMap fun (rows, cms) => (cms.find? (·.name == nm)).map (rows, ·)
  pure (Task.spawn fun _ => decodeColumn bs t (rep == 1) chunks n)

/-- Decodifica as colunas de `σ`: todas as `Task`s são disparadas antes de esperar qualquer uma. -/
def buildCols (bs : ByteArray) (fm : FileMeta) (n : Nat) (parallel : Bool) (σ : Schema) : Except String (Cols σ n) := do
  let tasks ← σ.mapM fun (nm, t) => do
    if parallel then spawnColumn bs fm n nm t
    else let tk ← spawnColumn bs fm n nm t; pure (Task.pure tk.get)
  go σ tasks
where
  go : (σ : Schema) → List (Task (Except String Acc)) → Except String (Cols σ n)
    | [], _ => pure .nil
    | (nm, t) :: σ, tk :: tks => do
      let c ← mkColumn t n (← tk.get)
      pure (.cons nm c (← go σ tks))
    | _ :: _, [] => throw "interno: tarefas faltando"

def readBytes (σ : Schema) (bs : ByteArray) (parallel : Bool := true) : Except String (DataFrame σ) := do
  let fm ← readFooter bs
  let n := fm.numRows
  if h : n * 8 < USize.size then
    pure { nrows := n, cols := ← buildCols bs fm n parallel σ, small := h }
  else throw "arquivo grande demais para esta plataforma"

/-- Lê um arquivo Parquet num `DataFrame σ`, checando nomes e tipos contra `σ`. -/
def read (σ : Schema) (path : System.FilePath) (parallel : Bool := true) : IO (DataFrame σ) := do
  let bs ← IO.FS.readBinFile path
  match readBytes σ bs parallel with
  | .ok df => pure df
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Schema do arquivo, para escrever o tipo `σ` (útil no REPL). -/
def schemaOf (path : System.FilePath) : IO String := do
  let bs ← IO.FS.readBinFile path
  match readFooter bs with
  | .ok fm => pure <| "[" ++ ", ".intercalate (fm.leaves.toList.map fun (nm, pt, rep) =>
      match dtypeOf pt with
      | some t => s!"(\"{nm}\", .{(reprStr t).drop 13})" ++ (if rep == 1 then "" else " /- required -/")
      | none => s!"/- {nm}: {physName pt} (não suportado) -/") ++ "]"
  | .error e => throw (IO.userError e)

end Frame.Parquet
