import Frame.Ops
import Frame.Thrift
import Frame.IO.Inflate
import Frame.IO.Snappy
import Frame.IO.Kernels

/-! Leitor Parquet (colunas planas): footer Thrift, páginas V1/V2, PLAIN e
(PLAIN|RLE)_DICTIONARY, RLE para booleanos, níveis de definição → bitmap de validade,
codecs UNCOMPRESSED, SNAPPY e GZIP (Lean puro).

Tipos: BOOLEAN, INT32, INT64, INT64 TIMESTAMP(MICROS) → `timestamp`, FLOAT, DOUBLE,
BYTE_ARRAY → `utf8` (UTF-8 validado: erro se inválido).

Paralelismo: cada página de dados é uma `Task` (descompressão + decodificação para um
fragmento); o dicionário de cada row group é uma `Task` da qual as páginas dependem; cada
coluna junta seus fragmentos numa `Task` final (`Task.mapList`). Assim colunas, row groups e
páginas rodam em paralelo. Todas as funções são totais (sem `partial`). -/

namespace Frame.Parquet
open Thrift
open Frame.IO (gb rd32 rd64 wr32 wr64)

/-! ## Metadados -/

structure Leaf where
  name : String
  phys : Nat
  rep : Nat               -- 0 required, 1 optional, 2 repeated
  conv : Option Nat
  logical : Option Val
  nested : Bool

def physName : Nat → String
  | 0 => "BOOLEAN" | 1 => "INT32" | 2 => "INT64" | 3 => "INT96" | 4 => "FLOAT" | 5 => "DOUBLE"
  | 6 => "BYTE_ARRAY" | 7 => "FIXED_LEN_BYTE_ARRAY" | _ => "?"

/-- INT64 anotado como TIMESTAMP(MICROS) (lógico ou convertido)? -/
def Leaf.isTsMicros (l : Leaf) : Bool :=
  l.conv == some 10 ||
  match l.logical.bind (·.field 8) with
  | some ts => ((ts.field 2).bind (·.field 2)).isSome
  | none => false

def Leaf.dtype? (l : Leaf) : Option DType :=
  match l.phys with
  | 0 => some .bool
  | 1 => some .int32
  | 2 => some (if l.isTsMicros then .timestamp else .int64)
  | 4 => some .float32
  | 5 => some .float64
  | 6 => some .utf8
  | _ => none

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
  leaves : Array Leaf
  rowGroups : Array (Nat × Array ColMeta)    -- (linhas, colunas)

/-- Folhas do schema (percurso em profundidade com pilha de filhos restantes). -/
def schemaLeaves (els : Array Val) : Array Leaf := Id.run do
  let mut stack : List Nat := [((els[0]?.bind (·.getNat 5)).getD 0)]
  let mut acc := #[]
  for i in [1:els.size] do
    let se := els[i]!
    let nested := stack.length > 1
    let nc := (se.getNat 5).getD 0
    stack := match stack with | k :: r => (k - 1) :: r | [] => []
    if nc > 0 then stack := nc :: stack
    else
      acc := acc.push { name := (se.getStr 4).getD "?", phys := (se.getNat 1).getD 0, rep := (se.getNat 3).getD 0,
                        conv := se.getNat 6, logical := se.field 10, nested }
    for _ in [0:stack.length] do
      match stack with
      | 0 :: r => if r.isEmpty then break else stack := r
      | _ => break
  return acc

def readFooter (bs : ByteArray) : Except String FileMeta := do
  let n := bs.size
  if n < 12 then throw "arquivo pequeno demais"
  if bs.extract (n - 4) n != "PAR1".toUTF8 then throw "não é Parquet (magic)"
  let flen := (rd32 bs (n - 8)).toNat
  if flen + 12 > n then throw "footer maior que o arquivo"
  let (fm, _) ← readStruct bs (n - 8 - flen)
  let leaves := schemaLeaves (fm.getList 2)
  let rgs := (fm.getList 4).map fun rg =>
    ((rg.getNat 3).getD 0, (rg.getList 1).filterMap fun cc => do
      let md ← cc.field 3
      let path := (md.getList 3).filterMap Val.str?
      pure { name := ".".intercalate path.toList, physType := (md.getNat 1).getD 0, codec := (md.getNat 4).getD 0,
             numValues := (md.getNat 5).getD 0, dataPageOffset := (md.getNat 9).getD 0,
             dictPageOffset := md.getNat 11, totalCompressed := (md.getNat 7).getD 0 })
  pure { numRows := (fm.getNat 3).getD 0, leaves, rowGroups := rgs }

/-! ## Páginas -/

structure Page where
  v2 : Bool
  body : Nat
  csize : Nat
  usize : Nat
  nv : Nat
  enc : Nat
  dl : Nat
  rl : Nat
  compressed : Bool
  row : Nat              -- primeira linha (global)

structure DictPage where
  body : Nat
  csize : Nat
  usize : Nat
  n : Nat
  enc : Nat

structure Chunk where
  codec : Nat
  dict : Option DictPage
  pages : Array Page

/-- Varre os cabeçalhos de página de um column chunk (só Thrift; barato). -/
def scanChunk (bs : ByteArray) (cm : ColMeta) (rowBase rows : Nat) : Except String Chunk := do
  let start := match cm.dictPageOffset with
    | some d => if d > 0 && d < cm.dataPageOffset then d else cm.dataPageOffset
    | none => cm.dataPageOffset
  let stop := start + cm.totalCompressed
  if stop > bs.size then throw s!"coluna {cm.name}: chunk além do fim do arquivo"
  let mut pos := start
  let mut row := rowBase
  let mut dict : Option DictPage := none
  let mut pages : Array Page := #[]
  for _ in [0:cm.totalCompressed + 1] do
    if row ≥ rowBase + rows || pos ≥ stop then break
    let (ph, body) ← readStruct bs pos
    let csize := (ph.getNat 3).getD 0
    let usize := (ph.getNat 2).getD 0
    if body + csize > stop then throw s!"coluna {cm.name}: página além do fim do chunk"
    match (ph.getNat 1).getD 99 with
    | 2 =>
      let dh := (ph.field 7).getD (.struct #[])
      dict := some { body, csize, usize, n := (dh.getNat 1).getD 0, enc := (dh.getNat 2).getD 0 }
    | 0 =>
      let some dh := ph.field 5 | throw "sem data_page_header"
      let nv := (dh.getNat 1).getD 0
      pages := pages.push { v2 := false, body, csize, usize, nv, enc := (dh.getNat 2).getD 0, dl := 0, rl := 0,
                            compressed := true, row }
      row := row + nv
    | 3 =>
      let some dh := ph.field 8 | throw "sem data_page_header_v2"
      let nv := (dh.getNat 1).getD 0
      let dl := (dh.getNat 5).getD 0
      let rl := (dh.getNat 6).getD 0
      if dl + rl > csize then throw "níveis maiores que a página"
      pages := pages.push { v2 := true, body, csize, usize, nv, enc := (dh.getNat 4).getD 0, dl, rl,
                            compressed := ((dh.field 7).bind Val.bool?).getD true, row }
      row := row + nv
    | _ => pure ()   -- INDEX_PAGE etc.: ignora
    pos := body + csize
  if row != rowBase + rows then throw s!"coluna {cm.name}: páginas somam {row - rowBase} linhas, row group tem {rows}"
  pure { codec := cm.codec, dict, pages }

/-- Descomprime `bs[a, b)` (`n` bytes esperados). Sem compressão: devolve a fatia sem copiar. -/
def decompress (codec : Nat) (bs : ByteArray) (a b n : Nat) : Except String (ByteArray × Nat × Nat) :=
  match codec with
  | 0 => if b - a < n then .error "página sem compressão menor que o declarado" else .ok (bs, a, a + n)
  | 1 => (IO.Snappy.decompress bs a b (some n)).map fun o => (o, 0, o.size)
  | 2 => (IO.Inflate.gunzip bs a b n).map fun o => (o, 0, o.size)
  | c => .error s!"codec não suportado ainda: {c} (suportados: UNCOMPRESSED, SNAPPY, GZIP)"

/-! ## Dicionário e fragmentos -/

/-- Largura em bytes do valor físico (0 = bits ou variável). -/
def width : DType → Nat
  | .int32 | .float32 => 4
  | .int64 | .float64 | .timestamp => 8
  | _ => 0

structure Dict where
  vals : ByteArray       -- larguras fixas: n*w bytes; utf8: bytes
  offs : ByteArray       -- utf8: (n+1) offsets u32
  n : Nat

/-- Valida UTF-8: o buffer inteiro é válido e os inícios de valor são fronteiras (`bad` = falso). -/
def checkUtf8 (data : ByteArray) (bad : Bool) : Except String Unit :=
  if bad || !data.validateUTF8 then .error "BYTE_ARRAY com UTF-8 inválido" else .ok ()

def decodeDict (t : DType) (bs : ByteArray) (codec : Nat) (dp : DictPage) : Except String Dict := do
  if dp.enc != 0 && dp.enc != 2 then throw s!"encoding de dicionário não suportada: {dp.enc}"
  let (b, s, e) ← decompress codec bs dp.body (dp.body + dp.csize) dp.usize
  if t == .utf8 then
    let tot ← IO.K.plainStrTotal b e.toUInt64 s.toUInt64 0 dp.n
    let (offs, data, bad) := IO.K.plainStrs b .empty true s.toUSize 0 dp.n.toUSize 0
      (ByteArray.replicate (4 * (dp.n + 1)) 0) (ByteArray.replicate tot 0) false dp.n
    checkUtf8 data bad
    pure { vals := data, offs, n := dp.n }
  else
    let w := width t
    if w == 0 then throw "dicionário para tipo não suportado"
    if e - s < dp.n * w then throw "página de dicionário truncada"
    pure { vals := b.extract s (s + dp.n * w), offs := .empty, n := dp.n }

/-- Resultado da decodificação de uma página: `nv` linhas. -/
structure Frag where
  nv : Nat
  vals : ByteArray      -- larguras fixas: valores a partir de `voff`; bool: bits a partir do byte `voff`; utf8: dados
  voff : Nat
  offs : ByteArray      -- utf8: (nv+1) offsets em `vals`
  valid : ByteArray     -- bitmap de nv bits; vazio = sem nulos
  nulls : Nat

def decodePage (t : DType) (optional : Bool) (bs : ByteArray) (codec : Nat) (dict : Option Dict) (pg : Page) :
    Except String Frag := do
  let nv := pg.nv
  -- níveis de definição e região de valores
  let (lb, ls, le, vb, vs, ve) ← if pg.v2 then do
      let a := pg.body + pg.rl
      let (vb, vs, ve) ← if pg.compressed then
          decompress codec bs (a + pg.dl) (pg.body + pg.csize) (pg.usize - pg.dl - pg.rl)
        else pure (bs, a + pg.dl, pg.body + pg.csize)
      pure (bs, a, a + pg.dl, vb, vs, ve)
    else do
      let (b, s, e) ← decompress codec bs pg.body (pg.body + pg.csize) pg.usize
      if optional then
        let dl := (rd32 b s).toNat
        if s + 4 + dl > e then throw "níveis de definição além da página"
        pure (b, s + 4, s + 4 + dl, b, s + 4 + dl, e)
      else pure (b, s, s, b, s, e)
  let (valid, pres) ← if optional then IO.K.defLevels lb ls le nv else pure (.empty, nv)
  let nulls := nv - pres
  let valid := if nulls == 0 then .empty else valid
  let dense := nulls == 0
  let mk (vals : ByteArray) (voff : Nat) (offs : ByteArray := .empty) : Frag :=
    { nv, vals, voff, offs, valid, nulls }
  match t with
  | .bool =>
    match pg.enc with
    | 0 =>
      if (ve - vs) * 8 < pres then throw "página BOOLEAN truncada"
      if dense then pure (mk vb vs)
      else pure (mk (IO.K.expandBits vb vs.toUSize valid (ByteArray.replicate ((nv + 7) / 8) 0) 0 0 nv.toUSize nv) 0)
    | 3 =>
      let len := (rd32 vb vs).toNat
      if vs + 4 + len > ve then throw "RLE booleano além da página"
      let idx ← IO.K.indices vb (vs + 4) (vs + 4 + len) 1 pres
      let bits := IO.K.packBits idx (ByteArray.replicate ((pres + 7) / 8) 0) 0 pres.toUSize pres
      if dense then pure (mk bits 0)
      else pure (mk (IO.K.expandBits bits 0 valid (ByteArray.replicate ((nv + 7) / 8) 0) 0 0 nv.toUSize nv) 0)
    | e => throw s!"encoding {e} não suportada para BOOLEAN"
  | .utf8 =>
    let empty := ByteArray.replicate (4 * (nv + 1)) 0
    match pg.enc with
    | 0 =>
      let tot ← IO.K.plainStrTotal vb ve.toUInt64 vs.toUInt64 0 pres
      let (offs, data, bad) := IO.K.plainStrs vb valid dense vs.toUSize 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) false nv
      checkUtf8 data bad
      pure (mk data 0 offs)
    | 2 | 8 =>
      let some d := dict | throw "página de dicionário ausente"
      let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
      let tot ← IO.K.dictStrTotal d.offs d.n.toUInt64 idx 0 0 pres
      let (offs, data) := IO.K.dictStrs d.offs d.vals idx valid dense 0 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) nv
      pure (mk data 0 offs)
    | e => throw s!"encoding {e} não suportada para BYTE_ARRAY"
  | t =>
    let w := width t
    if w == 0 then throw "tipo não suportado"
    match pg.enc with
    | 0 =>
      if ve - vs < pres * w then throw "página PLAIN truncada"
      if dense then pure (mk vb vs)
      else pure (mk (IO.K.expand w.toUSize vb vs.toUSize valid (ByteArray.replicate (nv * w) 0) 0 0 nv.toUSize nv) 0)
    | 2 | 8 =>
      let some d := dict | throw "página de dicionário ausente"
      let bw := (gb vb vs).toNat
      if dense then pure (mk (← IO.K.gatherDict vb (vs + 1) ve bw d.vals d.n w nv) 0)
      else
        let idx ← IO.K.indices vb (vs + 1) ve bw pres
        pure (mk (← IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx valid (ByteArray.replicate (nv * w) 0) 0 0 nv.toUSize nv) 0)
    | e => throw s!"encoding de valores não suportada: {e}"

/-! ## Montagem da coluna -/

structure ColBufs where
  vals : ByteArray
  offs : ByteArray
  valid : Option ByteArray

def assemble (t : DType) (n : Nat) (frags : List Frag) : Except String ColBufs := do
  let anyNull := frags.any (·.nulls > 0)
  let mut valid := if anyNull then ByteArray.replicate ((n + 7) / 8) 0 else .empty
  let mut row := 0
  match t with
  | .utf8 =>
    let tot := frags.foldl (fun a f => a + (rd32 f.offs (4 * f.nv)).toNat) 0
    if tot ≥ 2 ^ 31 then throw "coluna utf8 com mais de 2 GiB (offsets int32)"
    let mut data := ByteArray.replicate tot 0
    let mut offs := ByteArray.replicate (4 * (n + 1)) 0
    let mut base := 0
    for f in frags do
      let len := (rd32 f.offs (4 * f.nv)).toNat
      data := f.vals.copySlice 0 data base len false
      offs := IO.K.shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1)
      if anyNull then
        valid := if f.nulls == 0 then IO.K.setRange valid row (row + f.nv) else IO.K.orBits f.valid 0 valid row f.nv
      base := base + len
      row := row + f.nv
    pure { vals := data, offs, valid := if anyNull then some valid else none }
  | .bool =>
    let mut out := ByteArray.replicate ((n + 7) / 8) 0
    for f in frags do
      out := IO.K.orBits f.vals f.voff out row f.nv
      if anyNull then
        valid := if f.nulls == 0 then IO.K.setRange valid row (row + f.nv) else IO.K.orBits f.valid 0 valid row f.nv
      row := row + f.nv
    pure { vals := out, offs := .empty, valid := if anyNull then some valid else none }
  | t =>
    let w := width t
    let mut out := ByteArray.replicate (n * w) 0
    for f in frags do
      out := f.vals.copySlice f.voff out (row * w) (f.nv * w) false
      if anyNull then
        valid := if f.nulls == 0 then IO.K.setRange valid row (row + f.nv) else IO.K.orBits f.valid 0 valid row f.nv
      row := row + f.nv
    pure { vals := out, offs := .empty, valid := if anyNull then some valid else none }

def mkStore : (t : DType) → (n : Nat) → ColBufs → Except String (t.Store n)
  | .bool, n, c =>
    if hv : c.vals.size = (n + 7) / 8 * 1 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer bool com tamanho errado"
  | .int32, n, c | .float32, n, c =>
    if hv : c.vals.size = n * 4 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer de 32 bits com tamanho errado"
  | .int64, n, c | .float64, n, c | .timestamp, n, c =>
    if hv : c.vals.size = n * 8 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer de 64 bits com tamanho errado"
  | .utf8, n, c =>
    if hv : c.offs.size = (n + 1) * 4 ∧ c.offs.size < USize.size then
      pure { offsets := ⟨c.offs, hv.1, hv.2⟩, data := c.vals }
    else throw "offsets utf8 com tamanho errado"

def mkColumn (t : DType) (n : Nat) (c : ColBufs) : Except String (Column t n) := do
  let valid ← match c.valid with
    | none => pure none
    | some v =>
      if hv : v.size = (n + 7) / 8 * 1 ∧ v.size < USize.size then pure (some ⟨v, hv.1, hv.2⟩)
      else throw "bitmap de validade com tamanho errado"
  pure { data := ← mkStore t n c, valid }

/-! ## Orquestração -/

@[inline] def spawnIf {α : Type} (par : Bool) (f : Unit → α) : Task α :=
  if par then Task.spawn f else Task.pure (f ())

/-- Valida a coluna `nm : t` e dispara as `Task`s de suas páginas; devolve a `Task` da coluna montada. -/
def columnTask (bs : ByteArray) (fm : FileMeta) (n : Nat) (par : Bool) (nm : String) (t : DType) :
    Except String (Task (Except String ColBufs)) := do
  let some leaf := fm.leaves.find? (·.name == nm) | throw s!"coluna '{nm}' não existe no arquivo"
  if leaf.nested then throw s!"coluna '{nm}': colunas aninhadas não suportadas"
  if leaf.rep == 2 then throw s!"coluna '{nm}': REPEATED não suportado"
  let some ft := leaf.dtype? | throw s!"coluna '{nm}': tipo físico {physName leaf.phys} ainda não suportado"
  if ft != t then throw s!"coluna '{nm}': arquivo tem {repr ft}, schema pede {repr t}"
  let optional := leaf.rep == 1
  let mut tasks : Array (Task (Except String Frag)) := #[]
  let mut rowBase := 0
  for (rows, cms) in fm.rowGroups do
    let some cm := cms.find? (·.name == nm) | throw s!"coluna '{nm}' ausente num row group"
    let ch ← scanChunk bs cm rowBase rows
    let dictT : Task (Except String (Option Dict)) := match ch.dict with
      | none => Task.pure (.ok none)
      | some dp => spawnIf par fun _ => (decodeDict t bs ch.codec dp).map some
    for pg in ch.pages do
      let job (d : Except String (Option Dict)) : Except String Frag := do
        decodePage t optional bs ch.codec (← d) pg
      tasks := tasks.push (if par then dictT.bind fun d => Task.spawn fun _ => job d else Task.pure (job dictT.get))
    rowBase := rowBase + rows
  let finish (rs : List (Except String Frag)) : Except String ColBufs := do
    assemble t n (← rs.mapM id)
  pure (if par then Task.mapList finish tasks.toList else Task.pure (finish (tasks.toList.map Task.get)))

/-- Decodifica as colunas de `σ`: todas as `Task`s são disparadas antes de esperar qualquer uma. -/
def buildCols (bs : ByteArray) (fm : FileMeta) (n : Nat) (parallel : Bool) (σ : Schema) : Except String (Cols σ n) := do
  let tasks ← σ.mapM fun (nm, t) => columnTask bs fm n parallel nm t
  go σ tasks
where
  go : (σ : Schema) → List (Task (Except String ColBufs)) → Except String (Cols σ n)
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
  | .ok fm => pure <| "[" ++ ", ".intercalate (fm.leaves.toList.map fun l =>
      match l.dtype? with
      | some t => s!"(\"{l.name}\", .{(reprStr t).drop 13})" ++ (if l.rep == 1 then "" else " /- required -/")
      | none => s!"/- {l.name}: {physName l.phys} (não suportado) -/") ++ "]"
  | .error e => throw (IO.userError e)

end Frame.Parquet
