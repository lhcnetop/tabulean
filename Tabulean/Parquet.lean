import Tabulean.Ops
import Tabulean.Thrift
import Tabulean.IO.Inflate
import Tabulean.IO.Snappy
import Tabulean.IO.Zstd
import Tabulean.IO.Kernels
import Tabulean.IO.Delta
import Tabulean.IO.Split
import Tabulean.IO.Narrow
import Tabulean.Proof.TextPages

/-! Leitor Parquet (colunas planas): footer Thrift, páginas V1/V2, PLAIN e
(PLAIN|RLE)_DICTIONARY, RLE para booleanos, níveis de definição → bitmap de validade,
codecs UNCOMPRESSED, SNAPPY, GZIP e ZSTD (Lean puro).

Tipos: BOOLEAN, INT32, INT64, INT64 TIMESTAMP → `timestampMs`, `timestamp` (µs) ou `timestampNs`, INT64 TIME → `time`, DECIMAL de até 18 dígitos (INT32, INT64 ou
FIXED_LEN_BYTE_ARRAY) → `decimal`, FLOAT, DOUBLE,
BYTE_ARRAY → `utf8` (UTF-8 validado: erro se inválido).

Paralelismo: cada página de dados é uma `Task` (descompressão + decodificação para um
fragmento); o dicionário de cada row group é uma `Task` da qual as páginas dependem; cada
coluna junta seus fragmentos numa `Task` final (`Task.mapList`). Assim colunas, row groups e
páginas rodam em paralelo. Todas as funções são totais (sem `partial`). -/

namespace Tabulean.Parquet
open Thrift
open Tabulean.IO (gb rd32 rd64 wr32 wr64)

/-! ## Metadados -/

structure Leaf where
  name : String
  phys : Nat
  rep : Nat               -- 0 required, 1 optional, 2 repeated
  conv : Option Nat
  logical : Option Val
  nested : Bool
  /-- Precisão e escala da anotação antiga de DECIMAL. -/
  prec : Nat := 0
  scale : Nat := 0
  /-- O rodapé declara a ordem do tipo (`column_orders` = `TypeDefinedOrder`): só assim
  `min_value`/`max_value` têm significado definido. -/
  typeOrder : Bool := false

def physName : Nat → String
  | 0 => "BOOLEAN" | 1 => "INT32" | 2 => "INT64" | 3 => "INT96" | 4 => "FLOAT" | 5 => "DOUBLE"
  | 6 => "BYTE_ARRAY" | 7 => "FIXED_LEN_BYTE_ARRAY" | _ => "?"

/-- O que a anotação de uma coluna diz que os valores físicos são. -/
inductive Annot where
  | none
  /-- Texto: STRING, ENUM ou JSON. -/
  | text
  | int (bits : Nat) (signed : Bool)
  | tsMillis | tsMicros | tsNanos
  | timeMicros | timeNanos
  /-- Dias desde 1970-01-01. -/
  | date
  /-- `p` dígitos, `s` deles depois da vírgula. -/
  | decimal (p s : Nat)
  /-- Coluna só de nulos, sem tipo. -/
  | unknown
  /-- Tipo que a biblioteca não representa, com o nome para a mensagem de erro. -/
  | other (name : String)
  deriving BEq, Repr

/-- Anotação antiga (`ConvertedType`). -/
def convAnnot : Nat → Annot
  | 0 | 4 | 19 => .text
  | 9 => .tsMillis | 10 => .tsMicros
  | 11 => .int 8 false | 12 => .int 16 false | 13 => .int 32 false | 14 => .int 64 false
  | 15 => .int 8 true | 16 => .int 16 true | 17 => .int 32 true | 18 => .int 64 true
  | 1 | 2 => .other "MAP" | 3 => .other "LIST" | 5 => .other "DECIMAL" | 6 => .date
  | 7 => .other "TIME em milissegundos" | 8 => .timeMicros
  | 20 => .other "BSON" | 21 => .other "INTERVAL"
  | k => .other s!"anotação desconhecida ({k})"

/-- Unidade de um TIME que o leitor recusa, como aparece na mensagem. -/
def unitName (v : Val) : String :=
  match v.field 2 with
  | some u => if (u.field 1).isSome then "milissegundos" else "unidade desconhecida"
  | none => "unidade desconhecida"

/-- Anotação nova (`LogicalType`, uma união: só um campo presente). -/
def logicalAnnot (v : Val) : Annot :=
  let has (k : Nat) : Bool := (v.field k).isSome
  if has 1 || has 4 || has 12 then .text
  else if let some t := v.field 8 then
    let unit (k : Nat) : Bool := ((t.field 2).bind (·.field k)).isSome
    if unit 2 then .tsMicros else if unit 1 then .tsMillis else if unit 3 then .tsNanos else .other "TIMESTAMP em unidade desconhecida"
  else if let some i := v.field 10 then
    match i.getNat 1, (i.field 2).bind Val.bool? with
    | some b, some s => .int b s
    | _, _ => .other "INTEGER incompleto"
  else if has 11 then .unknown
  else if let some d := v.field 5 then .decimal ((d.getNat 2).getD 0) ((d.getNat 1).getD 0)
  else if has 6 then .date
  else if let some t := v.field 7 then
    let unit (k : Nat) : Bool := ((t.field 2).bind (·.field k)).isSome
    if unit 2 then .timeMicros else if unit 3 then .timeNanos else .other s!"TIME em {unitName t}"
  else if has 2 then .other "MAP" else if has 3 then .other "LIST" else if has 13 then .other "BSON"
  else if has 14 then .other "UUID" else if has 15 then .other "FLOAT16"
  else .other "anotação desconhecida"

/-- A anotação que vale: a nova, se houver; senão a antiga. -/
def Leaf.annot (l : Leaf) : Annot :=
  match l.logical with
  | some v => logicalAnnot v
  | none => match l.conv with
    | some 5 => .decimal l.prec l.scale
    | some c => convAnnot c
    | none => .none

/-- Tipo com que a coluna é lida. Lista de permissão: só os pares (tipo físico, anotação) em que o
valor lido é o valor gravado; em TIME de microssegundos, o mesmo valor em nanossegundos (`toNanos`). O resto
(DECIMAL de mais de 18 dígitos, TIME em milissegundos, …) é `none`, e o leitor recusa a
coluna em vez de devolver o número cru. -/
def Leaf.dtype? (l : Leaf) : Option DType :=
  match l.phys, l.annot with
  | 1, .decimal p s => if h : Decimal.Ok p s ∧ p ≤ 9 then some (.decimal p s h.1) else none
  | 2, .decimal p s | 7, .decimal p s => if h : Decimal.Ok p s then some (.decimal p s h) else none
  | 0, .none | 0, .unknown => some .bool
  | 1, .none | 1, .unknown => some .int32
  | 1, .int b s =>
    if b == 8 then some (if s then .int8 else .uint8)
    else if b == 16 then some (if s then .int16 else .uint16)
    else if s || b < 32 then some .int32 else if b == 32 then some .uint32 else none
  | 1, .date => some .date
  | 2, .none | 2, .unknown => some .int64
  | 2, .int b s => if s || b < 64 then some .int64 else if b == 64 then some .uint64 else none
  | 2, .tsMicros => some .timestamp
  | 2, .tsMillis => some .timestampMs
  | 2, .tsNanos => some .timestampNs
  | 2, .timeMicros | 2, .timeNanos => some .time
  | 4, .none | 4, .unknown => some .float32
  | 5, .none | 5, .unknown => some .float64
  | 6, .none | 6, .text | 6, .unknown => some .utf8
  | _, _ => none

/-- O leitor sabe ler com o tipo `t` uma coluna de tipo `ft`? Inteiros de 8 e 16 bits também se leem como `int32`, sem perda. -/
def readsAs (ft t : DType) : Bool := ft == t || (t == .int32 && ft matches .int8 | .int16 | .uint8 | .uint16)

/-- Tipo da coluna no arquivo, para mensagens: `INT64 com DECIMAL(10, 2)`. -/
def Leaf.typeName (l : Leaf) : String :=
  physName l.phys ++ match l.annot with
    | .none => ""
    | .text => " com texto"
    | .int b s => s!" com inteiro {if s then "com" else "sem"} sinal de {b} bits"
    | .tsMillis => " com TIMESTAMP em milissegundos"
    | .tsMicros => " com TIMESTAMP em microssegundos"
    | .tsNanos => " com TIMESTAMP em nanossegundos"
    | .timeMicros => " com TIME em microssegundos"
    | .timeNanos => " com TIME em nanossegundos"
    | .date => " com DATE"
    | .decimal p s => s!" com DECIMAL({p}, {s})"
    | .unknown => " com tipo nulo"
    | .other n => s!" com {n}"

/-- Estatísticas de um column chunk como estão no rodapé. Os campos antigos (`min`/`max`, 1 e 2)
são ignorados de propósito: a ordem deles não era definida. Interpretação por tipo em
`Tabulean.IO.ParquetScan`. -/
structure RawStats where
  nullCount : Option Int := none
  min : Option ByteArray := none     -- min_value (6)
  max : Option ByteArray := none     -- max_value (5)
  deriving Inhabited

structure ColMeta where
  name : String
  physType : Nat
  codec : Nat
  numValues : Nat
  dataPageOffset : Nat
  dictPageOffset : Option Nat
  totalCompressed : Nat
  stats : RawStats := {}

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
                        conv := se.getNat 6, logical := se.field 10, nested, prec := (se.getNat 8).getD 0, scale := (se.getNat 7).getD 0 }
    for _ in [0:stack.length] do
      match stack with
      | 0 :: r => if r.isEmpty then break else stack := r
      | _ => break
  return acc

/-- `Statistics` (campo 12 de `ColumnMetaData`); ausente = nada conhecido. -/
def rawStats (md : Val) : RawStats :=
  match md.field 12 with
  | some st => { nullCount := st.getInt 3, min := (st.field 6).bind Val.bin?, max := (st.field 5).bind Val.bin? }
  | none => {}

/-- Metadados de um column chunk. -/
def colMetaOf (cc : Val) : Option ColMeta := do
  let md ← cc.field 3
  let path := (md.getList 3).filterMap Val.str?
  pure { name := ".".intercalate path.toList, physType := (md.getNat 1).getD 0, codec := (md.getNat 4).getD 0,
         numValues := (md.getNat 5).getD 0, dataPageOffset := (md.getNat 9).getD 0,
         dictPageOffset := md.getNat 11, totalCompressed := (md.getNat 7).getD 0,
         stats := rawStats md }

/-- Linhas e colunas de um row group. -/
def groupMetaOf (rg : Val) : Nat × Array ColMeta := ((rg.getNat 3).getD 0, (rg.getList 1).filterMap colMetaOf)

/-- O que o leitor usa do `FileMetaData` já decodificado. -/
def fileMetaOf (fm : Val) : FileMeta :=
  let orders := (fm.getList 7).map fun o => (o.field 1).isSome
  { numRows := (fm.getNat 3).getD 0
    leaves := (schemaLeaves (fm.getList 2)).mapIdx fun i l => { l with typeOrder := orders.getD i false }
    rowGroups := (fm.getList 4).map groupMetaOf }

def readFooter (bs : ByteArray) : Except String FileMeta := do
  let n := bs.size
  if n < 12 then throw "arquivo pequeno demais"
  if bs.extract (n - 4) n != "PAR1".toUTF8 then throw "não é Parquet (magic)"
  let flen := (rd32 bs (n - 8)).toNat
  if flen + 12 > n then throw "footer maior que o arquivo"
  let (fm, _) ← readStruct bs (n - 8 - flen)
  pure (fileMetaOf fm)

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

/-- Encoding que o leitor dá às páginas PLAIN de FIXED_LEN_BYTE_ARRAY: inteiros *big-endian*. Não cabe num cabeçalho de página, e por isso
não se confunde com a de um arquivo. -/
def encBig : Nat := 2 ^ 64
/-- O mesmo para BYTE_STREAM_SPLIT. -/
def encBigSplit : Nat := 2 ^ 64 + 1

/-- A encoding de uma página de dados, para o leitor. -/
def pageEnc (phys enc : Nat) : Nat := if phys = 7 then (if enc = 0 then encBig else if enc = 9 then encBigSplit else enc) else enc

/-- A encoding de uma página de dicionário, para o leitor. -/
def dictEnc (phys enc : Nat) : Nat := if phys = 7 then (if enc = 0 ∨ enc = 2 then encBig else enc) else enc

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
      dict := some { body, csize, usize, n := (dh.getNat 1).getD 0, enc := dictEnc cm.physType ((dh.getNat 2).getD 0) }
    | 0 =>
      let some dh := ph.field 5 | throw "sem data_page_header"
      let nv := (dh.getNat 1).getD 0
      pages := pages.push { v2 := false, body, csize, usize, nv, enc := pageEnc cm.physType ((dh.getNat 2).getD 0), dl := 0, rl := 0,
                            compressed := true, row }
      row := row + nv
    | 3 =>
      let some dh := ph.field 8 | throw "sem data_page_header_v2"
      let nv := (dh.getNat 1).getD 0
      let dl := (dh.getNat 5).getD 0
      let rl := (dh.getNat 6).getD 0
      if dl + rl > csize then throw "níveis maiores que a página"
      pages := pages.push { v2 := true, body, csize, usize, nv, enc := pageEnc cm.physType ((dh.getNat 4).getD 0), dl, rl,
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
  | 6 =>
    -- numa cópia da página: assim a leitura não depende do que vem depois dela no arquivo
    let z := bs.extract a b
    (IO.Zstd.decompress z 0 z.size n).map fun o => (o, 0, o.size)
  | c => .error s!"codec não suportado ainda: {c} (suportados: UNCOMPRESSED, SNAPPY, GZIP, ZSTD)"

/-! ## Dicionário e fragmentos -/

/-- Largura em bytes do valor no arquivo (0 = bits ou variável): inteiros de 8 e 16 bits ocupam 4 (`mkStore`). Um decimal conta como 8 (`fullWidth`). -/
def width (t : DType) : Nat :=
  match t.prim with
  | .int8 | .int16 | .uint8 | .uint16 | .uint32 | .int32 | .float32 => 4
  | .int64 | .uint64 | .float64 => 8
  | _ => 0

structure Dict where
  vals : ByteArray       -- larguras fixas: n*w bytes; utf8: bytes
  offs : ByteArray       -- utf8: (n+1) offsets u32
  n : Nat
  /-- O que já se conferiu dos textos. -/
  facts : DictFacts offs vals n := .unknown

/-- Valida UTF-8: o buffer inteiro é válido e os inícios de valor são fronteiras (`bad` = falso). -/
def checkUtf8 (data : ByteArray) (bad : Bool) : Except String Unit :=
  if bad || !data.validateUTF8 then .error "BYTE_ARRAY com UTF-8 inválido" else .ok ()

theorem checkUtf8_ok {b : ByteArray} {bad : Bool} {u : Unit} (h : checkUtf8 b bad = .ok u) : bad = false ∧ b.IsValidUTF8 := by
  unfold checkUtf8 at h
  split at h
  · cases h
  · rename_i c
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at c
    exact ⟨c.1, ByteArray.validateUTF8_eq_true_iff.1 c.2⟩

/-- `checkUtf8`, com a prova do que ele conferiu. -/
def checkedUtf8 (data : ByteArray) (bad : Bool) : Except String (PLift data.IsValidUTF8) :=
  match h : checkUtf8 data bad with
  | .error e => .error e
  | .ok _ => .ok ⟨(checkUtf8_ok h).2⟩

theorem checkedUtf8_ok {b : ByteArray} {bad : Bool} {u : PLift b.IsValidUTF8} (h : checkedUtf8 b bad = .ok u) : checkUtf8 b bad = .ok () := by
  unfold checkedUtf8 at h
  split at h
  · cases h
  · assumption

theorem checkedUtf8_eq {b : ByteArray} {bad : Bool} (h : checkUtf8 b bad = .ok ()) : ∃ hv, checkedUtf8 b bad = .ok ⟨hv⟩ := by
  refine ⟨(checkUtf8_ok h).2, ?_⟩
  unfold checkedUtf8
  split
  · rename_i e; rw [h] at e; cases e
  · rfl

/-- Offsets de texto têm 32 bits: com mais bytes que isso eles dariam a volta, e as linhas sairiam trocadas. -/
def checkStrTotal (tot : Nat) : Except String Unit :=
  if tot ≥ 2 ^ 31 then .error "coluna utf8 com mais de 2 GiB (offsets int32)" else .ok ()

/-- Os valores de texto `b[s, e)` estão dentro do buffer, e as contas de posição não dão a volta. -/
def checkStrRange (b : ByteArray) (s e : Nat) : Except String Unit :=
  if s ≤ e ∧ e ≤ b.size ∧ b.size < 2 ^ 62 ∧ b.size < USize.size then .ok () else .error "página de texto além do fim do buffer"

/-- Mais valores do que isso numa página só não cabem em offsets de 32 bits (o formato guarda a contagem num `i32`). -/
def checkStrCount (n : Nat) : Except String Unit :=
  if n ≥ 2 ^ 31 ∨ n * 8 ≥ USize.size then .error "página de texto com valores demais" else .ok ()

/-- Offsets e bytes de uma página de texto montada sem outra garantia: as `n` linhas cobrem `data` e são UTF-8 válido. -/
def checkTextRows (offs data : ByteArray) (n : Nat) : Except String Unit :=
  if offs.size = 4 * (n + 1) ∧ data.size < USize.size ∧ rd32 offs 0 = 0 ∧ IO.K.textRows offs data data.size.toUInt32 1 0 n then checkUtf8 data false
  else .error "BYTE_ARRAY com UTF-8 inválido"

/-- Os `n` valores de `b[s, e)` em 8 bytes, se `t` é decimal e o arquivo os guarda em 4 bytes (INT32) ou *big-endian*; senão, como vieram.
O tamanho diz se são 4 ou 8 bytes. -/
def fullWidth (t : DType) (enc n : Nat) (b : ByteArray) (s e : Nat) : Except String (Nat × ByteArray × Nat × Nat) :=
  if enc < encBig then
    if t matches .decimal .. then
      if e - s < n * 8 ∧ e - s = n * 4 ∧ e ≤ b.size ∧ b.size < USize.size then .ok (0, IO.K.widen4 b s n, 0, n * 8) else .ok (enc, b, s, e)
    else .ok (enc, b, s, e)
  else if n = 0 then .ok (0, .empty, 0, 0)
  else
    let k := (e - s) / n
    if !(t matches .decimal ..) ∨ e - s ≠ n * k ∨ e > b.size ∨ b.size ≥ USize.size then .error "página DECIMAL com tamanho errado"
    else (if enc = encBig then IO.K.bigEndian b s n k else IO.K.bigEndian (IO.K.unsplitAny b s n k) 0 n k).map fun v => (0, v, 0, v.size)

def decodeDict (t : DType) (bs : ByteArray) (codec : Nat) (dp : DictPage) : Except String Dict := do
  if dp.enc != 0 && dp.enc != 2 && dp.enc != encBig then throw s!"encoding de dicionário não suportada: {dp.enc}"
  let (b, s, e) ← decompress codec bs dp.body (dp.body + dp.csize) dp.usize
  if t == .utf8 then
    checkStrCount dp.n
    checkStrRange b s e
    let tot ← IO.K.plainStrTotal b e.toUInt64 s.toUInt64 0 dp.n
    checkStrTotal tot
    let (offs, data, bad) := IO.K.plainStrs b .empty true s.toUSize 0 dp.n.toUSize 0
      (ByteArray.replicate (4 * (dp.n + 1)) 0) (ByteArray.replicate (tot + 8) 0) false dp.n
    -- 8 bytes de folga (zeros, UTF-8 válido): `copyBytes` lê sempre uma palavra inteira do
    -- dicionário; sem a folga, dicionários pequenos caíam na leitura byte a byte em toda linha.
    -- o último valor curto, copiado em palavra inteira, deixa na folga bytes de depois da página
    let data := wr64 data tot 0
    let hv ← checkedUtf8 data bad
    pure { vals := data, offs, n := dp.n, facts := .of offs data dp.n hv.down }
  else
    let w := width t
    if w == 0 then throw "dicionário para tipo não suportado"
    let (_, b, s, e) ← fullWidth t dp.enc dp.n b s e
    if e - s < dp.n * w then throw "página de dicionário truncada"
    pure { vals := b.extract s (s + dp.n * w), offs := .empty, n := dp.n }

/-- Página descomprimida: níveis de definição em `lb[ls, le)`, valores em `vb[vs, ve)`. -/
structure PageBuf where
  lb : ByteArray
  ls : Nat
  le : Nat
  vb : ByteArray
  vs : Nat
  ve : Nat

def pageBuf (optional : Bool) (bs : ByteArray) (codec : Nat) (pg : Page) : Except String PageBuf := do
  if pg.v2 then
    let a := pg.body + pg.rl
    let (vb, vs, ve) ← if pg.compressed then
        decompress codec bs (a + pg.dl) (pg.body + pg.csize) (pg.usize - pg.dl - pg.rl)
      else pure (bs, a + pg.dl, pg.body + pg.csize)
    pure { lb := bs, ls := a, le := a + pg.dl, vb, vs, ve }
  else
    let (b, s, e) ← decompress codec bs pg.body (pg.body + pg.csize) pg.usize
    if optional then
      let dl := (rd32 b s).toNat
      if s + 4 + dl > e then throw "níveis de definição além da página"
      pure { lb := b, ls := s + 4, le := s + 4 + dl, vb := b, vs := s + 4 + dl, ve := e }
    else pure { lb := b, ls := s, le := s, vb := b, vs := s, ve := e }

/-- Converte para PLAIN os encodings que não são nem PLAIN nem dicionário: devolve a encoding a seguir e onde estão os valores
(`b[s, e)`). O que não é para converter passa como veio, e quem chama decide. `pres` é o número de valores não nulos. -/
def asPlain (t : DType) (enc pres : Nat) (b : ByteArray) (s e : Nat) : Except String (Nat × ByteArray × Nat × Nat) :=
  match enc, t.prim with
  | 9, .int64 =>
    if (t matches .decimal ..) && (e - s == pres * 4) then
      (IO.K.unsplit b s e pres 4).map fun v => (0, IO.K.widen4 v 0 pres, 0, pres * 8)
    else (IO.K.unsplit b s e pres 8).map fun v => (0, v, 0, v.size)
  | 5, .int8 | 5, .int16 | 5, .uint8 | 5, .uint16 | 5, .uint32 | 5, .uint64 | 5, .int32 | 5, .int64 =>
    -- página sem valor nenhum: nem todo escritor grava o cabeçalho
    if pres == 0 then .ok (0, .empty, 0, 0)
    else (IO.K.deltaInts b s e pres (width t)).map fun v => (0, v.1, 0, v.1.size)
  | 9, .float32 | 9, .float64 | 9, .int8 | 9, .int16 | 9, .uint8 | 9, .uint16 | 9, .uint32 | 9, .uint64 | 9, .int32 =>
    (IO.K.unsplit b s e pres (width t)).map fun v => (0, v, 0, v.size)
  | 2, _ | 8, _ => .ok (enc, b, s, e)
  | _, .int64 => fullWidth t enc pres b s e
  | _, _ => .ok (enc, b, s, e)

/-- Estado da coluna sendo montada (larguras fixas e bool escrevem direto no buffer final). -/
structure ColState where
  vals : ByteArray
  valid : ByteArray      -- n bits (só se a coluna é opcional)
  nulls : Nat

/-- Decodifica uma página (tipo de largura fixa ou bool) direto nas linhas `[row, row+nv)`. -/
def decodeInto (t : DType) (optional : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) (row : Nat)
    (st : ColState) : Except String ColState := do
  let ⟨stVals, stValid, stNulls⟩ := st   -- desmonta: os buffers ficam exclusivos (escrita in-place)
  let nv := pg.nv
  let (pv, pres) ← if optional then IO.K.defLevels pb.lb pb.ls pb.le nv else pure (.empty, nv)
  let dense := pres == nv
  let valid := if !optional then stValid
    else if dense then IO.K.setRange stValid row (row + nv) else IO.K.orBits pv 0 stValid row nv
  let nulls := stNulls + (nv - pres)
  let (enc, vb, vs, ve) ← asPlain t pg.enc pres pb.vb pb.vs pb.ve
  let vals ← match t with
  | .bool =>
    let bits ← match enc with
      | 0 => do
        if (ve - vs) * 8 < pres || ve > vb.size || vb.size ≥ USize.size then throw "página BOOLEAN truncada"
        pure (vb, vs)
      | 3 => do
        let len := (rd32 vb vs).toNat
        if vs + 4 + len > ve then throw "RLE booleano além da página"
        let idx ← IO.K.indices vb (vs + 4) (vs + 4 + len) 1 pres
        pure (IO.K.packBits idx (ByteArray.replicate ((pres + 7) / 8) 0) 0 pres.toUSize pres, 0)
      | e => throw s!"encoding {e} não suportada para BOOLEAN"
    if dense then pure (IO.K.orBits bits.1 bits.2 stVals row nv)
    else
      let loc := IO.K.expandBits bits.1 bits.2.toUSize pv (ByteArray.replicate ((nv + 7) / 8) 0) 0 0 nv.toUSize nv
      pure (IO.K.orBits loc 0 stVals row nv)
  | t =>
    let w := width t
    if w == 0 then throw "tipo não suportado"
    match enc with
    | 0 =>
      if ve - vs < pres * w then throw "página PLAIN truncada"
      if dense then pure (vb.copySlice vs stVals (row * w) (nv * w) false)
      else pure (IO.K.expand w.toUSize vb vs.toUSize pv stVals (row * w).toUSize 0 0 nv.toUSize nv)
    | 2 | 8 =>
      let some d := dict | throw "página de dicionário ausente"
      let bw := (gb vb vs).toNat
      if dense then IO.K.gatherDict vb (vs + 1) ve bw d.vals d.n w stVals row nv
      else
        let idx ← IO.K.indices vb (vs + 1) ve bw pres
        IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv stVals (row * w).toUSize 0 0 nv.toUSize nv
    | e => throw s!"encoding de valores não suportada: {e}"
  pure { vals, valid, nulls }

/-- Strings: cada página vira um fragmento (offsets + dados); a montagem concatena. -/
structure Frag where
  nv : Nat
  vals : ByteArray      -- dados
  offs : ByteArray      -- (nv+1) offsets em `vals`
  valid : ByteArray     -- bitmap de nv bits; vazio = sem nulos
  nulls : Nat
  /-- O que já se conferiu dos textos. -/
  facts : TextFacts vals := .unknown

/-- Um fragmento de que ainda nada se anotou. -/
abbrev Frag.raw (nv : Nat) (vals offs valid : ByteArray) (nulls : Nat) : Frag := { nv, vals, offs, valid, nulls }

/-- Uma página de texto, conferida; o que se conferiu fica escrito em `decodeStrPage`. -/
def decodeStrRaw (optional : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) : Except String Frag := do
  let nv := pg.nv
  checkStrCount nv
  let (valid, pres) ← if optional then IO.K.defLevels pb.lb pb.ls pb.le nv else pure (.empty, nv)
  let nulls := nv - pres
  let valid := if nulls == 0 then .empty else valid
  let dense := nulls == 0
  let (vb, vs, ve) := (pb.vb, pb.vs, pb.ve)
  let empty := ByteArray.replicate (4 * (nv + 1)) 0
  match pg.enc with
  | 0 =>
    checkStrRange vb vs ve
    let tot ← IO.K.plainStrTotal vb ve.toUInt64 vs.toUInt64 0 pres
    checkStrTotal tot
    let (offs, data, bad) := IO.K.plainStrs vb valid dense vs.toUSize 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) false nv
    checkUtf8 data bad
    pure (.raw nv data offs valid nulls)
  | 2 | 8 =>
    let some d := dict | throw "página de dicionário ausente"
    let bw := (gb vb vs).toNat
    let idx ← IO.K.indices vb (vs + 1) ve bw pres
    -- índices que ocupam menos da metade do que ocupariam sem RLE: quase tudo é valor repetido
    let runs := (ve - vs) * 16 < pres * bw
    let tot ← IO.K.dictTotF runs d.offs d.n.toUInt64 idx pres
    checkStrTotal tot
    let (offs, data) := IO.K.dictStrsF runs d.offs d.vals idx valid dense nv tot
    pure (.raw nv data offs valid nulls)
  | 6 | 7 =>
    let (lens, data) ← IO.K.deltaText (pg.enc == 7) vb vs ve pres
    checkStrTotal data.size
    let offs := IO.K.lenOffs lens valid dense 0 0 0 empty nv
    checkTextRows offs data nv
    pure (.raw nv data offs valid nulls)
  | e => throw s!"encoding {e} não suportada para BYTE_ARRAY"

/-! ## O que a leitura de uma página já conferiu

Os bytes de uma página aceita são UTF-8 válido (`decodeStrRaw_utf8`), ou são cópias de valores do dicionário (`decodeStrRaw_dict`). Com isso `decodeStrPage` anota o que se
sabe do texto sem ler os bytes de novo para validar. Uma linha nula não tem bytes, então não atrapalha. -/

section
open Tabulean.IO.K Tabulean.IO.Snappy

/-- Os níveis de uma página. -/
def pageLevels (optional : Bool) (pb : PageBuf) (nv : Nat) : Except String (ByteArray × Nat) :=
  if optional then IO.K.defLevels pb.lb pb.ls pb.le nv else pure (.empty, nv)

theorem pageLevels_le {optional : Bool} {pb : PageBuf} {nv : Nat} {pv : ByteArray} {pres : Nat}
    (h : pageLevels optional pb nv = .ok (pv, pres)) : pres ≤ nv ∧ pv.size ≤ (nv + 7) / 8 := by
  unfold pageLevels at h
  cases optional
  · cases h; exact ⟨Nat.le_refl _, by simp⟩
  · simp only [↓reduceIte] at h
    unfold IO.K.defLevels at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h
      refine ⟨?_, by simp; omega⟩
      rw [popcount_eq]; exact cnt_le ..

theorem levels_cnt {opt : Bool} {pb : PageBuf} {nv : Nat} {pv : ByteArray} {pres : Nat} (h : pageLevels opt pb nv = .ok (pv, pres)) :
    pres = if nv - pres = 0 then nv else cnt (bitAt pv) 0 nv := by
  have hle := (pageLevels_le h).1
  unfold pageLevels at h
  cases opt
  · cases h; simp
  · simp only [↓reduceIte] at h
    unfold IO.K.defLevels at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rw [popcount_eq] at hle ⊢; split <;> omega

theorem checkStrCount_ok {n : Nat} {u : Unit} (h : checkStrCount n = .ok u) : n < 2 ^ 31 ∧ n * 8 < USize.size := by
  unfold checkStrCount at h; split at h
  · cases h
  · omega

theorem checkStrTotal_ok {n : Nat} {u : Unit} (h : checkStrTotal n = .ok u) : n < 2 ^ 31 := by
  unfold checkStrTotal at h; split at h
  · cases h
  · omega

/-- Uma página aceita por `checkTextRows` tem offsets crescentes, que vão de 0 ao fim dos dados, e nenhum cai no meio de um caractere. -/
theorem checkTextRows_ok {offs data : ByteArray} {n : Nat} {u : Unit} (hn : n * 8 < USize.size) (hT : data.size < 2 ^ 31)
    (h : checkTextRows offs data n = .ok u) : OffsTo offs n n data.size ∧
      (∀ j ≤ n, offAt offs j < data.size → (gb data (offAt offs j) &&& 0xC0 == 0x80) = false) ∧ checkUtf8 data false = .ok u := by
  unfold checkTextRows at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have e : data.size.toUInt32.toNat = data.size := by simp; omega
    obtain ⟨m, l, g⟩ := textRows_spec hn c2 n 0 (by omega) (by rw [Nat.mul_zero, c3]; exact c4)
    rw [e] at l g
    refine ⟨⟨c1, by unfold offAt; rw [Nat.mul_zero, c3]; rfl, fun i j hij => ?_, l⟩, fun j hj => g j (Nat.zero_le _) hj, h⟩
    induction hij with
    | refl => intro _; exact Nat.le_refl _
    | step _ ih => intro hj; exact Nat.le_trans (ih (by omega)) (m _ (Nat.zero_le _) hj)
  · cases h

/-- `decodeStrRaw` depois dos níveis. -/
def strTail (dict : Option Dict) (pg : Page) (pb : PageBuf) (valid : ByteArray) (pres : Nat) : Except String Frag := do
  let nv := pg.nv
  let nulls := nv - pres
  let valid := if nulls == 0 then .empty else valid
  let dense := nulls == 0
  let (vb, vs, ve) := (pb.vb, pb.vs, pb.ve)
  let empty := ByteArray.replicate (4 * (nv + 1)) 0
  match pg.enc with
  | 0 =>
    checkStrRange vb vs ve
    let tot ← IO.K.plainStrTotal vb ve.toUInt64 vs.toUInt64 0 pres
    checkStrTotal tot
    let (offs, data, bad) := IO.K.plainStrs vb valid dense vs.toUSize 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) false nv
    checkUtf8 data bad
    pure (.raw nv data offs valid nulls)
  | 2 | 8 =>
    let some d := dict | throw "página de dicionário ausente"
    let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
    let tot ← IO.K.dictStrTotal d.offs d.n.toUInt64 idx 0 0 pres
    checkStrTotal tot
    let (offs, data) := IO.K.dictStrs d.offs d.vals idx valid dense 0 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) nv
    pure (.raw nv data offs valid nulls)
  | 6 | 7 =>
    let t ← deltaText (pg.enc == 7) vb vs ve pres
    checkStrTotal t.2.size
    let offs := lenOffs t.1 valid dense 0 0 0 empty nv
    checkTextRows offs t.2 nv
    pure (.raw nv t.2 offs valid nulls)
  | e => throw s!"encoding {e} não suportada para BYTE_ARRAY"

theorem decodeStrRaw_eq (opt : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) : decodeStrRaw opt dict pg pb = (do
    checkStrCount pg.nv
    let l ← pageLevels opt pb pg.nv
    strTail dict pg pb l.1 l.2) := by
  unfold decodeStrRaw pageLevels
  simp only [dictTotF_eq, dictStrsF_eq]
  cases opt <;> rfl

/-- Um dicionário de textos bem formado. -/
abbrev StrDict (d : Dict) : Prop := DictOffs d.offs d.n

/-- Os bytes de uma página que não é de dicionário são UTF-8 válido. -/
theorem decodeStrRaw_utf8 {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (he : ¬ (pg.enc = 2 ∨ pg.enc = 8))
    (h : decodeStrRaw opt dict pg pb = .ok f) : f.vals.IsValidUTF8 := by
  rw [decodeStrRaw_eq] at h
  cases hc : checkStrCount pg.nv with
  | error e => rw [hc] at h; cases h
  | ok u =>
  cases hl : pageLevels opt pb pg.nv with
  | error e => rw [hc, hl] at h; cases h
  | ok l =>
  rw [hc, hl] at h
  replace h : strTail dict pg pb l.1 l.2 = .ok f := h
  unfold strTail at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hu
    cases h; exact (checkUtf8_ok hu).2
  · rename_i e; exact absurd (.inl e) he
  · rename_i e; exact absurd (.inr e) he
  · split at h
    · cases h
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h; exact (checkUtf8_ok (checkTextRows_ok (checkStrCount_ok hc).2 (checkStrTotal_ok hc2) hc3).2.2).2
  · split at h
    · cases h
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h; exact (checkUtf8_ok (checkTextRows_ok (checkStrCount_ok hc).2 (checkStrTotal_ok hc2) hc3).2.2).2
  · cases h

/-- O que vale em cada valor do dicionário vale nos bytes de uma página que o usa. -/
theorem decodeStrRaw_dict {P : ByteArray → Prop} (hP : Joins P) {opt : Bool} {d : Dict} {pg : Page} {pb : PageBuf} {f : Frag} (hd : StrDict d)
    (hE : Entries P d.offs d.vals d.n) (he : pg.enc = 2 ∨ pg.enc = 8) (h : decodeStrRaw opt (some d) pg pb = .ok f) : P f.vals := by
  have hU := usize_big
  rw [decodeStrRaw_eq] at h
  cases hc : checkStrCount pg.nv with
  | error e => rw [hc] at h; cases h
  | ok u =>
  cases hl : pageLevels opt pb pg.nv with
  | error e => rw [hc, hl] at h; cases h
  | ok l =>
  rw [hc, hl] at h
  replace h : strTail (some d) pg pb l.1 l.2 = .ok f := h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  obtain ⟨pv, pres⟩ := l
  unfold strTail at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨l1, l2⟩ := pageLevels_le hl
  have l3 := levels_cnt hl
  have hpv : (pg.nv - pres == 0) = true ∨ (if (pg.nv - pres == 0) = true then ByteArray.empty else pv).size < USize.size := by
    by_cases c : (pg.nv - pres == 0) = true
    · exact .inl c
    · rw [ite_eq_right c]; right; omega
  have hK : pres = if (pg.nv - pres == 0) = true then pg.nv else cnt (bitAt (if (pg.nv - pres == 0) = true then ByteArray.empty else pv)) 0 pg.nv := by
    by_cases c : pg.nv - pres = 0
    · simp only [c, beq_self_eq_true, ↓reduceIte] at l3 ⊢; exact l3
    · have c' : (pg.nv - pres == 0) = false := by simpa using c
      simp only [c, c', Bool.false_eq_true, ↓reduceIte] at l3 ⊢; exact l3
  obtain ⟨d1, d2, E, d3⟩ := hd
  have key : ∀ {idx : ByteArray} {T : Nat}, dictStrTotal d.offs d.n.toUInt64 idx 0 0 pres = .ok T → T < 2 ^ 31 →
      P (dictStrs d.offs d.vals idx (if (pg.nv - pres == 0) = true then ByteArray.empty else pv) (pg.nv - pres == 0) 0 0 pg.nv.toUSize 0
        (ByteArray.replicate (4 * (pg.nv + 1)) 0) (ByteArray.replicate T 0) pg.nv).2 := fun {idx T} hT ht =>
    (dictStrs_offs (vals := d.vals) c2 ht d2 d1 d3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) hT).2.2 P hP hE (by
        rw [show (ByteArray.replicate T 0).extract 0 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by omega)]; exact hP.empty)
  split at h
  · rename_i e; omega
  case h_2 | h_3 =>
    split at h
    · cases h
    split at h
    · cases h
    rename_i hT
    split at h
    · cases h
    rename_i hc2
    cases h; exact key hT (checkStrTotal_ok hc2)
  · rename_i e; omega
  · rename_i e; omega
  · cases h

end

/-- O que se sabe dos bytes de uma página aceita. -/
def pageFacts {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (h : decodeStrRaw opt dict pg pb = .ok f) : TextFacts f.vals :=
  if he : pg.enc = 2 ∨ pg.enc = 8 then
    match dict, h with
    | none, _ => .unknown
    | some d, h => match d.facts with
      | .unknown => .unknown
      | .utf8 hd e => .utf8 (decodeStrRaw_dict joins_utf8 hd e he h)
      | .ascii hd e => .ascii (decodeStrRaw_dict joins_ascii hd e he h)
  else .ofValid f.vals (decodeStrRaw_utf8 he h)

/-- Uma página de texto, com o que se sabe dos bytes dela. -/
def decodeStrPage (optional : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) : Except String Frag :=
  match h : decodeStrRaw optional dict pg pb with
  | .error e => .error e
  | .ok f => .ok { f with facts := pageFacts h }

theorem decodeStrPage_raw {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (h : decodeStrPage opt dict pg pb = .ok f) :
    ∃ g c, decodeStrRaw opt dict pg pb = .ok g ∧ f = { g with facts := c } := by
  unfold decodeStrPage at h
  split at h
  · cases h
  · cases h; exact ⟨_, _, by assumption, rfl⟩

theorem decodeStrPage_of {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {g : Frag} (h : decodeStrRaw opt dict pg pb = .ok g) :
    ∃ c, decodeStrPage opt dict pg pb = .ok { g with facts := c } := by
  unfold decodeStrPage
  split
  · rename_i e; rw [h] at e; cases e
  · rename_i e; rw [h] at e; cases e; exact ⟨_, rfl⟩

/-! ## Montagem da coluna -/

structure ColBufs where
  vals : ByteArray
  offs : ByteArray
  valid : Option ByteArray
  /-- O que já se conferiu dos textos. -/
  facts : TextFacts vals := .unknown

/-- Bytes de um fragmento. -/
def flen (f : Frag) : Nat := (rd32 f.offs (4 * f.nv)).toNat
def flens (fs : List Frag) : Nat := (fs.map flen).sum

/-- Os bytes dos fragmentos, um depois do outro, a partir da posição `base` de `data`. -/
def joinData : List Frag → Nat → ByteArray → ByteArray
  | [], _, data => data
  | f :: fs, base, data => joinData fs (base + flen f) (f.vals.copySlice 0 data base (flen f) false)

theorem joinData_all {P : ByteArray → Prop} (hP : Joins P) : ∀ (fs : List Frag) (base : Nat) (data : ByteArray), base + flens fs = data.size →
    (∀ f ∈ fs, flen f = f.vals.size ∧ P f.vals) → P (data.extract 0 base) → P (joinData fs base data) := by
  intro fs
  induction fs with
  | nil => intro b d hz _ h; rwa [show b = d.size by simpa [flens] using hz, ByteArray.extract_zero_size] at h
  | cons f fs ih =>
    intro b d hz hf h
    obtain ⟨f1, f2⟩ := hf f (by simp)
    simp only [flens, List.map_cons, List.sum_cons] at hz
    obtain ⟨c1, c2⟩ := copySlice_any f.vals d 0 b (flen f) false (by omega)
    refine ih _ _ (by rw [c1]; simp only [flens]; omega) (fun x hx => hf x (by simp [hx])) ?_
    have e : (f.vals.copySlice 0 d b (flen f) false).extract 0 (b + flen f) = d.extract 0 b ++ f.vals := by
      have z : (d.extract 0 b).size = b := by simp; omega
      apply IO.Snappy.ext_gb
      · rw [ByteArray.size_append, z, ByteArray.size_extract, c1]; omega
      · intro i
        rw [gb_append, z, gb_extract' d, gb_extract', c2]
        simp only [Nat.zero_add]
        by_cases k1 : i < b
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left k1, ite_eq_left k1]
        · rw [ite_eq_right (c := i < b) k1]
          by_cases k2 : i < b + flen f
          · rw [ite_eq_left k2, ite_eq_left (by omega)]
          · rw [ite_eq_right k2, gb_ge (by omega)]
    rw [e]
    exact hP.append h f2

/-- O fato da coluna: o mais fraco dos fatos das páginas. -/
def joinFacts (fs : List Frag) (tot : Nat) : TextFacts (joinData fs 0 (ByteArray.replicate tot 0)) :=
  if h : flens fs = tot ∧ fs.all (fun f => flen f == f.vals.size) = true then
    have hz : 0 + flens fs = (ByteArray.replicate tot 0).size := by rw [Buf.size_replicate]; omega
    have hs : ∀ f ∈ fs, flen f = f.vals.size := fun f hf => by simpa using List.all_eq_true.1 h.2 f hf
    have h0 : (ByteArray.replicate tot 0).extract 0 0 = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
    if ha : fs.all (fun f => f.facts matches .ascii _) = true then
      .ascii (joinData_all joins_ascii fs 0 _ hz (fun f hf => ⟨hs f hf, by
        have := List.all_eq_true.1 ha f hf
        split at this
        · assumption
        · cases this⟩) (h0 ▸ joins_ascii.empty))
    else if hu : fs.all (fun f => !(f.facts matches .unknown)) = true then
      .utf8 (joinData_all joins_utf8 fs 0 _ hz (fun f hf => ⟨hs f hf, by
        have := List.all_eq_true.1 hu f hf
        cases hc : f.facts with
        | unknown => rw [hc] at this; cases this
        | utf8 h => exact h
        | ascii h => exact h.valid⟩) (h0 ▸ joins_utf8.empty))
    else .unknown
  else .unknown

def assembleStr (n : Nat) (frags : List Frag) : Except String ColBufs := do
  let anyNull := frags.any (·.nulls > 0)
  let mut valid := if anyNull then ByteArray.replicate ((n + 7) / 8) 0 else .empty
  let mut row := 0
  let tot := frags.foldl (fun a f => a + (rd32 f.offs (4 * f.nv)).toNat) 0
  if tot ≥ 2 ^ 31 then throw "coluna utf8 com mais de 2 GiB (offsets int32)"
  let mut offs := ByteArray.replicate (4 * (n + 1)) 0
  let mut base := 0
  for f in frags do
    let len := (rd32 f.offs (4 * f.nv)).toNat
    offs := IO.K.shiftOffsF f.offs offs row base.toUInt32 (f.nv + 1)
    if anyNull then
      valid := if f.nulls == 0 then IO.K.setRange valid row (row + f.nv) else IO.K.orBits f.valid 0 valid row f.nv
    base := base + len
    row := row + f.nv
  pure { vals := joinData frags 0 (ByteArray.replicate tot 0), offs, valid := if anyNull then some valid else none, facts := joinFacts frags tot }

/-- O Parquet guarda inteiros de 8 e 16 bits em palavras de 32 bits: a página é lida assim, e a coluna fica com a largura do tipo. -/
def mkStore (t : DType) (n : Nat) (c : ColBufs) : Except String (t.Store n) := go t.layout
where
  go : (l : Layout) → Except String (l.Store n)
  | .bit =>
    if hv : c.vals.size = (n + 7) / 8 * 1 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer bool com tamanho errado"
  | .w8 =>
    if h : c.vals.size = n * 4 ∧ n * 8 < USize.size then pure (Buf.ofFn n (fun i => (rd32 c.vals (i.val * 4)).toUInt8) (by show _ * 1 < _; omega))
    else throw "buffer de 8 bits com tamanho errado"
  | .w16 =>
    if h : c.vals.size = n * 4 ∧ n * 8 < USize.size then pure (Buf.ofFn n (fun i => (rd32 c.vals (i.val * 4)).toUInt16) (by show _ * 2 < _; omega))
    else throw "buffer de 16 bits com tamanho errado"
  | .w32 =>
    if hv : c.vals.size = n * 4 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer de 32 bits com tamanho errado"
  | .w64 =>
    if hv : c.vals.size = n * 8 ∧ c.vals.size < USize.size then pure ⟨c.vals, hv.1, hv.2⟩
    else throw "buffer de 64 bits com tamanho errado"
  | .str =>
    if hv : c.offs.size = (n + 1) * 4 ∧ c.offs.size < USize.size then
      pure (.plain { offsets := ⟨c.offs, hv.1, hv.2⟩, data := c.vals, facts := c.facts.orScan 8 })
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

/-- Como um tipo de data e hora se escreve num schema. -/
def stampName? : DType → Option String
  | .timestamp => some ".timestamp"
  | .timestampMs => some ".timestampMs"
  | .timestampNs => some ".timestampNs"
  | _ => none

/-- O arquivo tem o tipo `ft` e o schema pede `t`. A leitura não converte: entre unidades de tempo, a mensagem diz que tipo usar. -/
def wrongType (nm : String) (ft t : DType) : String :=
  match stampName? ft, stampName? t with
  | some f, some s => s!"column '{nm}': the file has {f} and the schema asks for {s}; use {f} in the schema, and cast after reading to change the unit"
  | _, _ => s!"coluna '{nm}': arquivo tem {repr ft}, schema pede {repr t}"

/-- A coluna `nm : t` existe no arquivo, uma só vez, e o leitor sabe lê-la com o tipo `t`. -/
def checkColumn (fm : FileMeta) (nm : String) (t : DType) : Except String Leaf := do
  let some leaf := fm.leaves.find? (·.name == nm) | throw s!"coluna '{nm}' não existe no arquivo"
  if fm.leaves.countP (·.name == nm) > 1 then throw s!"coluna '{nm}' aparece mais de uma vez no arquivo"
  if leaf.nested then throw s!"coluna '{nm}': colunas aninhadas não suportadas"
  if leaf.rep == 2 then throw s!"coluna '{nm}': REPEATED não suportado"
  let some ft := leaf.dtype? | throw s!"coluna '{nm}': tipo do arquivo ainda não suportado: {leaf.typeName}"
  if !readsAs ft t then throw (wrongType nm ft t)
  pure leaf

/-- O fragmento de uma página de texto, numa `Task` que começa quando o dicionário e a página descomprimida ficam prontos. -/
def fragTask (par optional : Bool) (j : Task (Except String (Option Dict)) × Page × Task (Except String PageBuf)) : Task (Except String Frag) :=
  let f (d : Except String (Option Dict)) (b : Except String PageBuf) : Except String Frag := do decodeStrPage optional (← d) j.2.1 (← b)
  if par then j.1.bind (sync := true) fun d => j.2.2.map fun b => f d b else Task.pure (f j.1.get j.2.2.get)

/-- Valida a coluna `nm : t` e dispara as `Task`s de descompressão de suas páginas (e dos
dicionários); devolve a `Task` que decodifica as páginas em ordem direto no buffer final. Com `par`, as páginas
de texto são decodificadas cada uma na sua `Task`, e a última só junta os fragmentos. -/
def columnTask (bs : ByteArray) (fm : FileMeta) (rgs : Array (Nat × Array ColMeta)) (n : Nat) (par : Bool)
    (nm : String) (t : DType) : Except String (Task (Except String ColBufs)) := do
  let leaf ← checkColumn fm nm t
  let optional := leaf.rep == 1
  -- (dicionário do row group, página, página descomprimida)
  let mut jobs : Array (Task (Except String (Option Dict)) × Page × Task (Except String PageBuf)) := #[]
  let mut rowBase := 0
  for (rows, cms) in rgs do
    let some cm := cms.find? (·.name == nm) | throw s!"coluna '{nm}' ausente num row group"
    let ch ← scanChunk bs cm rowBase rows
    let dictT : Task (Except String (Option Dict)) := match ch.dict with
      | none => Task.pure (.ok none)
      | some dp => spawnIf par fun _ => (decodeDict t bs ch.codec dp).map some
    for pg in ch.pages do
      jobs := jobs.push (dictT, pg, spawnIf (par && ch.codec != 0) fun _ => pageBuf optional bs ch.codec pg)
    rowBase := rowBase + rows
  let frTs := if t == .utf8 then jobs.map (fragTask par optional) else #[]
  let finish (_ : List Unit) : Except String ColBufs := do
    if t == .utf8 then
      let mut frags := #[]
      for ft in frTs do
        frags := frags.push (← ft.get)
      assembleStr n frags.toList
    else
      let w := width t
      let mut st : ColState := {
        vals := ByteArray.replicate (if t == .bool then (n + 7) / 8 else n * w) 0,
        valid := if optional then ByteArray.replicate ((n + 7) / 8) 0 else .empty, nulls := 0 }
      for (dt, pg, pt) in jobs do
        st ← decodeInto t optional (← dt.get) pg (← pt.get) (pg.row) st
      pure { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid }
  -- função, para não criar `Task`s à toa sem `par`
  let deps (_ : Unit) : List (Task Unit) := if t == .utf8 then frTs.toList.map fun ft => ft.map (sync := true) fun _ => () else
    (jobs.toList.map fun (_, _, pt) => pt.map (fun _ => ())) ++ (jobs.toList.map fun (dt, _, _) => dt.map (fun _ => ()))
  pure (if par then Task.mapList finish (deps ()) else Task.pure (finish []))

/-- Decodifica as colunas de `σ` nos row groups `rgs` (`n` linhas ao todo), num buffer só por
coluna: todas as `Task`s são disparadas antes de esperar qualquer uma. Só as páginas das colunas
de `σ` são descomprimidas e decodificadas. -/
def buildCols (bs : ByteArray) (fm : FileMeta) (rgs : Array (Nat × Array ColMeta)) (n : Nat) (parallel : Bool)
    (σ : Schema) : Except String (Cols σ n) := do
  let tasks ← σ.mapM fun (nm, t) => columnTask bs fm rgs n parallel nm t
  go σ tasks
where
  go : (σ : Schema) → List (Task (Except String ColBufs)) → Except String (Cols σ n)
    | [], _ => pure .nil
    | (nm, t) :: σ, tk :: tks => do
      let c ← mkColumn t n (← tk.get)
      pure (.cons nm c (← go σ tks))
    | _ :: _, [] => throw "interno: tarefas faltando"

/-! ### Horas em microssegundos

`time` conta nanossegundos, e há arquivos com TIME em microssegundos (pyarrow e pandas gravam assim). As colunas são lidas como estão no arquivo
e convertidas no fim, sem perda. -/

/-- Microssegundos em nanossegundos. Um número que não é hora do dia continua a não ser: os que não cabem viram o maior ou o menor `Int64`. -/
@[inline] def microsToNanos (x : Int64) : Int64 :=
  if x < -9223372036854775 then Int64.minValue else if 9223372036854775 < x then Int64.maxValue else x * 1000

/-- A coluna `nm` do arquivo é TIME em microssegundos? -/
def isMicros (fm : FileMeta) (nm : String) : Bool := (fm.leaves.find? (·.name == nm)).any (·.annot == .timeMicros)

/-- Um valor lido, na unidade do tipo. Só muda `time`, e só se o arquivo o guarda em microssegundos. -/
def nanosVal (micros : Bool) : (t : DType) → t.Val → t.Val
  | .time, x => if micros then (⟨microsToNanos (Time.nanos x)⟩ : Time) else x
  | _, x => x

/-- `nanosVal` na coluna toda. -/
def nanosCol (micros : Bool) {n : Nat} (h : n * 8 < USize.size) : (t : DType) → Column t n → Column t n
  | .time, c => if micros then { data := Buf.ofFn n (fun i => (microsToNanos (Buf.get c.data i).toInt64).toUInt64) h, valid := c.valid } else c
  | _, c => c

/-- As colunas lidas do arquivo, com as horas em nanossegundos. -/
def nanosCols (fm : FileMeta) {n : Nat} (h : n * 8 < USize.size) {σ : Schema} (cs : Cols σ n) : Cols σ n :=
  if fm.leaves.any (·.annot == .timeMicros) then go cs else cs
where
  go : {σ : Schema} → Cols σ n → Cols σ n
    | [], .nil => .nil
    | (nm, t) :: _, .cons _ c rest => .cons nm (nanosCol (isMicros fm nm) h t c) (go rest)

/-- Linhas dos row groups `rgs`, somadas. -/
def groupsRows (rgs : Array (Nat × Array ColMeta)) : Nat := rgs.foldl (fun a rg => a + rg.1) 0

/-- Os row groups somam as linhas que o rodapé diz que o arquivo tem. Sem isso, `readBytes` devolveria zeros nas linhas que
nenhum row group tem. -/
def checkRows (fm : FileMeta) : Except String Unit :=
  if groupsRows fm.rowGroups = fm.numRows then .ok ()
  else .error s!"rodapé inconsistente: diz {fm.numRows} linhas, e os row groups somam {groupsRows fm.rowGroups}"

def readBytes (σ : Schema) (bs : ByteArray) (parallel : Bool := true) : Except String (DataFrame σ) := do
  let fm ← readFooter bs
  checkRows fm
  let n := fm.numRows
  if h : n * 8 < USize.size then
    pure { nrows := n, cols := nanosCols fm h (← buildCols bs fm fm.rowGroups n parallel σ), small := h }
  else throw "arquivo grande demais para esta plataforma"

/-- Dispara a leitura das colunas de `σ` num row group. -/
def startGroup (σ : Schema) (bs : ByteArray) (fm : FileMeta) (parallel : Bool) (rg : Nat × Array ColMeta) :
    Except String (Nat × List (Task (Except String ColBufs))) := do
  pure (rg.1, ← σ.mapM fun (nm, t) => columnTask bs fm #[rg] rg.1 parallel nm t)

/-- Espera as colunas de um row group e monta o `DataFrame`. -/
def finishGroup (σ : Schema) (fm : FileMeta) (p : Nat × List (Task (Except String ColBufs))) : Except String (DataFrame σ) := do
  if h : p.1 * 8 < USize.size then
    pure { nrows := p.1, cols := nanosCols fm h (← buildCols.go p.1 σ p.2), small := h }
  else throw "row group grande demais para esta plataforma"

/-- Lê os row groups `rgs`, um `DataFrame` cada. Todas as `Task`s (row group × coluna × página)
são disparadas antes de esperar qualquer uma. O schema é conferido mesmo que `rgs` seja vazio. -/
def readGroups (σ : Schema) (bs : ByteArray) (fm : FileMeta) (rgs : List (Nat × Array ColMeta)) (parallel : Bool) :
    Except String (List (DataFrame σ)) := do
  σ.forM fun (nm, t) => discard (checkColumn fm nm t)
  (← rgs.mapM (startGroup σ bs fm parallel)).mapM (finishGroup σ fm)

/-- Um `DataFrame` por row group, sem concatenar (como o `ChunkedArray` do Arrow).
O paralelismo não fica limitado pelo número de colunas, e cada buffer tem o tamanho de um row
group. Para pular row groups: `readChunksWhereBytes` (`Tabulean.IO.ParquetScan`). -/
def readChunksBytes (σ : Schema) (bs : ByteArray) (parallel : Bool := true) :
    Except String (Array (DataFrame σ)) := do
  let fm ← readFooter bs
  pure (← readGroups σ bs fm fm.rowGroups.toList parallel).toArray

/-- Lê um arquivo Parquet como lista de pedaços (um `DataFrame σ` por row group). -/
def readChunks (σ : Schema) (path : System.FilePath) (parallel : Bool := true) : IO (Array (DataFrame σ)) := do
  let bs ← IO.FS.readBinFile path
  match readChunksBytes σ bs parallel with
  | .ok df => pure df
  | .error e => throw (IO.userError s!"{path}: {e}")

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
      | some t => s!"(\"{l.name}\", .{((reprStr t).splitOn ".").getLast!})" ++ (if l.rep == 1 then "" else " /- required -/")
      | none => s!"/- {l.name}: {l.typeName} (não suportado) -/") ++ "]"
  | .error e => throw (IO.userError e)

end Tabulean.Parquet
