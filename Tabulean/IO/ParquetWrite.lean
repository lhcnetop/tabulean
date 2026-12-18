import Tabulean.DataFrame
import Tabulean.Thrift
import Tabulean.IO.Snappy
import Tabulean.IO.ZstdSafe
import Tabulean.IO.Encode

/-! Escritor Parquet em Lean puro (colunas planas).

* Todas as colunas são `OPTIONAL` (como o pyarrow faz para campos anuláveis); níveis de
  definição no híbrido RLE/bit-packed — um run RLE quando a página não tem nulos, senão o
  próprio bitmap Arrow como run bit-packed (zero trabalho por linha).
* Valores: dicionário (`RLE_DICTIONARY`, página de dicionário `PLAIN`) quando o dicionário do
  row group cabe em `maxDictBytes`; senão `PLAIN`. Booleanos sempre `PLAIN` (bit-packed).
* Páginas V1 (padrão) ou V2; codecs `UNCOMPRESSED`, `SNAPPY` e `ZSTD` (compressores em Lean; o
  ZSTD confere cada página antes de gravar).
* Estatísticas por column chunk: `null_count`, `min_value`/`max_value` (ordem do tipo,
  declarada em `column_orders`); CRC-32 de cada página (campo `crc`).
* Tipos: bool, int32, int64, float32, float64, utf8 (`BYTE_ARRAY`/STRING) e timestamp
  (`INT64` com `TIMESTAMP(MICROS, isAdjustedToUTC=false)`).
* Paralelismo: cada column chunk (coluna × row group) é uma `Task`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift

/-- Codecs que o escritor sabe usar (o leitor aceita também GZIP). -/
inductive Codec where
  | uncompressed | snappy | zstd
  deriving DecidableEq, Repr

/-- Número do codec no formato Parquet (`CompressionCodec`). -/
def Codec.id : Codec → Nat
  | .uncompressed => 0
  | .snappy => 1
  | .zstd => 6

def Codec.ofId? : Nat → Option Codec
  | 0 => some .uncompressed
  | 1 => some .snappy
  | 6 => some .zstd
  | _ => none

structure WriteOpts where
  codec : Codec := .snappy
  rowGroupRows : Nat := 1048576
  /-- Linhas por página (arredondado para múltiplo de 8). -/
  pageRows : Nat := 131072
  dictionary : Bool := true
  maxDictBytes : Nat := 1048576
  pageV2 : Bool := false
  crc : Bool := true
  parallel : Bool := true

/-- Visão física de uma coluna, independente do tipo. -/
inductive RawVals where
  | fixed (w : Nat) (bytes : ByteArray)       -- w ∈ {4, 8, 16}; 16: decimal128, já em big-endian
  | bits (bytes : ByteArray)
  | str (offs data : ByteArray)

structure RawCol where
  name : String
  t : DType
  valid : Option ByteArray
  vals : RawVals

/-- Strings na forma `boxed` (raro) viram offsets + bytes. -/
def boxedToArrow (a : Array String) : ByteArray × ByteArray := Id.run do
  let mut offs := ByteArray.replicate (4 * (a.size + 1)) 0
  let mut data := ByteArray.empty
  for h : i in [0:a.size] do
    data := data ++ a[i].toUTF8
    offs := wr32 offs (4 * (i + 1)) data.size.toUInt32
  return (offs, data)

/-- Os valores de 128 bits como `FIXED_LEN_BYTE_ARRAY(16)`: complemento de dois, big-endian, como o Parquet pede para decimais. -/
def bigEndian128 {n : Nat} (d : Buf128 n) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (16 * n)
  for h : i in [0:n] do
    let x := d.get ⟨i, h.upper⟩
    let hi := x.hi.toUInt64
    for k in [0:8] do out := out.push (hi >>> (8 * (7 - k)).toUInt64).toUInt8
    for k in [0:8] do out := out.push (x.lo >>> (8 * (7 - k)).toUInt64).toUInt8
  return out

/-- Os valores de uma coluna estreita em palavras de 32 bits. O teste de tamanho nunca falha numa coluna de dataframe. -/
@[inline] def widen {α : Type} [Word α] {n : Nat} (f : α → UInt32) (d : Buf α n) : ByteArray :=
  if h : n * 4 < USize.size then (Buf.ofFn (α := UInt32) n (fun i => f (d.get i)) h).bytes else .empty

def rawOf {t : DType} {n : Nat} (name : String) (c : Column t n) : RawCol :=
  let vals : RawVals := match (motive := (l : Layout) → l.Store n → RawVals) t.layout, c.data with
    | .bit, d => .bits d.bytes
    | .w8, d => .fixed 4 (if t.prim.signed then widen (wide8 true) d else widen (wide8 false) d)
    | .w16, d => .fixed 4 (if t.prim.signed then widen (wide16 true) d else widen (wide16 false) d)
    | .w32, d => .fixed 4 d.bytes
    | .w64, d => .fixed 8 d.bytes
    | .w128, d => .fixed 16 (bigEndian128 d)
    | .str, d => match d.boxed with
      | some a => let (o, x) := boxedToArrow a; .str o x
      | none => .str d.offsets.bytes d.data
  { name, t, valid := c.valid.map (·.bytes), vals }

def rawCols : {σ : Schema} → {n : Nat} → Cols σ n → Array RawCol → Array RawCol
  | [], _, .nil, acc => acc
  | _ :: _, _, .cons nm c rest, acc => rawCols rest (acc.push (rawOf nm c))

/-! ## Metadados por tipo -/

def physOf (t : DType) : Nat :=
  match t.prim with
  | .bool => 0 | .int8 | .int16 | .uint8 | .uint16 | .uint32 | .int32 => 1 | .int64 | .uint64 => 2 | .float32 => 4 | .float64 => 5 | .utf8 => 6
  | .int128 => 7

def schemaElem (c : RawCol) : W :=
  let base : Array (Nat × W) := #[(1, .i32 (physOf c.t)), (3, .i32 1), (4, .str c.name)]
  .struct <| match c.t with
    | .utf8 => base ++ #[(6, .i32 0), (10, .struct #[(1, .empty)])]
    | .timestamp => base ++ #[(10, .struct #[(8, .struct #[(1, .bool false), (2, .struct #[(2, .empty)])])])]
    | .int8 => base ++ #[(6, .i32 15)]
    | .int16 => base ++ #[(6, .i32 16)]
    | .uint8 => base ++ #[(6, .i32 11)]
    | .uint16 => base ++ #[(6, .i32 12)]
    | .uint32 => base ++ #[(6, .i32 13)]
    | .uint64 => base ++ #[(6, .i32 14)]
    | .timestampMs => base ++ #[(10, .struct #[(8, .struct #[(1, .bool false), (2, .struct #[(1, .empty)])])])]
    | .timestampNs => base ++ #[(10, .struct #[(8, .struct #[(1, .bool false), (2, .struct #[(3, .empty)])])])]
    | .time => base ++ #[(10, .struct #[(7, .struct #[(1, .bool false), (2, .struct #[(3, .empty)])])])]
    | .decimal p s _ => base ++ #[(6, .i32 5), (7, .i32 s), (8, .i32 p), (10, .struct #[(5, .struct #[(1, .i32 s), (2, .i32 p)])])]
    | .decimal128 p s _ => #[(1, .i32 7), (2, .i32 16), (3, .i32 1), (4, .str c.name), (6, .i32 5), (7, .i32 s), (8, .i32 p),
        (10, .struct #[(5, .struct #[(1, .i32 s), (2, .i32 p)])])]
    | .date => base ++ #[(6, .i32 6), (10, .struct #[(6, .empty)])]
    | _ => base

/-- `kind` de `E.statsFixed`. -/
def statKind (t : DType) : Nat :=
  match t.prim with
  | .int8 | .int16 | .uint8 | .uint16 | .int32 => 0 | .float32 => 2 | .float64 => 3 | .uint32 => 4 | .uint64 => 5 | _ => 1

/-! ## Páginas -/

/-- Página = pedaços (cabeçalho, corpo…), concatenados só uma vez, no buffer final. -/
abbrev Pieces := Array ByteArray

def Pieces.size (p : Pieces) : Nat := p.foldl (· + ·.size) 0

structure ChunkOut where
  pieces : Pieces
  size : Nat
  dictLen : Option Nat         -- bytes da página de dicionário (cabeçalho incluso), no início
  numValues : Nat
  usize : Nat                  -- total descomprimido (cabeçalhos inclusos)
  encodings : Array Nat
  stats : W
  deriving Inhabited

def toI32 (x : UInt32) : Int := if x < 0x80000000 then x.toNat else (x.toNat : Int) - 0x100000000

def compressBody (codec : Codec) (b : ByteArray) : ByteArray :=
  match codec with
  | .uncompressed => b
  | .snappy => Snappy.compress b
  | .zstd => Zstd.compress b

/-- `PageHeader`: tipo, tamanhos (descomprimido e comprimido), CRC e o cabeçalho específico. -/
def pageHeader (typ usize csize : Nat) (crc : Option UInt32) (sub : Nat × W) : Array (Nat × W) :=
  #[(1, .i32 typ), (2, .i32 usize), (3, .i32 csize)] ++
    (match crc with | some c => #[(4, .i32 (toI32 c))] | none => #[]) ++ #[sub]

/-- Cabeçalho + corpo de uma página. Devolve (pedaços, tamanho descomprimido total). -/
def page (o : WriteOpts) (typ : Nat) (usize : Nat) (body : Pieces) (sub : Nat × W) : Pieces × Nat :=
  let crc := if o.crc then some (crc32Pieces body) else none
  let hdr := W.encode (.struct (pageHeader typ usize (Pieces.size body) crc sub))
  (#[hdr] ++ body, hdr.size + usize)

/-- Página de dados com os níveis `lv` e os valores `vals` (já codificados). -/
def dataPage (o : WriteOpts) (nrows nnull enc : Nat) (lv vals : ByteArray) : Pieces × Nat :=
  if o.pageV2 then
    page o 3 (lv.size + vals.size) #[lv, compressBody o.codec vals]
      (8, .struct #[(1, .i32 nrows), (2, .i32 nnull), (3, .i32 nrows), (4, .i32 enc),
                    (5, .i32 lv.size), (6, .i32 0), (7, .bool (o.codec != .uncompressed))])
  else
    let pre := wr32 (ByteArray.replicate 4 0) 0 lv.size.toUInt32 ++ lv
    let usz := pre.size + vals.size
    let body : Pieces := if o.codec == .uncompressed then #[pre, vals] else #[compressBody o.codec (pre ++ vals)]
    page o 0 usz body (5, .struct #[(1, .i32 nrows), (2, .i32 enc), (3, .i32 3), (4, .i32 3)])

def statsW (nulls : Nat) (mm : Option (ByteArray × ByteArray)) : W :=
  .struct <| #[(3, .i64 nulls)] ++ match mm with
    | some (lo, hi) => #[(5, .bin hi), (6, .bin lo)]
    | none => #[]

/-- Fronteiras das páginas em `[a, b)`. -/
def pageBounds (pr a b : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut s := a
  for _ in [0:(b - a) / pr + 1] do
    if s < b then
      out := out.push (s, min b (s + pr))
      s := s + pr
  return out

/-- Codifica o column chunk das linhas `[a, b)`. -/
def encodeChunk (o : WriteOpts) (c : RawCol) (a b : Nat) : ChunkOut := Id.run do
  let pr := max 8 (o.pageRows / 8 * 8)
  let pages := pageBounds pr a b
  let cnts := pages.map fun (s, e) => E.countValid c.valid s e
  let total := cnts.foldl (· + ·) 0
  let nulls := (b - a) - total
  let mut out : Pieces := #[]
  let mut us := 0
  -- dicionário (se couber)
  let dict : Option (ByteArray × Nat × ByteArray × Option (ByteArray × ByteArray)) :=
    if !o.dictionary then none else
    match c.vals with
    | .fixed w src =>
      -- 16 bytes (decimal de 38 dígitos): sem dicionário
      if w ≤ 8 then
        (E.dictFixed w src c.valid a b total (o.maxDictBytes / w)).map fun d =>
          (d.vals, d.n, d.idx, E.statsFixed (statKind c.t) d.vals d.n)
      else none
    | .str offs data =>
      (E.dictStr offs data c.valid a b total (o.maxDictBytes / 8) o.maxDictBytes).map fun d =>
        (E.plainDictStr d.offs d.data d.n, d.n, d.idx, E.statsStr d.offs d.data d.n)
    | .bits _ => none
  match dict with
  | some (dvals, dn, idx, mm) =>
    let (pb, u) := page o 2 dvals.size #[compressBody o.codec dvals] (7, .struct #[(1, .i32 dn), (2, .i32 0)])
    out := out ++ pb
    us := us + u
    let dictLen := Pieces.size pb
    let bw := E.bitWidth dn
    let mut k := 0
    for h : p in [0:pages.size] do
      let (s, e) := pages[p]
      let cnt := cnts[p]!
      let lv := E.defLevels c.valid s e cnt
      let vals := (ByteArray.empty.push bw.toUInt8) ++ E.hybrid idx k (k + cnt) bw
      let (pb, u) := dataPage o (e - s) (e - s - cnt) 8 lv vals
      out := out ++ pb
      us := us + u
      k := k + cnt
    return { pieces := out, size := Pieces.size out, dictLen := some dictLen, numValues := b - a, usize := us,
             encodings := #[0, 3, 8], stats := statsW nulls mm }
  | none =>
    let mut mm : Option (ByteArray × ByteArray) := none
    let mut ones := 0
    for h : p in [0:pages.size] do
      let (s, e) := pages[p]
      let cnt := cnts[p]!
      let lv := E.defLevels c.valid s e cnt
      let vals := match c.vals with
        | .fixed w src => E.compactFixed w src c.valid s e cnt
        | .bits src => E.compactBits src c.valid s e cnt
        | .str offs data => E.plainStr offs data c.valid s e cnt
      -- estatísticas da página, combinadas no chunk
      let pm : Option (ByteArray × ByteArray) := match c.vals with
        | .fixed w _ => if w ≤ 8 then E.statsFixed (statKind c.t) vals cnt else none
        | .str _ _ => let (po, pd) := E.plainOffsets vals cnt; E.statsStr po pd cnt
        | .bits _ => none
      ones := ones + (match c.vals with | .bits _ => K.popcount vals cnt | _ => 0)
      mm := match mm, pm with
        | none, x => x
        | x, none => x
        | some (l1, h1), some (l2, h2) =>
          -- reaproveita statsFixed/statsStr sobre os dois candidatos
          let both (x y : ByteArray) : Option (ByteArray × ByteArray) := match c.vals with
            | .fixed _ _ => E.statsFixed (statKind c.t) (x ++ y) 2
            | _ =>
              let offs := wr32 (wr32 (ByteArray.replicate 12 0) 4 x.size.toUInt32) 8 (x.size + y.size).toUInt32
              E.statsStr offs (x ++ y) 2
          match both l1 l2, both h1 h2 with
          | some (lo, _), some (_, hi) => some (lo, hi)
          | _, _ => some (l1, h1)
      let (pb, u) := dataPage o (e - s) (e - s - cnt) 0 lv vals
      out := out ++ pb
      us := us + u
    let mmF := match c.vals with
      | .bits _ => if total == 0 then none else
          some (ByteArray.empty.push (if ones == total then 1 else 0), ByteArray.empty.push (if ones > 0 then 1 else 0))
      | _ => mm
    return { pieces := out, size := Pieces.size out, dictLen := none, numValues := b - a, usize := us,
             encodings := #[0, 3], stats := statsW nulls mmF }

/-! ## Arquivo -/

def columnChunk (c : RawCol) (codec : Codec) (ch : ChunkOut) (off : Nat) : W :=
  let dataOff := off + ch.dictLen.getD 0
  let md : Array (Nat × W) :=
    #[(1, .i32 (physOf c.t)), (2, .list 5 (ch.encodings.map fun (e : Nat) => W.i32 (e : Int))), (3, .list 8 #[.str c.name]),
      (4, .i32 codec.id), (5, .i64 ch.numValues), (6, .i64 ch.usize), (7, .i64 ch.size),
      (9, .i64 dataOff)] ++
    (if ch.dictLen.isSome then #[(11, .i64 off)] else #[]) ++ #[(12, ch.stats)]
  .struct #[(2, .i64 off), (3, .struct md)]

/-- `RowGroup`: colunas, bytes descomprimidos, linhas, início, bytes no arquivo e ordem. -/
def rowGroupW (ccs : Array W) (usize rows start size g : Nat) : W :=
  .struct #[(1, .list 12 ccs), (2, .i64 usize), (3, .i64 rows), (5, .i64 start), (6, .i64 size), (7, .i32 g)]

/-- `FileMetaData` (o rodapé). -/
def fileMetaFields (cols : Array RawCol) (n : Nat) (rgs : Array W) : Array (Nat × W) :=
  let schema : Array W := #[.struct #[(4, .str "schema"), (5, .i32 cols.size)]] ++ cols.map schemaElem
  #[(1, .i32 2), (2, .list 12 schema), (3, .i64 n), (4, .list 12 rgs),
    (6, .str "tabulean (Lean 4) parquet writer"),
    (7, .list 12 (cols.map fun _ => .struct #[(1, .empty)]))]

/-- Todos os chunks (row group × coluna), em paralelo. -/
def encodeGroups (cols : Array RawCol) (groups : Array (Nat × Nat)) (o : WriteOpts) : Array (Array ChunkOut) :=
  let tasks : Array (Array (Task ChunkOut)) := groups.map fun (a, b) =>
    cols.map fun c =>
      if o.parallel then Task.spawn fun _ => encodeChunk o c a b
      else .pure (encodeChunk o c a b)
  tasks.map (·.map Task.get)

/-- Metadados dos chunks de um row group, gravados em sequência a partir de `pos`. Devolve também a
posição final e o total descomprimido. -/
def chunkMetas (codec : Codec) : List (RawCol × ChunkOut) → (pos tot : Nat) → Array W → Array W × Nat × Nat
  | [], pos, tot, acc => (acc, pos, tot)
  | (c, ch) :: rest, pos, tot, acc =>
    chunkMetas codec rest (pos + ch.size) (tot + ch.usize) (acc.push (columnChunk c codec ch pos))

/-- Metadados dos row groups (linhas `[a, b)` e chunks), o primeiro com ordem `g` e início `pos`.
Devolve também a posição final. -/
def groupMetas (cols : Array RawCol) (codec : Codec) :
    List ((Nat × Nat) × Array ChunkOut) → (g pos : Nat) → Array W → Array W × Nat
  | [], _, pos, acc => (acc, pos)
  | ((a, b), chs) :: rest, g, pos, acc =>
    let (ccs, stop, tot) := chunkMetas codec (cols.zip chs).toList pos 0 #[]
    groupMetas cols codec rest (g + 1) stop (acc.push (rowGroupW ccs tot (b - a) pos (stop - pos) g))

/-- O arquivo: "PAR1", os pedaços dos chunks, o rodapé, seu tamanho e "PAR1", num único buffer do
tamanho exato (`size`). -/
def assemble (chunks : Array (Array ChunkOut)) (fmd : ByteArray) (size : Nat) : ByteArray := Id.run do
  let magic := "PAR1".toUTF8
  let mut out := ByteArray.replicate size 0
  out := magic.copySlice 0 out 0 4 false
  let mut q := 4
  for cs in chunks do
    for ch in cs do
      for pc in ch.pieces do
        out := pc.copySlice 0 out q pc.size false
        q := q + pc.size
  out := fmd.copySlice 0 out q fmd.size false
  out := wr32 out (q + fmd.size) fmd.size.toUInt32
  out := magic.copySlice 0 out (q + fmd.size + 4) 4 false
  return out

/-- Serializa colunas já extraídas (`n` linhas). -/
def writeRaw (cols : Array RawCol) (n : Nat) (o : WriteOpts := {}) : ByteArray :=
  let groups := pageBounds (max 8 (o.rowGroupRows / 8 * 8)) 0 n
  let chunks := encodeGroups cols groups o
  -- metadados (offsets) primeiro; depois um único buffer do tamanho exato
  let (rgs, pos) := groupMetas cols o.codec (groups.zip chunks).toList 0 4 #[]
  let fmd := W.encode (.struct (fileMetaFields cols n rgs))
  assemble chunks fmd (pos + fmd.size + 8)

/-- Serializa `df`. Nomes de coluna repetidos são erro: o leitor acha colunas pelo nome, e a
segunda se perderia (o polars também não aceita). -/
def writeBytes {σ : Schema} (df : DataFrame σ) (o : WriteOpts := {}) : Except String ByteArray :=
  if σ.Distinct then .ok (writeRaw (rawCols df.cols #[]) df.nrows o)
  else
    let nms := σ.map Prod.fst
    let rep := (nms.filter fun nm => nms.count nm > 1).eraseDups
    .error s!"nomes de coluna repetidos: {", ".intercalate rep}; use `rename` antes de gravar"

def write {σ : Schema} (path : System.FilePath) (df : DataFrame σ) (o : WriteOpts := {}) : IO Unit :=
  match writeBytes df o with
  | .ok bs => IO.FS.writeBinFile path bs
  | .error e => throw (IO.userError s!"{path}: {e}")

end Tabulean.Parquet
