import Tabulean.Dyn.Expr
import Tabulean.Api.TextBest
import Tabulean.Compute.TextCmp
import Tabulean.IO.ParquetWrite
import Tabulean.Parquet

/-! # Tabelas que chegam e saem como buffers do Arrow

O programa do outro lado do pipe manda um cabeçalho em JSON e, depois dele, os bytes dos buffers, um atrás do outro. `table`
confere os buffers e monta a tabela; `send` faz o contrário.

**Nada do que chega é aceito sem conferir:** o tamanho de cada buffer, as posições dos textos, que têm de crescer e caber nos
dados, e o UTF-8. Um buffer errado é um erro com o nome da coluna, nunca uma tabela errada.

Uma coluna chega em partes, porque no Arrow ela pode ter vários blocos, e cada um pode ser o recorte de outro:

```json
{"name": "zone", "type": "utf8", "layout": "text", "values": 2, "parts": [{"rows": 3, "bit": 0, "valid": 0, "buffers": [1]}]}
```

Os números em `valid`, `buffers` e `values` são posições na lista de buffers. `valid` é o bitmap de validade (`null`: sem nulos)
e `bit`, de 0 a 7, é onde está a primeira linha no primeiro byte dele. Os `layout`:

* `fixed`: `values` tem os valores de todas as partes, um atrás do outro;
* `wide`: como `fixed`, para decimais em 16 bytes (`decimal128` do Arrow). Num decimal de até 18 dígitos, os valores têm de caber em 8;
* `bits`: cada parte tem em `buffers` o bitmap dos valores, que também começa em `bit`;
* `text` e `large_text`: cada parte tem as posições, de 32 ou 64 bits. `values` tem só os bytes que elas usam, de todas as partes;
* `view`: cada parte tem as vistas de 16 bytes (`string_view`) e os buffers a que elas se referem.

**Para acrescentar um tipo de largura fixa** nada muda aqui: basta ele estar em `typeName` e em `DType.prim`.

Decimais saem sempre em 16 bytes, a forma que todos os leitores de Arrow têm. -/

namespace Tabulean.Dyn.Wire

open Tabulean.IO Tabulean.IO.K

structure Part where
  rows : Nat
  bit : Nat
  valid : Option ByteArray
  bufs : Array ByteArray

def bad {α : Type} (m : String) : Except String α := .error m

/-! ## Bitmaps -/

/-- `src` a partir do bit `s`, de 1 a 7: o byte `j` de `out` junta dois bytes de `src`. -/
def unshift (src out : ByteArray) (s : UInt8) (j : USize) : Nat → ByteArray
  | 0 => out
  | f + 1 => unshift src (wru8 out j ((gbu src j >>> s) ||| (gbu src (j + 1) <<< (8 - s)))) s (j + 1) f

/-- O bitmap de todas as partes. `none` é uma parte com todos os bits ligados. -/
def joinBits (n : Nat) (parts : List (Nat × Nat × Option ByteArray)) : Except String ByteArray := do
  let mut out := ByteArray.replicate ((n + 7) / 8) 0
  let mut row := 0
  for (rows, bit, src) in parts do
    match src with
    | none => out := setRange out row (row + rows)
    | some b =>
      if bit > 7 then bad "the first bit is not between 0 and 7"
      if b.size < (bit + rows + 7) / 8 then bad s!"a bitmap has {b.size} bytes, too few for {rows} rows"
      let b := if bit == 0 then b else unshift b (ByteArray.replicate ((rows + 7) / 8) 0) bit.toUInt8 0 ((rows + 7) / 8)
      out := orBits b 0 out row rows
    row := row + rows
  return out

/-- A validade, ou `none` se não há nulos. -/
def validity (n : Nat) (parts : List Part) : Except String (Option ByteArray) := do
  if parts.all (·.valid.isNone) then return none
  let b ← joinBits n (parts.map fun p => (p.rows, p.bit, p.valid))
  return if popcount b n == n then none else some b

/-! ## Texto -/

/-- Posições de 64 bits para 32, com `lo` em `base`. O `Bool` diz se todas estão entre `lo` e `lo + len`. -/
def narrow (src out : ByteArray) (lo len : UInt64) (base : UInt32) (d j : USize) (ok : Bool) : Nat → ByteArray × Bool
  | 0 => (out, ok)
  | f + 1 =>
    let x := rdu64 src (j <<< 3) - lo
    narrow src (wru32 out ((d + j) <<< 2) (x.toUInt32 + base)) lo len base d (j + 1) (ok && x ≤ len) f

/-- `xs.map f`, com uma tarefa por elemento. É o único lugar daqui que cria tarefas. -/
def mapT {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.map fun a => Task.spawn fun _ => f a).map Task.get

theorem mapT_eq {α β : Type} (f : α → β) (xs : List α) : mapT f xs = xs.map f := by
  simp [mapT, Task.spawn, Function.comp_def]

/-- `[0, n)` em trechos de pelo menos 2¹⁶ linhas, no máximo 16. -/
def chunks (n : Nat) : List (Nat × Nat) :=
  let size := max 65536 ((n + 15) / 16)
  (List.range ((n + size - 1) / size)).map fun k => (k * size, min n ((k + 1) * size))

/-- As posições `i`, `i + 1`, … crescem a partir de `prev`, e nenhuma cai no meio de um caractere. Com `ascii`, não é preciso ver os bytes. -/
def rowsOk (ascii : Bool) (offs data : ByteArray) (i : USize) (prev : UInt32) : Nat → Bool
  | 0 => true
  | f + 1 =>
    let z := rdu32 offs (i <<< 2)
    prev ≤ z && (ascii || gbu data z.toUSize &&& 0xC0 != 0x80) && rowsOk ascii offs data (i + 1) z f

/-- O texto inteiro é UTF-8, e as posições crescem de 0 até o fim sem cair no meio de um caractere. -/
def checkText (offs data : ByteArray) (n : Nat) : Except String Unit :=
  let ascii := if h : data.size < 2 ^ 32 then TextBest.asciiT data h 8 else false
  if !ascii && !data.validateUTF8 then bad "the text is not valid UTF-8"
  else
    let rows (p : Nat × Nat) : Bool := rowsOk ascii offs data (p.1 + 1).toUSize (rd32 offs (4 * p.1)) (p.2 - p.1)
    if offs.size = 4 * (n + 1) ∧ rd32 offs 0 = 0 ∧ (rd32 offs (4 * n)).toNat = data.size ∧ (mapT rows (chunks n)).all id then .ok ()
    else bad "the offsets of the text do not increase, go past the end of the data, or split a character"

def tooLong (tot : Nat) : Except String Unit :=
  if tot < 2 ^ 31 then .ok () else bad "a text column is limited to 2 GiB"

def text (wide : Bool) (n : Nat) (parts : List Part) (data : ByteArray) : Except String (ByteArray × ByteArray) := do
  tooLong data.size
  let w := if wide then 8 else 4
  let at' (b : ByteArray) (i : Nat) : Nat := if wide then (rd64 b (8 * i)).toNat else (rd32 b (4 * i)).toNat
  for p in parts do
    if (p.bufs.getD 0 .empty).size ≠ w * (p.rows + 1) then bad "the offsets have the wrong size"
  if let [p] := parts then
    let o := p.bufs.getD 0 .empty
    if !wide && rd32 o 0 == 0 then
      checkText o data n
      return (o, data)
  let mut offs := ByteArray.replicate (4 * (n + 1)) 0
  let mut row := 0
  let mut base := 0
  for p in parts do
    let o := p.bufs.getD 0 .empty
    let (lo, hi) := (at' o 0, at' o p.rows)
    if hi < lo || data.size < base + (hi - lo) then bad "the offsets go past the end of the data"
    if wide then
      let (out, ok) := narrow o offs lo.toUInt64 (hi - lo).toUInt64 base.toUInt32 row.toUSize 1 true p.rows
      offs := out
      unless ok do bad "the offsets go past the end of the data"
    else offs := shiftOffsF o offs row (base.toUInt32 - lo.toUInt32) (p.rows + 1)
    row := row + p.rows
    base := base + (hi - lo)
  checkText offs data n
  return (offs, data)

@[inline] def isValid (valid : Option ByteArray) (r : USize) : Bool :=
  match valid with
  | none => true
  | some v => bitAtU v r

/-- Os tamanhos das vistas, somados. `none` se uma delas sai do seu buffer. Uma linha nula não conta: a vista dela pode ser qualquer coisa. -/
def viewTotal (views : ByteArray) (bufs : Array ByteArray) (valid : Option ByteArray) (row j : USize) (tot : UInt64) : Nat → Option UInt64
  | 0 => some tot
  | f + 1 =>
    if isValid valid (row + j) then
      let p := j <<< 4
      let len := (rdu32 views p).toUInt64
      if len ≤ 12 then viewTotal views bufs valid row (j + 1) (tot + len) f
      else if h : (rdu32 views (p + 8)).toNat < bufs.size then
        if (rdu32 views (p + 12)).toUInt64 + len ≤ bufs[(rdu32 views (p + 8)).toNat].size.toUInt64 then
          viewTotal views bufs valid row (j + 1) (tot + len) f
        else none
      else none
    else viewTotal views bufs valid row (j + 1) tot f

/-- Copia os textos das vistas `j`, `j + 1`, … para `data`, a partir de `o`; o fim do primeiro vai na posição `k` de `offs`. -/
def viewCopy (views : ByteArray) (bufs : Array ByteArray) (valid : Option ByteArray) (row j k o : USize) (offs data : ByteArray) :
    Nat → ByteArray × ByteArray
  | 0 => (offs, data)
  | f + 1 =>
    if isValid valid (row + j) then
      let p := j <<< 4
      let len := (rdu32 views p).toUSize
      let data := if len ≤ 12 then copyBytes views (p + 4) data o len
        else if h : (rdu32 views (p + 8)).toNat < bufs.size then
          copyBytes bufs[(rdu32 views (p + 8)).toNat] (rdu32 views (p + 12)).toUSize data o len
        else data
      let o := o + len
      viewCopy views bufs valid row (j + 1) (k + 1) o (wru32 offs (k <<< 2) o.toUInt32) data f
    else viewCopy views bufs valid row (j + 1) (k + 1) o (wru32 offs (k <<< 2) o.toUInt32) data f

/-- As vistas `[a, b)` de uma parte que começa na linha `row`, como texto comum. -/
def viewText (p : Part) (valid : Option ByteArray) (row a b : Nat) : Except String Part := do
  let v := p.bufs.getD 0 .empty
  let bufs := p.bufs.extract 1 p.bufs.size
  let some tot := viewTotal v bufs valid row.toUSize a.toUSize 0 (b - a) | bad "a view goes past the end of its buffer"
  tooLong tot.toNat
  let (offs, data) := viewCopy v bufs valid row.toUSize a.toUSize 1 0 (ByteArray.replicate (4 * (b - a + 1)) 0)
    (ByteArray.replicate tot.toNat 0) (b - a)
  return { rows := b - a, bit := 0, valid := none, bufs := #[offs, data] }

/-- Cada trecho vira texto comum numa tarefa, e depois `text` junta todos. -/
def views (n : Nat) (parts : List Part) (valid : Option ByteArray) : Except String (ByteArray × ByteArray) := do
  let mut todo := #[]
  let mut row := 0
  for p in parts do
    if (p.bufs.getD 0 .empty).size ≠ 16 * p.rows then bad "the views have the wrong size"
    for (a, b) in chunks p.rows do
      todo := todo.push (p, row, a, b)
    row := row + p.rows
  let done ← (mapT (fun (p, row, a, b) => viewText p valid row a b) todo.toList).mapM id
  let size (p : Part) : Nat := (p.bufs.getD 1 .empty).size
  let tot := done.foldl (fun a p => a + size p) 0
  tooLong tot
  let (data, _) := done.foldl (fun (out, o) p => ((p.bufs.getD 1 .empty).copySlice 0 out o (size p) false, o + size p))
    (ByteArray.replicate tot 0, 0)
  text false n done data

/-! ## Decimais -/

/-- Os valores de 16 bytes em 8. O `Bool` diz se todos os não nulos cabem. -/
def halve (src : ByteArray) (valid : Option ByteArray) (i : USize) (ok : Bool) (out : ByteArray) : Nat → ByteArray × Bool
  | 0 => (out, ok)
  | f + 1 =>
    let lo := rdu64 src (i <<< 4)
    let hi := rdu64 src ((i <<< 4) + 8)
    halve src valid (i + 1) (ok && (hi == sar lo 63 || !isValid valid i)) (wru64 out (i <<< 3) lo) f

/-- Os valores de 8 bytes em 16. -/
def double (src : ByteArray) (i : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let lo := rdu64 src (i <<< 3)
    double src (i + 1) (wru64 (wru64 out (i <<< 4) lo) ((i <<< 4) + 8) (sar lo 63)) f

/-- Os valores de 128 bits, `lo` e `hi` de cada um lado a lado, como no Arrow. -/
def interleave (lo hi : ByteArray) (i : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => interleave lo hi (i + 1) (wru64 (wru64 out (i <<< 4) (rdu64 lo (i <<< 3))) ((i <<< 4) + 8) (rdu64 hi (i <<< 3))) f

/-! ## Da entrada para a tabela -/

structure Col where
  name : String
  type : DType
  layout : String
  parts : List Part
  values : ByteArray

/-- Os valores de largura fixa, como estão no Arrow. No Parquet, e por isso em `mkStore`, os de 8 e 16 bits ocupam palavras de 32,
e os de 128 bits vêm em big-endian; no Arrow, a palavra baixa vem primeiro, em little-endian. -/
def fixedStore (t : DType) (n : Nat) (b : ByteArray) : Except String (t.Store n) := go t.layout
where
  go : (l : Layout) → Except String (l.Store n)
  | .w8 => if h : b.size = n * 1 ∧ b.size < USize.size then .ok ⟨b, h.1, h.2⟩ else bad "wrong size"
  | .w16 => if h : b.size = n * 2 ∧ b.size < USize.size then .ok ⟨b, h.1, h.2⟩ else bad "wrong size"
  | .w128 =>
    if h : b.size = n * 16 ∧ n * 8 < USize.size then
      .ok (Buf128.ofFn n (fun i => ⟨rd64 b (i.val * 16), (rd64 b (i.val * 16 + 8)).toInt64⟩) h.2)
    else bad "wrong size"
  | l => Parquet.mkStore.go n ⟨b, .empty, none⟩ l

def fixedColumn (t : DType) (n : Nat) (b : ByteArray) (valid : Option ByteArray) : Except String (Column t n) := do
  let data ← fixedStore t n b
  match valid with
  | none => .ok { data, valid := none }
  | some v => if h : v.size = (n + 7) / 8 * 1 ∧ v.size < USize.size then .ok { data, valid := some ⟨v, h.1, h.2⟩ } else bad "wrong size"

def build (n : Nat) (c : Col) : Except String (Column c.type n) := do
  if c.parts.foldl (fun a p => a + p.rows) 0 ≠ n then bad "the parts do not add up to the rows of the table"
  -- uma parte vazia pode vir sem posições
  let parts := c.parts.filter (·.rows ≠ 0)
  let valid ← validity n parts
  let isText := c.type == .utf8
  let empty := ByteArray.empty
  match c.layout with
  | "fixed" =>
    if isText || c.type == .bool || c.type matches .decimal128 .. then bad s!"layout fixed does not hold {typeName c.type}"
    match fixedColumn c.type n c.values valid with
    | .ok col => return col
    | .error _ => bad s!"the values have the wrong size for {n} rows of {typeName c.type}"
  | "wide" =>
    if !(c.type matches .decimal .. | .decimal128 ..) then bad s!"layout wide does not hold {typeName c.type}"
    if c.values.size ≠ 16 * n then bad s!"the values have the wrong size for {n} rows of {typeName c.type}"
    -- 16 bytes por valor, como na memória
    if c.type matches .decimal128 .. then return ← fixedColumn c.type n c.values valid
    let (b, ok) := halve c.values valid 0 true (ByteArray.replicate (8 * n) 0) n
    if !ok then bad "a decimal has more than 18 digits"
    fixedColumn c.type n b valid
  | "bits" =>
    if c.type ≠ .bool then bad s!"layout bits does not hold {typeName c.type}"
    Parquet.mkColumn c.type n ⟨← joinBits n (parts.map fun p => (p.rows, p.bit, some (p.bufs.getD 0 empty))), empty, valid⟩
  | l =>
    if !isText then bad s!"layout {l} does not hold {typeName c.type}"
    let (offs, data) ← match l with
      | "text" => text false n parts c.values
      | "large_text" => text true n parts c.values
      | "view" => views n parts valid
      | _ => bad s!"unknown layout {l}"
    Parquet.mkColumn c.type n ⟨data, offs, valid⟩

def get (j : Json) (k : String) : Res Json :=
  match j.get? k with
  | some v => .ok v
  | none => fail "invalid_request" s!"table: missing field {k.quote}"

def parsePart (buf : Json → Res ByteArray) (j : Json) : Res Part := do
  .ok { rows := ← natArg "table" (← get j "rows"), bit := ← natArg "table" (← get j "bit"), valid := ← optArg buf (← get j "valid"),
        bufs := ← (← arrArg "table" (← get j "buffers")).mapM buf }

def parseCol (bufs : Array ByteArray) (j : Json) : Res Col := do
  let buf (j : Json) : Res ByteArray := do
    let k ← natArg "table" j
    match bufs[k]? with
    | some b => .ok b
    | none => fail "invalid_request" s!"table: buffer {k} does not exist"
  .ok { name := ← strArg "table" (← get j "name"), type := ← parseType (← strArg "table" (← get j "type")),
        layout := ← strArg "table" (← get j "layout"), parts := ← (← arrArg "table" (← get j "parts")).toList.mapM (parsePart buf),
        values := (← optArg buf (← get j "values")).getD .empty }

/-- Junta as colunas, na ordem. O erro é o da primeira que falhou. -/
def gather (n : Nat) : (cs : List ((c : Col) × Except String (Column c.type n))) → Res ((σ : Schema) × Cols σ n)
  | [] => .ok ⟨[], .nil⟩
  | ⟨c, r⟩ :: cs => do
    match r with
    | .error e => fail "invalid_argument" s!"column {c.name.quote}: {e}"
    | .ok col =>
      let ⟨σ, rest⟩ ← gather n cs
      .ok ⟨(c.name, c.type) :: σ, .cons c.name col rest⟩

/-- A tabela do pedido `j`, com os buffers `bufs`. Cada coluna é montada numa tarefa. -/
def table (j : Json) (bufs : Array ByteArray) : Res Frame := do
  let n ← natArg "table" (← get j "rows")
  let cs ← (← arrArg "table" (← get j "columns")).toList.mapM (parseCol bufs)
  if cs.isEmpty then fail "unsupported" "a dataframe needs at least one column"
  let _ ← distinct (cs.map fun c => (c.name, c.type))
  if h : n * 8 < USize.size then
    let ⟨σ, cols⟩ ← gather n (mapT (fun c => ⟨c, build n c⟩) cs)
    .ok ⟨σ, { nrows := n, cols, small := h }⟩
  else fail "invalid_argument" "too many rows"

/-! ## Da tabela para a saída -/

/-- `Parquet.rawOf`, com os inteiros de 8 e 16 bits na largura deles, e os decimais em 16 bytes. -/
def raw {t : DType} {n : Nat} (nm : String) (c : Column t n) : Parquet.RawCol :=
  let fixed (w : Nat) (b : ByteArray) : Parquet.RawCol := { name := nm, t, valid := c.valid.map (·.bytes), vals := .fixed w b }
  match (motive := (l : Layout) → l.Store n → Parquet.RawCol) t.layout, c.data with
  | .w8, d => fixed 1 d.bytes
  | .w16, d => fixed 2 d.bytes
  | .w64, d => if t matches .decimal .. then fixed 16 (double d.bytes 0 (ByteArray.replicate (16 * n) 0) n) else fixed 8 d.bytes
  | .w128, d => fixed 16 (interleave d.lo.bytes d.hi.bytes 0 (ByteArray.replicate (16 * n) 0) n)
  | _, _ => Parquet.rawOf nm c

def raws {n : Nat} : {σ : Schema} → Cols σ n → List Parquet.RawCol
  | [], .nil => []
  | _ :: _, .cons nm c rest => raw nm c :: raws rest

/-- Os buffers de uma coluna: nulos, validade, posições (só texto) e valores. As posições começam em 0 e acabam no fim dos valores. -/
def column (n : Nat) (c : Parquet.RawCol) : Nat × Option ByteArray × Option ByteArray × ByteArray :=
  let nulls := match c.valid with | none => 0 | some v => n - popcount v n
  let valid := if nulls == 0 then none else c.valid
  match c.vals with
  | .fixed _ b | .bits b => (nulls, valid, none, b)
  | .str offs data =>
    let (lo, hi) := (rd32 offs 0, (rd32 offs (4 * n)).toNat)
    let offs := if lo == 0 then offs else shiftOffsF offs (ByteArray.replicate (4 * (n + 1)) 0) 0 (0 - lo) (n + 1)
    (nulls, valid, some offs, if lo == 0 && hi == data.size then data else data.extract lo.toNat hi)

/-- Para cada coluna, `[nulos, validade, posições, valores]`, com o tamanho de cada buffer (`null`: não há), e os buffers na mesma ordem. -/
def send (f : Frame) : Json × Array ByteArray :=
  let n := f.2.nrows
  let cs := mapT (column n) (raws f.2.cols)
  let size (b : Option ByteArray) : Json := match b with | none => .null | some b => .int b.size
  cs.foldl (fun (js, out) (nulls, v, o, d) =>
    (js.push (.arr #[.int nulls, size v, size o, .int d.size]), out ++ v.toArray ++ o.toArray |>.push d)) ((#[] : Array Json), #[])
  |> fun (js, out) => (.arr js, out)

/-- Só as colunas `ks`, sem cópia. -/
def pick (f : Frame) (ks : List String) : Res Frame := do
  let ⟨κ, P⟩ ← project f.1 ks
  .ok ⟨κ, { nrows := f.2.nrows, cols := P.cols f.2.cols, small := f.2.small }⟩

end Tabulean.Dyn.Wire
