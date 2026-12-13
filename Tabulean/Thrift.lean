/-! Thrift *compact protocol*, genérico e total (com combustível = bytes restantes).
Usado só no footer e nos cabeçalhos de página (fora do caminho quente). -/

namespace Tabulean.Thrift

inductive Val where
  | bool (b : Bool)
  | int (v : Int)          -- i8/i16/i32/i64
  | dbl (bits : UInt64)
  | bin (b : ByteArray)
  | list (xs : Array Val)
  | map (kvs : Array (Val × Val))
  | struct (fields : Array (Nat × Val))
  deriving Inhabited

structure R where
  b : ByteArray
  pos : Nat

abbrev P := StateT R (Except String)

def byte : P UInt8 := do
  let r ← get
  if h : r.pos < r.b.size then set { r with pos := r.pos + 1 }; pure r.b[r.pos]
  else throw s!"thrift: fim inesperado em {r.pos}"

def varint : P Nat := do
  let mut acc := 0
  let mut sh := 0
  for _ in [0:10] do
    let x ← byte
    acc := acc ||| ((x &&& 0x7f).toNat <<< sh)
    if x &&& 0x80 == 0 then return acc
    sh := sh + 7
  throw "thrift: varint longo demais"

def zigzag (n : Nat) : Int := if n % 2 == 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int) - 1

def bytes (n : Nat) : P ByteArray := do
  let r ← get
  if r.pos + n ≤ r.b.size then set { r with pos := r.pos + n }; pure (r.b.extract r.pos (r.pos + n))
  else throw "thrift: binário além do fim"

/-- Lê um valor do tipo compacto `ty`. `fuel` limita a profundidade/quantidade (totalidade). -/
def value : Nat → UInt8 → P Val
  | 0, _ => throw "thrift: combustível esgotado"
  | fuel + 1, ty => do
    match ty with
    | 1 => pure (.bool true)
    | 2 => pure (.bool false)
    | 3 => do let x ← byte; pure (.int (if x ≥ 128 then (x.toNat : Int) - 256 else x.toNat))
    | 4 | 5 | 6 => do pure (.int (zigzag (← varint)))
    | 7 => do
      let bs ← bytes 8
      let mut v : UInt64 := 0
      for i in [0:8] do v := v ||| ((bs.get! i).toUInt64 <<< (8 * i).toUInt64)
      pure (.dbl v)
    | 8 => do let n ← varint; pure (.bin (← bytes n))
    | 9 | 10 => do
      let h ← byte
      let n ← if h >>> 4 == 15 then varint else pure (h >>> 4).toNat
      let et := h &&& 0x0f
      let mut xs := #[]
      for _ in [0:n] do
        if et == 1 || et == 2 then
          let x ← byte; xs := xs.push (.bool (x == 1))
        else xs := xs.push (← value fuel et)
      pure (.list xs)
    | 11 => do
      let n ← varint
      if n == 0 then return .map #[]
      let kv ← byte
      let mut xs := #[]
      for _ in [0:n] do
        let k ← value fuel (kv >>> 4)
        let v ← value fuel (kv &&& 0x0f)
        xs := xs.push (k, v)
      pure (.map xs)
    | 12 => do
      let mut fs := #[]
      let mut last := 0
      for _ in [0:fuel] do
        let h ← byte
        if h == 0 then return .struct fs
        let d := (h >>> 4).toNat
        let fid ← if d == 0 then do pure (zigzag (← varint)).toNat else pure (last + d)
        last := fid
        fs := fs.push (fid, ← value fuel (h &&& 0x0f))
      throw "thrift: struct longa demais"
    | t => throw s!"thrift: tipo desconhecido {t}"

/-- Lê uma struct a partir de `pos`; devolve a struct e a posição final. -/
def readStruct (b : ByteArray) (pos : Nat) : Except String (Val × Nat) := do
  let (v, r) ← (value (b.size - pos + 2) 12).run ⟨b, pos⟩
  pure (v, r.pos)

namespace Val
def field (v : Val) (id : Nat) : Option Val :=
  match v with
  | .struct fs => (fs.find? (·.1 == id)).map (·.2)
  | _ => none
def int? : Val → Option Int | .int v => some v | _ => none
def bin? : Val → Option ByteArray | .bin b => some b | _ => none
def str? : Val → Option String | .bin b => String.fromUTF8? b | _ => none
def list? : Val → Option (Array Val) | .list xs => some xs | _ => none
def bool? : Val → Option Bool | .bool b => some b | _ => none
def getInt (v : Val) (id : Nat) : Option Int := (v.field id).bind int?
def getNat (v : Val) (id : Nat) : Option Nat := (v.getInt id).map Int.toNat
def getStr (v : Val) (id : Nat) : Option String := (v.field id).bind str?
def getList (v : Val) (id : Nat) : Array Val := ((v.field id).bind list?).getD #[]
end Val

end Tabulean.Thrift

/-! ## Escrita (compact protocol) -/

namespace Tabulean.Thrift

/-- Valor a escrever, com o tipo Thrift explícito (os leitores checam o tipo do campo). -/
inductive W where
  | bool (b : Bool)
  | i32 (v : Int)
  | i64 (v : Int)
  | bin (b : ByteArray)
  | list (elemType : UInt8) (xs : Array W)
  | struct (fields : Array (Nat × W))
  deriving Inhabited

namespace W

def str (s : String) : W := .bin s.toUTF8
def empty : W := .struct #[]

/-- Tipo compacto do valor (bool num campo usa 1/2; em lista, 1). -/
def ctype : W → UInt8
  | .bool _ => 1 | .i32 _ => 5 | .i64 _ => 6 | .bin _ => 8 | .list _ _ => 9 | .struct _ => 12

def varint (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut o := out
  let mut v := n
  for _ in [0:10] do
    if v < 128 then return o.push v.toUInt8
    o := o.push ((v % 128) + 128).toUInt8
    v := v / 128
  return o

def zigzag (v : Int) : Nat := if v ≥ 0 then 2 * v.toNat else 2 * (-v).toNat - 1

mutual
def writeVal (out : ByteArray) : W → ByteArray
  | .bool b => out.push (if b then 1 else 2)
  | .i32 v | .i64 v => varint out (zigzag v)
  | .bin b => varint out b.size ++ b
  | .list et xs =>
    let out := if xs.size < 15 then out.push ((xs.size.toUInt8 <<< 4) ||| et)
      else varint (out.push (0xF0 ||| et)) xs.size
    writeList out xs.toList
  | .struct fs => (writeFields out 0 fs.toList).push 0
def writeList (out : ByteArray) : List W → ByteArray
  | [] => out
  | x :: xs => writeList (writeVal out x) xs
def writeFields (out : ByteArray) (last : Nat) : List (Nat × W) → ByteArray
  | [] => out
  | (id, v) :: rest =>
    let ty : UInt8 := match v with | .bool b => if b then 1 else 2 | v => v.ctype
    let out := if id > last && id - last ≤ 15 then out.push (((id - last).toUInt8 <<< 4) ||| ty)
      else varint (out.push ty) (zigzag id)
    let out := match v with | .bool _ => out | v => writeVal out v
    writeFields out id rest
end

def encode (v : W) : ByteArray := writeVal .empty v

end W
end Tabulean.Thrift
