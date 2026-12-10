/-! Thrift *compact protocol*, genérico e total (com combustível = bytes restantes).
Usado só no footer e nos cabeçalhos de página (fora do caminho quente). -/

namespace Frame.Thrift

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
def str? : Val → Option String | .bin b => String.fromUTF8? b | _ => none
def list? : Val → Option (Array Val) | .list xs => some xs | _ => none
def bool? : Val → Option Bool | .bool b => some b | _ => none
def getInt (v : Val) (id : Nat) : Option Int := (v.field id).bind int?
def getNat (v : Val) (id : Nat) : Option Nat := (v.getInt id).map Int.toNat
def getStr (v : Val) (id : Nat) : Option String := (v.field id).bind str?
def getList (v : Val) (id : Nat) : Array Val := ((v.field id).bind list?).getD #[]
end Val

end Frame.Thrift
