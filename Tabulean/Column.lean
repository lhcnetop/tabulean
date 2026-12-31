import Tabulean.Bitmap
import Tabulean.StrBuf
import Tabulean.Timestamp
import Tabulean.Decimal

/-! Colunas Arrow tipadas: buffer de valores + bitmap de validade opcional.

`Column.get` é a *denotação* (o que a coluna significa: `Fin n → Option t.Val`).
Toda operação física vem com um lema `get_*` dizendo o que ela faz em termos de `get`. -/

namespace Tabulean

universe u v

/-- Como os valores de uma coluna ficam na memória. Um laço que só copia valores tem um caso por forma, e não por tipo. -/
inductive Layout where
  | bit | w8 | w16 | w32 | w64
  /-- Texto: offsets de 32 bits e bytes. -/
  | str
  deriving DecidableEq, Repr, Inhabited

namespace Layout

/-- Um valor como está no buffer. -/
abbrev Raw : Layout → Type
  | .bit => Bool
  | .w8 => UInt8
  | .w16 => UInt16
  | .w32 => UInt32
  | .w64 => UInt64
  | .str => String

abbrev Store : Layout → Nat → Type
  | .bit, n => Bitmap n
  | .w8, n => Buf UInt8 n
  | .w16, n => Buf UInt16 n
  | .w32, n => Buf UInt32 n
  | .w64, n => Buf UInt64 n
  | .str, n => StrBuf n

@[inline] def load : (l : Layout) → {n : Nat} → l.Store n → Fin n → l.Raw
  | .bit, _, s, i => Bitmap.get s i
  | .w8, _, s, i => Buf.get s i
  | .w16, _, s, i => Buf.get s i
  | .w32, _, s, i => Buf.get s i
  | .w64, _, s, i => Buf.get s i
  | .str, _, s, i => StrBuf.load s i

@[inline] def gather : (l : Layout) → {n m : Nat} → l.Store n → (Fin m → Fin n) → m * 8 < USize.size → l.Store m
  | .bit, _, _, s, idx, h => Bitmap.gather s idx h
  | .w8, _, _, s, idx, h => Buf.gather s idx (by show _ * 1 < _; omega)
  | .w16, _, _, s, idx, h => Buf.gather s idx (by show _ * 2 < _; omega)
  | .w32, _, _, s, idx, h => Buf.gather s idx (by show _ * 4 < _; omega)
  | .w64, _, _, s, idx, h => Buf.gather s idx (by show _ * 8 < _; omega)
  | .str, _, m, s, idx, h => StrBuf.build m (fun i => s.load (idx i)) h

theorem load_gather (l : Layout) {n m : Nat} (s : l.Store n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    l.load (l.gather s idx h) i = l.load s (idx i) := by
  cases l <;> simp [load, gather, StrBuf.load_build]

@[inline] def build : (l : Layout) → (n : Nat) → (Fin n → l.Raw) → n * 8 < USize.size → l.Store n
  | .bit, n, f, h => Bitmap.ofFn n f h
  | .w8, n, f, h => Buf.ofFn n f (by show _ * 1 < _; omega)
  | .w16, n, f, h => Buf.ofFn n f (by show _ * 2 < _; omega)
  | .w32, n, f, h => Buf.ofFn n f (by show _ * 4 < _; omega)
  | .w64, n, f, h => Buf.ofFn n f (by show _ * 8 < _; omega)
  | .str, n, f, h => StrBuf.build n f h

theorem load_build (l : Layout) (n : Nat) (f : Fin n → l.Raw) (h) (i : Fin n) : l.load (l.build n f h) i = f i := by
  cases l <;> simp [load, build, StrBuf.load_build]

end Layout

/-- O que o valor é por dentro: uma data é um `int32` e um instante é um `int64`. Chaves de ordem, de agrupamento e de hash saem daqui. -/
inductive Prim where
  | bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64 | float32 | float64 | utf8
  deriving DecidableEq, Repr, Inhabited

abbrev Prim.layout : Prim → Layout
  | .bool => .bit
  | .int8 | .uint8 => .w8
  | .int16 | .uint16 => .w16
  | .int32 | .uint32 | .float32 => .w32
  | .int64 | .uint64 | .float64 => .w64
  | .utf8 => .str

/-- Os valores estão em correspondência com inteiros de 64 bits que crescem com eles (`Prim.ordCode`)? Nos floats não: `-0.0` e `0.0`
empatam. -/
@[inline] def Prim.exact : Prim → Bool
  | .bool | .int8 | .int16 | .int32 | .int64 | .uint8 | .uint16 | .uint32 | .uint64 => true
  | .float32 | .float64 | .utf8 => false

/-- Inteiro com sinal? Só importa ao alargar um valor de 8 ou 16 bits. -/
@[inline] def Prim.signed : Prim → Bool
  | .int8 | .int16 | .int32 | .int64 => true
  | _ => false

/-- `f p`, com um ramo para cada caso, como `DType.split`. -/
@[inline] def Prim.split {C : Prim → Sort u} (p : Prim) (f : (p : Prim) → C p) : C p :=
  match p with
  | .bool => f .bool
  | .int32 => f .int32
  | .int8 => f .int8
  | .int16 => f .int16
  | .uint8 => f .uint8
  | .uint16 => f .uint16
  | .uint32 => f .uint32
  | .uint64 => f .uint64
  | .int64 => f .int64
  | .float32 => f .float32
  | .float64 => f .float64
  | .utf8 => f .utf8

theorem Prim.split_eq {C : Prim → Sort u} (p : Prim) (f : (p : Prim) → C p) : p.split f = f p := by cases p <;> rfl

inductive DType where
  | bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64 | float64
  | utf8 | float32 | timestamp | date   -- io: strings (offsets int32), FLOAT, TIMESTAMP(MICROS), DATE
  | timestampMs | timestampNs   -- TIMESTAMP(MILLIS) e TIMESTAMP(NANOS)
  | time   -- TIME(NANOS)
  /-- `p` dígitos, `s` deles depois da vírgula, num `int64`. Um par que não existe não compila. -/
  | decimal (p s : Nat) (ok : Decimal.Ok p s := by decide)
  deriving DecidableEq, Repr, Inhabited

namespace DType

/-- Tipo Lean dos valores de uma coluna. -/
abbrev Val : DType → Type
  | .bool => Bool
  | .int32 => Int32
  | .int8 => Int8
  | .int16 => Int16
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .int64 => Int64
  | .float64 => Float
  | .utf8 => String
  | .float32 => Float32
  | .timestamp => Timestamp
  | .date => Date
  | .timestampMs => TimestampMs
  | .timestampNs => TimestampNs
  | .time => Time
  | .decimal p s ok => Decimal p s ok

/-- O que o valor é por dentro. -/
abbrev prim : DType → Prim
  | .bool => .bool
  | .int32 | .date => .int32
  | .int8 => .int8
  | .int16 => .int16
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .int64 | .timestamp | .timestampMs | .timestampNs | .time | .decimal _ _ _ => .int64
  | .float32 => .float32
  | .float64 => .float64
  | .utf8 => .utf8

/-- A forma dos valores na memória. -/
abbrev layout (t : DType) : Layout := t.prim.layout

/-- Armazenamento físico (layout Arrow). -/
abbrev Store (t : DType) (n : Nat) : Type := t.layout.Store n

/-- `f t`, com um ramo por tipo: em cada um o tipo é uma constante, e o compilador gera um laço para ele. Só serve para isso: o valor é `f t`
(`split_eq`), e as provas não abrem os casos. -/
@[inline] def split {C : DType → Sort u} (t : DType) (f : (t : DType) → C t) : C t :=
  match t with
  | .bool => f .bool
  | .int32 => f .int32
  | .int8 => f .int8
  | .int16 => f .int16
  | .uint8 => f .uint8
  | .uint16 => f .uint16
  | .uint32 => f .uint32
  | .uint64 => f .uint64
  | .int64 => f .int64
  | .float64 => f .float64
  | .utf8 => f .utf8
  | .float32 => f .float32
  | .timestamp => f .timestamp
  | .date => f .date
  | .timestampMs => f .timestampMs
  | .timestampNs => f .timestampNs
  | .time => f .time
  | .decimal p s ok => f (.decimal p s ok)

theorem split_eq {C : DType → Sort u} (t : DType) (f : (t : DType) → C t) : t.split f = f t := by cases t <;> rfl

/-- `split` para uma operação de `F t` em `G t`. O dado entra no `match`: com `split` e uma função como resultado, o compilador guardaria
a função escolhida e não faria o laço de cada tipo. -/
@[inline] def splitMap {F : DType → Type u} {G : DType → Type v} (t : DType) (x : F t) (f : (t : DType) → F t → G t) : G t :=
  match t, x with
  | .bool, x => f .bool x
  | .int32, x => f .int32 x
  | .int8, x => f .int8 x
  | .int16, x => f .int16 x
  | .uint8, x => f .uint8 x
  | .uint16, x => f .uint16 x
  | .uint32, x => f .uint32 x
  | .uint64, x => f .uint64 x
  | .int64, x => f .int64 x
  | .float64, x => f .float64 x
  | .utf8, x => f .utf8 x
  | .float32, x => f .float32 x
  | .timestamp, x => f .timestamp x
  | .date, x => f .date x
  | .timestampMs, x => f .timestampMs x
  | .timestampNs, x => f .timestampNs x
  | .time, x => f .time x
  | .decimal p s ok, x => f (.decimal p s ok) x

theorem splitMap_eq {F : DType → Type u} {G : DType → Type v} (t : DType) (x : F t) (f : (t : DType) → F t → G t) :
    t.splitMap x f = f t x := by cases t <;> rfl

/-- `splitMap` com um resultado que não depende de `t`. -/
@[inline] def splitOn {F : DType → Type u} {β : Type v} (t : DType) (x : F t) (f : (t : DType) → F t → β) : β :=
  t.splitMap (G := fun _ => β) x f

theorem splitOn_eq {F : DType → Type u} {β : Type v} (t : DType) (x : F t) (f : (t : DType) → F t → β) : t.splitOn x f = f t x :=
  t.splitMap_eq x f

instance : (t : DType) → Inhabited t.Val
  | .bool => inferInstanceAs (Inhabited Bool)
  | .int32 => inferInstanceAs (Inhabited Int32)
  | .int8 => inferInstanceAs (Inhabited Int8)
  | .int16 => inferInstanceAs (Inhabited Int16)
  | .uint8 => inferInstanceAs (Inhabited UInt8)
  | .uint16 => inferInstanceAs (Inhabited UInt16)
  | .uint32 => inferInstanceAs (Inhabited UInt32)
  | .uint64 => inferInstanceAs (Inhabited UInt64)
  | .int64 => inferInstanceAs (Inhabited Int64)
  | .float64 => inferInstanceAs (Inhabited Float)
  | .utf8 => inferInstanceAs (Inhabited String)
  | .float32 => inferInstanceAs (Inhabited Float32)
  | .timestamp => inferInstanceAs (Inhabited Timestamp)
  | .date => inferInstanceAs (Inhabited Date)
  | .timestampMs => inferInstanceAs (Inhabited TimestampMs)
  | .timestampNs => inferInstanceAs (Inhabited TimestampNs)
  | .time => inferInstanceAs (Inhabited Time)
  | .decimal p s ok => inferInstanceAs (Inhabited (Decimal p s ok))

instance : (t : DType) → ToString t.Val
  | .bool => inferInstanceAs (ToString Bool)
  | .int32 => inferInstanceAs (ToString Int32)
  | .int8 => inferInstanceAs (ToString Int8)
  | .int16 => inferInstanceAs (ToString Int16)
  | .uint8 => inferInstanceAs (ToString UInt8)
  | .uint16 => inferInstanceAs (ToString UInt16)
  | .uint32 => inferInstanceAs (ToString UInt32)
  | .uint64 => inferInstanceAs (ToString UInt64)
  | .int64 => inferInstanceAs (ToString Int64)
  | .float64 => inferInstanceAs (ToString Float)
  | .utf8 => inferInstanceAs (ToString String)
  | .float32 => inferInstanceAs (ToString Float32)
  | .timestamp => inferInstanceAs (ToString Timestamp)
  | .date => inferInstanceAs (ToString Date)
  | .timestampMs => inferInstanceAs (ToString TimestampMs)
  | .timestampNs => inferInstanceAs (ToString TimestampNs)
  | .time => inferInstanceAs (ToString Time)
  | .decimal p s ok => inferInstanceAs (ToString (Decimal p s ok))

/-- Igualdade de valores como no polars: para floats, `NaN == NaN` e `-0.0 == 0.0` (o `==` de
IEEE não serve para agrupar, deduplicar ou juntar). Vale em `group_by`, `unique`, `join`,
`is_in` e nos filtros `==`/`!=`. -/
@[inline] def floatEq (a b : Float) : Bool := (a.isNaN && b.isNaN) || a == b
@[inline] def float32Eq (a b : Float32) : Bool := (a.isNaN && b.isNaN) || a == b

instance : (t : DType) → BEq t.Val
  | .bool => inferInstanceAs (BEq Bool)
  | .int32 => inferInstanceAs (BEq Int32)
  | .int8 => inferInstanceAs (BEq Int8)
  | .int16 => inferInstanceAs (BEq Int16)
  | .uint8 => inferInstanceAs (BEq UInt8)
  | .uint16 => inferInstanceAs (BEq UInt16)
  | .uint32 => inferInstanceAs (BEq UInt32)
  | .uint64 => inferInstanceAs (BEq UInt64)
  | .int64 => inferInstanceAs (BEq Int64)
  | .float64 => ⟨floatEq⟩
  | .utf8 => inferInstanceAs (BEq String)
  | .float32 => ⟨float32Eq⟩
  | .timestamp => inferInstanceAs (BEq Timestamp)
  | .date => inferInstanceAs (BEq Date)
  | .timestampMs => inferInstanceAs (BEq TimestampMs)
  | .timestampNs => inferInstanceAs (BEq TimestampNs)
  | .time => inferInstanceAs (BEq Time)
  | .decimal p s ok => inferInstanceAs (BEq (Decimal p s ok))

/-- O valor a partir do que está no buffer. -/
@[inline] def ofRaw : (t : DType) → t.layout.Raw → t.Val
  | .bool, x => x
  | .int32, x => x.toInt32
  | .int8, x => x.toInt8
  | .int16, x => x.toInt16
  | .uint8, x => x
  | .uint16, x => x
  | .uint32, x => x
  | .uint64, x => x
  | .int64, x => x.toInt64
  | .float64, x => Float.ofBits x
  | .utf8, x => x
  | .float32, x => Float32.ofBits x
  | .timestamp, x => ⟨x.toInt64⟩
  | .date, x => ⟨x.toInt32⟩
  | .timestampMs, x => ⟨x.toInt64⟩
  | .timestampNs, x => ⟨x.toInt64⟩
  | .time, x => ⟨x.toInt64⟩
  | .decimal _ _ _, x => ⟨x.toInt64⟩

/-- O que vai para o buffer. `t.store` recebe um laço por forma e lhe dá a conversão do tipo. Dentro do laço a palavra é um `UInt8`, …, `UInt64`, e não um `t.layout.Raw`: o compilador não sabe o que este é e faria um objeto por valor. -/
@[inline] def store {C : Layout → Type} (t : DType) (bit : (t.Val → Bool) → C .bit) (w8 : (t.Val → UInt8) → C .w8)
    (w16 : (t.Val → UInt16) → C .w16) (w32 : (t.Val → UInt32) → C .w32)
    (w64 : (t.Val → UInt64) → C .w64) (str : (t.Val → String) → C .str) : C t.layout :=
  match t with
  | .bool => bit fun x => x
  | .int32 => w32 fun x => Int32.toUInt32 x
  | .int8 => w8 fun x => Int8.toUInt8 x
  | .int16 => w16 fun x => Int16.toUInt16 x
  | .uint8 => w8 fun x => x
  | .uint16 => w16 fun x => x
  | .uint32 => w32 fun x => x
  | .uint64 => w64 fun x => x
  | .int64 => w64 fun x => Int64.toUInt64 x
  | .float64 => w64 fun x => Float.toBits x
  | .utf8 => str fun x => x
  | .float32 => w32 fun x => Float32.toBits x
  | .timestamp => w64 fun x => (Timestamp.micros x).toUInt64
  | .date => w32 fun x => (Date.days x).toUInt32
  | .timestampMs => w64 fun x => (Instant.ticks x).toUInt64
  | .timestampNs => w64 fun x => (Instant.ticks x).toUInt64
  | .time => w64 fun x => (Time.nanos x).toUInt64
  | .decimal _ _ _ => w64 fun x => (Decimal.units x).toUInt64

/-- Um valor como fica no buffer. -/
@[inline] def toRaw (t : DType) (x : t.Val) : t.layout.Raw :=
  t.store (C := Layout.Raw) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x)

/-- Um caso por tipo, e não a forma e depois o tipo: onde o tipo só é conhecido na execução, seriam dois testes por valor. -/
@[inline] def load : (t : DType) → {n : Nat} → t.Store n → Fin n → t.Val
  | .bool, _, s, i => Bitmap.get s i
  | .int32, _, s, i => (Buf.get s i).toInt32
  | .int8, _, s, i => (Buf.get s i).toInt8
  | .int16, _, s, i => (Buf.get s i).toInt16
  | .uint8, _, s, i => Buf.get s i
  | .uint16, _, s, i => Buf.get s i
  | .uint32, _, s, i => Buf.get s i
  | .uint64, _, s, i => Buf.get s i
  | .int64, _, s, i => (Buf.get s i).toInt64
  | .float64, _, s, i => Float.ofBits (Buf.get s i)
  | .utf8, _, s, i => StrBuf.load s i
  | .float32, _, s, i => Float32.ofBits (Buf.get s i)
  | .timestamp, _, s, i => ⟨(Buf.get s i).toInt64⟩
  | .date, _, s, i => ⟨(Buf.get s i).toInt32⟩
  | .timestampMs, _, s, i => ⟨(Buf.get s i).toInt64⟩
  | .timestampNs, _, s, i => ⟨(Buf.get s i).toInt64⟩
  | .time, _, s, i => ⟨(Buf.get s i).toInt64⟩
  | .decimal _ _ _, _, s, i => ⟨(Buf.get s i).toInt64⟩

theorem load_eq (t : DType) {n : Nat} (s : t.Store n) (i : Fin n) : t.load s i = t.ofRaw (t.layout.load s i) := by
  cases t <;> rfl

@[inline] def gather (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : t.Store m :=
  t.layout.gather s idx h

@[simp] theorem load_gather (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    t.load (t.gather s idx h) i = t.load s (idx i) := by
  rw [load_eq, load_eq, gather, Layout.load_gather]

/-- Forma canônica de um valor após ida e volta pelo armazenamento. É a identidade em todo tipo (`DType.canon_id`, em
`Proof/FloatKey.lean`). Em `float64` e `float32` ela passa pelos bits, por isso não é a identidade por definição. -/
def canon : (t : DType) → t.Val → t.Val
  | .float64, x => Float.ofBits x.toBits
  | .float32, x => Float32.ofBits x.toBits
  | _, x => x

theorem ofRaw_toRaw (t : DType) (x : t.Val) : t.ofRaw (t.toRaw x) = t.canon x := by cases t <;> rfl

/-- Um caso por tipo, e não `store`: em `Column.ofFn` o tipo só é conhecido na execução, e com `store` os tipos da mesma forma
dividem um laço, com a conversão numa chamada indireta por linha. -/
@[inline] def build : (t : DType) → (n : Nat) → (Fin n → t.Val) → n * 8 < USize.size → t.Store n
  | .bool, n, f, h => Bitmap.ofFn n f h
  | .int32, n, f, h => Buf.ofFn n (fun i => Int32.toUInt32 (f i)) (by show _ * 4 < _; omega)
  | .int8, n, f, h => Buf.ofFn n (fun i => Int8.toUInt8 (f i)) (by show _ * 1 < _; omega)
  | .int16, n, f, h => Buf.ofFn n (fun i => Int16.toUInt16 (f i)) (by show _ * 2 < _; omega)
  | .uint8, n, f, h => Buf.ofFn n f (by show _ * 1 < _; omega)
  | .uint16, n, f, h => Buf.ofFn n f (by show _ * 2 < _; omega)
  | .uint32, n, f, h => Buf.ofFn n f (by show _ * 4 < _; omega)
  | .uint64, n, f, h => Buf.ofFn n f h
  | .int64, n, f, h => Buf.ofFn n (fun i => Int64.toUInt64 (f i)) h
  | .float64, n, f, h => Buf.ofFn n (fun i => Float.toBits (f i)) h
  | .utf8, n, f, h => StrBuf.build n f h
  | .float32, n, f, h => Buf.ofFn n (fun i => Float32.toBits (f i)) (by show _ * 4 < _; omega)
  | .timestamp, n, f, h => Buf.ofFn n (fun i => (Timestamp.micros (f i)).toUInt64) h
  | .date, n, f, h => Buf.ofFn n (fun i => (Date.days (f i)).toUInt32) (by show _ * 4 < _; omega)
  | .timestampMs, n, f, h => Buf.ofFn n (fun i => (Instant.ticks (f i)).toUInt64) h
  | .timestampNs, n, f, h => Buf.ofFn n (fun i => (Instant.ticks (f i)).toUInt64) h
  | .time, n, f, h => Buf.ofFn n (fun i => (Time.nanos (f i)).toUInt64) h
  | .decimal p s ok, n, f, h => Buf.ofFn n (fun i => (Decimal.units (f i)).toUInt64) h

theorem build_eq (t : DType) (n : Nat) (f : Fin n → t.Val) (h) : t.build n f h = t.layout.build n (fun i => t.toRaw (f i)) h := by
  cases t <;> rfl

@[simp] theorem load_build (t : DType) (n : Nat) (f : Fin n → t.Val) (h) (i : Fin n) :
    t.load (t.build n f h) i = t.canon (f i) := by
  rw [load_eq, build_eq, Layout.load_build, ofRaw_toRaw]

end DType

structure Column (t : DType) (n : Nat) where
  data : t.Store n
  valid : Option (Bitmap n)

namespace Column
variable {t : DType} {n : Nat}

/-- Denotação: valor da linha `i`, ou `none` se nulo. -/
@[inline] def get (c : Column t n) (i : Fin n) : Option t.Val :=
  match c.valid with
  | none => some (t.load c.data i)
  | some v => if v.get i then some (t.load c.data i) else none

/-- Validade da linha `i`, sem `Option`. -/
@[inline] def validAt (c : Column t n) (i : Fin n) : Bool :=
  match c.valid with
  | none => true
  | some v => v.get i

theorem get_eq_validAt (c : Column t n) (i : Fin n) :
    c.get i = if c.validAt i then some (t.load c.data i) else none := by
  cases c with
  | mk d v => cases v with
    | none => rfl
    | some v => simp only [get, validAt]; by_cases h : v.get i <;> simp [h]

/-- Máscara booleana sem `Option`: `true` sse o valor é `some true`. -/
@[inline] def maskAt (c : Column .bool n) (i : Fin n) : Bool := c.validAt i && DType.load .bool c.data i

theorem maskAt_eq (c : Column .bool n) (i : Fin n) : c.maskAt i = (c.get i == some true) := by
  rw [get_eq_validAt, maskAt]
  cases c.validAt i <;> cases DType.load .bool c.data i <;> rfl

@[specialize] def gather {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : Column t m :=
  { data := t.gather c.data idx h, valid := c.valid.map (·.gather idx h) }

@[simp] theorem get_gather {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    (c.gather idx h).get i = c.get (idx i) := by
  cases c with
  | mk data valid => cases valid <;> simp [gather, get]

/-! ### Colunas com dicionário -/

section Dict
variable {d : Nat}

/-- Escolher linhas de uma coluna com dicionário: os códigos mudam, os textos ficam. -/
theorem get_gather_dict {m : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) (u) (v : Option (Bitmap n)) (idx : Fin m → Fin n) (h h') (j : Fin m) :
    (⟨.dict (codes.gather idx h) vals u, v.map (·.gather idx h')⟩ : Column .utf8 m).get j = (⟨.dict codes vals u, v⟩ : Column .utf8 n).get (idx j) := by
  have e : DType.load .utf8 (StrBuf.dict (codes.gather idx h) vals u) j = DType.load .utf8 (StrBuf.dict codes vals u) (idx j) :=
    StrBuf.load_dict_gather codes vals u idx h j
  cases v <;> simp [get, e]

/-- Uma função do texto, calculada uma vez por texto do dicionário. -/
theorem get_map_dict (f : String → String) (codes : Buf UInt32 n) (vals vals' : TextBuf d) (u u') (v : Option (Bitmap n))
    (hv : ∀ k, vals'.load k = f (vals.load k)) (i : Fin n)
    (h : (⟨.dict codes vals u, v⟩ : Column .utf8 n).validAt i = true → (codes.get i).toNat < d) :
    (⟨.dict codes vals' u', v⟩ : Column .utf8 n).get i = ((⟨.dict codes vals u, v⟩ : Column .utf8 n).get i).map f := by
  rw [get_eq_validAt, get_eq_validAt]
  by_cases hi : (⟨.dict codes vals u, v⟩ : Column .utf8 n).validAt i = true
  · rw [if_pos hi, if_pos (show (⟨.dict codes vals' u', v⟩ : Column .utf8 n).validAt i = true from hi)]
    exact congrArg some (StrBuf.load_dict_map f codes vals vals' u u' hv i (h hi))
  · rw [if_neg hi, if_neg (show ¬ (⟨.dict codes vals' u', v⟩ : Column .utf8 n).validAt i = true from hi)]; rfl

/-- Duas linhas não nulas têm o mesmo texto se, e só se, têm o mesmo código. -/
theorem get_eq_iff_dict (codes : Buf UInt32 n) (vals : TextBuf d) (u : PLift vals.AllDistinct) (v : Option (Bitmap n)) (i j : Fin n)
    (vi : (⟨.dict codes vals (some u), v⟩ : Column .utf8 n).validAt i = true) (vj : (⟨.dict codes vals (some u), v⟩ : Column .utf8 n).validAt j = true)
    (hi : (codes.get i).toNat < d) (hj : (codes.get j).toNat < d) :
    (⟨.dict codes vals (some u), v⟩ : Column .utf8 n).get i = (⟨.dict codes vals (some u), v⟩ : Column .utf8 n).get j ↔ codes.get i = codes.get j := by
  rw [get_eq_validAt, get_eq_validAt, if_pos vi, if_pos vj, Option.some_inj]
  exact StrBuf.load_dict_eq_iff codes vals u i j hi hj

end Dict

/-- Constrói a partir de uma função de valores possivelmente nulos. -/
def ofFn (n : Nat) (f : Fin n → Option t.Val) (h : n * 8 < USize.size) : Column t n :=
  { data := t.build n (fun i => (f i).getD default) h,
    valid := some (Bitmap.ofFn n (fun i => (f i).isSome) h) }

@[simp] theorem get_ofFn (n : Nat) (f : Fin n → Option t.Val) (h) (i : Fin n) :
    (ofFn n f h).get i = (f i).map t.canon := by
  simp only [ofFn, get, Bitmap.get_ofFn, DType.load_build]
  cases f i <;> simp

/-- Sem nulos: não aloca bitmap de validade. -/
def ofFnDense (n : Nat) (f : Fin n → t.Val) (h : n * 8 < USize.size) : Column t n :=
  { data := t.build n f h, valid := none }

@[simp] theorem get_ofFnDense (n : Nat) (f : Fin n → t.Val) (h) (i : Fin n) :
    (ofFnDense n f h).get i = some (t.canon (f i)) := by
  simp [ofFnDense, get]

def nullCount (c : Column t n) : Nat :=
  match c.valid with
  | none => 0
  | some v => n - v.popcount

end Column
end Tabulean
