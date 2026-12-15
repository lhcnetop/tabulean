import Tabulean.Bitmap
import Tabulean.Utf8
import Tabulean.Timestamp

/-! Colunas Arrow tipadas: buffer de valores + bitmap de validade opcional.

`Column.get` é a *denotação* (o que a coluna significa: `Fin n → Option t.Val`).
Toda operação física vem com um lema `get_*` dizendo o que ela faz em termos de `get`. -/

namespace Tabulean

inductive DType where
  | bool | int32 | int64 | float64
  | utf8 | float32 | timestamp | date   -- io: strings (offsets int32), FLOAT, TIMESTAMP(MICROS), DATE
  deriving DecidableEq, Repr, Inhabited

namespace DType

/-- Tipo Lean dos valores de uma coluna. -/
abbrev Val : DType → Type
  | .bool => Bool
  | .int32 => Int32
  | .int64 => Int64
  | .float64 => Float
  | .utf8 => String
  | .float32 => Float32
  | .timestamp => Timestamp
  | .date => Date

/-- Armazenamento físico (layout Arrow). -/
abbrev Store : DType → Nat → Type
  | .bool, n => Bitmap n
  | .int32, n => Buf UInt32 n
  | .int64, n => Buf UInt64 n
  | .float64, n => Buf UInt64 n
  | .utf8, n => StrBuf n
  | .float32, n => Buf UInt32 n
  | .timestamp, n => Buf UInt64 n
  | .date, n => Buf UInt32 n

instance : (t : DType) → Inhabited t.Val
  | .bool => inferInstanceAs (Inhabited Bool)
  | .int32 => inferInstanceAs (Inhabited Int32)
  | .int64 => inferInstanceAs (Inhabited Int64)
  | .float64 => inferInstanceAs (Inhabited Float)
  | .utf8 => inferInstanceAs (Inhabited String)
  | .float32 => inferInstanceAs (Inhabited Float32)
  | .timestamp => inferInstanceAs (Inhabited Timestamp)
  | .date => inferInstanceAs (Inhabited Date)

instance : (t : DType) → ToString t.Val
  | .bool => inferInstanceAs (ToString Bool)
  | .int32 => inferInstanceAs (ToString Int32)
  | .int64 => inferInstanceAs (ToString Int64)
  | .float64 => inferInstanceAs (ToString Float)
  | .utf8 => inferInstanceAs (ToString String)
  | .float32 => inferInstanceAs (ToString Float32)
  | .timestamp => inferInstanceAs (ToString Timestamp)
  | .date => inferInstanceAs (ToString Date)

/-- Igualdade de valores como no polars: para floats, `NaN == NaN` e `-0.0 == 0.0` (o `==` de
IEEE não serve para agrupar, deduplicar ou juntar). Vale em `group_by`, `unique`, `join`,
`is_in` e nos filtros `==`/`!=`. -/
@[inline] def floatEq (a b : Float) : Bool := (a.isNaN && b.isNaN) || a == b
@[inline] def float32Eq (a b : Float32) : Bool := (a.isNaN && b.isNaN) || a == b

instance : (t : DType) → BEq t.Val
  | .bool => inferInstanceAs (BEq Bool)
  | .int32 => inferInstanceAs (BEq Int32)
  | .int64 => inferInstanceAs (BEq Int64)
  | .float64 => ⟨floatEq⟩
  | .utf8 => inferInstanceAs (BEq String)
  | .float32 => ⟨float32Eq⟩
  | .timestamp => inferInstanceAs (BEq Timestamp)
  | .date => inferInstanceAs (BEq Date)

@[inline] def load : (t : DType) → {n : Nat} → t.Store n → Fin n → t.Val
  | .bool, _, s, i => Bitmap.get s i
  | .int32, _, s, i => (Buf.get s i).toInt32
  | .int64, _, s, i => (Buf.get s i).toInt64
  | .float64, _, s, i => Float.ofBits (Buf.get s i)
  | .utf8, _, s, i => StrBuf.load s i
  | .float32, _, s, i => Float32.ofBits (Buf.get s i)
  | .timestamp, _, s, i => ⟨(Buf.get s i).toInt64⟩
  | .date, _, s, i => ⟨(Buf.get s i).toInt32⟩

@[inline] def gather : (t : DType) → {n m : Nat} → t.Store n → (Fin m → Fin n) → m * 8 < USize.size → t.Store m
  | .bool, _, _, s, idx, h => Bitmap.gather s idx h
  | .int32, _, _, s, idx, h => Buf.gather s idx (by show _ * 4 < _; omega)
  | .int64, _, _, s, idx, h => Buf.gather s idx (by show _ * 8 < _; omega)
  | .float64, _, _, s, idx, h => Buf.gather s idx (by show _ * 8 < _; omega)
  | .utf8, _, m, s, idx, h => StrBuf.build m (fun i => s.load (idx i)) h
  | .float32, _, _, s, idx, h => Buf.gather s idx (by show _ * 4 < _; omega)
  | .timestamp, _, _, s, idx, h => Buf.gather s idx (by show _ * 8 < _; omega)
  | .date, _, _, s, idx, h => Buf.gather s idx (by show _ * 4 < _; omega)

@[simp] theorem load_gather (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    t.load (t.gather s idx h) i = t.load s (idx i) := by
  cases t <;> simp [load, gather, StrBuf.load_build]

/-- Forma canônica de um valor após ida e volta pelo armazenamento. É a identidade,
exceto em `float64`, onde é `Float.ofBits ∘ Float.toBits` (identidade em runtime, mas
o Lean não tem esse lema porque `Float` é opaco). -/
def canon : (t : DType) → t.Val → t.Val
  | .float64, x => Float.ofBits x.toBits
  | .float32, x => Float32.ofBits x.toBits
  | _, x => x

@[inline] def build : (t : DType) → (n : Nat) → (Fin n → t.Val) → n * 8 < USize.size → t.Store n
  | .bool, n, f, h => Bitmap.ofFn n f h
  | .int32, n, f, h => Buf.ofFn n (fun i => (f i).toUInt32) (by show _ * 4 < _; omega)
  | .int64, n, f, h => Buf.ofFn n (fun i => (f i).toUInt64) (by show _ * 8 < _; omega)
  | .float64, n, f, h => Buf.ofFn n (fun i => (f i).toBits) (by show _ * 8 < _; omega)
  | .utf8, n, f, h => StrBuf.build n f h
  | .float32, n, f, h => Buf.ofFn n (fun i => (f i).toBits) (by show _ * 4 < _; omega)
  | .timestamp, n, f, h => Buf.ofFn n (fun i => (f i).micros.toUInt64) (by show _ * 8 < _; omega)
  | .date, n, f, h => Buf.ofFn n (fun i => (f i).days.toUInt32) (by show _ * 4 < _; omega)

@[simp] theorem load_build (t : DType) (n : Nat) (f : Fin n → t.Val) (h) (i : Fin n) :
    t.load (t.build n f h) i = t.canon (f i) := by
  cases t <;> simp [load, build, canon, StrBuf.load_build] <;> rfl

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
