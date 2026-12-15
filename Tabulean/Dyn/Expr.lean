import Tabulean.Dyn.Json
import Tabulean.Dyn.Schema
import Tabulean.Api.ExprNum
import Tabulean.Api.Str
import Tabulean.Api.StrCut
import Tabulean.Api.StrReplace
import Tabulean.Api.DtDate

/-! # Expressões que chegam em JSON

Uma expressão é uma lista com o operador na frente: `[">", ["col", "fare"], ["lit", "int", "10"]]`. `compile` confere
nomes e tipos contra um schema e devolve uma `Expr` da API. O que roda, e o que os teoremas descrevem, é essa `Expr`.

**Literais.** `["lit", "int64", "5"]` tem tipo fixo. `["lit", "int", "5"]` e `["lit", "float", bits]` são os números do Python:
tomam o tipo do outro lado, como no polars. Números vão como texto, e `float` pelos bits, para não perder nada.

**Conversões.** Só as que não perdem valores são feitas sem pedir: `int32` para `int64`, e inteiros e `float32` para
`float64`. Um literal `date` vira `timestamp` (a meia-noite) ao lado de um `timestamp`. O resto pede `cast`. Um operador desconhecido é erro. -/

set_option linter.unusedVariables false

namespace Tabulean.Dyn

/-- Uma expressão de tipo conhecido. -/
abbrev Typed (σ : Schema) := (t : DType) × Expr σ t

/-- Uma expressão, ou um literal que ainda não tem tipo. -/
inductive Term (σ : Schema) where
  | typed {t : DType} (e : Expr σ t)
  | int (n : Int)
  | float (x : Float)
  | null

/-! ## Instâncias por tipo -/

def num? : (t : DType) → Option (NumT t)
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance | _ => none

@[instance_reducible] def ord : (t : DType) → OrdT t
  | .bool => inferInstance | .int32 => inferInstance | .int64 => inferInstance | .float64 => inferInstance
  | .float32 => inferInstance | .utf8 => inferInstance | .timestamp => inferInstance
  | .date => inferInstance

def abs? : (t : DType) → Option (AbsT t)
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance | _ => none

def sign? : (t : DType) → Option (SignT t)
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance | _ => none

def allTypes : List DType := [.bool, .int32, .int64, .float32, .float64, .utf8, .timestamp, .date]

def typeOf? (s : String) : Option DType := allTypes.find? fun t => typeName t == s

def parseType (s : String) : Res DType :=
  match typeOf? s with
  | some t => .ok t
  | none => fail "unsupported_type" s!"unsupported type: {s}; supported types: {", ".intercalate (allTypes.map typeName)}"

/-- Todo tipo tem um nome, e o nome volta ao tipo. -/
theorem typeOf?_typeName (t : DType) : typeOf? (typeName t) = some t := by cases t <;> decide

def mismatch {α : Type} (what : String) : Res α := fail "type_mismatch" what

/-! ## Conversões -/

/-- A conversão sem perda de `t` para `u`, se houver. -/
def widen {σ : Schema} : (t u : DType) → Expr σ t → Option (Expr σ u)
  | .int32, .int64, e => some (e.cast .int64)
  | .int32, .float64, e => some (e.cast .float64)
  | .int64, .float64, e => some (e.cast .float64)
  | .float32, .float64, e => some (.mapK (t := .float32) (u := .float64) "cast[float64]" (fun x => some (Float32.toFloat x))
      (.total (t := .float32) (u := .float64) Float32.toFloat) e)
  | .date, .timestamp, .lit (some d) => d.toTimestamp.map fun t => .lit (t := .timestamp) (some t)
  | t, u, e => if h : t = u then some (h ▸ e) else none

def fitsI32 (n : Int) : Bool := -2147483648 ≤ n && n ≤ 2147483647
def fitsI64 (n : Int) : Bool := -9223372036854775808 ≤ n && n ≤ 9223372036854775807

/-- O tipo de um literal inteiro sozinho: `int32`, ou `int64` se não couber. -/
def intType (n : Int) : DType := if fitsI32 n then .int32 else .int64

/-- O tipo que as duas expressões têm em comum. -/
def join2 (t u : DType) : Option DType :=
  if t = u then some t else match t, u with
  | .int32, .int64 | .int64, .int32 => some .int64
  | .float64, .int32 | .float64, .int64 | .float64, .float32 | .int32, .float64 | .int64, .float64 | .float32, .float64
  | .float32, .int32 | .float32, .int64 | .int32, .float32 | .int64, .float32 => some .float64
  | .date, .timestamp | .timestamp, .date => some .timestamp
  | _, _ => none

namespace Term
variable {σ : Schema}

def describe : Term σ → String
  | .typed (t := t) _ => typeName t
  | .int _ => "an integer" | .float _ => "a float" | .null => "null"

/-- A expressão no tipo `u`. -/
def to (a : Term σ) (u : DType) : Res (Expr σ u) :=
  let no {α : Type} : Res α := mismatch s!"expected {typeName u}, got {a.describe}"
  match a with
  | .typed (t := t) e => match widen t u e with
    | some e => .ok e
    | none => no
  | .null => .ok (.lit none)
  | .int n => match u with
    | .int32 => if fitsI32 n then .ok (.lit (t := .int32) (some (Int32.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int32"
    | .int64 => if fitsI64 n then .ok (.lit (t := .int64) (some (Int64.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int64"
    | .float64 => .ok (.lit (t := .float64) (some (Float.ofInt n)))
    | .float32 => .ok (.lit (t := .float32) (some (Float.ofInt n).toFloat32))
    | _ => no
  | .float x => match u with
    | .float64 => .ok (.lit (t := .float64) (some x))
    | .float32 => .ok (.lit (t := .float32) (some x.toFloat32))
    | _ => no

/-- O tipo da expressão sozinha. `null` sem tipo não serve de coluna. -/
def type (a : Term σ) : Res DType :=
  match a with
  | .typed (t := t) _ => .ok t
  | .int n => if fitsI64 n then .ok (intType n) else fail "invalid_argument" s!"{n} does not fit in int64"
  | .float _ => .ok .float64
  | .null => mismatch "null has no type here; cast it, for example lit(None).cast(tb.Int64)"

def typed' (a : Term σ) : Res (Typed σ) := do let t ← a.type; .ok ⟨t, ← a.to t⟩

/-- O tipo em que `a` e `b` se encontram. -/
def common (op : String) (a b : Term σ) : Res DType := do
  let no {α : Type} : Res α := mismatch s!"'{op}' between {a.describe} and {b.describe}"
  let withLit (t : DType) (n : Int) : Option DType := match t with
    | .int32 => some (intType n)
    | .int64 | .float32 | .float64 => some t
    | _ => none
  let r := match a, b with
    | .typed (t := t) _, .typed (t := u) _ => join2 t u
    | .typed (t := t) _, .int n | .int n, .typed (t := t) _ => withLit t n
    | .typed (t := t) _, .float _ | .float _, .typed (t := t) _ => match t with
      | .int32 | .int64 | .float64 => some .float64
      | .float32 => some .float32
      | _ => none
    | .int n, .int m => some (if fitsI32 n && fitsI32 m then .int32 else .int64)
    | .int _, .float _ | .float _, .int _ | .float _, .float _ => some .float64
    | .null, .null => none
    | _, _ => none
  match a, b, r with
  | _, _, some t => .ok t
  | .null, .null, none => a.type
  | .null, _, none => b.type
  | _, .null, none => a.type
  | _, _, none => no

end Term

/-! ## Operações que a API não tem -/

/-- Divisão inteira e resto como no Python e no polars: a divisão arredonda para baixo, e o resto tem o sinal do
divisor. Divisor zero dá nulo. (`Expr.floordiv` e `%`, em Lean, arredondam na direção do zero.) -/
def floorDiv64 (x y : Int64) : Option Int64 :=
  if y == 0 then none else let q := x / y; some (if x % y != 0 && ((x < 0) != (y < 0)) then q - 1 else q)
def floorMod64 (x y : Int64) : Option Int64 :=
  if y == 0 then none else let r := x % y; some (if r != 0 && ((r < 0) != (y < 0)) then r + y else r)
def floorDiv32 (x y : Int32) : Option Int32 :=
  if y == 0 then none else let q := x / y; some (if x % y != 0 && ((x < 0) != (y < 0)) then q - 1 else q)
def floorMod32 (x y : Int32) : Option Int32 :=
  if y == 0 then none else let r := x % y; some (if r != 0 && ((r < 0) != (y < 0)) then r + y else r)

section
variable {σ : Schema}

def intDiv (op : String) : (t : DType) → Expr σ t → Expr σ t → Res (Term σ)
  | .int64, a, b => .ok (.typed (.zip (t := .int64) (u := .int64) (v := .int64) op (if op == "//" then floorDiv64 else floorMod64) a b))
  | .int32, a, b => .ok (.typed (.zip (t := .int32) (u := .int32) (v := .int32) op (if op == "//" then floorDiv32 else floorMod32) a b))
  | t, _, _ => fail "unsupported" s!"'{op}' is only available for integers, got {typeName t}"

def arith (op : String) (a b : Term σ) : Res (Term σ) := do
  let t ← a.common op b
  let a ← a.to t
  let b ← b.to t
  let some N := num? t
    | if t = .float32 then fail "unsupported" s!"'{op}' is not available for float32; cast to float64 first"
      else mismatch s!"'{op}' needs numbers, got {typeName t}"
  match op with
  | "+" => .ok (.typed (a + b))
  | "-" => .ok (.typed (a - b))
  | "*" => .ok (.typed (a * b))
  | "/" => .ok (.typed (a.truediv b))
  | _ => intDiv op t a b

def compare (op : String) (a b : Term σ) : Res (Term σ) := do
  let t ← a.common op b
  let a ← a.to t
  let b ← b.to t
  let _ := ord t
  .ok (.typed (match op with
    | "==" => a.eq b | "!=" => a.ne b | "<" => a.lt b | "<=" => a.le b | ">" => a.gt b | _ => a.ge b))

/-- As conversões que `widen` não faz. `lossy` trata as que podem dar nulo. -/
def conv : (t u : DType) → Expr σ t → (Expr σ u → Res (Term σ)) → Res (Term σ)
  | .int64, .int32, e, lossy => lossy (e.cast .int32)
  | .float64, .int64, e, lossy => lossy (e.cast .int64)
  | .float64, .int32, e, lossy => lossy ((e.cast .int64).cast .int32)
  | .float32, .int64, e, lossy => do
    let e ← (Term.typed e).to .float64
    lossy (e.cast .int64)
  | .bool, .int32, e, _ => .ok (.typed (e.cast .int32))
  | .bool, .int64, e, _ => .ok (.typed (e.cast .int64))
  | .bool, .float64, e, _ => .ok (.typed ((e.cast .int64).cast .float64))
  | .int32, .bool, e, _ => .ok (.typed (e.cast .bool))
  | .int64, .bool, e, _ => .ok (.typed (e.cast .bool))
  | .int32, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .int32) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .int64, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .int64) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .bool, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .bool) (u := .utf8) "cast[utf8]" (fun x => some (if x then "true" else "false")) e))
  | .timestamp, .date, e, _ => .ok (.typed (e.cast .date))
  -- só as datas além do ano ±290 000, que não cabem em `timestamp`, dão nulo
  | .date, .timestamp, e, _ => .ok (.typed (e.cast .timestamp))
  | t, u, _, _ => fail "unsupported" s!"cast from {typeName t} to {typeName u} is not available"

/-- `cast`. `strict`: um valor que não cabe deveria ser erro; aqui ele vira nulo, então a conversão é recusada. -/
def castTo (a : Term σ) (u : DType) (strict : Bool) : Res (Term σ) := do
  if let .typed (t := t) e := a then
    let lossy (r : Expr σ u) : Res (Term σ) :=
      if strict then
        fail "unsupported" s!"a strict cast from {typeName t} to {typeName u} is not available; pass strict=False to get null where the value does not fit"
      else .ok (.typed r)
    if let some e := widen t u e then return .typed e
    return ← conv t u e lossy
  else match a, u with
    | .float _, .int32 | .float _, .int64 => fail "unsupported" "a float literal cannot be cast to an integer"
    | a, u => do let e ← a.to u; .ok (.typed e)

end

/-! ## Argumentos -/

def badArg {α : Type} (op what : String) (j : Json) : Res α := fail "invalid_request" s!"{op}: expected {what}, got {j.kind}"

def strArg (op : String) (j : Json) : Res String := match j.str? with | some s => .ok s | none => badArg op "a string" j
def intArg (op : String) (j : Json) : Res Int := match j.int? with | some n => .ok n | none => badArg op "an integer" j
def natArg (op : String) (j : Json) : Res Nat := match j.nat? with | some n => .ok n | none => badArg op "a non-negative integer" j
def boolArg (op : String) (j : Json) : Res Bool := match j.bool? with | some n => .ok n | none => badArg op "a boolean" j
def arrArg (op : String) (j : Json) : Res (Array Json) := match j.arr? with | some n => .ok n | none => badArg op "a list" j
def optArg {α : Type} (f : Json → Res α) : Json → Res (Option α)
  | .null => .ok none
  | j => do .ok (some (← f j))

/-- `"15m"` ↦ 15 minutos, como em `dt.truncate` do polars. -/
def parseEvery (s : String) : Res Timestamp.Every := do
  let digits := s.toList.takeWhile Char.isDigit
  let unit := String.ofList (s.toList.drop digits.length)
  let some n := (String.ofList digits).toNat? | fail "invalid_argument" s!"invalid interval: {s.quote}; examples: \"15m\", \"1h\", \"1mo\""
  if n == 0 then fail "invalid_argument" s!"invalid interval: {s.quote}; it must be positive"
  match unit with
  | "us" => .ok (.us n) | "ms" => .ok (.ms n) | "s" => .ok (.s n) | "m" => .ok (.m n) | "h" => .ok (.h n)
  | "d" => .ok (.d n) | "w" => .ok (.w n) | "mo" => .ok (.mo n) | "q" => .ok (.q n) | "y" => .ok (.y n)
  | _ => fail "invalid_argument" s!"invalid interval: {s.quote}; units: us, ms, s, m, h, d, w, mo, q, y"

def parseInt (s : String) : Res Int := match s.toInt? with
  | some n => .ok n
  | none => fail "invalid_request" s!"invalid integer: {s.quote}"

def parseBits (s : String) : Res Float := do
  match s.toNat? with
  | some n => if n < 2 ^ 64 then .ok (Float.ofBits n.toUInt64) else fail "invalid_request" s!"invalid float bits: {s.quote}"
  | none => fail "invalid_request" s!"invalid float bits: {s.quote}"

/-- `["lit", tipo, valor]`. -/
def literal {σ : Schema} (ty : String) (v : Json) : Res (Term σ) := do
  match ty with
  | "null" => .ok .null
  | "int" => .ok (.int (← parseInt (← strArg "lit" v)))
  | "float" | "float64" =>
    let x ← parseBits (← strArg "lit" v)
    .ok (if ty == "float" then .float x else .typed (.lit (t := .float64) (some x)))
  | "bool" => .ok (.typed (.lit (t := .bool) (some (← boolArg "lit" v))))
  | "utf8" => .ok (.typed (.lit (t := .utf8) (some (← strArg "lit" v))))
  | "int32" | "int64" =>
    let a : Term σ := .int (← parseInt (← strArg "lit" v))
    let t ← parseType ty
    .ok (.typed (← a.to t))
  | "timestamp" =>
    let n ← parseInt (← strArg "lit" v)
    if !fitsI64 n then fail "invalid_argument" s!"{n} does not fit in a timestamp"
    .ok (.typed (.lit (t := .timestamp) (some ⟨Int64.ofInt n⟩)))
  | "date" =>
    let n ← parseInt (← strArg "lit" v)
    if !fitsI32 n then fail "invalid_argument" s!"{n} does not fit in a date"
    .ok (.typed (.lit (t := .date) (some ⟨Int32.ofInt n⟩)))
  | _ => fail "unsupported_type" s!"unsupported literal type: {ty}"

/-! ## A tradução -/

/-- As agregações: só valem em `agg` e em `select`. -/
def aggOps : List String :=
  ["sum", "mean", "min", "max", "count", "null_count", "n_unique", "first", "last", "std", "median", "quantile", "len"]

section
variable {σ : Schema}

/-- Funções de `float64` para `float64`. Nos inteiros, as de arredondamento não mudam nada. -/
def floatFn (op : String) (a : Term σ) : Res (Term σ) := do
  if op == "floor" || op == "ceil" || op == "truncate" then
    if let .typed (t := .int64) _ := a then return a
    if let .typed (t := .int32) _ := a then return a
  let e ← a.to .float64
  .ok (.typed (match op with
    | "floor" => e.floor | "ceil" => e.ceil | "truncate" => e.truncate | "sqrt" => e.sqrt | "cbrt" => e.cbrt
    | "exp" => e.exp | _ => e.log))

def floatTest (op : String) (a : Term σ) : Res (Term σ) := do
  let e ← a.to .float64
  .ok (.typed (match op with
    | "is_nan" => e.isNan | "is_not_nan" => e.isNotNan | "is_finite" => e.isFinite | _ => e.isInfinite))

def textFn (op : String) (a : Term σ) (x y z : Json) : Res (Term σ) := do
  let .typed (t := .utf8) e := a | mismatch s!"'{op}' needs utf8, got {a.describe}"
  let s := e.str
  match op with
  | "str.len_chars" => .ok (.typed s.lenChars)
  | "str.len_bytes" => .ok (.typed s.lenBytes)
  | "str.to_lowercase" => .ok (.typed s.toLowercase)
  | "str.to_uppercase" => .ok (.typed s.toUppercase)
  | "str.contains" => .ok (.typed (s.contains (← strArg op x)))
  | "str.starts_with" => .ok (.typed (s.startsWith (← strArg op x)))
  | "str.ends_with" => .ok (.typed (s.endsWith (← strArg op x)))
  | "str.slice" => .ok (.typed (s.slice (← intArg op x) (← optArg (natArg op) y)))
  | "str.head" => .ok (.typed (s.head (← intArg op x)))
  | "str.tail" => .ok (.typed (s.tail (← intArg op x)))
  | "str.replace" => .ok (.typed (s.replace (← strArg op x) (← strArg op y) (← intArg op z)))
  | "str.replace_all" => .ok (.typed (s.replaceAll (← strArg op x) (← strArg op y)))
  | "str.strip_chars" => .ok (.typed (s.stripChars (← optArg (strArg op) x)))
  | "str.strip_chars_start" => .ok (.typed (s.stripCharsStart (← optArg (strArg op) x)))
  | "str.strip_chars_end" => .ok (.typed (s.stripCharsEnd (← optArg (strArg op) x)))
  | "str.strip_prefix" => .ok (.typed (s.stripPrefix (← strArg op x)))
  | "str.strip_suffix" => .ok (.typed (s.stripSuffix (← strArg op x)))
  | _ => fail "unknown_operator" s!"unknown operator: {op}"

/-- `.dt` de uma coluna `date`. As partes da hora não existem. -/
def dayFn (op : String) (e : Expr σ .date) (x : Json) : Res (Term σ) := do
  let d := e.dt
  match op with
  | "dt.year" => .ok (.typed d.year) | "dt.month" => .ok (.typed d.month) | "dt.day" => .ok (.typed d.day)
  | "dt.weekday" => .ok (.typed d.weekday) | "dt.quarter" => .ok (.typed d.quarter)
  | "dt.ordinal_day" => .ok (.typed d.ordinalDay) | "dt.date" => .ok (.typed e)
  | "dt.truncate" => .ok (.typed (d.truncate (← parseEvery (← strArg op x))))
  | "dt.hour" | "dt.minute" | "dt.second" | "dt.millisecond" | "dt.microsecond" => mismatch s!"'{op}' needs timestamp, got date"
  | _ => fail "unknown_operator" s!"unknown operator: {op}"

def dateFn (op : String) (a : Term σ) (x : Json) : Res (Term σ) := do
  if let .typed (t := .date) e := a then return ← dayFn op e x
  let .typed (t := .timestamp) e := a | mismatch s!"'{op}' needs timestamp or date, got {a.describe}"
  let d := e.dt
  match op with
  | "dt.year" => .ok (.typed d.year) | "dt.month" => .ok (.typed d.month) | "dt.day" => .ok (.typed d.day)
  | "dt.weekday" => .ok (.typed d.weekday) | "dt.hour" => .ok (.typed d.hour) | "dt.minute" => .ok (.typed d.minute)
  | "dt.second" => .ok (.typed d.second) | "dt.millisecond" => .ok (.typed d.millisecond)
  | "dt.microsecond" => .ok (.typed d.microsecond) | "dt.quarter" => .ok (.typed d.quarter)
  | "dt.ordinal_day" => .ok (.typed d.ordinalDay) | "dt.date" => .ok (.typed d.date)
  | "dt.truncate" => .ok (.typed (d.truncate (← parseEvery (← strArg op x))))
  | _ => fail "unknown_operator" s!"unknown operator: {op}"

/-- `is_in`: todos os valores no tipo comum. Um nulo na lista não casa com nada. -/
def isIn (a : Term σ) (vs : List (Term σ)) : Res (Term σ) := do
  let vs := vs.filter fun v => !(v matches Term.null)
  let t ← vs.foldlM (fun t v => do (Term.typed (Expr.lit (t := t) none) : Term σ).common "is_in" v) (← a.type)
  let a ← a.to t
  let vs ← vs.mapM fun v => do
    let Expr.lit (some x) ← v.to t | fail "invalid_request" "is_in: expected a list of literals"
    .ok x
  .ok (.typed (a.isIn vs))

/-- Confere e traduz uma expressão. -/
partial def compile (σ : Schema) (j : Json) : Res (Term σ) := do
  let some xs := j.arr? | badArg "expression" "a list" j
  let some op := (xs[0]?.getD Json.null).str? | fail "invalid_request" "expression: expected an operator name"
  let arg (i : Nat) : Json := xs[i]?.getD .null
  let sub (i : Nat) : Res (Term σ) := compile σ (arg i)
  -- número de argumentos depois do operador
  let arity (lo hi : Nat) : Res Unit :=
    if lo + 1 ≤ xs.size && xs.size ≤ hi + 1 then .ok () else fail "invalid_request" s!"{op}: wrong number of arguments ({xs.size - 1})"
  match op with
  | "col" => arity 1 1; let ⟨_, i⟩ ← find σ (← strArg op (arg 1)); .ok (.typed (.col i))
  | "lit" => arity 1 2; literal (← strArg op (arg 1)) (arg 2)
  | "+" | "-" | "*" | "/" | "//" | "%" => arity 2 2; arith op (← sub 1) (← sub 2)
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => arity 2 2; compare op (← sub 1) (← sub 2)
  | "and" => arity 2 2; .ok (.typed (.and (← (← sub 1).to .bool) (← (← sub 2).to .bool)))
  | "or" => arity 2 2; .ok (.typed (.or (← (← sub 1).to .bool) (← (← sub 2).to .bool)))
  | "not" => arity 1 1; .ok (.typed (← (← sub 1).to .bool).not)
  | "neg" =>
    arity 1 1
    let ⟨t, e⟩ ← (← sub 1).typed'
    let some N := num? t | mismatch s!"'neg' needs int32, int64 or float64, got {typeName t}"
    .ok (.typed (-e))
  | "abs" =>
    arity 1 1
    let ⟨t, e⟩ ← (← sub 1).typed'
    let some A := abs? t | mismatch s!"'abs' needs int32, int64 or float64, got {typeName t}"
    .ok (.typed e.abs)
  | "sign" =>
    arity 1 1
    let ⟨t, e⟩ ← (← sub 1).typed'
    let some S := sign? t | mismatch s!"'sign' needs int32, int64 or float64, got {typeName t}"
    .ok (.typed e.sign)
  | "is_null" => arity 1 1; let ⟨_, e⟩ ← (← sub 1).typed'; .ok (.typed e.isNull)
  | "is_not_null" => arity 1 1; let ⟨_, e⟩ ← (← sub 1).typed'; .ok (.typed e.isNotNull)
  | "is_nan" | "is_not_nan" | "is_finite" | "is_infinite" => arity 1 1; floatTest op (← sub 1)
  | "floor" | "ceil" | "truncate" | "sqrt" | "cbrt" | "exp" | "log" => arity 1 1; floatFn op (← sub 1)
  | "round" =>
    arity 2 3
    let a ← sub 1
    let d ← natArg op (arg 2)
    let mode ← match ← optArg (strArg op) (arg 3) with
      | none | some "half_to_even" => pure RoundMode.halfToEven
      | some "half_away_from_zero" => pure .halfAwayFromZero
      | some m => fail "invalid_argument" s!"unknown rounding mode: {m.quote}"
    match a with
    | .typed (t := .int32) _ | .typed (t := .int64) _ => .ok a
    | a => .ok (.typed ((← a.to .float64).round d mode))
  | "fill_null" =>
    arity 2 2
    let a ← sub 1; let b ← sub 2
    let t ← a.common op b
    .ok (.typed (.fillNull (← a.to t) (← b.to t)))
  | "fill_nan" =>
    arity 2 2
    let a ← sub 1
    match ← (← sub 2).to .float64 with
    | .lit (some x) => .ok (.typed ((← a.to .float64).fillNan x))
    | .lit none => let e ← a.to .float64; .ok (.typed (.cond e.isNan (.lit none) e))
    | _ => fail "unsupported" "fill_nan takes a literal"
  | "cond" =>
    arity 3 3
    let c ← (← sub 1).to .bool
    let a ← sub 2; let b ← sub 3
    let t ← a.common "when/then/otherwise" b
    .ok (.typed (.cond c (← a.to t) (← b.to t)))
  | "is_between" =>
    arity 4 4
    let a ← sub 1; let lo ← sub 2; let hi ← sub 3
    let (l, h) ← match ← strArg op (arg 4) with
      | "both" => pure (">=", "<=") | "left" => pure (">=", "<") | "right" => pure (">", "<=") | "none" => pure (">", "<")
      | c => fail "invalid_argument" s!"is_between: closed must be both, left, right or none, got {c.quote}"
    .ok (.typed (.and (← (← compare l a lo).to .bool) (← (← compare h a hi).to .bool)))
  | "is_in" => arity 2 2; isIn (← sub 1) (← (← arrArg op (arg 2)).toList.mapM (compile σ))
  | "clip" =>
    arity 3 3
    let ⟨t, e⟩ ← (← sub 1).typed'
    let _ := ord t
    let bound (j : Json) : Res (Option t.Val) := do
      if j matches Json.null then return none
      let Expr.lit v ← (← compile σ j).to t | fail "unsupported" "clip takes literal bounds"
      .ok v
    match ← bound (arg 2), ← bound (arg 3) with
    | some lo, some hi => .ok (.typed (e.clip lo hi))
    | some lo, none => .ok (.typed (.cond (e.lt (.lit (some lo))) (.lit (some lo)) e))
    | none, some hi => .ok (.typed (.cond (.and (e.gt (.lit (some hi))) (e.eq e)) (.lit (some hi)) e))
    | none, none => .ok (.typed e)
  | "cast" => arity 3 3; castTo (← sub 1) (← parseType (← strArg op (arg 2))) (← boolArg op (arg 3))
  | _ =>
    if op.startsWith "str." then arity 1 4; textFn op (← sub 1) (arg 2) (arg 3) (arg 4)
    else if op.startsWith "dt." then arity 1 2; dateFn op (← sub 1) (arg 2)
    else if aggOps.contains op then
      fail "unsupported" s!"'{op}' is an aggregation; it can only be used in group_by(...).agg(...) and in select(...)"
    else fail "unknown_operator" s!"unknown operator: {op}"

end

/-! ## Listas de expressões -/

/-- Pares `[nome, expressão]`. -/
def named (what : String) (j : Json) : Res (List (String × Json)) := do
  (← arrArg what j).toList.mapM fun p => do
    let q ← arrArg what p
    if q.size ≠ 2 then fail "invalid_request" s!"{what}: expected pairs of name and expression"
    .ok (← strArg what (q[0]?.getD .null), q[1]?.getD .null)

def exprs (σ : Schema) : List (String × Json) → Res ((τ : Schema) × Exprs σ τ)
  | [] => .ok ⟨[], .nil⟩
  | (nm, j) :: rest => do
    let ⟨t, e⟩ ← (← compile σ j).typed'
    let ⟨τ, es⟩ ← exprs σ rest
    .ok ⟨(nm, t) :: τ, .cons nm e es⟩

/-- As colunas que a expressão cita. -/
partial def cited (j : Json) (acc : List String := []) : List String :=
  match j with
  | .arr xs => match xs[0]?.getD .null, xs[1]?.getD .null with
    | .str "col", .str c => if acc.contains c then acc else c :: acc
    | .str "lit", _ => acc
    | _, _ => xs.foldl (fun acc x => cited x acc) acc
  | _ => acc

/-! ## Agregações -/

/-- Uma agregação: `["sum", e]`, `["len"]`, `["quantile", e, q, "nearest"]`. -/
def aggregate (σ : Schema) (j : Json) : Res ((u : DType) × AggExpr σ u) := do
  let some xs := j.arr? | badArg "aggregation" "a list" j
  let op ← strArg "aggregation" (xs[0]?.getD .null)
  if op == "len" then return ⟨.int64, len⟩
  let a ← compile σ (xs[1]?.getD .null)
  let ⟨t, e⟩ ← a.typed'
  let _ := ord t
  match op with
  | "count" => return ⟨_, e.count⟩
  | "null_count" => return ⟨_, e.nullCount⟩
  | "n_unique" => return ⟨_, e.nUnique⟩
  | "first" => return ⟨_, e.first⟩
  | "last" => return ⟨_, e.last⟩
  | "min" => return ⟨_, e.min⟩
  | "max" => return ⟨_, e.max⟩
  | _ => pure ()
  -- `true` conta como 1
  let ⟨t, e⟩ : Typed σ := match t, e with | .bool, e => ⟨.int64, e.cast .int64⟩ | t, e => ⟨t, e⟩
  let some N := num? t
    | if t = .float32 then fail "unsupported" s!"'{op}' is not available for float32; cast to float64 first"
      else fail "type_mismatch" s!"'{op}' needs numbers, got {typeName t}"
  match op with
  | "sum" => return ⟨_, e.sum⟩
  | "mean" => return ⟨_, e.mean⟩
  | "std" => return ⟨_, e.std⟩
  | "median" => return ⟨_, e.median⟩
  | "quantile" =>
    let q ← parseBits (← strArg op (xs[2]?.getD .null))
    if !(0 ≤ q && q ≤ 1) then fail "invalid_argument" "quantile must be between 0 and 1"
    let m ← match ← strArg op (xs[3]?.getD .null) with
      | "nearest" => pure QuantileMethod.nearest | "lower" => pure .lower | "higher" => pure .higher
      | "midpoint" => pure .midpoint | "linear" => pure .linear | "equiprobable" => pure .equiprobable
      | m => fail "invalid_argument" s!"unknown interpolation: {m.quote}"
    return ⟨_, e.quantile q m⟩
  | _ => fail "unknown_operator" s!"unknown aggregation: {op}"

def aggs (σ : Schema) : List (String × Json) → Res ((α : Schema) × Aggs σ α)
  | [] => .ok ⟨[], .nil⟩
  | (nm, j) :: rest => do
    let ⟨t, a⟩ ← aggregate σ j
    let ⟨α, as⟩ ← aggs σ rest
    .ok ⟨(nm, t) :: α, .cons nm a as⟩

/-- Nome interno da agregação `i`. O caractere nulo evita que coincida com uma coluna de verdade. -/
def aggName (i : Nat) : String := s!"\x00{i}"

/-- Tira as agregações de uma expressão: cada uma vira uma coluna, que entra em `acc`. `x.sum() / x.count()` fica
`col 0 / col 1`. -/
partial def extract (j : Json) (acc : Array (String × Json)) : Json × Array (String × Json) :=
  match j with
  | .arr xs => match xs[0]?.getD .null with
    | .str "lit" | .str "col" => (j, acc)
    | .str op =>
      if aggOps.contains op then
        let nm := aggName acc.size
        (.arr #[.str "col", .str nm], acc.push (nm, j))
      else
        let (ys, acc) := xs.foldl (fun (ys, acc) x => let (y, acc) := extract x acc; (ys.push y, acc)) (#[], acc)
        (.arr ys, acc)
    | _ =>
      let (ys, acc) := xs.foldl (fun (ys, acc) x => let (y, acc) := extract x acc; (ys.push y, acc)) (#[], acc)
      (.arr ys, acc)
  | j => (j, acc)

end Tabulean.Dyn
