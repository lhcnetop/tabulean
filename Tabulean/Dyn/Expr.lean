import Tabulean.Dyn.Json
import Tabulean.Dyn.Schema
import Tabulean.Dyn.Functions
import Tabulean.Api.DecimalOps

/-! # Expressões que chegam em JSON

Uma expressão é uma lista com o operador na frente: `[">", ["col", "fare"], ["lit", "int", "10"]]`. `compile` confere
nomes e tipos contra um schema e devolve uma `Expr` da API. O que roda, e o que os teoremas descrevem, é essa `Expr`.

**Literais.** `["lit", "int64", "5"]` tem tipo fixo. `["lit", "int", "5"]` e `["lit", "float", bits]` são os números do Python:
tomam o tipo do outro lado, como no polars. Números vão como texto, e `float` pelos bits, para não perder nada.

**Conversões.** Só as que não perdem valores são feitas sem pedir: de um inteiro para outro onde ele cabe, e de inteiros e `float32`
para `float64`. Um literal `date` vira `timestamp` (a meia-noite) ao lado de um `timestamp`. O resto pede `cast`. Um operador desconhecido é erro.

**Unidades de tempo.** A exceção é a mistura de `timestamp_ms`, `timestamp` e `timestamp_ns`: como no polars, os dois lados vão para a unidade menos
precisa, com arredondamento para baixo. `is_in` compara os instantes exatos, também como no polars. `join` e `concat` pedem `cast`. -/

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
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance
  | .int8 => some inferInstance | .int16 => some inferInstance | .uint8 => some inferInstance | .uint16 => some inferInstance
  | .uint32 => some inferInstance | .uint64 => some inferInstance
  | _ => none

@[instance_reducible] def ord : (t : DType) → OrdT t
  | .bool => inferInstance | .int8 => inferInstance | .int16 => inferInstance | .uint8 => inferInstance | .uint16 => inferInstance
  | .uint32 => inferInstance | .uint64 => inferInstance
  | .int32 => inferInstance | .int64 => inferInstance | .float64 => inferInstance
  | .float32 => inferInstance | .utf8 => inferInstance | .timestamp => inferInstance
  | .date => inferInstance | .timestampMs => inferInstance | .timestampNs => inferInstance | .time => inferInstance
  | .decimal _ _ _ => inferInstance | .decimal128 _ _ _ => inferInstance

/-- As contas dos decimais (`Api/DecimalOps.lean`), nos dois tamanhos. -/
def dec? : (t : DType) → Option (DecT t)
  | .decimal _ _ _ => some inferInstance | .decimal128 _ _ _ => some inferInstance
  | _ => none

def abs? : (t : DType) → Option (AbsT t)
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance
  | .int8 => some inferInstance | .int16 => some inferInstance | .uint8 => some inferInstance | .uint16 => some inferInstance
  | .uint32 => some inferInstance | .uint64 => some inferInstance
  | _ => none

def sign? : (t : DType) → Option (SignT t)
  | .int32 => some inferInstance | .int64 => some inferInstance | .float64 => some inferInstance
  | .int8 => some inferInstance | .int16 => some inferInstance | .uint8 => some inferInstance | .uint16 => some inferInstance
  | .uint32 => some inferInstance | .uint64 => some inferInstance
  | _ => none

def allTypes : List DType := [.bool, .int8, .int16, .uint8, .uint16, .uint32, .uint64, .int32, .int64, .float32, .float64, .utf8, .timestamp, .date, .timestampMs, .timestampNs, .time]

/-- Todos os decimais: 18 precisões, e para cada uma as escalas de 0 a ela. -/
def allDecimals : List DType :=
  (List.range 19).flatMap fun p => (List.range 19).filterMap fun s => if h : Decimal.Ok p s then some (.decimal p s h) else none

/-- Os decimais de 19 a 38 dígitos (`decimal128`). A precisão é achada pelo começo do nome, para não comparar com todos. -/
def dec128Of? (s : String) : Option DType :=
  (List.range 39).findSome? fun p =>
    if 19 ≤ p ∧ s.startsWith s!"decimal({p}," then
      (List.range (p + 1)).findSome? fun q =>
        if h : Decimal128.Ok p q then (if typeName (.decimal128 p q h) == s then some (.decimal128 p q h) else none) else none
    else none

def typeOf? (s : String) : Option DType :=
  (allTypes.find? fun t => typeName t == s).orElse fun _ => (dec128Of? s).orElse fun _ => allDecimals.find? fun t => typeName t == s

def parseType (s : String) : Res DType :=
  match typeOf? s with
  | some t => .ok t
  | none => fail "unsupported_type" s!"unsupported type: {s}; supported types: {", ".intercalate (allTypes.map typeName)}, decimal(precision,scale) with precision up to 38"

/-- Todo tipo tem um nome, e o nome volta ao tipo. -/
theorem typeOf?_typeName (t : DType) : typeOf? (typeName t) = some t := by
  cases t
  case decimal p s ok =>
    have all : ∀ p < 19, ∀ s < 19, ∀ h : Decimal.Ok p s, typeOf? (typeName (.decimal p s h)) = some (.decimal p s h) := by decide +kernel
    exact all p (by have := ok.2.1; omega) s (by have := ok.2.1; have := ok.2.2; omega) ok
  case decimal128 p s ok =>
    have all : ∀ p < 39, ∀ s < 39, ∀ h : Decimal128.Ok p s, typeOf? (typeName (.decimal128 p s h)) = some (.decimal128 p s h) := by
      decide +kernel
    exact all p (by have := ok.2.1; omega) s (by have := ok.2.1; have := ok.2.2; omega) ok
  all_goals decide

def mismatch {α : Type} (what : String) : Res α := fail "type_mismatch" what

/-! ## Conversões -/

/-- Um inteiro de 8 ou 16 bits cabe inteiro em `float32`. -/
def toF32 {σ : Schema} {t : DType} (f : t.Val → Float32) (e : Expr σ t) : Expr σ .float32 :=
  .mapK (t := t) (u := .float32) "cast[float32]" (fun x => some (f x)) (.total (t := t) (u := .float32) f) e

/-- `n · 10⁻ˢ` em `u`, se couber sem arredondar. -/
def exactDec {u : DType} [DecT u] (n : Int) (s : Nat) : Option u.Val :=
  let s' := DecT.scale u
  if s ≤ s' then DecT.ofUnits? (n * 10 ^ (s' - s))
  else if n % 10 ^ (s - s') = 0 then DecT.ofUnits? (n / 10 ^ (s - s')) else none

/-- A conversão que se faz sem pedir, de `t` para `u`, se houver: sem perda, ou para uma unidade de tempo menos precisa. Literais vão para qualquer
unidade. -/
def widen {σ : Schema} : (t u : DType) → Expr σ t → Option (Expr σ u)
  | .int32, .int64, e => some (e.cast .int64)
  | .int32, .float64, e => some (e.cast .float64)
  | .int64, .float64, e => some (e.cast .float64)
  | .int8, .int16, e => some (e.cast .int16) | .int8, .int32, e => some (e.cast .int32) | .int8, .int64, e => some (e.cast .int64) | .int8, .float64, e => some (e.cast .float64)
  | .int16, .int32, e => some (e.cast .int32) | .int16, .int64, e => some (e.cast .int64) | .int16, .float64, e => some (e.cast .float64)
  | .uint8, .int16, e => some (e.cast .int16) | .uint8, .uint16, e => some (e.cast .uint16) | .uint8, .int32, e => some (e.cast .int32) | .uint8, .int64, e => some (e.cast .int64) | .uint8, .float64, e => some (e.cast .float64)
  | .uint16, .int32, e => some (e.cast .int32) | .uint16, .int64, e => some (e.cast .int64) | .uint16, .float64, e => some (e.cast .float64)
  | .uint8, .uint32, e => some (e.cast .uint32) | .uint8, .uint64, e => some (e.cast .uint64) | .uint16, .uint32, e => some (e.cast .uint32) | .uint16, .uint64, e => some (e.cast .uint64)
  | .uint32, .uint64, e => some (e.cast .uint64) | .uint32, .int64, e => some (e.cast .int64) | .uint32, .float64, e => some (e.cast .float64) | .uint64, .float64, e => some (e.cast .float64)
  | .int8, .float32, e => some (toF32 (t := .int8) (fun x : Int8 => (Float.ofInt x.toInt).toFloat32) e)
  | .int16, .float32, e => some (toF32 (t := .int16) (fun x : Int16 => (Float.ofInt x.toInt).toFloat32) e)
  | .uint8, .float32, e => some (toF32 (t := .uint8) (fun x : UInt8 => (Float.ofInt x.toNat).toFloat32) e)
  | .uint16, .float32, e => some (toF32 (t := .uint16) (fun x : UInt16 => (Float.ofInt x.toNat).toFloat32) e)
  | .float32, .float64, e => some (.mapK (t := .float32) (u := .float64) "cast[float64]" (fun x => some (Float32.toFloat x))
      (.total (t := .float32) (u := .float64) Float32.toFloat) e)
  | .date, .timestamp, .lit (some d) => d.toTimestamp.map fun t => .lit (t := .timestamp) (some t)
  | .date, .timestampMs, .lit (some d) => (Instant.ofDate d).map fun t => .lit (t := .timestampMs) (some t)
  | .date, .timestampNs, .lit (some d) => (Instant.ofDate d).map fun t => .lit (t := .timestampNs) (some t)
  | .timestamp, .timestampMs, .lit (some x) => (Stamp.conv .timestamp .timestampMs x).map fun t => .lit (some t)
  | .timestamp, .timestampNs, .lit (some x) => (Stamp.conv .timestamp .timestampNs x).map fun t => .lit (some t)
  | .timestamp, .timestampMs, e => some (e.cast .timestampMs)
  | .timestampNs, .timestamp, e => some (e.cast .timestamp)
  | .timestampNs, .timestampMs, e => some (e.cast .timestampMs)
  | .decimal p s ok, .decimal p' s' ok', e =>
    if h : DType.decimal p s ok = .decimal p' s' ok' then some (h ▸ e) else match e with
    | .lit (some d) => ((Decimal.Exact.mk d.units.toInt s).to? p' s' ok').map fun x => .lit (t := .decimal p' s' ok') (some x)
    | _ => none
  | .decimal p s ok, .decimal128 p' s' ok', .lit (some d) => (exactDec (u := .decimal128 p' s' ok') d.units.toInt s).map fun x => .lit (some x)
  | .decimal128 p s ok, .decimal128 p' s' ok', .lit (some d) =>
    if h : DType.decimal128 p s ok = .decimal128 p' s' ok' then some (h ▸ .lit (some d))
    else (exactDec (u := .decimal128 p' s' ok') d.units.toInt s).map fun x => .lit (some x)
  | .decimal128 p s ok, .decimal p' s' ok', .lit (some d) => (exactDec (u := .decimal p' s' ok') d.units.toInt s).map fun x => .lit (some x)
  | t, u, e => if h : t = u then some (h ▸ e) else none

def fits (lo hi n : Int) : Bool := lo ≤ n && n ≤ hi

/-- Os literais que cabem em cada tipo inteiro. -/
def fitsIn : DType → Int → Bool
  | .int8 => fits (-128) 127 | .int16 => fits (-32768) 32767 | .uint8 => fits 0 255 | .uint16 => fits 0 65535
  | .uint32 => fits 0 4294967295 | .uint64 => fits 0 18446744073709551615
  | .int32 => fits (-2147483648) 2147483647 | .int64 => fits (-9223372036854775808) 9223372036854775807
  | _ => fun _ => false

def fitsI32 : Int → Bool := fitsIn .int32
def fitsI64 : Int → Bool := fitsIn .int64

/-- O tipo de um literal inteiro sozinho: `int32`, ou `int64` se não couber. -/
def intType (n : Int) : DType := if fitsI32 n then .int32 else .int64

/-- **A regra para unidades de tempo misturadas, só aqui.** Como no polars: a menos precisa das duas, com arredondamento para baixo. Para recusar a
mistura e pedir `cast`, basta devolver `none`; um literal do Python, que vem em microssegundos, também passaria a pedir `cast`. -/
def mixedUnits : (t u : DType) → Option DType
  | .timestamp, .timestampMs | .timestampMs, .timestamp | .timestampNs, .timestampMs | .timestampMs, .timestampNs => some .timestampMs
  | .timestamp, .timestampNs | .timestampNs, .timestamp => some .timestamp
  | _, _ => none

/-- O tipo de uma coluna inteira `t` ao lado do literal `n`: `t`, ou o menor onde os dois cabem, como no polars. Um
número negativo ao lado de `uint64` não tem onde caber: fica `uint64`, e `Term.to` o recusa. -/
def withInt (t : DType) (n : Int) : DType :=
  let signed : List DType := [.int8, .int16, .int32]
  let unsigned : List DType := [.uint8, .uint16, .uint32]
  let among (ts : List DType) (last : DType) : DType := (ts.find? (fitsIn · n)).getD last
  match t with
  | .int8 => among signed .int64
  | .int16 => among (signed.drop 1) .int64
  | .uint8 => if n < 0 then among (signed.drop 1) .int64 else among unsigned .uint64
  | .uint16 => if n < 0 then among (signed.drop 2) .int64 else among (unsigned.drop 1) .uint64
  | .uint32 => if n < 0 then .int64 else among (unsigned.drop 2) .uint64
  | .int32 => intType n
  | t => t

/-- O tipo que as duas expressões têm em comum. `uint64` com um inteiro com sinal não tem: o polars usa `Float64`, que perde valores. -/
def join2 (t u : DType) : Option DType := if t = u then some t else (lub t u).orElse fun _ => lub u t
where
  /-- Cada par numa ordem só. -/
  lub : DType → DType → Option DType
  | .int8, .int16 | .uint8, .int8 | .uint8, .int16 => some .int16
  | .uint8, .uint16 => some .uint16
  | .uint8, .uint32 | .uint16, .uint32 => some .uint32
  | .uint8, .uint64 | .uint16, .uint64 | .uint32, .uint64 => some .uint64
  | .uint32, .int8 | .uint32, .int16 | .uint32, .int32 | .uint32, .int64 => some .int64
  | .uint16, .int8 | .uint16, .int16 | .int8, .int32 | .int16, .int32 | .uint8, .int32 | .uint16, .int32 => some .int32
  | .int8, .int64 | .int16, .int64 | .uint8, .int64 | .uint16, .int64 | .int32, .int64 => some .int64
  | .int8, .float32 | .int16, .float32 | .uint8, .float32 | .uint16, .float32 => some .float32
  | .int8, .float64 | .int16, .float64 | .uint8, .float64 | .uint16, .float64 | .uint32, .float64 | .uint64, .float64 | .uint32, .float32 | .uint64, .float32 => some .float64
  | .int32, .float64 | .int64, .float64 | .float32, .float64 | .int32, .float32 | .int64, .float32 => some .float64
  | .date, .timestamp => some .timestamp
  | .date, .timestampMs => some .timestampMs
  | .date, .timestampNs => some .timestampNs
  | t, u => mixedUnits t u

namespace Term
variable {σ : Schema}

/-- O valor de um literal decimal. Ele vai para a precisão e a escala da coluna ao lado, se couber sem arredondar. -/
def decimal? : Term σ → Option String
  | .typed (t := .decimal _ _ _) (.lit (some d)) => some (toString d)
  | .typed (t := .decimal128 _ _ _) (.lit (some d)) => some (toString d)
  | _ => none

def describe : Term σ → String
  | .typed (t := t) _ => typeName t
  | .int _ => "an integer" | .float _ => "a float" | .null => "null"

/-- A expressão no tipo `u`. -/
def to (a : Term σ) (u : DType) : Res (Expr σ u) :=
  let no {α : Type} : Res α := mismatch s!"expected {typeName u}, got {a.describe}"
  match a with
  | .typed (t := t) e => match widen t u e with
    | some e => .ok e
    | none => match a.decimal?, u with
      | some d, .decimal _ _ _ | some d, .decimal128 _ _ _ => fail "invalid_argument" s!"{d} does not fit in {typeName u}"
      | _, _ => no
  | .null => .ok (.lit none)
  | .int n => match u with
    | .int8 => if fitsIn .int8 n then .ok (.lit (t := .int8) (some (Int8.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int8"
    | .int16 => if fitsIn .int16 n then .ok (.lit (t := .int16) (some (Int16.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int16"
    | .uint8 => if fitsIn .uint8 n then .ok (.lit (t := .uint8) (some (UInt8.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in uint8"
    | .uint16 => if fitsIn .uint16 n then .ok (.lit (t := .uint16) (some (UInt16.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in uint16"
    | .uint32 => if fitsIn .uint32 n then .ok (.lit (t := .uint32) (some (UInt32.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in uint32"
    | .uint64 => if fitsIn .uint64 n then .ok (.lit (t := .uint64) (some (UInt64.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in uint64"
    | .int32 => if fitsI32 n then .ok (.lit (t := .int32) (some (Int32.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int32"
    | .int64 => if fitsI64 n then .ok (.lit (t := .int64) (some (Int64.ofInt n))) else fail "invalid_argument" s!"{n} does not fit in int64"
    | .float64 => .ok (.lit (t := .float64) (some (Float.ofInt n)))
    | .float32 => .ok (.lit (t := .float32) (some (Float.ofInt n).toFloat32))
    | .decimal p s ok => match (Decimal.Exact.mk n 0).to? p s ok with
      | some d => .ok (.lit (t := .decimal p s ok) (some d))
      | none => fail "invalid_argument" s!"{n} does not fit in {typeName u}"
    | .decimal128 p s ok => match exactDec (u := .decimal128 p s ok) n 0 with
      | some d => .ok (.lit (some d))
      | none => fail "invalid_argument" s!"{n} does not fit in {typeName u}"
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
    | .int8 | .int16 | .uint8 | .uint16 | .uint32 | .uint64 | .int32 | .int64 | .float32 | .float64 => some (withInt t n)
    | .decimal .. | .decimal128 .. => some t
    | _ => none
  let isDec (t : DType) : Bool := t matches .decimal .. | .decimal128 ..
  let r := match a, b with
    | .typed (t := t) _, .typed (t := u) _ => if b.decimal?.isSome && isDec t then some t else if a.decimal?.isSome && isDec u then some u else join2 t u
    | .typed (t := t) _, .int n | .int n, .typed (t := t) _ => withLit t n
    | .typed (t := t) _, .float _ | .float _, .typed (t := t) _ => match t with
      | .int8 | .int16 | .uint8 | .uint16 | .uint32 | .uint64 | .int32 | .int64 | .float64 => some .float64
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

/-! ## Operações entre termos -/

section
variable {σ : Schema}

/-- `//` e `%` do Python e do polars, que arredondam para baixo: `Expr.floorDiv` e `Expr.floorMod`. -/
def intDiv (op : String) : (t : DType) → Expr σ t → Expr σ t → Res (Term σ)
  | .int64, a, b => .ok (.typed (floor a b))
  | .int32, a, b => .ok (.typed (floor a b))
  | .int8, a, b => .ok (.typed (floor a b))
  | .int16, a, b => .ok (.typed (floor a b))
  | .uint8, a, b => .ok (.typed (floor a b))
  | .uint16, a, b => .ok (.typed (floor a b))
  | .uint32, a, b => .ok (.typed (floor a b))
  | .uint64, a, b => .ok (.typed (floor a b))
  | t, _, _ => fail "unsupported" s!"'{op}' is only available for integers, got {typeName t}"
where
  floor {t : DType} [IntT t] (a b : Expr σ t) : Expr σ t :=
    if op == "//" then .zipK op IntT.floorDiv IntT.floorDivK a b else .zipK op IntT.floorMod IntT.floorModK a b

/-! ### Decimais

Como no polars: `+`, `-` e `*` entre decimais dão `decimal(38, s)`, com `s` a maior das escalas (`Api/DecimalOps.lean`); uma coluna inteira entra
como decimal de escala 0, e um float leva a conta para `float64`. Comparações entre escalas diferentes são exatas. Em Lean, o que passa de 38
dígitos dá nulo; o plano (`Plan.lean`) transforma esse nulo em erro. -/

def isDecType (t : DType) : Bool := t matches .decimal .. | .decimal128 ..

def isFloatType (t : DType) : Bool := t matches .float64 | .float32

/-- Uma coluna inteira como decimal de escala 0. -/
def intAsDec : (t : DType) → Expr σ t → Option (Expr σ (Dec38 0 (by decide)))
  | .int8, e => some (e.cast _) | .int16, e => some (e.cast _) | .int32, e => some (e.cast _) | .int64, e => some (e.cast _)
  | .uint8, e => some (e.cast _) | .uint16, e => some (e.cast _) | .uint32, e => some (e.cast _) | .uint64, e => some (e.cast _)
  | _, _ => none

/-- Um decimal, com as contas do seu tipo. -/
abbrev DecTerm (σ : Schema) := (t : DType) × DecT t × Expr σ t

/-- O lado de uma conta com decimais: um decimal, uma coluna inteira, um inteiro literal ou nulo (no tipo `like`). -/
def asDec (like : DType) (a : Term σ) : Option (Res (DecTerm σ)) :=
  match a with
  | .typed (t := t) e => match dec? t with
    | some D => some (.ok ⟨t, D, e⟩)
    | none => (intAsDec t e).map fun e => .ok ⟨_, inferInstance, e⟩
  | .int n => some (match DecT.ofUnits? (t := Dec38 0 (by decide)) n with
    | some x => .ok ⟨_, inferInstance, .lit (some x)⟩
    | none => fail "invalid_argument" s!"{n} has more than 38 digits")
  | .null => match dec? like with
    | some D => some (.ok ⟨like, D, .lit none⟩)
    | none => some (.ok ⟨Dec38 0 (by decide), inferInstance, .lit none⟩)
  | .float _ => none

def Term.isDec : Term σ → Bool
  | .typed (t := t) _ => isDecType t
  | _ => false

def Term.isFloat : Term σ → Bool
  | .typed (t := t) _ => isFloatType t
  | .float _ => true
  | _ => false

def Term.typeOr (a : Term σ) (d : DType) : DType := match a with | .typed (t := t) _ => t | _ => d

/-- Um decimal levado a `float64`, para as contas com floats. -/
def Term.decToFloat (a : Term σ) : Term σ :=
  match a with
  | .typed (t := t) e => match dec? t with
    | some D => let _ := D; .typed (e.cast .float64)
    | none => a
  | a => a

/-- Os dois lados de uma conta com decimal, se houver um. `none` deixa a conta para o caminho de sempre. -/
def decPair? (op : String) (a b : Term σ) : Option (Res (DecTerm σ × DecTerm σ)) :=
  if !(a.isDec || b.isDec) then none
  else some do
    let no {α : Type} : Res α := mismatch s!"'{op}' between {a.describe} and {b.describe}"
    let some x := asDec (b.typeOr .bool) a | no
    let some y := asDec (a.typeOr .bool) b | no
    .ok (← x, ← y)

/-- `+`, `-` e `*` com decimais: `Api/DecimalOps.lean`. Com um float, a conta vai para `float64`. -/
def decArith? (op : String) (a b : Term σ) (k : Term σ → Term σ → Res (Term σ)) : Option (Res (Term σ)) :=
  if (a.isDec || b.isDec) && (a.isFloat || b.isFloat) then some (k a.decToFloat b.decToFloat)
  else (decPair? op a b).map fun r => do
    let (⟨t, Dt, x⟩, ⟨u, Du, y⟩) ← r
    match op with
    | "+" => .ok (.typed (@Expr.addD σ t u Dt Du x y))
    | "-" => .ok (.typed (@Expr.subD σ t u Dt Du x y))
    | "*" => .ok (.typed (@Expr.mulD σ t u Dt Du x y))
    | _ => fail "unsupported" s!"'{op}' is not available for decimals yet; cast to float64 first"

/-- Comparação com decimais de tipos diferentes, pelos valores exatos. -/
def decCompare? (op : String) (a b : Term σ) (k : Term σ → Term σ → Res (Term σ)) : Option (Res (Term σ)) :=
  if (a.isDec || b.isDec) && (a.isFloat || b.isFloat) then some (k a.decToFloat b.decToFloat)
  else (decPair? op a b).map fun r => do
    let (⟨t, Dt, x⟩, ⟨u, Du, y⟩) ← r
    .ok (.typed (match op with
      | "==" => @Expr.eqD σ t u Dt Du x y | "!=" => @Expr.neD σ t u Dt Du x y | "<" => @Expr.ltD σ t u Dt Du x y
      | "<=" => @Expr.leD σ t u Dt Du x y | ">" => @Expr.gtD σ t u Dt Du x y | _ => @Expr.geD σ t u Dt Du x y))

/-- Os `cast` de e para decimais. -/
def fromDec {t : DType} [DecT t] : (u : DType) → Expr σ t → Option (Expr σ u)
  | .decimal p s ok, e => some (e.cast (.decimal p s ok)) | .decimal128 p s ok, e => some (e.cast (.decimal128 p s ok))
  | .int8, e => some (e.cast .int8) | .int16, e => some (e.cast .int16) | .int32, e => some (e.cast .int32) | .int64, e => some (e.cast .int64)
  | .uint8, e => some (e.cast .uint8) | .uint16, e => some (e.cast .uint16) | .uint32, e => some (e.cast .uint32) | .uint64, e => some (e.cast .uint64)
  | .float64, e => some (e.cast .float64) | .float32, e => some (e.cast .float32)
  | _, _ => none

def toDec {u : DType} [DecT u] : (t : DType) → Expr σ t → Option (Expr σ u)
  | .int8, e => some (e.cast u) | .int16, e => some (e.cast u) | .int32, e => some (e.cast u) | .int64, e => some (e.cast u)
  | .uint8, e => some (e.cast u) | .uint16, e => some (e.cast u) | .uint32, e => some (e.cast u) | .uint64, e => some (e.cast u)
  | .float64, e => some (e.cast u) | .float32, e => some (e.cast u)
  | _, _ => none

def decCast? (t u : DType) (e : Expr σ t) : Option (Expr σ u) :=
  match dec? t, dec? u with
  | some D, _ => let _ := D; fromDec u e
  | none, some D => let _ := D; toDec t e
  | none, none => none

def arithSame (op : String) (a b : Term σ) : Res (Term σ) := do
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

def arith (op : String) (a b : Term σ) : Res (Term σ) :=
  (decArith? op a b (arithSame op)).getD (arithSame op a b)

def compareSame (op : String) (a b : Term σ) : Res (Term σ) := do
  let t ← a.common op b
  let a ← a.to t
  let b ← b.to t
  let _ := ord t
  .ok (.typed (match op with
    | "==" => a.eq b | "!=" => a.ne b | "<" => a.lt b | "<=" => a.le b | ">" => a.gt b | _ => a.ge b))

/-- Num tipo só, se der; senão, com decimais, pelos valores exatos. -/
def compare (op : String) (a b : Term σ) : Res (Term σ) :=
  match compareSame op a b with
  | .ok r => .ok r
  | .error e => match decCompare? op a b (compareSame op) with
    | some r => r
    | none => .error e

/-- As conversões que `widen` não faz. `lossy` trata as que podem dar nulo. -/
def conv : (t u : DType) → Expr σ t → (Expr σ u → Res (Term σ)) → Res (Term σ)
  | .int64, .int32, e, lossy => lossy (e.cast .int32)
  | .float64, .int64, e, lossy => lossy (e.cast .int64)
  | .float64, .int32, e, lossy => lossy ((e.cast .int64).cast .int32)
  | .float32, .int64, e, lossy => do
    let e ← (Term.typed e).to .float64
    lossy (e.cast .int64)
  | .int8, .uint8, e, lossy => lossy (e.cast .uint8) | .int8, .uint16, e, lossy => lossy (e.cast .uint16)
  | .int16, .int8, e, lossy => lossy (e.cast .int8) | .int16, .uint8, e, lossy => lossy (e.cast .uint8) | .int16, .uint16, e, lossy => lossy (e.cast .uint16)
  | .uint8, .int8, e, lossy => lossy (e.cast .int8)
  | .uint16, .int8, e, lossy => lossy (e.cast .int8) | .uint16, .int16, e, lossy => lossy (e.cast .int16) | .uint16, .uint8, e, lossy => lossy (e.cast .uint8)
  | .int32, .int8, e, lossy => lossy (e.cast .int8) | .int32, .int16, e, lossy => lossy (e.cast .int16) | .int32, .uint8, e, lossy => lossy (e.cast .uint8) | .int32, .uint16, e, lossy => lossy (e.cast .uint16)
  | .int64, .int8, e, lossy => lossy (e.cast .int8) | .int64, .int16, e, lossy => lossy (e.cast .int16) | .int64, .uint8, e, lossy => lossy (e.cast .uint8) | .int64, .uint16, e, lossy => lossy (e.cast .uint16)
  | .float64, .int8, e, lossy => lossy (e.cast .int8) | .float64, .int16, e, lossy => lossy (e.cast .int16) | .float64, .uint8, e, lossy => lossy (e.cast .uint8) | .float64, .uint16, e, lossy => lossy (e.cast .uint16)
  | .float32, .int8, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .int8)
  | .float32, .int16, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .int16)
  | .float32, .uint8, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .uint8)
  | .float32, .uint16, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .uint16)
  | .bool, .int8, e, _ => .ok (.typed (e.cast .int8)) | .bool, .int16, e, _ => .ok (.typed (e.cast .int16)) | .bool, .uint8, e, _ => .ok (.typed (e.cast .uint8)) | .bool, .uint16, e, _ => .ok (.typed (e.cast .uint16))
  | .int8, .bool, e, _ => .ok (.typed (e.cast .bool)) | .int16, .bool, e, _ => .ok (.typed (e.cast .bool)) | .uint8, .bool, e, _ => .ok (.typed (e.cast .bool)) | .uint16, .bool, e, _ => .ok (.typed (e.cast .bool))
  | .int8, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .int8) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .int16, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .int16) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .uint8, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .uint8) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .uint16, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .uint16) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .int8, .uint32, e, lossy => lossy (e.cast .uint32) | .int8, .uint64, e, lossy => lossy (e.cast .uint64)
  | .int16, .uint32, e, lossy => lossy (e.cast .uint32) | .int16, .uint64, e, lossy => lossy (e.cast .uint64)
  | .int32, .uint32, e, lossy => lossy (e.cast .uint32) | .int32, .uint64, e, lossy => lossy (e.cast .uint64)
  | .int64, .uint32, e, lossy => lossy (e.cast .uint32) | .int64, .uint64, e, lossy => lossy (e.cast .uint64)
  | .float64, .uint32, e, lossy => lossy (e.cast .uint32) | .float64, .uint64, e, lossy => lossy (e.cast .uint64)
  | .uint32, .int8, e, lossy => lossy (e.cast .int8) | .uint32, .int16, e, lossy => lossy (e.cast .int16) | .uint32, .int32, e, lossy => lossy (e.cast .int32) | .uint32, .uint8, e, lossy => lossy (e.cast .uint8) | .uint32, .uint16, e, lossy => lossy (e.cast .uint16)
  | .uint64, .int8, e, lossy => lossy (e.cast .int8) | .uint64, .int16, e, lossy => lossy (e.cast .int16) | .uint64, .int32, e, lossy => lossy (e.cast .int32) | .uint64, .int64, e, lossy => lossy (e.cast .int64) | .uint64, .uint8, e, lossy => lossy (e.cast .uint8) | .uint64, .uint16, e, lossy => lossy (e.cast .uint16) | .uint64, .uint32, e, lossy => lossy (e.cast .uint32)
  | .float32, .uint32, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .uint32)
  | .bool, .uint32, e, _ => .ok (.typed (e.cast .uint32)) | .uint32, .bool, e, _ => .ok (.typed (e.cast .bool))
  | .uint32, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .uint32) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
  | .float32, .uint64, e, lossy => do lossy ((← (Term.typed e).to .float64).cast .uint64)
  | .bool, .uint64, e, _ => .ok (.typed (e.cast .uint64)) | .uint64, .bool, e, _ => .ok (.typed (e.cast .bool))
  | .uint64, .utf8, e, _ => .ok (.typed (σ := σ) (t := .utf8) (.map (t := .uint64) (u := .utf8) "cast[utf8]" (fun x => some (toString x)) e))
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
  | .timestampMs, .timestamp, e, _ => .ok (.typed (e.cast .timestamp))
  | .timestampMs, .date, e, _ => .ok (.typed (e.cast .date))
  | .timestampNs, .date, e, _ => .ok (.typed (e.cast .date))
  | .date, .timestampMs, e, _ => .ok (.typed (e.cast .timestampMs))
  -- em nanossegundos só cabem os anos 1677 a 2262
  | .date, .timestampNs, e, lossy => lossy (e.cast .timestampNs)
  | .timestamp, .timestampNs, e, lossy => lossy (e.cast .timestampNs)
  | .timestampMs, .timestampNs, e, lossy => lossy (e.cast .timestampNs)
  | .timestamp, .time, e, _ => .ok (.typed (e.cast .time))
  | .timestampMs, .time, e, _ => .ok (.typed (e.cast .time))
  | .timestampNs, .time, e, _ => .ok (.typed (e.cast .time))
  | .time, .int64, e, _ => .ok (.typed (e.cast .int64))
  | .int64, .time, e, lossy => lossy (e.cast .time)
  | t, u, _, _ => fail "unsupported" s!"cast from {typeName t} to {typeName u} is not available"

/-- `cast`. `strict`: um valor que não cabe deveria ser erro; aqui ele vira nulo, então a conversão é recusada. -/
def castTo (a : Term σ) (u : DType) (strict : Bool) : Res (Term σ) := do
  if let .typed (t := t) e := a then
    let lossy (r : Expr σ u) : Res (Term σ) :=
      if strict then
        fail "unsupported" s!"a strict cast from {typeName t} to {typeName u} is not available; pass strict=False to get null where the value does not fit"
      else .ok (.typed r)
    if let some e := widen t u e then return .typed e
    -- um valor que não cabe dá nulo; com `strict`, o plano o transforma em erro (`Plan.overflows`)
    if let some e := decCast? t u e then return .typed e
    return ← conv t u e lossy
  else match a, u with
    | .float _, .int8 | .float _, .int16 | .float _, .uint8 | .float _, .uint16 | .float _, .uint32 | .float _, .uint64 | .float _, .int32 | .float _, .int64 => fail "unsupported" "a float literal cannot be cast to an integer"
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
  | "int8" | "int16" | "uint8" | "uint16" | "uint32" | "uint64" | "int32" | "int64" =>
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
  | "time" =>
    let n ← parseInt (← strArg "lit" v)
    let some t := Time.ofInt? (Int64.ofInt n) | fail "invalid_argument" s!"{n} is not a time of day"
    if !fitsI64 n then fail "invalid_argument" s!"{n} is not a time of day"
    .ok (.typed (.lit (t := .time) (some t)))
  | _ =>
    let some t := typeOf? ty | fail "unsupported_type" s!"unsupported literal type: {ty}"
    let some D := dec? t | fail "unsupported_type" s!"unsupported literal type: {ty}"
    -- em unidades de `10⁻ˢ`
    let n ← parseInt (← strArg "lit" v)
    let some d := D.ofUnits? n | fail "invalid_argument" s!"{n} has more than {D.prec} digits"
    .ok (.typed (.lit (t := t) (some d)))

/-! ## A tradução -/

/-- As agregações: só valem em `agg` e em `select`. -/
def aggOps : List String :=
  ["sum", "mean", "min", "max", "count", "null_count", "n_unique", "first", "last", "std", "median", "quantile", "len"]

section
variable {σ : Schema}

/-- Os argumentos de uma linha de `functions`, conferidos e convertidos. `sub` traduz uma expressão. -/
def Arg.parse (sub : Json → Res (Term σ)) (op : String) : (a : Arg) → Json → Res (a.Val σ)
  | .expr t, j => do
    let e ← sub j
    match e.to t with
    | .ok e => .ok e
    | .error x => .error { x with message := s!"'{op}': {x.message}" }
  | .str, j => strArg op j
  | .int, j => intArg op j
  | .nat, j => natArg op j
  | .every, j => do parseEvery (← strArg op j)
  | .opt _, .null => .ok none
  | .opt a, j => do .ok (some (← a.parse sub op j))

/-- `head` traduz o primeiro argumento, e `sub` os outros. -/
def parseArgs (head sub : Json → Res (Term σ)) (op : String) : (as : List Arg) → List Json → Res (Args σ as)
  | [], _ => .ok ()
  | a :: as, js => do .ok (← a.parse head op (js.headD .null), ← parseArgs sub sub op as js.tail)

/-- Chama uma função da tabela; `none` se o nome não está nela. -/
def call? (sub : Json → Res (Term σ)) (op : String) (js : List Json) : Option (Res (Term σ)) :=
  match functions.filter (·.name == op) with
  | [] => none
  | f :: fs => some do
    let first (g : Fn) : Option DType := match g.args with | .expr t :: _ => some t | _ => none
    let a ← sub (js.headD .null)
    let exact (g : Fn) : Bool := match a with | .typed (t := t) _ => first g == some t | _ => false
    let fits (g : Fn) : Bool := match first g with | some t => (a.to t).isOk | none => true
    let some g := ((f :: fs).find? exact).orElse fun _ => (f :: fs).find? fits
      | mismatch s!"'{op}' needs {" or ".intercalate ((f :: fs).filterMap first |>.map typeName)}, got {a.describe}"
    let least := (g.args.filter fun | .opt _ => false | _ => true).length
    if js.length < least || g.args.length < js.length then
      fail "invalid_request" s!"{op}: wrong number of arguments ({js.length})"
    -- o primeiro já está em `a`: traduzi-lo de novo dobraria o trabalho a cada nível de `f(f(f(x)))`
    .ok (.typed (g.run (← parseArgs (fun _ => .ok a) sub op g.args js)))

/-- Os literais de data e hora que `t` guarda sem arredondar. `none` se algum valor não é um literal desses. -/
def stampsIn (t : DType) [Stamp t] (vs : List (Term σ)) : Option (List t.Val) :=
  let exact (x : Timestamp) : List t.Val := ((Stamp.conv .timestamp t x).filter fun y => Stamp.conv t .timestamp y == some x).toList
  (vs.mapM fun (v : Term σ) => match v with
    | .typed (t := .timestamp) (.lit (some x)) => some (exact x)
    | .typed (t := .date) (.lit (some d)) => some ((d.toTimestamp.map exact).getD [])
    | _ => none).map List.flatten

/-- Os literais decimais e inteiros que o decimal `u` guarda sem arredondar. `none` se algum valor não é um literal desses. -/
def decimalsIn (u : DType) [DecT u] (vs : List (Term σ)) : Option (List u.Val) :=
  (vs.mapM fun (v : Term σ) => match v with
    | .typed (t := .decimal _ q _) (.lit (some d)) => some (exactDec (u := u) d.units.toInt q).toList
    | .typed (t := .decimal128 _ q _) (.lit (some d)) => some (exactDec (u := u) d.units.toInt q).toList
    | .int n => some (exactDec (u := u) n 0).toList
    | _ => none).map List.flatten

/-- `is_in`: todos os valores no tipo comum. Um nulo na lista não casa com nada. Nas outras unidades de tempo, e nos decimais, um valor que a coluna
não representa também não. -/
def isIn (a : Term σ) (vs : List (Term σ)) : Res (Term σ) := do
  let vs := vs.filter fun v => !(v matches Term.null)
  if let .typed (t := .timestampMs) e := a then
    if let some xs := stampsIn .timestampMs vs then return .typed (e.isIn xs)
  if let .typed (t := .timestampNs) e := a then
    if let some xs := stampsIn .timestampNs vs then return .typed (e.isIn xs)
  if let .typed (t := t) e := a then
    if let some D := dec? t then
      let _ := D
      let _ := ord t
      if let some xs := decimalsIn t vs then return .typed (e.isIn xs)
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
    if let some D := dec? t then let _ := D; return .typed (-e)
    if t = .uint8 || t = .uint16 || t = .uint32 || t = .uint64 then mismatch s!"'neg' is not available for {typeName t}, which has no negative values; cast to a signed type first"
    let some N := num? t | mismatch s!"'neg' needs integers or float64, got {typeName t}"
    .ok (.typed (-e))
  | "abs" =>
    arity 1 1
    let ⟨t, e⟩ ← (← sub 1).typed'
    if let some D := dec? t then let _ := D; return .typed e.absD
    let some A := abs? t | mismatch s!"'abs' needs integers or float64, got {typeName t}"
    .ok (.typed e.abs)
  | "sign" =>
    arity 1 1
    let ⟨t, e⟩ ← (← sub 1).typed'
    let some S := sign? t | mismatch s!"'sign' needs integers or float64, got {typeName t}"
    .ok (.typed e.sign)
  | "is_null" => arity 1 1; let ⟨_, e⟩ ← (← sub 1).typed'; .ok (.typed e.isNull)
  | "is_not_null" => arity 1 1; let ⟨_, e⟩ ← (← sub 1).typed'; .ok (.typed e.isNotNull)
  | "round" =>
    arity 2 3
    let a ← sub 1
    let d ← natArg op (arg 2)
    let mode ← match ← optArg (strArg op) (arg 3) with
      | none | some "half_to_even" => pure RoundMode.halfToEven
      | some "half_away_from_zero" => pure .halfAwayFromZero
      | some m => fail "invalid_argument" s!"unknown rounding mode: {m.quote}"
    match a with
    | .typed (t := .int8) _ | .typed (t := .int16) _ | .typed (t := .uint8) _ | .typed (t := .uint16) _ | .typed (t := .uint32) _ | .typed (t := .uint64) _ | .typed (t := .int32) _ | .typed (t := .int64) _ => .ok a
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
    if let some r := call? (compile σ) op (xs.toList.drop 1) then r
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
  -- a soma de decimais é `decimal(38, s)`, exata; as outras contas vão para `float64`, como no polars
  if let some D := dec? t then
    let _ := D
    if op == "sum" then return ⟨_, e.sum⟩
  let ⟨t, e⟩ : Typed σ := match dec? t with
    | some D => let _ := D; ⟨.float64, e.cast .float64⟩
    | none => ⟨t, e⟩
  -- `true` conta como 1, e os inteiros de 8 e 16 bits somam em `int64`
  let ⟨t, e⟩ : Typed σ := match t, e with
    | .bool, e => ⟨.int64, e.cast .int64⟩
    | .int8, e => ⟨.int64, e.cast .int64⟩
    | .int16, e => ⟨.int64, e.cast .int64⟩
    | .uint8, e => ⟨.int64, e.cast .int64⟩
    | .uint16, e => ⟨.int64, e.cast .int64⟩
    | t, e => ⟨t, e⟩
  let some N := num? t
    | if t matches .decimal .. then fail "unsupported" s!"'{op}' is not available for decimals yet"
      else if t = .float32 then fail "unsupported" s!"'{op}' is not available for float32; cast to float64 first"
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
