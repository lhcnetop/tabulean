# Nível 3: tipos


Os tipos de coluna (`DType`), o valor em Lean de cada um e como ele vira bytes.

**O que promete**: guardar um valor e lê-lo de volta dá o mesmo valor, em todos os tipos, inclusive `NaN` e `-0.0`.

**Não garantido pelo tipo**: um `Time` pode estar fora do dia (`Time.InDay`) e um `Decimal p s` pode ter mais de `p` dígitos (`Decimal.Fits`). São predicados à parte: as funções que criam esses valores os conferem, mas o construtor não.

## Os tipos

```lean
inductive DType where
  | bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64 | float64
  | utf8 | float32 | timestamp | date   -- io: strings (offsets int32), FLOAT, TIMESTAMP(MICROS), DATE
  | timestampMs | timestampNs   -- TIMESTAMP(MILLIS) e TIMESTAMP(NANOS)
  | time   -- TIME(NANOS)
  /-- `p` dígitos, `s` deles depois da vírgula, num `int64`. Um par que não existe não compila. -/
  | decimal (p s : Nat) (ok : Decimal.Ok p s := by decide)
  deriving DecidableEq, Repr, Inhabited
```

O que o valor é por dentro: uma data é um `int32` e um instante é um `int64`. Chaves de ordem, de agrupamento e de hash saem daqui.

```lean
inductive Prim where
  | bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64 | float32 | float64 | utf8
  deriving DecidableEq, Repr, Inhabited
```

Como os valores de uma coluna ficam na memória. Um laço que só copia valores tem um caso por forma, e não por tipo.

```lean
inductive Layout where
  | bit | w8 | w16 | w32 | w64
  /-- Texto: offsets de 32 bits e bytes. -/
  | str
  deriving DecidableEq, Repr, Inhabited
```

Tipo Lean dos valores de uma coluna.

```lean
abbrev DType.Val : DType → Type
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
```

O que o valor é por dentro.

```lean
abbrev DType.prim : DType → Prim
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

abbrev Prim.layout : Prim → Layout
  | .bool => .bit
  | .int8 | .uint8 => .w8
  | .int16 | .uint16 => .w16
  | .int32 | .uint32 | .float32 => .w32
  | .int64 | .uint64 | .float64 => .w64
  | .utf8 => .str
```

A forma dos valores na memória.

```lean
abbrev DType.layout (t : DType) : Layout := t.prim.layout

abbrev Layout.Store : Layout → Nat → Type
  | .bit, n => Bitmap n
  | .w8, n => Buf UInt8 n
  | .w16, n => Buf UInt16 n
  | .w32, n => Buf UInt32 n
  | .w64, n => Buf UInt64 n
  | .str, n => StrBuf n
```

Armazenamento físico (layout Arrow).

```lean
abbrev DType.Store (t : DType) (n : Nat) : Type := t.layout.Store n
```


## Datas, horas e decimais

```lean
structure Timestamp where
  /-- Microssegundos desde 1970-01-01 00:00:00 (sem fuso). -/
  micros : Int64
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable
```

As unidades de tempo além dos microssegundos, que são de `Timestamp`.

```lean
inductive TimeUnit where
  | ms | ns
  deriving DecidableEq, Repr, Inhabited
```

Instante sem fuso, contado na unidade `u`. Use `TimestampMs` e `TimestampNs`.

```lean
structure Instant (u : TimeUnit) where
  /-- Unidades desde 1970-01-01 00:00:00 (sem fuso). -/
  ticks : Int64
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable, ReflBEq, LawfulBEq
```

Instante em milissegundos (`timestamp[ms]` do Arrow; Parquet INT64 TIMESTAMP(MILLIS)).

```lean
abbrev TimestampMs : Type := Instant .ms
```

Instante em nanossegundos (`timestamp[ns]` do Arrow; Parquet INT64 TIMESTAMP(NANOS)): de 1677 a 2262.

```lean
abbrev TimestampNs : Type := Instant .ns
```

Dia do calendário (`date32` do Arrow; Parquet INT32 DATE).

```lean
structure Date where
  /-- Dias desde 1970-01-01. -/
  days : Int32
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable, ReflBEq, LawfulBEq
```

Hora do dia, sem data nem fuso (`time64[ns]` do Arrow; Parquet INT64 TIME(NANOS)).

```lean
structure Time where
  /-- Nanossegundos desde a meia-noite. Uma hora do dia vai de 0 a 86 399 999 999 999 (`Time.InDay`); quem faz um `Time` por `Time.hms`,
  `cast` ou `.dt.time` tem sempre uma. -/
  nanos : Int64
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable, ReflBEq, LawfulBEq
```

Está entre 00:00:00 e 23:59:59.999999999?

```lean
def Time.InDay (t : Time) : Prop := 0 ≤ t.nanos.toInt ∧ t.nanos.toInt < 86400000000000
```

As precisões e escalas que cabem em 64 bits.

```lean
abbrev Decimal.Ok (p s : Nat) : Prop := 0 < p ∧ p ≤ 18 ∧ s ≤ p

structure Decimal (p s : Nat) (ok : Decimal.Ok p s := by decide) where
  /-- O valor em unidades de `10⁻ˢ`. Um `Decimal` feito por `Decimal.of` ou `Decimal.ofUnits?` tem no máximo `p` dígitos (`Decimal.Fits`). -/
  units : Int64
  deriving Inhabited
```

Tem no máximo `p` dígitos?

```lean
def Decimal.Fits {p s : Nat} {ok : Decimal.Ok p s} (x : Decimal p s ok) : Prop := -10 ^ p < x.units.toInt ∧ x.units.toInt < 10 ^ p
```

Um decimal, para literais: `lit (Decimal.of 10 2 12.34)`. Um número que não cabe exatamente (`Decimal.of 10 2 0.005`) é erro de
**compilação**. O `done` é para quando o tipo esperado já trouxe `ok`, como em `col "p" >. lit (Decimal.of 10 2 1)`.

```lean
def Decimal.of (p s : Nat) (x : Decimal.Exact)
  (ok : Decimal.Ok p s := by
    first
    | done
    | decide)
  (fits : (x.to? p s ok).isSome = true := by decide) : Decimal p s ok
```

**`of` é exato**: o valor é o número escrito, e tem no máximo `p` dígitos.

```lean
theorem Decimal.of_spec {p s : Nat} {ok : Decimal.Ok p s} (x : Decimal.Exact)
  (fits : (x.to? p s ok).isSome = true) :
  (Decimal.of p s x ok fits).units.toInt * 10 ^ x.exp = x.num * 10 ^ s ∧ (Decimal.of p s x ok fits).Fits
  -- axiomas: propext, Classical.choice, Quot.sound
```

O decimal de `n` unidades de `10⁻ˢ`; `none` se tem mais de `p` dígitos.

```lean
def Decimal.ofUnits? (p s : Nat) (n : Int) (ok : Decimal.Ok p s := by decide) : Option (Decimal p s ok)
```

**`ofUnits?` é exato**: devolve o decimal com essas unidades, e só falha se não cabe em `p` dígitos.

```lean
theorem Decimal.ofUnits?_eq_some {p s : Nat} {ok : Decimal.Ok p s} {n : Int} {x : Decimal p s ok} :
  Decimal.ofUnits? p s n ok = some x ↔ x.units.toInt = n ∧ x.Fits
  -- axiomas: propext, Classical.choice, Quot.sound
```


O calendário: de um dia, contado de 1970, para ano, mês e dia, e de volta.

(ano, mês, dia) do dia `z` desde a época (algoritmo `civil_from_days` de H. Hinnant).

```lean
def Timestamp.civil (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := Int.fdiv z 146097
  let doe := (z - era * 146097).toNat
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)
```

**`civil` dá uma data que existe, e ela é a do dia `z`**, para qualquer `z`.

```lean
theorem Timestamp.civil_spec (z : Int) :
  ∃ y m d,
    Timestamp.civil z = (y, m, d) ∧
      (1 ≤ m ∧ m ≤ 12) ∧ (1 ≤ d ∧ d ≤ Timestamp.daysInMonth y m) ∧ Timestamp.daysOf y m d = z
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Valores e bytes

Um caso por tipo, e não a forma e depois o tipo: onde o tipo só é conhecido na execução, seriam dois testes por valor.

```lean
def DType.load (t : DType) {n : Nat} : t.Store n → Fin n → t.Val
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
```

Forma canônica de um valor após ida e volta pelo armazenamento. É a identidade em todo tipo (`DType.canon_id`, em
`Proof/FloatKey.lean`). Em `float64` e `float32` ela passa pelos bits, por isso não é a identidade por definição.

```lean
def DType.canon (t : DType) : t.Val → t.Val
  | .float64, x => Float.ofBits x.toBits
  | .float32, x => Float32.ofBits x.toBits
  | _, x => x
```

Um caso por tipo, e não `store`: em `Column.ofFn` o tipo só é conhecido na execução, e com `store` os tipos da mesma forma
dividem um laço, com a conversão numa chamada indireta por linha.

```lean
def DType.build (t : DType) (n : Nat) : (Fin n → t.Val) → n * 8 < USize.size → t.Store n

theorem DType.load_build (t : DType) (n : Nat) (f : Fin n → t.Val) (h : n * 8 < USize.size) (i : Fin n) :
  t.load (t.build n f h) i = t.canon (f i)
  -- axiomas: propext, Classical.choice, Quot.sound

def DType.gather (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) :
  t.Store m

theorem DType.load_gather (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n)
  (h : m * 8 < USize.size) (i : Fin m) : t.load (t.gather s idx h) i = t.load s (idx i)
  -- axiomas: propext, Classical.choice, Quot.sound
```


`canon` aparece nos enunciados dos níveis de baixo. Ele não muda nada:

Ida e volta pelo armazenamento é a identidade em todos os tipos.

```lean
theorem DType.canon_id (t : DType) (x : t.Val) : t.canon x = x
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Definições de apoio

```lean
instance Timestamp.instLE : LE Timestamp := ⟨fun a b => a.micros ≤ b.micros⟩
instance Timestamp.instLT : LT Timestamp := ⟨fun a b => a.micros < b.micros⟩
instance Timestamp.instDecidableLe (a b : Timestamp) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.micros ≤ b.micros))
instance Timestamp.instDecidableLt (a b : Timestamp) : Decidable (a < b) := inferInstanceAs (Decidable (a.micros < b.micros))

def Timestamp.pad (k x : Nat) : String := let s := toString x; "".pushn '0' (k - s.length) ++ s
```

`AAAA-MM-DD hh:mm:ss[.ffffff]` (como o polars exibe).

```lean
def Timestamp.toIso (t : Timestamp) : String :=
  let us := t.micros.toInt
  let secs := Int.fdiv us 1000000
  let frac := (Int.fmod us 1000000).toNat
  let days := Int.fdiv secs 86400
  let sod := (Int.fmod secs 86400).toNat
  let (y, m, d) := civil days
  let ys := if y ≥ 0 then pad 4 y.toNat else "-" ++ pad 4 (-y).toNat
  s!"{ys}-{pad 2 m}-{pad 2 d} {pad 2 (sod / 3600)}:{pad 2 (sod / 60 % 60)}:{pad 2 (sod % 60)}" ++
    (if frac == 0 then "" else "." ++ pad 6 frac)
```

Partes da unidade em um segundo.

```lean
def TimeUnit.perSec : TimeUnit → Int
  | .ms => 1000
  | .ns => 1000000000

instance Instant.instLE {u : TimeUnit} : LE (Instant u) := ⟨fun a b => a.ticks ≤ b.ticks⟩
instance Instant.instLT {u : TimeUnit} : LT (Instant u) := ⟨fun a b => a.ticks < b.ticks⟩
instance Instant.instDecidableLe {u : TimeUnit} (a b : Instant u) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ticks ≤ b.ticks))
instance Instant.instDecidableLt {u : TimeUnit} (a b : Instant u) : Decidable (a < b) := inferInstanceAs (Decidable (a.ticks < b.ticks))
```

`AAAA-MM-DD hh:mm:ss[.fff]`, com 3 casas em `ms` e 9 em `ns`.

```lean
def Instant.toIso {u : TimeUnit} (t : Instant u) : String :=
  let secs := Int.fdiv t.ticks.toInt u.perSec
  let frac := (Int.fmod t.ticks.toInt u.perSec).toNat
  let days := Int.fdiv secs 86400
  let sod := (Int.fmod secs 86400).toNat
  let (y, m, d) := Timestamp.civil days
  let pad := Timestamp.pad
  let ys := if y ≥ 0 then pad 4 y.toNat else "-" ++ pad 4 (-y).toNat
  s!"{ys}-{pad 2 m}-{pad 2 d} {pad 2 (sod / 3600)}:{pad 2 (sod / 60 % 60)}:{pad 2 (sod % 60)}" ++
    (if frac == 0 then "" else "." ++ pad (match u with | .ms => 3 | .ns => 9) frac)

instance Date.instLE : LE Date := ⟨fun a b => a.days ≤ b.days⟩
instance Date.instLT : LT Date := ⟨fun a b => a.days < b.days⟩
instance Date.instDecidableLe (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.days ≤ b.days))
instance Date.instDecidableLt (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.days < b.days))
```

`AAAA-MM-DD`.

```lean
def Date.toIso (t : Date) : String :=
  let (y, m, d) := Timestamp.civil t.days.toInt
  let ys := if y ≥ 0 then Timestamp.pad 4 y.toNat else "-" ++ Timestamp.pad 4 (-y).toNat
  s!"{ys}-{Timestamp.pad 2 m}-{Timestamp.pad 2 d}"

instance Time.instLE : LE Time := ⟨fun a b => a.nanos ≤ b.nanos⟩
instance Time.instLT : LT Time := ⟨fun a b => a.nanos < b.nanos⟩
instance Time.instDecidableLe (a b : Time) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.nanos ≤ b.nanos))
instance Time.instDecidableLt (a b : Time) : Decidable (a < b) := inferInstanceAs (Decidable (a.nanos < b.nanos))
instance Time.instDecidableInDay (t : Time) : Decidable t.InDay := inferInstanceAs (Decidable (_ ∧ _))
```

`hh:mm:ss[.fffffffff]`. Um número fora do dia aparece como está: `time(-1 ns)`.

```lean
def Time.toIso (t : Time) : String :=
  if t.InDay then
    let n := t.nanos.toInt.toNat
    let s := n / 1000000000
    let pad := Timestamp.pad
    s!"{pad 2 (s / 3600)}:{pad 2 (s / 60 % 60)}:{pad 2 (s % 60)}" ++ (if n % 1000000000 == 0 then "" else "." ++ pad 9 (n % 1000000000))
  else s!"time({t.nanos} ns)"

instance Decimal.okDecidable (p s : Nat) : Decidable (Decimal.Ok p s) := inferInstanceAs (Decidable (_ ∧ _))
instance Decimal.instLE {p s : Nat} {ok : Decimal.Ok p s} : LE (Decimal p s ok) := ⟨fun a b => a.units ≤ b.units⟩
instance Decimal.instLT {p s : Nat} {ok : Decimal.Ok p s} : LT (Decimal p s ok) := ⟨fun a b => a.units < b.units⟩
instance Decimal.instDecidableLe {p s : Nat} {ok : Decimal.Ok p s} (a b : Decimal p s ok) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.units ≤ b.units))
instance Decimal.instDecidableLt {p s : Nat} {ok : Decimal.Ok p s} (a b : Decimal p s ok) : Decidable (a < b) := inferInstanceAs (Decidable (a.units < b.units))
```

Um número escrito em base 10, sem arredondar: `num · 10⁻ᵉˣᵖ`. É o tipo do argumento de `Decimal.of`, e aceita `5`, `12.34` e `-0.5`.

```lean
structure Exact where
  num : Int
  exp : Nat
```

O número em unidades de `10⁻ˢ`; `none` se tem dígitos depois disso.

```lean
def Decimal.Exact.units? (x : Decimal.Exact) (s : Nat) : Option Int :=
  if x.exp ≤ s then some (x.num * 10 ^ (s - x.exp))
  else if x.num % 10 ^ (x.exp - s) = 0 then some (x.num / 10 ^ (x.exp - s)) else none
```

O número como `Decimal p s`; `none` se não cabe exatamente.

```lean
def Decimal.Exact.to? (x : Decimal.Exact) (p s : Nat) (ok : Decimal.Ok p s := by decide) :
  Option (Decimal p s ok) := (x.units? s).bind (ofUnits? p s · ok)
```

Sempre com os `s` dígitos depois do ponto: `12.30`.

```lean
def Decimal.toDigits {p s : Nat} {ok : Decimal.Ok p s} (x : Decimal p s ok) : String :=
  let n := x.units.toInt.natAbs
  let sign := if x.units.toInt < 0 then "-" else ""
  let frac := toString (n % 10 ^ s)
  sign ++ toString (n / 10 ^ s) ++ (if s = 0 then "" else "." ++ "".pushn '0' (s - frac.length) ++ frac)
```

A chave do kernel, a partir dos bits.

```lean
def FloatKey.bkey64 (b : UInt64) : UInt64 :=
  let b := if b == 0x8000000000000000 then 0 else if b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else b
  if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000
```

A chave do kernel, a partir dos bits.

```lean
def FloatKey.bkey32 (b : UInt32) : UInt32 :=
  let b := if b == 0x80000000 then 0 else if b &&& 0x7FFFFFFF > 0x7F800000 then 0x7FC00000 else b
  if b >>> 31 == 1 then ~~~b else b ||| 0x80000000
```

Código de um valor, como está no buffer, cuja igualdade (estrutural) é a igualdade da API.

```lean
def Prim.enc (p : Prim) : p.layout.Raw → UInt64 ⊕ String
  | .bool, x => .inl (if x then 1 else 0)
  | .int32, x => .inl x.toInt32.toInt64.toUInt64
  | .int8, x => .inl x.toInt8.toInt64.toUInt64
  | .int16, x => .inl x.toInt16.toInt64.toUInt64
  | .uint8, x => .inl x.toUInt64
  | .uint16, x => .inl x.toUInt64
  | .uint32, x => .inl x.toUInt64
  | .uint64, x => .inl x
  | .int64, x => .inl x
  | .float64, x => .inl (FloatKey.bkey64 x)
  | .float32, x => .inl (FloatKey.bkey32 x).toUInt64
  | .utf8, x => .inr x
```

O hash das chaves de `enc`. Quem agrupa por hash o liga com `attribute [local instance]`.

```lean
def DType.encHash : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)
```

Código de um valor cuja igualdade (estrutural) é a igualdade da API.

```lean
def DType.enc (t : DType) (x : t.Val) : UInt64 ⊕ String := t.prim.enc (t.toRaw x)
```

Dias desde 1970-01-01 do dia `d/m/y` (algoritmo `days_from_civil` de H. Hinnant; inverso de `civil`).

```lean
def Timestamp.daysOf (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let doy : Int := ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat)
  era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + doy) - 719468
```

Maior múltiplo de `len` (a partir de `origin`) que não passa de `x`; `len = 0` devolve `x`.

```lean
def Timestamp.floorTo (x len origin : Int) : Int := if len = 0 then x else x - (x - origin) % len
```

