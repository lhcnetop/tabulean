# Nível 4: coluna


Uma coluna são duas coisas: os valores (`data`) e, se ela pode ter nulos, um bit por linha dizendo quais valem (`valid`).

**Garantido pelo tipo**: a coluna tem `n` valores do seu tipo e, se há bits de validade, um por linha.

**Provado à parte**: que uma coluna de texto é bem formada (`TextWF`). O tipo `Column .utf8` não promete posições em ordem nem UTF-8 válido. A biblioteca prova isso para as colunas que ela cria e o exige na ida e volta do Parquet.

**Não garantido por nenhum dos dois**: num dicionário, um código pode estar fora do dicionário (a linha vale `""`), e uma coluna `boxed` pode ter menos textos que linhas (as que faltam valem `""`). Ler continua seguro.

**Só testado**: `Column.nullCount`.

## Um contrato por tipo de coluna

A regra do nulo é a mesma em todos os tipos, por isso não está na tabela: a linha é nula se `valid` existe e o bit dela é 0; o valor que está em `data` nessa linha não é lido por `get`. Sem `valid`, nenhuma linha é nula. `canon` nunca muda o valor (`DType.canon_id`, no [nível 3](3-tipos.md)): em `float32` e `float64` ele é a passagem pelos bits.

| Tipo | Na memória, para `n` linhas | Bytes por valor | Valor em Lean | O que gravar e ler muda (`canon`) | O que a boa formação exige (`ColWF`) |
|---|---|---|---|---|---|
| `bool` | `Bitmap n` | 1/8 (um bit) | `Bool` | nada | nada: o tipo já garante |
| `int8` | `Buf UInt8 n` | 1 | `Int8` | nada | nada: o tipo já garante |
| `int16` | `Buf UInt16 n` | 2 | `Int16` | nada | nada: o tipo já garante |
| `int32` | `Buf UInt32 n` | 4 | `Int32` | nada | nada: o tipo já garante |
| `int64` | `Buf UInt64 n` | 8 | `Int64` | nada | nada: o tipo já garante |
| `uint8` | `Buf UInt8 n` | 1 | `UInt8` | nada | nada: o tipo já garante |
| `uint16` | `Buf UInt16 n` | 2 | `UInt16` | nada | nada: o tipo já garante |
| `uint32` | `Buf UInt32 n` | 4 | `UInt32` | nada | nada: o tipo já garante |
| `uint64` | `Buf UInt64 n` | 8 | `UInt64` | nada | nada: o tipo já garante |
| `float32` | `Buf UInt32 n` | 4 | `Float32` | `Float32.ofBits (Float32.toBits x)` | nada: o tipo já garante |
| `float64` | `Buf UInt64 n` | 8 | `Float` | `Float.ofBits (Float.toBits x)` | nada: o tipo já garante |
| `utf8` | `StrBuf n` | 4 da posição, mais os do texto | `String` | nada | `Parquet.TextWF c` |
| `date` | `Buf UInt32 n` | 4 | `Date` | nada | nada: o tipo já garante |
| `timestamp` | `Buf UInt64 n` | 8 | `Timestamp` | nada | nada: o tipo já garante |
| `timestampMs` | `Buf UInt64 n` | 8 | `Instant TimeUnit.ms` | nada | nada: o tipo já garante |
| `timestampNs` | `Buf UInt64 n` | 8 | `Instant TimeUnit.ns` | nada | nada: o tipo já garante |
| `time` | `Buf UInt64 n` | 8 | `Time` | nada | nada: o tipo já garante |
| `decimal p s` | `Buf UInt64 n` | 8 | `Decimal p s` | nada | nada: o tipo já garante |


## O que é

```lean
structure Column (t : DType) (n : Nat) where
  data : t.Store n
  valid : Option (Bitmap n)
```

Uma coluna de textos.

```lean
inductive StrBuf (n : Nat) where
  | plain (b : TextBuf n)
  /-- Um dicionário: a linha `i` é o texto `codes[i]` de `vals`. Um código fora de `vals` vale `""`. Com `uniq`, os textos de `vals` são
  todos diferentes, e comparar códigos é comparar textos (`load_dict_eq_iff`). -/
  | dict {d : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) (uniq : Option (PLift vals.AllDistinct))
  /-- Um `String` por linha (ver doc do módulo); não aparece em nada que o leitor produz. -/
  | boxed (a : Array String)
```

Os textos são todos diferentes.

```lean
def TextBuf.AllDistinct {d : Nat} (vals : TextBuf d) : Prop := ∀ i j, vals.load i = vals.load j → i = j
```


## O que significa

`c.get i` é o valor da linha `i`, ou `none` se ela é nula. É só por ele que os níveis de cima falam de uma coluna.

Denotação: valor da linha `i`, ou `none` se nulo.

```lean
def Column.get {t : DType} {n : Nat} (c : Column t n) (i : Fin n) : Option t.Val :=
  match c.valid with
  | none => some (t.load c.data i)
  | some v => if v.get i then some (t.load c.data i) else none
```

Validade da linha `i`, sem `Option`.

```lean
def Column.validAt {t : DType} {n : Nat} (c : Column t n) (i : Fin n) : Bool :=
  match c.valid with
  | none => true
  | some v => v.get i

def StrBuf.load {n : Nat} (s : StrBuf n) (i : Fin n) : String :=
  match s with
  | .plain b => b.load i
  | .dict codes vals _ => codeText vals (codes.get i)
  | .boxed a => a.getD i.val ""
```


## O que promete

Criar uma coluna e ler a linha `i` dá o valor `i`:

Constrói a partir de uma função de valores possivelmente nulos.

```lean
def Column.ofFn {t : DType} (n : Nat) (f : Fin n → Option t.Val) (h : n * 8 < USize.size) : Column t n

theorem Column.get_ofFn {t : DType} (n : Nat) (f : Fin n → Option t.Val) (h : n * 8 < USize.size)
  (i : Fin n) : (Column.ofFn n f h).get i = Option.map t.canon (f i)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Sem nulos: não aloca bitmap de validade.

```lean
def Column.ofFnDense {t : DType} (n : Nat) (f : Fin n → t.Val) (h : n * 8 < USize.size) : Column t n

theorem Column.get_ofFnDense {t : DType} (n : Nat) (f : Fin n → t.Val) (h : n * 8 < USize.size) (i : Fin n) :
  (Column.ofFnDense n f h).get i = some (t.canon (f i))
  -- axiomas: propext, Classical.choice, Quot.sound
```


Escolher linhas, repetidas ou não, em qualquer ordem:

```lean
def Column.gather {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n)
  (h : m * 8 < USize.size) : Column t m

theorem Column.get_gather {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n)
  (h : m * 8 < USize.size) (i : Fin m) : (c.gather idx h).get i = c.get (idx i)
  -- axiomas: propext, Classical.choice, Quot.sound
```


Aplicar uma função a cada valor não nulo:

Mapa elemento a elemento (nulo ↦ nulo).

```lean
def Column.map {t : DType} {n : Nat} {u : DType} (c : Column t n) (f : t.Val → u.Val)
  (h : n * 8 < USize.size) : Column u n

theorem Column.get_map {t : DType} {n : Nat} {u : DType} (c : Column t n) (f : t.Val → u.Val)
  (h : n * 8 < USize.size) (i : Fin n) : (c.map f h).get i = Option.map u.canon (Option.map f (c.get i))
  -- axiomas: propext, Classical.choice, Quot.sound
```


Combinação de duas colunas (nulo se qualquer lado for nulo).

```lean
def Column.zipWith {t : DType} {n : Nat} {u v : DType} (a : Column t n) (b : Column u n)
  (f : t.Val → u.Val → v.Val) (h : n * 8 < USize.size) : Column v n :=
  ofFn n (fun i => match a.get i, b.get i with
    | some x, some y => some (f x y)
    | _, _ => none) h

def Column.toList {t : DType} {n : Nat} (c : Column t n) : List (Option t.Val) := List.ofFn c.get

def Column.ofArray (t : DType) (xs : Array (Option t.Val)) (h : xs.size * 8 < USize.size) :
  Column t xs.size :=
  ofFn xs.size (fun i => xs[i]) h

def Column.ofArrayDense (t : DType) (xs : Array t.Val) (h : xs.size * 8 < USize.size) : Column t xs.size :=
  ofFnDense xs.size (fun i => xs[i]) h
```


O bit de um filtro: nulo conta como falso.

Máscara booleana sem `Option`: `true` sse o valor é `some true`.

```lean
def Column.maskAt {n : Nat} (c : Column DType.bool n) (i : Fin n) : Bool

theorem Column.maskAt_eq {n : Nat} (c : Column DType.bool n) (i : Fin n) :
  c.maskAt i = (c.get i == some true)
  -- axiomas: propext, Classical.choice, Quot.sound
```


### Texto com dicionário

Trocar o dicionário pelos textos, ou montar o layout Arrow, não muda nenhuma linha:

Os mesmos textos sem dicionário: no layout Arrow, ou um `String` por linha se passarem de 2 GiB.

```lean
def StrBuf.toPlain {n : Nat} (s : StrBuf n) : StrBuf n
```

**Tirar o dicionário não muda nenhuma linha.**

```lean
theorem StrBuf.load_toPlain {n : Nat} (s : StrBuf n) (i : Fin n) : s.toPlain.load i = s.load i
  -- axiomas: propext, Classical.choice, Quot.sound
```

O texto no layout Arrow. Um laço sobre os bytes começa por aqui; no `none`, vale `load`, linha a linha.

```lean
def StrBuf.text? {n : Nat} (s : StrBuf n) : Option (TextBuf n)

theorem StrBuf.load_text? {n : Nat} {s : StrBuf n} {b : TextBuf n} (h : s.text? = some b) (i : Fin n) :
  b.load i = s.load i
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Provado à parte: textos bem formados

Uma coluna de texto bem formada: offsets em ordem e dentro dos dados, menos de 2 GiB, UTF-8 válido nas linhas não nulas. Com dicionário,
isto vale para os buffers que `text?` monta, e os textos usados são válidos mesmo que ele não os monte.

```lean
structure TextWF {n : Nat} (c : Column .utf8 n) : Prop where
  arrow : ∀ b, StrBuf.text? c.data = some b → (∀ i < n, offAt b.offsets.bytes i ≤ offAt b.offsets.bytes (i + 1)) ∧
    offAt b.offsets.bytes n ≤ b.data.size ∧ b.data.size < USize.size ∧ offAt b.offsets.bytes n < 2 ^ 31 ∧
    ∀ i : Fin n, c.validAt i = true → (b.data.extract (b.start i) (b.stop i)).IsValidUTF8
  dict : UsedOK c.data c.validAt
```

Numa coluna com dicionário, os textos que as linhas `ok` usam são UTF-8 válido.

```lean
def Parquet.UsedOK {n : Nat} (s : StrBuf n) (ok : Fin n → Bool) : Prop :=
  match s with
  | .dict (d := d) codes vals _ => ∀ i, ok i = true → ∀ h : (codes.get i).toNat < d,
      (vals.data.extract (vals.start ⟨_, h⟩) (vals.stop ⟨_, h⟩)).IsValidUTF8
  | _ => True
```

`TextWF` nas colunas de texto, nada nas outras.

```lean
def Parquet.ColWF (t : DType) (n : Nat) : Column t n → Prop
  | .utf8, _, c => TextWF c
  | _, _, _ => True

theorem Parquet.colWF_ofFn {t : DType} {n : Nat} (f : Fin n → Option t.Val) (h : n * 8 < USize.size) :
  Parquet.ColWF t n (Column.ofFn n f h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.colWF_ofFnDense {t : DType} {n : Nat} (f : Fin n → t.Val) (h : n * 8 < USize.size) :
  Parquet.ColWF t n (Column.ofFnDense n f h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.colWF_gather {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n)
  (h : m * 8 < USize.size) : Parquet.ColWF t m (c.gather idx h)
  -- axiomas: propext, Classical.choice, Quot.sound
```


As operações de tabela conservam a boa formação: os teoremas `dfWF_…`, em [porta-parquet.md](porta-parquet.md).

## Definições de apoio

O texto do código `c`; `""` se `c` está fora.

```lean
def StrBuf.codeText {d : Nat} (vals : TextBuf d) (c : UInt32) : String :=
  if h : c.toNat < d then vals.load ⟨c.toNat, h⟩ else ""

def StrBuf.build (n : Nat) (f : Fin n → String) (_h : n * 8 < USize.size) : StrBuf n :=
  match TextBuf.build? n f with
  | some b => if Utf8.allFin n (fun i => b.load i == f i) 0 then .plain b else .boxed (Array.ofFn f)
  | none => .boxed (Array.ofFn f)
```

Um valor como está no buffer.

```lean
abbrev Layout.Raw : Layout → Type
  | .bit => Bool
  | .w8 => UInt8
  | .w16 => UInt16
  | .w32 => UInt32
  | .w64 => UInt64
  | .str => String
```

Inteiro com sinal? Só importa ao alargar um valor de 8 ou 16 bits.

```lean
def Prim.signed : Prim → Bool
  | .int8 | .int16 | .int32 | .int64 => true
  | _ => false

instance DType.instToStringVal (t : DType) : ToString t.Val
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
```

Igualdade de valores como no polars: para floats, `NaN == NaN` e `-0.0 == 0.0` (o `==` de
IEEE não serve para agrupar, deduplicar ou juntar). Vale em `group_by`, `unique`, `join`,
`is_in` e nos filtros `==`/`!=`.

```lean
def DType.floatEq (a b : Float) : Bool := (a.isNaN && b.isNaN) || a == b

def DType.float32Eq (a b : Float32) : Bool := (a.isNaN && b.isNaN) || a == b

instance DType.instBEqVal (t : DType) : BEq t.Val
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
```

O valor a partir do que está no buffer.

```lean
def DType.ofRaw (t : DType) : t.layout.Raw → t.Val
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
```

O que vai para o buffer. `t.store` recebe um laço por forma e lhe dá a conversão do tipo. Dentro do laço a palavra é um `UInt8`, …, `UInt64`, e não um `t.layout.Raw`: o compilador não sabe o que este é e faria um objeto por valor.

```lean
def DType.store {C : Layout → Type} (t : DType) (bit : (t.Val → Bool) → C Layout.bit)
  (w8 : (t.Val → UInt8) → C Layout.w8) (w16 : (t.Val → UInt16) → C Layout.w16)
  (w32 : (t.Val → UInt32) → C Layout.w32) (w64 : (t.Val → UInt64) → C Layout.w64)
  (str : (t.Val → String) → C Layout.str) : C t.layout :=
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
```

Um valor como fica no buffer.

```lean
def DType.toRaw (t : DType) (x : t.Val) : t.layout.Raw :=
  t.store (C := Layout.Raw) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x) (fun c => c x)
```

Bytes de texto de uma coluna, pelos offsets.

```lean
def Parquet.textSize {n : Nat} (c : Column DType.utf8 n) : Nat :=
  match StrBuf.text? c.data with
  | some b => offAt b.offsets.bytes n
  | none => (joined ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8))).size
```

O kernel dá colunas bem formadas a partir de colunas bem formadas. Vale para todos os da API.

```lean
def Parquet.KernWF {t u : DType} {f : t.Val → Option u.Val} (K : Kern1 f) : Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (c : Column t n), ColWF t n c → ColWF u n (K.run h c)
```

O mesmo, para dois operandos.

```lean
def Parquet.Kern2WF {t u v : DType} {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) : Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n), ColWF v n (K.run h a b)

def Parquet.OpdWF {t : DType} {n : Nat} : Opd t n → Prop
  | .win (N := N) c _ _ => ColWF t N c
  | .lit _ => True
```

O kernel que recebe os nulos pode devolver um dos operandos: o resultado é bem formado se eles são.

```lean
def Parquet.KernOptWF {t u v : DType} {f : Option t.Val → Option u.Val → Option v.Val} (K : KernOpt f) :
  Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n), OpdWF a → OpdWF b → ColWF v n (K.run h a b)
```

Os kernels da expressão dão textos bem formados. Vale para toda expressão escrita com a API (tática `text_wf`); só um
`mapK` ou `zipK` montado à mão, que produza texto, precisa de prova.

```lean
def Parquet.ExprWF {σ : Schema} {t : DType} : Expr σ t → Prop
  | _, .col _ | _, .lit _ => True
  | _, .map _ _ a | _, .isNull a => ExprWF a
  | _, .zip _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => ExprWF a ∧ ExprWF b
  | _, .mapK _ _ K a => KernWF K ∧ ExprWF a
  | _, .zipK _ _ K a b => Kern2WF K ∧ ExprWF a ∧ ExprWF b
  | _, .zipOpt _ _ K a b => KernOptWF K ∧ ExprWF a ∧ ExprWF b
  | _, .cond c a b => ExprWF c ∧ ExprWF a ∧ ExprWF b
```

`ExprWF` para uma lista de expressões.

```lean
def Parquet.ExprsWF {σ τ : Schema} : Exprs σ τ → Prop
  | [], .nil => True
  | _ :: _, .cons _ e es => ExprWF e ∧ ExprsWF es
```

