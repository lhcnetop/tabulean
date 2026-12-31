# Nível 6: expressões


Uma expressão (`col "a" + 1`) é uma árvore. `e.eval r` diz o valor dela na linha `r`, ou `none` se é nulo.

**Como ler um contrato**: há dois casos.

- Funções com teorema `eval_…`: o enunciado diz o resultado em termos do valor da entrada.
- Funções só com definição (`abs`, `+`, `<`…): a definição, mostrada aqui, é o contrato. Em `.mapK f k` e `.zipK f k`, o significado é `f`; `k` é a versão rápida, que carrega a prova de que dá o mesmo que `f`.

**O que promete**: calcular uma coluna inteira dá, em cada linha, o mesmo que `eval` naquela linha.

**Confiança em `Float`**: as contas de `Float` são as do processador. O Lean não tem axiomas sobre elas, então nenhum teorema diz que `0.1 + 0.2` dá um certo número.

## O que é

Expressão tipada sobre linhas de schema `σ`.

```lean
inductive Expr (σ : Schema) : DType → Type where
  /-- Coluna (por posição; o nome vem do schema). -/
  | col {t : DType} (ix : Idx σ t) : Expr σ t
  /-- Literal (possivelmente nulo). -/
  | lit {t : DType} (v : Option t.Val) : Expr σ t
  /-- Função elemento a elemento; nulo ↦ nulo; `f` pode produzir nulo. -/
  | map {t u : DType} (name : String) (f : t.Val → Option u.Val) (a : Expr σ t) : Expr σ u
  /-- Função binária elemento a elemento; nulo se algum lado for nulo. -/
  | zip {t u v : DType} (name : String) (f : t.Val → u.Val → Option v.Val) (a : Expr σ t) (b : Expr σ u) : Expr σ v
  /-- `map` com a versão por coluna de `f`. -/
  | mapK {t u : DType} (name : String) (f : t.Val → Option u.Val) (K : Kern1 f) (a : Expr σ t) : Expr σ u
  /-- `zip` com a versão por coluna de `f`. -/
  | zipK {t u v : DType} (name : String) (f : t.Val → u.Val → Option v.Val) (K : Kern2 f) (a : Expr σ t) (b : Expr σ u) :
      Expr σ v
  /-- Função binária que também recebe os nulos: um nulo não apaga o resultado, a não ser que `f` queira. -/
  | zipOpt {t u v : DType} (name : String) (f : Option t.Val → Option u.Val → Option v.Val) (K : KernOpt f) (a : Expr σ t) (b : Expr σ u) :
      Expr σ v
  /-- Comparação; nulo se algum lado for nulo. `f` é quem executa, e `hf` diz que é `op`: é o que
  deixa a leitura de Parquet decidir que blocos pular. -/
  | cmp {t : DType} (name : String) (op : CmpOp) (f : t.Val → t.Val → Option Bool)
      (hf : ∀ x y, f x y = some (op.run t x y))
      (a b : Expr σ t) : Expr σ .bool
  /-- E de Kleene. -/
  | and (a b : Expr σ .bool) : Expr σ .bool
  /-- OU de Kleene. -/
  | or (a b : Expr σ .bool) : Expr σ .bool
  | isNull {t : DType} (a : Expr σ t) : Expr σ .bool
  /-- `fill_null`/`coalesce`: `a` se não nulo, senão `b`. -/
  | fillNull {t : DType} (a b : Expr σ t) : Expr σ t
  /-- `when c then a otherwise b` (nulo em `c` ↦ `b`). -/
  | cond {t : DType} (c : Expr σ .bool) (a b : Expr σ t) : Expr σ t
```

Tipos numéricos.

```lean
class NumT (t : DType) where
  add : t.Val → t.Val → t.Val
  sub : t.Val → t.Val → t.Val
  mul : t.Val → t.Val → t.Val
  neg : t.Val → t.Val
  zero : t.Val
  ofNat : Nat → t.Val
  toFloat : t.Val → Float
  /-- As mesmas operações por coluna; sem elas, valem valor a valor. -/
  addK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (add x y)) := .slow _
  subK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (sub x y)) := .slow _
  mulK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (mul x y)) := .slow _
  divK : Kern2 (t := t) (u := t) (v := .float64) (fun x y => some (toFloat x / toFloat y)) := .slow _
  negK : Kern1 (t := t) (u := t) (fun x => some (neg x)) := .slow _
```

Tipos inteiros: as duas divisões inteiras e os dois restos. Divisor zero ↦ nulo. `div` e `mod` truncam na direção do zero, como `/` e `%`
de `Int64`; `floorDiv` e `floorMod` arredondam para baixo, como no Python e no polars. `ofInt` dá a volta no que não cabe no tipo: só
`minValue` por `-1` nas divisões.

```lean
class IntT (t : DType) where
  div : t.Val → t.Val → Option t.Val
  mod : t.Val → t.Val → Option t.Val
  /-- As mesmas operações por coluna; sem elas, valem valor a valor. -/
  divK : Kern2 (t := t) (u := t) (v := t) div := .slow _
  modK : Kern2 (t := t) (u := t) (v := t) mod := .slow _
  floorDiv : t.Val → t.Val → Option t.Val
  floorMod : t.Val → t.Val → Option t.Val
  floorDivK : Kern2 (t := t) (u := t) (v := t) floorDiv := .slow _
  floorModK : Kern2 (t := t) (u := t) (v := t) floorMod := .slow _
  toInt : t.Val → Int
  ofInt : Int → t.Val
  div_eq : ∀ x y, div x y = if toInt y = 0 then none else some (ofInt ((toInt x).tdiv (toInt y)))
  mod_eq : ∀ x y, mod x y = if toInt y = 0 then none else some (ofInt ((toInt x).tmod (toInt y)))
  floorDiv_eq : ∀ x y, floorDiv x y = if toInt y = 0 then none else some (ofInt ((toInt x).fdiv (toInt y)))
  floorMod_eq : ∀ x y, floorMod x y = if toInt y = 0 then none else some (ofInt ((toInt x).fmod (toInt y)))
```

Tipos ordenados: `<` e `≤` em execução. Há **uma só ordem por tipo**, a de `DType.ordLt`, que é total a
menos da igualdade da API. Vale em `<`, `<=`, `>`, `>=`, `isBetween` e `sort`. `min` e `max` só dão
`NaN` quando não há outro valor (`isNaN`).

```lean
class OrdT (t : DType) where
  lt : t.Val → t.Val → Bool
  le : t.Val → t.Val → Bool
  isNaN : t.Val → Bool := fun _ => false
  lt_eq : ∀ a b, lt a b = t.ordLt a b := by intros; rfl
  le_eq : ∀ a b, le a b = !t.ordLt b a
  isNaN_eq : ∀ a, isNaN a = t.ordNaN a := by intros; rfl
```

Tipos com valor absoluto.

```lean
class AbsT (t : DType) where
  abs : t.Val → t.Val
  /-- A mesma função por coluna. -/
  absK : Kern1 (t := t) (u := t) (fun x => some (abs x)) := .total abs
```

Tipos com sinal, para `sign`.

```lean
class SignT (t : DType) where
  sign : t.Val → t.Val
  signK : Kern1 (t := t) (u := t) (fun x => some (sign x))
```


## O que significa

**Denotação** de uma expressão sobre uma linha.

```lean
def Expr.eval {σ : Schema} {t : DType} : Expr σ t → Row σ → Option t.Val
  | _, .col ix, r => r.getIdx ix
  | _, .lit v, _ => v
  | _, .map _ f a, r => (a.eval r).bind f
  | _, .zip _ f a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .mapK _ f _ a, r => (a.eval r).bind f
  | _, .zipK _ f _ a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .zipOpt _ f _ a b, r => f (a.eval r) (b.eval r)
  | _, .cmp _ _ f _ a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .and a b, r => kand (a.eval r) (b.eval r)
  | _, .or a b, r => kor (a.eval r) (b.eval r)
  | _, .isNull a, r => some (a.eval r).isNone
  | _, .fillNull a b, r => match a.eval r with
    | some x => some x
    | none => b.eval r
  | _, .cond c a b, r => if c.eval r = some true then a.eval r else b.eval r
```

Predicado booleano associado (nulo ↦ falso), usado por `filter`.

```lean
def Expr.holds {σ : Schema} (e : Expr σ DType.bool) (r : Row σ) : Bool := e.eval r == some true
```

E de Kleene.

```lean
def Expr.kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none
```

OU de Kleene.

```lean
def Expr.kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none
```


## O que promete

A expressão como coluna. Colunas passam sem cópia.

```lean
def Expr.evalCol {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) : Column t df.nrows
```

**Especificação de `evalCol`**.

```lean
theorem Expr.get_evalCol {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
  (e.evalCol df).get i = e.evalM (df.row i)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Uma linha da expressão, lida das colunas sem montar a linha. Serve para ler poucas linhas; para
todas, `evalCol` é mais rápido.

```lean
def Expr.evalFn {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) : Fin df.nrows → Option t.Val
```

**Especificação da avaliação vetorizada**: coincide com a denotação linha a linha.

```lean
theorem Expr.evalFn_eq {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
  e.evalFn df i = e.eval (df.row i)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`evalCol` por blocos de linhas, em `T` tarefas. Quando a expressão lê mais de 128 KiB de texto, os blocos são cortados pela
quantidade de bytes, de 64 KiB a 1 MiB cada um (`Column.blocksAt`): poucas linhas longas também são divididas, e uma parte da tabela
com textos maiores não fica toda com a mesma tarefa. Se a expressão ganha com blocos grandes (`wide`), é um bloco por tarefa, de até
16 MiB.

```lean
def Expr.evalColT {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) (T : Nat) :
  Column t df.nrows
```

**Especificação de `evalColT`**: o número de tarefas não muda os valores.

```lean
theorem Expr.get_evalColT {σ : Schema} {t : DType} (e : Expr σ t) (df : DataFrame σ) (T : Nat)
  (i : Fin df.nrows) : (e.evalColT df T).get i = (e.evalCol df).get i
  -- axiomas: propext, Classical.choice, Quot.sound
```

Valor como fica *depois de materializado* numa coluna: colunas passam intactas (sem cópia);
os demais nós passam por `DType.canon` (identidade em runtime).

```lean
def Expr.evalM {σ : Schema} {t : DType} : Expr σ t → Row σ → Option t.Val

theorem Expr.evalM_eq_eval {σ : Schema} {t : DType} (e : Expr σ t) (r : Row σ) : e.evalM r = e.eval r
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Colunas, constantes e nulos

Coluna por nome: `col "fare"`. Nome checado em compilação, tipo inferido do schema.

```lean
def col {σ : Schema} (nm : String) {t : DType} [h : HasIdx σ nm t] : Expr σ t := .col h.idx
```

Literal: `lit (2.5 : Float)`, `lit true`, `lit (3 : Int64)`.

```lean
def lit {σ : Schema} {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := Expr.litOf x
```

Literal nulo.

```lean
def Expr.null {σ : Schema} {t : DType} : Expr σ t := .lit none

def Expr.isNotNull {σ : Schema} {t : DType} (a : Expr σ t) : Expr σ DType.bool := not a.isNull

def Expr.cast {σ : Schema} {t : DType} (a : Expr σ t) (u : DType) [CastT t u] : Expr σ u := .mapK s!"cast[{repr u}]" CastT.cast CastT.castK a
```


## Contas

`abs()`: valor absoluto. Em floats, `-0.0` vira `0.0`.

```lean
def Expr.abs {σ : Schema} {t : DType} [AbsT t] (a : Expr σ t) : Expr σ t := .mapK "abs" (fun x => some (AbsT.abs x)) AbsT.absK a
```

Divisão verdadeira (sempre `float64`, como `/` no polars).

```lean
def Expr.truediv {σ : Schema} {t : DType} [NumT t] (a b : Expr σ t) : Expr σ DType.float64 :=
  .zipK "/" (fun x y => some (NumT.toFloat x / NumT.toFloat y)) NumT.divK a b
```

`clip(lo, hi)`. Como no polars, um valor `NaN` fica como está e um limite `NaN` não limita. Se `hi < lo`, um valor menor que
`lo` vira `lo`.

```lean
def Expr.clip {σ : Schema} {t : DType} [OrdT t] (a : Expr σ t) (lo hi : t.Val) : Expr σ t :=
  .mapK "clip" (fun x => some (if OrdT.lt x lo && !OrdT.isNaN lo then lo else if OrdT.lt hi x && !OrdT.isNaN x then hi else x))
    ((clipK t lo hi).congr fun x => ‹prova›) a

def Expr.sqrt {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64 := .mapK (t := .float64) (u := .float64) "sqrt" (fun x => some (Float.sqrt x)) (floatK Float.sqrt) a

def Expr.exp {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64 := .mapK (t := .float64) (u := .float64) "exp" (fun x => some (Float.exp x)) (floatK Float.exp) a

def Expr.log {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64 := .mapK (t := .float64) (u := .float64) "log" (fun x => some (Float.log x)) (floatK Float.log) a

def Expr.floordiv {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) : Expr σ t := a.tdiv b
```

Divisão inteira que arredonda para baixo, como `//` no Python e no polars: `-7` por `2` dá `-4`. Divisor zero dá nulo, e `minValue` por `-1`
dá `minValue`, porque o quociente não cabe no tipo.

```lean
def Expr.floorDiv {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) : Expr σ t
```

**Especificação de `floorDiv`**: `Int.fdiv` nos inteiros. O quociente cabe no tipo, menos o de `minValue` por `-1`
(`toInt_floorDivI64`, `floorDivI64_minValue`).

```lean
theorem Expr.eval_floorDiv {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) (r : Row σ) :
  (a.floorDiv b).eval r = Expr.intOp Int.fdiv (a.eval r) (b.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

O resto de `floorDiv`, com o sinal do divisor, como `%` no Python e no polars: `-7` por `2` dá `1`. Divisor zero dá nulo.

```lean
def Expr.floorMod {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) : Expr σ t
```

**Especificação de `floorMod`**: `Int.fmod` nos inteiros, que sempre cabe no tipo (`toInt_floorModI64`).

```lean
theorem Expr.eval_floorMod {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) (r : Row σ) :
  (a.floorMod b).eval r = Expr.intOp Int.fmod (a.eval r) (b.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Divisão inteira que trunca na direção do zero, como `/` de `Int64` e `Int.tdiv`: `-7` por `2` dá `-3`. Divisor zero dá nulo, e `minValue`
por `-1` dá `minValue`. O resto dela é `%`. Para arredondar para baixo, como `//` no Python e no polars, use `floorDiv`.

```lean
def Expr.tdiv {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) : Expr σ t
```

**Especificação de `tdiv`**: `Int.tdiv` nos inteiros.

```lean
theorem Expr.eval_tdiv {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) (r : Row σ) :
  (a.tdiv b).eval r = Expr.intOp Int.tdiv (a.eval r) (b.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`a % b` é o resto de `tdiv`, com o sinal do dividendo, como `%` de `Int64` e `Int.tmod`: `-7 % 2` dá `-1`. Divisor zero dá nulo. Para o
resto com o sinal do divisor, como no Python e no polars, use `floorMod`.

```lean
def Expr.instModOfIntT {σ : Schema} {t : DType} [IntT t] : Mod (Expr σ t)
```

**Especificação de `%`**: `Int.tmod` nos inteiros.

```lean
theorem Expr.eval_mod {σ : Schema} {t : DType} [IntT t] (a b : Expr σ t) (r : Row σ) :
  (a % b).eval r = Expr.intOp Int.tmod (a.eval r) (b.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`round(decimals, mode)`: `decimals` casas decimais. No meio de dois valores, o par (0.5 ↦ 0, 2.5 ↦ 2), como no polars;
`(mode := .halfAwayFromZero)` vai para longe do zero.

```lean
def Expr.round {σ : Schema} (a : Expr σ DType.float64) (decimals : Nat := 0)
  (mode : RoundMode := RoundMode.halfToEven) : Expr σ DType.float64
```

**Especificação de `round`**: cada valor é arredondado por `RoundMode.round`.

```lean
theorem Expr.eval_round {σ : Schema} (a : Expr σ DType.float64) (decimals : Nat) (mode : RoundMode)
  (r : Row σ) : (a.round decimals mode).eval r = Option.map (mode.round decimals) (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`ceil()`: o menor inteiro que não é menor que o valor.

```lean
def Expr.ceil {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64
```

**`ceil`**: `CeilBits.ceilF` de cada valor. O significado é provado: `CeilBits.ceilF_spec` (o menor inteiro que não é menor),
`ceilF_nonfinite` (infinitos e `NaN` ficam) e `ceilF_sign` (o bit de sinal fica, então `-0.5` dá `-0.0`).

```lean
theorem Expr.eval_ceil {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.ceil.eval r = Option.map CeilBits.ceilF (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`floor()`: o maior inteiro que não é maior que o valor (`eval_floor`).

```lean
def Expr.floor {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64
```

**`floor`**: `CeilBits.floorF` de cada valor. O significado: `CeilBits.floorF_spec` (o maior inteiro que não é maior),
`floorF_nonfinite` e `floorF_sign`.

```lean
theorem Expr.eval_floor {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.floor.eval r = Option.map CeilBits.floorF (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`truncate()`: tira a parte fracionária.

```lean
def Expr.truncate {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64
```

**`truncate`**: `CeilBits.truncF` de cada valor. O significado: `CeilBits.truncF_spec` (o inteiro na direção do zero),
`truncF_nonfinite` e `truncF_sign`.

```lean
theorem Expr.eval_truncate {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.truncate.eval r = Option.map CeilBits.truncF (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`sign()`: -1, 0 ou 1. Em floats, `NaN` e os dois zeros ficam como estão.

```lean
def Expr.sign {σ : Schema} {t : DType} [SignT t] (a : Expr σ t) : Expr σ t

theorem Expr.eval_sign {σ : Schema} {t : DType} [SignT t] (a : Expr σ t) (r : Row σ) :
  a.sign.eval r = Option.map SignT.sign (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`cbrt()`: raiz cúbica.

```lean
def Expr.cbrt {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.float64

theorem Expr.eval_cbrt {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.cbrt.eval r = Option.map Float.cbrt (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`is_finite()`: nem infinito nem `NaN`.

```lean
def Expr.isFinite {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.bool

theorem Expr.eval_isFinite {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.isFinite.eval r = Option.map Float.isFinite (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`is_infinite()`: infinito, de qualquer sinal.

```lean
def Expr.isInfinite {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.bool

theorem Expr.eval_isInfinite {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.isInfinite.eval r = Option.map Float.isInf (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`is_not_nan()`.

```lean
def Expr.isNotNan {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.bool

theorem Expr.eval_isNotNan {σ : Schema} (a : Expr σ DType.float64) (r : Row σ) :
  a.isNotNan.eval r = Option.map (fun x => !x.isNaN) (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`fill_nan(value)`: troca `NaN` por `v`. Nulo continua nulo.

```lean
def Expr.fillNan {σ : Schema} (a : Expr σ DType.float64) (v : Float) : Expr σ DType.float64

theorem Expr.eval_fillNan {σ : Schema} (a : Expr σ DType.float64) (v : Float) (r : Row σ) :
  (a.fillNan v).eval r = Option.map (fun x => if x.isNaN = true then v else x) (a.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```


O que `ceil`, `floor` e `truncate` dão, no número exato que o `Float` representa (`CeilBits.value`). Infinitos e `NaN` ficam como estão, e o bit de sinal é o da entrada: `ceil` de `-0.5` dá `-0.0`.

**`ceil`**: de um valor finito, o resultado é um número inteiro finito, o **menor inteiro que não é menor** que o valor.

```lean
theorem CeilBits.ceilF_spec (x : Float) (hf : x.isFinite = true) :
  (CeilBits.ceilF x).isFinite = true ∧
    ∃ z,
      CeilBits.value (CeilBits.ceilF x) = ↑z ∧
        CeilBits.value x ≤ ↑z ∧ ∀ (w : Int), CeilBits.value x ≤ ↑w → z ≤ w
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`floor`**: de um valor finito, o resultado é um número inteiro finito, o **maior inteiro que não é maior** que o valor.

```lean
theorem CeilBits.floorF_spec (x : Float) (hf : x.isFinite = true) :
  (CeilBits.floorF x).isFinite = true ∧
    ∃ z,
      CeilBits.value (CeilBits.floorF x) = ↑z ∧
        ↑z ≤ CeilBits.value x ∧ ∀ (w : Int), ↑w ≤ CeilBits.value x → w ≤ z
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`truncate`**: de um valor finito, o resultado é um número inteiro finito, o **mais próximo do valor na direção do zero**: nos
valores não negativos, o maior inteiro que não é maior; nos não positivos, o menor que não é menor.

```lean
theorem CeilBits.truncF_spec (x : Float) (hf : x.isFinite = true) :
  (CeilBits.truncF x).isFinite = true ∧
    ∃ z,
      CeilBits.value (CeilBits.truncF x) = ↑z ∧
        (0 ≤ CeilBits.value x → ↑z ≤ CeilBits.value x ∧ ∀ (w : Int), ↑w ≤ CeilBits.value x → w ≤ z) ∧
          (CeilBits.value x ≤ 0 → CeilBits.value x ≤ ↑z ∧ ∀ (w : Int), CeilBits.value x ≤ ↑w → z ≤ w)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Infinitos e `NaN` ficam como estão.**

```lean
theorem CeilBits.ceilF_nonfinite (x : Float) (h : x.isFinite = false) : CeilBits.ceilF x = x
  -- axiomas: propext, Classical.choice, Quot.sound

theorem CeilBits.floorF_nonfinite (x : Float) (h : x.isFinite = false) : CeilBits.floorF x = x
  -- axiomas: propext, Classical.choice, Quot.sound

theorem CeilBits.truncF_nonfinite (x : Float) (h : x.isFinite = false) : CeilBits.truncF x = x
  -- axiomas: propext, Classical.choice, Quot.sound
```

**O bit de sinal do resultado é o da entrada**, para todo valor. Assim `-0.0` dá `-0.0`, `0.0` dá `0.0` e `ceil(-0.5)` dá `-0.0`.

```lean
theorem CeilBits.ceilF_sign (x : Float) : (CeilBits.ceilF x).toBits >>> 63 = x.toBits >>> 63
  -- axiomas: propext, Classical.choice, Quot.sound

theorem CeilBits.floorF_sign (x : Float) : (CeilBits.floorF x).toBits >>> 63 = x.toBits >>> 63
  -- axiomas: propext, Classical.choice, Quot.sound

theorem CeilBits.truncF_sign (x : Float) : (CeilBits.truncF x).toBits >>> 63 = x.toBits >>> 63
  -- axiomas: propext, Classical.choice, Quot.sound
```


Nos inteiros de 8 e 16 bits e nos sem sinal, a conta que não cabe dá a volta:

```lean
theorem Expr.add_int8 {σ : Schema} (a b : Expr σ DType.int8) (r : Row σ) (x y : Int8)
  (ha : a.eval r = some x) (hb : b.eval r = some y) :
  (a + b).eval r = some (x + y) ∧ (x + y).toInt = (x.toInt + y.toInt).bmod (2 ^ 8)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Expr.sub_int8 {σ : Schema} (a b : Expr σ DType.int8) (r : Row σ) (x y : Int8)
  (ha : a.eval r = some x) (hb : b.eval r = some y) :
  (a - b).eval r = some (x - y) ∧ (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 8)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Expr.mul_int8 {σ : Schema} (a b : Expr σ DType.int8) (r : Row σ) (x y : Int8)
  (ha : a.eval r = some x) (hb : b.eval r = some y) :
  (a * b).eval r = some (x * y) ∧ (x * y).toInt = (x.toInt * y.toInt).bmod (2 ^ 8)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Expr.add_uint32 {σ : Schema} (a b : Expr σ DType.uint32) (r : Row σ) (x y : UInt32)
  (ha : a.eval r = some x) (hb : b.eval r = some y) :
  (a + b).eval r = some (x + y) ∧ (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 32
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Expr.mul_uint64 {σ : Schema} (a b : Expr σ DType.uint64) (r : Row σ) (x y : UInt64)
  (ha : a.eval r = some x) (hb : b.eval r = some y) :
  (a * b).eval r = some (x * y) ∧ (x * y).toNat = x.toNat * y.toNat % 2 ^ 64
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Comparações

```lean
def Expr.eq {σ : Schema} {t : DType} (a b : Expr σ t) : Expr σ DType.bool := .cmp "==" .eq (fun x y => some (x == y)) (fun _ _ => rfl) a b

def Expr.ne {σ : Schema} {t : DType} (a b : Expr σ t) : Expr σ DType.bool := .cmp "!=" .ne (fun x y => some (x != y)) (fun _ _ => rfl) a b

def Expr.lt {σ : Schema} {t : DType} [OrdT t] (a b : Expr σ t) : Expr σ DType.bool := .cmp "<" .lt (fun x y => some (OrdT.lt x y)) (fun x y => congrArg some (OrdT.lt_eq x y)) a b

def Expr.le {σ : Schema} {t : DType} [OrdT t] (a b : Expr σ t) : Expr σ DType.bool := .cmp "<=" .le (fun x y => some (OrdT.le x y)) (fun x y => congrArg some (OrdT.le_eq x y)) a b

def Expr.gt {σ : Schema} {t : DType} [OrdT t] (a b : Expr σ t) : Expr σ DType.bool := .cmp ">" .gt (fun x y => some (OrdT.lt y x)) (fun x y => congrArg some (OrdT.lt_eq y x)) a b

def Expr.ge {σ : Schema} {t : DType} [OrdT t] (a b : Expr σ t) : Expr σ DType.bool := .cmp ">=" .ge (fun x y => some (OrdT.le y x)) (fun x y => congrArg some (OrdT.le_eq y x)) a b
```

Pertinência a uma lista de valores (`is_in`).

```lean
def Expr.isIn {σ : Schema} {t : DType} (a : Expr σ t) (vs : List t.Val) : Expr σ DType.bool := .mapK "is_in" (fun x => some (vs.contains x)) ((isInK t vs).tagged (.isIn vs)) a

def Expr.isNan {σ : Schema} (a : Expr σ DType.float64) : Expr σ DType.bool := .mapK (t := .float64) (u := .bool) "is_nan" (fun x => some (Float.isNaN x)) isNanK a

def Expr.not {σ : Schema} (a : Expr σ DType.bool) : Expr σ DType.bool := .mapK "not" (fun b => some (!b)) .not a
```

`lo ≤ a ≤ hi`. `closed` diz que limites entram: `.both`, `.left`, `.right` ou `.none`.

```lean
def Expr.isBetween {σ : Schema} {t : DType} [OrdT t] (a lo hi : Expr σ t)
  (closed : ClosedInterval := ClosedInterval.both) : Expr σ DType.bool
```

**Especificação de `isBetween`** sem nulos, na ordem do tipo (`DType.ordLt`).

```lean
theorem Expr.eval_isBetween {σ : Schema} {t : DType} [OrdT t] (a lo hi : Expr σ t) (closed : ClosedInterval)
  (r : Row σ) {x l h : t.Val} (ea : a.eval r = some x) (el : lo.eval r = some l) (eh : hi.eval r = some h) :
  (a.isBetween lo hi closed).eval r =
    some
      (match closed with
      | ClosedInterval.both => !t.ordLt x l && !t.ordLt h x
      | ClosedInterval.left => !t.ordLt x l && t.ordLt x h
      | ClosedInterval.right => t.ordLt l x && !t.ordLt h x
      | ClosedInterval.none => t.ordLt l x && t.ordLt x h)
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Várias colunas

`pl.min_horizontal(a, b, …)`: o menor valor de cada linha. Nulos são ignorados; sem nenhum valor, nulo.

```lean
def DataFrame.minHorizontal {σ : Schema} {t : DType} : List (Expr σ t) → Expr σ t
```

**Especificação de `minHorizontal`**: os valores da linha, dois a dois, por `DType.minOf`, sem os nulos.

```lean
theorem DataFrame.eval_minHorizontal {σ : Schema} {t : DType} (es : List (Expr σ t)) (r : Row σ) :
  (DataFrame.minHorizontal es).eval r = List.foldl (pickOpt t.minOf) none (List.map (fun x => x.eval r) es)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**O resultado só é nulo onde todos os valores são.**

```lean
theorem DataFrame.eval_minHorizontal_eq_none {σ : Schema} {t : DType} (es : List (Expr σ t)) (r : Row σ) :
  (DataFrame.minHorizontal es).eval r = none ↔ ∀ (e : Expr σ t), e ∈ es → e.eval r = none
  -- axiomas: propext, Classical.choice, Quot.sound
```

`pl.max_horizontal(a, b, …)`: o maior valor de cada linha. Nulos são ignorados; sem nenhum valor, nulo.

```lean
def DataFrame.maxHorizontal {σ : Schema} {t : DType} : List (Expr σ t) → Expr σ t
```

**Especificação de `maxHorizontal`**, como `eval_minHorizontal`.

```lean
theorem DataFrame.eval_maxHorizontal {σ : Schema} {t : DType} (es : List (Expr σ t)) (r : Row σ) :
  (DataFrame.maxHorizontal es).eval r = List.foldl (pickOpt t.maxOf) none (List.map (fun x => x.eval r) es)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**O resultado só é nulo onde todos os valores são.**

```lean
theorem DataFrame.eval_maxHorizontal_eq_none {σ : Schema} {t : DType} (es : List (Expr σ t)) (r : Row σ) :
  (DataFrame.maxHorizontal es).eval r = none ↔ ∀ (e : Expr σ t), e ∈ es → e.eval r = none
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Texto

O espaço de nomes `.str` de uma expressão de texto.

```lean
structure StrExpr (σ : Schema) where
  e : Expr σ .utf8
```

`pl.col(x).str`.

```lean
def Expr.str {σ : Schema} (e : Expr σ DType.utf8) : StrExpr σ := ⟨e⟩
```

`.str.len_chars()`: número de caracteres (code points), não de bytes.

```lean
def StrExpr.lenChars {σ : Schema} (s : StrExpr σ) : Expr σ DType.int64
```

**Especificação de `lenChars`**.

```lean
theorem StrExpr.eval_lenChars {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.lenChars.eval r = Option.map (fun x => Int64.ofNat x.toList.length) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.contains(pat, literal=True)`: `pat` aparece no texto. É sempre literal: não há
expressões regulares.

```lean
def StrExpr.contains {σ : Schema} (s : StrExpr σ) (pat : String) : Expr σ DType.bool
```

**Especificação de `contains`**: os caracteres de `pat` são um trecho contíguo do texto.

```lean
theorem StrExpr.eval_contains {σ : Schema} (s : StrExpr σ) (pat : String) (r : Row σ) :
  (s.contains pat).eval r = Option.map (fun x => decide (pat.toList <:+: x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.ends_with(p)`: o texto termina com `p`.

```lean
def StrExpr.endsWith {σ : Schema} (s : StrExpr σ) (p : String) : Expr σ DType.bool
```

**Especificação de `endsWith`**: os caracteres de `p` são o fim do texto.

```lean
theorem StrExpr.eval_endsWith {σ : Schema} (s : StrExpr σ) (p : String) (r : Row σ) :
  (s.endsWith p).eval r = Option.map (fun x => decide (p.toList <:+ x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.starts_with(p)`: o texto começa com `p`.

```lean
def StrExpr.startsWith {σ : Schema} (s : StrExpr σ) (p : String) : Expr σ DType.bool
```

**Especificação de `startsWith`**: os caracteres de `p` são o começo do texto.

```lean
theorem StrExpr.eval_startsWith {σ : Schema} (s : StrExpr σ) (p : String) (r : Row σ) :
  (s.startsWith p).eval r = Option.map (fun x => decide (p.toList <+: x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.slice(offset, length)`: um trecho, contado em caracteres. `offset` negativo conta do fim.
Como no polars, o que cai antes do início some, mas conta em `length`: `"abc"` com `(-10, 8)` dá
`"a"`.

```lean
def StrExpr.slice {σ : Schema} (s : StrExpr σ) (offset : Int) (length : Option Nat := none) :
  Expr σ DType.utf8
```

**Especificação de `slice`**: os caracteres são os de `sliceList`.

```lean
theorem StrExpr.eval_slice {σ : Schema} (s : StrExpr σ) (offset : Int) (length : Option Nat) (r : Row σ) :
  (s.slice offset length).eval r =
    Option.map (fun x => String.ofList (StrExpr.sliceList offset length x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.to_lowercase()`: minúsculas do Unicode, caractere a caractere (`lowerChar`). O número de
caracteres não muda. Difere do polars em dois casos: `Σ` no fim da palavra vira `σ` (lá, `ς`) e
`İ` vira `i` (lá, `i` e um ponto combinante).

```lean
def StrExpr.toLowercase {σ : Schema} (s : StrExpr σ) : Expr σ DType.utf8
```

**Especificação de `toLowercase`**: cada caractere vira a sua minúscula simples.

```lean
theorem StrExpr.eval_toLowercase {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.toLowercase.eval r = Option.map (fun x => String.ofList (List.map lowerSpec x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.to_uppercase()`: maiúsculas do Unicode, caractere a caractere (`upperChars`). Um caractere pode virar dois ou três:
`ß` vira `SS`.

```lean
def StrExpr.toUppercase {σ : Schema} (s : StrExpr σ) : Expr σ DType.utf8
```

**Especificação de `toUppercase`**: cada caractere vira a sua maiúscula completa.

```lean
theorem StrExpr.eval_toUppercase {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.toUppercase.eval r = Option.map (fun x => String.ofList (List.flatMap upperSpec x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.len_bytes()`: número de bytes em UTF-8.

```lean
def StrExpr.lenBytes {σ : Schema} (s : StrExpr σ) : Expr σ DType.int64
```

**Especificação de `lenBytes`**.

```lean
theorem StrExpr.eval_lenBytes {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.lenBytes.eval r = Option.map (fun x => Int64.ofNat x.utf8ByteSize) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.replace(pattern, value, literal=True, n=n)`: troca as `n` primeiras ocorrências de `pat` por `value`; com `n < 0`,
todas. O padrão e o valor são sempre literais.

```lean
def StrExpr.replace {σ : Schema} (s : StrExpr σ) (pat value : String) (n : Int := 1) : Expr σ DType.utf8
```

**Especificação de `replace`**.

```lean
theorem StrExpr.eval_replace {σ : Schema} (s : StrExpr σ) (pat value : String) (n : Int) (r : Row σ) :
  (s.replace pat value n).eval r =
    Option.map
      (fun x =>
        String.ofList (replaceList pat.toList value.toList (if n < 0 then none else some n.toNat) x.toList))
      (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.replace_all(pattern, value, literal=True)`: troca todas as ocorrências.

```lean
def StrExpr.replaceAll {σ : Schema} (s : StrExpr σ) (pat value : String) : Expr σ DType.utf8
```

**Especificação de `replaceAll`**.

```lean
theorem StrExpr.eval_replaceAll {σ : Schema} (s : StrExpr σ) (pat value : String) (r : Row σ) :
  (s.replaceAll pat value).eval r =
    Option.map (fun x => String.ofList (replaceList pat.toList value.toList none x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Quantos caracteres do começo os dois textos têm em comum.

```lean
def StrExpr.commonPrefixLen {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.int64
```

**Especificação de `commonPrefixLen`**.

```lean
theorem StrExpr.eval_commonPrefixLen {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.commonPrefixLen other).eval r =
    Expr.lift2 (fun x y => some (Int64.ofNat (Text.prefixLen x.toList y.toList))) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`cosine ≥ p / q`, sem arredondamento: a conta é toda em inteiros.

```lean
def StrExpr.cosineAtLeast {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (p q : Nat) :
  Expr σ DType.bool
```

**Especificação de `cosineAtLeast`**.

```lean
theorem StrExpr.eval_cosineAtLeast {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (p q : Nat)
  (r : Row σ) :
  (s.cosineAtLeast other p q).eval r =
    Expr.lift2 (fun x y => Text.cosGe p q x.toList y.toList) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

O comprimento da maior subsequência comum: caracteres que estão nos dois textos na mesma ordem, seguidos ou não.

```lean
def StrExpr.lcsLen {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.int64
```

**Especificação de `lcsLen`**: é a definição recursiva `Text.lcs`.

```lean
theorem StrExpr.eval_lcsLen {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.lcsLen other).eval r =
    Expr.lift2 (fun x y => some (Int64.ofNat (Text.lcs x.toList y.toList))) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Jaccard dos trigramas distintos, de 0 a 1: os que estão nos dois textos, divididos pelos que estão em algum.

```lean
def StrExpr.jaccard {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.float64
```

**Especificação de `jaccard`**.

```lean
theorem StrExpr.eval_jaccard {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.jaccard other).eval r =
    Expr.lift2 (fun x y => Text.jaccValue x.toList y.toList) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Cosseno entre as contagens de trigramas, de 0 a 1. Para comparar com um limite, use `cosineAtLeast`.

```lean
def StrExpr.cosine {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.float64
```

**Especificação de `cosine`**: `dot a b / √(dot a a · dot b b)`, em `Float`.

```lean
theorem StrExpr.eval_cosine {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.cosine other).eval r =
    Expr.lift2 (fun x y => Text.cosValue x.toList y.toList) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Distância de Levenshtein: o menor número de caracteres a inserir, tirar ou trocar para um texto virar o outro.

```lean
def StrExpr.levenshtein {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.int64
```

**Especificação de `levenshtein`**: é a definição recursiva `Text.lev`, sobre os caracteres.

```lean
theorem StrExpr.eval_levenshtein {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.levenshtein other).eval r =
    Expr.lift2 (fun x y => some (Int64.ofNat (Text.lev x.toList y.toList))) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`jaccard ≥ p / q`, sem arredondamento.

```lean
def StrExpr.jaccardAtLeast {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (p q : Nat) :
  Expr σ DType.bool
```

**Especificação de `jaccardAtLeast`**.

```lean
theorem StrExpr.eval_jaccardAtLeast {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (p q : Nat)
  (r : Row σ) :
  (s.jaccardAtLeast other p q).eval r =
    Expr.lift2 (fun x y => Text.jaccGe p q x.toList y.toList) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Similaridade de Jaro-Winkler, de 0 a 1: caracteres em comum em posições próximas, com um bônus para o mesmo começo.
Boa para nomes de pessoas.

```lean
def StrExpr.jaroWinkler {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.float64
```

**Especificação de `jaroWinkler`**: a definição sobre listas, com os códigos dos caracteres.

```lean
theorem StrExpr.eval_jaroWinkler {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.jaroWinkler other).eval r =
    Expr.lift2
      (fun x y => some (Text.jaroWinklerList (List.map Char.toNat x.toList) (List.map Char.toNat y.toList)))
      (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Distância de Hamming: em quantas posições os caracteres são diferentes. Nulo se os comprimentos diferem.

```lean
def StrExpr.hamming {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) : Expr σ DType.int64
```

**Especificação de `hamming`**.

```lean
theorem StrExpr.eval_hamming {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (r : Row σ) :
  (s.hamming other).eval r =
    Expr.lift2 (fun x y => Option.map Int64.ofNat (Text.hammingList x.toList y.toList)) (s.e.eval r)
      (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`levenshtein ≤ k`, mais rápido do que calcular a distância e comparar: para assim que o limite passa.

```lean
def StrExpr.levenshteinAtMost {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (k : Nat) :
  Expr σ DType.bool
```

**Especificação de `levenshteinAtMost`**: a distância é no máximo `k`.

```lean
theorem StrExpr.eval_levenshteinAtMost {σ : Schema} (s : StrExpr σ) (other : Expr σ DType.utf8) (k : Nat)
  (r : Row σ) :
  (s.levenshteinAtMost other k).eval r =
    Expr.lift2 (fun x y => some (decide (Text.lev x.toList y.toList ≤ k))) (s.e.eval r) (other.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.strip_chars_start(chars)`: só do começo.

```lean
def StrExpr.stripCharsStart {σ : Schema} (s : StrExpr σ) (chars : Option String := none) :
  Expr σ DType.utf8

theorem StrExpr.eval_stripCharsStart {σ : Schema} (s : StrExpr σ) (chars : Option String) (r : Row σ) :
  (s.stripCharsStart chars).eval r =
    Option.map (fun x => String.ofList (StrExpr.stripList (StrExpr.charsOf chars) true false x.toList))
      (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.strip_prefix(p)`: tira `p` do começo, uma vez, se o texto começa com ele.

```lean
def StrExpr.stripPrefix {σ : Schema} (s : StrExpr σ) (p : String) : Expr σ DType.utf8

theorem StrExpr.eval_stripPrefix {σ : Schema} (s : StrExpr σ) (p : String) (r : Row σ) :
  (s.stripPrefix p).eval r =
    Option.map (fun x => String.ofList (StrExpr.stripPrefixList p.toList x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.strip_suffix(p)`: tira `p` do fim, uma vez, se o texto termina com ele.

```lean
def StrExpr.stripSuffix {σ : Schema} (s : StrExpr σ) (p : String) : Expr σ DType.utf8

theorem StrExpr.eval_stripSuffix {σ : Schema} (s : StrExpr σ) (p : String) (r : Row σ) :
  (s.stripSuffix p).eval r =
    Option.map (fun x => String.ofList (StrExpr.stripSuffixList p.toList x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.strip_chars_end(chars)`: só do fim.

```lean
def StrExpr.stripCharsEnd {σ : Schema} (s : StrExpr σ) (chars : Option String := none) :
  Expr σ DType.utf8

theorem StrExpr.eval_stripCharsEnd {σ : Schema} (s : StrExpr σ) (chars : Option String) (r : Row σ) :
  (s.stripCharsEnd chars).eval r =
    Option.map (fun x => String.ofList (StrExpr.stripList (StrExpr.charsOf chars) false true x.toList))
      (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.strip_chars(chars)`: tira do começo e do fim os caracteres de `chars`, em qualquer ordem. Sem
`chars`, tira os espaços em branco do Unicode. `(col "s").str.stripChars "xy"`.

```lean
def StrExpr.stripChars {σ : Schema} (s : StrExpr σ) (chars : Option String := none) : Expr σ DType.utf8
```

**Especificação de `stripChars`**.

```lean
theorem StrExpr.eval_stripChars {σ : Schema} (s : StrExpr σ) (chars : Option String) (r : Row σ) :
  (s.stripChars chars).eval r =
    Option.map (fun x => String.ofList (StrExpr.stripList (StrExpr.charsOf chars) true true x.toList))
      (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Expressão de um recorte.

```lean
def StrExpr.cut {σ : Schema} (s : StrExpr σ) (nome : String) (f : List Char → List Char) (C : Cut f) :
  Expr σ DType.utf8

theorem StrExpr.eval_cut {σ : Schema} (s : StrExpr σ) (nome : String) (f : List Char → List Char) (C : Cut f)
  (r : Row σ) : (s.cut nome f C).eval r = Option.map (fun x => String.ofList (f x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.head(n)`: os `n` primeiros caracteres; com `n < 0`, todos menos os `-n` últimos.

```lean
def StrExpr.head {σ : Schema} (s : StrExpr σ) (n : Int) : Expr σ DType.utf8

theorem StrExpr.eval_head {σ : Schema} (s : StrExpr σ) (n : Int) (r : Row σ) :
  (s.head n).eval r = Option.map (fun x => String.ofList (StrExpr.headList n x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.str.tail(n)`: os `n` últimos caracteres; com `n < 0`, todos menos os `-n` primeiros.

```lean
def StrExpr.tail {σ : Schema} (s : StrExpr σ) (n : Int) : Expr σ DType.utf8

theorem StrExpr.eval_tail {σ : Schema} (s : StrExpr σ) (n : Int) (r : Row σ) :
  (s.tail n).eval r = Option.map (fun x => String.ofList (StrExpr.tailList n x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Tira os acentos: `é`, num code point só ou com o acento separado, vira `e`. `ø`, `ł`, `ß` e `æ` ficam como estão.

```lean
def StrExpr.stripAccents {σ : Schema} (s : StrExpr σ) : Expr σ DType.utf8
```

**Especificação de `stripAccents`**.

```lean
theorem StrExpr.eval_stripAccents {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.stripAccents.eval r = Option.map (fun x => String.ofList (unaccentList x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Tira os acentos, passa para minúsculas e deixa os espaços simples, numa passada só.

```lean
def StrExpr.normalize {σ : Schema} (s : StrExpr σ) : Expr σ DType.utf8
```

**Especificação de `normalize`**: `stripAccents`, depois minúsculas (`lowerSpec`, como em `toLowercase`), depois `collapseSpaces`.

```lean
theorem StrExpr.eval_normalize {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.normalize.eval r =
    Option.map (fun x => String.ofList (collapseList (List.map lowerSpec (unaccentList x.toList))))
      (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Tira os espaços das pontas e troca cada sequência de espaços (tabulação e quebra de linha incluídas) por um só.

```lean
def StrExpr.collapseSpaces {σ : Schema} (s : StrExpr σ) : Expr σ DType.utf8
```

**Especificação de `collapseSpaces`**.

```lean
theorem StrExpr.eval_collapseSpaces {σ : Schema} (s : StrExpr σ) (r : Row σ) :
  s.collapseSpaces.eval r = Option.map (fun x => String.ofList (collapseList x.toList)) (s.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```


O que sai e o que fica ao tirar caracteres das pontas:

**O que `stripChars` tira**: o texto é um começo e um fim só com caracteres de `cs`, e no meio o resultado, que
não começa nem termina com caractere de `cs`.

```lean
theorem StrExpr.stripList_spec (cs l : List Char) :
  ∃ a b,
    l = a ++ StrExpr.stripList cs true true l ++ b ∧
      (∀ (c : Char), c ∈ a → c ∈ cs) ∧
        (∀ (c : Char), c ∈ b → c ∈ cs) ∧
          (∀ (c : Char), c ∈ (StrExpr.stripList cs true true l).head? → ¬c ∈ cs) ∧
            ∀ (c : Char), c ∈ (StrExpr.stripList cs true true l).getLast? → ¬c ∈ cs
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Data e hora: `timestamp`

O espaço de nomes `.dt` de uma expressão de data.

```lean
structure DtExpr (σ : Schema) where
  e : Expr σ .timestamp
```

`pl.col(x).dt`.

```lean
def Expr.dt {σ : Schema} {t : DType} {Ns : Schema → Type} [I : DtT t Ns] (e : Expr σ t) : Ns σ := I.ns e
```

`.dt.hour()`, 0 a 23.

```lean
def DtExpr.hour {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32
```

**Especificação de `hour`** (o que `Timestamp.hour` significa: `Timestamp.hour_spec`).

```lean
theorem DtExpr.eval_hour {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.hour.eval r = Option.map Timestamp.hour (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.truncate(every)`: começo do intervalo. `(col "t").dt.truncate (.mo 1)`.

```lean
def DtExpr.truncate {σ : Schema} (d : DtExpr σ) (every : Timestamp.Every) : Expr σ DType.timestamp
```

**Especificação de `truncate`** (veja `Timestamp.truncate_fixed`).

```lean
theorem DtExpr.eval_truncate {σ : Schema} (d : DtExpr σ) (every : Timestamp.Every) (r : Row σ) :
  (d.truncate every).eval r = (d.e.eval r).bind (Timestamp.truncate every)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.year()`.

```lean
def DtExpr.year {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_year {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.year.eval r = Option.map Timestamp.year (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.day()`, 1 a 31.

```lean
def DtExpr.day {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_day {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.day.eval r = Option.map Timestamp.day (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.month()`, 1 a 12.

```lean
def DtExpr.month {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_month {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.month.eval r = Option.map Timestamp.month (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.weekday()`: 1 é segunda, 7 é domingo.

```lean
def DtExpr.weekday {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32
```

**Especificação de `weekday`** (veja `Timestamp.weekday_spec`).

```lean
theorem DtExpr.eval_weekday {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.weekday.eval r = Option.map Timestamp.weekday (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.ordinal_day()`, 1 a 366.

```lean
def DtExpr.ordinalDay {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_ordinalDay {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.ordinalDay.eval r = Option.map Timestamp.ordinalDay (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.minute()`, 0 a 59.

```lean
def DtExpr.minute {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_minute {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.minute.eval r = Option.map Timestamp.minute (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.millisecond()`, desde o começo do segundo.

```lean
def DtExpr.millisecond {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_millisecond {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.millisecond.eval r = Option.map Timestamp.millisecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.nanosecond()`, desde o começo do segundo.

```lean
def DtExpr.nanosecond {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_nanosecond {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.nanosecond.eval r = Option.map Timestamp.nanosecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.second()`, 0 a 59.

```lean
def DtExpr.second {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_second {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.second.eval r = Option.map Timestamp.second (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.microsecond()`, desde o começo do segundo.

```lean
def DtExpr.microsecond {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_microsecond {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.microsecond.eval r = Option.map Timestamp.microsecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.quarter()`, 1 a 4.

```lean
def DtExpr.quarter {σ : Schema} (d : DtExpr σ) : Expr σ DType.int32

theorem DtExpr.eval_quarter {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.quarter.eval r = Option.map Timestamp.quarter (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.date()`: o dia do instante.

```lean
def DtExpr.date {σ : Schema} (d : DtExpr σ) : Expr σ DType.date

theorem DtExpr.eval_date {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.date.eval r = Option.map Timestamp.date (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.time()`: a hora do instante.

```lean
def DtExpr.time {σ : Schema} (d : DtExpr σ) : Expr σ DType.time

theorem DtExpr.eval_time {σ : Schema} (d : DtExpr σ) (r : Row σ) :
  d.time.eval r = Option.map Stamp.time (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```


O que o calendário promete:

**`datetime` é exato**: o instante é o dia mais a hora, sem estouro de `Int64`.

```lean
theorem Timestamp.toInt_datetime (y : Int) (m d h mi s us : Nat)
  (v : Timestamp.ValidDatetime y m d h mi s us) :
  (Timestamp.datetime y m d h mi s us v).micros.toInt =
    Timestamp.daysOf y m d * Timestamp.dayUs + ↑((h * 3600 + mi * 60 + s) * 1000000 + us)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`days` e `hour` decompõem o instante**: dia, hora e um resto menor que uma hora.

```lean
theorem Timestamp.hour_spec (t : Timestamp) :
  0 ≤ t.hour.toInt ∧
    t.hour.toInt ≤ 23 ∧
      ∃ resto,
        0 ≤ resto ∧
          resto < 3600000000 ∧ t.micros.toInt = t.days * Timestamp.dayUs + t.hour.toInt * 3600000000 + resto
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`weekday`**: de 1 a 7, e voltando `weekday - 1` dias chega-se a uma segunda-feira, isto é, a
um número inteiro de semanas de 1970-01-05 (o dia 4).

```lean
theorem Timestamp.weekday_spec (t : Timestamp) :
  1 ≤ t.weekday.toInt ∧ t.weekday.toInt ≤ 7 ∧ (t.days - (t.weekday.toInt - 1) - 4) % 7 = 0
  -- axiomas: propext, Classical.choice, Quot.sound
```

O mês vai de 1 a 12, e o dia existe nele.

```lean
theorem Timestamp.month_day_spec (t : Timestamp) :
  ∃ y m d,
    Timestamp.civil t.days = (y, m, d) ∧
      t.month.toInt = ↑m ∧ t.day.toInt = ↑d ∧ (1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d ∧ d ≤ Timestamp.daysInMonth y m
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Especificação de `truncate`** para durações fixas: o resultado é *o* começo de intervalo
(múltiplo de `len` a partir da origem) com `t' ≤ t < t' + len`.

```lean
theorem Timestamp.truncate_fixed {e : Timestamp.Every} {len origin : Int}
  (he : e.fixed? = some (len, origin)) (hl : 0 < len) {t t' : Timestamp}
  (h : Timestamp.truncate e t = some t') :
  t'.micros.toInt ≤ t.micros.toInt ∧
    t.micros.toInt < t'.micros.toInt + len ∧ (t'.micros.toInt - origin) % len = 0
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Timestamp.toInt_of_ofInt? {x : Int} {t : Timestamp} (h : Timestamp.ofInt? x = some t) :
  t.micros.toInt = x
  -- axiomas: propext, Classical.choice, Quot.sound
```


`truncate` por mês, trimestre e ano só tem a definição e testes: não há teorema que diga que o resultado é o começo do mês.

## Data: `date`

O espaço de nomes `.dt` de uma expressão `date`.

```lean
structure DateExpr (σ : Schema) where
  e : Expr σ .date
```

`.dt.weekday()`: 1 é segunda, 7 é domingo.

```lean
def DateExpr.weekday {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_weekday {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.weekday.eval r = Option.map Date.weekday (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.quarter()`, 1 a 4.

```lean
def DateExpr.quarter {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_quarter {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.quarter.eval r = Option.map Date.quarter (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.year()`.

```lean
def DateExpr.year {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_year {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.year.eval r = Option.map Date.year (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.day()`, 1 a 31.

```lean
def DateExpr.day {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_day {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.day.eval r = Option.map Date.day (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.ordinal_day()`, 1 a 366.

```lean
def DateExpr.ordinalDay {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_ordinalDay {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.ordinalDay.eval r = Option.map Date.ordinalDay (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.month()`, 1 a 12.

```lean
def DateExpr.month {σ : Schema} (d : DateExpr σ) : Expr σ DType.int32

theorem DateExpr.eval_month {σ : Schema} (d : DateExpr σ) (r : Row σ) :
  d.month.eval r = Option.map Date.month (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.truncate(every)`: começo do intervalo. `(col "d").dt.truncate (.mo 1)`.

```lean
def DateExpr.truncate {σ : Schema} (d : DateExpr σ) (every : Timestamp.Every) : Expr σ DType.date

theorem DateExpr.eval_truncate {σ : Schema} (d : DateExpr σ) (every : Timestamp.Every) (r : Row σ) :
  (d.truncate every).eval r = (d.e.eval r).bind (Date.truncate every)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.combine(time, time_unit)`: o dia com a hora, como instante do tipo `u`. `(col "d").dt.combine (col "t") .timestamp`. Nulo se algum lado é
nulo, ou se o instante não cabe em `u`.

```lean
def DateExpr.combine {σ : Schema} (d : DateExpr σ) (h : Expr σ DType.time) (u : DType) [Stamp u] :
  Expr σ u
```

**Especificação de `combine`** (veja `Stamp.combine_floor` e `Stamp.combine_exact`).

```lean
theorem DateExpr.eval_combine {σ : Schema} (d : DateExpr σ) (h : Expr σ DType.time) (u : DType) [Stamp u]
  (r : Row σ) :
  (d.combine h u).eval r =
    match d.e.eval r, h.eval r with
    | some x, some y => Stamp.combine u x y
    | x, x_1 => none
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`ymd` é exato**, sem estouro de `Int32`.

```lean
theorem Date.toInt_ymd (y : Int) (m d : Nat) (v : Timestamp.ValidDatetime y m d 0 0 0 0) :
  (Date.ymd y m d v).days.toInt = Timestamp.daysOf y m d
  -- axiomas: propext, Classical.choice, Quot.sound
```

O dia da meia-noite de `d` é `d`.

```lean
theorem Date.date_toTimestamp {d : Date} {t : Timestamp} (h : d.toTimestamp = some t) : t.date = d
  -- axiomas: propext, Classical.choice, Quot.sound
```

**As partes da data são as do instante**: o dia de `t` tem o ano, o mês, … de `t`.

```lean
theorem Timestamp.date_parts (t : Timestamp) :
  t.date.year = t.year ∧
    t.date.month = t.month ∧
      t.date.day = t.day ∧
        t.date.weekday = t.weekday ∧ t.date.quarter = t.quarter ∧ t.date.ordinalDay = t.ordinalDay
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Date.toInt_of_ofInt? {x : Int} {d : Date} (h : Date.ofInt? x = some d) : d.days.toInt = x
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Instantes em milissegundos e nanossegundos

O espaço de nomes `.dt` de uma expressão `timestampMs` ou `timestampNs`.

```lean
structure InstantExpr (t : DType) (σ : Schema) where
  e : Expr σ t
```

`.dt.month()`, 1 a 12.

```lean
def InstantExpr.month {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_month {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.month.eval r = Option.map (fun x => (InstantT.get x).month) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Uma parte do instante.

```lean
def InstantExpr.part {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (name : String)
  (p : Instant.Part) (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_part {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (name : String)
  (p : Instant.Part) (d : InstantExpr t σ) (r : Row σ) :
  (InstantExpr.part name p d).eval r = Option.map (fun x => p.of (InstantT.get x)) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.second()`, 0 a 59.

```lean
def InstantExpr.second {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_second {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.second.eval r = Option.map (fun x => (InstantT.get x).second) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.microsecond()`, desde o começo do segundo.

```lean
def InstantExpr.microsecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_microsecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.microsecond.eval r = Option.map (fun x => (InstantT.get x).microsecond) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.weekday()`: 1 é segunda, 7 é domingo.

```lean
def InstantExpr.weekday {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_weekday {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.weekday.eval r = Option.map (fun x => (InstantT.get x).weekday) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.quarter()`, 1 a 4.

```lean
def InstantExpr.quarter {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_quarter {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.quarter.eval r = Option.map (fun x => (InstantT.get x).quarter) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.date()`: o dia do instante.

```lean
def InstantExpr.date {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.date

theorem InstantExpr.eval_date {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) : d.date.eval r = (d.e.eval r).bind fun x => (InstantT.get x).date
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.truncate(every)`: começo do intervalo. `(col "t").dt.truncate (.mo 1)`.

```lean
def InstantExpr.truncate {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ)
  (every : Timestamp.Every) : Expr σ t
```

**Especificação de `truncate`** (veja `Instant.truncate_fixed`).

```lean
theorem InstantExpr.eval_truncate {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (every : Timestamp.Every) (r : Row σ) :
  (d.truncate every).eval r =
    (d.e.eval r).bind fun x => Option.map InstantT.put (Instant.truncate every (InstantT.get x))
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.hour()`, 0 a 23.

```lean
def InstantExpr.hour {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_hour {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) : d.hour.eval r = Option.map (fun x => (InstantT.get x).hour) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.year()`.

```lean
def InstantExpr.year {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_year {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) : d.year.eval r = Option.map (fun x => (InstantT.get x).year) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.day()`, 1 a 31.

```lean
def InstantExpr.day {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_day {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ)
  (r : Row σ) : d.day.eval r = Option.map (fun x => (InstantT.get x).day) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.ordinal_day()`, 1 a 366.

```lean
def InstantExpr.ordinalDay {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_ordinalDay {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.ordinalDay.eval r = Option.map (fun x => (InstantT.get x).ordinalDay) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.minute()`, 0 a 59.

```lean
def InstantExpr.minute {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u] (d : InstantExpr t σ) :
  Expr σ DType.int32

theorem InstantExpr.eval_minute {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.minute.eval r = Option.map (fun x => (InstantT.get x).minute) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.millisecond()`, desde o começo do segundo.

```lean
def InstantExpr.millisecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_millisecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.millisecond.eval r = Option.map (fun x => (InstantT.get x).millisecond) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.nanosecond()`, desde o começo do segundo.

```lean
def InstantExpr.nanosecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) : Expr σ DType.int32

theorem InstantExpr.eval_nanosecond {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]
  (d : InstantExpr t σ) (r : Row σ) :
  d.nanosecond.eval r = Option.map (fun x => (InstantT.get x).nanosecond) (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.time()`: a hora do instante.

```lean
def InstantExpr.time {σ : Schema} {t : DType} [T : TimeT t] (d : InstantExpr t σ) : Expr σ DType.time

theorem InstantExpr.eval_time {σ : Schema} {t : DType} [TimeT t] (d : InstantExpr t σ) (r : Row σ) :
  d.time.eval r = Option.map Stamp.time (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`datetime` é exato**, sem estouro.

```lean
theorem TimestampMs.toInt_datetime (y : Int) (m d h mi s ms : Nat)
  (v : Timestamp.ValidDatetime y m d h mi s 0 ∧ ms < 1000) :
  (TimestampMs.datetime y m d h mi s ms v).ticks.toInt =
    Timestamp.daysOf y m d * 86400000 + ↑((h * 3600 + mi * 60 + s) * 1000 + ms)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`datetime` é exato**, sem estouro.

```lean
theorem TimestampNs.toInt_datetime (y : Int) (m d h mi s ns : Nat)
  (v : Timestamp.ValidDatetime y m d h mi s 0 ∧ ns < 1000000000 ∧ 1678 ≤ y ∧ y ≤ 2261) :
  (TimestampNs.datetime y m d h mi s ns v).ticks.toInt =
    Timestamp.daysOf y m d * 86400000000000 + ↑((h * 3600 + mi * 60 + s) * 1000000000 + ns)
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Hora do dia: `time`

O espaço de nomes `.dt` de uma expressão `time`.

```lean
structure TimeExpr (σ : Schema) where
  e : Expr σ .time
```

`.dt.minute()`, 0 a 59.

```lean
def TimeExpr.minute {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_minute {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.minute.eval r = Option.map Time.minute (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.microsecond()`, desde o começo do segundo, 0 a 999999.

```lean
def TimeExpr.microsecond {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_microsecond {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.microsecond.eval r = Option.map Time.microsecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Uma parte da hora.

```lean
def TimeExpr.part {σ : Schema} (name : String) (p : Time.Part) (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_part {σ : Schema} (name : String) (p : Time.Part) (d : TimeExpr σ) (r : Row σ) :
  (TimeExpr.part name p d).eval r = Option.map p.of (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.hour()`, 0 a 23.

```lean
def TimeExpr.hour {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_hour {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.hour.eval r = Option.map Time.hour (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.second()`, 0 a 59.

```lean
def TimeExpr.second {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_second {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.second.eval r = Option.map Time.second (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.millisecond()`, desde o começo do segundo, 0 a 999.

```lean
def TimeExpr.millisecond {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_millisecond {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.millisecond.eval r = Option.map Time.millisecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.dt.nanosecond()`, desde o começo do segundo, 0 a 999999999.

```lean
def TimeExpr.nanosecond {σ : Schema} (d : TimeExpr σ) : Expr σ DType.int32

theorem TimeExpr.eval_nanosecond {σ : Schema} (d : TimeExpr σ) (r : Row σ) :
  d.nanosecond.eval r = Option.map Time.nanosecond (d.e.eval r)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`hms` é exato**, e é sempre uma hora do dia.

```lean
theorem Time.toInt_hms (h m s ns : Nat) (v : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000) :
  (Time.hms h m s ns v).nanos.toInt = ↑((h * 3600 + m * 60 + s) * 1000000000 + ns) ∧
    (Time.hms h m s ns v).InDay
  -- axiomas: propext, Classical.choice, Quot.sound
```

As partes de `hms h m s ns` são `h`, `m`, `s` e `ns`.

```lean
theorem Time.parts_hms (h m s ns : Nat) (v : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000) :
  (Time.hms h m s ns v).hour.toInt = ↑h ∧
    (Time.hms h m s ns v).minute.toInt = ↑m ∧
      (Time.hms h m s ns v).second.toInt = ↑s ∧ (Time.hms h m s ns v).nanosecond.toInt = ↑ns
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Um número é aceito se e só se é hora do dia**, e o valor não muda.

```lean
theorem Time.ofInt?_eq_some (x : Int64) (t : Time) : Time.ofInt? x = some t ↔ t.nanos = x ∧ t.InDay
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Diferença entre instantes

A diferença entre duas colunas de data.

```lean
structure DurationExpr (σ : Schema) where
  a : Expr σ .timestamp
  b : Expr σ .timestamp
```

O espaço de nomes `.dt` de uma diferença de datas.

```lean
structure DurationDtExpr (σ : Schema) where
  d : DurationExpr σ
```

A diferença entre duas colunas de instante da mesma unidade.

```lean
structure InstantDuration (t : DType) (σ : Schema) where
  a : Expr σ t
  b : Expr σ t
```

O espaço de nomes `.dt` de uma diferença.

```lean
structure InstantDurationDt (t : DType) (σ : Schema) where
  d : InstantDuration t σ
```

`(a - b).dt.total_days()`: dias inteiros, na direção do zero. Nulo se alguma das datas for nula.

```lean
def DurationDtExpr.totalDays {σ : Schema} (d : DurationDtExpr σ) : Expr σ DType.int64
```

**Especificação de `totalDays`**.

```lean
theorem DurationDtExpr.eval_totalDays {σ : Schema} (a b : Expr σ DType.timestamp) (r : Row σ) :
  (a - b).dt.totalDays.eval r =
    match a.eval r, b.eval r with
    | some x, some y => some (Timestamp.totalDays x y)
    | x, x_1 => none
  -- axiomas: propext, Classical.choice, Quot.sound
```

`(a - b).dt.total_days()`: dias inteiros, na direção do zero. Nulo se alguma das datas for nula.

```lean
def InstantDurationDt.totalDays {t : DType} {u : TimeUnit} [I : InstantT t u] {σ : Schema}
  (d : InstantDurationDt t σ) : Expr σ DType.int64
```

**Especificação de `totalDays`**.

```lean
theorem InstantDurationDt.eval_totalDays {t : DType} {u : TimeUnit} [I : InstantT t u] {σ : Schema}
  (a b : Expr σ t) (r : Row σ) :
  { a := a, b := b }.dt.totalDays.eval r =
    match a.eval r, b.eval r with
    | some x, some y => some ((InstantT.get x).totalDays (InstantT.get y))
    | x, x_1 => none
  -- axiomas: propext, Classical.choice, Quot.sound
```

`(a - b).dt`.

```lean
def DurationExpr.dt {σ : Schema} (d : DurationExpr σ) : DurationDtExpr σ := ⟨d⟩
```

`(a - b).dt`.

```lean
def InstantDuration.dt {t : DType} {σ : Schema} (d : InstantDuration t σ) : InstantDurationDt t σ := ⟨d⟩
```

**`totalDays` é a divisão dos microssegundos, sem estouro**, se a diferença cabe em `Int64` (292 mil anos).

```lean
theorem Timestamp.toInt_totalDays (a b : Timestamp)
  (h1 : -9223372036854775808 ≤ a.micros.toInt - b.micros.toInt)
  (h2 : a.micros.toInt - b.micros.toInt ≤ 9223372036854775807) :
  (a.totalDays b).toInt = (a.micros.toInt - b.micros.toInt).tdiv 86400000000
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Agregações

`f` recebe os valores do grupo, com a posição de cada um, e dá o resultado. Cada agregação é definida por um `f`, que é o contrato dela.

Agregação: reduz os valores de `e` num grupo.

```lean
structure AggExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  f : List (Option t.Val × Nat) → Option u.Val
  /-- Como obtê-la do kernel `groupAgg`, se der (`none`: calculada linha a linha). -/
  kern : Option (Kern f) := none
  /-- Como calculá-la direto de uma coluna inteira, se não for do kernel. -/
  direct : Option (Direct f) := none
  /-- Como calculá-la por grupo, se não for do kernel (`none`: pela lista de valores do grupo). -/
  group : Option (PerGroup f) := none
```

Denotação sobre um grupo de linhas (cada uma com sua posição no frame).

```lean
def AggExpr.eval {σ : Schema} {u : DType} (a : AggExpr σ u) (rows : List (Row σ × Nat)) : Option u.Val :=
  a.f (rows.map fun r => (a.e.eval r.1, r.2))
```

Soma dos valores não nulos. Inteiros de 8 e 16 bits somam em `int64`; os de 32 e 64 mantêm o tipo e dão a volta.

```lean
def Expr.sum {σ : Schema} {t u : DType} [S : SumAgg t u] (e : Expr σ t) : AggExpr σ u := S.agg e

def Expr.mean {σ : Schema} {t u : DType} [S : SumT t u] [NumT u] (e : Expr σ t) : AggExpr σ DType.float64 :=
  { name := "mean", e := S.wide e, f := meanPos u, , ,
     }
  -- de fora, provas e versões rápidas: kern, direct, group

def Expr.std {σ : Schema} {t u : DType} [S : SumT t u] [NumT u] (e : Expr σ t) : AggExpr σ DType.float64 :=
  { name := "std", e := S.wide e, f := fun vs => stdPos u (vs.map (·.1)), ,
     }
  -- de fora, provas e versões rápidas: direct, group
```

Quantil `q`, entre 0 e 1 (fora disso dá nulo; no polars é erro). Como lá, `NaN` é o maior valor.

```lean
def Expr.quantile {σ : Schema} {t u : DType} [S : SumT t u] [NumT u] (e : Expr σ t) (q : Float)
  (interpolation : QuantileMethod := QuantileMethod.nearest) : AggExpr σ DType.float64 :=
  { name := "quantile", e := S.wide e, f := fun vs => quantPos q interpolation u (vs.map (·.1)),  }
  -- de fora, provas e versões rápidas: group
```

Mediana: com um número par de valores, a média dos dois do meio.

```lean
def Expr.median {σ : Schema} {t u : DType} [SumT t u] [NumT u] (e : Expr σ t) : AggExpr σ DType.float64 := { e.quantile 0.5 .linear with name := "median" }

def Expr.min {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) : AggExpr σ t :=
  { name := "min", e, f := fun vs => minVals (vs.map (·.1)), ,
     }
  -- de fora, provas e versões rápidas: kern, group

def Expr.max {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) : AggExpr σ t :=
  { name := "max", e, f := fun vs => maxVals (vs.map (·.1)), ,
     }
  -- de fora, provas e versões rápidas: kern, group
```

Número de valores não nulos.

```lean
def Expr.count {σ : Schema} {t : DType} (e : Expr σ t) : AggExpr σ DType.int64 :=
  { name := "count", e, f := fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length),  }
  -- de fora, provas e versões rápidas: kern

def Expr.nullCount {σ : Schema} {t : DType} (e : Expr σ t) : AggExpr σ DType.int64 :=
  { name := "null_count", e, f := fun vs => some (Int64.ofNat ((vs.map (·.1)).filter Option.isNone).length),
     }
  -- de fora, provas e versões rápidas: kern
```

Número de valores distintos (nulo conta como um valor, como no polars).

```lean
def Expr.nUnique {σ : Schema} {t : DType} (e : Expr σ t) : AggExpr σ DType.int64 :=
  { name := "n_unique", e, f := fun vs => some (Int64.ofNat (distinct (vs.map (·.1))).length),  }
  -- de fora, provas e versões rápidas: group

def Expr.first {σ : Schema} {t : DType} (e : Expr σ t) : AggExpr σ t := { name := "first", e, f := fun vs => vs.head?.bind (·.1),  }
  -- de fora, provas e versões rápidas: group

def Expr.last {σ : Schema} {t : DType} (e : Expr σ t) : AggExpr σ t := { name := "last", e, f := fun vs => vs.getLast?.bind (·.1),  }
  -- de fora, provas e versões rápidas: group
```

Número de linhas do grupo (`pl.len()`).

```lean
def len {σ : Schema} : AggExpr σ DType.int64 :=
  { name := "len", e := Expr.lit (t := .bool) none, f := fun vs => some (Int64.ofNat vs.length),  }
  -- de fora, provas e versões rápidas: kern
```


Somas de inteiros pequenos, em `int64`, são exatas; as de `uint32` e `uint64` dão a volta:

**`sum` de `int8` é exata**: a soma dos valores não nulos do grupo, em `int64`.

```lean
theorem sum_int8 {σ : Schema} (e : Expr σ DType.int8) (rows : List (Row σ × Nat))
  (h : rows.length ≤ 2 ^ 46) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toInt = (List.map (fun x => x.toInt) (nonNull (List.map (fun r => e.eval r.fst) rows))).sum
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` de `int16` é exata**: a soma dos valores não nulos do grupo, em `int64`.

```lean
theorem sum_int16 {σ : Schema} (e : Expr σ DType.int16) (rows : List (Row σ × Nat))
  (h : rows.length ≤ 2 ^ 46) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toInt = (List.map (fun x => x.toInt) (nonNull (List.map (fun r => e.eval r.fst) rows))).sum
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` de `uint8` é exata**: a soma dos valores não nulos do grupo, em `int64`.

```lean
theorem sum_uint8 {σ : Schema} (e : Expr σ DType.uint8) (rows : List (Row σ × Nat))
  (h : rows.length ≤ 2 ^ 46) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toInt = (List.map (fun x => ↑x.toNat) (nonNull (List.map (fun r => e.eval r.fst) rows))).sum
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` de `uint16` é exata**: a soma dos valores não nulos do grupo, em `int64`.

```lean
theorem sum_uint16 {σ : Schema} (e : Expr σ DType.uint16) (rows : List (Row σ × Nat))
  (h : rows.length ≤ 2 ^ 46) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toInt = (List.map (fun x => ↑x.toNat) (nonNull (List.map (fun r => e.eval r.fst) rows))).sum
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` de `uint32`**: a soma dos valores não nulos do grupo, módulo 2^32.

```lean
theorem Expr.sum_uint32 {σ : Schema} (e : Expr σ DType.uint32) (rows : List (Row σ × Nat)) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toNat = (List.map UInt32.toNat (nonNull (List.map (fun r => e.eval r.fst) rows))).sum % 2 ^ 32
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` de `uint64`**: a soma dos valores não nulos do grupo, módulo 2^64.

```lean
theorem Expr.sum_uint64 {σ : Schema} (e : Expr σ DType.uint64) (rows : List (Row σ × Nat)) :
  ∃ s,
    e.sum.eval rows = some s ∧
      s.toNat = (List.map UInt64.toNat (nonNull (List.map (fun r => e.eval r.fst) rows))).sum % 2 ^ 64
  -- axiomas: propext, Classical.choice, Quot.sound
```


A soma de `float64` segue a ordem fixa de `blockSumF`, para dar sempre o mesmo resultado, seja qual for o número de threads.

## Janelas

Janela sobre os valores de `e`. Como em `AggExpr`, cada valor vem com sua linha de origem
(só a soma de `float64` usa). Construa com `shift`, `cumSum`, … e particione com `over`.

```lean
structure WinExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  /-- Transforma a coluna de uma partição; o resultado tem o mesmo tamanho. -/
  f : List (Option t.Val × Nat) → List (Option u.Val)
  {ks : List String}
  {κ : Schema}
  /-- Colunas que definem a partição (nenhuma: o frame todo). -/
  P : Project σ ks κ
  /-- Como calculá-la sem montar listas (`none`: `WinKern.lists`, uma lista por partição). -/
  kern : Option (WinKern f) := none
```

Linhas da partição de `r`, na ordem do frame.

```lean
def WinExpr.partOf {σ : Schema} {u : DType} (w : WinExpr σ u) (rows : List (Row σ × Nat)) (r : Row σ) :
  List (Row σ × Nat) :=
  rows.filter (fun x => w.P.row x.1 == w.P.row r)
```

**Denotação**: valor da janela na linha `r`, que está na posição `i` de `rows` (as linhas
do frame, numeradas).

```lean
def WinExpr.evalAt {σ : Schema} {u : DType} (w : WinExpr σ u) (rows : List (Row σ × Nat)) (r : Row σ)
  (i : Nat) : Option u.Val :=
  ((w.f ((w.partOf rows r).map fun x => (w.e.eval x.1, x.2)))[(w.partOf (rows.take i) r).length]?).join
```

`.over(ks)`: aplica a janela dentro de cada grupo de linhas com as mesmas chaves. Substitui
uma partição anterior.

```lean
def WinExpr.over {σ : Schema} {u : DType} (w : WinExpr σ u) (ks : List String) {κ : Schema}
  [P : Project σ ks κ] : WinExpr σ u :=
  { name := w.name, e := w.e, f := w.f, P,  }
  -- de fora, provas e versões rápidas: kern
```

`agg.over(ks)`: o agregado do grupo, repetido em cada linha (`pl.col(x).sum().over(ks)`).
`.over []` agrega o frame todo.

```lean
def AggExpr.over {σ : Schema} {u : DType} (a : AggExpr σ u) (ks : List String) {κ : Schema}
  [P : Project σ ks κ] : WinExpr σ u
```

**Agregação com `over`**: cada linha recebe exatamente o agregado que o `group_by` calcula
para o seu grupo (`AggExpr.eval`, inclusive a soma de `float64` em blocos).

```lean
theorem AggExpr.evalAt_over {σ : Schema} {u : DType} (a : AggExpr σ u) (ks : List String) {κ : Schema}
  [P : Project σ ks κ] (rows : List (Row σ × Nat)) (i : Nat) (hi : i < rows.length) :
  (a.over ks).evalAt rows rows[i].fst i =
    a.eval (List.filter (fun x => Project.row ks x.fst == Project.row ks rows[i].fst) rows)
  -- axiomas: propext, Classical.choice, Quot.sound
```

A coluna da janela: pelo kernel, se der, ou pelas listas.

```lean
def WinExpr.evalColT {σ : Schema} {u : DType} (w : WinExpr σ u) (df : DataFrame σ) (T : Nat) :
  Column u df.nrows

theorem WinExpr.get_evalColT {σ : Schema} {u : DType} (w : WinExpr σ u) (df : DataFrame σ) (T : Nat)
  (i : Fin df.nrows) : (w.evalColT df T).get i = w.evalAt df.rowsIdx (df.row i) ↑i
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.shift(n)`: a linha `i` recebe o valor da linha `i - n` (`n` negativo olha para a frente);
fora do frame (ou da partição), nulo.

```lean
def Expr.shift {σ : Schema} {t : DType} (e : Expr σ t) (n : Int := 1) : WinExpr σ t :=
  { name := s!"shift[{n}]", e, f := fun vs => shiftList n (vs.map (·.1)), P := .nil,  }
  -- de fora, provas e versões rápidas: kern
```

`.diff(n)`: cada valor menos o que está `n` linhas antes; nulo se faltar um dos dois. Inteiros dão a volta no tipo.

```lean
def Expr.diff {σ : Schema} {t : DType} [NumT t] (e : Expr σ t) (n : Int := 1) : WinExpr σ t :=
  { name := s!"diff[{n}]", e, f := fun vs => diffList (fun x y => some (NumT.sub x y)) n (vs.map (·.1)), P := .nil,  }
  -- de fora, provas e versões rápidas: kern
```

`.pct_change(n)`: `(x - y) / y`, com `y` o valor de `n` linhas antes. Sempre `float64`.

```lean
def Expr.pctChange {σ : Schema} {t : DType} [CastT t DType.float64] (e : Expr σ t) (n : Int := 1) :
  WinExpr σ DType.float64 :=
  { name := s!"pct_change[{n}]", e := e.cast .float64,
    f := fun vs => diffList (α := Float) (β := Float) (fun x y => some ((x - y) / y)) n (vs.map (·.1)), P := .nil,
     }
  -- de fora, provas e versões rápidas: kern
```

`.cum_sum()`: soma acumulada, sequencial. Inteiros de 8 e 16 bits somam em `int64`; os outros dão a volta no tipo, como no polars.

```lean
def Expr.cumSum {σ : Schema} {t u : DType} [S : SumT t u] [NumT u] [C : CumT u] (e : Expr σ t) :
  WinExpr σ u :=
  { name := "cum_sum", e := S.wide e, f := fun vs => (cumGo NumT.add NumT.zero (vs.map (·.1)) #[]).toList, P := .nil,  }
  -- de fora, provas e versões rápidas: kern
```

`.cum_min(reverse)`.

```lean
def Expr.cumMin {σ : Schema} {t : DType} [OrdT t] [C : CumPickT t] (e : Expr σ t)
  (reverse : Bool := false) : WinExpr σ t :=
  e.scanWin "cum_min" (pickList OrdT.minBetter true) (fun _ => length_scanList ..) C.minK reverse
```

`.cum_max(reverse)`: o maior valor até a linha; nulo onde a entrada é nula. `NaN` só aparece enquanto não há outro valor.

```lean
def Expr.cumMax {σ : Schema} {t : DType} [OrdT t] [C : CumPickT t] (e : Expr σ t)
  (reverse : Bool := false) : WinExpr σ t :=
  e.scanWin "cum_max" (pickList OrdT.maxBetter true) (fun _ => length_scanList ..) C.maxK reverse
```

`.cum_count(reverse)`: quantos valores não nulos até a linha.

```lean
def Expr.cumCount {σ : Schema} {t : DType} (e : Expr σ t) (reverse : Bool := false) :
  WinExpr σ DType.int64 :=
  e.scanWin "cum_count" countList (fun _ => length_scanList ..) .countK reverse
```

`.forward_fill()`: cada nulo recebe o último valor não nulo antes dele.

```lean
def Expr.forwardFill {σ : Schema} {t : DType} (e : Expr σ t) : WinExpr σ t :=
  e.scanWin "forward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _ true) false
```

`.backward_fill()`: cada nulo recebe o próximo valor não nulo.

```lean
def Expr.backwardFill {σ : Schema} {t : DType} (e : Expr σ t) : WinExpr σ t :=
  e.scanWin "backward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _ true) true
```

`.rolling_sum(window_size, min_samples)`: soma dos valores não nulos das últimas `windowSize` linhas, contando a própria; nula se
forem menos que `minSamples`. Inteiros de 8 e 16 bits somam em `int64`; os outros dão a volta no tipo.

```lean
def Expr.rollingSum {σ : Schema} {t u : DType} [S : SumT t u] [NumT u] [R : RollSumT u] (e : Expr σ t)
  (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ u :=
  { name := s!"rolling_sum[{windowSize}, {minSamples}]", e := S.wide e, f := fun vs => rollList rollSum windowSize minSamples (vs.map (·.1)), P := .nil,
     }
  -- de fora, provas e versões rápidas: kern
```

`.rolling_mean(window_size, min_samples)`. Sempre `float64`.

```lean
def Expr.rollingMean {σ : Schema} {t : DType} [CastT t DType.float64] (e : Expr σ t) (windowSize : Nat)
  (minSamples : Nat := windowSize) : WinExpr σ DType.float64 :=
  { name := s!"rolling_mean[{windowSize}, {minSamples}]", e := e.cast .float64,
    f := fun vs => rollList (α := Float) (β := Float) rollMean windowSize minSamples (vs.map (·.1)), P := .nil,
     }
  -- de fora, provas e versões rápidas: kern
```

`.rolling_min(window_size, min_samples)`. Com `NaN` na janela, `NaN`.

```lean
def Expr.rollingMin {σ : Schema} {t : DType} [OrdT t] [R : RollBestT t] (e : Expr σ t) (windowSize : Nat)
  (minSamples : Nat := windowSize) : WinExpr σ t :=
  { name := s!"rolling_min[{windowSize}, {minSamples}]", e, f := fun vs => rollList (rollBest OrdT.rollMin) windowSize minSamples (vs.map (·.1)), P := .nil,
     }
  -- de fora, provas e versões rápidas: kern
```

`.rolling_max(window_size, min_samples)`. Com `NaN` na janela, `NaN`.

```lean
def Expr.rollingMax {σ : Schema} {t : DType} [OrdT t] [R : RollBestT t] (e : Expr σ t) (windowSize : Nat)
  (minSamples : Nat := windowSize) : WinExpr σ t :=
  { name := s!"rolling_max[{windowSize}, {minSamples}]", e, f := fun vs => rollList (rollBest OrdT.rollMax) windowSize minSamples (vs.map (·.1)), P := .nil,
     }
  -- de fora, provas e versões rápidas: kern
```

`.rank(method, descending=…)`: o posto de cada valor, de 1 em diante; nulo fica nulo.
`descending := true` dá o posto 1 ao maior. Para a média dos empates (o padrão do polars), use
`rankAverage`.

```lean
def Expr.rank {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (method : RankMethod)
  (descending : Bool := false) : WinExpr σ DType.int64
```

**Especificação de `rank`**: cada valor não nulo recebe o posto por contagem (`rankSpec`) dentro
da sua partição.

```lean
theorem Expr.rank_f {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (m : RankMethod) (d : Bool)
  (vs : List (Option t.Val × Nat)) :
  (e.rank m d).f vs =
    List.map (fun v => Option.map (fun x => Int64.ofNat (rankSpec (ordLt t d) m vs x v.snd)) v.fst) vs
  -- axiomas: propext, Classical.choice, Quot.sound
```

`.rank(descending=…)`, com a média dos postos em cada empate.

```lean
def Expr.rankAverage {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (descending : Bool := false) :
  WinExpr σ DType.float64
```

**Especificação de `rankAverage`**: a média entre o menor e o maior posto do empate.

```lean
theorem Expr.rankAverage_f {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (d : Bool)
  (vs : List (Option t.Val × Nat)) :
  (e.rankAverage d).f vs =
    List.map
      (fun v =>
        Option.map
          (fun x =>
            Float.ofNat
                (rankSpec (ordLt t d) RankMethod.min vs x v.snd +
                  rankSpec (ordLt t d) RankMethod.max vs x v.snd) /
              2)
          v.fst)
      vs
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Operadores escritos

`a + b`, `a < 1`, `a &&& b`… chamam as funções de cima.

```lean
instance Expr.instHAddOfNumTOfLitT_1 {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HAdd α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x + a⟩

instance Expr.instOfScientificFloat64 {σ : Schema} : OfScientific (Expr σ DType.float64) := ⟨fun m s e => .lit (some (OfScientific.ofScientific m s e))⟩
instance Expr.instDivFloat64 {σ : Schema} : Div (Expr σ DType.float64) := ⟨truediv⟩
instance Expr.instAndOpBool {σ : Schema} : AndOp (Expr σ DType.bool) := ⟨.and⟩
instance Expr.instOrOpBool {σ : Schema} : OrOp (Expr σ DType.bool) := ⟨.or⟩
instance Expr.instHAddNatOfNumT_1 {σ : Schema} {t : DType} [NumT t] : HAdd Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) + a⟩
instance Expr.instSubOfNumT {σ : Schema} {t : DType} [NumT t] : _root_.Sub (Expr σ t) := ⟨.zipK "-" (fun x y => some (NumT.sub x y)) NumT.subK⟩
instance Expr.instHMulNatOfNumT_1 {σ : Schema} {t : DType} [NumT t] : HMul Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) * a⟩
instance Expr.instHDivFloatFloat64 {σ : Schema} : HDiv Float (Expr σ DType.float64) (Expr σ DType.float64) := ⟨fun x a => litOf x / a⟩
instance Expr.instHDivFloat64Float {σ : Schema} : HDiv (Expr σ DType.float64) Float (Expr σ DType.float64) := ⟨fun a x => a / litOf x⟩
instance Expr.instHAddOfNumTOfLitT {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HAdd (Expr σ t) α (Expr σ t) := ⟨fun a x => a + litOf x⟩

instance Expr.instAddOfNumT {σ : Schema} {t : DType} [NumT t] : Add (Expr σ t) := ⟨.zipK "+" (fun x y => some (NumT.add x y)) NumT.addK⟩
instance Expr.instHMulOfNumTOfLitT {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HMul (Expr σ t) α (Expr σ t) := ⟨fun a x => a * litOf x⟩

instance Expr.instMulOfNumT {σ : Schema} {t : DType} [NumT t] : Mul (Expr σ t) := ⟨.zipK "*" (fun x y => some (NumT.mul x y)) NumT.mulK⟩
instance Expr.instNegOfNumT {σ : Schema} {t : DType} [NumT t] : Neg (Expr σ t) := ⟨.mapK "neg" (fun x => some (NumT.neg x)) NumT.negK⟩
instance Expr.instHMulNatOfNumT {σ : Schema} {t : DType} [NumT t] : HMul (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a * .lit (some (NumT.ofNat n))⟩
instance Expr.instHSubOfNumTOfLitT_1 {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HSub α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x - a⟩

instance Expr.instHSubOfNumTOfLitT {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HSub (Expr σ t) α (Expr σ t) := ⟨fun a x => a - litOf x⟩

instance Expr.instComplementBool {σ : Schema} : Complement (Expr σ DType.bool) := ⟨not⟩
instance Expr.instOfNatOfNumT {σ : Schema} {t : DType} {n : Nat} [NumT t] : OfNat (Expr σ t) n := ⟨.lit (some (NumT.ofNat n))⟩
instance Expr.instHSubNatOfNumT_1 {σ : Schema} {t : DType} [NumT t] : HSub Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) - a⟩
instance Expr.instHMulOfNumTOfLitT_1 {σ : Schema} {t : DType} {α : Type} [NumT t] [LitT α t] :
  HMul α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x * a⟩

instance Expr.instHAddNatOfNumT {σ : Schema} {t : DType} [NumT t] : HAdd (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a + .lit (some (NumT.ofNat n))⟩
instance Expr.instHSubNatOfNumT {σ : Schema} {t : DType} [NumT t] : HSub (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a - .lit (some (NumT.ofNat n))⟩
instance instDtTTimestampDtExpr : DtT DType.timestamp DtExpr := ⟨fun e => ⟨e⟩⟩
instance instHSubExprTimestampDurationExpr {σ : Schema} :
  HSub (Expr σ DType.timestamp) (Expr σ DType.timestamp) (DurationExpr σ) := ⟨DurationExpr.mk⟩

instance instDtTDateDateExpr : DtT DType.date DateExpr := ⟨fun e => ⟨e⟩⟩
instance instHSubExprTimestampNsInstantDuration {σ : Schema} :
  HSub (Expr σ DType.timestampNs) (Expr σ DType.timestampNs) (InstantDuration DType.timestampNs σ) := ⟨InstantDuration.mk⟩

instance instHSubExprTimestampMsInstantDuration {σ : Schema} :
  HSub (Expr σ DType.timestampMs) (Expr σ DType.timestampMs) (InstantDuration DType.timestampMs σ) := ⟨InstantDuration.mk⟩

instance instDtTTimestampNsInstantExpr : DtT DType.timestampNs (InstantExpr DType.timestampNs) := ⟨fun e => ⟨e⟩⟩
instance instDtTTimestampMsInstantExpr : DtT DType.timestampMs (InstantExpr DType.timestampMs) := ⟨fun e => ⟨e⟩⟩
instance instDtTTimeTimeExpr : DtT DType.time TimeExpr := ⟨fun e => ⟨e⟩⟩
```


## Definições de apoio

Tamanho do bloco ("morsel") das operações paralelas.

```lean
def blockSize : Nat := 65536
```

Bitmap a partir dos bytes.

```lean
def Bitmap.ofBytes (n : Nat) (h : n * 8 < USize.size) (g : Fin ((n + 7) / 8) → UInt8) : Bitmap n :=
  Buf.ofFn ((n + 7) / 8) g (‹prova›)
```

Trecho de uma coluna ou literal. O trecho é lido direto da coluna, sem cópia, e o literal não vira
coluna.

```lean
inductive Opd (t : DType) (n : Nat) where
  /-- As linhas `8 * q … 8 * q + n - 1` de `c`. -/
  | win {N : Nat} (c : Column t N) (q : Nat) (h : 8 * q + n ≤ N)
  | lit (v : Option t.Val)
```

Byte de validade.

```lean
def vbyte {n : Nat} (v : Option (Bitmap n)) (q : Fin ((n + 7) / 8)) : UInt8 := match v with | none => 0xFF | some b => Buf.get b q

def pickData {n : Nat} (t : DType) (h : n * 8 < USize.size) (m : Bitmap n) (a b : t.Store n) : t.Store n :=
  go t.layout a b
where
  go : (l : Layout) → l.Store n → l.Store n → l.Store n
  | .bit, a, b => Bitmap.ofFn n (fun i => if m.get i then Bitmap.get a i else Bitmap.get b i) h
  | .w8, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (‹prova›)
  | .w16, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (‹prova›)
  | .w32, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (‹prova›)
  | .w64, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (‹prova›)
  | .str, a, b => StrBuf.build n (fun i => if m.get i then StrBuf.load a i else StrBuf.load b i) h
```

`a` onde a máscara vale, `b` no resto: um laço por forma.

```lean
def pickCol {n : Nat} (h : n * 8 < USize.size) (m : Bitmap n) {t : DType} (a b : Column t n) : Column t n :=
  ⟨pickData t h m a.data b.data, vs a.valid b.valid⟩
where
  vs : Option (Bitmap n) → Option (Bitmap n) → Option (Bitmap n)
    | none, none => none
    | va, vb => some (Bitmap.ofBytes n h fun q => (Buf.get m q &&& vbyte va q) ||| (~~~(Buf.get m q) &&& vbyte vb q))
```

`1` se falta arredondar para baixo: há resto, e os sinais são diferentes. Sem desvio: com sinais misturados, a CPU não o prevê.

```lean
def floorAdj (rest xNeg yNeg : Bool) : UInt32 := rest.toUInt32 &&& (xNeg.toUInt32 ^^^ yNeg.toUInt32)

def floorDivI64 (x y : Int64) : Int64 := x / y - (floorAdj (x % y != 0) (x < 0) (y < 0)).toUInt64.toInt64

def floorModI64 (x y : Int64) : Int64 := x % y + y * (floorAdj (x % y != 0) (x < 0) (y < 0)).toUInt64.toInt64

def floorDivI32 (x y : Int32) : Int32 := x / y - (floorAdj (x % y != 0) (x < 0) (y < 0)).toInt32

def floorModI32 (x y : Int32) : Int32 := x % y + y * (floorAdj (x % y != 0) (x < 0) (y < 0)).toInt32
```

`g x y` com os dois valores; com um só, ele.

```lean
def pickOpt {α : Type} (g : α → α → α) : Option α → Option α → Option α
  | some x, some y => some (g x y)
  | some x, none => some x
  | none, y => y
```

Os bytes dos caracteres `l`.

```lean
def Utf8.enc (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar
```

Os bytes `b[p, e)`.

```lean
def Utf8.bs (b : ByteArray) (p e : Nat) : List UInt8 := (b.data.toList.take e).drop p
```

O campo do expoente.

```lean
def CeilBits.expo (b : UInt64) : UInt64 := (b >>> 52) &&& 0x7FF
```

Os bits depois da vírgula, para expoentes de 1023 a 1074.

```lean
def CeilBits.frac (b e : UInt64) : UInt64 := b &&& ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023))
```

`ceil` nos bits. A partir de `2^52` todo valor é inteiro; infinitos e `NaN` também ficam como estão. Abaixo de 1, o resultado é um
zero ou 1. No meio, a fração é cortada e, nos positivos, soma-se 1.

```lean
def CeilBits.ceilB (b : UInt64) : UInt64 :=
  let e := expo b
  if 1075 ≤ e then b
  else if e < 1023 then (if 0x8000000000000000 ≤ b then 0x8000000000000000 else if b = 0 then 0 else 0x3FF0000000000000)
  else
    let r := frac b e
    if r = 0 then b
    else if 0x8000000000000000 ≤ b then b - r
    else b - r + ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023)) + 1
```

`floor` nos bits: `-ceil(-x)`.

```lean
def CeilBits.floorB (b : UInt64) : UInt64 := ceilB (b ^^^ 0x8000000000000000) ^^^ 0x8000000000000000
```

`truncate` nos bits, na direção do zero.

```lean
def CeilBits.truncB (b : UInt64) : UInt64 := if 0x8000000000000000 ≤ b then ceilB b else floorB b
```

`ceil` de um `Float`, pela conta nos bits.

```lean
def CeilBits.ceilF (x : Float) : Float := Float.ofBits (ceilB x.toBits)
```

`floor` de um `Float`, pela conta nos bits.

```lean
def CeilBits.floorF (x : Float) : Float := Float.ofBits (floorB x.toBits)
```

`truncate` de um `Float`, pela conta nos bits.

```lean
def CeilBits.truncF (x : Float) : Float := Float.ofBits (truncB x.toBits)
```

**O número exato que um `Float` finito representa**: `± m * 2^e`, com o sinal, a mantissa e o expoente do modelo do Lean. Os dois
zeros valem 0. Infinitos e `NaN` não têm valor; aqui dão 0, e os teoremas pedem `isFinite`.

```lean
def CeilBits.value (x : Float) : Rat :=
  match x.toModel.unpack with
  | .finite .positive m e _ => (m : Rat) * 2 ^ e
  | .finite .negative m e _ => -((m : Rat) * 2 ^ e)
  | _ => 0
```

O que fazer com um valor no meio de dois inteiros (`mode` de `round` no polars).

```lean
inductive RoundMode where
  /-- Para o inteiro par: 0.5 ↦ 0, 1.5 ↦ 2, 2.5 ↦ 2. -/
  | halfToEven
  /-- Para longe do zero: 0.5 ↦ 1, 2.5 ↦ 3, -0.5 ↦ -1. -/
  | halfAwayFromZero
  deriving DecidableEq, Repr
```

O inteiro mais próximo de `x`; no meio, o par. `Float.round` leva o meio para longe do zero; quando isso acontece, a
distância é 0.5 exato, e o par é o dobro do arredondamento da metade.

```lean
def roundEven (x : Float) : Float :=
  let r := x.round
  if (x - r).abs == 0.5 then (x * 0.5).round * 2 else r
```

`int` é o arredondamento para inteiro, e `m` é `10^decimals`.

```lean
def roundScaled (int : Float → Float) (m x : Float) : Float :=
  let y := int (x * m) / m
  if y.isFinite then y else x
```

O arredondamento para inteiro de cada modo.

```lean
def RoundMode.int : RoundMode → Float → Float
  | .halfToEven, x => roundEven x
  | .halfAwayFromZero, x => x.round
```

`x` com `decimals` casas decimais.

```lean
def RoundMode.round (mode : RoundMode) (decimals : Nat) (x : Float) : Float :=
  if decimals = 0 then mode.int x
  else if 308 < decimals then x
  else roundScaled mode.int (Float.ofScientific 1 false decimals) x

instance instNumTInt32 : NumT DType.int32 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int32.ofNat n
  toFloat x := Float.ofInt x.toInt
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTInt8 : NumT DType.int8 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int8.ofNat n
  toFloat x := Float.ofInt x.toInt
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTInt16 : NumT DType.int16 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int16.ofNat n
  toFloat x := Float.ofInt x.toInt
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTUint8 : NumT DType.uint8 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt8.ofNat n
  toFloat x := Float.ofInt x.toNat
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTUint16 : NumT DType.uint16 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt16.ofNat n
  toFloat x := Float.ofInt x.toNat
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTUint32 : NumT DType.uint32 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt32.ofNat n
  toFloat x := Float.ofInt x.toNat
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTUint64 : NumT DType.uint64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt64.ofNat n
  toFloat x := Float.ofInt x.toNat
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTInt64 : NumT DType.int64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int64.ofNat n
  toFloat x := Float.ofInt x.toInt
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instNumTFloat64 : NumT DType.float64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Float.ofNat n
  toFloat x := x
  -- de fora, provas e versões rápidas: addK, subK, mulK, divK, negK

instance instIntTInt32 : IntT DType.int32 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (floorDivI32 x y)
  floorMod x y := if y == 0 then none else some (floorModI32 x y)
  toInt := Int32.toInt
  ofInt := Int32.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq

instance instIntTInt64 : IntT DType.int64 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (floorDivI64 x y)
  floorMod x y := if y == 0 then none else some (floorModI64 x y)
  toInt := Int64.toInt
  ofInt := Int64.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq

instance instIntTInt8 : IntT DType.int8 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (floorDivI64 x.toInt64 y.toInt64).toInt8
  floorMod x y := if y == 0 then none else some (floorModI64 x.toInt64 y.toInt64).toInt8
  toInt := Int8.toInt
  ofInt := Int8.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq

instance instIntTInt16 : IntT DType.int16 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (floorDivI64 x.toInt64 y.toInt64).toInt16
  floorMod x y := if y == 0 then none else some (floorModI64 x.toInt64 y.toInt64).toInt16
  toInt := Int16.toInt
  ofInt := Int16.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq
```

Sem sinal, as duas divisões são a mesma, e os dois restos também.

```lean
instance instIntTUint8 : IntT DType.uint8 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  toInt x := x.toNat
  ofInt := UInt8.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq
```

Sem sinal, as duas divisões são a mesma, e os dois restos também.

```lean
instance instIntTUint16 : IntT DType.uint16 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  toInt x := x.toNat
  ofInt := UInt16.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq

instance instIntTUint32 : IntT DType.uint32 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  toInt x := x.toNat
  ofInt := UInt32.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq

instance instIntTUint64 : IntT DType.uint64 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  toInt x := x.toNat
  ofInt := UInt64.ofInt
  -- de fora, provas e versões rápidas: divK, modK, floorDivK, floorModK, div_eq, mod_eq, floorDiv_eq, floorMod_eq
```

`a < b` na ordem do tipo. Em floats é a do polars: `NaN` é igual a si mesmo e maior que todos os
outros valores; `-0.0` e `0.0` são iguais. Em textos, a dos códigos Unicode, que é a dos bytes.

```lean
def DType.ordLt (t : DType) : t.Val → t.Val → Bool
  | .bool, a, b => !a && b
  | .int32, a, b => decide (a < b)
  | .int8, a, b => decide (a < b)
  | .int16, a, b => decide (a < b)
  | .uint8, a, b => decide (a < b)
  | .uint16, a, b => decide (a < b)
  | .uint32, a, b => decide (a < b)
  | .uint64, a, b => decide (a < b)
  | .int64, a, b => decide (a < b)
  | .float64, a, b => DType.floatLt a b
  | .float32, a, b => DType.float32Lt a b
  | .utf8, a, b => decide ((a : String) < b)
  | .timestamp, a, b => decide (a < b)
  | .date, a, b => decide (a < b)
  | .timestampMs, a, b => decide (a < b)
  | .timestampNs, a, b => decide (a < b)
  | .time, a, b => decide (a < b)
  | .decimal _ _ _, a, b => decide (a < b)
```

É `NaN`? (só floats)

```lean
def DType.ordNaN (t : DType) : t.Val → Bool
  | .float64, x => Float.isNaN x
  | .float32, x => Float32.isNaN x
  | _, _ => false

instance instOrdTBool : OrdT DType.bool where
  lt a b := !a && b
  le a b := !a || b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTInt32 : OrdT DType.int32 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTInt8 : OrdT DType.int8 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTInt16 : OrdT DType.int16 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTUint8 : OrdT DType.uint8 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTUint16 : OrdT DType.uint16 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTUint32 : OrdT DType.uint32 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTUint64 : OrdT DType.uint64 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTInt64 : OrdT DType.int64 where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTFloat64 : OrdT DType.float64 where
  lt := DType.floatLt
  le := DType.floatLe
  isNaN x := Float.isNaN x
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTFloat32 : OrdT DType.float32 where
  lt := DType.float32Lt
  le := DType.float32Le
  isNaN x := Float32.isNaN x
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTUtf8 : OrdT DType.utf8 where
  lt a b := decide ((a : String) < b)
  le a b := !(decide ((b : String) < a))
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTTimestamp : OrdT DType.timestamp where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTDate : OrdT DType.date where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTTimestampMs : OrdT DType.timestampMs where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTTimestampNs : OrdT DType.timestampNs where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTTime : OrdT DType.time where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq

instance instOrdTDecimal {p s : Nat} {ok : Decimal.Ok p s} : OrdT (DType.decimal p s ok) where
  lt a b := a < b
  le a b := a ≤ b
  -- de fora, provas e versões rápidas: le_eq
```

Conversão de tipo (não estrita, como `cast(strict=False)` do polars: falha ↦ nulo).

```lean
class CastT (t u : DType) where
  cast : t.Val → Option u.Val
  /-- A mesma conversão por coluna. -/
  castK : Kern1 cast := .slow cast

instance CastT.refl {t : DType} : CastT t t := ⟨some, ⟨fun _ c => c, fun _ c i => ‹prova›, none⟩⟩
instance instCastTInt32Int64 : CastT DType.int32 DType.int64 where
  cast x := some (x.toInt64)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt64Int32 : CastT DType.int64 DType.int32 where
  cast x := if x.toInt < -2147483648 || x.toInt > 2147483647 then none else some x.toInt32
  -- de fora, provas e versões rápidas: castK

instance instCastTInt32Float64 : CastT DType.int32 DType.float64 where
  cast x := some (Float.ofInt x.toInt)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt64Float64 : CastT DType.int64 DType.float64 where
  cast x := some (Float.ofInt x.toInt)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Int64 : CastT DType.float64 DType.int64 where
  cast x := if x.isNaN || x.isInf || x ≥ 9.2233720368547758e18 || x < -9.2233720368547758e18 then none
    else some x.toInt64
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolInt64 : CastT DType.bool DType.int64 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolInt32 : CastT DType.bool DType.int32 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt64Bool : CastT DType.int64 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt32Bool : CastT DType.int32 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

def CastT.fits {t u : DType} (w : t.Val → Int64) (g : Int64 → u.Val) : CastT t u where
  cast x := some (g (w x))
  -- de fora, provas e versões rápidas: castK

def CastT.checks {t u : DType} (w : t.Val → Int64) (g : Int64 → u.Val) (lo hi : Int64) : CastT t u where
  cast x := if w x < lo || hi < w x then none else some (g (w x))
  -- de fora, provas e versões rápidas: castK
```

De `float64`: corta a fração, e o que fica tem de caber em `[lo, hi]`.

```lean
def CastT.ofF64 {u : DType} (g : Int64 → u.Val) (lo hi : Float) : CastT DType.float64 u where
  cast (x : Float) := if lo < x && x < hi then some (g x.toInt64) else none
  -- de fora, provas e versões rápidas: castK

instance instCastTInt8Int16 : CastT DType.int8 DType.int16 := .fits (fun x : Int8 => x.toInt64) (fun x => x.toInt16)
instance instCastTInt8Uint8 : CastT DType.int8 DType.uint8 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTInt8Uint16 : CastT DType.int8 DType.uint16 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTInt8Int32 : CastT DType.int8 DType.int32 := .fits (fun x : Int8 => x.toInt64) (fun x => x.toInt32)
instance instCastTInt8Int64 : CastT DType.int8 DType.int64 := .fits (fun x : Int8 => x.toInt64) id
instance instCastTInt16Int8 : CastT DType.int16 DType.int8 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toInt8) (-128) 127
instance instCastTInt16Uint8 : CastT DType.int16 DType.uint8 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTInt16Uint16 : CastT DType.int16 DType.uint16 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTInt16Int32 : CastT DType.int16 DType.int32 := .fits (fun x : Int16 => x.toInt64) (fun x => x.toInt32)
instance instCastTInt16Int64 : CastT DType.int16 DType.int64 := .fits (fun x : Int16 => x.toInt64) id
instance instCastTUint8Int8 : CastT DType.uint8 DType.int8 := .checks (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance instCastTUint8Int16 : CastT DType.uint8 DType.int16 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt16)
instance instCastTUint8Uint16 : CastT DType.uint8 DType.uint16 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt16)
instance instCastTUint8Int32 : CastT DType.uint8 DType.int32 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt32)
instance instCastTUint8Int64 : CastT DType.uint8 DType.int64 := .fits (fun x : UInt8 => x.toUInt64.toInt64) id
instance instCastTUint16Int8 : CastT DType.uint16 DType.int8 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance instCastTUint16Int16 : CastT DType.uint16 DType.int16 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt16) (-32768) 32767
instance instCastTUint16Uint8 : CastT DType.uint16 DType.uint8 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTUint16Int32 : CastT DType.uint16 DType.int32 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt32)
instance instCastTUint16Int64 : CastT DType.uint16 DType.int64 := .fits (fun x : UInt16 => x.toUInt64.toInt64) id
instance instCastTInt32Int8 : CastT DType.int32 DType.int8 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toInt8) (-128) 127
instance instCastTInt32Int16 : CastT DType.int32 DType.int16 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toInt16) (-32768) 32767
instance instCastTInt32Uint8 : CastT DType.int32 DType.uint8 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTInt32Uint16 : CastT DType.int32 DType.uint16 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTInt64Int8 : CastT DType.int64 DType.int8 := .checks id (fun x => x.toInt8) (-128) 127
instance instCastTInt64Int16 : CastT DType.int64 DType.int16 := .checks id (fun x => x.toInt16) (-32768) 32767
instance instCastTInt64Uint8 : CastT DType.int64 DType.uint8 := .checks id (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTInt64Uint16 : CastT DType.int64 DType.uint16 := .checks id (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTInt8Uint32 : CastT DType.int8 DType.uint32 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance instCastTInt8Uint64 : CastT DType.int8 DType.uint64 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance instCastTInt16Uint32 : CastT DType.int16 DType.uint32 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance instCastTInt16Uint64 : CastT DType.int16 DType.uint64 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance instCastTInt32Uint32 : CastT DType.int32 DType.uint32 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance instCastTInt32Uint64 : CastT DType.int32 DType.uint64 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance instCastTInt64Uint32 : CastT DType.int64 DType.uint32 := .checks (fun x : Int64 => x) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance instCastTInt64Uint64 : CastT DType.int64 DType.uint64 := .checks (fun x : Int64 => x) (fun x => x.toUInt64) (0) 9223372036854775807
instance instCastTUint8Uint32 : CastT DType.uint8 DType.uint32 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt32)
instance instCastTUint8Uint64 : CastT DType.uint8 DType.uint64 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance instCastTUint16Uint32 : CastT DType.uint16 DType.uint32 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt32)
instance instCastTUint16Uint64 : CastT DType.uint16 DType.uint64 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance instCastTUint32Int8 : CastT DType.uint32 DType.int8 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance instCastTUint32Int16 : CastT DType.uint32 DType.int16 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt16) (-32768) 32767
instance instCastTUint32Int32 : CastT DType.uint32 DType.int32 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt32) (-2147483648) 2147483647
instance instCastTUint32Int64 : CastT DType.uint32 DType.int64 := .fits (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x)
instance instCastTUint32Uint8 : CastT DType.uint32 DType.uint8 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTUint32Uint16 : CastT DType.uint32 DType.uint16 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTUint32Uint64 : CastT DType.uint32 DType.uint64 := .fits (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance instCastTUint64Int8 : CastT DType.uint64 DType.int8 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt8) (0) 127
instance instCastTUint64Int16 : CastT DType.uint64 DType.int16 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt16) (0) 32767
instance instCastTUint64Int32 : CastT DType.uint64 DType.int32 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt32) (0) 2147483647
instance instCastTUint64Int64 : CastT DType.uint64 DType.int64 := .checks (fun x : UInt64 => x.toInt64) (fun x => x) (0) 9223372036854775807
instance instCastTUint64Uint8 : CastT DType.uint64 DType.uint8 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance instCastTUint64Uint16 : CastT DType.uint64 DType.uint16 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance instCastTUint64Uint32 : CastT DType.uint64 DType.uint32 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance instCastTInt8Float64 : CastT DType.int8 DType.float64 where
  cast x := some (Float.ofInt x.toInt)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Int8 : CastT DType.float64 DType.int8 := .ofF64 (fun x => x.toInt8) (-129) 128
instance instCastTInt8Bool : CastT DType.int8 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolInt8 : CastT DType.bool DType.int8 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt16Float64 : CastT DType.int16 DType.float64 where
  cast x := some (Float.ofInt x.toInt)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Int16 : CastT DType.float64 DType.int16 := .ofF64 (fun x => x.toInt16) (-32769) 32768
instance instCastTInt16Bool : CastT DType.int16 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolInt16 : CastT DType.bool DType.int16 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTUint8Float64 : CastT DType.uint8 DType.float64 where
  cast x := some (Float.ofInt x.toNat)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Uint8 : CastT DType.float64 DType.uint8 := .ofF64 (fun x => x.toUInt64.toUInt8) (-1) 256
instance instCastTUint8Bool : CastT DType.uint8 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolUint8 : CastT DType.bool DType.uint8 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTUint16Float64 : CastT DType.uint16 DType.float64 where
  cast x := some (Float.ofInt x.toNat)
  -- de fora, provas e versões rápidas: castK

instance instCastTUint32Float64 : CastT DType.uint32 DType.float64 where
  cast x := some (Float.ofInt x.toNat)
  -- de fora, provas e versões rápidas: castK

instance instCastTUint64Float64 : CastT DType.uint64 DType.float64 where
  cast x := some (Float.ofInt x.toNat)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Uint16 : CastT DType.float64 DType.uint16 := .ofF64 (fun x => x.toUInt64.toUInt16) (-1) 65536
instance instCastTFloat64Uint32 : CastT DType.float64 DType.uint32 := .ofF64 (fun x => x.toUInt64.toUInt32) (-1) 4294967296
instance instCastTUint16Bool : CastT DType.uint16 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTUint32Bool : CastT DType.uint32 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTFloat64Uint64 : CastT DType.float64 DType.uint64 where
  cast (x : Float) := if -1 < x && x < 18446744073709551616 then some x.toUInt64 else none
  -- de fora, provas e versões rápidas: castK

instance instCastTUint64Bool : CastT DType.uint64 DType.bool where
  cast x := some (x != 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolUint16 : CastT DType.bool DType.uint16 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolUint32 : CastT DType.bool DType.uint32 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK

instance instCastTBoolUint64 : CastT DType.bool DType.uint64 where
  cast b := some (if b then 1 else 0)
  -- de fora, provas e versões rápidas: castK
```

Tipo Lean ↦ `DType`, para `lit`.

```lean
class LitT (α : Type) (t : outParam DType) where
  toVal : α → t.Val

instance instLitTBoolBool : LitT Bool DType.bool := ⟨id⟩
instance instLitTInt32Int32 : LitT Int32 DType.int32 := ⟨id⟩
instance instLitTInt8Int8 : LitT Int8 DType.int8 := ⟨id⟩
instance instLitTInt16Int16 : LitT Int16 DType.int16 := ⟨id⟩
instance instLitTUInt8Uint8 : LitT UInt8 DType.uint8 := ⟨id⟩
instance instLitTUInt16Uint16 : LitT UInt16 DType.uint16 := ⟨id⟩
instance instLitTUInt32Uint32 : LitT UInt32 DType.uint32 := ⟨id⟩
instance instLitTUInt64Uint64 : LitT UInt64 DType.uint64 := ⟨id⟩
instance instLitTInt64Int64 : LitT Int64 DType.int64 := ⟨id⟩
instance instLitTFloatFloat64 : LitT Float DType.float64 := ⟨id⟩
instance instLitTStringUtf8 : LitT String DType.utf8 := ⟨id⟩
instance instLitTFloat32Float32 : LitT Float32 DType.float32 := ⟨id⟩
instance instLitTTimestampTimestamp : LitT Timestamp DType.timestamp := ⟨id⟩
instance instLitTDateDate : LitT Date DType.date := ⟨id⟩
instance instLitTTimestampMsTimestampMs : LitT TimestampMs DType.timestampMs := ⟨id⟩
instance instLitTTimestampNsTimestampNs : LitT TimestampNs DType.timestampNs := ⟨id⟩
instance instLitTTimeTime : LitT Time DType.time := ⟨id⟩
instance instLitTDecimalDecimal {p s : Nat} {ok : Decimal.Ok p s} :
  LitT (Decimal p s ok) (DType.decimal p s ok) := ⟨id⟩

instance instAbsTInt32 : AbsT DType.int32 where
  abs (x : Int32) := if x < 0 then -x else x
  -- de fora, provas e versões rápidas: absK

instance instAbsTInt64 : AbsT DType.int64 where
  abs (x : Int64) := if x < 0 then -x else x
  -- de fora, provas e versões rápidas: absK

instance instAbsTFloat64 : AbsT DType.float64 where
  abs (x : Float) := x.abs
  -- de fora, provas e versões rápidas: absK

instance instAbsTInt8 : AbsT DType.int8 where
  abs (x : Int8) := if x < 0 then -x else x
  -- de fora, provas e versões rápidas: absK

instance instAbsTInt16 : AbsT DType.int16 where
  abs (x : Int16) := if x < 0 then -x else x
  -- de fora, provas e versões rápidas: absK

instance instAbsTUint8 : AbsT DType.uint8 where
  abs x := x
  -- de fora, provas e versões rápidas: absK

instance instAbsTUint16 : AbsT DType.uint16 where
  abs x := x
  -- de fora, provas e versões rápidas: absK

instance instAbsTUint32 : AbsT DType.uint32 where
  abs x := x
  -- de fora, provas e versões rápidas: absK

instance instAbsTUint64 : AbsT DType.uint64 where
  abs x := x
  -- de fora, provas e versões rápidas: absK
```

Para um tipo genérico, com as classes que `abs` pedia antes.

```lean
instance instAbsTOfNumTOfOrdT {t : DType} [NumT t] [OrdT t] : AbsT t where
  abs x := if OrdT.lt x NumT.zero then NumT.neg x else x
```

As comparações que o otimizador sabe ler.

```lean
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr
```

O resultado da comparação, na ordem do tipo (`DType.ordLt`).

```lean
def CmpOp.run (op : CmpOp) (t : DType) (a b : t.Val) : Bool :=
  match op with
  | .eq => a == b
  | .ne => !(a == b)
  | .lt => t.ordLt a b
  | .le => !t.ordLt b a
  | .gt => t.ordLt b a
  | .ge => !t.ordLt a b
```

Aplicação binária com propagação de nulos.

```lean
def Expr.lift2 {α β γ : Type} (f : α → β → Option γ) : Option α → Option β → Option γ
  | some x, some y => f x y
  | _, _ => none
```

Os limites que entram no intervalo de `isBetween` (`closed` no polars).

```lean
inductive ClosedInterval where
  | both | left | right | none
  deriving DecidableEq, Repr
```

Literal a partir de um valor Lean (`lit (2.5 : Float)`, `lit true`).

```lean
def Expr.litOf {σ : Schema} {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := .lit (some (LitT.toVal x))
```

O tipo em que se somam valores de `t`: `int64` para os inteiros de 8 e 16 bits, e o próprio `t` nos outros. Vale para `sum`,
`cum_sum` e `rolling_sum`, e as médias e quantis partem dos mesmos valores.

```lean
class SumT (t : DType) (u : outParam DType) where
  /-- A expressão no tipo da soma, sem perda. -/
  wide {σ : Schema} (e : Expr σ t) : Expr σ u

instance SumT.refl {t : DType} : SumT t t := ⟨fun e => e⟩
instance instSumTInt8Int64 : SumT DType.int8 DType.int64 := ⟨fun e => e.cast .int64⟩
instance instSumTInt16Int64 : SumT DType.int16 DType.int64 := ⟨fun e => e.cast .int64⟩
instance instSumTUint8Int64 : SumT DType.uint8 DType.int64 := ⟨fun e => e.cast .int64⟩
instance instSumTUint16Int64 : SumT DType.uint16 DType.int64 := ⟨fun e => e.cast .int64⟩
```

Uma conta que só dá valor onde os dois lados têm valor e o divisor não é zero.

```lean
def Expr.intOp {t : DType} [IntT t] (f : Int → Int → Int) : Option t.Val → Option t.Val → Option t.Val
  | some x, some y => if IntT.toInt y = 0 then none else some (IntT.ofInt (f (IntT.toInt x) (IntT.toInt y)))
  | _, _ => none

instance instSignTInt32 : SignT DType.int32 where
  sign (x : Int32) := if x < 0 then -1 else if 0 < x then 1 else 0
  -- de fora, provas e versões rápidas: signK

instance instSignTInt64 : SignT DType.int64 where
  sign (x : Int64) := if x < 0 then -1 else if 0 < x then 1 else 0
  -- de fora, provas e versões rápidas: signK

instance instSignTInt8 : SignT DType.int8 where
  sign (x : Int8) := if x < 0 then -1 else if 0 < x then 1 else 0
  -- de fora, provas e versões rápidas: signK

instance instSignTInt16 : SignT DType.int16 where
  sign (x : Int16) := if x < 0 then -1 else if 0 < x then 1 else 0
  -- de fora, provas e versões rápidas: signK

instance instSignTUint8 : SignT DType.uint8 where
  sign (x : UInt8) := if x == 0 then 0 else 1
  -- de fora, provas e versões rápidas: signK

instance instSignTUint16 : SignT DType.uint16 where
  sign (x : UInt16) := if x == 0 then 0 else 1
  -- de fora, provas e versões rápidas: signK

instance instSignTUint32 : SignT DType.uint32 where
  sign (x : UInt32) := if x == 0 then 0 else 1
  -- de fora, provas e versões rápidas: signK

instance instSignTUint64 : SignT DType.uint64 where
  sign (x : UInt64) := if x == 0 then 0 else 1
  -- de fora, provas e versões rápidas: signK
```

`NaN`, `0.0` e `-0.0` ficam como estão.

```lean
instance instSignTFloat64 : SignT DType.float64 where
  sign (x : Float) := if x < 0 then -1 else if 0 < x then 1 else x
  -- de fora, provas e versões rápidas: signK
```

O menor dos dois, na ordem do tipo. `NaN` é maior que todos: só fica se os dois forem `NaN`. Em empate, `b`.

```lean
def DType.minOf (t : DType) (a b : t.Val) : t.Val := if t.ordLt a b then a else b
```

O maior dos dois que não é `NaN`. Em empate, `b`.

```lean
def DType.maxOf (t : DType) (a b : t.Val) : t.Val := if t.ordNaN a then b else if t.ordNaN b then a else if t.ordLt b a then a else b
```

A linha que o código guarda.

```lean
def Chain.rowsOf (nr : Nat) (c : UInt32) : List (Fin nr) :=
  let v := (c - 1).toNat
  if h : v < nr then [⟨v, h⟩] else []
```

Como escolher o valor quando o quantil cai entre duas posições (os nomes do polars).

```lean
inductive QuantileMethod where
  | nearest | lower | higher | midpoint | linear | equiprobable
  deriving Repr, DecidableEq, Inhabited
```

Inverte os bits dos negativos: a ordem de `UInt64` vira a dos números.

```lean
def Quant.flip (b : UInt64) : UInt64 := if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000
```

Chave de ordem: a dos números, com `NaN` maior que todos e `-0.0` antes de `0.0`.

```lean
def Quant.key (x : Float) : UInt64 := flip x.toBits
```

Os valores em ordem crescente.

```lean
def Quant.sorted (ys : List Float) : List Float := ys.mergeSort fun a b => decide (key a ≤ key b)
```

Posições lidas, entre `c` valores ordenados (`c > 0`).

```lean
def Quant.idx (q : Float) (m : QuantileMethod) (c : Nat) : Nat × Nat :=
  let p := (c.toFloat - 1) * q
  let at' (x : Float) : Nat := min x.toUInt64.toNat (c - 1)
  match m with
  | .nearest => let i := at' p.round; (i, i)
  | .lower => let i := at' p; (i, i)
  | .higher => let i := at' p.ceil; (i, i)
  | .equiprobable => let i := at' ((c.toFloat * q).ceil - 1); (i, i)
  | .midpoint | .linear => (at' p, at' p.ceil)
```

O resultado, dados os valores nas duas posições.

```lean
def Quant.interp (q : Float) (m : QuantileMethod) (c : Nat) (lo hi : Float) : Float :=
  match m with
  | .midpoint => if lo == hi then lo else (lo + hi) / 2
  | .linear => if lo == hi then lo else ((c.toFloat - 1) * q - (idx q m c).1.toFloat) * (hi - lo) + lo
  | _ => lo
```

**Quantil `q`** de uma lista. Nulo se ela é vazia ou se `q` não está entre 0 e 1.

```lean
def Quant.quantL (q : Float) (m : QuantileMethod) (ys : List Float) : Option Float :=
  if ys.length = 0 || !(0 ≤ q && q ≤ 1) then none else
    let s := sorted ys
    let (i, j) := idx q m ys.length
    some (interp q m ys.length (s[i]?.getD 0) (s[j]?.getD 0))
```

Soma ignorando nulos (soma vazia = 0, como no polars).

```lean
def sumVals {t : DType} [NumT t] (vs : List (Option t.Val)) : t.Val :=
  vs.foldr (fun o acc => match o with | some x => NumT.add x acc | none => acc) NumT.zero
```

Valores não nulos.

```lean
def nonNull {t : DType} (vs : List (Option t.Val)) : List t.Val := vs.filterMap id

def meanVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := nonNull vs
  if xs.isEmpty then none else some ((xs.foldl (fun a x => a + NumT.toFloat x) 0) / xs.length.toFloat)
```

Desvio padrão amostral (ddof = 1), em duas passadas.

```lean
def stdVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := (nonNull vs).map NumT.toFloat
  if xs.length < 2 then none else
    let m := xs.foldl (· + ·) 0 / xs.length.toFloat
    some (Float.sqrt (xs.foldl (fun a x => a + (x - m) * (x - m)) 0 / (xs.length - 1).toFloat))
```

Menor valor: o primeiro, entre iguais. `NaN` é o maior de todos, então só sai se não há outro.

```lean
def minVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt x m then some x else some m) none
```

Maior valor que não é `NaN`: o primeiro, entre iguais. Só `NaN`s dão `NaN`, como no polars.

```lean
def maxVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if !OrdT.isNaN x && (OrdT.isNaN m || OrdT.lt m x) then some x else some m) none
```

**Soma em blocos** de `Float` (nulos ignorados): cada bloco de `blockSize` linhas (pela
posição `i / blockSize`) soma em ordem a partir de `0`; as somas dos blocos presentes são
somadas em ordem a partir de `0`. Uma linha nula ainda abre seu bloco (contribui `+0`).

```lean
def blockSumF (vs : List (Option Float × Nat)) : Float := go vs 0 none
where
  go : List (Option Float × Nat) → Float → Option (Nat × Float) → Float
    | [], acc, none => acc
    | [], acc, some (_, p) => acc + p
    | (o, i) :: r, acc, cur =>
      let b := i / blockSize
      let (acc, p) := match cur with
        | some (b', p) => if b' == b then (acc, p) else (acc + p, 0)
        | none => (acc, 0)
      go r acc (some (b, match o with | some x => p + x | none => p))
```

Soma modular de `int64` e de `int32`: `sumVals` com as instâncias da biblioteca.

```lean
def sumI64 (vs : List (Option Int64)) : Int64 := sumVals (t := .int64) vs

def sumI32 (vs : List (Option Int32)) : Int32 := sumVals (t := .int32) vs

def sumU32 (vs : List (Option UInt32)) : UInt32 := sumVals (t := .uint32) vs

def sumU64 (vs : List (Option UInt64)) : UInt64 := sumVals (t := .uint64) vs
```

Soma de um grupo: em blocos para `float64`, sequencial (exata) para os demais tipos.

```lean
def sumPos (t : DType) [NumT t] : List (Option t.Val × Nat) → t.Val
  | .float64, _, vs => blockSumF vs
  | .int64, _, vs => sumI64 (vs.map (·.1))
  | .int32, _, vs => sumI32 (vs.map (·.1))
  | .uint32, _, vs => sumU32 (vs.map (·.1))
  | .uint64, _, vs => sumU64 (vs.map (·.1))
  | _, _, vs => sumVals (vs.map (·.1))

def meanI64 (vs : List (Option Int64)) : Option Float := meanVals (t := .int64) vs

def meanI32 (vs : List (Option Int32)) : Option Float := meanVals (t := .int32) vs

def meanU32 (vs : List (Option UInt32)) : Option Float := meanVals (t := .uint32) vs

def meanU64 (vs : List (Option UInt64)) : Option Float := meanVals (t := .uint64) vs

def stdF64 (vs : List (Option Float)) : Option Float := stdVals (t := .float64) vs

def stdI64 (vs : List (Option Int64)) : Option Float := stdVals (t := .int64) vs

def stdI32 (vs : List (Option Int32)) : Option Float := stdVals (t := .int32) vs

def stdU32 (vs : List (Option UInt32)) : Option Float := stdVals (t := .uint32) vs

def stdU64 (vs : List (Option UInt64)) : Option Float := stdVals (t := .uint64) vs
```

Desvio padrão amostral: `stdVals`, com as instâncias da biblioteca nos tipos dela.

```lean
def stdPos (t : DType) [NumT t] : List (Option t.Val) → Option Float
  | .float64, _, vs => stdF64 vs
  | .int64, _, vs => stdI64 vs
  | .int32, _, vs => stdI32 vs
  | .uint32, _, vs => stdU32 vs
  | .uint64, _, vs => stdU64 vs
  | _, _, vs => stdVals vs
```

Quantil dos valores não nulos, convertidos a `float64` (`Quant.quantL`).

```lean
def quantVals {t : DType} [NumT t] (q : Float) (m : QuantileMethod) (vs : List (Option t.Val)) :
  Option Float :=
  Quant.quantL q m ((nonNull vs).map NumT.toFloat)

def quantF64 (q : Float) (m : QuantileMethod) (vs : List (Option Float)) : Option Float := quantVals (t := .float64) q m vs

def quantI64 (q : Float) (m : QuantileMethod) (vs : List (Option Int64)) : Option Float := quantVals (t := .int64) q m vs

def quantI32 (q : Float) (m : QuantileMethod) (vs : List (Option Int32)) : Option Float := quantVals (t := .int32) q m vs

def quantU32 (q : Float) (m : QuantileMethod) (vs : List (Option UInt32)) : Option Float := quantVals (t := .uint32) q m vs

def quantU64 (q : Float) (m : QuantileMethod) (vs : List (Option UInt64)) : Option Float := quantVals (t := .uint64) q m vs
```

Quantil: `quantVals`, com as instâncias da biblioteca nos tipos dela.

```lean
def quantPos (q : Float) (m : QuantileMethod) (t : DType) [NumT t] : List (Option t.Val) → Option Float
  | .float64, _, vs => quantF64 q m vs
  | .int64, _, vs => quantI64 q m vs
  | .int32, _, vs => quantI32 q m vs
  | .uint32, _, vs => quantU32 q m vs
  | .uint64, _, vs => quantU64 q m vs
  | _, _, vs => quantVals q m vs
```

Média: soma em blocos / contagem para `float64`; para os demais, soma em `Float`.

```lean
def meanPos (t : DType) [NumT t] : List (Option t.Val × Nat) → Option Float
  | .float64, _, vs =>
    let k := (nonNull (vs.map (·.1))).length
    if k = 0 then none else some (blockSumF vs / k.toFloat)
  | .int64, _, vs => meanI64 (vs.map (·.1))
  | .int32, _, vs => meanI32 (vs.map (·.1))
  | .uint32, _, vs => meanU32 (vs.map (·.1))
  | .uint64, _, vs => meanU64 (vs.map (·.1))
  | _, _, vs => meanVals (vs.map (·.1))
```

Distintos (com nulo como um valor), na ordem da 1ª ocorrência.

```lean
def distinct {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
```

O `sum` de uma coluna de tipo `t`, que sai no tipo `u`.

```lean
class SumAgg (t : DType) (u : outParam DType) where
  agg {σ : Schema} (e : Expr σ t) : AggExpr σ u

instance SumAgg.refl {t : DType} [NumT t] : SumAgg t t :=
  ⟨fun e => { name := "sum", e, f := fun vs => some (sumPos t vs), kern := Kern.sum t }⟩

instance instSumAggInt8Int64 : SumAgg DType.int8 DType.int64 :=
  ⟨fun e => { name := "sum", e, f := fun vs => some (sumI64 (vs.map fun r => r.1.map Int8.toInt64)), kern := some (Kern.sumN (t := .int8) rfl _ fun _ => rfl) }⟩

instance instSumAggInt16Int64 : SumAgg DType.int16 DType.int64 :=
  ⟨fun e => { name := "sum", e, f := fun vs => some (sumI64 (vs.map fun r => r.1.map Int16.toInt64)), kern := some (Kern.sumN (t := .int16) rfl _ fun _ => rfl) }⟩

instance instSumAggUint8Int64 : SumAgg DType.uint8 DType.int64 :=
  ⟨fun e => { name := "sum", e, f := fun vs => some (sumI64 (vs.map fun r => r.1.map fun x : UInt8 => x.toUInt64.toInt64)), kern := some (Kern.sumN (t := .uint8) rfl _ fun _ => rfl) }⟩

instance instSumAggUint16Int64 : SumAgg DType.uint16 DType.int64 :=
  ⟨fun e => { name := "sum", e, f := fun vs => some (sumI64 (vs.map fun r => r.1.map fun x : UInt16 => x.toUInt64.toInt64)), kern := some (Kern.sumN (t := .uint16) rfl _ fun _ => rfl) }⟩
```

Põe `x` no grupo de chave `k` (ou cria um grupo novo no fim).

```lean
def addTo {K α : Type} [BEq K] (k : K) (x : α) : List (K × List α) → List (K × List α)
  | [] => [(k, [x])]
  | (k', xs) :: gs => if k' == k then (k', xs ++ [x]) :: gs else (k', xs) :: addTo k x gs
```

Grupos por chave, na ordem da 1ª ocorrência; cada grupo na ordem original.

```lean
def groupList {K α : Type} [BEq K] (key : α → K) (xs : List α) : List (K × List α) :=
  xs.foldl (fun gs x => addTo (key x) x gs) []
```

Um intervalo de maiúsculas: `ini`, `ini + passo`, …, `fim`. `ini` vira `para`, e os outros
seguem com a mesma distância.

```lean
structure LowerRange where
  ini : Nat
  fim : Nat
  passo : Nat
  para : Nat
```

O código `n` está no intervalo?

```lean
def LowerRange.has (r : LowerRange) (n : Nat) : Bool :=
  r.ini ≤ n && n ≤ r.fim && (n - r.ini) % r.passo == 0
```

Maiúsculas do Unicode 17, como (início, fim, passo, minúscula do início).

```lean
def lowerRanges : List LowerRange := ([
  (65,90,1,97), (192,214,1,224), (216,222,1,248), (256,302,2,257), (304,304,1,105), (306,310,2,307),
  (313,327,2,314), (330,374,2,331), (376,376,1,255), (377,381,2,378), (385,385,1,595), (386,388,2,387),
  (390,390,1,596), (391,391,1,392), (393,394,1,598), (395,395,1,396), (398,398,1,477), (399,399,1,601),
  (400,400,1,603), (401,401,1,402), (403,403,1,608), (404,404,1,611), (406,406,1,617), (407,407,1,616),
  (408,408,1,409), (412,412,1,623), (413,413,1,626), (415,415,1,629), (416,420,2,417), (422,422,1,640),
  (423,423,1,424), (425,425,1,643), (428,428,1,429), (430,430,1,648), (431,431,1,432), (433,434,1,650),
  (435,437,2,436), (439,439,1,658), (440,440,1,441), (444,444,1,445), (452,452,1,454), (453,453,1,454),
  (455,455,1,457), (456,456,1,457), (458,458,1,460), (459,475,2,460), (478,494,2,479), (497,497,1,499),
  (498,500,2,499), (502,502,1,405), (503,503,1,447), (504,542,2,505), (544,544,1,414), (546,562,2,547),
  (570,570,1,11365), (571,571,1,572), (573,573,1,410), (574,574,1,11366), (577,577,1,578),
  (579,579,1,384), (580,580,1,649), (581,581,1,652), (582,590,2,583), (880,882,2,881), (886,886,1,887),
  (895,895,1,1011), (902,902,1,940), (904,906,1,941), (908,908,1,972), (910,911,1,973),
  (913,929,1,945), (931,939,1,963), (975,975,1,983), (984,1006,2,985), (1012,1012,1,952),
  (1015,1015,1,1016), (1017,1017,1,1010), (1018,1018,1,1019), (1021,1023,1,891), (1024,1039,1,1104),
  (1040,1071,1,1072), (1120,1152,2,1121), (1162,1214,2,1163), (1216,1216,1,1231), (1217,1229,2,1218),
  (1232,1326,2,1233), (1329,1366,1,1377), (4256,4293,1,11520), (4295,4295,1,11559),
  (4301,4301,1,11565), (5024,5103,1,43888), (5104,5109,1,5112), (7305,7305,1,7306), (7312,7354,1,4304),
  (7357,7359,1,4349), (7680,7828,2,7681), (7838,7838,1,223), (7840,7934,2,7841), (7944,7951,1,7936),
  (7960,7965,1,7952), (7976,7983,1,7968), (7992,7999,1,7984), (8008,8013,1,8000), (8025,8031,2,8017),
  (8040,8047,1,8032), (8072,8079,1,8064), (8088,8095,1,8080), (8104,8111,1,8096), (8120,8121,1,8112),
  (8122,8123,1,8048), (8124,8124,1,8115), (8136,8139,1,8050), (8140,8140,1,8131), (8152,8153,1,8144),
  (8154,8155,1,8054), (8168,8169,1,8160), (8170,8171,1,8058), (8172,8172,1,8165), (8184,8185,1,8056),
  (8186,8187,1,8060), (8188,8188,1,8179), (8486,8486,1,969), (8490,8490,1,107), (8491,8491,1,229),
  (8498,8498,1,8526), (8544,8559,1,8560), (8579,8579,1,8580), (9398,9423,1,9424),
  (11264,11311,1,11312), (11360,11360,1,11361), (11362,11362,1,619), (11363,11363,1,7549),
  (11364,11364,1,637), (11367,11371,2,11368), (11373,11373,1,593), (11374,11374,1,625),
  (11375,11375,1,592), (11376,11376,1,594), (11378,11378,1,11379), (11381,11381,1,11382),
  (11390,11391,1,575), (11392,11490,2,11393), (11499,11501,2,11500), (11506,11506,1,11507),
  (42560,42604,2,42561), (42624,42650,2,42625), (42786,42798,2,42787), (42802,42862,2,42803),
  (42873,42875,2,42874), (42877,42877,1,7545), (42878,42886,2,42879), (42891,42891,1,42892),
  (42893,42893,1,613), (42896,42898,2,42897), (42902,42920,2,42903), (42922,42922,1,614),
  (42923,42923,1,604), (42924,42924,1,609), (42925,42925,1,620), (42926,42926,1,618),
  (42928,42928,1,670), (42929,42929,1,647), (42930,42930,1,669), (42931,42931,1,43859),
  (42932,42946,2,42933), (42948,42948,1,42900), (42949,42949,1,642), (42950,42950,1,7566),
  (42951,42953,2,42952), (42955,42955,1,612), (42956,42970,2,42957), (42972,42972,1,411),
  (42997,42997,1,42998), (65313,65338,1,65345), (66560,66599,1,66600), (66736,66771,1,66776),
  (66928,66938,1,66967), (66940,66954,1,66979), (66956,66962,1,66995), (66964,66965,1,67003),
  (68736,68786,1,68800), (68944,68965,1,68976), (71840,71871,1,71872), (93760,93791,1,93792),
  (93856,93880,1,93883), (125184,125217,1,125218)
  ] : List (Nat × Nat × Nat × Nat)).map fun (a, b, s, p) => ⟨a, b, s, p⟩
```

Minúscula de `c` segundo os intervalos `rs`.

```lean
def lowerWith (rs : List LowerRange) (c : Char) : Char :=
  match rs.find? (·.has c.toNat) with
  | some r => Char.ofNat (r.para + (c.toNat - r.ini))
  | none => c
```

**Referência**: a minúscula simples do Unicode.

```lean
def lowerSpec (c : Char) : Char := lowerWith lowerRanges c
```

Minúsculas do Unicode 17, como (início, fim, passo, maiúscula do início).

```lean
def upperRanges : List LowerRange := ([
  (97,122,1,65), (181,181,1,924), (224,246,1,192), (248,254,1,216), (255,255,1,376), (257,303,2,256), (305,305,1,73),
  (307,311,2,306), (314,328,2,313), (331,375,2,330), (378,382,2,377), (383,383,1,83), (384,384,1,579), (387,389,2,386),
  (392,392,1,391), (396,396,1,395), (402,402,1,401), (405,405,1,502), (409,409,1,408), (410,410,1,573),
  (411,411,1,42972), (414,414,1,544), (417,421,2,416), (424,424,1,423), (429,429,1,428), (432,432,1,431),
  (436,438,2,435), (441,441,1,440), (445,445,1,444), (447,447,1,503), (453,453,1,452), (454,454,1,452),
  (456,456,1,455), (457,457,1,455), (459,459,1,458), (460,460,1,458), (462,476,2,461), (477,477,1,398),
  (479,495,2,478), (498,498,1,497), (499,499,1,497), (501,501,1,500), (505,543,2,504), (547,563,2,546),
  (572,572,1,571), (575,576,1,11390), (578,578,1,577), (583,591,2,582), (592,592,1,11375), (593,593,1,11373),
  (594,594,1,11376), (595,595,1,385), (596,596,1,390), (598,599,1,393), (601,601,1,399), (603,603,1,400),
  (604,604,1,42923), (608,608,1,403), (609,609,1,42924), (611,611,1,404), (612,612,1,42955), (613,613,1,42893),
  (614,614,1,42922), (616,616,1,407), (617,617,1,406), (618,618,1,42926), (619,619,1,11362), (620,620,1,42925),
  (623,623,1,412), (625,625,1,11374), (626,626,1,413), (629,629,1,415), (637,637,1,11364), (640,640,1,422),
  (642,642,1,42949), (643,643,1,425), (647,647,1,42929), (648,648,1,430), (649,649,1,580), (650,651,1,433),
  (652,652,1,581), (658,658,1,439), (669,669,1,42930), (670,670,1,42928), (837,837,1,921), (881,883,2,880),
  (887,887,1,886), (891,893,1,1021), (940,940,1,902), (941,943,1,904), (945,961,1,913), (962,962,1,931),
  (963,971,1,931), (972,972,1,908), (973,974,1,910), (976,976,1,914), (977,977,1,920), (981,981,1,934),
  (982,982,1,928), (983,983,1,975), (985,1007,2,984), (1008,1008,1,922), (1009,1009,1,929), (1010,1010,1,1017),
  (1011,1011,1,895), (1013,1013,1,917), (1016,1016,1,1015), (1019,1019,1,1018), (1072,1103,1,1040), (1104,1119,1,1024),
  (1121,1153,2,1120), (1163,1215,2,1162), (1218,1230,2,1217), (1231,1231,1,1216), (1233,1327,2,1232),
  (1377,1414,1,1329), (4304,4346,1,7312), (4349,4351,1,7357), (5112,5117,1,5104), (7296,7296,1,1042),
  (7297,7297,1,1044), (7298,7298,1,1054), (7299,7300,1,1057), (7301,7301,1,1058), (7302,7302,1,1066),
  (7303,7303,1,1122), (7304,7304,1,42570), (7306,7306,1,7305), (7545,7545,1,42877), (7549,7549,1,11363),
  (7566,7566,1,42950), (7681,7829,2,7680), (7835,7835,1,7776), (7841,7935,2,7840), (7936,7943,1,7944),
  (7952,7957,1,7960), (7968,7975,1,7976), (7984,7991,1,7992), (8000,8005,1,8008), (8017,8023,2,8025),
  (8032,8039,1,8040), (8048,8049,1,8122), (8050,8053,1,8136), (8054,8055,1,8154), (8056,8057,1,8184),
  (8058,8059,1,8170), (8060,8061,1,8186), (8112,8113,1,8120), (8126,8126,1,921), (8144,8145,1,8152),
  (8160,8161,1,8168), (8165,8165,1,8172), (8526,8526,1,8498), (8560,8575,1,8544), (8580,8580,1,8579),
  (9424,9449,1,9398), (11312,11359,1,11264), (11361,11361,1,11360), (11365,11365,1,570), (11366,11366,1,574),
  (11368,11372,2,11367), (11379,11379,1,11378), (11382,11382,1,11381), (11393,11491,2,11392), (11500,11502,2,11499),
  (11507,11507,1,11506), (11520,11557,1,4256), (11559,11559,1,4295), (11565,11565,1,4301), (42561,42605,2,42560),
  (42625,42651,2,42624), (42787,42799,2,42786), (42803,42863,2,42802), (42874,42876,2,42873), (42879,42887,2,42878),
  (42892,42892,1,42891), (42897,42899,2,42896), (42900,42900,1,42948), (42903,42921,2,42902), (42933,42947,2,42932),
  (42952,42954,2,42951), (42957,42971,2,42956), (42998,42998,1,42997), (43859,43859,1,42931), (43888,43967,1,5024),
  (65345,65370,1,65313), (66600,66639,1,66560), (66776,66811,1,66736), (66967,66977,1,66928), (66979,66993,1,66940),
  (66995,67001,1,66956), (67003,67004,1,66964), (68800,68850,1,68736), (68976,68997,1,68944), (71872,71903,1,71840),
  (93792,93823,1,93760), (93883,93907,1,93856), (125218,125251,1,125184)
  ] : List (Nat × Nat × Nat × Nat)).map fun (a, b, s, p) => ⟨a, b, s, p⟩
```

Os caracteres cuja maiúscula tem mais de um caractere.

```lean
def upperMulti : List (Nat × List Nat) := [
  (223,[83,83]), (329,[700,78]), (496,[74,780]), (912,[921,776,769]), (944,[933,776,769]), (1415,[1333,1362]),
  (7830,[72,817]), (7831,[84,776]), (7832,[87,778]), (7833,[89,778]), (7834,[65,702]), (8016,[933,787]),
  (8018,[933,787,768]), (8020,[933,787,769]), (8022,[933,787,834]), (8064,[7944,921]), (8065,[7945,921]),
  (8066,[7946,921]), (8067,[7947,921]), (8068,[7948,921]), (8069,[7949,921]), (8070,[7950,921]), (8071,[7951,921]),
  (8072,[7944,921]), (8073,[7945,921]), (8074,[7946,921]), (8075,[7947,921]), (8076,[7948,921]), (8077,[7949,921]),
  (8078,[7950,921]), (8079,[7951,921]), (8080,[7976,921]), (8081,[7977,921]), (8082,[7978,921]), (8083,[7979,921]),
  (8084,[7980,921]), (8085,[7981,921]), (8086,[7982,921]), (8087,[7983,921]), (8088,[7976,921]), (8089,[7977,921]),
  (8090,[7978,921]), (8091,[7979,921]), (8092,[7980,921]), (8093,[7981,921]), (8094,[7982,921]), (8095,[7983,921]),
  (8096,[8040,921]), (8097,[8041,921]), (8098,[8042,921]), (8099,[8043,921]), (8100,[8044,921]), (8101,[8045,921]),
  (8102,[8046,921]), (8103,[8047,921]), (8104,[8040,921]), (8105,[8041,921]), (8106,[8042,921]), (8107,[8043,921]),
  (8108,[8044,921]), (8109,[8045,921]), (8110,[8046,921]), (8111,[8047,921]), (8114,[8122,921]), (8115,[913,921]),
  (8116,[902,921]), (8118,[913,834]), (8119,[913,834,921]), (8124,[913,921]), (8130,[8138,921]), (8131,[919,921]),
  (8132,[905,921]), (8134,[919,834]), (8135,[919,834,921]), (8140,[919,921]), (8146,[921,776,768]),
  (8147,[921,776,769]), (8150,[921,834]), (8151,[921,776,834]), (8162,[933,776,768]), (8163,[933,776,769]),
  (8164,[929,787]), (8166,[933,834]), (8167,[933,776,834]), (8178,[8186,921]), (8179,[937,921]), (8180,[911,921]),
  (8182,[937,834]), (8183,[937,834,921]), (8188,[937,921]), (64256,[70,70]), (64257,[70,73]), (64258,[70,76]),
  (64259,[70,70,73]), (64260,[70,70,76]), (64261,[83,84]), (64262,[83,84]), (64275,[1348,1350]), (64276,[1348,1333]),
  (64277,[1348,1339]), (64278,[1358,1350]), (64279,[1348,1341])]
```

Maiúscula de `c` segundo as tabelas `rs` e `ms`.

```lean
def upperWith (rs : List LowerRange) (ms : List (Nat × List Nat)) (c : Char) : List Char :=
  match ms.find? (·.1 == c.toNat) with
  | some m => m.2.map Char.ofNat
  | none => [lowerWith rs c]
```

**Referência**: a maiúscula completa do Unicode.

```lean
def upperSpec (c : Char) : List Char := upperWith upperRanges upperMulti c
```

Os elementos das posições `[i, i + n)`, com `i = offset` ou, se `offset < 0`,
`i = tamanho + offset`. Posições que não existem são puladas; sem `length`, vai até o fim.

```lean
def StrExpr.sliceList {α : Type} (offset : Int) (length : Option Nat) (xs : List α) : List α :=
  let i := if offset < 0 then xs.length + offset else offset
  match length with
  | none => xs.drop i.toNat
  | some n => (xs.drop i.toNat).take ((i + n).toNat - i.toNat)
```

Mais uma troca cabe no limite `n`? (`none`: sem limite.)

```lean
def more : Option Nat → Bool
  | some 0 => false
  | _ => true
```

O limite depois de uma troca.

```lean
def less : Option Nat → Option Nat
  | some n => some (n - 1)
  | none => none
```

Troca por `rep` as ocorrências de `pat`, que não é vazio, da esquerda para a direita.

```lean
def repL {α : Type} [DecidableEq α] (pat rep : List α) (n : Option Nat) : List α → List α
  | [] => []
  | c :: l => if more n ∧ pat <+: c :: l then rep ++ repL pat rep (less n) (l.drop (pat.length - 1)) else c :: repL pat rep n l
```

`rep` antes de cada elemento e no fim: o que é trocar o padrão vazio.

```lean
def insL {α : Type} (rep : List α) : Option Nat → List α → List α
  | n, [] => if more n then rep else []
  | n, c :: l => if more n then rep ++ c :: insL rep (less n) l else c :: l
```

Os `n` primeiros `pat` de `l` viram `rep` (`none`: todos), sem sobreposição. O padrão vazio está antes de cada
caractere e no fim.

```lean
def replaceList (pat rep : List Char) (n : Option Nat) (l : List Char) : List Char :=
  if pat = [] then insL rep n l else repL pat rep n l
```

Distância de Levenshtein.

```lean
def Text.lev {α : Type} [DecidableEq α] : List α → List α → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => if x = y then lev xs ys else 1 + min (lev xs ys) (min (lev xs (y :: ys)) (lev (x :: xs) ys))
```

Um número natural em `Float`, pelo caminho rápido se ele cabe em 64 bits.

```lean
def Text.toF (n : Nat) : Float := if n < 2 ^ 64 then (UInt64.ofNat n).toFloat else n.toFloat
```

Quantos elementos distintos.

```lean
def Text.card {α : Type} [BEq α] (u : List α) : Nat := u.eraseDups.length
```

Quantos elementos distintos de `u` estão em `v`.

```lean
def Text.common {α : Type} [BEq α] (u v : List α) : Nat := (u.eraseDups.filter (v.contains ·)).length
```

Quantas vezes o trecho `g`, de três caracteres, aparece.

```lean
def Text.trigramCount (g : List Char) : List Char → Nat
  | [] => 0
  | c :: cs => (if (c :: cs).take 3 = g ∧ g.length = 3 then 1 else 0) + trigramCount g cs
```

Os trechos de três caracteres seguidos, em ordem.

```lean
def Text.trigrams : List Char → List (List Char)
  | a :: b :: c :: cs => [a, b, c] :: trigrams (b :: c :: cs)
  | _ => []
```

O produto das contagens de trigramas.

```lean
def Text.dot (a b : List Char) : Nat := ((trigrams a).map fun g => trigramCount g b).sum
```

`cosseno(a, b) ≥ p / q`, em inteiros. `none` se um dos textos não tem trigramas.

```lean
def Text.cosGe (p q : Nat) (a b : List Char) : Option Bool :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (decide (p ^ 2 * (dot a a * dot b b) ≤ (dot a b) ^ 2 * q ^ 2))
```

Trigramas distintos em comum, e os que estão em algum dos dois textos.

```lean
def Text.jaccParts (a b : List Char) : Nat × Nat :=
  let c := common (trigrams a) (trigrams b)
  (c, card (trigrams a) + card (trigrams b) - c)
```

`jaccard(a, b) ≥ p / q`, em inteiros. `none` se um dos textos não tem trigramas.

```lean
def Text.jaccGe (p q : Nat) (a b : List Char) : Option Bool :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (decide (p * (jaccParts a b).2 ≤ (jaccParts a b).1 * q))
```

O cosseno, em `Float`: `dot a b / √(dot a a · dot b b)`. `none` se um dos textos tem menos de 3 caracteres.

```lean
def Text.cosValue (a b : List Char) : Option Float :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (toF (dot a b) / (toF (dot a a) * toF (dot b b)).sqrt)
```

O Jaccard, em `Float`. `none` se um dos textos tem menos de 3 caracteres.

```lean
def Text.jaccValue (a b : List Char) : Option Float :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (toF (jaccParts a b).1 / toF (jaccParts a b).2)
```

O comprimento da maior subsequência comum.

```lean
def Text.lcs {α : Type} [DecidableEq α] : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => if x = y then lcs xs ys + 1 else max (lcs xs (y :: ys)) (lcs (x :: xs) ys)
```

Quantos caracteres do começo os dois textos têm em comum.

```lean
def Text.prefixLen {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: a, y :: b => if x = y then prefixLen a b + 1 else 0
  | _, _ => 0
```

Em quantas posições as duas listas são diferentes, até o fim da menor.

```lean
def Text.diffs {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: a, y :: b => (if x = y then 0 else 1) + diffs a b
  | _, _ => 0
```

Distância de Hamming: as posições diferentes de dois textos do mesmo comprimento, e `none` se os comprimentos diferem.

```lean
def Text.hammingList {α : Type} [DecidableEq α] (a b : List α) : Option Nat := if a.length = b.length then some (diffs a b) else none
```

Um caractere de `a` combina com outro igual de `b` a no máximo tantas posições.

```lean
def Text.jaroWindow (la lb : Nat) : Nat := max la lb / 2 - 1
```

Cada elemento de `a`, em ordem, fica com o primeiro igual de `b` que ainda está livre e a no máximo `w` posições.
`used` são as posições de `b` já tomadas. Dá os elementos de `a` que acharam par, e as posições tomadas.

```lean
def Text.jaroPairs (w : Nat) (b : List Nat) : List Nat → Nat → List Nat → List Nat × List Nat
  | [], _, used => ([], used)
  | x :: a, i, used =>
    match (List.range' (i - w) (i + w + 1 - (i - w))).find? (fun j => b[j]? == some x && !used.contains j) with
    | some j => let r := jaroPairs w b a (i + 1) (j :: used); (x :: r.1, r.2)
    | none => jaroPairs w b a (i + 1) used
```

Quantos pares há, e quantas vezes o `k`-ésimo par de um lado é diferente do `k`-ésimo do outro.

```lean
def Text.jaroCount (a b : List Nat) : Nat × Nat :=
  let r := jaroPairs (jaroWindow a.length b.length) b a 0 []
  (r.1.length, diffs r.1 (b.zipIdx.filterMap fun (y, j) => if r.2.contains j then some y else none))
```

A conta final: `m` pares, `t` fora de ordem, `p` caracteres do começo em comum. O bônus do começo conta até 4 caracteres, e só
quando o Jaro passa de 0,7.

```lean
def Text.jaroScore (la lb m t p : Nat) : Float :=
  if la = 0 ∧ lb = 0 then 1
  else if m = 0 then 0
  else
    let s := (toF m / toF la + toF m / toF lb + toF (m - t / 2) / toF m) / 3
    if 0.7 < s then s + toF (min p 4) * 0.1 * (1 - s) else s
```

Similaridade de Jaro-Winkler, entre 0 e 1, sobre os códigos dos caracteres.

```lean
def Text.jaroWinklerList (a b : List Nat) : Float :=
  let r := jaroCount a b
  jaroScore a.length b.length r.1 r.2 (prefixLen a b)
```

Como achar, nos bytes `[p, e)` de um texto, o trecho com os caracteres `f`: começa em `lo` e acaba em `hi`,
que pode usar o começo `q` já achado. `a` diz se o buffer é todo ASCII.

```lean
structure Cut (f : List Char → List Char) where
  lo : (d : ByteArray) → (a : Bool) → (p e : Nat) → e ≤ d.size → e < 2 ^ 32 → Nat
  hi : (d : ByteArray) → (a : Bool) → (p e : Nat) → e ≤ d.size → e < 2 ^ 32 → (q : Nat) → Nat
  ok : ∀ (d : ByteArray) (a : Bool) (p e : Nat) (he : e ≤ d.size) (hs : e < 2 ^ 32) (l : List Char), p ≤ e → (a = true → Ascii d) →
    bs d p e = enc l → let q := lo d a p e he hs; q ≤ e ∧ hi d a p e he hs q ≤ e ∧ bs d q (hi d a p e he hs q) = enc (f l)
```

Tira do começo e do fim os caracteres de `cs`.

```lean
def StrExpr.stripList (cs : List Char) (ini fim : Bool) (l : List Char) : List Char :=
  let l := if ini then l.dropWhile cs.contains else l
  if fim then (l.reverse.dropWhile cs.contains).reverse else l
```

Tira `p` do começo, uma vez, se estiver lá.

```lean
def StrExpr.stripPrefixList (p l : List Char) : List Char := if p <+: l then l.drop p.length else l
```

Tira `p` do fim, uma vez, se estiver lá.

```lean
def StrExpr.stripSuffixList (p l : List Char) : List Char := if p <:+ l then l.take (l.length - p.length) else l
```

Os `n` primeiros; com `n < 0`, todos menos os `-n` últimos.

```lean
def StrExpr.headList {α : Type} (n : Int) (l : List α) : List α := l.take (if n < 0 then l.length - n.natAbs else n.toNat)
```

Os `n` últimos; com `n < 0`, todos menos os `-n` primeiros.

```lean
def StrExpr.tailList {α : Type} (n : Int) (l : List α) : List α := l.drop (if n < 0 then n.natAbs else l.length - n.toNat)
```

Os espaços em branco do Unicode (`White_Space`), que o polars tira quando não se dizem os caracteres.

```lean
def StrExpr.spaces : List Char :=
  [9, 10, 11, 12, 13, 32, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A,
    0x2028, 0x2029, 0x202F, 0x205F, 0x3000].map Char.ofNat
```

Os caracteres de um argumento de `strip_chars`: sem argumento, os espaços em branco.

```lean
def StrExpr.charsOf (chars : Option String) : List Char := (chars.map String.toList).getD spaces
```

Letras com acento, em sequências: (código da primeira, letras sem acento).

```lean
def accentRuns : List (Nat × List Nat) := [
  (192,[65,65,65,65,65,65]), (199,[67,69,69,69,69,73,73,73,73]), (209,[78,79,79,79,79,79]), (217,[85,85,85,85,89]), (224,[97,97,
   97,97,97,97]), (231,[99,101,101,101,101,105,105,105,105]), (241,[110,111,111,111,111,111]), (249,[117,117,117,117,121]), (255,
   [121,65,97,65,97,65,97,67,99,67,99,67,99,67,99,68,100]), (274,[69,101,69,101,69,101,69,101,69,101,71,103,71,103,71,103,71,103,
   72,104]), (296,[73,105,73,105,73,105,73,105,73]), (308,[74,106,75,107]), (313,[76,108,76,108,76,108]), (323,[78,110,78,110,78,
   110]), (332,[79,111,79,111,79,111]), (340,[82,114,82,114,82,114,83,115,83,115,83,115,83,115,84,116,84,116]), (360,[85,117,85,
   117,85,117,85,117,85,117,85,117,87,119,89,121,89,90,122,90,122,90,122]), (416,[79,111]), (431,[85,117]), (461,[65,97,73,105,79,
   111,85,117,85,117,85,117,85,117,85,117]), (478,[65,97,65,97,198,230]), (486,[71,103,75,107,79,111,79,111,439,658,106]), (500,
   [71,103]), (504,[78,110,65,97,198,230,216,248,65,97,65,97,69,101,69,101,73,105,73,105,79,111,79,111,82,114,82,114,85,117,85,
   117,83,115,84,116]), (542,[72,104]), (550,[65,97,69,101,79,111,79,111,79,111,79,111,89,121]), (902,[913]), (904,[917,919,921]),
   (908,[927]), (910,[933,937,953]), (938,[921,933,945,949,951,953,965]), (970,[953,965,959,965,969]), (979,[978,978]), (1024,
   [1045,1045]), (1027,[1043]), (1031,[1030]), (1036,[1050,1048,1059]), (1049,[1048]), (1081,[1080]), (1104,[1077,1077]), (1107,
   [1075]), (1111,[1110]), (1116,[1082,1080,1091]), (1142,[1140,1141]), (1217,[1046,1078]), (1232,[1040,1072,1040,1072]), (1238,
   [1045,1077]), (1242,[1240,1241,1046,1078,1047,1079]), (1250,[1048,1080,1048,1080,1054,1086]), (1258,[1256,1257,1069,1101,1059,
   1091,1059,1091,1059,1091,1063,1095]), (1272,[1067,1099]), (7680,[65,97,66,98,66,98,66,98,67,99,68,100,68,100,68,100,68,100,68,
   100,69,101,69,101,69,101,69,101,69,101,70,102,71,103,72,104,72,104,72,104,72,104,72,104,73,105,73,105,75,107,75,107,75,107,76,
   108,76,108,76,108,76,108,77,109,77,109,77,109,78,110,78,110,78,110,78,110,79,111,79,111,79,111,79,111,80,112,80,112,82,114,82,
   114,82,114,82,114,83,115,83,115,83,115,83,115,83,115,84,116,84,116,84,116,84,116,85,117,85,117,85,117,85,117,85,117,86,118,86,
   118,87,119,87,119,87,119,87,119,87,119,88,120,88,120,89,121,90,122,90,122,90,122,104,116,119,121]), (7835,[383]), (7840,[65,97,
   65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,69,101,69,101,69,101,69,101,69,101,69,101,69,101,69,101,73,
   105,73,105,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,85,117,85,117,85,117,85,117,85,
   117,85,117,85,117,89,121,89,121,89,121,89,121]), (7936,[945,945,945,945,945,945,945,945,913,913,913,913,913,913,913,913,949,
   949,949,949,949,949]), (7960,[917,917,917,917,917,917]), (7968,[951,951,951,951,951,951,951,951,919,919,919,919,919,919,919,
   919,953,953,953,953,953,953,953,953,921,921,921,921,921,921,921,921,959,959,959,959,959,959]), (8008,[927,927,927,927,927,
   927]), (8016,[965,965,965,965,965,965,965,965]), (8025,[933]), (8027,[933]), (8029,[933]), (8031,[933,969,969,969,969,969,969,
   969,969,937,937,937,937,937,937,937,937,945,945,949,949,951,951,953,953,959,959,965,965,969,969]), (8064,[945,945,945,945,945,
   945,945,945,913,913,913,913,913,913,913,913,951,951,951,951,951,951,951,951,919,919,919,919,919,919,919,919,969,969,969,969,
   969,969,969,969,937,937,937,937,937,937,937,937,945,945,945,945,945]), (8118,[945,945,913,913,913,913,913]), (8130,[951,951,
   951]), (8134,[951,951,917,917,919,919,919]), (8144,[953,953,953,953]), (8150,[953,953,921,921,921,921]), (8160,[965,965,965,
   965,961,961,965,965,933,933,933,933,929]), (8178,[969,969,969]), (8182,[969,969,927,927,937,937,937]), (8491,[65])]
```

O código `n` está na sequência?

```lean
def runHas (r : Nat × List Nat) (n : Nat) : Bool := r.1 ≤ n && n < r.1 + r.2.length

def unaccentWith (rs : List (Nat × List Nat)) (c : Char) : Option Char :=
  if 0x300 ≤ c.toNat ∧ c.toNat ≤ 0x36F then none
  else match rs.find? (runHas · c.toNat) with
    | some r => some (Char.ofNat (r.2.getD (c.toNat - r.1) 0))
    | none => some c
```

O caractere sem acento, ou `none` se ele é só um acento.

```lean
def unaccent (c : Char) : Option Char := unaccentWith accentRuns c
```

O texto sem acentos.

```lean
def unaccentList (l : List Char) : List Char := l.filterMap unaccent
```

É um espaço em branco do Unicode?

```lean
def isSpace (c : Char) : Bool :=
  let n := c.val
  if n < 0x1680 then n == 32 || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xA0
  else n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000
```

`started`: já saiu algum caractere; `gap`: há um espaço a pôr antes do próximo.

```lean
def squeeze (started gap : Bool) : List Char → List Char
  | [] => []
  | c :: l => if isSpace c then squeeze started started l else if gap then ' ' :: c :: squeeze true false l else c :: squeeze true false l
```

Sem espaços nas pontas, e com um só espaço onde havia um ou mais.

```lean
def collapseList (l : List Char) : List Char := squeeze false false l
```

Microssegundos num dia.

```lean
def Timestamp.dayUs : Int := 86400000000
```

Dias inteiros desde 1970-01-01 (arredonda para baixo, também antes de 1970).

```lean
def Timestamp.days (t : Timestamp) : Int := t.micros.toInt / dayUs
```

Ano do calendário gregoriano.

```lean
def Timestamp.year (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).1
```

Hora do dia, 0 a 23.

```lean
def Timestamp.hour (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 3600000000 % 24)
```

Mês do ano, 1 a 12.

```lean
def Timestamp.month (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).2.1
```

Dia do mês, 1 a 31.

```lean
def Timestamp.day (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).2.2
```

Dia da semana, de 1 (segunda) a 7 (domingo). O dia 0, 1970-01-01, é quinta.

```lean
def Timestamp.weekday (t : Timestamp) : Int32 := Int32.ofInt ((t.days + 3) % 7 + 1)
```

Instante a partir de microssegundos; `none` se não couber em `Int64`.

```lean
def Timestamp.ofInt? (x : Int) : Option Timestamp :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some ⟨Int64.ofInt x⟩ else none
```

Número de dias do mês `m` do ano `y` (gregoriano).

```lean
def Timestamp.daysInMonth (y : Int) (m : Nat) : Nat :=
  if m = 2 then (if y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0) then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
```

A data e a hora existem, e o instante cabe em `Int64` (anos de −290 000 a 290 000).

```lean
abbrev Timestamp.ValidDatetime (y : Int) (m d h mi s us : Nat) : Prop :=
  (-290000 ≤ y ∧ y ≤ 290000) ∧ (1 ≤ m ∧ m ≤ 12) ∧ (1 ≤ d ∧ d ≤ daysInMonth y m) ∧
    h < 24 ∧ mi < 60 ∧ s < 60 ∧ us < 1000000
```

`pl.datetime(y, m, d, h, mi, s)`, para literais: `lit (Timestamp.datetime 2023 1 31)`.
Uma data que não existe (`datetime 2023 13 1`) é erro de **compilação**.

```lean
def Timestamp.datetime (y : Int) (m d : Nat) (h mi s us : Nat := 0)
  (_valid : Timestamp.ValidDatetime y m d h mi s us := by valid_datetime) : Timestamp :=
  ⟨Int64.ofInt (daysOf y m d * dayUs + ((h * 3600 + mi * 60 + s) * 1000000 + us : Nat))⟩
```

Duração dos intervalos de `truncate`: `.h 1` é o `"1h"` do polars, `.mo 3` é `"3mo"`.

```lean
inductive Every where
  | us (n : Nat) | ms (n : Nat) | s (n : Nat) | m (n : Nat) | h (n : Nat) | d (n : Nat) | w (n : Nat)
  | mo (n : Nat) | q (n : Nat) | y (n : Nat)
  deriving DecidableEq, Repr
```

Intervalos de tamanho fixo: (tamanho, origem), em microssegundos. As semanas começam na
segunda-feira: a origem é 1970-01-05.

```lean
def Timestamp.Every.fixed? : Timestamp.Every → Option (Int × Int)
  | us n => some (n, 0)
  | ms n => some (n * 1000, 0)
  | s n => some (n * 1000000, 0)
  | m n => some (n * 60000000, 0)
  | h n => some (n * 3600000000, 0)
  | d n => some (n * dayUs, 0)
  | w n => some (n * (7 * dayUs), 4 * dayUs)
  | mo _ | q _ | y _ => none
```

Intervalos de calendário, em meses (contados a partir de 1970-01).

```lean
def Timestamp.Every.months : Timestamp.Every → Nat
  | mo n => n
  | q n => 3 * n
  | y n => 12 * n
  | _ => 0
```

Início do intervalo que contém `t`. `none` só se o início não couber em `Int64` (antes do
ano −290 000). Com duração zero devolve `t`, como o polars.

```lean
def Timestamp.truncate (e : Timestamp.Every) (t : Timestamp) : Option Timestamp :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo t.micros.toInt len origin
    | none =>
      if e.months = 0 then t.micros.toInt else
      let (y, m, _) := civil t.days
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1 * dayUs
```

Os tipos que têm `.dt`, e o espaço de nomes de cada um: `DtExpr` para `timestamp` e `DateExpr` para `date`.

```lean
class DtT (t : DType) (Ns : outParam (Schema → Type)) where
  ns : {σ : Schema} → Expr σ t → Ns σ
```

Minuto da hora, 0 a 59.

```lean
def Timestamp.minute (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 60000000 % 60)
```

Segundo do minuto, 0 a 59.

```lean
def Timestamp.second (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 1000000 % 60)
```

Milissegundos desde o começo do segundo, 0 a 999.

```lean
def Timestamp.millisecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 1000 % 1000)
```

Microssegundos desde o começo do segundo, 0 a 999999.

```lean
def Timestamp.microsecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt % 1000000)
```

Nanossegundos desde o começo do segundo, 0 a 999999000.

```lean
def Timestamp.nanosecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt % 1000000 * 1000)
```

Trimestre, 1 a 4.

```lean
def Timestamp.quarter (t : Timestamp) : Int32 := Int32.ofInt (((civil t.days).2.1 + 2) / 3 : Nat)
```

Dia do ano, 1 a 366.

```lean
def Timestamp.ordinalDay (t : Timestamp) : Int32 := Int32.ofInt (t.days - daysOf (civil t.days).1 1 1 + 1)
```

Dias inteiros de `b` até `a`, na direção do zero: um dia e meio dá 1, e um dia e meio para trás, -1.

```lean
def Timestamp.totalDays (a b : Timestamp) : Int64 := (a.micros - b.micros) / 86400000000
```

Ano do calendário gregoriano.

```lean
def Date.year (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).1
```

Mês do ano, 1 a 12.

```lean
def Date.month (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).2.1
```

Dia do mês, 1 a 31.

```lean
def Date.day (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).2.2
```

Dia da semana, de 1 (segunda) a 7 (domingo).

```lean
def Date.weekday (d : Date) : Int32 := Int32.ofInt ((d.days.toInt + 3) % 7 + 1)
```

Trimestre, 1 a 4.

```lean
def Date.quarter (d : Date) : Int32 := Int32.ofInt (((civil d.days.toInt).2.1 + 2) / 3 : Nat)
```

Dia do ano, 1 a 366.

```lean
def Date.ordinalDay (d : Date) : Int32 := Int32.ofInt (d.days.toInt - daysOf (civil d.days.toInt).1 1 1 + 1)
```

Data a partir do número de dias; `none` se não couber em `Int32`.

```lean
def Date.ofInt? (x : Int) : Option Date :=
  if -2147483648 ≤ x ∧ x ≤ 2147483647 then some ⟨Int32.ofInt x⟩ else none
```

`pl.date(y, m, d)`, para literais: `lit (Date.ymd 2023 1 31)`. Uma data que não existe é erro de **compilação**.

```lean
def Date.ymd (y : Int) (m d : Nat)
  (_valid : Timestamp.ValidDatetime y m d 0 0 0 0 := by valid_datetime) : Date :=
  ⟨Int32.ofInt (daysOf y m d)⟩
```

A meia-noite do dia; `none` se não couber em `Int64` (anos além de ±290 000).

```lean
def Date.toTimestamp (d : Date) : Option Timestamp := Timestamp.ofInt? (d.days.toInt * dayUs)
```

Começo do intervalo que contém o dia. Intervalos menores que um dia não mudam nada.

```lean
def Date.truncate (e : Timestamp.Every) (d : Date) : Option Date :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo (d.days.toInt * dayUs) len origin / dayUs
    | none =>
      if e.months = 0 then d.days.toInt else
      let (y, m, _) := civil d.days.toInt
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1
```

O dia do instante. Sempre cabe em `Int32`.

```lean
def Timestamp.date (t : Timestamp) : Date := ⟨Int32.ofInt t.days⟩

instance instCastTTimestampDate : CastT DType.timestamp DType.date where
  cast t := some (Timestamp.date t)
  -- de fora, provas e versões rápidas: castK

instance instCastTDateTimestamp : CastT DType.date DType.timestamp where
  cast := Date.toTimestamp
```

Dias inteiros desde 1970-01-01 (arredonda para baixo, também antes de 1970).

```lean
def Instant.days {u : TimeUnit} (t : Instant u) : Int := t.ticks.toInt / (86400 * u.perSec)
```

Ano do calendário gregoriano.

```lean
def Instant.year {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (civil t.days).1
```

Mês do ano, 1 a 12.

```lean
def Instant.month {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (civil t.days).2.1
```

Dia do mês, 1 a 31.

```lean
def Instant.day {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (civil t.days).2.2
```

Dia da semana, de 1 (segunda) a 7 (domingo).

```lean
def Instant.weekday {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt ((t.days + 3) % 7 + 1)
```

Trimestre, 1 a 4.

```lean
def Instant.quarter {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (((civil t.days).2.1 + 2) / 3 : Nat)
```

Dia do ano, 1 a 366.

```lean
def Instant.ordinalDay {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.days - daysOf (civil t.days).1 1 1 + 1)
```

Hora do dia, 0 a 23.

```lean
def Instant.hour {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / (3600 * u.perSec) % 24)
```

Minuto da hora, 0 a 59.

```lean
def Instant.minute {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / (60 * u.perSec) % 60)
```

Segundo do minuto, 0 a 59.

```lean
def Instant.second {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / u.perSec % 60)
```

A fração do segundo, em partes de `1/k` de segundo.

```lean
def Instant.frac {u : TimeUnit} (k : Int) (t : Instant u) : Int := t.ticks.toInt % u.perSec * k / u.perSec
```

Milissegundos desde o começo do segundo, 0 a 999.

```lean
def Instant.millisecond {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000)
```

Microssegundos desde o começo do segundo, 0 a 999999.

```lean
def Instant.microsecond {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000000)
```

Nanossegundos desde o começo do segundo, 0 a 999999999.

```lean
def Instant.nanosecond {u : TimeUnit} (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000000000)
```

Instante a partir do número de unidades; `none` se não couber em `Int64`.

```lean
def Instant.ofInt? {u : TimeUnit} (x : Int) : Option (Instant u) :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some ⟨Int64.ofInt x⟩ else none
```

O dia do instante. `none` só em milissegundos, além do ano 5 milhões: em nanossegundos sempre há (`date_ns`).

```lean
def Instant.date {u : TimeUnit} (t : Instant u) : Option Date := Date.ofInt? t.days
```

A meia-noite do dia; `none` se não couber (em nanossegundos, fora de 1677 a 2262).

```lean
def Instant.ofDate {u : TimeUnit} (d : Date) : Option (Instant u) := ofInt? (d.days.toInt * (86400 * u.perSec))
```

Começo do intervalo que contém `t`. Os intervalos são contados na unidade da coluna: `.us 1` não muda um `timestampMs`, e `.us 1500`
vale 1 ms, como no polars. `none` só se o começo não couber em `Int64`.

```lean
def Instant.truncate {u : TimeUnit} (e : Timestamp.Every) (t : Instant u) : Option (Instant u) :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo t.ticks.toInt (len * u.perSec / 1000000) (origin * u.perSec / 1000000)
    | none =>
      if e.months = 0 then t.ticks.toInt else
      let (y, m, _) := civil t.days
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1 * (86400 * u.perSec)
```

Unidades em um dia.

```lean
def Instant.perDay : TimeUnit → Int64
  | .ms => 86400000
  | .ns => 86400000000000
```

Dias inteiros de `b` até `a`, na direção do zero.

```lean
def Instant.totalDays {u : TimeUnit} (a b : Instant u) : Int64 := (a.ticks - b.ticks) / perDay u
```

`pl.datetime(…)` em milissegundos, para literais: `lit (TimestampMs.datetime 2023 1 31)`. Uma data que não existe é erro de
**compilação**.

```lean
def TimestampMs.datetime (y : Int) (m d : Nat) (h mi s ms : Nat := 0)
  (_valid : Timestamp.ValidDatetime y m d h mi s 0 ∧ ms < 1000 := by valid_datetime) : TimestampMs :=
  ⟨Int64.ofInt (Timestamp.daysOf y m d * 86400000 + ((h * 3600 + mi * 60 + s) * 1000 + ms : Nat))⟩
```

`pl.datetime(…)` em nanossegundos, para literais, de 1678 a 2261.

```lean
def TimestampNs.datetime (y : Int) (m d : Nat) (h mi s ns : Nat := 0)
  (_valid : Timestamp.ValidDatetime y m d h mi s 0 ∧ ns < 1000000000 ∧ 1678 ≤ y ∧ y ≤ 2261 := by
    valid_datetime) :
  TimestampNs :=
  ⟨Int64.ofInt (Timestamp.daysOf y m d * 86400000000000 + ((h * 3600 + mi * 60 + s) * 1000000000 + ns : Nat))⟩
```

Os tipos de instante: quantas unidades há num segundo e como se lê e se faz um valor.

```lean
class Stamp (t : DType) where
  perSec : Int
  ticks : t.Val → Int64
  make : Int64 → t.Val
  ticks_make : ∀ x, ticks (make x) = x
  make_ticks : ∀ x, make (ticks x) = x

instance instStampTimestamp : Stamp DType.timestamp := ⟨1000000, Timestamp.micros, Timestamp.mk, fun _ => rfl, fun _ => rfl⟩
instance instStampTimestampMs : Stamp DType.timestampMs := ⟨1000, Instant.ticks, Instant.mk, fun _ => rfl, fun _ => rfl⟩
instance instStampTimestampNs : Stamp DType.timestampNs := ⟨1000000000, Instant.ticks, Instant.mk, fun _ => rfl, fun _ => rfl⟩
```

O mesmo instante na unidade de `u`, arredondado para baixo; `none` se não couber em `Int64`. É o que `cast` faz.

```lean
def Stamp.conv (t u : DType) [Stamp t] [Stamp u] (x : t.Val) : Option u.Val :=
  let y := (ticks x).toInt * perSec u / perSec t
  if -9223372036854775808 ≤ y ∧ y ≤ 9223372036854775807 then some (make (Int64.ofInt y)) else none

instance instCastTTimestampNsTimestamp : CastT DType.timestampNs DType.timestamp := ⟨Stamp.conv _ _, Stamp.downK .timestampNs .timestamp 1000 (‹prova›) (‹prova›) (‹prova›)⟩
instance instCastTTimestampNsTimestampMs : CastT DType.timestampNs DType.timestampMs := ⟨Stamp.conv _ _, Stamp.downK .timestampNs .timestampMs 1000000 (‹prova›) (‹prova›) (‹prova›)⟩
instance instCastTTimestampTimestampMs : CastT DType.timestamp DType.timestampMs := ⟨Stamp.conv _ _, Stamp.downK .timestamp .timestampMs 1000 (‹prova›) (‹prova›) (‹prova›)⟩
instance instCastTTimestampMsTimestamp : CastT DType.timestampMs DType.timestamp :=
  ⟨Stamp.conv _ _, Stamp.upK .timestampMs .timestamp 1000 9223372036854775 (‹prova›) (‹prova›) (‹prova›)⟩

instance instCastTTimestampTimestampNs : CastT DType.timestamp DType.timestampNs :=
  ⟨Stamp.conv _ _, Stamp.upK .timestamp .timestampNs 1000 9223372036854775 (‹prova›) (‹prova›) (‹prova›)⟩

instance instCastTTimestampMsTimestampNs : CastT DType.timestampMs DType.timestampNs :=
  ⟨Stamp.conv _ _, Stamp.upK .timestampMs .timestampNs 1000000 9223372036854 (‹prova›) (‹prova›) (‹prova›)⟩
```

As partes de um instante que são `int32`.

```lean
inductive Instant.Part where
  | year | quarter | month | day | ordinalDay | weekday | hour | minute | second | millisecond | microsecond | nanosecond

def Instant.Part.of {u : TimeUnit} : Instant.Part → Instant u → Int32
  | .year => Instant.year | .quarter => Instant.quarter | .month => Instant.month | .day => Instant.day
  | .ordinalDay => Instant.ordinalDay | .weekday => Instant.weekday | .hour => Instant.hour | .minute => Instant.minute
  | .second => Instant.second | .millisecond => Instant.millisecond | .microsecond => Instant.microsecond | .nanosecond => Instant.nanosecond

instance instCastTTimestampMsDate : CastT DType.timestampMs DType.date := ⟨Instant.date, InstantKern.dateMs⟩
instance instCastTTimestampNsDate : CastT DType.timestampNs DType.date := ⟨Instant.date, InstantKern.dateNs⟩
instance instCastTDateTimestampMs : CastT DType.date DType.timestampMs where
  cast := Instant.ofDate

instance instCastTDateTimestampNs : CastT DType.date DType.timestampNs where
  cast := Instant.ofDate
```

As colunas de instante em `ms` e `ns`, com as versões por coluna do `.dt`.

```lean
class InstantT (t : DType) (u : outParam TimeUnit) where
  get : t.Val → Instant u
  put : Instant u → t.Val
  partK : (p : Instant.Part) → Kern1 (t := t) (u := .int32) (fun x => some (p.of (get x)))
  dateK : Kern1 (t := t) (u := .date) (fun x => (get x).date)
  truncateK : (e : Timestamp.Every) → Kern1 (t := t) (u := t) (fun x => ((get x).truncate e).map put)
  totalDaysK : Kern2 (t := t) (u := t) (v := .int64) (fun a b => some (Instant.totalDays (get a) (get b)))

instance instInstantTTimestampMsMs : InstantT DType.timestampMs TimeUnit.ms where
  get := id
  put := id
  -- de fora, provas e versões rápidas: partK, dateK, truncateK, totalDaysK

instance instInstantTTimestampNsNs : InstantT DType.timestampNs TimeUnit.ns where
  get := id
  put := id
  -- de fora, provas e versões rápidas: partK, dateK, truncateK, totalDaysK
```

Hora do dia a partir dos nanossegundos; `none` se não está entre 00:00:00 e 23:59:59.999999999.

```lean
def Time.ofInt? (x : Int64) : Option Time := if x < 0 || 86399999999999 < x then none else some ⟨x⟩
```

`pl.time(h, m, s)`, para literais: `lit (Time.hms 9 30 0)`. Uma hora que não existe (`hms 24 0 0`) é erro de **compilação**.

```lean
def Time.hms (h m s : Nat) (ns : Nat := 0)
  (_valid : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000 := by valid_datetime) : Time :=
  ⟨Int64.ofNat ((h * 3600 + m * 60 + s) * 1000000000 + ns)⟩
```

A mesma hora no dia 1970-01-01. As partes da hora são as deste instante.

```lean
def Time.onEpoch (t : Time) : TimestampNs := ⟨t.nanos⟩
```

Hora, 0 a 23.

```lean
def Time.hour (t : Time) : Int32 := t.onEpoch.hour
```

Minuto da hora, 0 a 59.

```lean
def Time.minute (t : Time) : Int32 := t.onEpoch.minute
```

Segundo do minuto, 0 a 59.

```lean
def Time.second (t : Time) : Int32 := t.onEpoch.second
```

Milissegundos desde o começo do segundo, 0 a 999.

```lean
def Time.millisecond (t : Time) : Int32 := t.onEpoch.millisecond
```

Microssegundos desde o começo do segundo, 0 a 999999.

```lean
def Time.microsecond (t : Time) : Int32 := t.onEpoch.microsecond
```

Nanossegundos desde o começo do segundo, 0 a 999999999.

```lean
def Time.nanosecond (t : Time) : Int32 := t.onEpoch.nanosecond
```

A hora do dia de um instante.

```lean
def Stamp.time {t : DType} [Stamp t] (x : t.Val) : Time := ⟨Int64.ofInt ((ticks x).toInt % (86400 * perSec t) * (1000000000 / perSec t))⟩
```

O instante com o dia `d` e a hora `h`, na unidade de `u`, arredondado para baixo; `none` se não couber em `Int64`.

```lean
def Stamp.combine (u : DType) [Stamp u] (d : Date) (h : Time) : Option u.Val :=
  let y := (d.days.toInt * 86400000000000 + h.nanos.toInt) * perSec u / 1000000000
  if -9223372036854775808 ≤ y ∧ y ≤ 9223372036854775807 then some (make (Int64.ofInt y)) else none

instance instCastTTimestampTime : CastT DType.timestamp DType.time := ⟨fun x => some (Stamp.time x), Stamp.timeK .timestamp 86400000000 1000 (‹prova›) (‹prova›) (‹prova›)⟩
instance instCastTTimestampMsTime : CastT DType.timestampMs DType.time := ⟨fun x => some (Stamp.time x), Stamp.timeK .timestampMs 86400000 1000000 (‹prova›) (‹prova›) (‹prova›)⟩
instance instCastTTimestampNsTime : CastT DType.timestampNs DType.time :=
  ⟨fun x => some (Stamp.time x), Stamp.timeK .timestampNs 86400000000000 1 (‹prova›) (‹prova›) (‹prova›)⟩

instance instCastTTimeInt64 : CastT DType.time DType.int64 where
  cast t := some (Time.nanos t)
  -- de fora, provas e versões rápidas: castK

instance instCastTInt64Time : CastT DType.int64 DType.time where
  cast := Time.ofInt?
  -- de fora, provas e versões rápidas: castK
```

As partes de uma hora.

```lean
inductive Time.Part where
  | hour | minute | second | millisecond | microsecond | nanosecond

def Time.Part.of : Time.Part → Time → Int32
  | .hour => Time.hour | .minute => Time.minute | .second => Time.second | .millisecond => Time.millisecond
  | .microsecond => Time.microsecond | .nanosecond => Time.nanosecond
```

Os instantes com `cast .time`.

```lean
class TimeT (t : DType) extends Stamp t where
  timeK : Kern1 (t := t) (u := .time) (fun x => some (Stamp.time x))

instance instTimeTTimestampMs : TimeT DType.timestampMs := ⟨CastT.castK (t := .timestampMs) (u := .time)⟩
instance instTimeTTimestampNs : TimeT DType.timestampNs := ⟨CastT.castK (t := .timestampNs) (u := .time)⟩
```

Elementos de cada chave, na ordem.

```lean
def groupMap {α L : Type} [BEq L] [Hashable L] (key : α → L) (xs : List α) : Std.HashMap L (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅
```

As linhas do frame, numeradas.

```lean
def DataFrame.rowsIdx {σ : Schema} (df : DataFrame σ) : List (Row σ × Nat) := df.toRows.zipIdx
```

`g x y` entre cada valor `x` e o valor `y` que está `n` posições antes; nulo se faltar um dos dois.

```lean
def diffList {α β : Type} (g : α → α → Option β) (n : Int) (xs : List (Option α)) : List (Option β) :=
  List.zipWith (fun a b => match a, b with | some x, some y => g x y | _, _ => none) xs (shiftList n xs)
```

Uma passada com estado: `step` junta cada valor ao estado, e `out` dá o resultado da posição.

```lean
def scanGoL {α β S : Type} (step : S → Option α → S) (out : S → Option α → Option β) :
  S → List (Option α) → Array (Option β) → Array (Option β)
  | _, [], r => r
  | s, o :: xs, r => let s := step s o; scanGoL step out s xs (r.push (out s o))
```

`scanGoL` como lista.

```lean
def scanList {α β S : Type} (step : S → Option α → S) (out : S → Option α → Option β) (s : S)
  (xs : List (Option α)) : List (Option β) :=
  (scanGoL step out s xs #[]).toList
```

O escolhido entre o de antes e o novo: `better a x` diz se `x` toma o lugar de `a`. Nulo não toma.

```lean
def pick {α : Type} (better : α → α → Bool) : Option α → Option α → Option α
  | a, none => a
  | none, some x => some x
  | some a, some x => if better a x then some x else some a
```

O valor escolhido até cada posição. Com `keep`, onde a entrada é nula o resultado é nulo.

```lean
def pickList {α : Type} (better : α → α → Bool) (keep : Bool) (xs : List (Option α)) : List (Option α) :=
  scanList (pick better) (fun s o => if keep && o.isNone then none else s) none xs
```

Quantos valores não nulos até cada posição.

```lean
def countList {α : Type} (xs : List (Option α)) : List (Option Int64) :=
  scanList (fun (s : Int64) o => if o.isSome then s + 1 else s) (fun s _ => some s) 0 xs
```

`x` toma o lugar de `a` como máximo: não é menor, e `NaN` só vale se não há outro. No empate fica o último, como no polars.

```lean
def OrdT.maxBetter {t : DType} [OrdT t] (a x : t.Val) : Bool := isNaN a || (!lt x a && !isNaN x)
```

O mesmo para o mínimo.

```lean
def OrdT.minBetter {t : DType} [OrdT t] (a x : t.Val) : Bool := isNaN a || (!lt a x && !isNaN x)
```

O kernel com um laço por tipo.

```lean
class CumPickT (t : DType) [OrdT t] where
  maxK : WinKern (t := t) (u := t) (fun vs => pickList OrdT.maxBetter true (vs.map (·.1)))
  minK : WinKern (t := t) (u := t) (fun vs => pickList OrdT.minBetter true (vs.map (·.1)))

instance instCumPickTBool : CumPickT DType.bool := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTInt32 : CumPickT DType.int32 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTInt64 : CumPickT DType.int64 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTInt8 : CumPickT DType.int8 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTInt16 : CumPickT DType.int16 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTUint8 : CumPickT DType.uint8 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTUint16 : CumPickT DType.uint16 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTUint32 : CumPickT DType.uint32 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTUint64 : CumPickT DType.uint64 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTFloat64 : CumPickT DType.float64 where
  -- de fora, provas e versões rápidas: maxK, minK

instance instCumPickTFloat32 : CumPickT DType.float32 where
  -- de fora, provas e versões rápidas: maxK, minK

instance instCumPickTUtf8 : CumPickT DType.utf8 := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTTimestamp : CumPickT DType.timestamp := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTDate : CumPickT DType.date := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTTimestampMs : CumPickT DType.timestampMs := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTTimestampNs : CumPickT DType.timestampNs := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTTime : CumPickT DType.time := ⟨.pickK _ _, .pickK _ _⟩
instance instCumPickTDecimal {p s : Nat} {ok : Decimal.Ok p s} : CumPickT (DType.decimal p s ok) := ⟨.pickK _ _, .pickK _ _⟩
```

Uma janela de passada, do começo ou do fim.

```lean
def Expr.scanWin {σ : Schema} {t u : DType} (e : Expr σ t) (nome : String)
  (g : List (Option t.Val) → List (Option u.Val))
  (hg : ∀ (xs : List (Option t.Val)), (g xs).length = xs.length)
  (K : WinKern fun vs => g (List.map (fun x => x.fst) vs)) (reverse : Bool) : WinExpr σ u :=
  match reverse with
  | false => { name := nome, e, f := fun vs => g (vs.map (·.1)), P := .nil,  }
  | true => { name := nome ++ "[reverse]", e, f := fun vs => (g (vs.map (·.1)).reverse).reverse, P := .nil, kern := some (K.rev hg) }
  -- de fora, provas e versões rápidas: kern
```

Na posição `i`: os valores não nulos das últimas `w` posições, **do mais novo para o mais velho**, e a conta `agg` sobre eles;
nulo se forem menos que `m`.

```lean
def rollList {α β : Type} (agg : List α → Option β) (w m : Nat) (xs : List (Option α)) : List (Option β) :=
  scanList (fun s o => (o :: s).take w) (fun s _ => let vs := s.filterMap id; if vs.length < m then none else agg vs) [] xs
```

Soma; `0` sem nenhum valor.

```lean
def rollSum {t : DType} [NumT t] (vs : List t.Val) : Option t.Val := some (vs.foldl NumT.add NumT.zero)
```

Média; nula sem nenhum valor.

```lean
def rollMean (vs : List Float) : Option Float := if vs.isEmpty then none else some (vs.foldl (· + ·) 0 / vs.length.toFloat)
```

O melhor valor por `better`, do mais novo para o mais velho; nulo sem nenhum valor.

```lean
def rollBest {α : Type} (better : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun a x => if better a x then x else a) x)
```

Maior, com `NaN` acima de todos, como em `rolling_max`.

```lean
def OrdT.rollMax {t : DType} [OrdT t] (a x : t.Val) : Bool := lt a x
```

Menor, mas `NaN` se houver algum na janela, como em `rolling_min`.

```lean
def OrdT.rollMin {t : DType} [OrdT t] (a x : t.Val) : Bool := !isNaN a && (isNaN x || lt x a)
```

Os kernels de cada tipo.

```lean
class RollSumT (t : DType) [NumT t] where
  sumK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList rollSum w m (vs.map (·.1)))

instance instRollSumTInt64 : RollSumT DType.int64 := ⟨RollK.sumKInt64⟩
instance instRollSumTInt32 : RollSumT DType.int32 := ⟨RollK.sumKInt32⟩
instance instRollSumTUint32 : RollSumT DType.uint32 := ⟨RollK.sumKUInt32⟩
instance instRollSumTUint64 : RollSumT DType.uint64 := ⟨RollK.sumKUInt64⟩
instance instRollSumTFloat64 : RollSumT DType.float64 := ⟨RollK.sumKFloat64⟩

class RollBestT (t : DType) [OrdT t] where
  maxK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1)))
  minK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1)))

instance instRollBestTInt64 : RollBestT DType.int64 := ⟨RollK.maxKInt64, RollK.minKInt64⟩
instance instRollBestTInt32 : RollBestT DType.int32 := ⟨RollK.maxKInt32, RollK.minKInt32⟩
instance instRollBestTFloat64 : RollBestT DType.float64 := ⟨RollK.maxKFloat64, RollK.minKFloat64⟩
instance instRollBestTFloat32 : RollBestT DType.float32 := ⟨RollK.maxKFloat32, RollK.minKFloat32⟩
instance instRollBestTInt8 : RollBestT DType.int8 := ⟨RollK.maxKInt8, RollK.minKInt8⟩
instance instRollBestTInt16 : RollBestT DType.int16 := ⟨RollK.maxKInt16, RollK.minKInt16⟩
instance instRollBestTUint8 : RollBestT DType.uint8 := ⟨RollK.maxKUInt8, RollK.minKUInt8⟩
instance instRollBestTUint16 : RollBestT DType.uint16 := ⟨RollK.maxKUInt16, RollK.minKUInt16⟩
instance instRollBestTUint32 : RollBestT DType.uint32 := ⟨RollK.maxKUInt32, RollK.minKUInt32⟩
instance instRollBestTUint64 : RollBestT DType.uint64 := ⟨RollK.maxKUInt64, RollK.minKUInt64⟩
```

O que fazer com empates.

```lean
inductive RankMethod where
  /-- todos recebem o menor posto do empate -/
  | min
  /-- todos recebem o maior posto do empate -/
  | max
  /-- como `min`, mas o próximo valor recebe o posto seguinte, sem buracos -/
  | dense
  /-- postos distintos, na ordem das linhas -/
  | ordinal
  deriving DecidableEq, Repr
```

Os valores não nulos, com as posições.

```lean
def nonNullPos {α : Type} (vs : List (Option α × Nat)) : List (α × Nat) := vs.filterMap fun v => v.1.map fun x => (x, v.2)
```

**Referência**: o posto do valor `x` da posição `i`, por contagem dos valores não nulos.

```lean
def rankSpec {α : Type} [BEq α] (lt : α → α → Bool) (m : RankMethod) (vs : List (Option α × Nat)) (x : α)
  (i : Nat) : Nat :=
  let ps := nonNullPos vs
  match m with
  | .min => ps.countP (fun q => lt q.1 x) + 1
  | .max => ps.countP (fun q => !lt x q.1)
  | .dense => (distinct (ps.map (·.1))).countP (fun y => lt y x) + 1
  | .ordinal => ps.countP (fun q => lt q.1 x || (!lt x q.1 && decide (q.2 < i))) + 1
```

A ordem de um tipo, ou a contrária.

```lean
def ordLt (t : DType) [OrdT t] (descending : Bool) (a b : t.Val) : Bool :=
  if descending then OrdT.lt b a else OrdT.lt a b
```

