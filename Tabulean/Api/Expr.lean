import Tabulean.Api.Core
import Tabulean.Proof.FloatOrder

/-! # Expressões tipadas (modelo polars)

`Expr σ t` é uma expressão sobre linhas de schema `σ` que produz valores de tipo `t`
(possivelmente nulos). É uma **árvore** com **denotação** `Expr.eval : Expr σ t → Row σ → Option t.Val`.

Semântica de nulos (a do polars):
* aritmética, comparação e funções elemento a elemento propagam nulo;
* `&&&`/`|||` usam lógica de Kleene (`null &&& false = false`, `null ||| true = true`);
* `filter` mantém só as linhas em que o predicado é `some true` (nulo conta como falso);
* `when c then a otherwise b` escolhe `b` quando `c` é nulo.

Avaliação vetorizada: `Expr.evalFn e df : Fin n → Option t.Val` lê das colunas (sem montar
linhas) e `Expr.evalCol e df : Column t n` materializa. Especificações:
`evalFn_eq : e.evalFn df i = e.eval (df.row i)` e
`get_evalCol : (e.evalCol df).get i = e.evalM (df.row i)`.

**Ponto de ligação** com os kernels rápidos: `evalCol` é a única função a substituir; o contrato
é `get_evalCol`. -/

namespace Tabulean

/-! ## Classes por tipo (sem `match` exaustivo sobre `DType`) -/

/-- Tipos numéricos. -/
class NumT (t : DType) where
  add : t.Val → t.Val → t.Val
  sub : t.Val → t.Val → t.Val
  mul : t.Val → t.Val → t.Val
  neg : t.Val → t.Val
  zero : t.Val
  ofNat : Nat → t.Val
  toFloat : t.Val → Float

instance : NumT .int32 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int32.ofNat n
  toFloat x := Float.ofInt x.toInt

instance : NumT .int64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int64.ofNat n
  toFloat x := Float.ofInt x.toInt

instance : NumT .float64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Float.ofNat n
  toFloat x := x

/-- Tipos inteiros: divisão inteira e resto (divisor zero ↦ nulo, como no polars). -/
class IntT (t : DType) where
  div : t.Val → t.Val → Option t.Val
  mod : t.Val → t.Val → Option t.Val

instance : IntT .int32 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)

instance : IntT .int64 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)

/-- `a < b` na ordem do tipo. Em floats é a do polars: `NaN` é igual a si mesmo e maior que todos os
outros valores; `-0.0` e `0.0` são iguais. Em textos, a dos códigos Unicode, que é a dos bytes. -/
def DType.ordLt : (t : DType) → t.Val → t.Val → Bool
  | .bool, a, b => !a && b
  | .int32, a, b => decide (a < b)
  | .int64, a, b => decide (a < b)
  | .float64, a, b => DType.floatLt a b
  | .float32, a, b => DType.float32Lt a b
  | .utf8, a, b => decide ((a : String) < b)
  | .timestamp, a, b => decide (a < b)

/-- É `NaN`? (só floats) -/
def DType.ordNaN : (t : DType) → t.Val → Bool
  | .float64, x => Float.isNaN x
  | .float32, x => Float32.isNaN x
  | _, _ => false

namespace DType

theorem ordLt_asymm : (t : DType) → {a b : t.Val} → t.ordLt a b = true → t.ordLt b a = false
  | .bool, a, b, h => by revert a b; decide
  | .int32, _, _, h => by
    simp only [ordLt, decide_eq_true_eq, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at *; omega
  | .int64, _, _, h | .timestamp, ⟨_⟩, ⟨_⟩, h => by
    simp only [ordLt, decide_eq_true_eq, decide_eq_false_iff_not] at *
    have h := Int64.lt_iff_toInt_lt.mp h
    intro k; have k := Int64.lt_iff_toInt_lt.mp k; omega
  | .float64, _, _, h => floatLt_asymm h
  | .float32, _, _, h => float32Lt_asymm h
  | .utf8, _, _, h => by
    simp only [ordLt, decide_eq_true_eq, decide_eq_false_iff_not] at *; exact Std.not_lt.mpr (Std.le_of_lt h)

/-- Transitividade de `≤`, na forma `¬ a < b → ¬ b < c → ¬ a < c`. -/
theorem ordLt_trans_false : (t : DType) → {a b c : t.Val} → t.ordLt a b = false → t.ordLt b c = false → t.ordLt a c = false
  | .bool, a, b, c, h1, h2 => by revert a b c; decide
  | .int32, _, _, _, h1, h2 => by simp only [ordLt, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at *; omega
  | .int64, _, _, _, h1, h2 | .timestamp, ⟨_⟩, ⟨_⟩, ⟨_⟩, h1, h2 => by
    simp only [ordLt, decide_eq_false_iff_not] at *
    have h1 := mt Int64.lt_iff_toInt_lt.mpr h1
    have h2 := mt Int64.lt_iff_toInt_lt.mpr h2
    intro k; have k := Int64.lt_iff_toInt_lt.mp k; omega
  | .float64, _, _, _, h1, h2 => floatLt_trans_false h1 h2
  | .float32, _, _, _, h1, h2 => float32Lt_trans_false h1 h2
  | .utf8, _, _, _, h1, h2 => by
    simp only [ordLt, decide_eq_false_iff_not] at *
    exact Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp h2) (Std.not_lt.mp h1))

/-- **A ordem é total a menos da igualdade da API**: nem menor nem maior é igual. -/
theorem beq_eq_ordLt : (t : DType) → (a b : t.Val) → (a == b) = (!t.ordLt a b && !t.ordLt b a)
  | .bool, a, b => by revert a b; decide
  | .int32, a, b => by
    show decide (a = b) = _
    rw [Bool.eq_iff_iff]
    simp only [ordLt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int32.lt_iff_toInt_lt,
      ← Int32.toInt_inj]
    omega
  | .int64, a, b => int64 a b
  | .float64, a, b => floatEq_eq a b
  | .float32, a, b => float32Eq_eq a b
  | .utf8, a, b => by
    show decide ((a : String) = b) = _
    rw [Bool.eq_iff_iff]
    simp only [ordLt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro rfl; exact ⟨Std.lt_irrefl, Std.lt_irrefl⟩
    · intro h; exact Std.le_antisymm (Std.not_lt.mp h.2) (Std.not_lt.mp h.1)
  | .timestamp, ⟨a⟩, ⟨b⟩ => int64 a b
where
  int64 (a b : Int64) : decide (a = b) = (!decide (a < b) && !decide (b < a)) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int64.lt_iff_toInt_lt,
      ← Int64.toInt_inj]
    omega

end DType

/-- Tipos ordenados: `<` e `≤` em execução. Há **uma só ordem por tipo**, a de `DType.ordLt`, que é total a
menos da igualdade da API. Vale em `<`, `<=`, `>`, `>=`, `isBetween` e `sort`. `min` e `max` só dão
`NaN` quando não há outro valor (`isNaN`). -/
class OrdT (t : DType) where
  lt : t.Val → t.Val → Bool
  le : t.Val → t.Val → Bool
  isNaN : t.Val → Bool := fun _ => false
  lt_eq : ∀ a b, lt a b = t.ordLt a b := by intros; rfl
  le_eq : ∀ a b, le a b = !t.ordLt b a
  isNaN_eq : ∀ a, isNaN a = t.ordNaN a := by intros; rfl

theorem OrdT.asymm {t : DType} [OrdT t] {a b : t.Val} (h : lt a b = true) : lt b a = false := by
  rw [lt_eq] at *; exact t.ordLt_asymm h

theorem OrdT.trans_false {t : DType} [OrdT t] {a b c : t.Val} (h1 : lt a b = false) (h2 : lt b c = false) :
    lt a c = false := by
  rw [lt_eq] at *; exact t.ordLt_trans_false h1 h2

instance : OrdT .bool where
  lt a b := !a && b
  le a b := !a || b
  le_eq := by decide

instance : OrdT .int32 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int32.not_lt]

instance : OrdT .int64 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int64.not_lt]

instance : OrdT .float64 where
  lt := DType.floatLt
  le := DType.floatLe
  isNaN x := Float.isNaN x
  le_eq := DType.floatLe_eq

instance : OrdT .float32 where
  lt := DType.float32Lt
  le := DType.float32Le
  isNaN x := Float32.isNaN x
  le_eq := DType.float32Le_eq

instance : OrdT .utf8 where
  lt a b := decide ((a : String) < b)
  le a b := !(decide ((b : String) < a))
  le_eq _ _ := rfl

instance : OrdT .timestamp where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.micros b.micros

/-- Conversão de tipo (não estrita, como `cast(strict=False)` do polars: falha ↦ nulo). -/
class CastT (t u : DType) where
  cast : t.Val → Option u.Val

instance (priority := low) CastT.refl {t : DType} : CastT t t := ⟨some⟩
instance : CastT .int32 .int64 := ⟨fun x => some x.toInt64⟩
instance : CastT .int64 .int32 := ⟨fun x => if x.toInt < -2147483648 || x.toInt > 2147483647 then none else some x.toInt32⟩
instance : CastT .int32 .float64 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : CastT .int64 .float64 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : CastT .float64 .int64 :=
  ⟨fun x => if x.isNaN || x.isInf || x ≥ 9.2233720368547758e18 || x < -9.2233720368547758e18 then none
            else some x.toInt64⟩
instance : CastT .bool .int64 := ⟨fun b => some (if b then 1 else 0)⟩
instance : CastT .bool .int32 := ⟨fun b => some (if b then 1 else 0)⟩
instance : CastT .int64 .bool := ⟨fun x => some (x != 0)⟩
instance : CastT .int32 .bool := ⟨fun x => some (x != 0)⟩

/-- Tipo Lean ↦ `DType`, para `lit`. -/
class LitT (α : Type) (t : outParam DType) where
  toVal : α → t.Val

instance : LitT Bool .bool := ⟨id⟩
instance : LitT Int32 .int32 := ⟨id⟩
instance : LitT Int64 .int64 := ⟨id⟩
instance : LitT Float .float64 := ⟨id⟩
instance : LitT String .utf8 := ⟨id⟩
instance : LitT Float32 .float32 := ⟨id⟩
instance : LitT Timestamp .timestamp := ⟨id⟩

/-! ## A árvore -/

/-- As comparações que o otimizador sabe ler. -/
inductive CmpOp where
  | eq | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- O resultado da comparação, na ordem do tipo (`DType.ordLt`). -/
def CmpOp.run (op : CmpOp) (t : DType) (a b : t.Val) : Bool :=
  match op with
  | .eq => a == b
  | .lt => t.ordLt a b
  | .le => !t.ordLt b a
  | .gt => t.ordLt b a
  | .ge => !t.ordLt a b

/-- Expressão tipada sobre linhas de schema `σ`. -/
inductive Expr (σ : Schema) : DType → Type where
  /-- Coluna (por posição; o nome vem do schema). -/
  | col {t : DType} (ix : Idx σ t) : Expr σ t
  /-- Literal (possivelmente nulo). -/
  | lit {t : DType} (v : Option t.Val) : Expr σ t
  /-- Função elemento a elemento; nulo ↦ nulo; `f` pode produzir nulo. -/
  | map {t u : DType} (name : String) (f : t.Val → Option u.Val) (a : Expr σ t) : Expr σ u
  /-- Função binária elemento a elemento; nulo se algum lado for nulo. -/
  | zip {t u v : DType} (name : String) (f : t.Val → u.Val → Option v.Val) (a : Expr σ t) (b : Expr σ u) : Expr σ v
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

namespace Expr
variable {σ : Schema} {t : DType}

/-- E de Kleene. -/
def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- OU de Kleene. -/
def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Aplicação binária com propagação de nulos. -/
@[inline] def lift2 {α β γ : Type} (f : α → β → Option γ) : Option α → Option β → Option γ
  | some x, some y => f x y
  | _, _ => none

/-- **Denotação** de uma expressão sobre uma linha. -/
def eval : {t : DType} → Expr σ t → Row σ → Option t.Val
  | _, .col ix, r => r.getIdx ix
  | _, .lit v, _ => v
  | _, .map _ f a, r => (a.eval r).bind f
  | _, .zip _ f a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .cmp _ _ f _ a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .and a b, r => kand (a.eval r) (b.eval r)
  | _, .or a b, r => kor (a.eval r) (b.eval r)
  | _, .isNull a, r => some (a.eval r).isNone
  | _, .fillNull a b, r => match a.eval r with
    | some x => some x
    | none => b.eval r
  | _, .cond c a b, r => if c.eval r = some true then a.eval r else b.eval r

/-- Predicado booleano associado (nulo ↦ falso), usado por `filter`. -/
def holds (e : Expr σ .bool) (r : Row σ) : Bool := e.eval r == some true

/-- Valor como fica *depois de materializado* numa coluna: colunas passam intactas (sem cópia);
os demais nós passam por `DType.canon` (identidade em runtime). -/
def evalM : {t : DType} → Expr σ t → Row σ → Option t.Val
  | _, .col ix, r => r.getIdx ix
  | t, e, r => (e.eval r).map t.canon

/-- Avaliação vetorizada de referência: lê das colunas, sem montar linhas. -/
def evalFn {t : DType} (e : Expr σ t) (df : DataFrame σ) : Fin df.nrows → Option t.Val :=
  match e with
  | .col ix => (df.cols.getIdx ix).get
  | .lit v => fun _ => v
  | .map _ f a => let fa := a.evalFn df; fun i => (fa i).bind f
  | .zip _ f a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => lift2 f (fa i) (fb i)
  | .cmp _ _ f _ a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => lift2 f (fa i) (fb i)
  | .and a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => kand (fa i) (fb i)
  | .or a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => kor (fa i) (fb i)
  | .isNull a => let fa := a.evalFn df; fun i => some (fa i).isNone
  | .fillNull a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => match fa i with
    | some x => some x
    | none => fb i
  | .cond c a b => let fc := c.evalFn df; let fa := a.evalFn df; let fb := b.evalFn df
      fun i => if fc i = some true then fa i else fb i

/-- **Especificação da avaliação vetorizada**: coincide com a denotação linha a linha. -/
@[simp] theorem evalFn_eq {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
    e.evalFn df i = e.eval (df.row i) := by
  induction e with
  | col ix => simp [evalFn, eval, DataFrame.row]
  | lit v => rfl
  | map _ f a ih => simp [evalFn, eval, ih]
  | zip _ f a b iha ihb => simp [evalFn, eval, iha, ihb]
  | cmp _ _ f _ a b iha ihb => simp [evalFn, eval, iha, ihb]
  | and a b iha ihb => simp [evalFn, eval, iha, ihb]
  | or a b iha ihb => simp [evalFn, eval, iha, ihb]
  | isNull a ih => simp [evalFn, eval, ih]
  | fillNull a b iha ihb => simp [evalFn, eval, iha, ihb]
  | cond c a b ihc iha ihb => simp [evalFn, eval, ihc, iha, ihb]

/-- Materializa a expressão numa coluna. Colunas passam sem cópia. -/
def evalCol {t : DType} (e : Expr σ t) (df : DataFrame σ) : Column t df.nrows :=
  match e with
  | .col ix => df.cols.getIdx ix
  | e => Column.ofFn df.nrows (e.evalFn df) df.small

/-- **Especificação de `evalCol`** (contrato dos kernels rápidos). -/
@[simp] theorem get_evalCol {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
    (e.evalCol df).get i = e.evalM (df.row i) := by
  cases e <;> simp [evalCol, evalM, DataFrame.row]

theorem evalM_eq_map_canon {t : DType} (e : Expr σ t) (r : Row σ) (h : ∀ x : t.Val, t.canon x = x) :
    e.evalM r = e.eval r := by
  have hc : t.canon = fun x => x := funext h
  cases e <;> simp [evalM, eval, hc]

/-! ## Transporte entre schemas (para o otimizador) -/

/-- Reescreve as colunas de `e : Expr ρ t` em colunas de `σ`, se todas tiverem imagem por `f`. -/
def lower {ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : {t : DType} → Expr ρ t → Option (Expr σ t)
  | _, .col ix => (f ix).map .col
  | _, .lit v => some (.lit v)
  | _, .map nm g a => (lower f a).map (.map nm g)
  | _, .zip nm g a b => do let a' ← lower f a; let b' ← lower f b; pure (.zip nm g a' b')
  | _, .cmp nm op g h a b => do let a' ← lower f a; let b' ← lower f b; pure (.cmp nm op g h a' b')
  | _, .and a b => do let a' ← lower f a; let b' ← lower f b; pure (.and a' b')
  | _, .or a b => do let a' ← lower f a; let b' ← lower f b; pure (.or a' b')
  | _, .isNull a => (lower f a).map .isNull
  | _, .fillNull a b => do let a' ← lower f a; let b' ← lower f b; pure (.fillNull a' b')
  | _, .cond c a b => do let c' ← lower f c; let a' ← lower f a; let b' ← lower f b; pure (.cond c' a' b')

/-- Correção de `lower`: se `f` só mapeia colunas que `g` preserva, a expressão baixada
avaliada em `r` é a original avaliada em `g r`. -/
theorem eval_lower {ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (g : Row σ → Row ρ)
    (hf : ∀ {t : DType} (ix : Idx ρ t) (jx : Idx σ t), f ix = some jx → ∀ r, (g r).getIdx ix = r.getIdx jx)
    {t : DType} (e : Expr ρ t) (e' : Expr σ t) (he : e.lower f = some e') (r : Row σ) :
    e'.eval r = e.eval (g r) := by
  induction e with
  | col ix =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨jx, hj, rfl⟩ := he
    simp [eval, hf ix jx hj]
  | lit v => cases he; rfl
  | map _ g' a ih =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨a', ha, rfl⟩ := he
    simp [eval, ih a' ha]
  | zip _ g' a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | cmp _ _ g' _ a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | and a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | or a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | isNull a ih =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨a', ha, rfl⟩ := he
    simp [eval, ih a' ha]
  | fillNull a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | cond c a b ihc iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := he
    simp [eval, ihc c' hc, iha a' ha, ihb b' hb]

/-! ## Construtores no estilo polars -/

/-- Literal a partir de um valor Lean (`lit (2.5 : Float)`, `lit true`). -/
def litOf {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := .lit (some (LitT.toVal x))

/-- Literal nulo. -/
def null : Expr σ t := .lit none

def not (a : Expr σ .bool) : Expr σ .bool := .map "not" (fun b => some (!b)) a
def isNotNull (a : Expr σ t) : Expr σ .bool := not a.isNull
def cast (a : Expr σ t) (u : DType) [CastT t u] : Expr σ u := .map s!"cast[{repr u}]" CastT.cast a

def eq (a b : Expr σ t) : Expr σ .bool := .cmp "==" .eq (fun x y => some (x == y)) (fun _ _ => rfl) a b
def ne (a b : Expr σ t) : Expr σ .bool := .zip "!=" (fun x y => some (x != y)) a b
def lt [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp "<" .lt (fun x y => some (OrdT.lt x y)) (fun x y => congrArg some (OrdT.lt_eq x y)) a b
def le [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp "<=" .le (fun x y => some (OrdT.le x y)) (fun x y => congrArg some (OrdT.le_eq x y)) a b
def gt [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp ">" .gt (fun x y => some (OrdT.lt y x)) (fun x y => congrArg some (OrdT.lt_eq y x)) a b
def ge [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp ">=" .ge (fun x y => some (OrdT.le y x)) (fun x y => congrArg some (OrdT.le_eq y x)) a b
/-- `lo ≤ a ≤ hi`. -/
def isBetween [OrdT t] (a lo hi : Expr σ t) : Expr σ .bool := .and (ge a lo) (le a hi)

/-- Pertinência a uma lista de valores (`is_in`). -/
def isIn (a : Expr σ t) (vs : List t.Val) : Expr σ .bool := .map "is_in" (fun x => some (vs.contains x)) a

/-- Divisão verdadeira (sempre `float64`, como `/` no polars). -/
def truediv [NumT t] (a b : Expr σ t) : Expr σ .float64 :=
  .zip "/" (fun x y => some (NumT.toFloat x / NumT.toFloat y)) a b
/-- Divisão inteira (`//`); divisor zero ↦ nulo. -/
def floordiv [IntT t] (a b : Expr σ t) : Expr σ t := .zip "//" IntT.div a b
def abs [NumT t] [OrdT t] (a : Expr σ t) : Expr σ t :=
  .map "abs" (fun x => some (if OrdT.lt x NumT.zero then NumT.neg x else x)) a
/-- `clip(lo, hi)`. Como no polars, um valor `NaN` fica como está e um limite `NaN` não limita. -/
def clip [OrdT t] (a : Expr σ t) (lo hi : t.Val) : Expr σ t :=
  .map "clip" (fun x => some (if OrdT.lt x lo && !OrdT.isNaN lo then lo else if OrdT.lt hi x && !OrdT.isNaN x then hi else x)) a
def sqrt (a : Expr σ .float64) : Expr σ .float64 := .map "sqrt" (fun x => some (Float.sqrt x)) a
def log (a : Expr σ .float64) : Expr σ .float64 := .map "log" (fun x => some (Float.log x)) a
def exp (a : Expr σ .float64) : Expr σ .float64 := .map "exp" (fun x => some (Float.exp x)) a
def round (a : Expr σ .float64) : Expr σ .float64 := .map "round" (fun x => some (Float.round x)) a
def floor (a : Expr σ .float64) : Expr σ .float64 := .map "floor" (fun x => some (Float.floor x)) a
def isNan (a : Expr σ .float64) : Expr σ .bool := .map "is_nan" (fun x => some (Float.isNaN x)) a

instance [NumT t] : Add (Expr σ t) := ⟨.zip "+" (fun x y => some (NumT.add x y))⟩
instance [NumT t] : Sub (Expr σ t) := ⟨.zip "-" (fun x y => some (NumT.sub x y))⟩
instance [NumT t] : Mul (Expr σ t) := ⟨.zip "*" (fun x y => some (NumT.mul x y))⟩
instance [NumT t] : Neg (Expr σ t) := ⟨.map "neg" (fun x => some (NumT.neg x))⟩
instance [IntT t] : Mod (Expr σ t) := ⟨.zip "%" IntT.mod⟩
instance : Div (Expr σ .float64) := ⟨truediv⟩
instance {n : Nat} [NumT t] : OfNat (Expr σ t) n := ⟨.lit (some (NumT.ofNat n))⟩
instance : OfScientific (Expr σ .float64) := ⟨fun m s e => .lit (some (OfScientific.ofScientific m s e))⟩
instance : AndOp (Expr σ .bool) := ⟨.and⟩
instance : OrOp (Expr σ .bool) := ⟨.or⟩
instance : Complement (Expr σ .bool) := ⟨not⟩

/-! Literais Lean misturados com expressões (`col "x" * 2.0`, `1 + col "n"`), para quando o
elaborador já fixou o tipo do literal (`Float`, `Nat`) antes de ver a expressão. -/
instance {α : Type} [NumT t] [LitT α t] : HAdd (Expr σ t) α (Expr σ t) := ⟨fun a x => a + litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HSub (Expr σ t) α (Expr σ t) := ⟨fun a x => a - litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HMul (Expr σ t) α (Expr σ t) := ⟨fun a x => a * litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HAdd α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x + a⟩
instance {α : Type} [NumT t] [LitT α t] : HSub α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x - a⟩
instance {α : Type} [NumT t] [LitT α t] : HMul α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x * a⟩
instance : HDiv (Expr σ .float64) Float (Expr σ .float64) := ⟨fun a x => a / litOf x⟩
instance : HDiv Float (Expr σ .float64) (Expr σ .float64) := ⟨fun x a => litOf x / a⟩
instance [NumT t] : HAdd (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a + .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HSub (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a - .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HMul (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a * .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HAdd Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) + a⟩
instance [NumT t] : HSub Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) - a⟩
instance [NumT t] : HMul Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) * a⟩

/-! ## Impressão (estilo polars) -/

def toStr : {t : DType} → Expr σ t → String
  | _, .col ix => s!"col(\"{ix.name}\")"
  | _, .lit (some v) => toString v
  | _, .lit none => "null"
  | _, .map nm _ a => s!"{a.toStr}.{nm}()"
  | _, .zip nm _ a b => s!"[{a.toStr} {nm} {b.toStr}]"
  | _, .cmp nm _ _ _ a b => s!"[{a.toStr} {nm} {b.toStr}]"
  | _, .and a b => s!"[{a.toStr} & {b.toStr}]"
  | _, .or a b => s!"[{a.toStr} | {b.toStr}]"
  | _, .isNull a => s!"{a.toStr}.is_null()"
  | _, .fillNull a b => s!"{a.toStr}.fill_null({b.toStr})"
  | _, .cond c a b => s!"when({c.toStr}).then({a.toStr}).otherwise({b.toStr})"

instance : ToString (Expr σ t) := ⟨toStr⟩

/-- Colunas usadas (índices), para projeção/pushdown. -/
def columns : {t : DType} → Expr σ t → List String
  | _, .col ix => [ix.name]
  | _, .lit _ => []
  | _, .map _ _ a | _, .isNull a => a.columns
  | _, .zip _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => a.columns ++ b.columns
  | _, .cond c a b => c.columns ++ a.columns ++ b.columns

end Expr

/-- Coluna por nome: `col "fare"`. Nome checado em compilação, tipo inferido do schema. -/
@[inline] def col {σ : Schema} (nm : String) {t : DType} [h : HasIdx σ nm t] : Expr σ t := .col h.idx

/-- Literal: `lit (2.5 : Float)`, `lit true`, `lit (3 : Int64)`. -/
@[inline] def lit {σ : Schema} {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := Expr.litOf x

/-! ## Listas de expressões nomeadas (saídas de `select`, `with_columns`, `agg`) -/

/-- Expressões nomeadas; o schema de saída `τ` é calculado no tipo. -/
inductive Exprs (σ : Schema) : Schema → Type where
  | nil : Exprs σ []
  | cons (nm : String) {t : DType} {τ : Schema} (e : Expr σ t) (rest : Exprs σ τ) : Exprs σ ((nm, t) :: τ)

namespace Exprs
variable {σ τ : Schema}

/-- Denotação: a linha de saída (com a materialização de `evalM`). -/
def evalRow : {τ : Schema} → Exprs σ τ → Row σ → Row τ
  | [], .nil, _ => ()
  | _ :: _, .cons _ e rest, r => (e.evalM r, rest.evalRow r)

/-- Colunas de saída (vetorizado). -/
def evalCols : {τ : Schema} → Exprs σ τ → (df : DataFrame σ) → Cols τ df.nrows
  | [], .nil, _ => .nil
  | _ :: _, .cons nm e rest, df => .cons nm (e.evalCol df) (rest.evalCols df)

@[simp] theorem row_evalCols (es : Exprs σ τ) (df : DataFrame σ) (i : Fin df.nrows) :
    (es.evalCols df).row i = es.evalRow (df.row i) := by
  induction es with
  | nil => rfl
  | cons nm e rest ih => simp only [evalCols, Cols.row, Expr.get_evalCol, ih]; rfl

def names : {τ : Schema} → Exprs σ τ → List String
  | [], .nil => []
  | _ :: _, .cons nm _ rest => nm :: rest.names

end Exprs

end Tabulean
