import Tabulean.Api.Expr

/-! # Mínimo e máximo entre colunas

`minHorizontal [col "a", col "b"]` e `maxHorizontal`, com os nomes e os resultados do polars (`pl.min_horizontal`,
`pl.max_horizontal`): nulos são ignorados, e o resultado só é nulo onde todos os valores são. Em floats, `NaN` também é
ignorado, a não ser que só haja `NaN`, e entre `-0.0` e `0.0` fica o último. -/

namespace Tabulean

namespace DType

/-- O menor dos dois, na ordem do tipo. `NaN` é maior que todos: só fica se os dois forem `NaN`. Em empate, `b`. -/
@[inline] def minOf (t : DType) (a b : t.Val) : t.Val := if t.ordLt a b then a else b

/-- O maior dos dois que não é `NaN`. Em empate, `b`. -/
@[inline] def maxOf (t : DType) (a b : t.Val) : t.Val := if t.ordNaN a then b else if t.ordNaN b then a else if t.ordLt b a then a else b

theorem minOf_mem (t : DType) (a b : t.Val) : t.minOf a b = a ∨ t.minOf a b = b := by
  unfold minOf; split
  · exact .inl rfl
  · exact .inr rfl

theorem maxOf_mem (t : DType) (a b : t.Val) : t.maxOf a b = a ∨ t.maxOf a b = b := by
  unfold maxOf; repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

theorem ordLt_irrefl (t : DType) (a : t.Val) : t.ordLt a a = false := by
  cases h : t.ordLt a a with
  | false => rfl
  | true => have := t.ordLt_asymm h; rw [h] at this; exact this

/-- **Nenhum dos dois é menor que `minOf`.** -/
theorem minOf_le (t : DType) (a b : t.Val) : t.ordLt a (t.minOf a b) = false ∧ t.ordLt b (t.minOf a b) = false := by
  unfold minOf; split
  · rename_i h; exact ⟨t.ordLt_irrefl a, t.ordLt_asymm h⟩
  · rename_i h; exact ⟨by simpa using h, t.ordLt_irrefl b⟩

/-- **Nenhum dos dois é maior que `maxOf`**, se não há `NaN`. -/
theorem le_maxOf (t : DType) (a b : t.Val) (ha : t.ordNaN a = false) (hb : t.ordNaN b = false) :
    t.ordLt (t.maxOf a b) a = false ∧ t.ordLt (t.maxOf a b) b = false := by
  unfold maxOf; rw [ha, hb]
  simp only [Bool.false_eq_true, if_false]
  split
  · rename_i h; exact ⟨t.ordLt_irrefl a, t.ordLt_asymm h⟩
  · rename_i h; exact ⟨by simpa using h, t.ordLt_irrefl b⟩

/-- Com um `NaN` só, `maxOf` é o outro valor. -/
theorem maxOf_nan (t : DType) (a b : t.Val) : (t.ordNaN a = true → t.maxOf a b = b) ∧ (t.ordNaN a = false → t.ordNaN b = true → t.maxOf a b = a) := by
  constructor
  · intro h; unfold maxOf; rw [if_pos h]
  · intro h h'; unfold maxOf; rw [h, if_neg (by decide), if_pos h']

/-- `minOf` por coluna, com um laço por tipo. -/
def minOfK : (t : DType) → KernOpt (t := t) (u := t) (v := t) (pickOpt t.minOf)
  | .bool => .pick (DType.minOf .bool)
  | .int8 => .pick (DType.minOf .int8)
  | .int16 => .pick (DType.minOf .int16)
  | .uint8 => .pick (DType.minOf .uint8)
  | .uint16 => .pick (DType.minOf .uint16)
  | .uint32 => .pick (DType.minOf .uint32)
  | .uint64 => .pick (DType.minOf .uint64)
  | .int32 => (KernOpt.pick (t := .int32) fun a b => selI32 (decide (a < b)) a b).congr fun x y => congrFun (congrFun (congrArg pickOpt (funext fun a => funext fun b => by
      rw [selI32_eq]; rfl)) x) y
  | .int64 => (KernOpt.pick (t := .int64) fun a b => selI64 (decide (a < b)) a b).congr fun x y => congrFun (congrFun (congrArg pickOpt (funext fun a => funext fun b => by
      rw [selI64_eq]; rfl)) x) y
  | .float64 => .pick (DType.minOf .float64)
  | .float32 => .pick (DType.minOf .float32)
  | .utf8 => .pick (DType.minOf .utf8)
  | .timestamp => (KernOpt.pick (t := .timestamp) fun a b => ⟨selI64 (decide (a.micros < b.micros)) a.micros b.micros⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Timestamp.mk _ a b)) x) y
  | .date => (KernOpt.pick (t := .date) fun a b => ⟨selI32 (decide (a.days < b.days)) a.days b.days⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI32_eq]; exact apply_ite Date.mk _ a b)) x) y
  | .timestampMs => (KernOpt.pick (t := .timestampMs) fun a b => ⟨selI64 (decide (a.ticks < b.ticks)) a.ticks b.ticks⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite (Instant.mk (u := .ms)) _ a b)) x) y
  | .timestampNs => (KernOpt.pick (t := .timestampNs) fun a b => ⟨selI64 (decide (a.ticks < b.ticks)) a.ticks b.ticks⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite (Instant.mk (u := .ns)) _ a b)) x) y
  | .time => (KernOpt.pick (t := .time) fun a b => ⟨selI64 (decide (a.nanos < b.nanos)) a.nanos b.nanos⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Time.mk _ a b)) x) y
  | .decimal p s ok => (KernOpt.pick (t := .decimal p s ok) fun a b => ⟨selI64 (decide (a.units < b.units)) a.units b.units⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Decimal.mk _ a b)) x) y
  | .decimal128 p s ok => .pick (DType.minOf (.decimal128 p s ok))

/-- `maxOf` por coluna, com um laço por tipo. -/
def maxOfK : (t : DType) → KernOpt (t := t) (u := t) (v := t) (pickOpt t.maxOf)
  | .bool => .pick (DType.maxOf .bool)
  | .int8 => .pick (DType.maxOf .int8)
  | .int16 => .pick (DType.maxOf .int16)
  | .uint8 => .pick (DType.maxOf .uint8)
  | .uint16 => .pick (DType.maxOf .uint16)
  | .uint32 => .pick (DType.maxOf .uint32)
  | .uint64 => .pick (DType.maxOf .uint64)
  | .int32 => (KernOpt.pick (t := .int32) fun a b => selI32 (decide (b < a)) a b).congr fun x y => congrFun (congrFun (congrArg pickOpt (funext fun a => funext fun b => by
      rw [selI32_eq]; rfl)) x) y
  | .int64 => (KernOpt.pick (t := .int64) fun a b => selI64 (decide (b < a)) a b).congr fun x y => congrFun (congrFun (congrArg pickOpt (funext fun a => funext fun b => by
      rw [selI64_eq]; rfl)) x) y
  | .float64 => .pick (DType.maxOf .float64)
  | .float32 => .pick (DType.maxOf .float32)
  | .utf8 => .pick (DType.maxOf .utf8)
  | .timestamp => (KernOpt.pick (t := .timestamp) fun a b => ⟨selI64 (decide (b.micros < a.micros)) a.micros b.micros⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Timestamp.mk _ a b)) x) y
  | .date => (KernOpt.pick (t := .date) fun a b => ⟨selI32 (decide (b.days < a.days)) a.days b.days⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI32_eq]; exact apply_ite Date.mk _ a b)) x) y
  | .timestampMs => (KernOpt.pick (t := .timestampMs) fun a b => ⟨selI64 (decide (b.ticks < a.ticks)) a.ticks b.ticks⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite (Instant.mk (u := .ms)) _ a b)) x) y
  | .timestampNs => (KernOpt.pick (t := .timestampNs) fun a b => ⟨selI64 (decide (b.ticks < a.ticks)) a.ticks b.ticks⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite (Instant.mk (u := .ns)) _ a b)) x) y
  | .time => (KernOpt.pick (t := .time) fun a b => ⟨selI64 (decide (b.nanos < a.nanos)) a.nanos b.nanos⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Time.mk _ a b)) x) y
  | .decimal p s ok => (KernOpt.pick (t := .decimal p s ok) fun a b => ⟨selI64 (decide (b.units < a.units)) a.units b.units⟩).congr fun x y =>
      congrFun (congrFun (congrArg pickOpt (funext fun ⟨a⟩ => funext fun ⟨b⟩ => by
        rw [selI64_eq]; exact apply_ite Decimal.mk _ a b)) x) y
  | .decimal128 p s ok => .pick (DType.maxOf (.decimal128 p s ok))

end DType

namespace DataFrame
variable {σ : Schema} {t : DType}

/-- `pl.min_horizontal(a, b, …)`: o menor valor de cada linha. Nulos são ignorados; sem nenhum valor, nulo. -/
def minHorizontal : List (Expr σ t) → Expr σ t
  | [] => .lit none
  | e :: es => es.foldl (fun a b => .zipOpt "min_horizontal" (pickOpt t.minOf) t.minOfK a b) e

/-- `pl.max_horizontal(a, b, …)`: o maior valor de cada linha. Nulos são ignorados; sem nenhum valor, nulo. -/
def maxHorizontal : List (Expr σ t) → Expr σ t
  | [] => .lit none
  | e :: es => es.foldl (fun a b => .zipOpt "max_horizontal" (pickOpt t.maxOf) t.maxOfK a b) e

theorem eval_foldl_zipOpt (nm : String) (g : t.Val → t.Val → t.Val) (K : KernOpt (pickOpt g)) (es : List (Expr σ t)) (e : Expr σ t) (r : Row σ) :
    (es.foldl (fun a b => Expr.zipOpt nm (pickOpt g) K a b) e).eval r = (es.map (·.eval r)).foldl (pickOpt g) (e.eval r) := by
  induction es generalizing e with
  | nil => rfl
  | cons x es ih => rw [List.foldl_cons, ih]; rfl

/-- **Especificação de `minHorizontal`**: os valores da linha, dois a dois, por `DType.minOf`, sem os nulos. -/
theorem eval_minHorizontal (es : List (Expr σ t)) (r : Row σ) :
    (minHorizontal es).eval r = (es.map (·.eval r)).foldl (pickOpt t.minOf) none := by
  cases es with
  | nil => rfl
  | cons e es => exact eval_foldl_zipOpt ..

/-- **Especificação de `maxHorizontal`**, como `eval_minHorizontal`. -/
theorem eval_maxHorizontal (es : List (Expr σ t)) (r : Row σ) :
    (maxHorizontal es).eval r = (es.map (·.eval r)).foldl (pickOpt t.maxOf) none := by
  cases es with
  | nil => rfl
  | cons e es => exact eval_foldl_zipOpt ..

theorem foldl_pickOpt_eq_none {α : Type} (g : α → α → α) (xs : List (Option α)) (a : Option α) :
    xs.foldl (pickOpt g) a = none ↔ a = none ∧ ∀ x ∈ xs, x = none := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases a <;> cases x <;> simp [pickOpt]

/-- **O resultado só é nulo onde todos os valores são.** -/
theorem eval_minHorizontal_eq_none (es : List (Expr σ t)) (r : Row σ) : (minHorizontal es).eval r = none ↔ ∀ e ∈ es, e.eval r = none := by
  rw [eval_minHorizontal, foldl_pickOpt_eq_none]; simp

/-- **O resultado só é nulo onde todos os valores são.** -/
theorem eval_maxHorizontal_eq_none (es : List (Expr σ t)) (r : Row σ) : (maxHorizontal es).eval r = none ↔ ∀ e ∈ es, e.eval r = none := by
  rw [eval_maxHorizontal, foldl_pickOpt_eq_none]; simp

end DataFrame
end Tabulean
