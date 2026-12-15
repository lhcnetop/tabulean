import Tabulean.Api.Dt

/-! # Diferença entre datas

`(col "end" - col "start").dt.totalDays`, como no polars. Não há um tipo de coluna para durações: a diferença de duas datas é uma
`DurationExpr`, que só serve para pedir uma medida dela em `.dt`. -/

namespace Tabulean

namespace Timestamp

/-- Dias inteiros de `b` até `a`, na direção do zero: um dia e meio dá 1, e um dia e meio para trás, -1. -/
@[inline] def totalDays (a b : Timestamp) : Int64 := (a.micros - b.micros) / 86400000000

/-- **`totalDays` é a divisão dos microssegundos, sem estouro**, se a diferença cabe em `Int64` (292 mil anos). -/
theorem toInt_totalDays (a b : Timestamp) (h1 : -9223372036854775808 ≤ a.micros.toInt - b.micros.toInt)
    (h2 : a.micros.toInt - b.micros.toInt ≤ 9223372036854775807) :
    (totalDays a b).toInt = (a.micros.toInt - b.micros.toInt).tdiv 86400000000 := by
  have e : (a.micros - b.micros).toInt = a.micros.toInt - b.micros.toInt := by
    rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hd : (86400000000 : Int64).toInt = 86400000000 := by decide
  unfold totalDays
  rw [Int64.toInt_div_of_ne_right _ _ (by decide), e, hd]

end Timestamp

/-- A diferença entre duas colunas de data. -/
structure DurationExpr (σ : Schema) where
  a : Expr σ .timestamp
  b : Expr σ .timestamp

instance {σ : Schema} : HSub (Expr σ .timestamp) (Expr σ .timestamp) (DurationExpr σ) := ⟨DurationExpr.mk⟩

/-- O espaço de nomes `.dt` de uma diferença de datas. -/
structure DurationDtExpr (σ : Schema) where
  d : DurationExpr σ

/-- `(a - b).dt`. -/
def DurationExpr.dt {σ : Schema} (d : DurationExpr σ) : DurationDtExpr σ := ⟨d⟩

namespace DurationDtExpr
variable {σ : Schema}

/-- `(a - b).dt.total_days()`: dias inteiros, na direção do zero. Nulo se alguma das datas for nula. -/
def totalDays (d : DurationDtExpr σ) : Expr σ .int64 :=
  .zipK (t := .timestamp) (u := .timestamp) (v := .int64) "total_days" (fun a b => some (Timestamp.totalDays a b))
    ((Kern2.total (t := .timestamp) (u := .timestamp) (v := .int64) Timestamp.totalDays).tagged .totalDays) d.d.a d.d.b

/-- **Especificação de `totalDays`**. -/
theorem eval_totalDays (a b : Expr σ .timestamp) (r : Row σ) :
    (a - b).dt.totalDays.eval r = match a.eval r, b.eval r with
      | some x, some y => some (Timestamp.totalDays x y)
      | _, _ => none := by
  show Expr.lift2 _ (a.eval r) (b.eval r) = _
  cases a.eval r <;> cases b.eval r <;> rfl

end DurationDtExpr
end Tabulean
