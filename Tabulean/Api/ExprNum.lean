import Tabulean.Api.Expr

/-! # Mais funções numéricas de `Expr`

`ceil`, `truncate`, `sign`, `cbrt`, `isFinite`, `isInfinite`, `isNotNan` e `fillNan`, com os nomes e os resultados do polars.
Cada uma tem a versão por coluna e o teorema que diz o valor de uma linha. Nulo fica nulo. -/

namespace Tabulean

/-- Tipos com sinal, para `sign`. -/
class SignT (t : DType) where
  sign : t.Val → t.Val
  signK : Kern1 (t := t) (u := t) (fun x => some (sign x))

instance : SignT .int32 where
  sign (x : Int32) := if x < 0 then -1 else if 0 < x then 1 else 0
  signK := .total (t := .int32) (u := .int32) (fun x => if x < 0 then -1 else if 0 < x then 1 else 0)
instance : SignT .int64 where
  sign (x : Int64) := if x < 0 then -1 else if 0 < x then 1 else 0
  signK := .total (t := .int64) (u := .int64) (fun x => if x < 0 then -1 else if 0 < x then 1 else 0)
instance : SignT .int8 where
  sign (x : Int8) := if x < 0 then -1 else if 0 < x then 1 else 0
  signK := .total (t := .int8) (u := .int8) (fun x => if x < 0 then -1 else if 0 < x then 1 else 0)
instance : SignT .int16 where
  sign (x : Int16) := if x < 0 then -1 else if 0 < x then 1 else 0
  signK := .total (t := .int16) (u := .int16) (fun x => if x < 0 then -1 else if 0 < x then 1 else 0)
instance : SignT .uint8 where
  sign (x : UInt8) := if x == 0 then 0 else 1
  signK := .total (t := .uint8) (u := .uint8) (fun x => if x == 0 then 0 else 1)
instance : SignT .uint16 where
  sign (x : UInt16) := if x == 0 then 0 else 1
  signK := .total (t := .uint16) (u := .uint16) (fun x => if x == 0 then 0 else 1)
instance : SignT .uint32 where
  sign (x : UInt32) := if x == 0 then 0 else 1
  signK := .total (t := .uint32) (u := .uint32) (fun x => if x == 0 then 0 else 1)
instance : SignT .uint64 where
  sign (x : UInt64) := if x == 0 then 0 else 1
  signK := .total (t := .uint64) (u := .uint64) (fun x => if x == 0 then 0 else 1)
/-- `NaN`, `0.0` e `-0.0` ficam como estão. -/
instance : SignT .float64 where
  sign (x : Float) := if x < 0 then -1 else if 0 < x then 1 else x
  signK := .total (t := .float64) (u := .float64) (fun x => if x < 0 then -1 else if 0 < x then 1 else x)

namespace Expr
variable {σ : Schema} {t : DType}

/-- `ceil()`: o menor inteiro que não é menor que o valor. -/
def ceil (a : Expr σ .float64) : Expr σ .float64 :=
  .mapK (t := .float64) (u := .float64) "ceil" (fun x => some (CeilBits.ceilF x)) (.bits64 CeilBits.ceilB _ CeilBits.ofBits_ceilB) a
/-- `truncate()`: tira a parte fracionária. -/
def truncate (a : Expr σ .float64) : Expr σ .float64 :=
  .mapK (t := .float64) (u := .float64) "truncate" (fun x => some (CeilBits.truncF x)) (.bits64 CeilBits.truncB _ CeilBits.ofBits_truncB) a
/-- `cbrt()`: raiz cúbica. -/
def cbrt (a : Expr σ .float64) : Expr σ .float64 := .mapK (t := .float64) (u := .float64) "cbrt" (fun x => some (Float.cbrt x)) (floatK Float.cbrt) a
/-- `sign()`: -1, 0 ou 1. Em floats, `NaN` e os dois zeros ficam como estão. -/
def sign [SignT t] (a : Expr σ t) : Expr σ t := .mapK "sign" (fun x => some (SignT.sign x)) SignT.signK a
/-- `is_finite()`: nem infinito nem `NaN`. -/
def isFinite (a : Expr σ .float64) : Expr σ .bool :=
  .mapK (t := .float64) (u := .bool) "is_finite" (fun x => some (Float.isFinite x)) (.test64 finB Float.isFinite finB_eq) a
/-- `is_infinite()`: infinito, de qualquer sinal. -/
def isInfinite (a : Expr σ .float64) : Expr σ .bool :=
  .mapK (t := .float64) (u := .bool) "is_infinite" (fun x => some (Float.isInf x)) (.test64 infB Float.isInf infB_eq) a
/-- `is_not_nan()`. -/
def isNotNan (a : Expr σ .float64) : Expr σ .bool :=
  .mapK (t := .float64) (u := .bool) "is_not_nan" (fun x => some (!Float.isNaN x))
    ((Kern1.test64 (fun b => !nanB b) (fun x => !Float.isNaN x) (fun b => by rw [nanB_eq])).tagged .isNotNaN) a
/-- `fill_nan(value)`: troca `NaN` por `v`. Nulo continua nulo. -/
def fillNan (a : Expr σ .float64) (v : Float) : Expr σ .float64 :=
  .mapK (t := .float64) (u := .float64) s!"fill_nan[{v}]" (fun x => some (if Float.isNaN x then v else x))
    (let w := v.toBits
     .bits64 (fun b => if nanB b then w else b) _ fun b => by
      rw [nanB_eq]; cases (Float.ofBits b).isNaN
      · rfl
      · exact Float.ofBits_toBits v) a

/-! ## O valor de uma linha -/

theorem eval_mapK_some {u : DType} (nm : String) (f : t.Val → u.Val) (K : Kern1 (t := t) (u := u) (fun x => some (f x))) (a : Expr σ t) (r : Row σ) :
    (Expr.mapK nm (fun x => some (f x)) K a).eval r = (a.eval r).map f := by
  simp only [eval]; cases a.eval r <;> rfl

/-- **`ceil`**: `CeilBits.ceilF` de cada valor. O significado é provado: `CeilBits.ceilF_spec` (o menor inteiro que não é menor),
`ceilF_nonfinite` (infinitos e `NaN` ficam) e `ceilF_sign` (o bit de sinal fica, então `-0.5` dá `-0.0`). -/
theorem eval_ceil (a : Expr σ .float64) (r : Row σ) : a.ceil.eval r = (a.eval r).map (β := Float) CeilBits.ceilF := eval_mapK_some ..
/-- **`floor`**: `CeilBits.floorF` de cada valor. O significado: `CeilBits.floorF_spec` (o maior inteiro que não é maior),
`floorF_nonfinite` e `floorF_sign`. -/
theorem eval_floor (a : Expr σ .float64) (r : Row σ) : a.floor.eval r = (a.eval r).map (β := Float) CeilBits.floorF := eval_mapK_some ..
/-- **`truncate`**: `CeilBits.truncF` de cada valor. O significado: `CeilBits.truncF_spec` (o inteiro na direção do zero),
`truncF_nonfinite` e `truncF_sign`. -/
theorem eval_truncate (a : Expr σ .float64) (r : Row σ) : a.truncate.eval r = (a.eval r).map (β := Float) CeilBits.truncF := eval_mapK_some ..
theorem eval_cbrt (a : Expr σ .float64) (r : Row σ) : a.cbrt.eval r = (a.eval r).map (β := Float) Float.cbrt := eval_mapK_some ..
theorem eval_sign [SignT t] (a : Expr σ t) (r : Row σ) : a.sign.eval r = (a.eval r).map SignT.sign := eval_mapK_some ..
theorem eval_isFinite (a : Expr σ .float64) (r : Row σ) : a.isFinite.eval r = (a.eval r).map (β := Bool) Float.isFinite := eval_mapK_some ..
theorem eval_isInfinite (a : Expr σ .float64) (r : Row σ) : a.isInfinite.eval r = (a.eval r).map (β := Bool) Float.isInf := eval_mapK_some ..
theorem eval_isNotNan (a : Expr σ .float64) (r : Row σ) : a.isNotNan.eval r = (a.eval r).map (β := Bool) fun x : Float => !x.isNaN := eval_mapK_some ..
theorem eval_fillNan (a : Expr σ .float64) (v : Float) (r : Row σ) :
    (a.fillNan v).eval r = (a.eval r).map (β := Float) fun x : Float => if x.isNaN then v else x := eval_mapK_some ..

end Expr
end Tabulean
