import Tabulean.Compute.VecOps

/-! # Arredondamento de `float64`, como no polars

Com `decimals = 0`, o inteiro mais próximo. Com mais casas, `round(x * 10^d) / 10^d`; se essa conta não couber num float, o
valor fica como está. O zero negativo continua negativo. -/

namespace Tabulean

/-- O que fazer com um valor no meio de dois inteiros (`mode` de `round` no polars). -/
inductive RoundMode where
  /-- Para o inteiro par: 0.5 ↦ 0, 1.5 ↦ 2, 2.5 ↦ 2. -/
  | halfToEven
  /-- Para longe do zero: 0.5 ↦ 1, 2.5 ↦ 3, -0.5 ↦ -1. -/
  | halfAwayFromZero
  deriving DecidableEq, Repr

/-- O inteiro mais próximo de `x`; no meio, o par. `Float.round` leva o meio para longe do zero; quando isso acontece, a
distância é 0.5 exato, e o par é o dobro do arredondamento da metade. -/
@[inline] def roundEven (x : Float) : Float :=
  let r := x.round
  if (x - r).abs == 0.5 then (x * 0.5).round * 2 else r

/-- `int` é o arredondamento para inteiro, e `m` é `10^decimals`. -/
@[inline] def roundScaled (int : Float → Float) (m x : Float) : Float :=
  let y := int (x * m) / m
  if y.isFinite then y else x

/-- O arredondamento para inteiro de cada modo. -/
def RoundMode.int : RoundMode → Float → Float
  | .halfToEven, x => roundEven x
  | .halfAwayFromZero, x => x.round

/-- `x` com `decimals` casas decimais. -/
def RoundMode.round (mode : RoundMode) (decimals : Nat) (x : Float) : Float :=
  if decimals = 0 then mode.int x
  else if 308 < decimals then x
  else roundScaled mode.int (Float.ofScientific 1 false decimals) x

/-- `RoundMode.round` por coluna, com um laço por caso. -/
def RoundMode.roundK (mode : RoundMode) (decimals : Nat) : Kern1 (t := .float64) (u := .float64) (fun x => some (mode.round decimals x)) :=
  if h0 : decimals = 0 then
    match mode with
    | .halfToEven => (Kern1.total (t := .float64) (u := .float64) (fun x => roundEven x)).congr fun x => by
        simp only [RoundMode.round, h0, ite_true, RoundMode.int]
    | .halfAwayFromZero => (Kern1.total (t := .float64) (u := .float64) (fun x => Float.round x)).congr fun x => by
        simp only [RoundMode.round, h0, ite_true, RoundMode.int]
  else if h1 : 308 < decimals then
    ⟨fun _ c => c, fun _ c i => by simp only [RoundMode.round, h0, h1, ite_true, ite_false]; cases c.get i <;> rfl, none⟩
  else
    let m := Float.ofScientific 1 false decimals
    match mode with
    | .halfToEven => (Kern1.total (t := .float64) (u := .float64) (fun x => roundScaled roundEven m x)).congr fun x => by
        simp only [RoundMode.round, h0, h1, ite_false]; rfl
    | .halfAwayFromZero => (Kern1.total (t := .float64) (u := .float64) (fun x => roundScaled Float.round m x)).congr fun x => by
        simp only [RoundMode.round, h0, h1, ite_false]; rfl

end Tabulean
