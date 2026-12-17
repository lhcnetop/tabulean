import Tabulean.Api.Dt

/-! # Mais partes de data: `.dt.minute`, `.dt.second`, `.dt.quarter`, …

Como em `Api/Dt.lean`: `int32`, com nulo propagado. `millisecond`, `microsecond` e `nanosecond` contam desde o começo
do segundo, como no polars: em `12:00:01.234567` dão 234, 234567 e 234567000. -/

namespace Tabulean

namespace Timestamp

/-- Minuto da hora, 0 a 59. -/
def minute (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 60000000 % 60)
/-- Segundo do minuto, 0 a 59. -/
def second (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 1000000 % 60)
/-- Milissegundos desde o começo do segundo, 0 a 999. -/
def millisecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 1000 % 1000)
/-- Microssegundos desde o começo do segundo, 0 a 999999. -/
def microsecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt % 1000000)
/-- Nanossegundos desde o começo do segundo, 0 a 999999000. -/
def nanosecond (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt % 1000000 * 1000)
/-- Trimestre, 1 a 4. -/
def quarter (t : Timestamp) : Int32 := Int32.ofInt (((civil t.days).2.1 + 2) / 3 : Nat)
/-- Dia do ano, 1 a 366. -/
def ordinalDay (t : Timestamp) : Int32 := Int32.ofInt (t.days - daysOf (civil t.days).1 1 1 + 1)

/-- **As partes decompõem o instante**: dia, hora, minuto, segundo e microssegundo, cada um na sua faixa. -/
theorem time_spec (t : Timestamp) :
    t.micros.toInt = t.days * dayUs + t.hour.toInt * 3600000000 + t.minute.toInt * 60000000 + t.second.toInt * 1000000 + t.microsecond.toInt ∧
      (0 ≤ t.hour.toInt ∧ t.hour.toInt < 24) ∧ (0 ≤ t.minute.toInt ∧ t.minute.toInt < 60) ∧ (0 ≤ t.second.toInt ∧ t.second.toInt < 60) ∧
      (0 ≤ t.microsecond.toInt ∧ t.microsecond.toInt < 1000000) := by
  have h : t.hour.toInt = t.micros.toInt / 3600000000 % 24 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have m : t.minute.toInt = t.micros.toInt / 60000000 % 60 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have s : t.second.toInt = t.micros.toInt / 1000000 % 60 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have u : t.microsecond.toInt = t.micros.toInt % 1000000 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  rw [h, m, s, u]
  unfold days dayUs; omega

/-- `millisecond` é a parte inteira de `microsecond / 1000`. -/
theorem millisecond_spec (t : Timestamp) : t.millisecond.toInt = t.microsecond.toInt / 1000 := by
  have m : t.millisecond.toInt = t.micros.toInt / 1000 % 1000 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have u : t.microsecond.toInt = t.micros.toInt % 1000000 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  rw [m, u]; omega

end Timestamp

namespace DateInt

/-- `x / k % m`, arredondando para baixo. -/
@[inline] def partI (k m x : Int64) : Int32 := (fmodI (fdivI x k) m).toInt32

theorem partI_eq (k m x : Int64) (hk : 0 < k.toInt) (hm : 0 < m.toInt) : partI k m x = Int32.ofInt (x.toInt / k.toInt % m.toInt) := by
  unfold partI
  rw [toInt32_eq, toInt_fmodI _ _ hm, toInt_fdivI _ _ hk]

@[inline] def quarterI (x : Int64) : Int32 :=
  let e := doe (shifted (daysI x))
  ((monthOf (mp (doy e (yoe e))) + 2) / 3).toInt32

theorem monthOf_lt (x : Int64) : (monthOf (mp (doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x))))))).toNat ≤ 5000 := by
  have hel := doe_lt (shifted (daysI x))
  have hyl := yoe_lt hel
  have hol := toNat_doy (e := doe (shifted (daysI x))) hyl
  have hml := toNat_mp (d := doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x))))) (by omega)
  have hmo := toNat_monthOf (p := mp (doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x)))))) (by omega)
  split at hmo <;> omega

theorem quarterI_eq (x : Int64) : quarterI x = Int32.ofInt (((Timestamp.civil (x.toInt / 86400000000)).2.1 + 2) / 3 : Nat) := by
  have hb := monthOf_lt x
  rw [← toInt_daysI, (civil_eq (small_daysI x)).1]
  simp only [quarterI]
  rw [toInt32_nat]
  simp only [UInt32.toNat_div, UInt32.toNat_add, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]

@[inline] def ordinalDayI (x : Int64) : Int32 :=
  let d := daysI x
  let u := shifted d
  let e := doe u
  let y := yoe e
  (d - firstI ((yearOf u y (monthOf (mp (doy e y)))).toUInt64.toInt64 - 400000) 0 + 1).toInt32

theorem ordinalDayI_eq (x : Int64) : ordinalDayI x =
    Int32.ofInt (x.toInt / 86400000000 - Timestamp.daysOf (Timestamp.civil (x.toInt / 86400000000)).1 1 1 + 1) := by
  have hs := toNat_shifted (small_daysI x)
  have hc := (civil_eq (small_daysI x)).1
  have hd := toInt_daysI x
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have hY := toNat_yearOf (u := shifted (daysI x)) (m := monthOf (mp (doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x)))))))
    (by omega) (yoe_lt (doe_lt (shifted (daysI x))))
  have hyl := yoe_lt (doe_lt (shifted (daysI x)))
  rw [← hd]
  simp only [hc, ordinalDayI]
  generalize yearOf (shifted (daysI x)) _ _ = Y at *
  have hYb : 100000 ≤ Y.toNat ∧ Y.toNat ≤ 800000 := by split at hY <;> omega
  have c : (400000 : Int64).toInt = 400000 := rfl
  have one : (1 : Int64).toInt = 1 := rfl
  have zero : (0 : Int64).toInt = 0 := rfl
  have hy : (Y.toUInt64.toInt64 - 400000).toInt = (Y.toNat : Int) - 400000 := by
    rw [toInt_sub (by rw [toInt_u32, c]; omega) (by rw [toInt_u32, c]; omega), toInt_u32, c]
  have hf := toInt_firstI (y := Y.toUInt64.toInt64 - 400000) (m0 := 0) (by omega) (by rw [zero]; omega)
  rw [hy, zero] at hf
  have hf : (firstI (Y.toUInt64.toInt64 - 400000) 0).toInt = Timestamp.daysOf ((Y.toNat : Int) - 400000) 1 1 := hf
  have hb : -300000000 ≤ Timestamp.daysOf ((Y.toNat : Int) - 400000) 1 1 ∧ Timestamp.daysOf ((Y.toNat : Int) - 400000) 1 1 ≤ 300000000 := by
    unfold Timestamp.daysOf; simp only; split <;> omega
  have hsub := toInt_sub (a := daysI x) (b := firstI (Y.toUInt64.toInt64 - 400000) 0) (by omega) (by omega)
  rw [toInt32_eq, toInt_add (by omega) (by omega), hsub, hf, one]

end DateInt

namespace DtKern
open DateInt

def minute := part Timestamp.minute (partI 60000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def second := part Timestamp.second (partI 1000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def millisecond := part Timestamp.millisecond (partI 1000 1000) fun x => partI_eq _ _ x (by decide) (by decide)
def microsecond := part Timestamp.microsecond (fun x => (fmodI x 1000000).toInt32) fun x => by
  rw [toInt32_eq, toInt_fmodI _ _ (by decide)]; rfl
def nanosecond := part Timestamp.nanosecond (fun x => (fmodI x 1000000 * 1000).toInt32) fun x => by
  have m := toInt_fmodI x 1000000 (by decide)
  have c : (1000000 : Int64).toInt = 1000000 := rfl
  rw [c] at m
  rw [toInt32_eq, toInt_mulR (n := 1000) rfl (by omega) (by omega), m]; rfl
def quarter := part Timestamp.quarter quarterI fun x => quarterI_eq x
def ordinalDay := part Timestamp.ordinalDay ordinalDayI fun x => ordinalDayI_eq x

end DtKern

namespace DtExpr
variable {σ : Schema}

/-- `.dt.minute()`, 0 a 59. -/
def minute (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.minute" (fun t => some (Timestamp.minute t)) DtKern.minute d.e
/-- `.dt.second()`, 0 a 59. -/
def second (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.second" (fun t => some (Timestamp.second t)) DtKern.second d.e
/-- `.dt.millisecond()`, desde o começo do segundo. -/
def millisecond (d : DtExpr σ) : Expr σ .int32 :=
  .mapK (t := .timestamp) (u := .int32) "dt.millisecond" (fun t => some (Timestamp.millisecond t)) DtKern.millisecond d.e
/-- `.dt.microsecond()`, desde o começo do segundo. -/
def microsecond (d : DtExpr σ) : Expr σ .int32 :=
  .mapK (t := .timestamp) (u := .int32) "dt.microsecond" (fun t => some (Timestamp.microsecond t)) DtKern.microsecond d.e
/-- `.dt.nanosecond()`, desde o começo do segundo. -/
def nanosecond (d : DtExpr σ) : Expr σ .int32 :=
  .mapK (t := .timestamp) (u := .int32) "dt.nanosecond" (fun t => some (Timestamp.nanosecond t)) DtKern.nanosecond d.e
/-- `.dt.quarter()`, 1 a 4. -/
def quarter (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.quarter" (fun t => some (Timestamp.quarter t)) DtKern.quarter d.e
/-- `.dt.ordinal_day()`, 1 a 366. -/
def ordinalDay (d : DtExpr σ) : Expr σ .int32 :=
  .mapK (t := .timestamp) (u := .int32) "dt.ordinal_day" (fun t => some (Timestamp.ordinalDay t)) DtKern.ordinalDay d.e

theorem eval_minute (d : DtExpr σ) (r : Row σ) : d.minute.eval r = (d.e.eval r).map Timestamp.minute := by
  simp only [minute, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_second (d : DtExpr σ) (r : Row σ) : d.second.eval r = (d.e.eval r).map Timestamp.second := by
  simp only [second, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_millisecond (d : DtExpr σ) (r : Row σ) : d.millisecond.eval r = (d.e.eval r).map Timestamp.millisecond := by
  simp only [millisecond, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_microsecond (d : DtExpr σ) (r : Row σ) : d.microsecond.eval r = (d.e.eval r).map Timestamp.microsecond := by
  simp only [microsecond, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_nanosecond (d : DtExpr σ) (r : Row σ) : d.nanosecond.eval r = (d.e.eval r).map Timestamp.nanosecond := by
  simp only [nanosecond, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_quarter (d : DtExpr σ) (r : Row σ) : d.quarter.eval r = (d.e.eval r).map Timestamp.quarter := by
  simp only [quarter, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_ordinalDay (d : DtExpr σ) (r : Row σ) : d.ordinalDay.eval r = (d.e.eval r).map Timestamp.ordinalDay := by
  simp only [ordinalDay, Expr.eval]; cases d.e.eval r <;> rfl

end DtExpr
end Tabulean
