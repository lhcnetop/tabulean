import Tabulean.Api.DtParts

/-! # Datas sem hora: `.dt` de uma coluna `date`

Uma `date` é um dia do calendário (`date32` do Arrow). As partes são as de `timestamp`, calculadas do mesmo número de dias;
`date_…` diz isso para o instante da meia-noite. `truncate` devolve uma `date`.

`(col "t").dt.date` dá o dia de um `timestamp`, e `cast .timestamp` dá a meia-noite de uma `date`. -/

namespace Tabulean

namespace Date
open Timestamp (civil daysOf floorTo dayUs)

/-- Ano do calendário gregoriano. -/
def year (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).1
/-- Mês do ano, 1 a 12. -/
def month (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).2.1
/-- Dia do mês, 1 a 31. -/
def day (d : Date) : Int32 := Int32.ofInt (civil d.days.toInt).2.2
/-- Dia da semana, de 1 (segunda) a 7 (domingo). -/
def weekday (d : Date) : Int32 := Int32.ofInt ((d.days.toInt + 3) % 7 + 1)
/-- Trimestre, 1 a 4. -/
def quarter (d : Date) : Int32 := Int32.ofInt (((civil d.days.toInt).2.1 + 2) / 3 : Nat)
/-- Dia do ano, 1 a 366. -/
def ordinalDay (d : Date) : Int32 := Int32.ofInt (d.days.toInt - daysOf (civil d.days.toInt).1 1 1 + 1)

/-- Data a partir do número de dias; `none` se não couber em `Int32`. -/
def ofInt? (x : Int) : Option Date :=
  if -2147483648 ≤ x ∧ x ≤ 2147483647 then some ⟨Int32.ofInt x⟩ else none

theorem toInt_of_ofInt? {x : Int} {d : Date} (h : ofInt? x = some d) : d.days.toInt = x := by
  unfold ofInt? at h
  split at h
  · cases h; exact Int32.toInt_ofInt_of_le (by omega) (by omega)
  · cases h

/-- `pl.date(y, m, d)`, para literais: `lit (Date.ymd 2023 1 31)`. Uma data que não existe é erro de **compilação**. -/
def ymd (y : Int) (m d : Nat) (_valid : Timestamp.ValidDatetime y m d 0 0 0 0 := by valid_datetime) : Date :=
  ⟨Int32.ofInt (daysOf y m d)⟩

/-- **`ymd` é exato**, sem estouro de `Int32`. -/
theorem toInt_ymd (y : Int) (m d : Nat) (v : Timestamp.ValidDatetime y m d 0 0 0 0) : (ymd y m d v).days.toInt = daysOf y m d := by
  obtain ⟨hy, hm, hd, _⟩ := v
  have hd' : d ≤ 31 := by have := hd.2; unfold Timestamp.daysInMonth at this; split at this <;> split at this <;> omega
  have hb : -106700000 ≤ daysOf y m d ∧ daysOf y m d ≤ 106700000 := by
    unfold daysOf; dsimp only; split <;> omega
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)

/-- A meia-noite do dia; `none` se não couber em `Int64` (anos além de ±290 000). -/
def toTimestamp (d : Date) : Option Timestamp := Timestamp.ofInt? (d.days.toInt * dayUs)

/-- Começo do intervalo que contém o dia. Intervalos menores que um dia não mudam nada. -/
def truncate (e : Timestamp.Every) (d : Date) : Option Date :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo (d.days.toInt * dayUs) len origin / dayUs
    | none =>
      if e.months = 0 then d.days.toInt else
      let (y, m, _) := civil d.days.toInt
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1

end Date

/-- O dia do instante. Sempre cabe em `Int32`. -/
def Timestamp.date (t : Timestamp) : Date := ⟨Int32.ofInt t.days⟩

theorem Timestamp.toInt_date (t : Timestamp) : t.date.days.toInt = t.days := by
  have h1 := t.micros.le_toInt
  have h2 := t.micros.toInt_lt
  exact Int32.toInt_ofInt_of_le (by unfold days dayUs; omega) (by unfold days dayUs; omega)

/-- **As partes da data são as do instante**: o dia de `t` tem o ano, o mês, … de `t`. -/
theorem Timestamp.date_parts (t : Timestamp) : t.date.year = t.year ∧ t.date.month = t.month ∧ t.date.day = t.day ∧
    t.date.weekday = t.weekday ∧ t.date.quarter = t.quarter ∧ t.date.ordinalDay = t.ordinalDay := by
  simp only [Date.year, Date.month, Date.day, Date.weekday, Date.quarter, Date.ordinalDay, t.toInt_date]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- O dia da meia-noite de `d` é `d`. -/
theorem Date.date_toTimestamp {d : Date} {t : Timestamp} (h : d.toTimestamp = some t) : t.date = d := by
  have h := Timestamp.toInt_of_ofInt? h
  have e : t.date.days.toInt = d.days.toInt := by
    rw [t.toInt_date, Timestamp.days, h]; unfold Timestamp.dayUs; omega
  cases d; cases hd : t.date
  rw [hd] at e
  exact congrArg Date.mk (Int32.toInt_inj.mp e)

/-! ## Versões por coluna -/

namespace DateKern
open DateInt

/-- Uma parte da data pela conta em `Int64` dos instantes, para os dias em que a meia-noite cabe; senão, por `f`. -/
@[inline] def part (f : Int → Int32) (g : Int64 → Int32) (h : ∀ x, g x = f (x.toInt / 86400000000)) :
    Kern1 (t := .date) (u := .int32) (fun d => some (f (Date.days d).toInt)) :=
  (Kern1.total (t := .date) (u := .int32) (fun d =>
    let x := (Date.days d).toInt64
    if -100000000 ≤ x && x ≤ 100000000 then g (x * 86400000000) else f (Date.days d).toInt)).congr (fun d => by
      simp only
      split
      · rename_i k
        have k := Bool.and_eq_true_iff.mp k
        have h1 := Int64.le_iff_toInt_le.mp (of_decide_eq_true k.1)
        have h2 := Int64.le_iff_toInt_le.mp (of_decide_eq_true k.2)
        have e : (Date.days d).toInt64.toInt = (Date.days d).toInt := Int32.toInt_toInt64 _
        have c1 : (-100000000 : Int64).toInt = -100000000 := rfl
        have c2 : (100000000 : Int64).toInt = 100000000 := rfl
        have c3 : (86400000000 : Int64).toInt = 86400000000 := rfl
        rw [e] at h1 h2
        rw [c1] at h1
        rw [c2] at h2
        have m : ((Date.days d).toInt64 * 86400000000).toInt = (Date.days d).toInt * 86400000000 := by
          rw [Int64.toInt_mul, e, c3]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [h, m, Int.mul_ediv_cancel _ (by decide)]
      · rfl)

def year := part (fun z => Int32.ofInt (Timestamp.civil z).1) yearI fun x => yearI_eq x
def month := part (fun z => Int32.ofInt (Timestamp.civil z).2.1) monthI fun x => monthI_eq x
def day := part (fun z => Int32.ofInt (Timestamp.civil z).2.2) dayI fun x => dayI_eq x
def weekday := part (fun z => Int32.ofInt ((z + 3) % 7 + 1)) weekdayI fun x => weekdayI_eq x
def quarter := part (fun z => Int32.ofInt (((Timestamp.civil z).2.1 + 2) / 3 : Nat)) quarterI fun x => quarterI_eq x
def ordinalDay := part (fun z => Int32.ofInt (z - Timestamp.daysOf (Timestamp.civil z).1 1 1 + 1)) ordinalDayI fun x => ordinalDayI_eq x

/-- O dia de um instante. -/
def ofTimestamp : Kern1 (t := .timestamp) (u := .date) (fun t => some (Timestamp.date t)) :=
  (Kern1.total (t := .timestamp) (u := .date) (fun t => ⟨(daysI (Timestamp.micros t)).toInt32⟩)).congr (fun t => by
    rw [toInt32_eq, toInt_daysI]; rfl)

end DateKern

instance : CastT .timestamp .date where
  cast t := some (Timestamp.date t)
  castK := DateKern.ofTimestamp
instance : CastT .date .timestamp where
  cast := Date.toTimestamp

/-- O espaço de nomes `.dt` de uma expressão `date`. -/
structure DateExpr (σ : Schema) where
  e : Expr σ .date

instance : DtT .date DateExpr := ⟨fun e => ⟨e⟩⟩

/-- `.dt.date()`: o dia do instante. -/
def DtExpr.date {σ : Schema} (d : DtExpr σ) : Expr σ .date :=
  .mapK (t := .timestamp) (u := .date) "dt.date" (fun t => some (Timestamp.date t)) DateKern.ofTimestamp d.e

theorem DtExpr.eval_date {σ : Schema} (d : DtExpr σ) (r : Row σ) : d.date.eval r = (d.e.eval r).map Timestamp.date := by
  simp only [date, Expr.eval]; cases d.e.eval r <;> rfl

namespace DateExpr
variable {σ : Schema}

/-- `.dt.year()`. -/
def year (d : DateExpr σ) : Expr σ .int32 := .mapK (t := .date) (u := .int32) "dt.year" (fun t => some (Date.year t)) DateKern.year d.e
/-- `.dt.month()`, 1 a 12. -/
def month (d : DateExpr σ) : Expr σ .int32 := .mapK (t := .date) (u := .int32) "dt.month" (fun t => some (Date.month t)) DateKern.month d.e
/-- `.dt.day()`, 1 a 31. -/
def day (d : DateExpr σ) : Expr σ .int32 := .mapK (t := .date) (u := .int32) "dt.day" (fun t => some (Date.day t)) DateKern.day d.e
/-- `.dt.weekday()`: 1 é segunda, 7 é domingo. -/
def weekday (d : DateExpr σ) : Expr σ .int32 := .mapK (t := .date) (u := .int32) "dt.weekday" (fun t => some (Date.weekday t)) DateKern.weekday d.e
/-- `.dt.quarter()`, 1 a 4. -/
def quarter (d : DateExpr σ) : Expr σ .int32 := .mapK (t := .date) (u := .int32) "dt.quarter" (fun t => some (Date.quarter t)) DateKern.quarter d.e
/-- `.dt.ordinal_day()`, 1 a 366. -/
def ordinalDay (d : DateExpr σ) : Expr σ .int32 :=
  .mapK (t := .date) (u := .int32) "dt.ordinal_day" (fun t => some (Date.ordinalDay t)) DateKern.ordinalDay d.e
/-- `.dt.truncate(every)`: começo do intervalo. `(col "d").dt.truncate (.mo 1)`. -/
def truncate (d : DateExpr σ) (every : Timestamp.Every) : Expr σ .date :=
  .map (t := .date) (u := .date) s!"dt.truncate[{every.toStr}]" (Date.truncate every) d.e

theorem eval_year (d : DateExpr σ) (r : Row σ) : d.year.eval r = (d.e.eval r).map Date.year := by
  simp only [year, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_month (d : DateExpr σ) (r : Row σ) : d.month.eval r = (d.e.eval r).map Date.month := by
  simp only [month, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_day (d : DateExpr σ) (r : Row σ) : d.day.eval r = (d.e.eval r).map Date.day := by
  simp only [day, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_weekday (d : DateExpr σ) (r : Row σ) : d.weekday.eval r = (d.e.eval r).map Date.weekday := by
  simp only [weekday, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_quarter (d : DateExpr σ) (r : Row σ) : d.quarter.eval r = (d.e.eval r).map Date.quarter := by
  simp only [quarter, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_ordinalDay (d : DateExpr σ) (r : Row σ) : d.ordinalDay.eval r = (d.e.eval r).map Date.ordinalDay := by
  simp only [ordinalDay, Expr.eval]; cases d.e.eval r <;> rfl
theorem eval_truncate (d : DateExpr σ) (every : Timestamp.Every) (r : Row σ) :
    (d.truncate every).eval r = (d.e.eval r).bind (Date.truncate every) := rfl

end DateExpr
end Tabulean
