import Tabulean.Api.Expr
import Tabulean.Compute.DateInt

/-! # Data e hora: `e.dt.…` (o `.dt` do polars)

`(col "inicio").dt.hour`, `(col "inicio").dt.truncate (.h 1)`. Colunas `timestamp`
(microssegundos desde 1970-01-01, sem fuso). Elemento a elemento, com nulo propagado.
Partes de data são `int32` (no polars, `year` é `Int32` e as outras são `Int8`).

**Padrão para acrescentar uma operação**: a função sobre `Timestamp`, uma especificação dela em
`Int` (como `hour_spec`), a versão por coluna (`DtKern`, com as contas de `Compute/DateInt.lean`), a versão
em `DtExpr` com `Expr.mapK` e o teorema `eval_…`. -/

namespace Tabulean

namespace Timestamp

/-- Microssegundos num dia. -/
def dayUs : Int := 86400000000

/-- Dias inteiros desde 1970-01-01 (arredonda para baixo, também antes de 1970). -/
def days (t : Timestamp) : Int := t.micros.toInt / dayUs

/-- Ano do calendário gregoriano. -/
def year (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).1

/-- Hora do dia, 0 a 23. -/
def hour (t : Timestamp) : Int32 := Int32.ofInt (t.micros.toInt / 3600000000 % 24)

/-- **`days` e `hour` decompõem o instante**: dia, hora e um resto menor que uma hora. -/
theorem hour_spec (t : Timestamp) : 0 ≤ t.hour.toInt ∧ t.hour.toInt ≤ 23 ∧
    ∃ resto : Int, 0 ≤ resto ∧ resto < 3600000000 ∧
      t.micros.toInt = t.days * dayUs + t.hour.toInt * 3600000000 + resto := by
  have e : t.hour.toInt = t.micros.toInt / 3600000000 % 24 := by
    unfold hour
    exact Int32.toInt_ofInt_of_le (by omega) (by omega)
  rw [e]
  refine ⟨by omega, by omega, t.micros.toInt % 3600000000, by omega, by omega, ?_⟩
  unfold days dayUs; omega

/-- Mês do ano, 1 a 12. -/
def month (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).2.1

/-- Dia do mês, 1 a 31. -/
def day (t : Timestamp) : Int32 := Int32.ofInt (civil t.days).2.2

/-- Dia da semana, de 1 (segunda) a 7 (domingo). O dia 0, 1970-01-01, é quinta. -/
def weekday (t : Timestamp) : Int32 := Int32.ofInt ((t.days + 3) % 7 + 1)

/-- **`weekday`**: de 1 a 7, e voltando `weekday - 1` dias chega-se a uma segunda-feira, isto é, a
um número inteiro de semanas de 1970-01-05 (o dia 4). -/
theorem weekday_spec (t : Timestamp) : 1 ≤ t.weekday.toInt ∧ t.weekday.toInt ≤ 7 ∧
    (t.days - (t.weekday.toInt - 1) - 4) % 7 = 0 := by
  have e : t.weekday.toInt = (t.days + 3) % 7 + 1 := by
    unfold weekday; exact Int32.toInt_ofInt_of_le (by omega) (by omega)
  rw [e]; omega

/-- Instante a partir de microssegundos; `none` se não couber em `Int64`. -/
def ofInt? (x : Int) : Option Timestamp :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some ⟨Int64.ofInt x⟩ else none

theorem toInt_of_ofInt? {x : Int} {t : Timestamp} (h : ofInt? x = some t) : t.micros.toInt = x := by
  unfold ofInt? at h
  split at h
  · cases h; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  · cases h

/-- Número de dias do mês `m` do ano `y` (gregoriano). -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m = 2 then (if y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0) then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A data e a hora existem, e o instante cabe em `Int64` (anos de −290 000 a 290 000). -/
abbrev ValidDatetime (y : Int) (m d h mi s us : Nat) : Prop :=
  (-290000 ≤ y ∧ y ≤ 290000) ∧ (1 ≤ m ∧ m ≤ 12) ∧ (1 ≤ d ∧ d ≤ daysInMonth y m) ∧
    h < 24 ∧ mi < 60 ∧ s < 60 ∧ us < 1000000

/-- Fecha `ValidDatetime …` para literais, ou usa uma hipótese do contexto. -/
macro "valid_datetime" : tactic => `(tactic| first
  | assumption
  | decide
  | fail "data ou hora inválida (ou os valores não são literais).\nPara valores de execução, use `if h : Timestamp.ValidDatetime … then … else …`.")

/-- `pl.datetime(y, m, d, h, mi, s)`, para literais: `lit (Timestamp.datetime 2023 1 31)`.
Uma data que não existe (`datetime 2023 13 1`) é erro de **compilação**. -/
def datetime (y : Int) (m d : Nat) (h mi s us : Nat := 0)
    (_valid : ValidDatetime y m d h mi s us := by valid_datetime) : Timestamp :=
  ⟨Int64.ofInt (daysOf y m d * dayUs + ((h * 3600 + mi * 60 + s) * 1000000 + us : Nat))⟩

/-- **`datetime` é exato**: o instante é o dia mais a hora, sem estouro de `Int64`. -/
theorem toInt_datetime (y : Int) (m d h mi s us : Nat) (v : ValidDatetime y m d h mi s us) :
    (datetime y m d h mi s us v).micros.toInt =
      daysOf y m d * dayUs + ((h * 3600 + mi * 60 + s) * 1000000 + us : Nat) := by
  obtain ⟨hy, hm, hd, hh⟩ := v
  have hd' : d ≤ 31 := by have := hd.2; unfold daysInMonth at this; split at this <;> split at this <;> omega
  have hb : -106700000 ≤ daysOf y m d ∧ daysOf y m d ≤ 106700000 := by
    unfold daysOf; dsimp only; split <;> omega
  unfold datetime dayUs
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- O dia e a hora de `datetime` são os que foram dados. -/
theorem days_hour_datetime (y : Int) (m d h mi s us : Nat) (v : ValidDatetime y m d h mi s us) :
    (datetime y m d h mi s us v).days = daysOf y m d ∧ (datetime y m d h mi s us v).hour.toInt = h := by
  have e := toInt_datetime y m d h mi s us v
  obtain ⟨h0, h1, r, hr0, hr1, hs⟩ := hour_spec (datetime y m d h mi s us v)
  have ⟨_, _, _, hh, hmi, hse, hus⟩ := v
  rw [e] at hs
  have hd : (datetime y m d h mi s us v).days = daysOf y m d := by
    unfold days; rw [e]; unfold dayUs; omega
  refine ⟨hd, ?_⟩
  rw [hd] at hs; omega

/-- Duração dos intervalos de `truncate`: `.h 1` é o `"1h"` do polars, `.mo 3` é `"3mo"`. -/
inductive Every where
  | us (n : Nat) | ms (n : Nat) | s (n : Nat) | m (n : Nat) | h (n : Nat) | d (n : Nat) | w (n : Nat)
  | mo (n : Nat) | q (n : Nat) | y (n : Nat)
  deriving DecidableEq, Repr

namespace Every

/-- Intervalos de tamanho fixo: (tamanho, origem), em microssegundos. As semanas começam na
segunda-feira: a origem é 1970-01-05. -/
def fixed? : Every → Option (Int × Int)
  | us n => some (n, 0)
  | ms n => some (n * 1000, 0)
  | s n => some (n * 1000000, 0)
  | m n => some (n * 60000000, 0)
  | h n => some (n * 3600000000, 0)
  | d n => some (n * dayUs, 0)
  | w n => some (n * (7 * dayUs), 4 * dayUs)
  | mo _ | q _ | y _ => none

/-- Intervalos de calendário, em meses (contados a partir de 1970-01). -/
def months : Every → Nat
  | mo n => n
  | q n => 3 * n
  | y n => 12 * n
  | _ => 0

/-- Como o polars escreve. -/
def toStr : Every → String
  | us n => s!"{n}us" | ms n => s!"{n}ms" | s n => s!"{n}s" | m n => s!"{n}m" | h n => s!"{n}h"
  | d n => s!"{n}d" | w n => s!"{n}w" | mo n => s!"{n}mo" | q n => s!"{n}q" | y n => s!"{n}y"

end Every

/-- Início do intervalo que contém `t`. `none` só se o início não couber em `Int64` (antes do
ano −290 000). Com duração zero devolve `t`, como o polars. -/
def truncate (e : Every) (t : Timestamp) : Option Timestamp :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo t.micros.toInt len origin
    | none =>
      if e.months = 0 then t.micros.toInt else
      let (y, m, _) := civil t.days
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1 * dayUs

/-- **Especificação de `truncate`** para durações fixas: o resultado é *o* começo de intervalo
(múltiplo de `len` a partir da origem) com `t' ≤ t < t' + len`. -/
theorem truncate_fixed {e : Every} {len origin : Int} (he : e.fixed? = some (len, origin)) (hl : 0 < len)
    {t t' : Timestamp} (h : truncate e t = some t') :
    t'.micros.toInt ≤ t.micros.toInt ∧ t.micros.toInt < t'.micros.toInt + len ∧
      (t'.micros.toInt - origin) % len = 0 := by
  unfold truncate at h
  rw [he] at h
  have h := toInt_of_ofInt? h
  simp only [floorTo, show len ≠ 0 by omega, ite_false] at h
  rw [h]
  have h1 := Int.emod_nonneg (t.micros.toInt - origin) (show len ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (t.micros.toInt - origin) hl
  refine ⟨by omega, by omega, ?_⟩
  rw [show t.micros.toInt - (t.micros.toInt - origin) % len - origin
      = (t.micros.toInt - origin) - (t.micros.toInt - origin) % len by omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_self_sub_emod)

end Timestamp

/-! ## Versões por coluna -/

namespace DtKern
open DateInt

/-- Uma parte da data, com a conta em inteiros de máquina. -/
@[inline] def part (f : Timestamp → Int32) (g : Int64 → Int32) (h : ∀ x, g x = f ⟨x⟩) :
    Kern1 (t := .timestamp) (u := .int32) (fun t => some (f t)) :=
  (Kern1.total (t := .timestamp) (u := .int32) (fun t => g (Timestamp.micros t))).congr (fun t => congrArg some (h t.micros))

def year := part Timestamp.year yearI fun x => yearI_eq x
def month := part Timestamp.month monthI fun x => monthI_eq x
def day := part Timestamp.day dayI fun x => dayI_eq x
def weekday := part Timestamp.weekday weekdayI fun x => weekdayI_eq x
def hour := part Timestamp.hour hourI fun x => hourI_eq x

/-- `f` dada por `g` se todas as linhas passam em `ok`; senão, valor a valor. -/
@[inline] def guarded (f : Timestamp → Option Timestamp) (ok : Int64 → Bool) (g : Int64 → Int64)
    (hg : ∀ x, ok x = true → f ⟨x⟩ = some ⟨g x⟩) : Kern1 (t := .timestamp) (u := .timestamp) f where
  run {n} h c :=
    if Utf8.allFin n (fun i => ok (Timestamp.micros (DType.load .timestamp c.data i))) 0 then
      (Kern1.total (t := .timestamp) (u := .timestamp) (fun t => ⟨g (Timestamp.micros t)⟩)).run h c
    else (Kern1.slow (t := .timestamp) (u := .timestamp) f).run h c
  ok {n} h c i := by
    split
    · rename_i k
      rw [Kern1.ok, Column.get_eq_vget]
      cases vget c.valid i
      · rfl
      · exact (hg _ (Utf8.allFin_spec _ _ 0 k i (Nat.zero_le _))).symm
    · exact Kern1.ok _ h c i

theorem ofInt?_eq {x : Int} {y : Int64} (h : y.toInt = x) : Timestamp.ofInt? x = some ⟨y⟩ := by
  have h1 := y.le_toInt
  have h2 := y.toInt_lt
  unfold Timestamp.ofInt?
  rw [ite_eq_left (by omega), ← h, Int64.ofInt_toInt]

/-- `truncate` com as contas em `Int64`, para as durações e datas em que elas não estouram. -/
def truncate (e : Timestamp.Every) : Kern1 (t := .timestamp) (u := .timestamp) (Timestamp.truncate e) :=
  match he : e.fixed? with
  | some (len, origin) =>
    if h : 0 < len ∧ len ≤ 2 ^ 61 ∧ 0 ≤ origin ∧ origin ≤ 2 ^ 61 then
      let l := Int64.ofInt len
      let o := Int64.ofInt origin
      guarded _ (fun x => decide (-4611686018427387904 ≤ x)) (fun x => floorI l o x) (by
        intro x hx
        have hx := Int64.le_iff_toInt_le.mp (of_decide_eq_true hx)
        have hl : l.toInt = len := Int64.toInt_ofInt_of_le (by omega) (by omega)
        have ho : o.toInt = origin := Int64.toInt_ofInt_of_le (by omega) (by omega)
        unfold Timestamp.truncate
        rw [he]
        refine ofInt?_eq ?_
        rw [toInt_floorI (by omega) (by omega) (by omega) (by omega) hx, hl, ho])
    else .slow _
  | none =>
    if h : 0 < e.months ∧ e.months ≤ 12000 then
      let m := Int64.ofInt e.months
      guarded _ (fun x => decide (-8640000000000000000 ≤ x) && decide (x ≤ 8640000000000000000)) (fun x => monthsI m x) (by
        intro x hx
        have hx := Bool.and_eq_true_iff.mp hx
        have h1 := Int64.le_iff_toInt_le.mp (of_decide_eq_true hx.1)
        have h2 := Int64.le_iff_toInt_le.mp (of_decide_eq_true hx.2)
        have hm : m.toInt = e.months := Int64.toInt_ofInt_of_le (by omega) (by omega)
        have key := (toInt_monthsI (m := m) (x := x) (by omega) (by omega) h1 h2).1
        unfold Timestamp.truncate
        rw [he]
        refine ofInt?_eq ?_
        simp only
        rw [ite_eq_right (by omega), key, hm]; rfl)
    else .slow _

end DtKern

/-- O espaço de nomes `.dt` de uma expressão de data. -/
structure DtExpr (σ : Schema) where
  e : Expr σ .timestamp

/-- Os tipos que têm `.dt`, e o espaço de nomes de cada um: `DtExpr` para `timestamp` e `DateExpr` para `date`. -/
class DtT (t : DType) (Ns : outParam (Schema → Type)) where
  ns : {σ : Schema} → Expr σ t → Ns σ

instance : DtT .timestamp DtExpr := ⟨fun e => ⟨e⟩⟩

/-- `pl.col(x).dt`. -/
def Expr.dt {σ : Schema} {t : DType} {Ns : Schema → Type} [I : DtT t Ns] (e : Expr σ t) : Ns σ := I.ns e

namespace DtExpr
variable {σ : Schema}

/-- `.dt.year()`. -/
def year (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.year" (fun t => some (Timestamp.year t)) DtKern.year d.e

theorem eval_year (d : DtExpr σ) (r : Row σ) : d.year.eval r = (d.e.eval r).map Timestamp.year := by
  simp only [year, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.month()`, 1 a 12. -/
def month (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.month" (fun t => some (Timestamp.month t)) DtKern.month d.e

theorem eval_month (d : DtExpr σ) (r : Row σ) : d.month.eval r = (d.e.eval r).map Timestamp.month := by
  simp only [month, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.day()`, 1 a 31. -/
def day (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.day" (fun t => some (Timestamp.day t)) DtKern.day d.e

theorem eval_day (d : DtExpr σ) (r : Row σ) : d.day.eval r = (d.e.eval r).map Timestamp.day := by
  simp only [day, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.weekday()`: 1 é segunda, 7 é domingo. -/
def weekday (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.weekday" (fun t => some (Timestamp.weekday t)) DtKern.weekday d.e

/-- **Especificação de `weekday`** (veja `Timestamp.weekday_spec`). -/
theorem eval_weekday (d : DtExpr σ) (r : Row σ) : d.weekday.eval r = (d.e.eval r).map Timestamp.weekday := by
  simp only [weekday, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.hour()`, 0 a 23. -/
def hour (d : DtExpr σ) : Expr σ .int32 := .mapK (t := .timestamp) (u := .int32) "dt.hour" (fun t => some (Timestamp.hour t)) DtKern.hour d.e

/-- **Especificação de `hour`** (o que `Timestamp.hour` significa: `Timestamp.hour_spec`). -/
theorem eval_hour (d : DtExpr σ) (r : Row σ) : d.hour.eval r = (d.e.eval r).map Timestamp.hour := by
  simp only [hour, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.truncate(every)`: começo do intervalo. `(col "t").dt.truncate (.mo 1)`. -/
def truncate (d : DtExpr σ) (every : Timestamp.Every) : Expr σ .timestamp :=
  .mapK (t := .timestamp) (u := .timestamp) s!"dt.truncate[{every.toStr}]" (Timestamp.truncate every) (DtKern.truncate every) d.e

/-- **Especificação de `truncate`** (veja `Timestamp.truncate_fixed`). -/
theorem eval_truncate (d : DtExpr σ) (every : Timestamp.Every) (r : Row σ) :
    (d.truncate every).eval r = (d.e.eval r).bind (Timestamp.truncate every) := rfl

end DtExpr
end Tabulean
