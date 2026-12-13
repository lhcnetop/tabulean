import Tabulean.Api.Syntax

/-! # Data e hora: `e.dt.…` (o `.dt` do polars)

`(col "inicio").dt.hour`, `(col "inicio").dt.truncate (.h 1)`. Colunas `timestamp`
(microssegundos desde 1970-01-01, sem fuso). Elemento a elemento, com nulo propagado.
Partes de data são `int32` (no polars, `year` é `Int32` e as outras são `Int8`).

**Padrão para acrescentar uma operação**: a função sobre `Timestamp`, uma especificação dela em
`Int` (como `hour_spec`), a versão em `DtExpr` com `Expr.map` e o teorema `eval_…`. -/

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

/-- Dias desde 1970-01-01 do dia `d/m/y` (algoritmo `days_from_civil` de H. Hinnant; inverso de `civil`). -/
def daysOf (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let doy : Int := ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat)
  era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + doy) - 719468

/-- Instante a partir de microssegundos; `none` se não couber em `Int64`. -/
def ofInt? (x : Int) : Option Timestamp :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some ⟨Int64.ofInt x⟩ else none

theorem toInt_of_ofInt? {x : Int} {t : Timestamp} (h : ofInt? x = some t) : t.micros.toInt = x := by
  unfold ofInt? at h
  split at h
  · cases h; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  · cases h

/-- `pl.datetime(y, m, d, h, mi, s)`, para literais: `lit (Timestamp.datetime 2023 1 31)`. -/
def datetime (y : Int) (m d : Nat) (h mi s us : Nat := 0) : Timestamp :=
  ⟨Int64.ofInt (daysOf y m d * dayUs + ((h * 3600 + mi * 60 + s) * 1000000 + us : Nat))⟩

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

/-- Maior múltiplo de `len` (a partir de `origin`) que não passa de `x`; `len = 0` devolve `x`. -/
def floorTo (x len origin : Int) : Int := if len = 0 then x else x - (x - origin) % len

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

/-- O espaço de nomes `.dt` de uma expressão de data. -/
structure DtExpr (σ : Schema) where
  e : Expr σ .timestamp

/-- `pl.col(x).dt`. -/
def Expr.dt {σ : Schema} (e : Expr σ .timestamp) : DtExpr σ := ⟨e⟩

namespace DtExpr
variable {σ : Schema}

/-- `.dt.year()`. -/
def year (d : DtExpr σ) : Expr σ .int32 := .map "dt.year" (fun t => some (Timestamp.year t)) d.e

theorem eval_year (d : DtExpr σ) (r : Row σ) : d.year.eval r = (d.e.eval r).map Timestamp.year := by
  simp only [year, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.hour()`, 0 a 23. -/
def hour (d : DtExpr σ) : Expr σ .int32 := .map "dt.hour" (fun t => some (Timestamp.hour t)) d.e

/-- **Especificação de `hour`** (o que `Timestamp.hour` significa: `Timestamp.hour_spec`). -/
theorem eval_hour (d : DtExpr σ) (r : Row σ) : d.hour.eval r = (d.e.eval r).map Timestamp.hour := by
  simp only [hour, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.truncate(every)`: começo do intervalo. `(col "t").dt.truncate (.mo 1)`. -/
def truncate (d : DtExpr σ) (every : Timestamp.Every) : Expr σ .timestamp :=
  .map s!"dt.truncate[{every.toStr}]" (Timestamp.truncate every) d.e

/-- **Especificação de `truncate`** (veja `Timestamp.truncate_fixed`). -/
theorem eval_truncate (d : DtExpr σ) (every : Timestamp.Every) (r : Row σ) :
    (d.truncate every).eval r = (d.e.eval r).bind (Timestamp.truncate every) := rfl

end DtExpr
end Tabulean
