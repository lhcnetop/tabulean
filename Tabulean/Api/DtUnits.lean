import Tabulean.Api.DtDate
import Tabulean.Api.DtDiff

/-! # Instantes em milissegundos e em nanossegundos

`timestamp` conta microssegundos e é o tipo de sempre. `timestampMs` e `timestampNs` são para os dados que vêm nessas unidades: nada se
perde na leitura, e o `.dt` deles tem as mesmas funções.

**Trocar de unidade** é `cast`:
* para uma unidade menos precisa, arredonda para baixo, também antes de 1970 (`Stamp.conv_floor`);
* para uma mais precisa, é exato (`Stamp.conv_exact`), e dá nulo só se a data não couber (`Stamp.conv_none`): `timestampNs` vai de 1677 a 2262.

`DataFrame.castExact` recusa a conversão se algum valor mudar. Contas, comparações e `join` entre unidades diferentes não compilam: converta
um dos lados. -/

namespace Tabulean

/-! ## As partes de um instante -/

namespace Instant
open Timestamp (civil daysOf floorTo)
variable {u : TimeUnit}

/-- Dias inteiros desde 1970-01-01 (arredonda para baixo, também antes de 1970). -/
def days (t : Instant u) : Int := t.ticks.toInt / (86400 * u.perSec)

/-- Ano do calendário gregoriano. -/
def year (t : Instant u) : Int32 := Int32.ofInt (civil t.days).1
/-- Mês do ano, 1 a 12. -/
def month (t : Instant u) : Int32 := Int32.ofInt (civil t.days).2.1
/-- Dia do mês, 1 a 31. -/
def day (t : Instant u) : Int32 := Int32.ofInt (civil t.days).2.2
/-- Dia da semana, de 1 (segunda) a 7 (domingo). -/
def weekday (t : Instant u) : Int32 := Int32.ofInt ((t.days + 3) % 7 + 1)
/-- Trimestre, 1 a 4. -/
def quarter (t : Instant u) : Int32 := Int32.ofInt (((civil t.days).2.1 + 2) / 3 : Nat)
/-- Dia do ano, 1 a 366. -/
def ordinalDay (t : Instant u) : Int32 := Int32.ofInt (t.days - daysOf (civil t.days).1 1 1 + 1)
/-- Hora do dia, 0 a 23. -/
def hour (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / (3600 * u.perSec) % 24)
/-- Minuto da hora, 0 a 59. -/
def minute (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / (60 * u.perSec) % 60)
/-- Segundo do minuto, 0 a 59. -/
def second (t : Instant u) : Int32 := Int32.ofInt (t.ticks.toInt / u.perSec % 60)
/-- A fração do segundo, em partes de `1/k` de segundo. -/
def frac (k : Int) (t : Instant u) : Int := t.ticks.toInt % u.perSec * k / u.perSec
/-- Milissegundos desde o começo do segundo, 0 a 999. -/
def millisecond (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000)
/-- Microssegundos desde o começo do segundo, 0 a 999999. -/
def microsecond (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000000)
/-- Nanossegundos desde o começo do segundo, 0 a 999999999. -/
def nanosecond (t : Instant u) : Int32 := Int32.ofInt (t.frac 1000000000)

theorem toInt_frac (t : Instant u) {k : Int} (h : k = 1000 ∨ k = 1000000 ∨ k = 1000000000) :
    (Int32.ofInt (t.frac k)).toInt = t.ticks.toInt % u.perSec * k / u.perSec := by
  unfold frac
  rcases h with rfl | rfl | rfl <;> cases u <;> simp only [TimeUnit.perSec] <;> exact Int32.toInt_ofInt_of_le (by omega) (by omega)

/-- **As partes decompõem o instante**, sem sobra: dia, hora, minuto, segundo e nanossegundo, cada um na sua faixa. -/
theorem time_spec (t : Instant u) :
    t.ticks.toInt * 1000000000 =
        ((t.days * 86400 + t.hour.toInt * 3600 + t.minute.toInt * 60 + t.second.toInt) * 1000000000 + t.nanosecond.toInt) * u.perSec ∧
      (0 ≤ t.hour.toInt ∧ t.hour.toInt < 24) ∧ (0 ≤ t.minute.toInt ∧ t.minute.toInt < 60) ∧ (0 ≤ t.second.toInt ∧ t.second.toInt < 60) ∧
      (0 ≤ t.nanosecond.toInt ∧ t.nanosecond.toInt < 1000000000) := by
  have h : t.hour.toInt = t.ticks.toInt / (3600 * u.perSec) % 24 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have m : t.minute.toInt = t.ticks.toInt / (60 * u.perSec) % 60 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have s : t.second.toInt = t.ticks.toInt / u.perSec % 60 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  have n : t.nanosecond.toInt = t.ticks.toInt % u.perSec * 1000000000 / u.perSec := t.toInt_frac (by simp)
  rw [h, m, s, n]
  unfold days
  cases u <;> simp only [TimeUnit.perSec] <;> omega

/-- `millisecond` e `microsecond` são `nanosecond` sem as últimas casas. -/
theorem subsecond_spec (t : Instant u) :
    t.millisecond.toInt = t.nanosecond.toInt / 1000000 ∧ t.microsecond.toInt = t.nanosecond.toInt / 1000 := by
  have a : t.millisecond.toInt = t.ticks.toInt % u.perSec * 1000 / u.perSec := t.toInt_frac (by simp)
  have b : t.microsecond.toInt = t.ticks.toInt % u.perSec * 1000000 / u.perSec := t.toInt_frac (by simp)
  have n : t.nanosecond.toInt = t.ticks.toInt % u.perSec * 1000000000 / u.perSec := t.toInt_frac (by simp)
  rw [a, b, n]
  cases u <;> simp only [TimeUnit.perSec] <;> omega

/-- Instante a partir do número de unidades; `none` se não couber em `Int64`. -/
def ofInt? (x : Int) : Option (Instant u) :=
  if -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 then some ⟨Int64.ofInt x⟩ else none

theorem toInt_of_ofInt? {x : Int} {t : Instant u} (h : ofInt? x = some t) : t.ticks.toInt = x := by
  unfold ofInt? at h
  split at h
  · cases h; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  · cases h

theorem ofInt?_eq {x : Int} {y : Int64} (h : y.toInt = x) : (ofInt? x : Option (Instant u)) = some ⟨y⟩ := by
  have h1 := y.le_toInt
  have h2 := y.toInt_lt
  unfold ofInt?
  rw [ite_eq_left (by omega), ← h, Int64.ofInt_toInt]

/-- O dia do instante. `none` só em milissegundos, além do ano 5 milhões: em nanossegundos sempre há (`date_ns`). -/
def date (t : Instant u) : Option Date := Date.ofInt? t.days

theorem date_ns (t : TimestampNs) : ∃ d, t.date = some d ∧ d.days.toInt = t.days := by
  have h1 := t.ticks.le_toInt
  have h2 := t.ticks.toInt_lt
  have b : -2147483648 ≤ t.days ∧ t.days ≤ 2147483647 := by unfold days; simp only [TimeUnit.perSec]; omega
  exact ⟨⟨Int32.ofInt t.days⟩, by unfold date Date.ofInt?; rw [ite_eq_left b], Int32.toInt_ofInt_of_le (by omega) (by omega)⟩

/-- **As partes da data são as do instante.** -/
theorem date_parts {t : Instant u} {d : Date} (h : t.date = some d) : d.year = t.year ∧ d.month = t.month ∧ d.day = t.day ∧
    d.weekday = t.weekday ∧ d.quarter = t.quarter ∧ d.ordinalDay = t.ordinalDay := by
  simp only [Date.year, Date.month, Date.day, Date.weekday, Date.quarter, Date.ordinalDay, Date.toInt_of_ofInt? h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A meia-noite do dia; `none` se não couber (em nanossegundos, fora de 1677 a 2262). -/
def ofDate (d : Date) : Option (Instant u) := ofInt? (d.days.toInt * (86400 * u.perSec))

/-- O dia da meia-noite de `d` é `d`. -/
theorem date_ofDate {d : Date} {t : Instant u} (h : ofDate d = some t) : t.date = some d := by
  have h := toInt_of_ofInt? h
  have h1 := d.days.le_toInt
  have h2 := d.days.toInt_lt
  have e : t.days = d.days.toInt := by
    unfold days; rw [h]; exact Int.mul_ediv_cancel _ (by cases u <;> decide)
  unfold date Date.ofInt?
  rw [e, ite_eq_left (by omega), Int32.ofInt_toInt]

/-- Começo do intervalo que contém `t`. Os intervalos são contados na unidade da coluna: `.us 1` não muda um `timestampMs`, e `.us 1500`
vale 1 ms, como no polars. `none` só se o começo não couber em `Int64`. -/
def truncate (e : Timestamp.Every) (t : Instant u) : Option (Instant u) :=
  ofInt? <| match e.fixed? with
    | some (len, origin) => floorTo t.ticks.toInt (len * u.perSec / 1000000) (origin * u.perSec / 1000000)
    | none =>
      if e.months = 0 then t.ticks.toInt else
      let (y, m, _) := civil t.days
      let k := floorTo ((y - 1970) * 12 + ((m : Int) - 1)) e.months 0
      daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1 * (86400 * u.perSec)

/-- **Especificação de `truncate`** para durações fixas, com `len` e `origin` na unidade da coluna: o resultado é *o* começo de intervalo com
`t' ≤ t < t' + len`. -/
theorem truncate_fixed {e : Timestamp.Every} {l o len origin : Int} (he : e.fixed? = some (l, o)) (hlen : l * u.perSec / 1000000 = len)
    (ho : o * u.perSec / 1000000 = origin) (hl : 0 < len) {t t' : Instant u} (h : truncate e t = some t') :
    t'.ticks.toInt ≤ t.ticks.toInt ∧ t.ticks.toInt < t'.ticks.toInt + len ∧ (t'.ticks.toInt - origin) % len = 0 := by
  unfold truncate at h
  rw [he] at h
  have h := toInt_of_ofInt? h
  simp only [hlen, ho, floorTo, show len ≠ 0 by omega, ite_false] at h
  rw [h]
  have h1 := Int.emod_nonneg (t.ticks.toInt - origin) (show len ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (t.ticks.toInt - origin) hl
  refine ⟨by omega, by omega, ?_⟩
  rw [show t.ticks.toInt - (t.ticks.toInt - origin) % len - origin
      = (t.ticks.toInt - origin) - (t.ticks.toInt - origin) % len by omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_self_sub_emod)

/-- Unidades em um dia. -/
@[inline] def perDay : TimeUnit → Int64
  | .ms => 86400000
  | .ns => 86400000000000

theorem toInt_perDay (u : TimeUnit) : (perDay u).toInt = 86400 * u.perSec := by cases u <;> rfl

/-- Dias inteiros de `b` até `a`, na direção do zero. -/
@[inline] def totalDays (a b : Instant u) : Int64 := (a.ticks - b.ticks) / perDay u

/-- **`totalDays` é a divisão da diferença, sem estouro**, se ela cabe em `Int64`. -/
theorem toInt_totalDays (a b : Instant u) (h1 : -9223372036854775808 ≤ a.ticks.toInt - b.ticks.toInt)
    (h2 : a.ticks.toInt - b.ticks.toInt ≤ 9223372036854775807) :
    (totalDays a b).toInt = (a.ticks.toInt - b.ticks.toInt).tdiv (86400 * u.perSec) := by
  have e : (a.ticks - b.ticks).toInt = a.ticks.toInt - b.ticks.toInt := by
    rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold totalDays
  rw [Int64.toInt_div_of_ne_right _ _ (by cases u <;> decide), e, toInt_perDay]

end Instant

/-- `pl.datetime(…)` em milissegundos, para literais: `lit (TimestampMs.datetime 2023 1 31)`. Uma data que não existe é erro de
**compilação**. -/
def TimestampMs.datetime (y : Int) (m d : Nat) (h mi s ms : Nat := 0)
    (_valid : Timestamp.ValidDatetime y m d h mi s 0 ∧ ms < 1000 := by valid_datetime) : TimestampMs :=
  ⟨Int64.ofInt (Timestamp.daysOf y m d * 86400000 + ((h * 3600 + mi * 60 + s) * 1000 + ms : Nat))⟩

/-- **`datetime` é exato**, sem estouro. -/
theorem TimestampMs.toInt_datetime (y : Int) (m d h mi s ms : Nat) (v : Timestamp.ValidDatetime y m d h mi s 0 ∧ ms < 1000) :
    (datetime y m d h mi s ms v).ticks.toInt = Timestamp.daysOf y m d * 86400000 + ((h * 3600 + mi * 60 + s) * 1000 + ms : Nat) := by
  obtain ⟨⟨hy, hm, hd, hh⟩, hf⟩ := v
  have hd' : d ≤ 31 := by have := hd.2; unfold Timestamp.daysInMonth at this; split at this <;> split at this <;> omega
  have hb : -106700000 ≤ Timestamp.daysOf y m d ∧ Timestamp.daysOf y m d ≤ 106700000 := by
    unfold Timestamp.daysOf; dsimp only; split <;> omega
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- `pl.datetime(…)` em nanossegundos, para literais, de 1678 a 2261. -/
def TimestampNs.datetime (y : Int) (m d : Nat) (h mi s ns : Nat := 0)
    (_valid : Timestamp.ValidDatetime y m d h mi s 0 ∧ ns < 1000000000 ∧ 1678 ≤ y ∧ y ≤ 2261 := by valid_datetime) : TimestampNs :=
  ⟨Int64.ofInt (Timestamp.daysOf y m d * 86400000000000 + ((h * 3600 + mi * 60 + s) * 1000000000 + ns : Nat))⟩

/-- **`datetime` é exato**, sem estouro. -/
theorem TimestampNs.toInt_datetime (y : Int) (m d h mi s ns : Nat)
    (v : Timestamp.ValidDatetime y m d h mi s 0 ∧ ns < 1000000000 ∧ 1678 ≤ y ∧ y ≤ 2261) :
    (datetime y m d h mi s ns v).ticks.toInt =
      Timestamp.daysOf y m d * 86400000000000 + ((h * 3600 + mi * 60 + s) * 1000000000 + ns : Nat) := by
  obtain ⟨⟨_, hm, hd, hh⟩, hf, hy⟩ := v
  have hd' : d ≤ 31 := by have := hd.2; unfold Timestamp.daysInMonth at this; split at this <;> split at this <;> omega
  have hb : -106750 ≤ Timestamp.daysOf y m d ∧ Timestamp.daysOf y m d ≤ 106750 := by
    unfold Timestamp.daysOf; dsimp only
    have q : ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat) ≤ 400 := by omega
    have q' : m ≤ 2 → 306 ≤ ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat) := by omega
    generalize ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat) = x at q q'
    generalize hz : (if m ≤ 2 then y - 1 else y) = z
    have hz : (1677 ≤ z ∧ z ≤ 2260 ∧ 306 ≤ x) ∨ (1678 ≤ z ∧ z ≤ 2261) := by split at hz <;> omega
    have he : z / 400 = 4 ∨ z / 400 = 5 := by omega
    rcases hz with hz | hz <;> rcases he with he | he <;> rw [he] <;> omega
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-! ## Trocar de unidade -/

/-- Os tipos de instante: quantas unidades há num segundo e como se lê e se faz um valor. -/
class Stamp (t : DType) where
  perSec : Int
  ticks : t.Val → Int64
  make : Int64 → t.Val
  ticks_make : ∀ x, ticks (make x) = x
  make_ticks : ∀ x, make (ticks x) = x

instance : Stamp .timestamp := ⟨1000000, Timestamp.micros, Timestamp.mk, fun _ => rfl, fun _ => rfl⟩
instance : Stamp .timestampMs := ⟨1000, Instant.ticks, Instant.mk, fun _ => rfl, fun _ => rfl⟩
instance : Stamp .timestampNs := ⟨1000000000, Instant.ticks, Instant.mk, fun _ => rfl, fun _ => rfl⟩

namespace Stamp
open DateInt
variable {t u : DType} [Stamp t] [Stamp u]

/-- O mesmo instante na unidade de `u`, arredondado para baixo; `none` se não couber em `Int64`. É o que `cast` faz. -/
def conv (t u : DType) [Stamp t] [Stamp u] (x : t.Val) : Option u.Val :=
  let y := (ticks x).toInt * perSec u / perSec t
  if -9223372036854775808 ≤ y ∧ y ≤ 9223372036854775807 then some (make (Int64.ofInt y)) else none

theorem conv_down {k : Int64} (hk : 0 < k.toInt) (hu : 0 < perSec u) (h : perSec t = k.toInt * perSec u) (x : t.Val) :
    conv t u x = some (make (fdivI (ticks x) k)) := by
  have e : (ticks x).toInt * perSec u / perSec t = (fdivI (ticks x) k).toInt := by
    rw [h, toInt_fdivI _ _ hk, Int.mul_ediv_mul_of_pos_left _ _ hu]
  have h1 := (fdivI (ticks x) k).le_toInt
  have h2 := (fdivI (ticks x) k).toInt_lt
  unfold conv
  simp only [e]
  rw [ite_eq_left (by omega), Int64.ofInt_toInt]

/-- **Para uma unidade `k` vezes menos precisa**, há sempre resultado, e ele é o arredondamento para baixo: `y * k ≤ x < (y + 1) * k`. -/
theorem conv_floor {k : Int} (hk : 0 < k) (hk' : k < 2 ^ 63) (hu : 0 < perSec u) (h : perSec t = k * perSec u) (x : t.Val) :
    ∃ y : u.Val, conv t u x = some y ∧ (ticks y).toInt = (ticks x).toInt / k ∧
      (ticks y).toInt * k ≤ (ticks x).toInt ∧ (ticks x).toInt < ((ticks y).toInt + 1) * k := by
  have e : (Int64.ofInt k).toInt = k := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hy : (ticks (make (t := u) (fdivI (ticks x) (Int64.ofInt k)))).toInt = (ticks x).toInt / k := by
    rw [ticks_make, toInt_fdivI _ _ (by omega), e]
  refine ⟨_, conv_down (k := Int64.ofInt k) (by omega) hu (by rw [e]; exact h) x, hy, ?_, ?_⟩
  · rw [hy]; exact Int.ediv_mul_le _ (by omega)
  · rw [hy]; exact Int.lt_ediv_add_one_mul_self _ hk

/-- **Para uma unidade `k` vezes mais precisa**, o resultado é exato. -/
theorem conv_exact {k : Int} (ht : 0 < perSec t) (h : perSec u = k * perSec t) {x : t.Val} {y : u.Val} (e : conv t u x = some y) :
    (ticks y).toInt = (ticks x).toInt * k := by
  have q : (ticks x).toInt * perSec u / perSec t = (ticks x).toInt * k := by
    rw [h, ← Int.mul_assoc, Int.mul_ediv_cancel _ (by omega)]
  unfold conv at e
  simp only [q] at e
  split at e
  · cases e; rw [ticks_make]; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  · cases e

/-- **E só é nulo se não couber em `Int64`.** -/
theorem conv_none {k : Int} (ht : 0 < perSec t) (h : perSec u = k * perSec t) (x : t.Val) :
    conv t u x = none ↔ ¬(-9223372036854775808 ≤ (ticks x).toInt * k ∧ (ticks x).toInt * k ≤ 9223372036854775807) := by
  have q : (ticks x).toInt * perSec u / perSec t = (ticks x).toInt * k := by
    rw [h, ← Int.mul_assoc, Int.mul_ediv_cancel _ (by omega)]
  unfold conv
  simp only [q]
  split <;> simp [*]

/-- Ir para uma unidade mais precisa e voltar não muda o valor. -/
theorem conv_conv {k : Int} (hk : 0 < k) (hk' : k < 2 ^ 63) (ht : 0 < perSec t) (h : perSec u = k * perSec t) {x : t.Val} {y : u.Val}
    (e : conv t u x = some y) : conv u t y = some x := by
  obtain ⟨z, hz, hv, _⟩ := conv_floor (t := u) (u := t) hk hk' ht h y
  rw [hz]
  have : ticks z = ticks x := Int64.toInt_inj.mp (by rw [hv, conv_exact ht h e, Int.mul_ediv_cancel _ (by omega)])
  rw [← make_ticks z, ← make_ticks x, this]

/-- `conv` para uma unidade menos precisa, por coluna. -/
@[inline] def downK (t u : DType) [Stamp t] [Stamp u] (k : Int64) (hk : 0 < k.toInt) (hu : 0 < perSec u) (h : perSec t = k.toInt * perSec u) :
    Kern1 (conv t u) :=
  (Kern1.total (t := t) (u := u) fun x => make (fdivI (ticks x) k)).congr fun x => (conv_down hk hu h x).symm

/-- `conv` para uma unidade `k` vezes mais precisa, por coluna. `m` é o maior valor que cabe. -/
@[inline] def upK (t u : DType) [Stamp t] [Stamp u] (k m : Int64) (ht : 0 < perSec t) (h : perSec u = k.toInt * perSec t)
    (hm : 0 ≤ m.toInt ∧ 0 < k.toInt ∧ m.toInt * k.toInt ≤ 9223372036854775807 ∧ 9223372036854775808 < (m.toInt + 1) * k.toInt) : Kern1 (conv t u) :=
  (Kern1.partial (t := t) (u := u) (fun x => decide (ticks x < -m) || decide (m < ticks x)) fun x => make (ticks x * k)).congr fun x => by
    obtain ⟨h0, hk, hm1, hm2⟩ := hm
    have mb := m.toInt_lt
    have neg : (-m).toInt = -m.toInt := by rw [Int64.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have q : (ticks x).toInt * perSec u / perSec t = (ticks x).toInt * k.toInt := by
      rw [h, ← Int.mul_assoc, Int.mul_ediv_cancel _ (by omega)]
    unfold conv
    simp only [q]
    by_cases b : -m.toInt ≤ (ticks x).toInt ∧ (ticks x).toInt ≤ m.toInt
    · have l1 := Int.mul_le_mul_of_nonneg_right b.1 (show 0 ≤ k.toInt by omega)
      have l2 := Int.mul_le_mul_of_nonneg_right b.2 (show 0 ≤ k.toInt by omega)
      rw [Int.neg_mul] at l1
      rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, neg]; omega), ite_eq_left (by omega),
        ← toInt_mul (a := ticks x) (b := k) (by omega) (by omega), Int64.ofInt_toInt]
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, neg]; omega), ite_eq_right]
      rintro ⟨c1, c2⟩
      by_cases c : m.toInt < (ticks x).toInt
      · have := Int.mul_le_mul_of_nonneg_right (show m.toInt + 1 ≤ (ticks x).toInt by omega) (show 0 ≤ k.toInt by omega)
        omega
      · have := Int.mul_le_mul_of_nonneg_right (show (ticks x).toInt ≤ -(m.toInt + 1) by omega) (show 0 ≤ k.toInt by omega)
        rw [Int.neg_mul] at this
        omega

end Stamp

instance : CastT .timestampNs .timestamp := ⟨Stamp.conv _ _, Stamp.downK .timestampNs .timestamp 1000 (by decide) (by decide) (by decide)⟩
instance : CastT .timestampNs .timestampMs := ⟨Stamp.conv _ _, Stamp.downK .timestampNs .timestampMs 1000000 (by decide) (by decide) (by decide)⟩
instance : CastT .timestamp .timestampMs := ⟨Stamp.conv _ _, Stamp.downK .timestamp .timestampMs 1000 (by decide) (by decide) (by decide)⟩
instance : CastT .timestampMs .timestamp :=
  ⟨Stamp.conv _ _, Stamp.upK .timestampMs .timestamp 1000 9223372036854775 (by decide) (by decide) (by decide)⟩
instance : CastT .timestamp .timestampNs :=
  ⟨Stamp.conv _ _, Stamp.upK .timestamp .timestampNs 1000 9223372036854775 (by decide) (by decide) (by decide)⟩
instance : CastT .timestampMs .timestampNs :=
  ⟨Stamp.conv _ _, Stamp.upK .timestampMs .timestampNs 1000000 9223372036854 (by decide) (by decide) (by decide)⟩

/-! ## Versões por coluna -/

/-- As partes de um instante que são `int32`. -/
inductive Instant.Part where
  | year | quarter | month | day | ordinalDay | weekday | hour | minute | second | millisecond | microsecond | nanosecond

def Instant.Part.of {u : TimeUnit} : Instant.Part → Instant u → Int32
  | .year => Instant.year | .quarter => Instant.quarter | .month => Instant.month | .day => Instant.day
  | .ordinalDay => Instant.ordinalDay | .weekday => Instant.weekday | .hour => Instant.hour | .minute => Instant.minute
  | .second => Instant.second | .millisecond => Instant.millisecond | .microsecond => Instant.microsecond | .nanosecond => Instant.nanosecond

namespace InstantKern
open DateInt

/-- A fração do segundo: `x % p * k / p`. -/
@[inline] def fracI (p k x : Int64) : Int32 := (fmodI x p * k / p).toInt32

theorem fracI_eq (p k x : Int64) (hp : 0 < p.toInt) (hp' : p.toInt ≤ 1000000000) (hk : 0 < k.toInt) (hk' : k.toInt ≤ 1000000000) :
    fracI p k x = Int32.ofInt (x.toInt % p.toInt * k.toInt / p.toInt) := by
  have m := toInt_fmodI x p hp
  have h1 := Int.emod_nonneg x.toInt (show p.toInt ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x.toInt hp
  have a : 0 ≤ x.toInt % p.toInt * k.toInt := Int.mul_nonneg h1 (by omega)
  have b : x.toInt % p.toInt * k.toInt ≤ 1000000000 * 1000000000 := Int.mul_le_mul (by omega) hk' (by omega) (by decide)
  have e : (fmodI x p * k).toInt = x.toInt % p.toInt * k.toInt := by rw [toInt_mul (by rw [m]; omega) (by rw [m]; omega), m]
  unfold fracI
  rw [toInt32_eq, Int64.toInt_div_of_ne_right _ _ (by rintro rfl; revert hp; decide), e, Int.tdiv_eq_ediv_of_nonneg a]

/-- Conta sobre os dias, feita por `g` a partir dos microssegundos. -/
@[inline] def daysNs (g : Int64 → Int32) (x : Int64) : Int32 := g (fdivI x 1000)

theorem daysNs_eq {f : Int → Int32} {g : Int64 → Int32} (h : ∀ x, g x = f (x.toInt / 86400000000)) (x : Int64) :
    daysNs g x = f (x.toInt / (86400 * TimeUnit.ns.perSec)) := by
  have c : (1000 : Int64).toInt = 1000 := rfl
  unfold daysNs
  rw [h, toInt_fdivI _ _ (by decide), c]
  congr 1; simp only [TimeUnit.perSec]; omega

/-- O mesmo em milissegundos. As datas além do ano ±290 000, que não cabem em microssegundos, vão por `f`. -/
@[inline] def daysMs (f : Int → Int32) (g : Int64 → Int32) (x : Int64) : Int32 :=
  if -9223372036854775 ≤ x && x ≤ 9223372036854775 then g (x * 1000) else f (x.toInt / 86400000)

theorem daysMs_eq {f : Int → Int32} {g : Int64 → Int32} (h : ∀ x, g x = f (x.toInt / 86400000000)) (x : Int64) :
    daysMs f g x = f (x.toInt / (86400 * TimeUnit.ms.perSec)) := by
  unfold daysMs
  split
  · rename_i k
    have k := Bool.and_eq_true_iff.mp k
    have h1 := Int64.le_iff_toInt_le.mp (of_decide_eq_true k.1)
    have h2 := Int64.le_iff_toInt_le.mp (of_decide_eq_true k.2)
    have c1 : (-9223372036854775 : Int64).toInt = -9223372036854775 := rfl
    have c2 : (9223372036854775 : Int64).toInt = 9223372036854775 := rfl
    rw [c1] at h1
    rw [c2] at h2
    rw [h, toInt_mulR (n := 1000) rfl (by omega) (by omega)]
    congr 1; simp only [TimeUnit.perSec]; omega
  · rfl

/-- Uma parte de um `timestampMs`, com a conta em inteiros de máquina. -/
@[inline] def partMs (f : TimestampMs → Int32) (g : Int64 → Int32) (h : ∀ x, g x = f ⟨x⟩) :
    Kern1 (t := .timestampMs) (u := .int32) (fun t => some (f t)) :=
  (Kern1.total (t := .timestampMs) (u := .int32) (fun t => g (Instant.ticks t))).congr (fun t => congrArg some (h t.ticks))

@[inline] def partNs (f : TimestampNs → Int32) (g : Int64 → Int32) (h : ∀ x, g x = f ⟨x⟩) :
    Kern1 (t := .timestampNs) (u := .int32) (fun t => some (f t)) :=
  (Kern1.total (t := .timestampNs) (u := .int32) (fun t => g (Instant.ticks t))).congr (fun t => congrArg some (h t.ticks))

namespace Ms

def year := partMs Instant.year (daysMs (fun z => Int32.ofInt (Timestamp.civil z).1) yearI) fun x => daysMs_eq yearI_eq x
def month := partMs Instant.month (daysMs (fun z => Int32.ofInt (Timestamp.civil z).2.1) monthI) fun x => daysMs_eq monthI_eq x
def day := partMs Instant.day (daysMs (fun z => Int32.ofInt (Timestamp.civil z).2.2) dayI) fun x => daysMs_eq dayI_eq x
def weekday := partMs Instant.weekday (daysMs (fun z => Int32.ofInt ((z + 3) % 7 + 1)) weekdayI) fun x => daysMs_eq weekdayI_eq x
def quarter := partMs Instant.quarter (daysMs (fun z => Int32.ofInt (((Timestamp.civil z).2.1 + 2) / 3 : Nat)) quarterI) fun x => daysMs_eq quarterI_eq x
def ordinalDay := partMs Instant.ordinalDay (daysMs (fun z => Int32.ofInt (z - Timestamp.daysOf (Timestamp.civil z).1 1 1 + 1)) ordinalDayI)
  fun x => daysMs_eq ordinalDayI_eq x
def hour := partMs Instant.hour (partI 3600000 24) fun x => partI_eq _ _ x (by decide) (by decide)
def minute := partMs Instant.minute (partI 60000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def second := partMs Instant.second (partI 1000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def millisecond := partMs Instant.millisecond (fracI 1000 1000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def microsecond := partMs Instant.microsecond (fracI 1000 1000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def nanosecond := partMs Instant.nanosecond (fracI 1000 1000000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)

end Ms

namespace Ns

def year := partNs Instant.year (daysNs yearI) fun x => daysNs_eq (f := fun z => Int32.ofInt (Timestamp.civil z).1) yearI_eq x
def month := partNs Instant.month (daysNs monthI) fun x => daysNs_eq (f := fun z => Int32.ofInt (Timestamp.civil z).2.1) monthI_eq x
def day := partNs Instant.day (daysNs dayI) fun x => daysNs_eq (f := fun z => Int32.ofInt (Timestamp.civil z).2.2) dayI_eq x
def weekday := partNs Instant.weekday (daysNs weekdayI) fun x => daysNs_eq (f := fun z => Int32.ofInt ((z + 3) % 7 + 1)) weekdayI_eq x
def quarter := partNs Instant.quarter (daysNs quarterI)
  fun x => daysNs_eq (f := fun z => Int32.ofInt (((Timestamp.civil z).2.1 + 2) / 3 : Nat)) quarterI_eq x
def ordinalDay := partNs Instant.ordinalDay (daysNs ordinalDayI)
  fun x => daysNs_eq (f := fun z => Int32.ofInt (z - Timestamp.daysOf (Timestamp.civil z).1 1 1 + 1)) ordinalDayI_eq x
def hour := partNs Instant.hour (partI 3600000000000 24) fun x => partI_eq _ _ x (by decide) (by decide)
def minute := partNs Instant.minute (partI 60000000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def second := partNs Instant.second (partI 1000000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def millisecond := partNs Instant.millisecond (fracI 1000000000 1000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def microsecond := partNs Instant.microsecond (fracI 1000000000 1000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def nanosecond := partNs Instant.nanosecond (fracI 1000000000 1000000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)

end Ns

/-- `f` dada por `g` se todas as linhas passam em `ok`; senão, valor a valor. -/
@[inline] def guarded {t : DType} [S : Stamp t] (f : t.Val → Option t.Val) (ok : Int64 → Bool) (g : Int64 → Int64)
    (hg : ∀ x, ok (S.ticks x) = true → f x = some (S.make (g (S.ticks x)))) : Kern1 (t := t) (u := t) f where
  run {n} h c :=
    if Utf8.allFin n (fun i => ok (S.ticks (t.load c.data i))) 0 then
      (Kern1.total (t := t) (u := t) (fun x => S.make (g (S.ticks x)))).run h c
    else (Kern1.slow (t := t) (u := t) f).run h c
  ok {n} h c i := by
    split
    · rename_i k
      rw [Kern1.ok, Column.get_eq_vget]
      cases vget c.valid i
      · rfl
      · exact (hg _ (Utf8.allFin_spec _ _ 0 k i (Nat.zero_le _))).symm
    · exact Kern1.ok _ h c i

/-- Durações fixas, com `len` e `origin` já na unidade da coluna. -/
theorem truncate_fixedI {u : TimeUnit} {e : Timestamp.Every} {l o : Int} (he : e.fixed? = some (l, o)) {len origin : Int64}
    (hl : len.toInt = l * u.perSec / 1000000) (ho : origin.toInt = o * u.perSec / 1000000) (h1 : 0 < len.toInt) (h2 : len.toInt ≤ 2 ^ 61)
    (h3 : 0 ≤ origin.toInt) (h4 : origin.toInt ≤ 2 ^ 61) (x : Instant u) (hx : -4611686018427387904 ≤ x.ticks.toInt) :
    Instant.truncate e x = some ⟨floorI len origin x.ticks⟩ := by
  unfold Instant.truncate
  rw [he]
  refine Instant.ofInt?_eq ?_
  rw [toInt_floorI h1 h2 h3 h4 (by omega), hl, ho]

/-- Meses, em milissegundos. -/
@[inline] def monthsMs (m x : Int64) : Int64 := fdivI (monthsI m (x * 1000)) 1000

theorem truncate_monthsMs {e : Timestamp.Every} (he : e.fixed? = none) (hm : 0 < e.months ∧ e.months ≤ 12000) (x : TimestampMs)
    (h1 : -8640000000000000 ≤ x.ticks.toInt) (h2 : x.ticks.toInt ≤ 8640000000000000) :
    Instant.truncate e x = some ⟨monthsMs (Int64.ofInt e.months) x.ticks⟩ := by
  have hm' : (Int64.ofInt e.months).toInt = e.months := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hx : (x.ticks * 1000).toInt = x.ticks.toInt * 1000 := toInt_mulR (n := 1000) rfl (by omega) (by omega)
  have key := (toInt_monthsI (m := Int64.ofInt e.months) (x := x.ticks * 1000) (by omega) (by omega) (by omega) (by omega)).1
  have hd : x.ticks.toInt * 1000 / 86400000000 = x.days := by unfold Instant.days; simp only [TimeUnit.perSec]; omega
  have c : (1000 : Int64).toInt = 1000 := rfl
  unfold Instant.truncate
  rw [he]
  refine Instant.ofInt?_eq ?_
  simp only [TimeUnit.perSec]
  rw [hx, hd, hm'] at key
  rw [ite_eq_right (by omega), monthsMs, toInt_fdivI _ _ (by decide), c, key]
  exact (show ∀ D : Int, D * 86400000000 / 1000 = D * (86400 * 1000) by intro D; omega) _

/-- Meses, em nanossegundos. O começo do intervalo pode não caber, e quem chama confere (`monthsFit`). -/
@[inline] def monthsNs (m x : Int64) : Int64 := monthsI m (fdivI x 1000) * 1000
@[inline] def monthsFit (m x : Int64) : Bool :=
  let r := monthsI m (fdivI x 1000)
  decide (-9223372036854775 ≤ r) && decide (r ≤ 9223372036854775)

theorem truncate_monthsNs {e : Timestamp.Every} (he : e.fixed? = none) (hm : 0 < e.months ∧ e.months ≤ 12000) (x : TimestampNs)
    (h : monthsFit (Int64.ofInt e.months) x.ticks = true) :
    Instant.truncate e x = some ⟨monthsNs (Int64.ofInt e.months) x.ticks⟩ := by
  have h := Bool.and_eq_true_iff.mp h
  have h1 := Int64.le_iff_toInt_le.mp (of_decide_eq_true h.1)
  have h2 := Int64.le_iff_toInt_le.mp (of_decide_eq_true h.2)
  have c1 : (-9223372036854775 : Int64).toInt = -9223372036854775 := rfl
  have c2 : (9223372036854775 : Int64).toInt = 9223372036854775 := rfl
  have c : (1000 : Int64).toInt = 1000 := rfl
  rw [c1] at h1
  rw [c2] at h2
  have b1 := x.ticks.le_toInt
  have b2 := x.ticks.toInt_lt
  have hm' : (Int64.ofInt e.months).toInt = e.months := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hx : (fdivI x.ticks 1000).toInt = x.ticks.toInt / 1000 := by rw [toInt_fdivI _ _ (by decide), c]
  have key := (toInt_monthsI (m := Int64.ofInt e.months) (x := fdivI x.ticks 1000) (by omega) (by omega) (by omega) (by omega)).1
  have hd : x.ticks.toInt / 1000 / 86400000000 = x.days := by unfold Instant.days; simp only [TimeUnit.perSec]; omega
  have hr : (monthsNs (Int64.ofInt e.months) x.ticks).toInt = (monthsI (Int64.ofInt e.months) (fdivI x.ticks 1000)).toInt * 1000 :=
    toInt_mulR (n := 1000) rfl (by omega) (by omega)
  unfold Instant.truncate
  rw [he]
  refine Instant.ofInt?_eq ?_
  simp only [TimeUnit.perSec]
  rw [hx, hd, hm'] at key
  rw [ite_eq_right (by omega), hr, key]
  exact (show ∀ D : Int, D * 86400000000 * 1000 = D * (86400 * 1000000000) by intro D; omega) _

/-- `truncate` de `timestampMs`, com as contas em `Int64` para as durações e datas em que elas não estouram. -/
def truncateMs (e : Timestamp.Every) : Kern1 (t := .timestampMs) (u := .timestampMs) (Instant.truncate e) :=
  match he : e.fixed? with
  | some (l, o) =>
    let len := Int64.ofInt (l * 1000 / 1000000)
    let origin := Int64.ofInt (o * 1000 / 1000000)
    if h : (len.toInt = l * 1000 / 1000000 ∧ origin.toInt = o * 1000 / 1000000) ∧ 0 < len.toInt ∧ len.toInt ≤ 2 ^ 61 ∧
        0 ≤ origin.toInt ∧ origin.toInt ≤ 2 ^ 61 then
      guarded (t := .timestampMs) _ (fun x => decide (-4611686018427387904 ≤ x)) (fun x => floorI len origin x) fun x hx =>
        truncate_fixedI he h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x (Int64.le_iff_toInt_le.mp (of_decide_eq_true hx))
    else .slow _
  | none =>
    if h : 0 < e.months ∧ e.months ≤ 12000 then
      let m := Int64.ofInt e.months
      guarded (t := .timestampMs) _ (fun x => decide (-8640000000000000 ≤ x) && decide (x ≤ 8640000000000000)) (fun x => monthsMs m x) fun x hx =>
        have hx := Bool.and_eq_true_iff.mp hx
        truncate_monthsMs he h x (Int64.le_iff_toInt_le.mp (of_decide_eq_true hx.1)) (Int64.le_iff_toInt_le.mp (of_decide_eq_true hx.2))
    else .slow _

/-- `truncate` de `timestampNs`. -/
def truncateNs (e : Timestamp.Every) : Kern1 (t := .timestampNs) (u := .timestampNs) (Instant.truncate e) :=
  match he : e.fixed? with
  | some (l, o) =>
    let len := Int64.ofInt (l * 1000000000 / 1000000)
    let origin := Int64.ofInt (o * 1000000000 / 1000000)
    if h : (len.toInt = l * 1000000000 / 1000000 ∧ origin.toInt = o * 1000000000 / 1000000) ∧ 0 < len.toInt ∧ len.toInt ≤ 2 ^ 61 ∧
        0 ≤ origin.toInt ∧ origin.toInt ≤ 2 ^ 61 then
      guarded (t := .timestampNs) _ (fun x => decide (-4611686018427387904 ≤ x)) (fun x => floorI len origin x) fun x hx =>
        truncate_fixedI he h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x (Int64.le_iff_toInt_le.mp (of_decide_eq_true hx))
    else .slow _
  | none =>
    if h : 0 < e.months ∧ e.months ≤ 12000 then
      let m := Int64.ofInt e.months
      guarded (t := .timestampNs) _ (fun x => monthsFit m x) (fun x => monthsNs m x) fun x hx => truncate_monthsNs he h x hx
    else .slow _

/-- O dia de um `timestampNs`: sempre cabe. -/
def dateNs : Kern1 (t := .timestampNs) (u := .date) Instant.date :=
  (Kern1.total (t := .timestampNs) (u := .date) (fun t => ⟨(fdivI (Instant.ticks t) 86400000000000).toInt32⟩)).congr fun t => by
    have c : (86400000000000 : Int64).toInt = 86400 * TimeUnit.ns.perSec := rfl
    obtain ⟨d, hd, hv⟩ := Instant.date_ns t
    rw [hd]
    refine congrArg some (congrArg Date.mk ?_)
    rw [toInt32_eq, toInt_fdivI _ _ (by decide), c]
    exact (congrArg Int32.ofInt hv.symm).trans (Int32.ofInt_toInt _)

/-- O dia de um `timestampMs`; nulo se passar de `Int32`. -/
def dateMs : Kern1 (t := .timestampMs) (u := .date) Instant.date :=
  (Kern1.partial (t := .timestampMs) (u := .date)
    (fun t => decide (Instant.ticks t < -185542587187200000) || decide (185542587187199999 < Instant.ticks t))
    (fun t => ⟨(fdivI (Instant.ticks t) 86400000).toInt32⟩)).congr fun t => by
    have c : (86400000 : Int64).toInt = 86400000 := rfl
    have c1 : (-185542587187200000 : Int64).toInt = -185542587187200000 := rfl
    have c2 : (185542587187199999 : Int64).toInt = 185542587187199999 := rfl
    have hd : Instant.days t = (Instant.ticks t).toInt / 86400000 := rfl
    unfold Instant.date Date.ofInt?
    rw [hd]
    by_cases b : -185542587187200000 ≤ (Instant.ticks t).toInt ∧ (Instant.ticks t).toInt ≤ 185542587187199999
    · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, c1, c2]; omega), ite_eq_left (by omega),
        toInt32_eq, toInt_fdivI _ _ (by decide), c]
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, c1, c2]; omega), ite_eq_right (by omega)]

end InstantKern

instance : CastT .timestampMs .date := ⟨Instant.date, InstantKern.dateMs⟩
instance : CastT .timestampNs .date := ⟨Instant.date, InstantKern.dateNs⟩
instance : CastT .date .timestampMs where
  cast := Instant.ofDate
instance : CastT .date .timestampNs where
  cast := Instant.ofDate

/-! ## Em `Expr` -/

/-- As colunas de instante em `ms` e `ns`, com as versões por coluna do `.dt`. -/
class InstantT (t : DType) (u : outParam TimeUnit) where
  get : t.Val → Instant u
  put : Instant u → t.Val
  partK : (p : Instant.Part) → Kern1 (t := t) (u := .int32) (fun x => some (p.of (get x)))
  dateK : Kern1 (t := t) (u := .date) (fun x => (get x).date)
  truncateK : (e : Timestamp.Every) → Kern1 (t := t) (u := t) (fun x => ((get x).truncate e).map put)
  totalDaysK : Kern2 (t := t) (u := t) (v := .int64) (fun a b => some (Instant.totalDays (get a) (get b)))

@[reducible] instance : InstantT .timestampMs .ms where
  get := id
  put := id
  partK
    | .year => InstantKern.Ms.year | .quarter => InstantKern.Ms.quarter | .month => InstantKern.Ms.month | .day => InstantKern.Ms.day
    | .ordinalDay => InstantKern.Ms.ordinalDay | .weekday => InstantKern.Ms.weekday | .hour => InstantKern.Ms.hour
    | .minute => InstantKern.Ms.minute | .second => InstantKern.Ms.second | .millisecond => InstantKern.Ms.millisecond
    | .microsecond => InstantKern.Ms.microsecond | .nanosecond => InstantKern.Ms.nanosecond
  dateK := InstantKern.dateMs
  truncateK e := (InstantKern.truncateMs e).congr fun x => by simp
  totalDaysK := .total (t := .timestampMs) (u := .timestampMs) (v := .int64) fun a b => Instant.totalDays (u := .ms) a b

@[reducible] instance : InstantT .timestampNs .ns where
  get := id
  put := id
  partK
    | .year => InstantKern.Ns.year | .quarter => InstantKern.Ns.quarter | .month => InstantKern.Ns.month | .day => InstantKern.Ns.day
    | .ordinalDay => InstantKern.Ns.ordinalDay | .weekday => InstantKern.Ns.weekday | .hour => InstantKern.Ns.hour
    | .minute => InstantKern.Ns.minute | .second => InstantKern.Ns.second | .millisecond => InstantKern.Ns.millisecond
    | .microsecond => InstantKern.Ns.microsecond | .nanosecond => InstantKern.Ns.nanosecond
  dateK := InstantKern.dateNs
  truncateK e := (InstantKern.truncateNs e).congr fun x => by simp
  totalDaysK := .total (t := .timestampNs) (u := .timestampNs) (v := .int64) fun a b => Instant.totalDays (u := .ns) a b

/-- O espaço de nomes `.dt` de uma expressão `timestampMs` ou `timestampNs`. -/
structure InstantExpr (t : DType) (σ : Schema) where
  e : Expr σ t

instance : DtT .timestampMs (InstantExpr .timestampMs) := ⟨fun e => ⟨e⟩⟩
instance : DtT .timestampNs (InstantExpr .timestampNs) := ⟨fun e => ⟨e⟩⟩

namespace InstantExpr
variable {σ : Schema} {t : DType} {u : TimeUnit} [I : InstantT t u]

/-- Uma parte do instante. -/
def part (name : String) (p : Instant.Part) (d : InstantExpr t σ) : Expr σ .int32 := .mapK name _ (I.partK p) d.e

theorem eval_part (name : String) (p : Instant.Part) (d : InstantExpr t σ) (r : Row σ) :
    (d.part name p).eval r = (d.e.eval r).map fun x => p.of (I.get x) := by
  simp only [part, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.year()`. -/
def year (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.year" .year
/-- `.dt.quarter()`, 1 a 4. -/
def quarter (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.quarter" .quarter
/-- `.dt.month()`, 1 a 12. -/
def month (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.month" .month
/-- `.dt.day()`, 1 a 31. -/
def day (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.day" .day
/-- `.dt.ordinal_day()`, 1 a 366. -/
def ordinalDay (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.ordinal_day" .ordinalDay
/-- `.dt.weekday()`: 1 é segunda, 7 é domingo. -/
def weekday (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.weekday" .weekday
/-- `.dt.hour()`, 0 a 23. -/
def hour (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.hour" .hour
/-- `.dt.minute()`, 0 a 59. -/
def minute (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.minute" .minute
/-- `.dt.second()`, 0 a 59. -/
def second (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.second" .second
/-- `.dt.millisecond()`, desde o começo do segundo. -/
def millisecond (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.millisecond" .millisecond
/-- `.dt.microsecond()`, desde o começo do segundo. -/
def microsecond (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.microsecond" .microsecond
/-- `.dt.nanosecond()`, desde o começo do segundo. -/
def nanosecond (d : InstantExpr t σ) : Expr σ .int32 := d.part "dt.nanosecond" .nanosecond

theorem eval_year (d : InstantExpr t σ) (r : Row σ) : d.year.eval r = (d.e.eval r).map fun x => (I.get x).year := eval_part _ _ d r
theorem eval_quarter (d : InstantExpr t σ) (r : Row σ) : d.quarter.eval r = (d.e.eval r).map fun x => (I.get x).quarter := eval_part _ _ d r
theorem eval_month (d : InstantExpr t σ) (r : Row σ) : d.month.eval r = (d.e.eval r).map fun x => (I.get x).month := eval_part _ _ d r
theorem eval_day (d : InstantExpr t σ) (r : Row σ) : d.day.eval r = (d.e.eval r).map fun x => (I.get x).day := eval_part _ _ d r
theorem eval_ordinalDay (d : InstantExpr t σ) (r : Row σ) : d.ordinalDay.eval r = (d.e.eval r).map fun x => (I.get x).ordinalDay :=
  eval_part _ _ d r
theorem eval_weekday (d : InstantExpr t σ) (r : Row σ) : d.weekday.eval r = (d.e.eval r).map fun x => (I.get x).weekday := eval_part _ _ d r
theorem eval_hour (d : InstantExpr t σ) (r : Row σ) : d.hour.eval r = (d.e.eval r).map fun x => (I.get x).hour := eval_part _ _ d r
theorem eval_minute (d : InstantExpr t σ) (r : Row σ) : d.minute.eval r = (d.e.eval r).map fun x => (I.get x).minute := eval_part _ _ d r
theorem eval_second (d : InstantExpr t σ) (r : Row σ) : d.second.eval r = (d.e.eval r).map fun x => (I.get x).second := eval_part _ _ d r
theorem eval_millisecond (d : InstantExpr t σ) (r : Row σ) : d.millisecond.eval r = (d.e.eval r).map fun x => (I.get x).millisecond :=
  eval_part _ _ d r
theorem eval_microsecond (d : InstantExpr t σ) (r : Row σ) : d.microsecond.eval r = (d.e.eval r).map fun x => (I.get x).microsecond :=
  eval_part _ _ d r
theorem eval_nanosecond (d : InstantExpr t σ) (r : Row σ) : d.nanosecond.eval r = (d.e.eval r).map fun x => (I.get x).nanosecond :=
  eval_part _ _ d r

/-- `.dt.date()`: o dia do instante. -/
def date (d : InstantExpr t σ) : Expr σ .date := .mapK "dt.date" _ I.dateK d.e

theorem eval_date (d : InstantExpr t σ) (r : Row σ) : d.date.eval r = (d.e.eval r).bind fun x => (I.get x).date := rfl

/-- `.dt.truncate(every)`: começo do intervalo. `(col "t").dt.truncate (.mo 1)`. -/
def truncate (d : InstantExpr t σ) (every : Timestamp.Every) : Expr σ t := .mapK s!"dt.truncate[{every.toStr}]" _ (I.truncateK every) d.e

/-- **Especificação de `truncate`** (veja `Instant.truncate_fixed`). -/
theorem eval_truncate (d : InstantExpr t σ) (every : Timestamp.Every) (r : Row σ) :
    (d.truncate every).eval r = (d.e.eval r).bind fun x => ((I.get x).truncate every).map I.put := rfl

end InstantExpr

/-- A diferença entre duas colunas de instante da mesma unidade. -/
structure InstantDuration (t : DType) (σ : Schema) where
  a : Expr σ t
  b : Expr σ t

instance {σ : Schema} : HSub (Expr σ .timestampMs) (Expr σ .timestampMs) (InstantDuration .timestampMs σ) := ⟨InstantDuration.mk⟩
instance {σ : Schema} : HSub (Expr σ .timestampNs) (Expr σ .timestampNs) (InstantDuration .timestampNs σ) := ⟨InstantDuration.mk⟩

/-- O espaço de nomes `.dt` de uma diferença. -/
structure InstantDurationDt (t : DType) (σ : Schema) where
  d : InstantDuration t σ

/-- `(a - b).dt`. -/
def InstantDuration.dt {t : DType} {σ : Schema} (d : InstantDuration t σ) : InstantDurationDt t σ := ⟨d⟩

/-- `(a - b).dt.total_days()`: dias inteiros, na direção do zero. Nulo se alguma das datas for nula. -/
def InstantDurationDt.totalDays {t : DType} {u : TimeUnit} [I : InstantT t u] {σ : Schema} (d : InstantDurationDt t σ) : Expr σ .int64 :=
  .zipK "total_days" _ I.totalDaysK d.d.a d.d.b

/-- **Especificação de `totalDays`**. -/
theorem InstantDurationDt.eval_totalDays {t : DType} {u : TimeUnit} [I : InstantT t u] {σ : Schema} (a b : Expr σ t) (r : Row σ) :
    (InstantDuration.mk a b).dt.totalDays.eval r = match a.eval r, b.eval r with
      | some x, some y => some (Instant.totalDays (I.get x) (I.get y))
      | _, _ => none := by
  show Expr.lift2 _ (a.eval r) (b.eval r) = _
  cases a.eval r <;> cases b.eval r <;> rfl

end Tabulean
