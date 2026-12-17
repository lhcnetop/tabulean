import Tabulean.Api.DtUnits

/-! # Horas do dia: colunas `time`

Um `time` conta nanossegundos desde a meia-noite (`Time` do polars, `time64[ns]` do Arrow). Não tem data nem fuso.

* **Literais:** `lit (Time.hms 9 30 0)`. Uma hora que não existe não compila.
* **Partes:** `(col "t").dt.hour`, …, `.dt.nanosecond`. Elas decompõem a hora sem sobra (`Time.parts_spec`).
* **De um instante:** `(col "ts").dt.time` ou `cast .time`. É sempre exato, também antes de 1970 (`Stamp.time_spec`).
* **De um dia e uma hora:** `(col "d").dt.combine (col "t") .timestamp`. A unidade é explícita, porque em `ms` e `us` a hora se arredonda para
  baixo (`Stamp.combine_floor`); em `timestampNs` nada se perde (`Stamp.combine_exact`). `Stamp.combine_split`: separar um instante em dia e hora
  e juntar os dois devolve o instante.
* **Números:** `cast .int64` dá os nanossegundos, e `cast .time` de um `int64` é nulo fora do dia (`Time.cast_int64`).

Somar e subtrair horas não compila. -/

namespace Tabulean

namespace Time

/-- Hora do dia a partir dos nanossegundos; `none` se não está entre 00:00:00 e 23:59:59.999999999. -/
def ofInt? (x : Int64) : Option Time := if x < 0 || 86399999999999 < x then none else some ⟨x⟩

/-- **Um número é aceito se e só se é hora do dia**, e o valor não muda. -/
theorem ofInt?_eq_some (x : Int64) (t : Time) : ofInt? x = some t ↔ t.nanos = x ∧ t.InDay := by
  have c0 : (0 : Int64).toInt = 0 := rfl
  have c1 : (86399999999999 : Int64).toInt = 86399999999999 := rfl
  obtain ⟨y⟩ := t
  unfold ofInt? InDay
  by_cases h : 0 ≤ x.toInt ∧ x.toInt < 86400000000000
  · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, c0, c1]; omega)]
    constructor
    · intro e; cases e; exact ⟨rfl, h⟩
    · rintro ⟨e, _⟩; exact congrArg (fun z => some (Time.mk z)) e.symm
  · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt, c0, c1]; omega)]
    constructor
    · intro e; cases e
    · rintro ⟨e, h'⟩; dsimp only at e h'; subst e; exact absurd h' h

/-- `pl.time(h, m, s)`, para literais: `lit (Time.hms 9 30 0)`. Uma hora que não existe (`hms 24 0 0`) é erro de **compilação**. -/
def hms (h m s : Nat) (ns : Nat := 0) (_valid : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000 := by valid_datetime) : Time :=
  ⟨Int64.ofNat ((h * 3600 + m * 60 + s) * 1000000000 + ns)⟩

/-- **`hms` é exato**, e é sempre uma hora do dia. -/
theorem toInt_hms (h m s ns : Nat) (v : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000) :
    (hms h m s ns v).nanos.toInt = ((h * 3600 + m * 60 + s) * 1000000000 + ns : Nat) ∧ (hms h m s ns v).InDay := by
  have e : (hms h m s ns v).nanos.toInt = ((h * 3600 + m * 60 + s) * 1000000000 + ns : Nat) := by
    unfold hms; rw [← Int64.ofInt_eq_ofNat]; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  exact ⟨e, by unfold InDay; rw [e]; omega⟩

/-- A mesma hora no dia 1970-01-01. As partes da hora são as deste instante. -/
@[inline] def onEpoch (t : Time) : TimestampNs := ⟨t.nanos⟩

/-- Hora, 0 a 23. -/
def hour (t : Time) : Int32 := t.onEpoch.hour
/-- Minuto da hora, 0 a 59. -/
def minute (t : Time) : Int32 := t.onEpoch.minute
/-- Segundo do minuto, 0 a 59. -/
def second (t : Time) : Int32 := t.onEpoch.second
/-- Milissegundos desde o começo do segundo, 0 a 999. -/
def millisecond (t : Time) : Int32 := t.onEpoch.millisecond
/-- Microssegundos desde o começo do segundo, 0 a 999999. -/
def microsecond (t : Time) : Int32 := t.onEpoch.microsecond
/-- Nanossegundos desde o começo do segundo, 0 a 999999999. -/
def nanosecond (t : Time) : Int32 := t.onEpoch.nanosecond

/-- **As partes decompõem a hora**, sem sobra, cada uma na sua faixa. -/
theorem parts_spec {t : Time} (h : t.InDay) :
    t.nanos.toInt = (t.hour.toInt * 3600 + t.minute.toInt * 60 + t.second.toInt) * 1000000000 + t.nanosecond.toInt ∧
      (0 ≤ t.hour.toInt ∧ t.hour.toInt < 24) ∧ (0 ≤ t.minute.toInt ∧ t.minute.toInt < 60) ∧ (0 ≤ t.second.toInt ∧ t.second.toInt < 60) ∧
      (0 ≤ t.nanosecond.toInt ∧ t.nanosecond.toInt < 1000000000) := by
  obtain ⟨e, r⟩ := t.onEpoch.time_spec
  refine ⟨?_, r⟩
  have d : t.onEpoch.days = 0 := by
    have h1 := h.1
    have h2 := h.2
    show t.nanos.toInt / (86400 * 1000000000) = 0
    omega
  rw [d] at e
  simp only [TimeUnit.perSec] at e
  simp only [hour, minute, second, nanosecond]
  change t.nanos.toInt * 1000000000 = _ at e
  omega

/-- `millisecond` e `microsecond` são `nanosecond` sem as últimas casas. -/
theorem subsecond_spec (t : Time) :
    t.millisecond.toInt = t.nanosecond.toInt / 1000000 ∧ t.microsecond.toInt = t.nanosecond.toInt / 1000 := t.onEpoch.subsecond_spec

/-- As partes de `hms h m s ns` são `h`, `m`, `s` e `ns`. -/
theorem parts_hms (h m s ns : Nat) (v : h < 24 ∧ m < 60 ∧ s < 60 ∧ ns < 1000000000) :
    (hms h m s ns v).hour.toInt = h ∧ (hms h m s ns v).minute.toInt = m ∧ (hms h m s ns v).second.toInt = s ∧
      (hms h m s ns v).nanosecond.toInt = ns := by
  obtain ⟨e, d⟩ := toInt_hms h m s ns v
  obtain ⟨p, a, b, c, f⟩ := parts_spec d
  rw [e] at p
  omega

end Time

namespace Stamp
open DateInt
variable {t u : DType} [Stamp t] [Stamp u]

/-- A hora do dia de um instante. -/
def time (x : t.Val) : Time := ⟨Int64.ofInt ((ticks x).toInt % (86400 * perSec t) * (1000000000 / perSec t))⟩

theorem toInt_time {k : Int} (hp : 0 < perSec t) (hk : perSec t * k = 1000000000) (x : t.Val) :
    (time x).nanos.toInt = (ticks x).toInt % (86400 * perSec t) * k ∧ (time x).InDay := by
  have q : 1000000000 / perSec t = k := by rw [← hk]; exact Int.mul_ediv_cancel_left _ (by omega)
  have k0 : 0 < k := by
    rcases Int.lt_or_le 0 k with h | h
    · exact h
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) h; omega
  have h1 := Int.emod_nonneg (ticks x).toInt (show 86400 * perSec t ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (ticks x).toInt (show 0 < 86400 * perSec t by omega)
  have a := Int.mul_nonneg h1 (Int.le_of_lt k0)
  have b := Int.mul_lt_mul_of_pos_right h2 k0
  rw [Int.mul_assoc, hk] at b
  have e : (time x).nanos.toInt = (ticks x).toInt % (86400 * perSec t) * k := by
    unfold time; rw [q]; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
  exact ⟨e, by unfold Time.InDay; rw [e]; omega⟩

/-- **A hora de um instante é exata**: dia inteiro mais hora dá o instante, sem sobra, também antes de 1970. `k` é quantos nanossegundos há na
unidade de `t`. -/
theorem time_spec {k : Int} (hp : 0 < perSec t) (hk : perSec t * k = 1000000000) (x : t.Val) :
    (ticks x).toInt * k = (ticks x).toInt / (86400 * perSec t) * 86400000000000 + (time x).nanos.toInt ∧ (time x).InDay := by
  obtain ⟨e, d⟩ := toInt_time hp hk x
  refine ⟨?_, d⟩
  rw [e, show (86400000000000 : Int) = 86400 * perSec t * k by rw [Int.mul_assoc, hk]; rfl, ← Int.mul_assoc, ← Int.add_mul,
    Int.mul_comm ((ticks x).toInt / _), Int.mul_ediv_add_emod]

/-- `time` por coluna, com a conta em inteiros de máquina. `p` é um dia, e `k`, uma unidade em nanossegundos. -/
@[inline] def timeK (t : DType) [Stamp t] (p k : Int64) (h0 : 0 < perSec t) (hp : p.toInt = 86400 * perSec t) (hk : perSec t * k.toInt = 1000000000) :
    Kern1 (t := t) (u := .time) (fun x => some (time x)) :=
  (Kern1.total (t := t) (u := .time) fun x => (⟨fmodI (ticks x) p * k⟩ : Time)).congr fun x => by
    obtain ⟨e, d1, d2⟩ := toInt_time h0 hk x
    have m := toInt_fmodI (ticks x) p (by omega)
    refine congrArg some (congrArg Time.mk (Int64.toInt_inj.mp ?_))
    exact (by rw [toInt_mul (by rw [m, hp]; omega) (by rw [m, hp]; omega), m, hp] : (fmodI (ticks x) p * k).toInt = _).trans e.symm

/-- O instante com o dia `d` e a hora `h`, na unidade de `u`, arredondado para baixo; `none` se não couber em `Int64`. -/
def combine (u : DType) [Stamp u] (d : Date) (h : Time) : Option u.Val :=
  let y := (d.days.toInt * 86400000000000 + h.nanos.toInt) * perSec u / 1000000000
  if -9223372036854775808 ≤ y ∧ y ≤ 9223372036854775807 then some (make (Int64.ofInt y)) else none

/-- **`combine` arredonda para baixo**: com `k` nanossegundos por unidade, `y * k ≤ dia + hora < (y + 1) * k`. -/
theorem combine_floor {k : Int} (hp : 0 < perSec u) (hk : perSec u * k = 1000000000) {d : Date} {h : Time} {y : u.Val} (e : combine u d h = some y) :
    (ticks y).toInt * k ≤ d.days.toInt * 86400000000000 + h.nanos.toInt ∧
      d.days.toInt * 86400000000000 + h.nanos.toInt < ((ticks y).toInt + 1) * k := by
  have k0 : 0 < k := by
    rcases Int.lt_or_le 0 k with h | h
    · exact h
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) h; omega
  have q : (d.days.toInt * 86400000000000 + h.nanos.toInt) * perSec u / 1000000000 = (d.days.toInt * 86400000000000 + h.nanos.toInt) / k := by
    rw [← hk, Int.mul_comm (perSec u) k, Int.mul_ediv_mul_of_pos_left _ _ hp]
  unfold combine at e
  simp only [q] at e
  split at e
  · cases e
    rw [ticks_make, Int64.toInt_ofInt_of_le (by omega) (by omega)]
    exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ k0⟩
  · cases e

/-- **Em nanossegundos, `combine` é exato.** -/
theorem combine_exact {d : Date} {h : Time} {y : TimestampNs} (e : combine .timestampNs d h = some y) :
    y.ticks.toInt = d.days.toInt * 86400000000000 + h.nanos.toInt := by
  have := combine_floor (u := .timestampNs) (k := 1) (by decide) (by decide) e
  change y.ticks.toInt * 1 ≤ _ ∧ _ < (y.ticks.toInt + 1) * 1 at this
  omega

/-- **Separar e juntar:** o dia e a hora de um instante dão o instante, em qualquer unidade. -/
theorem combine_split {k : Int} (hp : 0 < perSec t) (hk : perSec t * k = 1000000000) {x : t.Val} {d : Date}
    (hd : d.days.toInt = (ticks x).toInt / (86400 * perSec t)) : combine t d (time x) = some x := by
  have h1 := (ticks x).le_toInt
  have h2 := (ticks x).toInt_lt
  have q : (d.days.toInt * 86400000000000 + (time x).nanos.toInt) * perSec t / 1000000000 = (ticks x).toInt := by
    rw [hd, ← (time_spec hp hk x).1, Int.mul_assoc, Int.mul_comm k, hk]; exact Int.mul_ediv_cancel _ (by decide)
  unfold combine
  simp only [q]
  rw [ite_eq_left (by omega), Int64.ofInt_toInt, make_ticks]

end Stamp

instance : CastT .timestamp .time := ⟨fun x => some (Stamp.time x), Stamp.timeK .timestamp 86400000000 1000 (by decide) (by decide) (by decide)⟩
instance : CastT .timestampMs .time := ⟨fun x => some (Stamp.time x), Stamp.timeK .timestampMs 86400000 1000000 (by decide) (by decide) (by decide)⟩
instance : CastT .timestampNs .time :=
  ⟨fun x => some (Stamp.time x), Stamp.timeK .timestampNs 86400000000000 1 (by decide) (by decide) (by decide)⟩
instance : CastT .time .int64 where
  cast t := some (Time.nanos t)
  castK := .total (t := .time) (u := .int64) fun t => Time.nanos t
instance : CastT .int64 .time where
  cast := Time.ofInt?
  castK := .partial (t := .int64) (u := .time) (fun x => x < 0 || 86399999999999 < x) fun x => ⟨x⟩

/-- **Ir para `int64` e voltar** não muda uma hora do dia. -/
theorem Time.cast_int64 {t : Time} (h : t.InDay) : (CastT.cast (t := .time) (u := .int64) t).bind (CastT.cast (t := .int64) (u := .time)) = some t :=
  (ofInt?_eq_some _ _).2 ⟨rfl, h⟩

/-! ## Em `Expr` -/

/-- As partes de uma hora. -/
inductive Time.Part where
  | hour | minute | second | millisecond | microsecond | nanosecond

def Time.Part.of : Time.Part → Time → Int32
  | .hour => Time.hour | .minute => Time.minute | .second => Time.second | .millisecond => Time.millisecond
  | .microsecond => Time.microsecond | .nanosecond => Time.nanosecond

namespace TimeKern
open DateInt InstantKern

@[inline] def part (f : Time → Int32) (g : Int64 → Int32) (h : ∀ x, g x = f ⟨x⟩) : Kern1 (t := .time) (u := .int32) (fun t => some (f t)) :=
  (Kern1.total (t := .time) (u := .int32) (fun t => g (Time.nanos t))).congr (fun t => congrArg some (h t.nanos))

def hour := part Time.hour (partI 3600000000000 24) fun x => partI_eq _ _ x (by decide) (by decide)
def minute := part Time.minute (partI 60000000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def second := part Time.second (partI 1000000000 60) fun x => partI_eq _ _ x (by decide) (by decide)
def millisecond := part Time.millisecond (fracI 1000000000 1000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def microsecond := part Time.microsecond (fracI 1000000000 1000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)
def nanosecond := part Time.nanosecond (fracI 1000000000 1000000000) fun x => fracI_eq _ _ x (by decide) (by decide) (by decide) (by decide)

def of : (p : Time.Part) → Kern1 (t := .time) (u := .int32) (fun x => some (p.of x))
  | .hour => hour | .minute => minute | .second => second | .millisecond => millisecond | .microsecond => microsecond | .nanosecond => nanosecond

end TimeKern

/-- O espaço de nomes `.dt` de uma expressão `time`. -/
structure TimeExpr (σ : Schema) where
  e : Expr σ .time

instance : DtT .time TimeExpr := ⟨fun e => ⟨e⟩⟩

namespace TimeExpr
variable {σ : Schema}

/-- Uma parte da hora. -/
def part (name : String) (p : Time.Part) (d : TimeExpr σ) : Expr σ .int32 := .mapK (t := .time) (u := .int32) name _ (TimeKern.of p) d.e

theorem eval_part (name : String) (p : Time.Part) (d : TimeExpr σ) (r : Row σ) : (d.part name p).eval r = (d.e.eval r).map p.of := by
  simp only [part, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.hour()`, 0 a 23. -/
def hour (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.hour" .hour
/-- `.dt.minute()`, 0 a 59. -/
def minute (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.minute" .minute
/-- `.dt.second()`, 0 a 59. -/
def second (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.second" .second
/-- `.dt.millisecond()`, desde o começo do segundo, 0 a 999. -/
def millisecond (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.millisecond" .millisecond
/-- `.dt.microsecond()`, desde o começo do segundo, 0 a 999999. -/
def microsecond (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.microsecond" .microsecond
/-- `.dt.nanosecond()`, desde o começo do segundo, 0 a 999999999. -/
def nanosecond (d : TimeExpr σ) : Expr σ .int32 := d.part "dt.nanosecond" .nanosecond

theorem eval_hour (d : TimeExpr σ) (r : Row σ) : d.hour.eval r = (d.e.eval r).map Time.hour := d.eval_part _ _ r
theorem eval_minute (d : TimeExpr σ) (r : Row σ) : d.minute.eval r = (d.e.eval r).map Time.minute := d.eval_part _ _ r
theorem eval_second (d : TimeExpr σ) (r : Row σ) : d.second.eval r = (d.e.eval r).map Time.second := d.eval_part _ _ r
theorem eval_millisecond (d : TimeExpr σ) (r : Row σ) : d.millisecond.eval r = (d.e.eval r).map Time.millisecond := d.eval_part _ _ r
theorem eval_microsecond (d : TimeExpr σ) (r : Row σ) : d.microsecond.eval r = (d.e.eval r).map Time.microsecond := d.eval_part _ _ r
theorem eval_nanosecond (d : TimeExpr σ) (r : Row σ) : d.nanosecond.eval r = (d.e.eval r).map Time.nanosecond := d.eval_part _ _ r

end TimeExpr

/-- `.dt.time()`: a hora do instante. -/
def DtExpr.time {σ : Schema} (d : DtExpr σ) : Expr σ .time := d.e.cast .time

theorem DtExpr.eval_time {σ : Schema} (d : DtExpr σ) (r : Row σ) : d.time.eval r = (d.e.eval r).map (Stamp.time (t := .timestamp)) := by
  show (d.e.eval r).bind _ = _
  cases d.e.eval r <;> rfl

/-- Os instantes com `cast .time`. -/
class TimeT (t : DType) extends Stamp t where
  timeK : Kern1 (t := t) (u := .time) (fun x => some (Stamp.time x))

@[reducible] instance : TimeT .timestampMs := ⟨CastT.castK (t := .timestampMs) (u := .time)⟩
@[reducible] instance : TimeT .timestampNs := ⟨CastT.castK (t := .timestampNs) (u := .time)⟩

/-- `.dt.time()`: a hora do instante. -/
def InstantExpr.time {σ : Schema} {t : DType} [T : TimeT t] (d : InstantExpr t σ) : Expr σ .time := .mapK "dt.time" _ T.timeK d.e

theorem InstantExpr.eval_time {σ : Schema} {t : DType} [TimeT t] (d : InstantExpr t σ) (r : Row σ) :
    d.time.eval r = (d.e.eval r).map Stamp.time := by
  simp only [time, Expr.eval]; cases d.e.eval r <;> rfl

/-- `.dt.combine(time, time_unit)`: o dia com a hora, como instante do tipo `u`. `(col "d").dt.combine (col "t") .timestamp`. Nulo se algum lado é
nulo, ou se o instante não cabe em `u`. -/
def DateExpr.combine {σ : Schema} (d : DateExpr σ) (h : Expr σ .time) (u : DType) [Stamp u] : Expr σ u :=
  .zip (t := .date) (u := .time) "dt.combine" (Stamp.combine u) d.e h

/-- **Especificação de `combine`** (veja `Stamp.combine_floor` e `Stamp.combine_exact`). -/
theorem DateExpr.eval_combine {σ : Schema} (d : DateExpr σ) (h : Expr σ .time) (u : DType) [Stamp u] (r : Row σ) :
    (d.combine h u).eval r = match d.e.eval r, h.eval r with
      | some x, some y => Stamp.combine u x y
      | _, _ => none := by
  show Expr.lift2 _ (d.e.eval r) (h.eval r) = _
  cases d.e.eval r <;> cases h.eval r <;> rfl

end Tabulean
