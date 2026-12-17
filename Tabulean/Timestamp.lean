/-! Instante sem fuso (`timestamp[us]` do Arrow; Parquet INT64 TIMESTAMP(MICROS)). -/

namespace Tabulean

structure Timestamp where
  /-- Microssegundos desde 1970-01-01 00:00:00 (sem fuso). -/
  micros : Int64
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable

namespace Timestamp

instance : LE Timestamp := ⟨fun a b => a.micros ≤ b.micros⟩
instance : LT Timestamp := ⟨fun a b => a.micros < b.micros⟩
instance (a b : Timestamp) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.micros ≤ b.micros))
instance (a b : Timestamp) : Decidable (a < b) := inferInstanceAs (Decidable (a.micros < b.micros))

/-- (ano, mês, dia) do dia `z` desde a época (algoritmo `civil_from_days` de H. Hinnant). -/
def civil (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := Int.fdiv z 146097
  let doe := (z - era * 146097).toNat
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

def pad (k : Nat) (x : Nat) : String := let s := toString x; "".pushn '0' (k - s.length) ++ s

/-- `AAAA-MM-DD hh:mm:ss[.ffffff]` (como o polars exibe). -/
def toIso (t : Timestamp) : String :=
  let us := t.micros.toInt
  let secs := Int.fdiv us 1000000
  let frac := (Int.fmod us 1000000).toNat
  let days := Int.fdiv secs 86400
  let sod := (Int.fmod secs 86400).toNat
  let (y, m, d) := civil days
  let ys := if y ≥ 0 then pad 4 y.toNat else "-" ++ pad 4 (-y).toNat
  s!"{ys}-{pad 2 m}-{pad 2 d} {pad 2 (sod / 3600)}:{pad 2 (sod / 60 % 60)}:{pad 2 (sod % 60)}" ++
    (if frac == 0 then "" else "." ++ pad 6 frac)

instance : ToString Timestamp := ⟨toIso⟩

end Timestamp

/-- As unidades de tempo além dos microssegundos, que são de `Timestamp`. -/
inductive TimeUnit where
  | ms | ns
  deriving DecidableEq, Repr, Inhabited

/-- Partes da unidade em um segundo. -/
@[inline] def TimeUnit.perSec : TimeUnit → Int
  | .ms => 1000
  | .ns => 1000000000

/-- Instante sem fuso, contado na unidade `u`. Use `TimestampMs` e `TimestampNs`. -/
structure Instant (u : TimeUnit) where
  /-- Unidades desde 1970-01-01 00:00:00 (sem fuso). -/
  ticks : Int64
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable, ReflBEq, LawfulBEq

/-- Instante em milissegundos (`timestamp[ms]` do Arrow; Parquet INT64 TIMESTAMP(MILLIS)). -/
abbrev TimestampMs := Instant .ms
/-- Instante em nanossegundos (`timestamp[ns]` do Arrow; Parquet INT64 TIMESTAMP(NANOS)): de 1677 a 2262. -/
abbrev TimestampNs := Instant .ns

namespace Instant
variable {u : TimeUnit}

instance : LE (Instant u) := ⟨fun a b => a.ticks ≤ b.ticks⟩
instance : LT (Instant u) := ⟨fun a b => a.ticks < b.ticks⟩
instance (a b : Instant u) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ticks ≤ b.ticks))
instance (a b : Instant u) : Decidable (a < b) := inferInstanceAs (Decidable (a.ticks < b.ticks))

/-- `AAAA-MM-DD hh:mm:ss[.fff]`, com 3 casas em `ms` e 9 em `ns`. -/
def toIso (t : Instant u) : String :=
  let secs := Int.fdiv t.ticks.toInt u.perSec
  let frac := (Int.fmod t.ticks.toInt u.perSec).toNat
  let days := Int.fdiv secs 86400
  let sod := (Int.fmod secs 86400).toNat
  let (y, m, d) := Timestamp.civil days
  let pad := Timestamp.pad
  let ys := if y ≥ 0 then pad 4 y.toNat else "-" ++ pad 4 (-y).toNat
  s!"{ys}-{pad 2 m}-{pad 2 d} {pad 2 (sod / 3600)}:{pad 2 (sod / 60 % 60)}:{pad 2 (sod % 60)}" ++
    (if frac == 0 then "" else "." ++ pad (match u with | .ms => 3 | .ns => 9) frac)

instance : ToString (Instant u) := ⟨toIso⟩

end Instant

/-- Dia do calendário (`date32` do Arrow; Parquet INT32 DATE). -/
structure Date where
  /-- Dias desde 1970-01-01. -/
  days : Int32
  deriving BEq, DecidableEq, Inhabited, Repr, Hashable, ReflBEq, LawfulBEq

namespace Date

instance : LE Date := ⟨fun a b => a.days ≤ b.days⟩
instance : LT Date := ⟨fun a b => a.days < b.days⟩
instance (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.days ≤ b.days))
instance (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.days < b.days))

/-- `AAAA-MM-DD`. -/
def toIso (t : Date) : String :=
  let (y, m, d) := Timestamp.civil t.days.toInt
  let ys := if y ≥ 0 then Timestamp.pad 4 y.toNat else "-" ++ Timestamp.pad 4 (-y).toNat
  s!"{ys}-{Timestamp.pad 2 m}-{Timestamp.pad 2 d}"

instance : ToString Date := ⟨toIso⟩

end Date
end Tabulean
