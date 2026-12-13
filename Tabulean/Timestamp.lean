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
end Tabulean
