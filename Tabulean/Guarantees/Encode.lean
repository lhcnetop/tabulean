import Tabulean.Api.Expr
import Tabulean.Guarantees.Order

/-! # Values as integers

Except for texts, the values of each type are numbered in the order of the type: `false` and `true` are 0 and 1, a
`timestamp` is its microseconds (or the unit of its type), a `date` is its days, and a float is its position in the order of floats, with both zeros at 0 and `NaN`
after `+inf`. Comparing values is comparing their numbers (`ordLt_num`), and every number of the range is a value
(`num_ofNum`). -/

namespace Tabulean.Guarantees
open FloatKey

/-- Positions of `+inf`. -/
def inf64 : Int := 0x7FF0000000000000
def inf32 : Int := 0x7F800000

def floatNum (x : Float) : Int := if x.isNaN then inf64 + 1 else Float64Key.rank x.toBits
def float32Num (x : Float32) : Int := if x.isNaN then inf32 + 1 else Float32Key.rank x.toBits

/-- Position of a value in the order of its type. Texts have none. -/
def num : (t : DType) → t.Val → Int
  | .bool, b => cond b 1 0
  | .int32, x => x.toInt
  | .int8, x => x.toInt
  | .int16, x => x.toInt
  | .uint8, x => x.toNat
  | .uint16, x => x.toNat
  | .uint32, x => x.toNat
  | .uint64, x => x.toNat
  | .int64, x => x.toInt
  | .timestamp, x => x.micros.toInt
  | .timestampMs, x => x.ticks.toInt
  | .timestampNs, x => x.ticks.toInt
  | .time, x => x.nanos.toInt
  | .decimal _ _ _, x => x.units.toInt
  | .decimal128 _ _ _, x => x.units.toInt
  | .date, x => x.days.toInt
  | .float64, x => floatNum x
  | .float32, x => float32Num x
  | .utf8, _ => 0

def lowest : DType → Int
  | .bool | .utf8 | .uint8 | .uint16 | .uint32 | .uint64 => 0
  | .int8 => -2 ^ 7
  | .int16 => -2 ^ 15
  | .int32 | .date => -2 ^ 31
  | .int64 | .timestamp | .timestampMs | .timestampNs | .time | .decimal _ _ _ => -2 ^ 63
  | .decimal128 _ _ _ => -2 ^ 127
  | .float64 => -inf64
  | .float32 => -inf32

def highest : DType → Int
  | .utf8 => 0
  | .bool => 1
  | .int8 => 2 ^ 7 - 1
  | .int16 => 2 ^ 15 - 1
  | .uint8 => 2 ^ 8 - 1
  | .uint16 => 2 ^ 16 - 1
  | .uint32 => 2 ^ 32 - 1
  | .uint64 => 2 ^ 64 - 1
  | .int32 | .date => 2 ^ 31 - 1
  | .int64 | .timestamp | .timestampMs | .timestampNs | .time | .decimal _ _ _ => 2 ^ 63 - 1
  | .decimal128 _ _ _ => 2 ^ 127 - 1
  | .float64 => inf64 + 1
  | .float32 => inf32 + 1

/-- The value at a position. -/
def ofNum : (t : DType) → Int → t.Val
  | .bool, n => decide (n = 1)
  | .int32, n => Int32.ofInt n
  | .int8, n => Int8.ofInt n
  | .int16, n => Int16.ofInt n
  | .uint8, n => UInt8.ofInt n
  | .uint16, n => UInt16.ofInt n
  | .uint32, n => UInt32.ofInt n
  | .uint64, n => UInt64.ofInt n
  | .int64, n => Int64.ofInt n
  | .timestamp, n => ⟨Int64.ofInt n⟩
  | .timestampMs, n => ⟨Int64.ofInt n⟩
  | .timestampNs, n => ⟨Int64.ofInt n⟩
  | .time, n => ⟨Int64.ofInt n⟩
  | .decimal _ _ _, n => ⟨Int64.ofInt n⟩
  | .decimal128 _ _ _, n => ⟨I128.ofInt n⟩
  | .date, n => ⟨Int32.ofInt n⟩
  | .float64, n => if n = inf64 + 1 then Float.ofBits 0x7FF8000000000000 else Float.ofBits (UInt64.ofNat (if 0 ≤ n then n.toNat else (2 ^ 63 - n).toNat))
  | .float32, n => if n = inf32 + 1 then Float32.ofBits 0x7FC00000 else Float32.ofBits (UInt32.ofNat (if 0 ≤ n then n.toNat else (2 ^ 31 - n).toNat))
  | .utf8, _ => ("" : String)

theorem isNaN_toBits (x : Float) : x.isNaN = true ↔ isNan64 x.toBits := by
  rw [← Float64Key.isNaN_ofBits, Float.ofBits_toBits]
theorem isNaN_toBits32 (x : Float32) : x.isNaN = true ↔ isNan32 x.toBits := by
  rw [← Float32Key.isNaN_ofBits, Float32Key.ofBits_toBits]

theorem floatNum_lt (a b : Float) : DType.floatLt a b = decide (floatNum a < floatNum b) := by
  have h := Float64Key.okey_lt a.toBits b.toBits
  rw [Float.ofBits_toBits, Float.ofBits_toBits] at h
  rw [← h, decide_eq_decide, UInt64.lt_iff_toNat_lt]
  have e : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  unfold floatNum inf64
  by_cases ha : isNan64 a.toBits <;> by_cases hb : isNan64 b.toBits
  · rw [ite_eq_left ((isNaN_toBits a).mpr ha), ite_eq_left ((isNaN_toBits b).mpr hb), Float64Key.okey_nan _ ha, Float64Key.okey_nan _ hb]; omega
  · have := Float64Key.okey_toNat 0xFFFFFFFFFFFFFFFF hb; have := Float64Key.rank_le hb
    rw [ite_eq_left ((isNaN_toBits a).mpr ha), ite_eq_right (mt (isNaN_toBits b).mp hb), Float64Key.okey_nan _ ha]; omega
  · have := Float64Key.okey_toNat 0xFFFFFFFFFFFFFFFF ha; have := Float64Key.rank_le ha
    rw [ite_eq_right (mt (isNaN_toBits a).mp ha), ite_eq_left ((isNaN_toBits b).mpr hb), Float64Key.okey_nan _ hb]; omega
  · have := Float64Key.okey_toNat 0xFFFFFFFFFFFFFFFF ha; have := Float64Key.okey_toNat 0xFFFFFFFFFFFFFFFF hb
    rw [ite_eq_right (mt (isNaN_toBits a).mp ha), ite_eq_right (mt (isNaN_toBits b).mp hb)]; omega

theorem float32Num_lt (a b : Float32) : DType.float32Lt a b = decide (float32Num a < float32Num b) := by
  have h := Float32Key.okey_lt a.toBits b.toBits
  rw [Float32Key.ofBits_toBits, Float32Key.ofBits_toBits] at h
  rw [← h, decide_eq_decide, UInt32.lt_iff_toNat_lt]
  have e : (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 := rfl
  unfold float32Num inf32
  by_cases ha : isNan32 a.toBits <;> by_cases hb : isNan32 b.toBits
  · rw [ite_eq_left ((isNaN_toBits32 a).mpr ha), ite_eq_left ((isNaN_toBits32 b).mpr hb), Float32Key.okey_nan _ ha, Float32Key.okey_nan _ hb]; omega
  · have := Float32Key.okey_toNat 0xFFFFFFFF hb; have := Float32Key.rank_le hb
    rw [ite_eq_left ((isNaN_toBits32 a).mpr ha), ite_eq_right (mt (isNaN_toBits32 b).mp hb), Float32Key.okey_nan _ ha]; omega
  · have := Float32Key.okey_toNat 0xFFFFFFFF ha; have := Float32Key.rank_le ha
    rw [ite_eq_right (mt (isNaN_toBits32 a).mp ha), ite_eq_left ((isNaN_toBits32 b).mpr hb), Float32Key.okey_nan _ hb]; omega
  · have := Float32Key.okey_toNat 0xFFFFFFFF ha; have := Float32Key.okey_toNat 0xFFFFFFFF hb
    rw [ite_eq_right (mt (isNaN_toBits32 a).mp ha), ite_eq_right (mt (isNaN_toBits32 b).mp hb)]; omega

/-- **The order of the type is the order of the positions.** -/
theorem ordLt_num : (t : DType) → t ≠ .utf8 → ∀ a b : t.Val, t.ordLt a b = decide (num t a < num t b)
  | .bool, _, a, b => by revert a b; decide
  | .int32, _, a, b => decide_eq_decide.mpr Int32.lt_iff_toInt_lt
  | .int8, _, a, b => decide_eq_decide.mpr Int8.lt_iff_toInt_lt
  | .int16, _, a, b => decide_eq_decide.mpr Int16.lt_iff_toInt_lt
  | .uint8, _, a, b => decide_eq_decide.mpr (UInt8.lt_iff_toNat_lt.trans Int.ofNat_lt.symm)
  | .uint16, _, a, b => decide_eq_decide.mpr (UInt16.lt_iff_toNat_lt.trans Int.ofNat_lt.symm)
  | .uint32, _, a, b => decide_eq_decide.mpr (UInt32.lt_iff_toNat_lt.trans Int.ofNat_lt.symm)
  | .uint64, _, a, b => decide_eq_decide.mpr (UInt64.lt_iff_toNat_lt.trans Int.ofNat_lt.symm)
  | .int64, _, a, b => decide_eq_decide.mpr Int64.lt_iff_toInt_lt
  | .timestamp, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int64.lt_iff_toInt_lt
  | .timestampMs, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int64.lt_iff_toInt_lt
  | .timestampNs, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int64.lt_iff_toInt_lt
  | .time, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int64.lt_iff_toInt_lt
  | .decimal p s ok, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int64.lt_iff_toInt_lt
  | .decimal128 p s ok, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Iff.rfl
  | .date, _, ⟨a⟩, ⟨b⟩ => by
    show decide (a < b) = decide (a.toInt < b.toInt); rw [decide_eq_decide]; exact Int32.lt_iff_toInt_lt
  | .float64, _, a, b => floatNum_lt a b
  | .float32, _, a, b => float32Num_lt a b
  | .utf8, h, _, _ => absurd rfl h

theorem num_range : (t : DType) → (x : t.Val) → lowest t ≤ num t x ∧ num t x ≤ highest t
  | .bool, b => by revert b; decide
  | .int32, x => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .int8, x => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .int16, x => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .uint8, x => by have := x.toNat_lt; simp only [lowest, highest, num]; omega
  | .uint16, x => by have := x.toNat_lt; simp only [lowest, highest, num]; omega
  | .uint32, x => by have := x.toNat_lt; simp only [lowest, highest, num]; omega
  | .uint64, x => by have := x.toNat_lt; simp only [lowest, highest, num]; omega
  | .int64, x => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .timestamp, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .timestampMs, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .timestampNs, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .time, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .decimal p s ok, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .decimal128 p s ok, ⟨x⟩ => by have := x.bounds; simp only [lowest, highest, num]; omega
  | .date, ⟨x⟩ => by have := x.le_toInt; have := x.toInt_lt; simp only [lowest, highest, num]; omega
  | .float64, x => by
    simp only [lowest, highest, num, floatNum, inf64]; split
    · omega
    · next h => have := Float64Key.rank_le (mt (isNaN_toBits x).mpr h); omega
  | .float32, x => by
    simp only [lowest, highest, num, float32Num, inf32]; split
    · omega
    · next h => have := Float32Key.rank_le (mt (isNaN_toBits32 x).mpr h); omega
  | .utf8, _ => by simp [lowest, highest, num]

/-- **Every position of the range is a value.** -/
theorem num_ofNum : (t : DType) → t ≠ .utf8 → ∀ n : Int, lowest t ≤ n → n ≤ highest t → num t (ofNum t n) = n
  | .bool, _, n, h, h' => by
    simp only [lowest, highest] at h h'
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | .int32, _, n, h, h' => Int32.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .int8, _, n, h, h' => Int8.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .int16, _, n, h, h' => Int16.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .uint8, _, n, h, h' => by
    simp only [lowest, highest] at h h'; simp only [num, ofNum]
    rw [toNat_ofIntU8]; omega
  | .uint16, _, n, h, h' => by
    simp only [lowest, highest] at h h'; simp only [num, ofNum]
    rw [toNat_ofIntU16]; omega
  | .uint32, _, n, h, h' => by
    simp only [lowest, highest] at h h'; simp only [num, ofNum]
    rw [toNat_ofIntU32]; omega
  | .uint64, _, n, h, h' => by
    simp only [lowest, highest] at h h'; simp only [num, ofNum]
    rw [toNat_ofIntU64]; omega
  | .int64, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .timestamp, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .timestampMs, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .timestampNs, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .time, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .decimal p s ok, _, n, h, h' => Int64.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .decimal128 p s ok, _, n, h, h' => by
    simp only [lowest, highest] at h h'; exact I128.toInt_ofInt (by omega) (by omega)
  | .date, _, n, h, h' => Int32.toInt_ofInt_of_le h (by simp only [highest] at h'; omega)
  | .float64, _, n, h, h' => by
    simp only [lowest, highest, inf64] at h h'
    simp only [num, ofNum, floatNum]
    split
    · next e => rw [ite_eq_left (by decide +kernel)]; exact e.symm
    · next e =>
      simp only [inf64] at e
      generalize hm : (if 0 ≤ n then n.toNat else (2 ^ 63 - n).toNat) = m
      have hb : (UInt64.ofNat m).toNat = m := by rw [UInt64.toNat_ofNat']; split at hm <;> omega
      have nn : ¬ isNan64 (UInt64.ofNat m) := by unfold isNan64; rw [hb]; split at hm <;> omega
      have nf : (Float.ofBits (UInt64.ofNat m)).isNaN = false := by rw [← Bool.not_eq_true]; exact mt (Float64Key.isNaN_ofBits _).mp nn
      rw [ite_eq_right (by simp [nf]), DType.toBits_ofBits nf]
      unfold Float64Key.rank; rw [hb]; split at hm <;> split <;> omega
  | .float32, _, n, h, h' => by
    simp only [lowest, highest, inf32] at h h'
    simp only [num, ofNum, float32Num]
    split
    · next e => rw [ite_eq_left (by decide +kernel)]; exact e.symm
    · next e =>
      simp only [inf32] at e
      generalize hm : (if 0 ≤ n then n.toNat else (2 ^ 31 - n).toNat) = m
      have hb : (UInt32.ofNat m).toNat = m := by rw [UInt32.toNat_ofNat']; split at hm <;> omega
      have nn : ¬ isNan32 (UInt32.ofNat m) := by unfold isNan32; rw [hb]; split at hm <;> omega
      have nf : (Float32.ofBits (UInt32.ofNat m)).isNaN = false := by rw [← Bool.not_eq_true]; exact mt (Float32Key.isNaN_ofBits _).mp nn
      have bits : (Float32.ofBits (UInt32.ofNat m)).toBits = UInt32.ofNat m := by
        classical
        rw [bits_ofBits32, ite_eq_right nn]
      rw [ite_eq_right (by simp [nf]), bits]
      unfold Float32Key.rank; rw [hb]; split at hm <;> split <;> omega
  | .utf8, h, _, _, _ => absurd rfl h

end Tabulean.Guarantees
