/-! # De inteiro para `Float` sem `Int`

`Float.ofInt x.toInt` passa por `Int` e `Nat` fora de caixa e custa dezenas de nanossegundos. Com
`|x| < 2^53` a conversão da máquina dá o mesmo valor, e `f64OfI64_eq` prova a igualdade com a
definição da biblioteca padrão. -/

namespace Tabulean

theorem ofNat_small (m : Nat) (h : m < 2 ^ 53) : Float.ofNat m = m.toUInt64.toFloat * 1.0 := by
  show Float.ofScientific m false 0 = _
  unfold Float.ofScientific
  rw [dite_eq_left ⟨h, by omega⟩]
  rfl

/-- `Float.ofInt x.toInt` sem passar por `Int` quando `|x| < 2^53`. -/
@[inline] def f64OfI64 (x : Int64) : Float :=
  if x.toUInt64 < 0x20000000000000 then x.toUInt64.toFloat * 1.0
  else if 0 - x.toUInt64 < 0x20000000000000 then -((0 - x.toUInt64).toFloat * 1.0)
  else Float.ofInt x.toInt

theorem f64OfI64_eq (x : Int64) : f64OfI64 x = Float.ofInt x.toInt := by
  have h3 : (x.toUInt64.toNat : Int) = x.toInt % 2 ^ 64 := by
    show (x.toBitVec.toNat : Int) = x.toBitVec.toInt % 2 ^ 64
    rw [BitVec.toInt_eq_toNat_cond]; have := x.toBitVec.isLt; split <;> omega
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have hu := x.toUInt64.toNat_lt
  unfold f64OfI64
  split
  · rename_i h
    have h := UInt64.lt_iff_toNat_lt.mp h
    change _ < 2 ^ 53 at h
    have e : x.toInt = Int.ofNat x.toUInt64.toNat := by simp only [Int.ofNat_eq_natCast]; omega
    rw [e]
    show _ = Float.ofNat _
    rw [ofNat_small _ h]
    congr 2
    exact (UInt64.ofNat_toNat).symm
  · split
    · rename_i h0 h
      have h := UInt64.lt_iff_toNat_lt.mp h
      have h0 : ¬ x.toUInt64.toNat < 2 ^ 53 := fun h => h0 (UInt64.lt_iff_toNat_lt.mpr h)
      change _ < 2 ^ 53 at h
      have hs : (0 - x.toUInt64).toNat = 2 ^ 64 - x.toUInt64.toNat := by
        rw [UInt64.toNat_sub]; simp; omega
      have e : x.toInt = Int.negSucc ((0 - x.toUInt64).toNat - 1) := by rw [Int.negSucc_eq]; omega
      rw [e]
      show _ = (Float.ofNat ((0 - x.toUInt64).toNat - 1).succ).neg
      rw [show ((0 - x.toUInt64).toNat - 1).succ = (0 - x.toUInt64).toNat by omega, ofNat_small _ h]
      show Float.neg _ = _
      congr 3
      exact (UInt64.ofNat_toNat).symm
    · rfl

/-- `Float.ofInt x.toNat` de um inteiro sem sinal, sem passar por `Nat` quando `x < 2^53`. -/
@[inline] def f64OfU64 (x : UInt64) : Float :=
  if x < 0x20000000000000 then x.toFloat * 1.0 else Float.ofInt x.toNat

theorem f64OfU64_eq (x : UInt64) : f64OfU64 x = Float.ofInt x.toNat := by
  unfold f64OfU64
  split
  · rename_i h
    have h := UInt64.lt_iff_toNat_lt.mp h
    change _ < 2 ^ 53 at h
    show _ = Float.ofNat _
    rw [ofNat_small _ h]
    congr 2
    exact (UInt64.ofNat_toNat).symm
  · rfl

theorem f64OfI32_eq (x : Int32) : f64OfI64 x.toInt64 = Float.ofInt x.toInt := by
  rw [f64OfI64_eq, Int32.toInt_toInt64]

end Tabulean
