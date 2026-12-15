import Tabulean.Api.Expr

/-! # O valor de uma linha como inteiro que cresce com ele

`code` leva cada valor a um `UInt64` com a mesma ordem (`ordLt_code`), e `ccmp` compara dois códigos, com a direção e a posição dos
nulos. O `sort` e o `rank` conferem a ordem das linhas com eles: cada valor é lido uma vez, e `Float` não custa chamadas de função. -/

namespace Tabulean

theorem toNat_off64 (x : Int64) : ((x.toUInt64 + 0x8000000000000000).toNat : Int) = x.toInt + 2 ^ 63 := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have h3 : (x.toUInt64.toNat : Int) = x.toInt % 2 ^ 64 := by
    show (x.toBitVec.toNat : Int) = x.toBitVec.toInt % 2 ^ 64
    rw [BitVec.toInt_eq_toNat_cond]; have := x.toBitVec.isLt; split <;> omega
  rw [UInt64.toNat_add, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  omega

theorem off64_lt (a b : Int64) : a.toUInt64 + 0x8000000000000000 < b.toUInt64 + 0x8000000000000000 ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, Int64.lt_iff_toInt_lt]
  have := toNat_off64 a; have := toNat_off64 b; omega

theorem off32_lt (a b : Int32) :
    a.toInt64.toUInt64 + 0x8000000000000000 < b.toInt64.toUInt64 + 0x8000000000000000 ↔ a < b := by
  rw [off64_lt, Int64.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt, Int32.toInt_toInt64, Int32.toInt_toInt64]

variable {n : Nat} {t : DType}

/-- Um inteiro que cresce com o valor (0 em textos). `NaN` fica no topo, e `-0.0` e `0.0` são iguais. -/
@[inline] def code : (t : DType) → {n : Nat} → t.Store n → Fin n → UInt64
  | .bool, _, s, i => if Bitmap.get s i then 1 else 0
  | .int32, _, s, i => (Buf.get s i).toInt32.toInt64.toUInt64 + 0x8000000000000000
  | .int64, _, s, i => Buf.get s i + 0x8000000000000000
  | .timestamp, _, s, i => Buf.get s i + 0x8000000000000000
  | .date, _, s, i => (Buf.get s i).toInt32.toInt64.toUInt64 + 0x8000000000000000
  | .float64, _, s, i => Float64Key.okey 0xFFFFFFFFFFFFFFFF (Buf.get s i)
  | .float32, _, s, i => (Float32Key.okey 0xFFFFFFFF (Buf.get s i)).toUInt64
  | .utf8, _, _, _ => 0

/-- **A ordem dos códigos é a do tipo.** -/
theorem ordLt_code (ht : t ≠ .utf8) (s : t.Store n) (i j : Fin n) :
    t.ordLt (t.load s i) (t.load s j) = decide (code t s i < code t s j) := by
  have h64 : ∀ a b : UInt64, decide (a.toInt64 < b.toInt64) = decide (a + 0x8000000000000000 < b + 0x8000000000000000) := fun a b => by
    have := off64_lt a.toInt64 b.toInt64
    rw [UInt64.toUInt64_toInt64, UInt64.toUInt64_toInt64] at this
    exact decide_eq_decide.mpr this.symm
  cases t with
  | bool => show (!Bitmap.get s i && Bitmap.get s j) = decide ((if Bitmap.get s i then 1 else 0 : UInt64) < if Bitmap.get s j then 1 else 0)
            cases Bitmap.get s i <;> cases Bitmap.get s j <;> decide
  | int32 => exact decide_eq_decide.mpr (off32_lt _ _).symm
  | int64 => exact h64 _ _
  | timestamp => exact h64 _ _
  | date => exact decide_eq_decide.mpr (off32_lt _ _).symm
  | float64 => exact (Float64Key.okey_lt _ _).symm
  | float32 =>
    refine (Float32Key.okey_lt _ _).symm.trans (decide_eq_decide.mpr ?_)
    show _ ↔ UInt32.toUInt64 _ < UInt32.toUInt64 _
    rw [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  | utf8 => exact absurd rfl ht

/-- Comparação pelos códigos. `l` põe os nulos no fim. -/
@[inline] def ccmp (d l vi vj : Bool) (a b : UInt64) : Ordering :=
  if vi then if vj then (if (if d then b < a else a < b) then .lt else if (if d then a < b else b < a) then .gt else .eq) else if l then .lt else .gt
  else if vj then (if l then .gt else .lt) else .eq

end Tabulean
