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

theorem off8_lt (a b : Int8) : a.toInt64.toUInt64 + 0x8000000000000000 < b.toInt64.toUInt64 + 0x8000000000000000 ↔ a < b := by
  rw [off64_lt, Int64.lt_iff_toInt_lt, Int8.lt_iff_toInt_lt, Int8.toInt_toInt64, Int8.toInt_toInt64]

theorem off16_lt (a b : Int16) : a.toInt64.toUInt64 + 0x8000000000000000 < b.toInt64.toUInt64 + 0x8000000000000000 ↔ a < b := by
  rw [off64_lt, Int64.lt_iff_toInt_lt, Int16.lt_iff_toInt_lt, Int16.toInt_toInt64, Int16.toInt_toInt64]

theorem offU8_lt (a b : UInt8) : a.toUInt64 + 0x8000000000000000 < b.toUInt64 + 0x8000000000000000 ↔ a < b := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
    show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  omega

theorem offU16_lt (a b : UInt16) : a.toUInt64 + 0x8000000000000000 < b.toUInt64 + 0x8000000000000000 ↔ a < b := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64,
    show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  omega

theorem offU32_lt (a b : UInt32) : a.toUInt64 + 0x8000000000000000 < b.toUInt64 + 0x8000000000000000 ↔ a < b := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  omega

variable {n : Nat} {t : DType}

/-- Um inteiro que cresce com o valor (0 em textos). `NaN` fica no topo, e `-0.0` e `0.0` são iguais. -/
@[inline] def _root_.Tabulean.Prim.ordCode : (p : Prim) → p.layout.Raw → UInt64
  | .bool, x => if x then 1 else 0
  | .int32, x => x.toInt32.toInt64.toUInt64 + 0x8000000000000000
  | .int8, x => x.toInt8.toInt64.toUInt64 + 0x8000000000000000
  | .int16, x => x.toInt16.toInt64.toUInt64 + 0x8000000000000000
  | .uint8, x => x.toUInt64 + 0x8000000000000000
  | .uint16, x => x.toUInt64 + 0x8000000000000000
  | .uint32, x => x.toUInt64 + 0x8000000000000000
  | .uint64, x => x
  | .int64, x => x + 0x8000000000000000
  | .float64, x => Float64Key.okey 0xFFFFFFFFFFFFFFFF x
  | .float32, x => (Float32Key.okey 0xFFFFFFFF x).toUInt64
  | .utf8, _ => 0
  | .int128, _ => 0

/-- O `Prim.ordCode` do valor de uma linha. -/
@[inline] def code (t : DType) {n : Nat} (s : t.Store n) (i : Fin n) : UInt64 := t.prim.ordCode (t.layout.load s i)

theorem _root_.Tabulean.Prim.lt_ordCode : (p : Prim) → p ≠ .utf8 → p ≠ .int128 → (a b : p.layout.Raw) → p.lt a b = decide (p.ordCode a < p.ordCode b)
  | .bool, _, _, a, b => by revert a b; decide
  | .int32, _, _, _, _ => decide_eq_decide.mpr (off32_lt _ _).symm
  | .int8, _, _, _, _ => decide_eq_decide.mpr (off8_lt _ _).symm
  | .int16, _, _, _, _ => decide_eq_decide.mpr (off16_lt _ _).symm
  | .uint8, _, _, _, _ => decide_eq_decide.mpr (offU8_lt _ _).symm
  | .uint16, _, _, _, _ => decide_eq_decide.mpr (offU16_lt _ _).symm
  | .uint32, _, _, _, _ => decide_eq_decide.mpr (offU32_lt _ _).symm
  | .uint64, _, _, _, _ => rfl
  | .int64, _, _, a, b => by
    have := off64_lt a.toInt64 b.toInt64
    rw [UInt64.toUInt64_toInt64, UInt64.toUInt64_toInt64] at this
    exact decide_eq_decide.mpr this.symm
  | .float64, _, _, _, _ => (Float64Key.okey_lt _ _).symm
  | .float32, _, _, _, _ => by
    refine (Float32Key.okey_lt _ _).symm.trans (decide_eq_decide.mpr ?_)
    show _ ↔ UInt32.toUInt64 _ < UInt32.toUInt64 _
    rw [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  | .utf8, h, _, _, _ => absurd rfl h
  | .int128, _, h, _, _ => absurd rfl h

theorem _root_.Tabulean.DType.prim_utf8 {t : DType} (h : t ≠ .utf8) : t.prim ≠ .utf8 := by
  intro e; cases t <;> first | exact h rfl | cases e

/-- **A ordem dos códigos é a do tipo.** -/
theorem ordLt_code (ht : t ≠ .utf8) (h128 : t.prim ≠ .int128) (s : t.Store n) (i j : Fin n) :
    t.ordLt (t.load s i) (t.load s j) = decide (code t s i < code t s j) := by
  rw [t.load_eq, t.load_eq, t.ordLt_ofRaw]; exact t.prim.lt_ordCode (t.prim_utf8 ht) h128 _ _

/-- O valor de um código: volta de `Prim.ordCode` nos tipos exatos. -/
@[inline] def _root_.Tabulean.Prim.ofOrd : (p : Prim) → UInt64 → p.layout.Raw
  | .bool, w => w != 0
  | .int32, w => (w - 0x8000000000000000).toInt64.toInt32.toUInt32
  | .int8, w => (w - 0x8000000000000000).toInt64.toInt8.toUInt8
  | .int16, w => (w - 0x8000000000000000).toInt64.toInt16.toUInt16
  | .uint8, w => (w - 0x8000000000000000).toUInt8
  | .uint16, w => (w - 0x8000000000000000).toUInt16
  | .uint32, w => (w - 0x8000000000000000).toUInt32
  | .uint64, w => w
  | .int64, w => w - 0x8000000000000000
  | .float32, _ => (0 : UInt32)
  | .float64, _ => (0 : UInt64)
  | .utf8, _ => ""
  | .int128, _ => (default : I128)

theorem _root_.Tabulean.Prim.ofOrd_ordCode : (p : Prim) → p.exact = true → (x : p.layout.Raw) → p.ofOrd (p.ordCode x) = x
  | .bool, _, x => by revert x; decide
  | .int32, _, x => by
    show (x.toInt32.toInt64.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64.toInt32.toUInt32 = x
    rw [UInt64.add_sub_cancel, Int64.toInt64_toUInt64, Int32.toInt32_toInt64]; rfl
  | .int8, _, x => by
    show (x.toInt8.toInt64.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64.toInt8.toUInt8 = x
    rw [UInt64.add_sub_cancel]; exact Prim.sext8 x
  | .int16, _, x => by
    show (x.toInt16.toInt64.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64.toInt16.toUInt16 = x
    rw [UInt64.add_sub_cancel]; exact Prim.sext16 x
  | .uint8, _, x => by
    show (x.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toUInt8 = x
    rw [UInt64.add_sub_cancel]; exact Prim.zext8 x
  | .uint16, _, x => by
    show (x.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toUInt16 = x
    rw [UInt64.add_sub_cancel]; exact Prim.zext16 x
  | .uint32, _, x => by
    show (x.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toUInt32 = x
    rw [UInt64.add_sub_cancel]; exact Prim.zext32 x
  | .uint64, _, _ => rfl
  | .int64, _, x => UInt64.add_sub_cancel x _
  | .int128, h, _ => by cases h

theorem ordLt_ordCode (h : t.prim.exact = true) (a b : t.Val) :
    t.ordLt a b = decide (t.prim.ordCode (t.toRaw a) < t.prim.ordCode (t.toRaw b)) := by
  rw [t.ordLt_eq_prim]; exact t.prim.lt_ordCode (fun e => by rw [e] at h; cases h) (fun e => by rw [e] at h; cases h) _ _

theorem ordNaN_exact (h : t.prim.exact = true) (a : t.Val) : t.ordNaN a = false := by cases t <;> first | rfl | cases h

/-- Comparação pelos códigos. `l` põe os nulos no fim. -/
@[inline] def ccmp (d l vi vj : Bool) (a b : UInt64) : Ordering :=
  if vi then if vj then (if (if d then b < a else a < b) then .lt else if (if d then a < b else b < a) then .gt else .eq) else if l then .lt else .gt
  else if vj then (if l then .gt else .lt) else .eq

end Tabulean
