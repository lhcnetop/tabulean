import Std.Data.HashSet.Lemmas
import Tabulean.Compute.TextEq

/-! # Pertinência a uma lista, por coluna

`isInK t vs` diz se o valor está em `vs`. Com poucos valores, cada linha é comparada com a lista; com muitos, inteiros,
datas e textos usam uma tabela de hash. Em textos, poucos valores são comparados pelos bytes, uma vez por valor. Floats usam sempre a
lista, porque neles `NaN` é igual a `NaN` e `-0.0` é igual a `0.0`. -/

namespace Tabulean

/-- Até este tamanho, a lista ganha da tabela (em textos, até 3). -/
def isInShort : Nat := 12

/-- Um laço por tipo: a lista, ou a tabela quando ela é longa. -/
@[inline] def isInHash {t : DType} [BEq t.Val] [Hashable t.Val] [EquivBEq t.Val] [LawfulHashable t.Val] (vs : List t.Val) :
    Kern1 (t := t) (u := .bool) (fun x => some (vs.contains x)) :=
  let s := Std.HashSet.ofList vs
  (Kern1.total (t := t) (u := .bool) (fun x => s.contains x)).congr fun x => by rw [Std.HashSet.contains_ofList]

/-- A coluna de textos comparada com cada valor, e os resultados juntados bit a bit. -/
def textIsInCol {n : Nat} (h : n * 8 < USize.size) (c : Column .utf8 n) : List String → Column .bool n
  | [] => { data := Bitmap.ofBytes n h fun _ => 0, valid := c.valid }
  | [v] => textEqLitK.run h (.col c) (.lit (some v))
  | v :: vs => korCol h (textEqLitK.run h (.col c) (.lit (some v))) (textIsInCol h c vs)

theorem get_textIsInCol {n : Nat} (h : n * 8 < USize.size) (c : Column .utf8 n) (vs : List String) (i : Fin n) :
    (textIsInCol h c vs).get i = (c.get i).bind fun x => some (vs.contains (x : String)) := by
  induction vs with
  | nil =>
    rw [textIsInCol, get_bool, Column.get_eq_vget]
    simp only [Bitmap.get_ofBytes, Cat.bit8_eq _ _ (Bitmap.mod8 _)]
    cases vget c.valid i <;> simp
  | cons v vs ih =>
    have e : (textEqLitK.run h (.col c) (.lit (some v))).get i = (c.get i).bind fun x => some ((x : String) == v) := by
      have g : (Opd.col c).get i = c.get i := by first | rfl | exact Opd.get_col c i
      rw [textEqLitK.ok, g]; simp only [Opd.get]; cases c.get i <;> rfl
    cases vs with
    | nil => rw [textIsInCol, e]; simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    | cons w ws =>
      rw [textIsInCol, get_korCol, e, ih]
      · cases c.get i with
        | none => rfl
        | some x =>
          simp only [Option.bind_some, List.contains_cons]
          cases (x : String) == v <;> cases ((x : String) == w || ws.contains x) <;> rfl
      · simp

/-- Pertinência por coluna. -/
def isInK : (t : DType) → (vs : List t.Val) → Kern1 (t := t) (u := .bool) (fun x => some (vs.contains x))
  | .bool, vs => .total (t := .bool) (u := .bool) (fun x => vs.contains x)
  | .int32, vs => if vs.length ≤ isInShort then .total (t := .int32) (u := .bool) (fun x => vs.contains x) else isInHash (t := .int32) (vs : List Int32)
  | .int8, vs => if vs.length ≤ isInShort then .total (t := .int8) (u := .bool) (fun x => vs.contains x) else isInHash (t := .int8) (vs : List Int8)
  | .int16, vs => if vs.length ≤ isInShort then .total (t := .int16) (u := .bool) (fun x => vs.contains x) else isInHash (t := .int16) (vs : List Int16)
  | .uint8, vs => if vs.length ≤ isInShort then .total (t := .uint8) (u := .bool) (fun x => vs.contains x) else isInHash (t := .uint8) (vs : List UInt8)
  | .uint16, vs => if vs.length ≤ isInShort then .total (t := .uint16) (u := .bool) (fun x => vs.contains x) else isInHash (t := .uint16) (vs : List UInt16)
  | .uint32, vs => if vs.length ≤ isInShort then .total (t := .uint32) (u := .bool) (fun x => vs.contains x) else isInHash (t := .uint32) (vs : List UInt32)
  | .uint64, vs => if vs.length ≤ isInShort then .total (t := .uint64) (u := .bool) (fun x => vs.contains x) else isInHash (t := .uint64) (vs : List UInt64)
  | .int64, vs => if vs.length ≤ isInShort then .total (t := .int64) (u := .bool) (fun x => vs.contains x) else isInHash (t := .int64) (vs : List Int64)
  | .float64, vs => .total (t := .float64) (u := .bool) (fun x => @List.contains Float ⟨DType.floatEq⟩ vs x)
  | .float32, vs => .total (t := .float32) (u := .bool) (fun x => @List.contains Float32 ⟨DType.float32Eq⟩ vs x)
  | .timestamp, vs => if vs.length ≤ isInShort then .total (t := .timestamp) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .timestamp) (vs : List Timestamp)
  | .date, vs => if vs.length ≤ isInShort then .total (t := .date) (u := .bool) (fun x => vs.contains x) else isInHash (t := .date) (vs : List Date)
  | .timestampMs, vs => if vs.length ≤ isInShort then .total (t := .timestampMs) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .timestampMs) (vs : List TimestampMs)
  | .timestampNs, vs => if vs.length ≤ isInShort then .total (t := .timestampNs) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .timestampNs) (vs : List TimestampNs)
  | .time, vs => if vs.length ≤ isInShort then .total (t := .time) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .time) (vs : List Time)
  | .decimal p s ok, vs => if vs.length ≤ isInShort then .total (t := .decimal p s ok) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .decimal p s ok) (vs : List (Decimal p s ok))
  | .decimal128 p s ok, vs => if vs.length ≤ isInShort then .total (t := .decimal128 p s ok) (u := .bool) (fun x => vs.contains x)
    else isInHash (t := .decimal128 p s ok) (vs : List (Decimal128 p s ok))
  | .utf8, vs => if vs.length ≤ 3 then ⟨fun h c => textIsInCol h c vs, fun h c i => get_textIsInCol h c vs i, none⟩
    else isInHash (t := .utf8) (vs : List String)

end Tabulean
