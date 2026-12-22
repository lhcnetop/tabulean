import Tabulean.Compute.TextEq

/-! # Igualdade entre duas colunas de texto

`textEqColsK` é o `==` de textos com um caminho direto para `coluna == coluna`: compara o comprimento e os bytes das duas linhas, 8
por vez, sem copiar o bloco nem validar o UTF-8. Basta que os bytes de **uma** das colunas sejam ASCII no bloco: se a linha de lá não
tem U+FFFD, a outra só pode ser igual a ela com os mesmos bytes (`load_beq`), com UTF-8 válido ou não. O resto segue por `textEqLitK`. -/

namespace Tabulean
namespace TextBuf
variable {n m : Nat}

/-- Os bytes `[lo, hi)` de `s` são todos ASCII. -/
structure AsciiIn (s : TextBuf n) (lo hi : USize) : Prop where
  le : hi.toNat ≤ s.data.size
  ascii : ∀ j (h1 : lo.toNat ≤ j) (h2 : j < hi.toNat), s.data[j]'(by omega) < 0x80

/-- `AsciiIn`, testado 8 bytes por vez. -/
def asciiIn? (s : TextBuf n) (lo hi : USize) : Option (PLift (AsciiIn s lo hi)) :=
  if h : hi.toNat ≤ s.data.size then
    match s.facts with
    | .ascii k => some ⟨⟨h, fun j _ h2 => k j (by omega)⟩⟩
    | _ => if hk : Utf8.asciiGo s.data lo hi h (s.data.size / 8 + 9) = true then
      some ⟨⟨h, fun j h1 h2 => Utf8.asciiGo_spec _ _ _ h _ hk j h1 h2⟩⟩
    else none
  else none

/-- Uma linha ASCII vale os próprios bytes, e nenhum é de U+FFFD. -/
theorem AsciiIn.load {s : TextBuf n} {lo hi : USize} (H : AsciiIn s lo hi) {i : Fin n} (h1 : lo.toNat ≤ s.start i) (h2 : s.stop i ≤ hi.toNat) :
    (s.load i).toByteArray = s.data.extract (s.start i) (s.stop i) ∧ Utf8.fffd ∉ (s.load i).toList := by
  have hl := H.le
  have ha : ∀ x ∈ (s.data.extract (s.start i) (s.stop i)).data.toList, x < 0x80 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < (s.data.extract (s.start i) (s.stop i)).size := hj
    rw [ByteArray.size_extract] at hj'
    have := H.ascii (s.start i + j) (by omega) (by omega)
    have e : (s.data.extract (s.start i) (s.stop i)).data.toList[j] = (s.data.extract (s.start i) (s.stop i))[j]'(by rw [ByteArray.size_extract]; omega) := by
      rw [Array.getElem_toList]; rfl
    rw [e, ByteArray.getElem_extract]; exact this
  have hv : (s.data.extract (s.start i) (s.stop i)).IsValidUTF8 := by
    have := Utf8.ascii_valid _ ha
    have e : (s.data.extract (s.start i) (s.stop i)).data.toList.toByteArray = s.data.extract (s.start i) (s.stop i) := by
      apply ByteArray.ext; rw [List.data_toByteArray]
    rwa [e] at this
  have e : (s.load i).toByteArray = s.data.extract (s.start i) (s.stop i) := by
    unfold TextBuf.load Utf8.decode String.fromUTF8?
    rw [dite_eq_left hv]
    rfl
  refine ⟨e, fun hf => ?_⟩
  have e2 : (s.load i).toByteArray.data.toList = (s.load i).toList.flatMap String.utf8EncodeChar := by
    rw [← String.utf8Encode_toList]
    simp [List.utf8Encode]
  have hm : (0xEF : UInt8) ∈ (s.load i).toByteArray.data.toList := by
    rw [e2, List.mem_flatMap]
    exact ⟨_, hf, by decide⟩
  rw [e] at hm
  exact absurd (ha _ hm) (by decide)

/-- Linhas iguais são bytes iguais, se uma das duas é ASCII. -/
theorem load_beq_ascii {a : TextBuf n} {b : TextBuf m} {lo hi : USize} (H : AsciiIn b lo hi) {i : Fin n} {j : Fin m}
    (hi' : a.stop i ≤ a.data.size) (h1 : lo.toNat ≤ b.start j) (h2 : b.stop j ≤ hi.toNat) :
    (a.load i == b.load j) = decide (a.data.extract (a.start i) (a.stop i) = b.data.extract (b.start j) (b.stop j)) := by
  obtain ⟨e, hf⟩ := H.load h1 h2
  rw [load_beq hf hi', e]

/-- O que se confere uma vez por bloco: `b` é ASCII em `[lo, hi)`, `sa` é o tamanho de `a`, e `a8` e `b8`, os tamanhos menos 8. -/
structure EqOk (a : TextBuf n) (b : TextBuf m) (lo hi sa a8 b8 : USize) : Prop where
  ascii : AsciiIn b lo hi
  sa : sa.toNat ≤ a.data.size
  a8 : a8.toNat + 8 ≤ a.data.size
  b8 : b8.toNat + 8 ≤ b.data.size

/-- Quanto deslocar para jogar fora os bytes da primeira palavra que passam de `l`. -/
@[inline] def wordShift (l : USize) : UInt64 := if l < 8 then 64 - 8 * l.toUInt64 else 0

theorem wordShift_eq (l : USize) (h : 0 < l.toNat) : wordShift l = UInt64.ofNat (64 - 8 * min l.toNat 8) := by
  have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  unfold wordShift
  split
  · rename_i hl
    have hl := USize.lt_iff_toNat_lt.mp hl
    rw [e8] at hl
    have e : l.toUInt64 = UInt64.ofNat l.toNat := by apply UInt64.toNat_inj.mp; simp
    rw [e]
    generalize l.toNat = k at h hl
    match k, h, hl with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
  · rename_i hl
    have hl : ¬ l.toNat < 8 := fun k => hl (USize.lt_iff_toNat_lt.mpr (by rw [e8]; exact k))
    rw [Nat.min_eq_right (by omega)]; rfl

/-- A linha `i` de `a` é igual à linha `j` de `b`? Primeiro o comprimento, depois a primeira palavra; o resto dos bytes só é lido se
as duas passam. -/
@[inline] def sameRow {a : TextBuf n} {b : TextBuf m} {lo hi sa a8 b8 : USize} (H : EqOk a b lo hi sa a8 b8) (i : Fin n) (j : Fin m) : Bool :=
  let p := (a.offsets.get ⟨i.val, by omega⟩).toUSize
  let e := (a.offsets.get ⟨i.val + 1, by omega⟩).toUSize
  let q := (b.offsets.get ⟨j.val, by omega⟩).toUSize
  let f := (b.offsets.get ⟨j.val + 1, by omega⟩).toUSize
  if h : p ≤ e ∧ e ≤ sa ∧ lo ≤ q ∧ q ≤ f ∧ f ≤ hi then
    if e - p != f - q then false
    else
      have he : e.toNat ≤ a.data.size := Nat.le_trans (USize.le_iff_toNat_le.mp h.2.1) H.sa
      have hf : f.toNat ≤ b.data.size := Nat.le_trans (USize.le_iff_toNat_le.mp h.2.2.2.2) H.ascii.le
      if h8 : p < e ∧ p ≤ a8 ∧ q ≤ b8 then
        if (a.data.ugetUInt64LE p (Nat.le_trans (Nat.add_le_add_right (USize.le_iff_toNat_le.mp h8.2.1) 8) H.a8) ^^^
            b.data.ugetUInt64LE q (Nat.le_trans (Nat.add_le_add_right (USize.le_iff_toNat_le.mp h8.2.2) 8) H.b8)) <<< wordShift (e - p) == 0 then
          Utf8.eqW a.data b.data p e q f he hf a.data.size
        else false
      else Utf8.eqW a.data b.data p e q f he hf a.data.size
  else a.load i == b.load j

theorem sameRow_eq {a : TextBuf n} {b : TextBuf m} {lo hi sa a8 b8 : USize} (H : EqOk a b lo hi sa a8 b8) (i : Fin n) (j : Fin m) :
    sameRow H i j = (a.load i == b.load j) := by
  unfold sameRow
  simp only
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have ep : ((a.offsets.get ⟨i.val, by omega⟩).toUSize).toNat = a.start i := by simp [start]
    have ee : ((a.offsets.get ⟨i.val + 1, by omega⟩).toUSize).toNat = a.stop i := by simp [stop]
    have eq' : ((b.offsets.get ⟨j.val, by omega⟩).toUSize).toNat = b.start j := by simp [start]
    have ef : ((b.offsets.get ⟨j.val + 1, by omega⟩).toUSize).toNat = b.stop j := by simp [stop]
    have s1 := USize.toNat_sub_of_le _ _ h1
    have s2 := USize.toNat_sub_of_le _ _ h4
    have h1 := USize.le_iff_toNat_le.mp h1
    have h2 := USize.le_iff_toNat_le.mp h2
    have h3 := USize.le_iff_toNat_le.mp h3
    have h4 := USize.le_iff_toNat_le.mp h4
    have h5 := USize.le_iff_toNat_le.mp h5
    have k1 := H.sa
    have k2 := H.ascii.le
    rw [load_beq_ascii H.ascii (by omega) (by omega) (by omega)]
    have full : ∀ (ha : ((a.offsets.get ⟨i.val + 1, by omega⟩).toUSize).toNat ≤ a.data.size) (hb : ((b.offsets.get ⟨j.val + 1, by omega⟩).toUSize).toNat ≤ b.data.size) (k : Nat),
        Utf8.eqW a.data b.data (a.offsets.get ⟨i.val, by omega⟩).toUSize (a.offsets.get ⟨i.val + 1, by omega⟩).toUSize
        (b.offsets.get ⟨j.val, by omega⟩).toUSize (b.offsets.get ⟨j.val + 1, by omega⟩).toUSize ha hb k =
          decide (a.data.extract (a.start i) (a.stop i) = b.data.extract (b.start j) (b.stop j)) := by
      intro ha hb k
      rw [Utf8.eqW_eq, Utf8.cmpGo_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      simp only [ep, ee, eq', ef]
      exact ⟨fun e => Std.LawfulEqCmp.eq_of_compare e, fun e => by rw [e]; exact Std.compare_self⟩
    split
    · rename_i hne
      symm
      rw [decide_eq_false_iff_not]
      intro e
      have hlen := congrArg ByteArray.size e
      rw [ByteArray.size_extract, ByteArray.size_extract] at hlen
      exact bne_iff_ne.mp hne (USize.toNat_inj.mp (by omega))
    · split
      · rename_i h8
        split
        · exact full ..
        · rename_i hw
          symm
          rw [decide_eq_false_iff_not]
          intro e
          apply hw
          have hpos := USize.lt_iff_toNat_lt.mp h8.1
          rw [beq_iff_eq, wordShift_eq _ (by omega)]
          refine Utf8.shift_xor _ _ _ (by omega) (by omega) fun t ht => ?_
          have hlen := congrArg ByteArray.size e
          rw [ByteArray.size_extract, ByteArray.size_extract] at hlen
          have h1 : t < (a.data.extract (a.start i) (a.stop i)).size := by rw [ByteArray.size_extract]; omega
          have h2 : t < (b.data.extract (b.start j) (b.stop j)).size := by rw [ByteArray.size_extract]; omega
          have : (a.data.extract (a.start i) (a.stop i))[t] = (b.data.extract (b.start j) (b.stop j))[t] := by congr 1
          simpa only [ByteArray.getElem_extract, ep, eq'] using this
      · exact full ..
  · rfl

/-- `EqOk` para o trecho de `b` que as linhas usam, testado. `none`: há bytes que não são ASCII, ou menos de 8 bytes. -/
def eqOk? (a : TextBuf n) (b : TextBuf m) : Option ((lo : USize) ×' (hi : USize) ×' (sa : USize) ×' (a8 : USize) ×' (b8 : USize) ×' EqOk a b lo hi sa a8 b8) :=
  let lo := (b.offsets.get ⟨0, by omega⟩).toUSize
  let hi := (b.offsets.get ⟨m, by omega⟩).toUSize
  let sa := USize.ofNat a.data.size
  let a8 := USize.ofNat (a.data.size - 8)
  let b8 := USize.ofNat (b.data.size - 8)
  if h : sa.toNat ≤ a.data.size ∧ a8.toNat + 8 ≤ a.data.size ∧ b8.toNat + 8 ≤ b.data.size then
    match asciiIn? b lo hi with
    | some ⟨H⟩ => some ⟨lo, hi, sa, a8, b8, ⟨H, h.1, h.2.1, h.2.2⟩⟩
    | none => none
  else none

end TextBuf

/-- Duas colunas de texto, linha a linha. `none` se nenhuma das duas é ASCII. -/
def eqCols {n : Nat} (h : n * 8 < USize.size) (a b : Column .utf8 n) : Option (Column .bool n) :=
  match StrBuf.text? a.data, StrBuf.text? b.data with
  | some sa, some sb =>
    match TextBuf.eqOk? sa sb with
    | some ⟨_, _, _, _, _, H⟩ => some { data := Bitmap.ofFnB n (fun i => TextBuf.sameRow H i i) h, valid := andValid h a.valid b.valid }
    | none => match TextBuf.eqOk? sb sa with
      | some ⟨_, _, _, _, _, H⟩ => some { data := Bitmap.ofFnB n (fun i => TextBuf.sameRow H i i) h, valid := andValid h a.valid b.valid }
      | none => none
  | _, _ => none

theorem get_eqCols {n : Nat} (h : n * 8 < USize.size) (a b : Column .utf8 n) {o : Column .bool n} (e : eqCols h a b = some o) (i : Fin n) :
    o.get i = match a.get i, b.get i with | some x, some y => some ((x : String) == y) | _, _ => none := by
  unfold eqCols at e
  split at e
  · rename_i sa sb ha hb
    split at e
    · cases e
      rw [get_bool, Column.get_eq_vget a, Column.get_eq_vget b, vget_andValid]
      simp only [Bitmap.ofFnB_eq, Bitmap.get_ofFn, TextBuf.sameRow_eq, StrBuf.load_text? ha, StrBuf.load_text? hb]
      cases vget a.valid i <;> cases vget b.valid i <;> rfl
    · split at e
      · cases e
        rw [get_bool, Column.get_eq_vget a, Column.get_eq_vget b, vget_andValid]
        simp only [Bitmap.ofFnB_eq, Bitmap.get_ofFn, TextBuf.sameRow_eq, StrBuf.load_text? ha, StrBuf.load_text? hb]
        cases vget a.valid i <;> cases vget b.valid i
        · rfl
        · rfl
        · rfl
        · exact congrArg some (Bool.beq_comm ..)
      · cases e
  · cases e

/-- `==` de textos, direto nos bytes contra um literal ou entre duas colunas. -/
def textEqColsK : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some ((x : String) == y)) where
  run {n} h a b := match a, b with
    | .win a q ha, .win b r hb => (eqCols h (viewCol a q ha) (viewCol b r hb)).getD (textEqLitK.run h (.win a q ha) (.win b r hb))
    | a, b => textEqLitK.run h a b
  ok {n} h a b i := by
    split
    · rename_i N a q ha M b r hb
      cases e : eqCols h (viewCol a q ha) (viewCol b r hb) with
      | none => exact textEqLitK.ok h _ _ i
      | some c => rw [Option.getD_some, get_eqCols h _ _ e, get_viewCol, get_viewCol]; cases (Opd.win a q ha).get i <;> cases (Opd.win b r hb).get i <;> rfl
    · exact textEqLitK.ok h _ _ i

end Tabulean
