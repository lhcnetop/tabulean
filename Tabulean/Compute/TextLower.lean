import Tabulean.Api.Lower
import Tabulean.Compute.TextPut

/-! # Minúsculas em UTF-8, byte a byte

`lowGo d e p a` acrescenta a `a` as minúsculas de `d[p, e)`. Um byte ASCII vira um byte; nos outros, o caractere é lido no byte
inicial e os bytes de continuação são pulados. `toList_lowGo` diz que o resultado são os bytes de `l.map lowerChar`. -/

namespace Tabulean.Utf8

/-! ## Um caractere -/

/-- O caractere que começa no byte `z`, seguido de `x`, `y` e `w`. -/
@[inline] def decChar (z x y w : UInt8) : Char :=
  if z < 0xe0 then Char.ofNat ((z.toNat - 0xc0) * 64 + (x.toNat - 0x80))
  else if z < 0xf0 then Char.ofNat ((z.toNat - 0xe0) * 4096 + (x.toNat - 0x80) * 64 + (y.toNat - 0x80))
  else Char.ofNat ((z.toNat - 0xf0) * 262144 + (x.toNat - 0x80) * 4096 + (y.toNat - 0x80) * 64 + (w.toNat - 0x80))

theorem decChar_enc (c : Char) (z : UInt8) (t r : List UInt8) (h : String.utf8EncodeChar c = z :: t) (hz : ¬ z < 0x80) :
    decChar z ((t ++ r).getD 0 0) ((t ++ r).getD 1 0) ((t ++ r).getD 2 0) = c := by
  have hv : c.val.toNat < 0x110000 := by have := c.valid; unfold UInt32.isValidChar Nat.isValidChar at this; omega
  have ofc : ∀ k, k = c.val.toNat → Char.ofNat k = c := fun k e => by rw [e]; exact Char.ofNat_toNat c
  unfold String.utf8EncodeChar at h
  simp only at h
  split at h
  · cases h
    refine absurd ?_ hz
    rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
    show _ < 128; omega
  · split at h
    · cases h
      unfold decChar
      rw [ite_eq_left (by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]; show _ < 224; omega)]
      apply ofc
      simp only [List.cons_append, List.getD_cons_zero]
      rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega), UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
      omega
    · split at h
      · cases h
        unfold decChar
        rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]; show ¬ _ < 224; omega),
          ite_eq_left (by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]; show _ < 240; omega)]
        apply ofc
        simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega), UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega),
          UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
        omega
      · cases h
        unfold decChar
        rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]; show ¬ _ < 224; omega),
          ite_eq_right (by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]; show ¬ _ < 240; omega)]
        apply ofc
        simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega), UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega),
          UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega), UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
        omega

/-- Acrescenta os bytes de `c`. -/
@[inline] def putChar (a : ByteArray) (c : Char) : ByteArray :=
  let v := c.val.toNat
  if v ≤ 0x7f then a.push (UInt8.ofNat v)
  else if v ≤ 0x7ff then (a.push (UInt8.ofNat (v / 64 % 0x20 + 0xc0))).push (UInt8.ofNat (v % 0x40 + 0x80))
  else if v ≤ 0xffff then
    ((a.push (UInt8.ofNat (v / 4096 % 0x10 + 0xe0))).push (UInt8.ofNat (v / 64 % 0x40 + 0x80))).push (UInt8.ofNat (v % 0x40 + 0x80))
  else
    (((a.push (UInt8.ofNat (v / 262144 % 0x08 + 0xf0))).push (UInt8.ofNat (v / 4096 % 0x40 + 0x80))).push
      (UInt8.ofNat (v / 64 % 0x40 + 0x80))).push (UInt8.ofNat (v % 0x40 + 0x80))

theorem toList_push (a : ByteArray) (x : UInt8) : (a.push x).data.toList = a.data.toList ++ [x] := by
  simp [ByteArray.push]

theorem toList_putChar (a : ByteArray) (c : Char) : (putChar a c).data.toList = a.data.toList ++ String.utf8EncodeChar c := by
  unfold putChar String.utf8EncodeChar
  simp only
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- As minúsculas dos caracteres de até dois bytes, calculadas uma vez. -/
def lowerTab : Array Char := Array.ofFn (n := 2048) fun k => lowerChar (Char.ofNat k)

@[inline] def lowerTabled (c : Char) : Char := if h : c.toNat < lowerTab.size then lowerTab[c.toNat] else lowerChar c

theorem lowerTabled_eq (c : Char) : lowerTabled c = lowerChar c := by
  unfold lowerTabled
  split
  · simp [lowerTab]
  · rfl

/-! ## O laço -/

/-- A mesma volta sobre a lista dos bytes. -/
def lowL : List UInt8 → List UInt8
  | [] => []
  | z :: t =>
    if z < 0x80 then lowerByte z :: lowL t
    else if first z then String.utf8EncodeChar (lowerChar (decChar z (t.getD 0 0) (t.getD 1 0) (t.getD 2 0))) ++ lowL t
    else lowL t

theorem lowL_skip (t r : List UInt8) (h : ∀ y ∈ t, first y = false) : lowL (t ++ r) = lowL r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [List.cons_append, lowL, ite_eq_right (fun k => by rw [first_of_lt k] at hy; cases hy), hy]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem enc_lowerAscii (c : Char) (z : UInt8) (t : List UInt8) (h : String.utf8EncodeChar c = z :: t) (hz : z < 0x80) :
    t = [] ∧ String.utf8EncodeChar (lowerChar c) = [lowerByte z] := by
  have key : ∀ k : Fin 128, String.utf8EncodeChar (lowerChar (Char.ofNat k.val)) =
      (String.utf8EncodeChar (Char.ofNat k.val)).map lowerByte := by decide +kernel
  have hv : c.val.toNat ≤ 0x7f := by
    unfold String.utf8EncodeChar at h
    simp only at h
    refine Classical.byContradiction fun hn => ?_
    rw [ite_eq_right hn] at h
    have hz := UInt8.lt_iff_toNat_lt.mp hz
    split at h
    · cases h; rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)] at hz; change _ < 128 at hz; omega
    · split at h <;> (cases h; rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)] at hz; change _ < 128 at hz; omega)
  have hk := key ⟨c.val.toNat, by omega⟩
  rw [show Char.ofNat c.val.toNat = c from Char.ofNat_toNat c, h] at hk
  have ht : t = [] := by
    unfold String.utf8EncodeChar at h
    simp only at h
    rw [ite_eq_left hv] at h; cases h; rfl
  subst ht
  exact ⟨rfl, hk⟩

theorem lowL_enc (l : List Char) : lowL (enc l) = enc (l.map lowerChar) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, e, hz, ht⟩ := char_bytes c
    rw [List.map_cons, enc_cons, enc_cons, ← ih, e, List.cons_append, lowL]
    by_cases h : z < 0x80
    · obtain ⟨rfl, h2⟩ := enc_lowerAscii c z t e h
      rw [ite_eq_left h, h2]; rfl
    · rw [ite_eq_right h, ite_eq_left hz, decChar_enc c z t _ e h, lowL_skip t _ ht]

/-- O byte `q` de `d[0, e)`, ou 0 depois do fim. -/
@[inline] def byteOr0 (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (q : Nat) : UInt8 :=
  if h : q < e.toNat then d[q] else 0

/-- Acrescenta a `a` as minúsculas de `d[p, e)`. -/
def lowGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (a : ByteArray) : ByteArray :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then lowGo d e he (p + 1) (a.push (lowerByte z))
    else if first z then
      let q := p.toNat
      lowGo d e he (p + 1) (putChar a (lowerTabled (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3)))))
    else lowGo d e he (p + 1) a
  else a
termination_by e.toNat - p.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ p e h]; omega)

theorem byteOr0_eq (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p k : Nat) :
    byteOr0 d e he (p + k) = (bs d p e.toNat).getD k 0 := by
  unfold byteOr0
  split
  · rename_i h
    have hp : p + k < d.data.toList.length := by simp only [Array.length_toList, ByteArray.size_data]; omega
    simp only [bs, List.getD, List.getElem?_drop, List.getElem?_take, h, ite_true, List.getElem?_eq_getElem hp, Option.getD_some]
    rfl
  · rename_i h
    simp only [bs, List.getD, List.getElem?_drop, List.getElem?_take, h, ite_false, Option.getD_none]

theorem toList_lowGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (a : ByteArray) :
    (lowGo d e he p a).data.toList = a.data.toList ++ lowL (bs d p.toNat e.toNat) := by
  have b : ∀ p : USize, ∀ h : p < e, bs d p.toNat e.toNat = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he) :: bs d (p + 1).toNat e.toNat := by
    intro p h; rw [usize_toNat_succ p e h]; exact bs_cons (USize.lt_iff_toNat_lt.mp h) he
  induction p, a using lowGo.induct (d := d) (e := e) (he := he) with
  | case1 p a h z hz ih =>
    rw [lowGo, dite_eq_left h]; simp only
    rw [ite_eq_left hz, ih, b p h, lowL, ite_eq_left hz, toList_push, List.append_assoc]; rfl
  | case2 p a h z hz hf q ih =>
    rw [lowGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_left hf, ih, b p h, lowL, ite_eq_right hz, ite_eq_left hf, toList_putChar, List.append_assoc, lowerTabled_eq]
    have hs := usize_toNat_succ p e h
    simp only [q, show p.toNat + 1 = (p + 1).toNat + 0 by omega, show p.toNat + 2 = (p + 1).toNat + 1 by omega,
      show p.toNat + 3 = (p + 1).toNat + 2 by omega, byteOr0_eq]
    rfl
  | case3 p a h z hz hf ih =>
    rw [lowGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_right hf, ih, b p h, lowL, ite_eq_right hz, ite_eq_right hf]
  | case4 p a h =>
    rw [lowGo, dite_eq_right h, bs_nil (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]; simp [lowL]

end Tabulean.Utf8
