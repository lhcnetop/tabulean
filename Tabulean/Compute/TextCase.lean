import Tabulean.Api.Upper
import Tabulean.Compute.TextPut

/-! # Maiúsculas e minúsculas em UTF-8, byte a byte

`caseGo asc emit d e p a` acrescenta a `a` o texto `d[p, e)` com cada caractere trocado. Um byte ASCII vira o byte `asc z`; nos
outros, o caractere `c` é lido no byte inicial e `emit` escreve os que entram no lugar dele. Os bytes de continuação são pulados.
`toList_caseGo` diz que o resultado são os bytes de `l.flatMap g`, se `asc` e `emit` concordam com `g` (`CaseOk`). -/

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

/-! ## O laço -/

/-- `asc` e `emit` fazem o que `g` diz: `asc` nos caracteres de um byte, e `emit` em todos. -/
structure CaseOk (g : Char → List Char) (asc : UInt8 → UInt8) (emit : ByteArray → Char → ByteArray) : Prop where
  asc : ∀ k : Fin 128, enc (g (Char.ofNat k.val)) = (String.utf8EncodeChar (Char.ofNat k.val)).map asc
  emit : ∀ a c, (emit a c).data.toList = a.data.toList ++ enc (g c)

/-- A mesma volta sobre a lista dos bytes. -/
def caseL (g : Char → List Char) (asc : UInt8 → UInt8) : List UInt8 → List UInt8
  | [] => []
  | z :: t =>
    if z < 0x80 then asc z :: caseL g asc t
    else if first z then enc (g (decChar z (t.getD 0 0) (t.getD 1 0) (t.getD 2 0))) ++ caseL g asc t
    else caseL g asc t

variable {g : Char → List Char} {asc : UInt8 → UInt8} {emit : ByteArray → Char → ByteArray}

theorem caseL_skip (t r : List UInt8) (h : ∀ y ∈ t, first y = false) : caseL g asc (t ++ r) = caseL g asc r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [List.cons_append, caseL, ite_eq_right (fun k => by rw [first_of_lt k] at hy; cases hy), hy]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Um caractere que começa num byte ASCII só tem esse byte. -/
theorem enc_ascii (c : Char) (z : UInt8) (t : List UInt8) (h : String.utf8EncodeChar c = z :: t) (hz : z < 0x80) :
    t = [] ∧ ∃ k : Fin 128, c = Char.ofNat k.val := by
  have hv : c.val.toNat ≤ 0x7f := by
    unfold String.utf8EncodeChar at h
    simp only at h
    refine Classical.byContradiction fun hn => ?_
    rw [ite_eq_right hn] at h
    have hz := UInt8.lt_iff_toNat_lt.mp hz
    split at h
    · cases h; rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)] at hz; change _ < 128 at hz; omega
    · split at h <;> (cases h; rw [UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)] at hz; change _ < 128 at hz; omega)
  refine ⟨?_, ⟨c.val.toNat, by omega⟩, (Char.ofNat_toNat c).symm⟩
  unfold String.utf8EncodeChar at h
  simp only at h
  rw [ite_eq_left hv] at h; cases h; rfl

theorem caseL_enc (H : CaseOk g asc emit) (l : List Char) : caseL g asc (enc l) = enc (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, e, hz, ht⟩ := char_bytes c
    rw [List.flatMap_cons, enc_cons, enc_append, ← ih, e, List.cons_append, caseL]
    by_cases h : z < 0x80
    · obtain ⟨rfl, k, rfl⟩ := enc_ascii c z t e h
      rw [ite_eq_left h, H.asc k, e]; rfl
    · rw [ite_eq_right h, ite_eq_left hz, decChar_enc c z t _ e h, caseL_skip t _ ht]

/-- Com texto todo em ASCII basta trocar os bytes. -/
theorem enc_flatMap_ascii (H : CaseOk g asc emit) (l : List Char) (h : ∀ x ∈ enc l, x < 0x80) :
    enc (l.flatMap g) = (enc l).map asc := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [enc_cons] at h
    obtain ⟨k, rfl⟩ := char_of_byte fun x hx => h x (List.mem_append_left _ hx)
    rw [List.flatMap_cons, enc_cons, enc_append, List.map_append, H.asc, ih fun x hx => h x (List.mem_append_right _ hx)]

/-- O byte `q` de `d[0, e)`, ou 0 depois do fim. -/
@[inline] def byteOr0 (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (q : Nat) : UInt8 :=
  if h : q < e.toNat then d[q] else 0

/-- Acrescenta a `a` o texto `d[p, e)` com os caracteres trocados. -/
@[specialize asc emit] def caseGo (asc : UInt8 → UInt8) (emit : ByteArray → Char → ByteArray) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size)
    (p : USize) (a : ByteArray) : ByteArray :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then caseGo asc emit d e he (p + 1) (a.push (asc z))
    else if first z then
      let q := p.toNat
      caseGo asc emit d e he (p + 1) (emit a (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))))
    else caseGo asc emit d e he (p + 1) a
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

theorem toList_caseGo (H : CaseOk g asc emit) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (a : ByteArray) :
    (caseGo asc emit d e he p a).data.toList = a.data.toList ++ caseL g asc (bs d p.toNat e.toNat) := by
  have b : ∀ p : USize, ∀ h : p < e, bs d p.toNat e.toNat = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he) :: bs d (p + 1).toNat e.toNat := by
    intro p h; rw [usize_toNat_succ p e h]; exact bs_cons (USize.lt_iff_toNat_lt.mp h) he
  induction p, a using caseGo.induct (asc := asc) (emit := emit) (d := d) (e := e) (he := he) with
  | case1 p a h z hz ih =>
    rw [caseGo, dite_eq_left h]; simp only
    rw [ite_eq_left hz, ih, b p h, caseL, ite_eq_left hz, toList_push, List.append_assoc]; rfl
  | case2 p a h z hz hf q ih =>
    rw [caseGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_left hf, ih, b p h, caseL, ite_eq_right hz, ite_eq_left hf, H.emit, List.append_assoc]
    have hs := usize_toNat_succ p e h
    simp only [q, show p.toNat + 1 = (p + 1).toNat + 0 by omega, show p.toNat + 2 = (p + 1).toNat + 1 by omega,
      show p.toNat + 3 = (p + 1).toNat + 2 by omega, byteOr0_eq]
    rfl
  | case3 p a h z hz hf ih =>
    rw [caseGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_right hf, ih, b p h, caseL, ite_eq_right hz, ite_eq_right hf]
  | case4 p a h =>
    rw [caseGo, dite_eq_right h, bs_nil (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]; simp [caseL]

/-! ## Minúsculas -/

/-- As minúsculas dos caracteres de até dois bytes, calculadas uma vez. -/
def lowerTab : Array Char := Array.ofFn (n := 2048) fun k => lowerChar (Char.ofNat k)

/-- Acrescenta a minúscula de `c`. -/
@[inline] def putLower (a : ByteArray) (c : Char) : ByteArray :=
  putChar a (if h : c.toNat < lowerTab.size then lowerTab[c.toNat] else lowerChar c)

theorem lower_ok : CaseOk (fun c => [lowerChar c]) lowerByte putLower where
  asc := by decide +kernel
  emit a c := by
    unfold putLower
    rw [toList_putChar, enc_cons, show enc [] = [] from rfl, List.append_nil]
    split
    · simp [lowerTab]
    · rfl

/-! ## Maiúsculas -/

/-- As maiúsculas dos caracteres de até dois bytes, calculadas uma vez. -/
def upperTab : Array (List Char) := Array.ofFn (n := 2048) fun k => upperChars (Char.ofNat k)

@[inline] def upperByte (x : UInt8) : UInt8 := if x - 97 < 26 then x - 32 else x

@[inline] def upperTabled (c : Char) : List Char := if h : c.toNat < upperTab.size then upperTab[c.toNat] else upperChars c

theorem upperTabled_eq (c : Char) : upperTabled c = upperChars c := by
  unfold upperTabled
  split
  · simp only [upperTab, Array.getElem_ofFn]; exact congrArg upperChars (Char.ofNat_toNat c)
  · rfl

/-- Acrescenta os caracteres de `l`. -/
@[inline] def putChars (a : ByteArray) (l : List Char) : ByteArray :=
  match l with
  | [x] => putChar a x
  | l => l.foldl putChar a

theorem toList_putChars (l : List Char) (a : ByteArray) : (putChars a l).data.toList = a.data.toList ++ enc l := by
  have key : ∀ (l : List Char) (a : ByteArray), (l.foldl putChar a).data.toList = a.data.toList ++ enc l := by
    intro l
    induction l with
    | nil => intro a; simp [enc]
    | cons c l ih => intro a; rw [List.foldl_cons, ih, toList_putChar, enc_cons, List.append_assoc]
  unfold putChars
  split
  · exact key [_] a
  · exact key l a

/-- Acrescenta a maiúscula de `c`. -/
@[inline] def putUpper (a : ByteArray) (c : Char) : ByteArray := putChars a (upperTabled c)

theorem upper_ascii : ∀ k : Fin 128, enc (upperSpec (Char.ofNat k.val)) = (String.utf8EncodeChar (Char.ofNat k.val)).map upperByte := by
  have key : ∀ k : Fin 128, upperSpec (Char.ofNat k.val) = [lowerWith (upperRanges.take 1) (Char.ofNat k.val)] := by decide +kernel
  have low : ∀ k : Fin 128, enc [lowerWith (upperRanges.take 1) (Char.ofNat k.val)] = (String.utf8EncodeChar (Char.ofNat k.val)).map upperByte := by
    decide +kernel
  exact fun k => (congrArg enc (key k)).trans (low k)

theorem toList_putUpper (a : ByteArray) (c : Char) : (putUpper a c).data.toList = a.data.toList ++ enc (upperChars c) := by
  rw [putUpper, toList_putChars, upperTabled_eq]

theorem upper_ascii' (k : Fin 128) : enc (upperChars (Char.ofNat k.val)) = (String.utf8EncodeChar (Char.ofNat k.val)).map upperByte := by
  rw [upperChars_eq, upper_ascii]

theorem upper_ok : CaseOk upperChars upperByte putUpper := ⟨upper_ascii', toList_putUpper⟩

end Tabulean.Utf8
