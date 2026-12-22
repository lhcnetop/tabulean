import Tabulean.Compute.TextIx

/-! # Textos curtos como números

Um texto de até 7 bytes cabe num `UInt64`. Agrupar por uma coluna de textos curtos (siglas, categorias, `Y`/`N`) vira
agrupar por uma coluna de inteiros, sem hash nem comparação de bytes.

O código soma `(byte + 1) * 256^k` para cada byte `k`: como nenhum "dígito" é zero, ele também guarda o tamanho (`codeNat_inj`).
Textos de 1 ou 2 bytes têm códigos pequenos, que o `group_by` endereça direto. `code_spec`: o código de uma linha, mais um, ou
`badCode` se ela não serve (mais bytes que o limite, offsets incoerentes ou um caractere cortado). -/

namespace Tabulean
open TextIx

namespace TextCode

/-- O código dos `l` bytes a partir de `p`, sem limite de tamanho. -/
def codeNat (b : ByteArray) (p : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => (Utf8.byteAt b p).toNat + 1 + 256 * codeNat b (p + 1) l

theorem codeNat_inj (a b : ByteArray) : ∀ (l m p q : Nat), codeNat a p l = codeNat b q m → l = m ∧ ∀ i, i < l → Utf8.byteAt a (p + i) = Utf8.byteAt b (q + i) := by
  intro l
  induction l with
  | zero =>
    intro m p q h
    cases m with
    | zero => exact ⟨rfl, fun i hi => by omega⟩
    | succ m => simp only [codeNat] at h; omega
  | succ l ih =>
    intro m p q h
    cases m with
    | zero => simp only [codeNat] at h; omega
    | succ m =>
      simp only [codeNat] at h
      have h1 := (Utf8.byteAt a p).toNat_lt
      have h2 := (Utf8.byteAt b q).toNat_lt
      obtain ⟨e, hb⟩ := ih m (p + 1) (q + 1) (by omega)
      refine ⟨by omega, fun i hi => ?_⟩
      cases i with
      | zero => exact UInt8.toNat_inj.mp (by simp only [Nat.add_zero]; omega)
      | succ i => have := hb i (by omega); rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i] at this

theorem codeNat_congr (a b : ByteArray) : ∀ (l p q : Nat), (∀ i, i < l → Utf8.byteAt a (p + i) = Utf8.byteAt b (q + i)) → codeNat a p l = codeNat b q l := by
  intro l
  induction l with
  | zero => intro p q _; rfl
  | succ l ih =>
    intro p q h
    simp only [codeNat]
    rw [ih (p + 1) (q + 1) (fun i hi => by have := h (i + 1) (by omega); rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 i]),
      show Utf8.byteAt a p = Utf8.byteAt b q from h 0 (by omega)]

theorem codeNat_lt (b : ByteArray) (l p : Nat) : codeNat b p l < 2 * 256 ^ l := by
  have key : ∀ (l p : Nat), 255 * codeNat b p l + 256 ≤ 256 * 256 ^ l := by
    intro l
    induction l with
    | zero => intro p; simp [codeNat]
    | succ l ih =>
      intro p
      have := ih (p + 1); have := (Utf8.byteAt b p).toNat_lt
      simp only [codeNat, Nat.pow_succ]; omega
  have := key l p
  omega

/-- `codeNat` em 64 bits, byte a byte. -/
def codeGo (b : ByteArray) (p : Nat) : Nat → UInt64
  | 0 => 0
  | l + 1 => (Utf8.byteAt b p).toUInt64 + 1 + 256 * codeGo b (p + 1) l

theorem codeGo_eq (b : ByteArray) : ∀ (l p : Nat), l ≤ 7 → (codeGo b p l).toNat = codeNat b p l := by
  intro l
  induction l with
  | zero => intro p _; rfl
  | succ l ih =>
    intro p hl
    have h1 := ih (p + 1) (by omega)
    have h2 := codeNat_lt b l (p + 1)
    have h3 := (Utf8.byteAt b p).toNat_lt
    have h4 : 256 ^ l ≤ 256 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : (256 : Nat) ^ 6 = 281474976710656 := by decide
    simp only [codeGo, codeNat]
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h1, UInt8.toNat_toUInt64, show (1 : UInt64).toNat = 1 from rfl,
      show (256 : UInt64).toNat = 256 from rfl]
    omega

/-- Uma unidade em cada um dos `l` primeiros dígitos. -/
def uns : Nat → Nat
  | 0 => 0
  | l + 1 => 1 + 256 * uns l

theorem uns_mod (l : Nat) (hl : l ≤ 7) : 72340172838076673 % 2 ^ (8 * l) = uns l ∧ uns l ≤ 282578800148737 := by
  have : ∀ k : Fin 8, 72340172838076673 % 2 ^ (8 * k.val) = uns k.val ∧ uns k.val ≤ 282578800148737 := by decide
  exact this ⟨l, by omega⟩

theorem mask_nat (l : Nat) (hl : l ≤ 7) : (((1 : UInt64) <<< (8 * UInt64.ofNat l)) - 1).toNat = 2 ^ (8 * l) - 1 := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem codeNat_word (b : ByteArray) : ∀ (l p x : Nat), (∀ k, k < l → (Utf8.byteAt b (p + k)).toNat = x / 2 ^ (8 * k) % 256) →
    codeNat b p l = x % 2 ^ (8 * l) + uns l := by
  intro l
  induction l with
  | zero => intro p x _; simp [codeNat, uns, Nat.mod_one]
  | succ l ih =>
    intro p x h
    have h0 := h 0 (by omega)
    have := ih (p + 1) (x / 256) (fun k hk => by
      have := h (k + 1) (by omega)
      rw [show p + 1 + k = p + (k + 1) by omega, this, show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul])
    simp only [codeNat, uns]
    rw [this, show 8 * (l + 1) = 8 + 8 * l by omega, Nat.pow_add, Nat.mod_mul]
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [h0, show (2 : Nat) ^ 8 = 256 from rfl]; omega

/-- O código de até 7 bytes, lidos de uma vez quando há 8 no buffer. -/
@[inline] def code (b : ByteArray) (p l : USize) : UInt64 :=
  if h : p.toNat + 8 ≤ b.size then
    let m := ((1 : UInt64) <<< (8 * l.toUInt64)) - 1
    (b.ugetUInt64LE p h &&& m) + ((0x0101010101010101 : UInt64) &&& m)
  else codeGo b p.toNat l.toNat

theorem code_eq (b : ByteArray) (p l : USize) (hl : l.toNat ≤ 7) : (code b p l).toNat = codeNat b p.toNat l.toNat := by
  unfold code
  split
  · rename_i h
    have dg : ∀ k, k < 8 → (Utf8.byteAt b (p.toNat + k)).toNat = (b.ugetUInt64LE p h).toNat / 2 ^ (8 * k) % 256 := by
      intro k hk
      rw [← byte_nat _ _ hk]
      unfold Utf8.byteAt
      rw [dite_eq_left (show p.toNat + k < b.size by omega)]
      exact congrArg UInt8.toNat (Utf8.byte_of_join (fun k => b[p.toNat + k.val]'(by omega)) ⟨k, hk⟩).symm
    have hw := (b.ugetUInt64LE p h).toNat_lt
    generalize b.ugetUInt64LE p h = w at dg hw
    have el : l.toUInt64 = UInt64.ofNat l.toNat := by simp
    simp only [el]
    generalize l.toNat = l at hl
    rw [UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_and, mask_nat l hl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    rw [codeNat_word b l p.toNat w.toNat fun k hk => dg k (by omega)]
    obtain ⟨hk, hu⟩ := uns_mod l hl
    have hx : w.toNat % 2 ^ (8 * l) < 2 ^ (8 * l) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hp : 2 ^ (8 * l) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have h56 : (2 : Nat) ^ 56 = 72057594037927936 := by decide
    rw [show (0x0101010101010101 : UInt64).toNat = 72340172838076673 from rfl, hk]; omega
  · exact codeGo_eq b _ _ hl

/-- Código de um texto que não serve. -/
@[inline] def badCode : UInt64 := 0xFFFFFFFFFFFFFFFF

variable {n : Nat}

/-- O código da linha `k` mais um, se o texto serve e tem até `mx` bytes. -/
@[inline] def rowCode (s : TextBuf n) (dU : USize) (hd : dU.toNat = s.data.size) (mx : USize) (k : USize) (h : k.toNat < n) : UInt64 :=
  let p := offU s k (by omega)
  let q := offU s (k + 1) (by
    have := s.offsets.size_eq; have := s.offsets.lt_usize
    rw [USize.toNat_add, show (1 : USize).toNat = 1 by simp]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega))
  if p ≤ q && q ≤ dU && q - p ≤ mx && edgeU s.data dU hd p && edgeU s.data dU hd q then code s.data p (q - p) + 1 else badCode

theorem rowCode_spec (s : TextBuf n) (dU : USize) (hd) (mx : USize) (hmx : mx.toNat ≤ 7) (k : USize) (h : k.toNat < n)
    (hb : rowCode s dU hd mx k h ≠ badCode) : s.rowOk ⟨k.toNat, h⟩ = true ∧ s.stop ⟨k.toNat, h⟩ - s.start ⟨k.toNat, h⟩ ≤ mx.toNat ∧
      (rowCode s dU hd mx k h).toNat = codeNat s.data (s.start ⟨k.toNat, h⟩) (s.stop ⟨k.toNat, h⟩ - s.start ⟨k.toNat, h⟩) + 1 := by
  have hn : (n + 1) * 4 < USize.size := s.offsets.size_eq ▸ s.offsets.lt_usize
  have e : (k + 1).toNat = k.toNat + 1 := by rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp
  unfold rowCode at hb ⊢
  simp only at hb ⊢
  split at hb
  · rename_i hc
    rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, edgeU_eq] at hc
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
    have es : (offU s k (by omega)).toNat = s.start ⟨k.toNat, h⟩ := offU_eq ..
    have et : (offU s (k + 1) (by omega)).toNat = s.stop ⟨k.toNat, h⟩ := by rw [offU_eq]; unfold TextBuf.stop; simp only [e]
    have hp1 := USize.le_iff_toNat_le.mp c1
    have hp2 := USize.le_iff_toNat_le.mp c2
    have hp3 := USize.le_iff_toNat_le.mp c3
    have el := USize.toNat_sub_of_le _ _ c1
    rw [el] at hp3
    rw [es] at c4 hp1 hp3 el; rw [et] at c5 hp1 hp2 hp3 el
    refine ⟨by simp only [TextBuf.rowOk, c4, c5, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega, hp3, ?_⟩
    have hv := code_eq s.data (offU s k (by omega)) (offU s (k + 1) (by omega) - offU s k (by omega)) (by omega)
    have hl := codeNat_lt s.data (s.stop ⟨k.toNat, h⟩ - s.start ⟨k.toNat, h⟩) (s.start ⟨k.toNat, h⟩)
    have h4 : 256 ^ (s.stop ⟨k.toNat, h⟩ - s.start ⟨k.toNat, h⟩) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    rw [el, es] at hv
    rw [UInt64.toNat_add, hv, show (1 : UInt64).toNat = 1 from rfl]; omega
  · exact absurd rfl hb

/-- Linhas boas: códigos iguais, textos iguais. -/
theorem code_load {s : TextBuf n} (hs : s.clean = true) {i j : Fin n} (oi : s.rowOk i = true) (oj : s.rowOk j = true) :
    codeNat s.data (s.start i) (s.stop i - s.start i) = codeNat s.data (s.start j) (s.stop j - s.start j) ↔ s.load i = s.load j := by
  obtain ⟨i1, i2, _, _⟩ := TextBuf.rowOk_iff oi
  obtain ⟨j1, j2, _, _⟩ := TextBuf.rowOk_iff oj
  have hb : s.load i = s.load j ↔ s.data.extract (s.start i) (s.stop i) = s.data.extract (s.start j) (s.stop j) := by
    rw [← TextBuf.toByteArray_load hs oi, ← TextBuf.toByteArray_load hs oj]
    exact ⟨fun h => by rw [h], fun h => String.toByteArray_inj.mp h⟩
  rw [hb]
  constructor
  · intro h
    obtain ⟨hl, hc⟩ := codeNat_inj _ _ _ _ _ _ h
    apply ByteArray.ext_getElem
    · simp only [ByteArray.size_extract]; omega
    · intro k hk hk'
      simp only [ByteArray.size_extract] at hk hk'
      have := hc k (by omega)
      unfold Utf8.byteAt at this
      rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
      simp only [ByteArray.getElem_extract]
      exact this
  · intro h
    have hl : s.stop i - s.start i = s.stop j - s.start j := by
      have := congrArg ByteArray.size h
      simp only [ByteArray.size_extract] at this; omega
    rw [hl]
    refine codeNat_congr _ _ _ _ _ fun k hk => ?_
    have h1 : k < (s.data.extract (s.start i) (s.stop i)).size := by rw [ByteArray.size_extract]; omega
    have h2 : k < (s.data.extract (s.start j) (s.stop j)).size := by rw [ByteArray.size_extract]; omega
    have : (s.data.extract (s.start i) (s.stop i))[k] = (s.data.extract (s.start j) (s.stop j))[k] := by congr 1
    simp only [ByteArray.getElem_extract] at this
    unfold Utf8.byteAt
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact this

end TextCode
end Tabulean
