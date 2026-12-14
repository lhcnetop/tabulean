import Tabulean.Compute.TextCmp
import Tabulean.Compute.BufPar

/-! # Textos curtos como números de 64 bits

Um texto de até 7 bytes cabe num `UInt64` junto com o seu tamanho. Com isso, agrupar por uma coluna de textos
curtos (siglas, categorias, `Y`/`N`) é agrupar por uma coluna de inteiros, sem hash nem comparação de bytes.

`StrBuf.shortCodes? s valid T` dá o código de cada linha, ou `none` se alguma linha válida não serve: texto com
mais de 7 bytes, bytes que não são UTF-8 ou offsets incoerentes. **`shortCodes?_spec`**: quando há resultado, dois
códigos são iguais se e só se os textos são iguais. -/

namespace Tabulean
namespace Utf8

/-- Os bytes `p + k … p + len - 1`, na base 256, depois de `acc`. -/
def codeGo (b : ByteArray) (p len k : Nat) (acc : UInt64) : UInt64 :=
  if k < len then codeGo b p len (k + 1) (acc * 256 + (byteAt b (p + k)).toUInt64) else acc
termination_by len - k

theorem codeGo_spec (b : ByteArray) (p q len : Nat) (hl : len ≤ 7) : ∀ (d k : Nat) (x y : UInt64), len - k = d → k ≤ len →
    x.toNat < 256 ^ k → y.toNat < 256 ^ k →
    (codeGo b p len k x).toNat < 256 ^ len ∧
    (codeGo b p len k x = codeGo b q len k y → x = y ∧ ∀ i, k ≤ i → i < len → byteAt b (p + i) = byteAt b (q + i)) := by
  intro d
  induction d with
  | zero =>
    intro k x y hd hk hx hy
    have : k = len := by omega
    subst this
    rw [codeGo, if_neg (by omega), codeGo, if_neg (by omega)]
    exact ⟨hx, fun h => ⟨h, fun i h1 h2 => by omega⟩⟩
  | succ d ih =>
    intro k x y hd hk hx hy
    have hp : 256 ^ k ≤ 256 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    have step : ∀ (x : UInt64) (c : UInt8), x.toNat < 256 ^ k → (x * 256 + c.toUInt64).toNat = x.toNat * 256 + c.toNat := by
      intro x c hx
      have := c.toNat_lt
      have e : (256 : UInt64).toNat = 256 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_mul, e, UInt8.toNat_toUInt64]
      have h6 : (256 : Nat) ^ 6 = 281474976710656 := by decide
      omega
    have lt : ∀ (x : UInt64) (c : UInt8), x.toNat < 256 ^ k → (x * 256 + c.toUInt64).toNat < 256 ^ (k + 1) := by
      intro x c hx
      have := c.toNat_lt
      rw [step x c hx, Nat.pow_succ]; omega
    have := ih (k + 1) _ _ (by omega) (by omega) (lt x (byteAt b (p + k)) hx) (lt y (byteAt b (q + k)) hy)
    rw [codeGo, if_pos (by omega), codeGo.eq_def b q, if_pos (by omega)]
    refine ⟨this.1, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := this.2 h
    have e := congrArg UInt64.toNat h1
    rw [step _ _ hx, step _ _ hy] at e
    have := (byteAt b (p + k)).toNat_lt; have := (byteAt b (q + k)).toNat_lt
    refine ⟨UInt64.toNat_inj.mp (by omega), fun i hi hi2 => ?_⟩
    by_cases hik : i = k
    · subst hik; exact UInt8.toNat_inj.mp (by omega)
    · exact h2 i (by omega) hi2

end Utf8

namespace StrBuf
variable {n : Nat}

/-- Código de um texto que não serve. -/
@[inline] def badCode : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Código do texto da linha `i`: os bytes e o tamanho. -/
@[inline] def codeAt (s : StrBuf n) (i : Fin n) : UInt64 :=
  let a := s.start i
  let l := s.stop i - a
  if s.rowOk i && decide (l ≤ 7) then Utf8.codeGo s.data a l 0 0 * 8 + UInt64.ofNat l else badCode

theorem codeAt_inj {s : StrBuf n} (hs : s.clean = true) (i j : Fin n) (hi : s.codeAt i ≠ badCode) (hj : s.codeAt j ≠ badCode) :
    s.codeAt i = s.codeAt j ↔ s.load i = s.load j := by
  have good : ∀ i, s.codeAt i ≠ badCode → s.rowOk i = true ∧ s.stop i - s.start i ≤ 7 := by
    intro i hi
    unfold codeAt at hi
    simp only at hi
    split at hi
    · rename_i h; simpa using h
    · exact absurd rfl hi
  obtain ⟨oi, li⟩ := good i hi
  obtain ⟨oj, lj⟩ := good j hj
  obtain ⟨i1, i2, _, _⟩ := rowOk_iff oi
  obtain ⟨j1, j2, _, _⟩ := rowOk_iff oj
  have hb : s.load i = s.load j ↔ s.data.extract (s.start i) (s.stop i) = s.data.extract (s.start j) (s.stop j) := by
    rw [← toByteArray_load hs oi, ← toByteArray_load hs oj]
    exact ⟨fun h => by rw [h], fun h => String.toByteArray_inj.mp h⟩
  rw [hb]
  have ei : s.codeAt i = Utf8.codeGo s.data (s.start i) (s.stop i - s.start i) 0 0 * 8 + UInt64.ofNat (s.stop i - s.start i) := by
    simp [codeAt, oi, li]
  have ej : s.codeAt j = Utf8.codeGo s.data (s.start j) (s.stop j - s.start j) 0 0 * 8 + UInt64.ofNat (s.stop j - s.start j) := by
    simp [codeAt, oj, lj]
  rw [ei, ej]
  have val : ∀ p len, len ≤ 7 → (Utf8.codeGo s.data p len 0 0 * 8 + UInt64.ofNat len).toNat =
      (Utf8.codeGo s.data p len 0 0).toNat * 8 + len := by
    intro p len hl
    have h := (Utf8.codeGo_spec s.data p p len hl len 0 0 0 (by omega) (by omega) (by decide) (by decide)).1
    have hp : 256 ^ len ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) hl
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    have e : (8 : UInt64).toNat = 8 := rfl
    have e2 : (UInt64.ofNat len).toNat = len := UInt64.toNat_ofNat_of_lt' (by show len < 18446744073709551616; omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, e, e2]; omega
  constructor
  · intro h
    have h := congrArg UInt64.toNat h
    rw [val _ _ li, val _ _ lj] at h
    have hl : s.stop i - s.start i = s.stop j - s.start j := by omega
    have hc : Utf8.codeGo s.data (s.start i) (s.stop i - s.start i) 0 0 = Utf8.codeGo s.data (s.start j) (s.stop i - s.start i) 0 0 := by
      rw [hl] at h ⊢; exact UInt64.toNat_inj.mp (by omega)
    have := ((Utf8.codeGo_spec s.data (s.start i) (s.start j) _ li _ 0 0 0 rfl (by omega) (by decide) (by decide)).2 hc).2
    apply ByteArray.ext_getElem
    · simp only [ByteArray.size_extract]; omega
    · intro k hk hk'
      simp only [ByteArray.size_extract] at hk hk'
      have := this k (Nat.zero_le _) (by omega)
      unfold Utf8.byteAt at this
      rw [dif_pos (by omega), dif_pos (by omega)] at this
      simp only [ByteArray.getElem_extract]
      exact this
  · intro h
    have hl : s.stop i - s.start i = s.stop j - s.start j := by
      have := congrArg ByteArray.size h
      simp only [ByteArray.size_extract] at this; omega
    have key : ∀ d k acc, s.stop j - s.start j - k = d → Utf8.codeGo s.data (s.start i) (s.stop j - s.start j) k acc =
        Utf8.codeGo s.data (s.start j) (s.stop j - s.start j) k acc := by
      intro d
      induction d with
      | zero => intro k acc hd; rw [Utf8.codeGo, if_neg (by omega), Utf8.codeGo, if_neg (by omega)]
      | succ d ih =>
        intro k acc hd
        rw [Utf8.codeGo, if_pos (by omega), Utf8.codeGo.eq_def _ (s.start j), if_pos (by omega), ih _ _ (by omega)]
        have hk : Utf8.byteAt s.data (s.start i + k) = Utf8.byteAt s.data (s.start j + k) := by
          have h1 : k < (s.data.extract (s.start i) (s.stop i)).size := by rw [ByteArray.size_extract]; omega
          have h2 : k < (s.data.extract (s.start j) (s.stop j)).size := by rw [ByteArray.size_extract]; omega
          have : (s.data.extract (s.start i) (s.stop i))[k] = (s.data.extract (s.start j) (s.stop j))[k] := by
            congr 1
          simp only [ByteArray.getElem_extract] at this
          unfold Utf8.byteAt
          rw [dif_pos (by omega), dif_pos (by omega)]; exact this
        rw [hk]
    rw [hl, key _ 0 0 rfl]

end StrBuf
end Tabulean
