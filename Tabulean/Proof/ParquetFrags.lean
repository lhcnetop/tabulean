import Tabulean.Proof.TextPages
import Tabulean.Proof.ParquetGroupsFixed
import Tabulean.Proof.ParquetDictRead

/-! # Textos: os fragmentos de uma coluna

`decodeStrPage_ok`: toda página de texto aceita vira um fragmento bem formado (`FragOK`). -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## O fragmento de uma página -/

/-- Um fragmento bem formado. -/
structure FragOK (f : Frag) : Prop where
  small : f.nv * 8 < USize.size
  offs : OffsTo f.offs f.nv f.nv f.vals.size
  len : f.vals.size < 2 ^ 31
  valid : f.nulls ≠ 0 → f.valid.size ≤ (f.nv + 7) / 8

theorem FragOK.of {f : Frag} {T : Nat} (h1 : f.nv * 8 < USize.size) (h2 : OffsTo f.offs f.nv f.nv T) (h3 : f.vals.size = T) (h4 : T < 2 ^ 31)
    (h5 : f.nulls ≠ 0 → f.valid.size ≤ (f.nv + 7) / 8) : FragOK f := ⟨h1, by rw [h3]; exact h2, by omega, h5⟩

theorem decodeDict_ok {bs : ByteArray} {codec : Nat} {dp : DictPage} {d : Dict} (h : decodeDict .utf8 bs codec dp = .ok d) : StrDict d := by
  unfold decodeDict at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v _
  obtain ⟨b, s, e⟩ := v
  simp only [beq_self_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  split at h
  · cases h
  rename_i T hT
  split at h
  · cases h
  rename_i hc2
  split at h
  · cases h
  cases h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  exact ⟨c1, c2, T, (plainStrs_page c2 c1 (checkStrTotal_ok hc2) (Nat.le_add_right _ 8) (.inl rfl) rfl hT).1⟩

/-! ## Páginas DELTA: o que a conferência garante -/

theorem decodeStrPage_ok {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (hd : ∀ d, dict = some d → StrDict d)
    (h : decodeStrPage opt dict pg pb = .ok f) : FragOK f ∧ f.nv = pg.nv := by
  have hU := usize_big
  obtain ⟨g, c, hr, rfl⟩ := decodeStrPage_raw h
  replace h := hr
  suffices FragOK g ∧ g.nv = pg.nv from ⟨⟨this.1.small, this.1.offs, this.1.len, this.1.valid⟩, this.2⟩
  rw [decodeStrRaw_eq] at h
  cases hc : checkStrCount pg.nv with
  | error e => rw [hc] at h; cases h
  | ok u =>
  cases hl : pageLevels opt pb pg.nv with
  | error e => rw [hc, hl] at h; cases h
  | ok l =>
  rw [hc, hl] at h
  replace h : strTail dict pg pb l.1 l.2 = .ok g := h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  obtain ⟨pv, pres⟩ := l
  unfold strTail at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨l1, l2⟩ := pageLevels_le hl
  have l3 := levels_cnt hl
  have hpv : (pg.nv - pres == 0) = true ∨ (if (pg.nv - pres == 0) = true then ByteArray.empty else pv).size < USize.size := by
    by_cases c : (pg.nv - pres == 0) = true
    · exact .inl c
    · rw [ite_eq_right c]; right; omega
  have hK : pres = if (pg.nv - pres == 0) = true then pg.nv else cnt (bitAt (if (pg.nv - pres == 0) = true then ByteArray.empty else pv)) 0 pg.nv := by
    by_cases c : pg.nv - pres = 0
    · simp only [c, beq_self_eq_true, ↓reduceIte] at l3 ⊢; exact l3
    · have c' : (pg.nv - pres == 0) = false := by simpa using c
      simp only [c, c', Bool.false_eq_true, ↓reduceIte] at l3 ⊢; exact l3
  have hval : pg.nv - pres ≠ 0 → (if (pg.nv - pres == 0) = true then ByteArray.empty else pv).size ≤ (pg.nv + 7) / 8 := by
    intro c; rw [ite_eq_right (by simpa using c)]; exact l2
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, o2⟩ := plainStrs_page c2 c1 ht (Nat.le_refl _) hpv hK hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    rename_i idx _
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨d1, d2, E, d3⟩ := hd d rfl
    obtain ⟨o1, o2, _⟩ := dictStrs_offs (vals := d.vals) c2 ht d2 d1 d3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    rename_i idx _
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨d1, d2, E, d3⟩ := hd d rfl
    obtain ⟨o1, o2, _⟩ := dictStrs_offs (vals := d.vals) c2 ht d2 d1 d3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
  · split at h
    · cases h
    rename_i t _
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, _⟩ := checkTextRows_ok c2 ht hc3
    exact ⟨.of c2 o1 rfl ht hval, rfl⟩
  · split at h
    · cases h
    rename_i t _
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, _⟩ := checkTextRows_ok c2 ht hc3
    exact ⟨.of c2 o1 rfl ht hval, rfl⟩
  · cases h

end Tabulean.Parquet
