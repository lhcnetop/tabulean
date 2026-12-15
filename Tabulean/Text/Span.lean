import Tabulean.Compute.TextCase
import Tabulean.Compute.TextEq

/-! # Trechos de texto em UTF-8, para as funções de dois textos

`Span d p e l` diz que os bytes `d[p, e)` são os caracteres `l`. `stripU` conta quantos bytes do começo dois trechos têm em comum,
parando entre dois caracteres (`strip_span`), e `codesU` escreve os códigos dos caracteres num buffer, quatro bytes cada um. -/

namespace Tabulean.Text
open Utf8

/-- Os bytes `d[p, e)` são os dos caracteres `l`. -/
structure Span (d : ByteArray) (p e : USize) (l : List Char) : Prop where
  le : p.toNat ≤ e.toNat
  size : e.toNat ≤ d.size
  enc : Utf8.enc l = bs d p.toNat e.toNat

variable {a b d : ByteArray}

theorem Span.nil_iff {p e : USize} {l : List Char} (h : Span d p e l) : p = e ↔ l = [] := by
  have hl := length_bs (p := p.toNat) h.size
  rw [← h.enc] at hl
  constructor
  · rintro rfl
    cases l with
    | nil => rfl
    | cons c l =>
      obtain ⟨z, t, hc, _⟩ := char_bytes c
      rw [enc_cons, hc] at hl; simp at hl
  · rintro rfl
    have := h.le
    apply USize.toNat_inj.mp
    simp at hl; omega

/-- Um trecho não vazio começa num byte inicial. -/
theorem Span.first {p e : USize} {l : List Char} (h : Span d p e l) : ∀ z t, bs d p.toNat e.toNat = z :: t → Utf8.first z = true := by
  intro z t ht
  cases l with
  | nil => rw [← h.enc] at ht; cases ht
  | cons c l => exact enc_head (c :: l) [] (by simp) z t (by rw [List.append_nil, h.enc, ht])

/-! ## O próximo caractere -/

/-- A posição do caractere seguinte. -/
@[inline] def nextU (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) : USize := advU d p e he 1

theorem Span.next {p e : USize} {c : Char} {l : List Char} (h : Span d p e (c :: l)) : Span d (nextU d p e h.size) e l := by
  obtain ⟨_, h2, h3⟩ := advU_spec d p e h.size 1 h.le
  refine ⟨h2, h.size, ?_⟩
  unfold nextU
  rw [h3, ← h.enc, advL_enc]; rfl

/-! ## O começo em comum -/

/-- Bytes iguais de `a[p + i …]` e `b[q + i …]`, um a um. -/
def lcpGo (a b : ByteArray) (p q n : USize) (ha : p.toNat + n.toNat ≤ a.size) (hb : q.toNat + n.toNat ≤ b.size)
    (sa : a.size < USize.size) (sb : b.size < USize.size) (i : USize) : USize :=
  if h : i < n then
    have hi := USize.lt_iff_toNat_lt.mp h
    if a.uget (p + i) (by rw [usize_toNat_add_lt _ _ (by omega)]; omega) == b.uget (q + i) (by rw [usize_toNat_add_lt _ _ (by omega)]; omega) then
      lcpGo a b p q n ha hb sa sb (i + 1)
    else i
  else i
termination_by n.toNat - i.toNat
decreasing_by rw [usize_toNat_succ i n h]; omega

/-- O mesmo, de 8 em 8. -/
def lcpW (a b : ByteArray) (p q n : USize) (ha : p.toNat + n.toNat ≤ a.size) (hb : q.toNat + n.toNat ≤ b.size)
    (sa : a.size < USize.size) (sb : b.size < USize.size) (i : USize) : Nat → USize
  | 0 => lcpGo a b p q n ha hb sa sb i
  | f + 1 =>
    if h : i ≤ n ∧ 8 ≤ n - i then
      have hi : i.toNat + 8 ≤ n.toNat := by
        have h1 := USize.le_iff_toNat_le.mp h.1
        have h2 := USize.le_iff_toNat_le.mp h.2
        rw [USize.toNat_sub_of_le _ _ h.1, show (8 : USize).toNat = 8 from toNat_ofNat_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)] at h2
        omega
      if a.ugetUInt64LE (p + i) (by rw [usize_toNat_add_lt _ _ (by omega)]; omega) ==
          b.ugetUInt64LE (q + i) (by rw [usize_toNat_add_lt _ _ (by omega)]; omega) then
        lcpW a b p q n ha hb sa sb (i + 8) f
      else lcpGo a b p q n ha hb sa sb i
    else lcpGo a b p q n ha hb sa sb i

/-- De `i` a `r` os bytes são iguais, e em `r` são diferentes ou os trechos acabam. -/
def Common (a b : ByteArray) (p q : Nat) (i n r : Nat) : Prop :=
  i ≤ r ∧ r ≤ n ∧ (∀ t, i ≤ t → t < r → a[p + t]? = b[q + t]?) ∧ (r < n → a[p + r]? ≠ b[q + r]?)

theorem lcpGo_ok {p q n : USize} {ha hb sa sb} (i : USize) (hi : i.toNat ≤ n.toNat) :
    Common a b p.toNat q.toNat i.toNat n.toNat (lcpGo a b p q n ha hb sa sb i).toNat := by
  induction i using lcpGo.induct (a := a) (b := b) (p := p) (q := q) (n := n) (ha := ha) (hb := hb) (sa := sa) (sb := sb) with
  | case1 i h hi' he ih =>
    have hs := usize_toNat_succ i n h
    unfold lcpGo
    rw [dite_eq_left h, ite_eq_left he]
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨by omega, h2, fun t ht1 ht2 => ?_, h4⟩
    by_cases e : t = i.toNat
    · subst e
      have he : a[(p + i).toNat]'_ = b[(q + i).toNat]'_ := eq_of_beq he
      simp only [usize_toNat_add_lt p i (by omega), usize_toNat_add_lt q i (by omega)] at he
      rw [getElem?_pos a (p.toNat + i.toNat) (by omega), getElem?_pos b (q.toNat + i.toNat) (by omega), he]
    · exact h3 t (by omega) ht2
  | case2 i h hi' he =>
    unfold lcpGo
    rw [dite_eq_left h, ite_eq_right he]
    refine ⟨Nat.le_refl _, hi, fun t _ _ => by omega, fun _ k => he (beq_iff_eq.mpr ?_)⟩
    show a[(p + i).toNat]'_ = b[(q + i).toNat]'_
    simp only [usize_toNat_add_lt p i (by omega), usize_toNat_add_lt q i (by omega)]
    rw [getElem?_pos a (p.toNat + i.toNat) (by omega), getElem?_pos b (q.toNat + i.toNat) (by omega)] at k
    exact Option.some.inj k
  | case3 i h =>
    unfold lcpGo
    rw [dite_eq_right h]
    exact ⟨Nat.le_refl _, hi, fun t _ _ => by omega, fun k => absurd (USize.lt_iff_toNat_lt.mpr k) h⟩

theorem lcpW_ok {p q n : USize} {ha hb sa sb} (f : Nat) (i : USize) (hi : i.toNat ≤ n.toNat) :
    Common a b p.toNat q.toNat i.toNat n.toNat (lcpW a b p q n ha hb sa sb i f).toNat := by
  induction f generalizing i with
  | zero => exact lcpGo_ok i hi
  | succ f ih =>
    unfold lcpW
    split
    · rename_i h
      have e8 : (8 : USize).toNat = 8 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
      have hi' : i.toNat + 8 ≤ n.toNat := by
        have h1 := USize.le_iff_toNat_le.mp h.1
        have h2 := USize.le_iff_toNat_le.mp h.2
        rw [USize.toNat_sub_of_le _ _ h.1, e8] at h2
        omega
      simp only
      split
      · rename_i he
        have hs : (i + 8).toNat = i.toNat + 8 := by rw [usize_toNat_add_lt _ _ (by omega), e8]
        obtain ⟨h1, h2, h3, h4⟩ := ih (i + 8) (by omega)
        refine ⟨by omega, h2, fun t ht1 ht2 => ?_, h4⟩
        by_cases e : t < i.toNat + 8
        · have k := bytes_of_word _ _ (eq_of_beq he) (t - i.toNat) (by omega)
          simp only [usize_toNat_add_lt p i (by omega), usize_toNat_add_lt q i (by omega), show p.toNat + i.toNat + (t - i.toNat) = p.toNat + t by omega,
            show q.toNat + i.toNat + (t - i.toNat) = q.toNat + t by omega] at k
          rw [getElem?_pos a (p.toNat + t) (by omega), getElem?_pos b (q.toNat + t) (by omega), k]
        · exact h3 t (by omega) ht2
      · exact lcpGo_ok i hi
    · exact lcpGo_ok i hi

/-- Volta até as duas posições estarem entre caracteres. -/
def backU (a b : ByteArray) (p q i : USize) : USize :=
  if h : i = 0 then 0
  else if edge a (p + i).toNat && edge b (q + i).toNat then i else backU a b p q (i - 1)
termination_by i.toNat
decreasing_by
  have h0 : 0 < i.toNat := Nat.pos_of_ne_zero fun k => h (USize.toNat_inj.mp (by simpa using k))
  have e1 : (1 : USize).toNat = 1 := by simp
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e1]; omega

theorem backU_ok (p q i : USize) (h : edge a p.toNat = true ∧ edge b q.toNat = true) :
    (backU a b p q i).toNat ≤ i.toNat ∧ edge a (p + backU a b p q i).toNat = true ∧ edge b (q + backU a b p q i).toNat = true ∧
    ∀ j : USize, (backU a b p q i).toNat < j.toNat → j.toNat ≤ i.toNat → ¬ (edge a (p + j).toNat = true ∧ edge b (q + j).toNat = true) := by
  induction i using backU.induct (a := a) (b := b) (p := p) (q := q) with
  | case1 =>
    unfold backU; rw [dite_eq_left rfl]
    exact ⟨Nat.le_refl _, by simpa using h.1, by simpa using h.2, fun j h1 h2 => by omega⟩
  | case2 i hi he =>
    unfold backU
    rw [dite_eq_right hi, ite_eq_left he]
    have k := Bool.and_eq_true_iff.mp he
    exact ⟨Nat.le_refl _, k.1, k.2, fun j h1 h2 => by omega⟩
  | case3 i hi he ih =>
    unfold backU
    rw [dite_eq_right hi, ite_eq_right he]
    have h0 : 0 < i.toNat := Nat.pos_of_ne_zero fun k => hi (USize.toNat_inj.mp (by simpa using k))
    have e1 : (1 : USize).toNat = 1 := by simp
    have := USize.toNat_sub_of_le i 1 (USize.le_iff_toNat_le.mpr (by omega))
    refine ⟨by omega, ih.2.1, ih.2.2.1, fun j h1 h2 => ?_⟩
    by_cases e : j.toNat = i.toNat
    · rw [USize.toNat_inj.mp e]; exact fun k => he (Bool.and_eq_true_iff.mpr k)
    · exact ih.2.2.2 j h1 (by omega)

/-- O menor dos dois comprimentos. -/
@[inline] def minLen (p pe q qe : USize) : USize := if pe - p < qe - q then pe - p else qe - q

theorem minLen_le {p pe q qe : USize} (hp : p.toNat ≤ pe.toNat) (hq : q.toNat ≤ qe.toNat) :
    (minLen p pe q qe).toNat ≤ pe.toNat - p.toNat ∧ (minLen p pe q qe).toNat ≤ qe.toNat - q.toNat ∧
      min (pe.toNat - p.toNat) (qe.toNat - q.toNat) ≤ (minLen p pe q qe).toNat := by
  have e1 := USize.toNat_sub_of_le pe p (USize.le_iff_toNat_le.mpr hp)
  have e2 := USize.toNat_sub_of_le qe q (USize.le_iff_toNat_le.mpr hq)
  unfold minLen
  split
  · rename_i h; have := USize.lt_iff_toNat_lt.mp h; omega
  · rename_i h; have := mt USize.lt_iff_toNat_lt.mpr h; omega

theorem data_getElem? (a : ByteArray) (i : Nat) : a.data[i]? = a[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a i h, getElem?_pos a.data i h]; rfl
  · rw [getElem?_neg a i h, getElem?_neg a.data i h]

/-- Quantos bytes `a[p, pe)` e `b[q, qe)` têm em comum no começo, em caracteres inteiros. -/
@[inline] def stripU (a b : ByteArray) (p pe q qe : USize) (hp : p.toNat ≤ pe.toNat) (hq : q.toNat ≤ qe.toNat) (ha : pe.toNat ≤ a.size)
    (hb : qe.toNat ≤ b.size) (sa : a.size < USize.size) (sb : b.size < USize.size) : USize :=
  let n := minLen p pe q qe
  have hn : p.toNat + n.toNat ≤ a.size ∧ q.toNat + n.toNat ≤ b.size := by have := minLen_le hp hq; simp only [n]; omega
  backU a b p q (lcpW a b p q n hn.1 hn.2 sa sb 0 n.toNat)

theorem edge_of_span {p e : USize} {l : List Char} (h : Span d p e l) (he : edge d e.toNat = true) : edge d p.toNat = true := by
  by_cases k : p.toNat < e.toNat
  · have hs := h.size
    unfold edge
    rw [dite_eq_left (by omega)]
    exact h.first _ _ (bs_cons k hs)
  · have := h.le
    rw [show p.toNat = e.toNat by omega]; exact he

/-- **O começo comum, em bytes, é um começo comum em caracteres**, e é o maior: depois dele os caracteres são diferentes. -/
theorem strip_span {p pe q qe : USize} {l m : List Char} (hl : Span a p pe l) (hm : Span b q qe m) (ea : edge a pe.toNat = true)
    (eb : edge b qe.toNat = true) (sa : a.size < USize.size) (sb : b.size < USize.size) :
    let i := stripU a b p pe q qe hl.le hm.le hl.size hm.size sa sb
    ∃ c l' m', l = c ++ l' ∧ m = c ++ m' ∧ Span a (p + i) pe l' ∧ Span b (q + i) qe m' ∧
      ∀ x y s t, l' = x :: s → m' = y :: t → x ≠ y := by
  intro i
  have hp := hl.le; have hq := hm.le; have ha := hl.size; have hb := hm.size
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ : i.toNat ≤ pe.toNat - p.toNat ∧ i.toNat ≤ qe.toNat - q.toNat ∧ (∀ t, t < i.toNat → a[p.toNat + t]? = b[q.toNat + t]?) ∧
      edge a (p + i).toNat = true ∧ edge b (q + i).toNat = true ∧
      ∀ j : USize, i.toNat < j.toNat → j.toNat ≤ pe.toNat - p.toNat → j.toNat ≤ qe.toNat - q.toNat →
        (∀ t, i.toNat ≤ t → t < j.toNat → a[p.toNat + t]? = b[q.toNat + t]?) → ¬ (edge a (p + j).toNat = true ∧ edge b (q + j).toNat = true) := by
    simp only [i, stripU]
    have hn := minLen_le hp hq
    have e0 : (0 : USize).toNat = 0 := by simp
    obtain ⟨_, k2, k3, k4⟩ := lcpW_ok (a := a) (b := b) (p := p) (q := q) (n := minLen p pe q qe)
      (ha := by omega) (hb := by omega) (sa := sa) (sb := sb) (minLen p pe q qe).toNat 0 (by omega)
    obtain ⟨j1, j2, j3, j4⟩ := backU_ok (a := a) (b := b) p q
      (lcpW a b p q (minLen p pe q qe) (by omega) (by omega) sa sb 0 (minLen p pe q qe).toNat) ⟨edge_of_span hl ea, edge_of_span hm eb⟩
    refine ⟨by omega, by omega, fun t ht => k3 t (by omega) (by omega), j2, j3, fun j h1 h2 h3 h4 => j4 j h1 ?_⟩
    refine Classical.byContradiction fun h5 => ?_
    exact k4 (by omega) (h4 _ j1 (by omega))
  have ep : (p + i).toNat = p.toNat + i.toNat := usize_toNat_add_lt _ _ (by omega)
  have eq : (q + i).toNat = q.toNat + i.toNat := usize_toNat_add_lt _ _ (by omega)
  have same : bs a p.toNat (p + i).toNat = bs b q.toNat (q + i).toNat := by
    apply List.ext_getElem?
    intro t
    simp only [bs, ep, eq, List.getElem?_drop, List.getElem?_take]
    by_cases ht : t < i.toNat
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have := i3 t ht
      simpa [data_getElem?] using this
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  -- o resto de cada lado começa num byte inicial
  have rest : ∀ {d : ByteArray} {r e : USize}, r.toNat ≤ e.toNat → e.toNat ≤ d.size → edge d r.toNat = true →
      ∀ z t, bs d r.toNat e.toNat = z :: t → Utf8.first z = true := by
    intro d r e h1 h2 h3 z t ht
    by_cases k : r.toNat < e.toNat
    · rw [bs_cons k h2] at ht
      cases ht
      unfold edge at h3
      rw [dite_eq_left (by omega)] at h3; exact h3
    · rw [bs_nil (by omega)] at ht; cases ht
  have sa' := bs_split a (p := p.toNat) (q := (p + i).toNat) (e := pe.toNat) (by omega) (by omega)
  have sb' := bs_split b (p := q.toNat) (q := (q + i).toNat) (e := qe.toNat) (by omega) (by omega)
  obtain ⟨l', ⟨c, hc⟩, hl'⟩ := enc_split l _ _ (hl.enc.trans sa'.symm) (rest (by omega) ha i4)
  obtain ⟨m', ⟨c', hc'⟩, hm'⟩ := enc_split m _ _ (hm.enc.trans sb'.symm) (rest (by omega) hb i5)
  have q1 : enc c = bs a p.toNat (p + i).toNat := by
    have := hl.enc; rw [← hc, enc_append, hl', ← sa'] at this; exact List.append_cancel_right this
  have q2 : enc c' = bs b q.toNat (q + i).toNat := by
    have := hm.enc; rw [← hc', enc_append, hm', ← sb'] at this; exact List.append_cancel_right this
  have : c = c' := enc_inj (by rw [q1, q2, same])
  subst this
  have spl : Span a (p + i) pe l' := ⟨by omega, ha, hl'⟩
  have spm : Span b (q + i) qe m' := ⟨by omega, hb, hm'⟩
  refine ⟨c, l', m', hc.symm, hc'.symm, spl, spm, ?_⟩
  rintro x y s t rfl rfl rfl
  -- um caractere `x` em comum faria o começo comum ir até o fim dele
  have w0 : 0 < (String.utf8EncodeChar x).length := List.length_pos_iff.mpr String.utf8EncodeChar_ne_nil
  have la := congrArg List.length spl.enc
  have lb := congrArg List.length spm.enc
  rw [length_bs ha, enc_cons, List.length_append] at la
  rw [length_bs hb, enc_cons, List.length_append] at lb
  have hj : (USize.ofNat (i.toNat + (String.utf8EncodeChar x).length)).toNat = i.toNat + (String.utf8EncodeChar x).length := toNat_ofNat_lt (by omega)
  generalize hjj : USize.ofNat (i.toNat + (String.utf8EncodeChar x).length) = j at hj
  have epj : (p + j).toNat = (p + i).toNat + (String.utf8EncodeChar x).length := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
  have eqj : (q + j).toNat = (q + i).toNat + (String.utf8EncodeChar x).length := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
  have spa : Span a (p + j) pe s := ⟨by omega, ha, by
    have := congrArg (List.drop (String.utf8EncodeChar x).length) spl.enc
    rwa [enc_cons, List.drop_left, bs_drop, ← epj] at this⟩
  have spb : Span b (q + j) qe t := ⟨by omega, hb, by
    have := congrArg (List.drop (String.utf8EncodeChar x).length) spm.enc
    rwa [enc_cons, List.drop_left, bs_drop, ← eqj] at this⟩
  have get : ∀ (d : ByteArray) (r e : Nat) (l : List Char) (k : Nat), enc (x :: l) = bs d r e → k < (String.utf8EncodeChar x).length → r + k < e →
      d[r + k]? = (String.utf8EncodeChar x)[k]? := by
    intro d r e l k h hk hr
    have := congrArg (·[k]?) h
    simp only [enc_cons, List.getElem?_append_left hk, bs, List.getElem?_drop, List.getElem?_take, hr, ite_true] at this
    rw [this]; simp [data_getElem?]
  refine i6 j (by omega) (by omega) (by omega) (fun k h1 h2 => ?_) ⟨edge_of_span spa ea, edge_of_span spb eb⟩
  have g1 := get a (p + i).toNat pe.toNat s (k - i.toNat) spl.enc (by omega) (by omega)
  have g2 := get b (q + i).toNat qe.toNat t (k - i.toNat) spm.enc (by omega) (by omega)
  rw [show (p + i).toNat + (k - i.toNat) = p.toNat + k by omega] at g1
  rw [show (q + i).toNat + (k - i.toNat) = q.toNat + k by omega] at g2
  rw [g1, g2]

/-! ## Os códigos dos caracteres -/

/-- Escreve em `o`, a partir da posição `i`, os códigos dos caracteres de `d[p, e)`. O que não couber é ignorado. -/
def codesGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p i : USize) (o : ByteArray) : ByteArray :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then codesGo d e he (p + 1) (i + 1) (W32.write o i.toNat z.toUInt32)
    else if Utf8.first z then
      let q := p.toNat
      codesGo d e he (p + 1) (i + 1) (W32.write o i.toNat (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))).val)
    else codesGo d e he (p + 1) i o
  else o
termination_by e.toNat - p.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ p e h]; omega)

theorem codesGo_size (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p i : USize) (o : ByteArray) : (codesGo d e he p i o).size = o.size := by
  induction p, i, o using codesGo.induct (d := d) (e := e) (he := he) with
  | case1 p i o h z hz ih => unfold codesGo; rw [dite_eq_left h]; simp only; rw [ite_eq_left hz, ih, W32.size_write]
  | case2 p i o h z hz hf q ih => unfold codesGo; rw [dite_eq_left h]; simp only; rw [ite_eq_right hz, ite_eq_left hf, ih, W32.size_write]
  | case3 p i o h z hz hf ih => unfold codesGo; rw [dite_eq_left h]; simp only; rw [ite_eq_right hz, ite_eq_right hf, ih]
  | case4 p i o h => unfold codesGo; rw [dite_eq_right h]

/-- Os bytes `d[p, e)` são os do fim de um caractere seguidos dos caracteres `l`. -/
theorem codesGo_ok (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (N : Nat) (p i : USize) (o : ByteArray) (u : List UInt8) (l : List Char)
    (hu : ∀ y ∈ u, Utf8.first y = false) (hb : bs d p.toNat e.toNat = u ++ enc l) (ho : o.size = N * 4) (ho' : o.size < USize.size) (hN : i.toNat + l.length ≤ N) (t : Nat) (ht : t < i.toNat + l.length) :
    W32.read (codesGo d e he p i o) t = if t < i.toNat then W32.read o t else (l[t - i.toNat]?.map (·.val)).getD 0 := by
  -- um caractere `c`, que começa em `p`, vai para a posição `i`
  have put : ∀ (i : USize) (o r : ByteArray) (c : Char) (l : List Char) (t : Nat), o.size = N * 4 → o.size < USize.size → (i + 1).toNat = i.toNat + 1 →
      i.toNat + (c :: l).length ≤ N → t < i.toNat + (c :: l).length →
      W32.read r t = (if t < (i + 1).toNat then W32.read (W32.write o i.toNat c.val) t else (l[t - (i + 1).toNat]?.map (·.val)).getD 0) →
      W32.read r t = if t < i.toNat then W32.read o t else ((c :: l)[t - i.toNat]?.map (·.val)).getD 0 := by
    intro i o r c l t ho ho' hi hN ht e
    rw [e, hi]
    simp only [List.length_cons] at hN ht
    by_cases h1 : t < i.toNat
    · rw [ite_eq_left h1, ite_eq_left (by omega), W32.read_write_ne _ _ _ _ (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : t = i.toNat
      · subst h2
        rw [ite_eq_left (by omega), W32.read_write_self _ _ _ (by omega) ho']; simp
      · rw [ite_eq_right (by omega), show t - i.toNat = (t - (i.toNat + 1)) + 1 by omega]; simp
  have hlen : N * 4 < USize.size → ∀ i : USize, i.toNat + 1 ≤ N → (i + 1).toNat = i.toNat + 1 := by
    intro h i hi
    rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp
  induction p, i, o using codesGo.induct (d := d) (e := e) (he := he) generalizing u l t with
  | case1 p i o h z hz ih =>
    have hp := USize.lt_iff_toNat_lt.mp h
    have hb' := bs_cons hp he
    rw [hb'] at hb
    have hu0 : u = [] := by
      cases u with
      | nil => rfl
      | cons y u =>
        have e := (List.cons.inj hb).1
        have := hu y (List.mem_cons_self ..)
        rw [← e] at this
        exact absurd (first_of_lt hz) (by rw [show z = d[p.toNat]'_ from rfl, this]; simp)
    subst hu0
    cases l with
    | nil => cases hb
    | cons c l =>
      obtain ⟨z', r, hc, _, _⟩ := char_bytes c
      rw [List.nil_append, enc_cons, hc] at hb
      obtain ⟨e1, e2⟩ := List.cons.inj hb
      have e1 : z = z' := e1
      subst e1
      obtain ⟨rfl, k, rfl⟩ := enc_ascii c z r hc hz
      have hi := hlen (by omega) i (by simp only [List.length_cons] at hN; omega)
      unfold codesGo
      rw [dite_eq_left h]; simp only; rw [ite_eq_left hz]
      have ev : z.toUInt32 = (Char.ofNat k.val).val := by
        have key : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] ∧ (UInt8.ofNat k.val).toUInt32 = (Char.ofNat k.val).val := by
          decide +kernel
        rw [(key k).1] at hc
        rw [← (List.cons.inj hc).1]; exact (key k).2
      rw [ev] at ih ⊢
      refine put i o _ _ l t ho ho' hi hN ht (ih [] l (by simp) (by rw [usize_toNat_succ p e h]; exact e2) (by rw [W32.size_write]; exact ho)
        (by rw [W32.size_write]; exact ho') (by simp only [List.length_cons] at hN; omega) t (by simp only [List.length_cons] at ht; omega))
  | case2 p i o h z hz hf q ih =>
    have hp := USize.lt_iff_toNat_lt.mp h
    have hb' := bs_cons hp he
    rw [hb'] at hb
    have hu0 : u = [] := by
      cases u with
      | nil => rfl
      | cons y u =>
        have e := (List.cons.inj hb).1
        have := hu y (List.mem_cons_self ..)
        rw [← e] at this
        exact absurd hf (by rw [show z = d[p.toNat]'_ from rfl, this]; simp)
    subst hu0
    cases l with
    | nil => cases hb
    | cons c l =>
      obtain ⟨z', r, hc, _, hr⟩ := char_bytes c
      rw [List.nil_append, enc_cons, hc] at hb
      obtain ⟨e1, e2⟩ := List.cons.inj hb
      have e1 : z = z' := e1
      subst e1
      have hi := hlen (by omega) i (by simp only [List.length_cons] at hN; omega)
      have hs := usize_toNat_succ p e h
      have ec : decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3)) = c := by
        have := decChar_enc c z r (enc l) hc hz
        rw [show r ++ enc l = bs d (p.toNat + 1) e.toNat from e2.symm] at this
        show decChar z (byteOr0 d e he (p.toNat + 1 + 0)) (byteOr0 d e he (p.toNat + 1 + 1)) (byteOr0 d e he (p.toNat + 1 + 2)) = c
        rw [byteOr0_eq, byteOr0_eq, byteOr0_eq]
        exact this
      unfold codesGo
      rw [dite_eq_left h]; simp only; rw [ite_eq_right hz, ite_eq_left hf]
      rw [ec] at ih
      rw [show decChar (d.uget p _) (byteOr0 d e he (p.toNat + 1)) (byteOr0 d e he (p.toNat + 2)) (byteOr0 d e he (p.toNat + 3)) = c from ec]
      refine put i o _ _ l t ho ho' hi hN ht (ih r l hr (by rw [hs]; exact e2) (by rw [W32.size_write]; exact ho)
        (by rw [W32.size_write]; exact ho') (by simp only [List.length_cons] at hN; omega) t (by simp only [List.length_cons] at ht; omega))
  | case3 p i o h z hz hf ih =>
    have hp := USize.lt_iff_toNat_lt.mp h
    have hs := usize_toNat_succ p e h
    rw [bs_cons hp he] at hb
    unfold codesGo
    rw [dite_eq_left h]; simp only; rw [ite_eq_right hz, ite_eq_right hf]
    cases u with
    | nil =>
      cases l with
      | nil => cases hb
      | cons c l => exact absurd (enc_head (c :: l) [] (by simp) _ _ (by rw [List.append_nil]; exact hb.symm)) hf
    | cons y u =>
      exact ih u l (fun y hy => hu y (List.mem_cons_of_mem _ hy)) (by rw [hs]; exact (List.cons.inj hb).2) ho ho' hN t ht
  | case4 p i o h =>
    have hp := mt USize.lt_iff_toNat_lt.mpr h
    rw [bs_nil (by omega)] at hb
    obtain ⟨_, e2⟩ := List.append_eq_nil_iff.mp hb.symm
    have : l = [] := enc_inj e2
    subst this
    unfold codesGo
    rw [dite_eq_right h, ite_eq_left (by simpa using ht)]

/-- Os códigos dos `n` caracteres de `d[p, e)`. -/
@[inline] def codesU (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) (n : USize) : ByteArray :=
  codesGo d e he p 0 (ByteArray.replicate (n.toNat * 4) 0)

theorem size_codesU (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) (n : USize) : (codesU d p e he n).size = n.toNat * 4 := by
  rw [codesU, codesGo_size, Buf.size_replicate]

theorem Span.codes {p e : USize} {l : List Char} (h : Span d p e l) (n : USize) (hn : n.toNat = l.length) (hs : n.toNat * 4 < USize.size)
    (t : Nat) (ht : t < l.length) : W32.read (codesU d p e h.size n) t = l[t].val := by
  have e0 : (0 : USize).toNat = 0 := by simp
  have := codesGo_ok d e h.size n.toNat p 0 (ByteArray.replicate (n.toNat * 4) 0) [] l (by simp) h.enc.symm (Buf.size_replicate _ _)
    (by rw [Buf.size_replicate]; exact hs) (by omega) t (by omega)
  rw [codesU, this, e0, ite_eq_right (by omega)]
  simp [ht]

/-- Se há um byte por caractere, os bytes são os códigos. -/
theorem codes_ascii : (l : List Char) → (enc l).length = l.length → (enc l).map UInt8.toUInt32 = l.map (·.val)
  | [], _ => rfl
  | c :: l, h => by
    have ge : ∀ l : List Char, l.length ≤ (enc l).length := fun l => by rw [length_eq]; exact List.countP_le_length
    obtain ⟨z, t, hc, hz, ht⟩ := char_bytes c
    have g := ge l
    rw [enc_cons, hc] at h ⊢
    simp only [List.length_append, List.length_cons] at h
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have ih := codes_ascii l (by simp only [List.length_nil] at h; omega)
    have hz' : z < 0x80 := by
      have := congrArg List.length hc
      rw [String.length_utf8EncodeChar] at this
      unfold Char.utf8Size at this
      have hv : c.val.toNat ≤ 127 := by
        simp only [List.length_cons, List.length_nil] at this
        split at this
        · rename_i k; exact UInt32.le_iff_toNat_le.mp k
        · split at this
          · omega
          · split at this <;> omega
      unfold String.utf8EncodeChar at hc
      simp only at hc
      rw [ite_eq_left (by omega)] at hc
      rw [← (List.cons.inj hc).1, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega)]
      show _ < 128; omega
    obtain ⟨_, k, rfl⟩ := enc_ascii c z [] hc hz'
    have key : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] ∧ (UInt8.ofNat k.val).toUInt32 = (Char.ofNat k.val).val := by
      decide +kernel
    rw [(key k).1] at hc
    simp only [List.cons_append, List.nil_append, List.map_cons, ih]
    rw [← (List.cons.inj hc).1, (key k).2]

/-- Um número natural em `Float`, pelo caminho rápido se ele cabe em 64 bits. -/
def toF (n : Nat) : Float := if n < 2 ^ 64 then (UInt64.ofNat n).toFloat else n.toFloat

theorem toF_eq {n : Nat} (h : n < 2 ^ 64) : toF n = (UInt64.ofNat n).toFloat := ite_eq_left h

end Tabulean.Text
