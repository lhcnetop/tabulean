import Tabulean.Text.LevLoop
import Tabulean.Text.Wave
import Tabulean.Text.Span

/-! # `Text.levenshtein` e `Text.levenshteinAtMost`

A distância de Levenshtein entre dois textos, em caracteres Unicode, e o teste de que ela não passa de `k`.

* `levenshtein_spec`: `levenshtein a b` é a definição `lev a.toList b.toList`.
* `levenshteinAtMost_spec`: `levenshteinAtMost k a b` é `lev a.toList b.toList ≤ k`.

As duas tiram primeiro o começo comum. A distância completa é calculada com 64 linhas da tabela por palavra (`gridU`). O teste para
antes: se os comprimentos diferem em mais de `k`; para `k ≤ 3`, só experimenta as edições que cabem em `k`, na faixa de `k` diagonais
em volta da principal (`nearU`); para `k` maior, em textos longos, guarda até onde se chega em cada diagonal com cada número de edições
(`waveU`), e nos outros deixa a tabela assim que a distância não pode mais voltar a `k`. -/

namespace Tabulean.Text
open Utf8

/-! ## Da tabela para os textos -/

theorem levGrid_congr {M N : Nat → Nat → Bool} {m n : Nat} (h : ∀ i j, i < m → j < n → M i j = N i j) :
    (i j : Nat) → i ≤ m → j ≤ n → levGrid M i j = levGrid N i j
  | 0, j, _, _ => by simp
  | i + 1, 0, _, _ => by simp
  | i + 1, j + 1, hi, hj => by
    rw [levGrid_succ, levGrid_succ, h i j (by omega) (by omega), levGrid_congr h i j (by omega) (by omega), levGrid_congr h i (j + 1) (by omega) hj,
      levGrid_congr h (i + 1) j hi (by omega)]
termination_by i j => i + j

/-- O caractere `i` de `l`, contado do fim. -/
def fromEnd (l : List Char) (i : Nat) : UInt32 := (l.reverse[i]?.map (·.val)).getD 0

theorem levGrid_fromEnd (l m : List Char) : levGrid (pairs l.length (fromEnd l) (fromEnd m)) l.length m.length = lev l m := by
  have h := levGrid_eq l.reverse m.reverse
  rw [List.length_reverse, List.length_reverse, List.reverse_reverse, List.reverse_reverse] at h
  rw [← h]
  refine levGrid_congr (m := l.length) (n := m.length) (fun i j hi hj => ?_) _ _ (Nat.le_refl _) (Nat.le_refl _)
  unfold pairs sameAt fromEnd
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hj)]
  generalize l.reverse[i]'(by simpa using hi) = u
  generalize m.reverse[j]'(by simpa using hj) = v
  by_cases e : u = v
  · simp [hi, e]
  · have h1 : (u.val == v.val) = false := beq_eq_false_iff_ne.mpr fun k => e (Char.ext k)
    have h2 : (u == v) = false := beq_eq_false_iff_ne.mpr e
    simp [hi, h1, h2]

/-- O byte `i` de `d[…, e)`, contado do fim. -/
@[inline] def byteAtEnd (d : ByteArray) (e n : USize) (hn : n.toNat ≤ e.toNat) (he : e.toNat ≤ d.size) (i : USize) (h : i < n) : UInt32 :=
  (d.uget (e - 1 - i) (by
    have h := USize.lt_iff_toNat_lt.mp h
    have e1 : (1 : USize).toNat = 1 := by simp
    have k := USize.toNat_sub_of_le e 1 (USize.le_iff_toNat_le.mpr (by omega))
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega)).toUInt32

theorem byteAtEnd_ok {d : ByteArray} {p e n : USize} {l : List Char} (h : Span d p e l) (hn : n.toNat = l.length) (hl : (enc l).length = l.length)
    (hn' : n.toNat ≤ e.toNat) (i : USize) (hi : i < n) : byteAtEnd d e n hn' h.size i hi = fromEnd l i.toNat := by
  have hi' := USize.lt_iff_toNat_lt.mp hi
  have e1 : (1 : USize).toNat = 1 := by simp
  have k := USize.toNat_sub_of_le e 1 (USize.le_iff_toNat_le.mpr (by omega))
  have k2 := USize.toNat_sub_of_le (e - 1) i (USize.le_iff_toNat_le.mpr (by omega))
  have hs := h.size
  have hb := length_bs (p := p.toNat) hs
  have hc := codes_ascii l hl
  unfold fromEnd byteAtEnd
  rw [List.getElem?_reverse (by omega), ← List.getElem?_map, ← hc, h.enc, List.getElem?_map]
  rw [← h.enc, hl] at hb
  have hle := h.le
  have : (bs d p.toNat e.toNat)[l.length - 1 - i.toNat]? = some (d[(e - 1 - i).toNat]'(by omega)) := by
    unfold bs
    rw [List.getElem?_drop, List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [Array.getElem_toList, Option.some.injEq]
    have : p.toNat + (l.length - 1 - i.toNat) = (e - 1 - i).toNat := by omega
    simp only [this]; rfl
  rw [this]; rfl

/-- O código `i` de `o`, contado do fim. -/
@[inline] def codeAtEnd (o : ByteArray) (n : USize) (ho : o.size = n.toNat * 4) (hs : n.toNat * 4 < USize.size) (i : USize) (h : i < n) : UInt32 :=
  W32.uread o (n - 1 - i) (by
    have h := USize.lt_iff_toNat_lt.mp h
    have e1 : (1 : USize).toNat = 1 := by simp
    have k := USize.toNat_sub_of_le n 1 (USize.le_iff_toNat_le.mpr (by omega))
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega)

theorem codeAtEnd_ok {d : ByteArray} {p e n : USize} {l : List Char} (h : Span d p e l) (hn : n.toNat = l.length) (hs : n.toNat * 4 < USize.size)
    (i : USize) (hi : i < n) : codeAtEnd (codesU d p e h.size n) n (size_codesU ..) hs i hi = fromEnd l i.toNat := by
  have hi' := USize.lt_iff_toNat_lt.mp hi
  have e1 : (1 : USize).toNat = 1 := by simp
  have k := USize.toNat_sub_of_le n 1 (USize.le_iff_toNat_le.mpr (by omega))
  have k2 := USize.toNat_sub_of_le (n - 1) i (USize.le_iff_toNat_le.mpr (by omega))
  unfold fromEnd codeAtEnd
  rw [W32.uread_eq, h.codes n hn hs _ (by omega), List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2; omega

/-- A distância entre `a[p, pe)`, com `m` caracteres, e `b[q, qe)`, com `n`, até o limite `k`. O primeiro é o menor. O resultado
fica no rascunho. -/
def tableU (a b : ByteArray) (p pe q qe m n : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (k : UInt64)
    (hm : m.toNat ≤ pe.toNat ∧ m.toNat * 4 < USize.size) (hn : n.toNat ≤ qe.toNat ∧ n.toNat * 4 < USize.size) (t : Tab) : Tab :=
  if pe - p = m && qe - q = n then
    gridU m n (byteAtEnd a pe m hm.1 ha) (byteAtEnd b qe n hn.1 hb) k t
  else
    let ca := codesU a p pe ha m
    let cb := codesU b q qe hb n
    gridU m n (codeAtEnd ca m (size_codesU ..) hm.2) (codeAtEnd cb n (size_codesU ..) hn.2) k t

theorem tableU_ok {a b : ByteArray} {p pe q qe m n : USize} {l r : List Char} (hl : Span a p pe l) (hr : Span b q qe r) {k : UInt64}
    (hm : m.toNat = l.length) (hn : n.toNat = r.length) (h0 : 0 < l.length) (hk : k.toNat < 2 ^ 62) (sm : l.length < 2 ^ 62) (sn : r.length < 2 ^ 62)
    {hm' hn'} (t : Tab) : UpTo k.toNat (lev l r) (tableU a b p pe q qe m n hl.size hr.size k hm' hn' t).res.toNat := by
  have key : ∀ (x : (i : USize) → i < m → UInt32) (y : (j : USize) → j < n → UInt32), (∀ i h, x i h = fromEnd l i.toNat) →
      (∀ j h, y j h = fromEnd r j.toNat) → UpTo k.toNat (lev l r) (gridU m n x y k t).res.toNat := by
    intro x y hx hy
    have := gridU_ok m n x y k (fromEnd l) (fromEnd r) hx hy (by omega) (by omega) (by omega) hk t
    rwa [hm, hn, levGrid_fromEnd] at this
  have len : ∀ {d : ByteArray} {p e n : USize} {l : List Char}, Span d p e l → n.toNat = l.length → e - p = n → (enc l).length = l.length := by
    intro d p e n l h hn he
    have := USize.toNat_sub_of_le e p (USize.le_iff_toNat_le.mpr h.le)
    rw [h.enc, length_bs h.size, ← hn, ← he, this]
  unfold tableU
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact key _ _ (fun i hi => byteAtEnd_ok hl hm (len hl hm e.1) hm'.1 i hi) (fun j hj => byteAtEnd_ok hr hn (len hr hn e.2) hn'.1 j hj)
  · exact key _ _ (fun i hi => codeAtEnd_ok hl hm hm'.2 i hi) (fun j hj => codeAtEnd_ok hr hn hn'.2 j hj)

/-! ## A distância -/

/-- O número de caracteres de `d[p, e)`; `asc` diz que o buffer é todo ASCII. Num buffer que não é, quase todas as linhas ainda são, e isso
se decide 8 bytes por vez. -/
@[inline] def lenU (d : ByteArray) (asc : Bool) (p e : USize) (he : e.toNat ≤ d.size) : USize :=
  if asc || asciiGo d p e he (e - p).toNat then e - p else (countU d p e he 0).toUSize

theorem lenU_ok {d : ByteArray} {asc : Bool} (ha : asc = true → asciiAll d = true) {p e : USize} {l : List Char} (h : Span d p e l)
    (hs : d.size < 2 ^ 32) : (lenU d asc p e h.size).toNat = l.length := by
  have hb := length_bs (p := p.toNat) h.size
  have hle := h.le
  have hz := h.size
  have all : (asc || asciiGo d p e h.size (e - p).toNat) = true → ∀ x ∈ bs d p.toNat e.toNat, Utf8.first x = true := by
    intro k x hx
    rcases Bool.or_eq_true_iff.mp k with k | k
    · exact first_bs (ha k) hx
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < e.toNat - p.toNat := by omega
      have := asciiGo_spec d p e h.size _ k (p.toNat + i) (by omega) (by omega)
      have e1 : (bs d p.toNat e.toNat)[i] = d[p.toNat + i]'(by omega) := by simp [bs]; rfl
      rw [e1]; exact first_of_lt this
  unfold lenU
  split
  · rename_i k
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h.le), length_eq, h.enc, List.countP_eq_length.mpr fun x hx => all k x hx, hb]
  · have hc := List.countP_le_length (p := Utf8.first) (l := bs d p.toNat e.toNat)
    rw [countU_eq, UInt64.zero_add, UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega), length_eq, h.enc]
    exact Nat.mod_eq_of_lt (small _ (by omega))

theorem Span.length_le {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) : l.length ≤ e.toNat - p.toNat := by
  rw [length_eq, h.enc, ← length_bs (p := p.toNat) h.size]; exact List.countP_le_length

/-- As condições sobre os bytes de uma linha: posições em ordem e entre caracteres, e um buffer que cabe em 32 bits. -/
structure RowAt (d : ByteArray) (asc : Bool) (p e : USize) : Prop where
  le : p.toNat ≤ e.toNat
  size : e.toNat ≤ d.size
  edge : Utf8.edge d e.toNat = true
  small : d.size < 2 ^ 30
  ascii : asc = true → asciiAll d = true

/-- `lev`, sem o começo comum: o menor vai nas linhas da tabela. -/
@[inline] def orderU (a b : ByteArray) (p pe q qe m n : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (k : UInt64)
    (hm : m.toNat ≤ pe.toNat ∧ m.toNat * 4 < USize.size) (hn : n.toNat ≤ qe.toNat ∧ n.toNat * 4 < USize.size) (t : Tab) : Tab :=
  if m = 0 then t.put n.toUInt64 else if n = 0 then t.put m.toUInt64
  else if m ≤ n then tableU a b p pe q qe m n ha hb k hm hn t else tableU b a q qe p pe n m hb ha k hn hm t

theorem orderU_ok {a b : ByteArray} {p pe q qe m n : USize} {l r : List Char} (hl : Span a p pe l) (hr : Span b q qe r) {k : UInt64}
    (hm : m.toNat = l.length) (hn : n.toNat = r.length) (hk : k.toNat < 2 ^ 62) (sm : l.length < 2 ^ 62) (sn : r.length < 2 ^ 62)
    {hm' hn'} (t : Tab) : UpTo k.toNat (lev l r) (orderU a b p pe q qe m n hl.size hr.size k hm' hn' t).res.toNat := by
  have z : ∀ {m : USize} {l : List Char}, m.toNat = l.length → m = 0 → l = [] := fun h e => List.eq_nil_of_length_eq_zero (by rw [← h, e]; simp)
  have nz : ∀ {m : USize} {l : List Char}, m.toNat = l.length → ¬ m = 0 → 0 < l.length := fun h e =>
    Nat.pos_of_ne_zero fun k => e (USize.toNat_inj.mp (by rw [h, k]; simp))
  unfold orderU
  split
  · rename_i e; rw [z hm e, lev_nil_left, Tab.res_put, USize.toNat_toUInt64, hn]; exact ⟨fun _ => rfl, id⟩
  · split
    · rename_i e; rw [z hn e, lev_nil_right, Tab.res_put, USize.toNat_toUInt64, hm]; exact ⟨fun _ => rfl, id⟩
    · rename_i e1 e2
      split
      · exact tableU_ok hl hr hm hn (nz hm e1) hk sm sn t
      · rw [lev_comm]; exact tableU_ok hr hl hn hm (nz hn e2) hk sn sm t

theorem lenFits {d : ByteArray} {asc : Bool} {p e : USize} {l : List Char} (h : RowAt d asc p e) (s : Span d p e l) :
    (lenU d asc p e s.size).toNat ≤ e.toNat ∧ (lenU d asc p e s.size).toNat * 4 < USize.size := by
  have h1 := lenU_ok h.ascii s (by have := h.small; omega)
  have h2 := s.length_le
  have h3 := h.small; have h4 := s.size
  rw [h1]; exact ⟨by omega, Text.small _ (by omega)⟩

/-- O que `distU` precisa saber de `p + i` depois de tirar o começo comum; testado, o que é mais barato do que levar a prova. -/
@[inline] def fits (e n : USize) : Bool := n ≤ e && n < 1073741824

theorem fits_ok {e n : USize} (h : fits e n = true) : n.toNat ≤ e.toNat ∧ n.toNat * 4 < USize.size := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.lt_iff_toNat_lt.mp h.2
  rw [show (1073741824 : USize).toNat = 1073741824 from toNat_ofNat_lt (small _ (by decide))] at h2
  exact ⟨h1, small _ (by omega)⟩

theorem fits_of {d : ByteArray} {asc : Bool} {p e : USize} {l : List Char} (hs : d.size < 2 ^ 30) (ha : asc = true → asciiAll d = true) (s : Span d p e l) :
    fits e (lenU d asc p e s.size) = true := by
  have h1 := lenU_ok ha s (by omega)
  have h2 := s.length_le
  have h4 := s.size
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
  rw [USize.le_iff_toNat_le, USize.lt_iff_toNat_lt, h1, show (1073741824 : USize).toNat = 1073741824 from toNat_ofNat_lt (small _ (by decide))]
  omega

theorem size_lt {d : ByteArray} (h : d.size < 2 ^ 30) : d.size < USize.size := small _ (by omega)

/-- A distância entre `a[p, pe)` e `b[q, qe)`, guardada no rascunho. -/
@[inline] def distU (a b : ByteArray) (asc : Bool) (p pe q qe : USize) (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) (t : Tab) : Tab :=
  let i := stripU a b p pe q qe ha.le hb.le ha.size hb.size (size_lt ha.small) (size_lt hb.small)
  let m := lenU a asc (p + i) pe ha.size
  let n := lenU b asc (q + i) qe hb.size
  if h : fits pe m = true ∧ fits qe n = true then
    orderU a b (p + i) pe (q + i) qe m n ha.size hb.size 2147483648 (fits_ok h.1) (fits_ok h.2) t
  else t.put 0

theorem distU_ok {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe)
    (hl : Span a p pe l) (hr : Span b q qe r) (t : Tab) : (distU a b asc p pe q qe ha hb t).res.toNat = lev l r := by
  obtain ⟨c, l', r', rfl, rfl, sl, sr, hne⟩ := strip_span hl hr ha.edge hb.edge (size_lt ha.small) (size_lt hb.small)
  have s1 := ha.small; have s2 := hb.small
  have l1 := sl.length_le; have l2 := sr.length_le
  have z1 := sl.size; have z2 := sr.size
  unfold distU
  simp only
  rw [dite_eq_left ⟨fits_of s1 ha.ascii sl, fits_of s2 hb.ascii sr⟩, lev_append_left]
  refine (orderU_ok sl sr (lenU_ok ha.ascii sl (by omega)) (lenU_ok hb.ascii sr (by omega)) (by decide) (by omega) (by omega) t).1 ?_
  have := lev_upper l' r'
  show _ ≤ 2147483648; omega

/-! ## Até `k` -/

/-- `lev ≤ k` por tentativa, para `k` pequeno: pula o começo comum e experimenta as três edições. `d` é a diferença entre os
comprimentos; uma tentativa em que ela passa do que resta de `k` nem começa. -/
def nearU (a b : ByteArray) (pe qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (sa : a.size < USize.size) (sb : b.size < USize.size) :
    Nat → (p q : USize) → Int → Bool
  | k, p, q, d =>
    if h : p ≤ pe ∧ q ≤ qe then
      let i := stripU a b p pe q qe (USize.le_iff_toNat_le.mp h.1) (USize.le_iff_toNat_le.mp h.2) ha hb sa sb
      let p := p + i
      let q := q + i
      if p = pe || q = qe then true
      else match k with
        | 0 => false
        | k + 1 =>
          let p' := nextU a p pe ha
          let q' := nextU b q qe hb
          (decide (d.natAbs ≤ k) && nearU a b pe qe ha hb sa sb k p' q' d) ||
          ((decide ((d - 1).natAbs ≤ k) && nearU a b pe qe ha hb sa sb k p' q (d - 1)) ||
            (decide ((d + 1).natAbs ≤ k) && nearU a b pe qe ha hb sa sb k p q' (d + 1)))
    else false

theorem nearU_ok {a b : ByteArray} {pe qe : USize} {ha hb sa sb} (ea : edge a pe.toNat = true) (eb : edge b qe.toNat = true) (k : Nat) :
    ∀ (p q : USize) (d : Int) (l r : List Char), Span a p pe l → Span b q qe r → d = (l.length : Int) - r.length → d.natAbs ≤ k →
      nearU a b pe qe ha hb sa sb k p q d = decide (lev l r ≤ k) := by
  induction k with
  | zero =>
    intro p q d l r hl hr hd hk
    obtain ⟨c, l', r', rfl, rfl, sl, sr, hne⟩ := strip_span hl hr ea eb sa sb
    simp only [List.length_append] at hd
    unfold nearU
    rw [dite_eq_left ⟨USize.le_iff_toNat_le.mpr hl.le, USize.le_iff_toNat_le.mpr hr.le⟩, lev_append_left]
    simp only [Bool.or_eq_true, decide_eq_true_eq, sl.nil_iff, sr.nil_iff]
    cases l' with
    | nil =>
      have u := lev_upper ([] : List Char) r'
      simp only [List.length_nil] at hd u
      rw [ite_eq_left (Or.inl rfl)]; exact (decide_eq_true (by omega)).symm
    | cons x s => cases r' with
      | nil =>
        have u := lev_upper (x :: s) ([] : List Char)
        simp only [List.length_nil] at hd u
        rw [ite_eq_left (Or.inr rfl)]; exact (decide_eq_true (by omega)).symm
      | cons y t =>
        have := lev_cons x y s t
        rw [ite_eq_right (hne x y s t rfl rfl)] at this
        simp; omega
  | succ k ih =>
    intro p q d l r hl hr hd hk
    obtain ⟨c, l', r', rfl, rfl, sl, sr, hne⟩ := strip_span hl hr ea eb sa sb
    simp only [List.length_append] at hd
    unfold nearU
    rw [dite_eq_left ⟨USize.le_iff_toNat_le.mpr hl.le, USize.le_iff_toNat_le.mpr hr.le⟩, lev_append_left]
    simp only [Bool.or_eq_true, decide_eq_true_eq, sl.nil_iff, sr.nil_iff]
    cases l' with
    | nil =>
      have u := lev_upper ([] : List Char) r'
      simp only [List.length_nil] at hd u
      rw [ite_eq_left (Or.inl rfl)]; exact (decide_eq_true (by omega)).symm
    | cons x s => cases r' with
      | nil =>
        have u := lev_upper (x :: s) ([] : List Char)
        simp only [List.length_nil] at hd u
        rw [ite_eq_left (Or.inr rfl)]; exact (decide_eq_true (by omega)).symm
      | cons y t =>
        have e := lev_cons x y s t
        rw [ite_eq_right (hne x y s t rfl rfl)] at e
        simp only [List.length_cons] at hd
        -- cada tentativa vale `lev ≤ k` do seu par
        have try_ : ∀ (p q : USize) (d : Int) (l r : List Char), Span a p pe l → Span b q qe r → d = (l.length : Int) - r.length →
            (decide (d.natAbs ≤ k) && nearU a b pe qe ha hb sa sb k p q d) = decide (lev l r ≤ k) := by
          intro p q d l r h1 h2 h3
          by_cases h4 : d.natAbs ≤ k
          · rw [ih p q d l r h1 h2 h3 h4]; simp [h4]
          · have := diff_le l r
            rw [← h3] at this
            simp [h4]; omega
        rw [ite_eq_right (by simp), try_ _ _ _ _ _ sl.next sr.next (by omega), try_ _ _ _ _ _ sl.next sr (by simp only [List.length_cons]; omega),
          try_ _ _ _ _ _ sl sr.next (by simp only [List.length_cons]; omega), e, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega

/-- A distância é no máximo `k`? Para `k ≤ 3`, que não usa a tabela. -/
@[inline] def closeU (k : Nat) (a b : ByteArray) (asc : Bool) (p pe q qe : USize) (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) : Bool :=
  let d : Int := ((lenU a asc p pe ha.size).toNat : Int) - (lenU b asc q qe hb.size).toNat
  if k < d.natAbs then false else nearU a b pe qe ha.size hb.size (size_lt ha.small) (size_lt hb.small) k p q d

theorem closeU_ok {k : Nat} {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe)
    (hl : Span a p pe l) (hr : Span b q qe r) : closeU k a b asc p pe q qe ha hb = decide (lev l r ≤ k) := by
  have s1 := ha.small; have s2 := hb.small
  have df := diff_le l r
  unfold closeU
  simp only
  rw [lenU_ok ha.ascii hl (by omega), lenU_ok hb.ascii hr (by omega)]
  split
  · simp; omega
  · exact nearU_ok ha.edge hb.edge k p q _ l r hl hr rfl (by omega)

/-- Guarda uma resposta. -/
@[inline] def Tab.say (t : Tab) (b : Bool) : Tab := t.put (if b then 1 else 0)
@[inline] def Tab.said (t : Tab) : Bool := t.res != 0

@[simp] theorem Tab.said_say (t : Tab) (b : Bool) : (t.say b).said = b := by
  unfold said say; rw [res_put]; cases b <;> rfl

/-- A busca por diagonais compensa? Ela custa cerca de `k²` passos, e a tabela, `n² / 64`. Medido: empatam com `k` perto de `n / 6`. -/
@[inline] def worth (k : Nat) (n : USize) : Bool := 64 < n && 8 * k ≤ n.toNat

/-- A distância é no máximo `k`? Para qualquer `k`, pelas diagonais ou com a tabela. A resposta fica no rascunho. -/
@[inline] def atMostU (k : Nat) (a b : ByteArray) (asc : Bool) (p pe q qe : USize) (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) (t : Tab) : Tab :=
  let m := lenU a asc p pe ha.size
  let n := lenU b asc q qe hb.size
  let d : Int := (m.toNat : Int) - n.toNat
  if k < d.natAbs then t.say false
  else if m.toNat ≤ k && n.toNat ≤ k then t.say true
  else
    let i := stripU a b p pe q qe ha.le hb.le ha.size hb.size (size_lt ha.small) (size_lt hb.small)
    if hk : k ≤ 120 ∧ worth k (minLen (p + i) pe (q + i) qe) = true then
      waveU k hk.1 a b (p + i) pe (q + i) qe ha.size hb.size (size_lt ha.small) (size_lt hb.small) m.toNat n.toNat t
    else
    let m := lenU a asc (p + i) pe ha.size
    let n := lenU b asc (q + i) qe hb.size
    if h : fits pe m = true ∧ fits qe n = true then
      let t := orderU a b (p + i) pe (q + i) qe m n ha.size hb.size (UInt64.ofNat (min k 2147483648)) (fits_ok h.1) (fits_ok h.2) t
      let d := t.res
      t.say (d ≤ UInt64.ofNat (min k 2147483648))
    else t.say false

theorem atMostU_ok {k : Nat} {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe)
    (hl : Span a p pe l) (hr : Span b q qe r) (t : Tab) : (atMostU k a b asc p pe q qe ha hb t).said = decide (lev l r ≤ k) := by
  have s1 := ha.small; have s2 := hb.small
  have e1 := lenU_ok ha.ascii hl (by omega)
  have e2 := lenU_ok hb.ascii hr (by omega)
  have df := diff_le l r
  unfold atMostU
  simp only
  rw [e1, e2]
  split
  · rw [Tab.said_say]; simp; omega
  · rename_i h1
    split
    · rename_i h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      have := lev_upper l r
      rw [Tab.said_say]; simp; omega
    · obtain ⟨c, l', r', rfl, rfl, sl, sr, hne⟩ := strip_span hl hr ha.edge hb.edge (size_lt ha.small) (size_lt hb.small)
      have l1 := sl.length_le; have l2 := sr.length_le
      have z1 := sl.size; have z2 := sr.size
      split
      · rename_i hw
        simp only [List.length_append] at h1 df ⊢
        have w := waveU_ok (k := k) (hk := hw.1) (t := t) sl sr s1 s2 (sa' := size_lt s1) (sb' := size_lt s2) ha.edge hb.edge hne
          (m := c.length + l'.length) (n := c.length + r'.length) (by omega) (by omega)
        rw [lev_append_left]
        unfold Tab.said
        rw [w]
        split <;> simp [*]
      rw [dite_eq_left ⟨fits_of s1 ha.ascii sl, fits_of s2 hb.ascii sr⟩, lev_append_left, Tab.said_say]
      have ek : (UInt64.ofNat (min k 2147483648)).toNat = min k 2147483648 := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
      have u := orderU_ok sl sr (k := UInt64.ofNat (min k 2147483648)) (lenU_ok ha.ascii sl (by omega)) (lenU_ok hb.ascii sr (by omega))
        (by omega) (by omega) (by omega) (hm' := fits_ok (fits_of s1 ha.ascii sl)) (hn' := fits_ok (fits_of s2 hb.ascii sr)) t
      rw [ek] at u
      have up := lev_upper l' r'
      rw [decide_eq_decide, UInt64.le_iff_toNat_le, ek]
      obtain ⟨u1, u2⟩ := u
      constructor
      · intro h; refine Classical.byContradiction fun h' => ?_
        have := u2 (by omega); omega
      · intro h; rw [u1 (by omega)]; omega

/-! ## Textos soltos -/

theorem rowAt_string (s : String) (h : s.toByteArray.size < 2 ^ 30) : RowAt s.toByteArray false 0 (USize.ofNat s.toByteArray.size) := by
  have e := toNat_ofNat_lt (n := s.toByteArray.size) (small _ (by omega))
  refine ⟨by simp, by omega, ?_, h, by simp⟩
  unfold edge; rw [dite_eq_right (by omega)]

theorem span_string (s : String) (h : s.toByteArray.size < 2 ^ 30) : Span s.toByteArray 0 (USize.ofNat s.toByteArray.size) s.toList := by
  have e := toNat_ofNat_lt (n := s.toByteArray.size) (small _ (by omega))
  refine ⟨by simp, by omega, ?_⟩
  rw [enc_toList, e]; simp [bs, List.take_of_length_le]

/-- **Distância de Levenshtein** entre dois textos, em caracteres Unicode: o menor número de inserções, remoções e trocas.

Com textos de 1 GiB ou mais, usa a própria definição, que nesse tamanho não termina em tempo útil. -/
def levenshtein (a b : String) : Nat :=
  if h : a.toByteArray.size < 2 ^ 30 ∧ b.toByteArray.size < 2 ^ 30 then
    (distU a.toByteArray b.toByteArray false 0 (USize.ofNat a.toByteArray.size) 0 (USize.ofNat b.toByteArray.size) (rowAt_string a h.1) (rowAt_string b h.2)
      ⟨tab0, tab0_clean⟩).res.toNat
  else lev a.toList b.toList

/-- **Especificação de `levenshtein`**: é a definição. -/
theorem levenshtein_spec (a b : String) : levenshtein a b = lev a.toList b.toList := by
  unfold levenshtein
  split
  · rename_i h; exact distU_ok _ _ (span_string a h.1) (span_string b h.2) _
  · rfl

/-- `levenshtein a b ≤ k`, sem calcular a distância toda. -/
def levenshteinAtMost (k : Nat) (a b : String) : Bool :=
  if h : a.toByteArray.size < 2 ^ 30 ∧ b.toByteArray.size < 2 ^ 30 then
    if k ≤ 3 then
      closeU k a.toByteArray b.toByteArray false 0 (USize.ofNat a.toByteArray.size) 0 (USize.ofNat b.toByteArray.size) (rowAt_string a h.1) (rowAt_string b h.2)
    else
      (atMostU k a.toByteArray b.toByteArray false 0 (USize.ofNat a.toByteArray.size) 0 (USize.ofNat b.toByteArray.size) (rowAt_string a h.1) (rowAt_string b h.2)
        ⟨tab0, tab0_clean⟩).said
  else decide (lev a.toList b.toList ≤ k)

/-- **Especificação de `levenshteinAtMost`**. -/
theorem levenshteinAtMost_spec (k : Nat) (a b : String) : levenshteinAtMost k a b = decide (lev a.toList b.toList ≤ k) := by
  unfold levenshteinAtMost
  split
  · rename_i h
    split
    · exact closeU_ok _ _ (span_string a h.1) (span_string b h.2)
    · exact atMostU_ok _ _ (span_string a h.1) (span_string b h.2) _
  · rfl

#guard levenshtein "kitten" "sitting" = 3
#guard levenshtein "SAO PAULO" "SAO PAOLO" = 1
#guard levenshtein "São Paulo" "Sao Paulo" = 1
#guard levenshtein "" "aaa" = 3
#guard levenshteinAtMost 2 "kitten" "sitting" = false
#guard levenshteinAtMost 3 "kitten" "sitting" = true

end Tabulean.Text
