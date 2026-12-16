import Tabulean.Text.Grams
import Tabulean.Text.Jaro

/-! # Jaro-Winkler num rascunho

Os códigos dos dois textos são postos no rascunho, e cada letra ganha a lista das posições em que aparece no segundo texto, em ordem
(`chain`). Para cada letra do primeiro, as posições antes da janela são puladas de vez, porque a janela só anda para a frente, e a
primeira que sobra é a que a definição procura (`pairs`). Cada posição sai da lista no máximo uma vez: o tempo é linear.

O rascunho, em palavras: cabeças das listas (0), códigos do primeiro texto, onde depois ficam os pares (4096), códigos do segundo
(8192), próximas posições, onde depois fica a marca de tomada (12288), e os contadores (16384). Vale para textos de até 4096 bytes com
códigos menores que 4096; os outros vão por `jaroWinklerA`. -/

namespace Tabulean.Text
open Utf8

/-! ## Acesso com base e posição -/

theorem toUSize_small {i : UInt64} (h : i.toNat < 24581) : i.toUSize.toNat = i.toNat := by
  rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (small _ (by omega))

@[inline] def Pad.get (t : Pad) (i : UInt64) (h : i.toNat < 24581) : UInt64 := t.rd i.toUSize (by rw [toUSize_small h]; exact h)
@[inline] def Pad.put (t : Pad) (i : UInt64) (h : i.toNat < 24581) (v : UInt64) : Pad := t.wr i.toUSize (by rw [toUSize_small h]; exact h) v
theorem Pad.get_eq (t : Pad) (i : UInt64) (h) : t.get i h = t.at i.toNat := by unfold get; rw [Pad.rd_eq, toUSize_small h]
theorem Pad.at_put (t : Pad) (i : UInt64) (h) (v : UInt64) (j : Nat) : (t.put i h v).at j = if i.toNat = j then v else t.at j := by
  unfold put; rw [Pad.at_wr, toUSize_small h]

theorem addN {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega

theorem off_lt {b i : UInt64} (h : b.toNat ≤ 12288 ∧ i.toNat < 4096) : (b + i).toNat < 24581 := by rw [addN (by omega)]; omega

@[inline] def Pad.getO (t : Pad) (b i : UInt64) (h : b.toNat ≤ 12288 ∧ i.toNat < 4096) : UInt64 := t.get (b + i) (off_lt h)
@[inline] def Pad.putO (t : Pad) (b i : UInt64) (h : b.toNat ≤ 12288 ∧ i.toNat < 4096) (v : UInt64) : Pad := t.put (b + i) (off_lt h) v
theorem Pad.getO_eq (t : Pad) (b i : UInt64) (h) : t.getO b i h = t.at (b.toNat + i.toNat) := by unfold getO; rw [Pad.get_eq, addN (by omega)]
theorem Pad.at_putO (t : Pad) (b i : UInt64) (h) (v : UInt64) (j : Nat) : (t.putO b i h v).at j = if b.toNat + i.toNat = j then v else t.at j := by
  unfold putO; rw [Pad.at_put, addN (by omega)]

theorem n0 : (0 : UInt64).toNat = 0 := rfl
theorem n1 : (1 : UInt64).toNat = 1 := rfl
theorem n4 : (4096 : UInt64).toNat = 4096 := rfl
theorem n8 : (8192 : UInt64).toNat = 8192 := rfl
theorem n12 : (12288 : UInt64).toNat = 12288 := rfl

theorem lt4 {x : UInt64} : x < 4096 ↔ x.toNat < 4096 := UInt64.lt_iff_toNat_lt

/-- As palavras a partir de `b` são `l`. -/
def Area (t : Pad) (b : Nat) (l : List UInt64) : Prop := ∀ j (h : j < l.length), t.at (b + j) = l[j]

theorem Area.congr {t t' : Pad} {b : Nat} {l : List UInt64} (h : Area t b l) (e : ∀ j, j < l.length → t'.at (b + j) = t.at (b + j)) : Area t' b l :=
  fun j hj => (e j hj).trans (h j hj)

/-! ## Os códigos -/

/-- Um código para cada byte que começa caractere. -/
def chL : List UInt8 → List UInt64
  | [] => []
  | z :: t =>
    if z < 0x80 then z.toUInt64 :: chL t
    else if first z then (decChar z (t.getD 0 0) (t.getD 1 0) (t.getD 2 0)).val.toUInt64 :: chL t
    else chL t

theorem chL_skip (t r : List UInt8) (h : ∀ y ∈ t, first y = false) : chL (t ++ r) = chL r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [List.cons_append, chL, ite_eq_right (fun k => by rw [first_of_lt k] at hy; cases hy), hy]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem chL_enc (l : List Char) : chL (enc l) = l.map fun c => c.val.toUInt64 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, e, hz, ht⟩ := char_bytes c
    rw [enc_cons, e, List.cons_append, chL]
    by_cases h : z < 0x80
    · obtain ⟨rfl, i, rfl⟩ := enc_ascii c z t e h
      have ez : z.toUInt64 = (Char.ofNat i.val).val.toUInt64 := by
        have : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] ∧ (UInt8.ofNat k.val).toUInt64 = (Char.ofNat k.val).val.toUInt64 := by
          decide +kernel
        rw [(this i).1] at e; cases e; exact (this i).2
      rw [ite_eq_left h, ez, List.nil_append, ih]; rfl
    · rw [ite_eq_right h, ite_eq_left hz, decChar_enc c z t _ e h, chL_skip t _ ht, ih]; rfl

theorem length_chL (u : List UInt8) : (chL u).length ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons z u ih => unfold chL; split <;> (try split) <;> simp only [List.length_cons] <;> omega

/-- `f` com o número de cada elemento, e `g` no fim. -/
def foldK {σ : Type} (f : σ → UInt64 → UInt64 → σ) (g : σ → UInt64 → σ) : List UInt64 → UInt64 → σ → σ
  | [], k, o => g o k
  | x :: l, k, o => foldK f g l (k + 1) (f o k x)

/-- Passa por `f` os códigos dos caracteres de `d[p, e)`, com o número de cada um, e no fim por `g` quantos foram. -/
@[specialize] def charFold {σ : Type} (f : σ → UInt64 → UInt64 → σ) (g : σ → UInt64 → σ) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (k : UInt64) (o : σ) : σ :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then charFold f g d e he (p + 1) (k + 1) (f o k z.toUInt64)
    else if first z then
      let q := p.toNat
      charFold f g d e he (p + 1) (k + 1) (f o k (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))).val.toUInt64)
    else charFold f g d e he (p + 1) k o
  else g o k
termination_by e.toNat - p.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ p e h]; omega)

theorem charFold_eq {σ : Type} (f : σ → UInt64 → UInt64 → σ) (g : σ → UInt64 → σ) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (k : UInt64) (o : σ) :
    charFold f g d e he p k o = foldK f g (chL (bs d p.toNat e.toNat)) k o := by
  have hb : ∀ p : USize, ∀ h : p < e, bs d p.toNat e.toNat = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he) :: bs d (p + 1).toNat e.toNat := by
    intro p h; rw [usize_toNat_succ p e h]; exact bs_cons (USize.lt_iff_toNat_lt.mp h) he
  have q : ∀ p : USize, ∀ h : p < e, ∀ k, byteOr0 d e he (p.toNat + (k + 1)) = (bs d (p + 1).toNat e.toNat).getD k 0 := by
    intro p h k
    rw [← byteOr0_eq d e he, usize_toNat_succ p e h]; congr 1; omega
  induction p, k, o using charFold.induct (f := f) (d := d) (e := e) (he := he) with
  | case1 p k o h z hz ih => rw [charFold, dite_eq_left h]; simp only; rw [ite_eq_left hz, ih, hb p h, chL, ite_eq_left hz]; rfl
  | case2 p k o h z hz hf r ih =>
    rw [charFold, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_left hf, ih, hb p h, chL, ite_eq_right hz, ite_eq_left hf, ← q p h 0, ← q p h 1, ← q p h 2]; rfl
  | case3 p k o h z hz hf ih => rw [charFold, dite_eq_left h]; simp only; rw [ite_eq_right hz, ite_eq_right hf, ih, hb p h, chL, ite_eq_right hz, ite_eq_right hf]
  | case4 p k o h => rw [charFold, dite_eq_right h, bs_nil (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]; rfl

/-- Guarda o código `x`, o de número `k`, na área `b`. A palavra 16384 deixa de ser 0 se ele não é menor que 4096. -/
@[inline] def putCode (b : UInt64) (hb : b.toNat ≤ 8192) (t : Pad) (k x : UInt64) : Pad :=
  if hk : k < 4096 then
    if x < 4096 then t.putO b k ⟨by omega, lt4.mp hk⟩ x else (t.put 16384 (by decide) 1).putO b k ⟨by omega, lt4.mp hk⟩ x
  else t

theorem load_ok {b s : UInt64} (hb : b.toNat ≤ 8192) (hs : 16384 < s.toNat ∧ s.toNat < 24581) (l done : List UInt64) (t : Pad) (h : Area t b.toNat done)
    (hl : done.length + l.length ≤ 4096) :
    let t' := foldK (putCode b hb) (fun t k => t.put s hs.2 k) l (UInt64.ofNat done.length) t
    Area t' b.toNat (done ++ l) ∧ t'.at s.toNat = UInt64.ofNat (done ++ l).length ∧ (t'.at 16384 = 0 → t.at 16384 = 0 ∧ ∀ x ∈ l, x.toNat < 4096) ∧
      ∀ i, i < b.toNat ∨ b.toNat + 4096 ≤ i → i ≠ 16384 → i ≠ s.toNat → t'.at i = t.at i := by
  induction l generalizing done t with
  | nil =>
    simp only [foldK, List.append_nil]
    refine ⟨h.congr fun j hj => ?_, ?_, fun k => ⟨?_, by simp⟩, fun i _ _ hi => ?_⟩
    · rw [Pad.at_put, ite_eq_right (by simp only [List.length_nil] at hl; omega)]
    · rw [Pad.at_put, ite_eq_left rfl]
    · rw [Pad.at_put, ite_eq_right (by omega)] at k; exact k
    · rw [Pad.at_put, ite_eq_right (Ne.symm hi)]
  | cons x l ih =>
    simp only [List.length_cons] at hl
    have hn : (UInt64.ofNat done.length).toNat = done.length := ofNat_toNat (by omega)
    have hk : UInt64.ofNat done.length < 4096 := lt4.mpr (by omega)
    have key : ∀ i, (putCode b hb t (UInt64.ofNat done.length) x).at i =
        if b.toNat + done.length = i then x else if 16384 = i ∧ ¬ x < 4096 then 1 else t.at i := by
      intro i
      unfold putCode
      rw [dite_eq_left hk]
      split
      · rename_i hx; rw [Pad.at_putO, hn]; simp [hx]
      · rename_i hx; rw [Pad.at_putO, Pad.at_put, hn]; simp [hx]
    have e1 : UInt64.ofNat done.length + 1 = UInt64.ofNat (done ++ [x]).length := by rw [List.length_append, UInt64.ofNat_add]; rfl
    simp only [foldK]
    rw [e1]
    obtain ⟨h1, h2, h3, h4⟩ := ih (done ++ [x]) (putCode b hb t (UInt64.ofNat done.length) x) (fun j hj => by
      rw [List.length_append, List.length_singleton] at hj
      rw [key]
      by_cases e : j = done.length
      · subst e; rw [ite_eq_left rfl]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), h j (by omega), List.getElem_append_left (by omega)]) (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.append_assoc, List.singleton_append] at h1 h2
    refine ⟨h1, h2, fun k => ?_, fun i i1 i2 i3 => ?_⟩
    · obtain ⟨a1, a2⟩ := h3 k
      rw [key, ite_eq_right (by omega)] at a1
      by_cases hx : x < 4096
      · rw [ite_eq_right (by simp [hx])] at a1
        refine ⟨a1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact lt4.mp hx
        · exact a2 y hy
      · rw [ite_eq_left ⟨rfl, hx⟩] at a1; cases a1
    · rw [h4 i i1 i2 i3, key, ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## As listas de posições -/

/-- A partir de `e`, a lista guardada no rascunho é `L`; a posição `j` é escrita `j + 1`, e 0 é o fim. -/
def Chain (t : Pad) (e : UInt64) : List Nat → Prop
  | [] => e = 0
  | j :: L => e.toNat = j + 1 ∧ j < 4096 ∧ Chain t (t.at (12288 + j)) L

theorem Chain.congr {t t' : Pad} {e : UInt64} {L : List Nat} (h : Chain t e L) (k : ∀ j ∈ L, t'.at (12288 + j) = t.at (12288 + j)) : Chain t' e L := by
  induction L generalizing e with
  | nil => exact h
  | cons j L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, ?_⟩
    rw [k j (List.mem_cons_self ..)]; exact ih h3 fun j hj => k j (List.mem_cons_of_mem _ hj)

theorem Chain.le {t : Pad} {e : UInt64} {L : List Nat} (h : Chain t e L) : e.toNat ≤ 4096 := by
  cases L with
  | nil => have h : e = 0 := h; subst h; exact Nat.zero_le _
  | cons j L => have := h.1; have := h.2.1; omega

/-- As posições de `c` em `b`, de `J` em diante. -/
def posL (b : List UInt64) (c : UInt64) (J : Nat) : List Nat := (List.range' J (b.length - J)).filter fun j => b[j]? == some c

theorem mem_posL {b : List UInt64} {c : UInt64} {J j : Nat} : j ∈ posL b c J ↔ J ≤ j ∧ b[j]? = some c := by
  unfold posL
  rw [List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
  · rintro ⟨h1, h2⟩
    have := (List.getElem?_eq_some_iff.mp h2).1
    exact ⟨⟨h1, by omega⟩, h2⟩

theorem posL_sorted (b : List UInt64) (c : UInt64) (J : Nat) : (posL b c J).Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_range' ..)

theorem posL_succ {b : List UInt64} {J : Nat} (h : J < b.length) (c : UInt64) : posL b c J = if b[J] = c then J :: posL b c (J + 1) else posL b c (J + 1) := by
  unfold posL
  rw [show b.length - J = (b.length - (J + 1)) + 1 by omega, List.range'_succ, List.filter_cons, List.getElem?_eq_getElem h]
  simp

/-- A marca de uma posição já tomada. -/
def taken : UInt64 := 0xFFFFFFFFFFFFFFFF

theorem ne_taken {e : UInt64} (h : e.toNat ≤ 4096) : e ≠ taken := by rintro rfl; revert h; decide

theorem pred_toNat {j : UInt64} (h : j ≠ 0) : (j - 1).toNat = j.toNat - 1 ∧ 0 < j.toNat := by
  have : j.toNat ≠ 0 := fun k => h (UInt64.toNat_inj.mp k)
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [n1]; omega))]; rfl

/-- Põe a posição `i` no começo da lista da letra `c`. -/
@[inline] def link (t : Pad) (i c : UInt64) (hi : i.toNat < 4096) (hc : c.toNat < 4096) (j : UInt64) : Pad :=
  let e := t.getO 0 c ⟨by decide, hc⟩
  (t.putO 12288 i ⟨by decide, hi⟩ e).putO 0 c ⟨by decide, hc⟩ j

theorem at_link (t : Pad) (i c : UInt64) (hi hc) (j : UInt64) (m : Nat) :
    (link t i c hi hc j).at m = if c.toNat = m then j else if 12288 + i.toNat = m then t.at c.toNat else t.at m := by
  unfold link; simp only [Pad.at_putO, Pad.getO_eq, n0, n12, Nat.zero_add]

theorem pred_lt {j : UInt64} (h : j ≠ 0) (hj : j.toNat ≤ 4096) : (j - 1).toNat < 4096 ∧ (j - 1).toNat < j.toNat := by
  have := pred_toNat h; omega

/-- Monta as listas das posições antes de `j`, da última para a primeira. -/
def chain (t : Pad) (j : UInt64) (hj : j.toNat ≤ 4096) : Pad :=
  if h : j = 0 then t
  else
    let c := t.getO 8192 (j - 1) ⟨by decide, (pred_lt h hj).1⟩
    if hc : c < 4096 then chain (link t (j - 1) c (pred_lt h hj).1 (lt4.mp hc) j) (j - 1) (Nat.le_of_lt (pred_lt h hj).1)
    else chain t (j - 1) (Nat.le_of_lt (pred_lt h hj).1)
termination_by j.toNat
decreasing_by all_goals exact (pred_lt h hj).2

/-- O que `chain` deixa pronto para as posições a partir de `J`. -/
structure Lists (t : Pad) (b : List UInt64) (J : Nat) : Prop where
  area : Area t 8192 b
  head : ∀ c : UInt64, c.toNat < 4096 → Chain t (t.at c.toNat) (posL b c J)
  free : ∀ i, J ≤ i → i < b.length → t.at (12288 + i) ≠ taken

theorem chain_eq {t : Pad} {j : UInt64} {hj} (h0 : j ≠ 0) (c : UInt64) (hc : c.toNat < 4096) (ec : t.at (8192 + (j - 1).toNat) = c) :
    chain t j hj = chain (link t (j - 1) c (pred_lt h0 hj).1 hc j) (j - 1) (Nat.le_of_lt (pred_lt h0 hj).1) := by
  have e : t.getO 8192 (j - 1) ⟨by decide, (pred_lt h0 hj).1⟩ = c := by rw [Pad.getO_eq]; exact ec
  subst e
  rw [chain, dite_eq_right h0]
  exact dite_eq_left (lt4.mpr hc)

theorem chain_ok {b : List UInt64} (hb : ∀ x ∈ b, x.toNat < 4096) (hl : b.length ≤ 4096) (n : Nat) (j : UInt64) (hn : j.toNat = n) (t : Pad) (hj) (hjb : n ≤ b.length)
    (h : Lists t b n) : Lists (chain t j hj) b 0 ∧ ∀ i, 4096 ≤ i → i < 12288 ∨ 16384 ≤ i → (chain t j hj).at i = t.at i := by
  induction n generalizing j t with
  | zero =>
    have : j = 0 := UInt64.toNat_inj.mp hn
    unfold chain; rw [dite_eq_left this]; exact ⟨h, fun _ _ _ => rfl⟩
  | succ n ih =>
    have h0 : j ≠ 0 := by rintro rfl; rw [n0] at hn; omega
    have k := pred_lt h0 hj
    have hi : (j - 1).toNat = n := by have := pred_toNat h0; omega
    have hil : n < b.length := hjb
    obtain ⟨c, ec⟩ : ∃ c, c = b[n] := ⟨_, rfl⟩
    have hc' : c.toNat < 4096 := by rw [ec]; exact hb _ (List.getElem_mem hil)
    rw [chain_eq h0 c hc' (by rw [hi, ec]; exact h.area n hil)]
    have hch := h.head c hc'
    have key := at_link t (j - 1) c k.1 hc' j
    simp only [hi] at key
    generalize link t (j - 1) c k.1 hc' j = t' at key
    have tail : ∀ {e' L}, Chain t e' L → (∀ m ∈ L, n + 1 ≤ m) → Chain t' e' L := by
      intro e' L q r
      exact q.congr fun m hm => by have := r m hm; rw [key, ite_eq_right (by omega), ite_eq_right (by omega)]
    have step := ih (j - 1) hi t' (Nat.le_of_lt k.1) (by omega) ⟨h.area.congr fun m hm => by rw [key, ite_eq_right (by omega), ite_eq_right (by omega)], fun d hd => ?_, fun m m1 m2 => ?_⟩
    · refine ⟨step.1, fun m m1 m2 => ?_⟩
      rw [step.2 m m1 m2, key, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [posL_succ hil, ← ec, key d.toNat]
      by_cases q : c = d
      · subst q
        rw [ite_eq_left rfl, ite_eq_left rfl]
        refine ⟨hn, by omega, ?_⟩
        rw [key, ite_eq_right (by omega), ite_eq_left rfl]
        exact tail hch fun m hm => (mem_posL.mp hm).1
      · rw [ite_eq_right (fun q' => q (UInt64.toNat_inj.mp q')), ite_eq_right (by omega), ite_eq_right q]
        exact tail (h.head d hd) fun m hm => (mem_posL.mp hm).1
    · rw [key, ite_eq_right (by omega)]
      split
      · exact ne_taken hch.le
      · exact h.free m (by omega) m2

/-! ## Os pares -/

/-- Pula da lista as posições antes de `lo`. -/
def skip (t : Pad) (e lo : UInt64) (hlo : lo.toNat ≤ 4096) : UInt64 :=
  if h : e ≠ 0 ∧ e ≤ lo then
    let e' := t.getO 12288 (e - 1) ⟨by decide, (pred_lt h.1 (Nat.le_trans (UInt64.le_iff_toNat_le.mp h.2) hlo)).1⟩
    if h' : e < e' then skip t e' lo hlo else e'
  else e
termination_by 2 ^ 64 - e.toNat
decreasing_by
  have h2 : e.toNat < (t.getO 12288 (e - 1) ⟨by decide, (pred_lt h.1 (Nat.le_trans (UInt64.le_iff_toNat_le.mp h.2) hlo)).1⟩).toNat := UInt64.lt_iff_toNat_lt.mp h'
  have := UInt64.toNat_lt (t.getO 12288 (e - 1) ⟨by decide, (pred_lt h.1 (Nat.le_trans (UInt64.le_iff_toNat_le.mp h.2) hlo)).1⟩)
  show 2 ^ 64 - (t.getO 12288 (e - 1) _).toNat < _
  omega

theorem skip_ok {t : Pad} {lo : UInt64} {hlo} (L : List Nat) (e : UInt64) (h : Chain t e L) (hs : L.Pairwise (· < ·)) :
    Chain t (skip t e lo hlo) (L.dropWhile fun j => decide (j < lo.toNat)) := by
  induction L generalizing e with
  | nil => have h : e = 0 := h; subst h; rw [skip]; simp [Chain]
  | cons j L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.pairwise_cons] at hs
    have e0 : e ≠ 0 := by rintro rfl; rw [n0] at h1; omega
    have ep := pred_toNat e0
    rw [skip]
    by_cases q : j < lo.toNat
    · rw [dite_eq_left ⟨e0, UInt64.le_iff_toNat_le.mpr (by omega)⟩, List.dropWhile_cons_of_pos (by simpa using q)]
      simp only [Pad.getO_eq, n12, show (e - 1).toNat = j by omega]
      split
      · exact ih _ h3 hs.2
      · rename_i hh
        cases L with
        | nil => exact h3
        | cons j' L =>
          have := hs.1 j' (List.mem_cons_self ..)
          exact absurd (UInt64.lt_iff_toNat_lt.mpr (by have := h3.1; omega)) hh
    · rw [dite_eq_right (fun k => by have := UInt64.le_iff_toNat_le.mp k.2; omega), List.dropWhile_cons_of_neg (by simpa using q)]
      exact ⟨h1, h2, h3⟩

/-- O começo da janela. -/
@[inline] def lowU (i w : UInt64) : UInt64 := if i < w then 0 else i - w

theorem lowU_eq (i w : UInt64) : (lowU i w).toNat = i.toNat - w.toNat := by
  unfold lowU
  split
  · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; rw [n0]; omega
  · rename_i h; exact UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h)

/-- Tira da lista da letra `x` a primeira posição, `e - 1`, e anota o par `m`. -/
@[inline] def take (t : Pad) (x e m : UInt64) (hx : x.toNat < 4096) (he : (e - 1).toNat < 4096) (hm : m.toNat < 4096) : Pad :=
  let n := t.getO 12288 (e - 1) ⟨by decide, he⟩
  ((t.putO 0 x ⟨by decide, hx⟩ n).putO 12288 (e - 1) ⟨by decide, he⟩ taken).putO 4096 m ⟨by decide, hm⟩ x

theorem at_take (t : Pad) (x e m : UInt64) (hx he hm) (i : Nat) : (take t x e m hx he hm).at i =
    if 4096 + m.toNat = i then x else if 12288 + (e - 1).toNat = i then taken else if x.toNat = i then t.at (12288 + (e - 1).toNat) else t.at i := by
  unfold take; simp only [Pad.at_putO, Pad.getO_eq, n0, n4, n12, Nat.zero_add]

theorem up {i la : UInt64} (h : i < la) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.mp h; have := la.toNat_lt
  exact addN (by rw [n1]; omega)

/-- Os pares, a partir da posição `i` do primeiro texto; `m` já foram achados. -/
def pairsGo (la w : UInt64) (hla : la.toNat ≤ 4096) (t : Pad) (i m : UInt64) (hm : m.toNat ≤ i.toNat) : Pad :=
  if h : i < la then
    have hi := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hla
    let x := t.getO 4096 i ⟨by decide, hi⟩
    if hx : x < 4096 then
      let e := skip t (t.getO 0 x ⟨by decide, lt4.mp hx⟩) (lowU i w) (by rw [lowU_eq]; omega)
      if he : e ≠ 0 ∧ e ≤ i + w + 1 ∧ e ≤ 4096 then
        pairsGo la w hla (take t x e m (lt4.mp hx) (pred_lt he.1 (UInt64.le_iff_toNat_le.mp he.2.2)).1 (Nat.lt_of_le_of_lt hm hi)) (i + 1) (m + 1)
          (by rw [up h, addN (by rw [n1]; omega), n1]; omega)
      else pairsGo la w hla (t.putO 0 x ⟨by decide, lt4.mp hx⟩ e) (i + 1) m (by rw [up h]; omega)
    else pairsGo la w hla t (i + 1) m (by rw [up h]; omega)
  else t.put 16387 (by decide) m
termination_by la.toNat - i.toNat
decreasing_by all_goals (rw [up h]; have := UInt64.lt_iff_toNat_lt.mp h; omega)

/-- O estado antes da posição `i`: `o` são os pares já achados, `used` as posições tomadas, e `free c` a lista da letra `c`. -/
structure PI (t : Pad) (a b : List UInt64) (w i : Nat) (o : List UInt64) (used : List Nat) (free : UInt64 → List Nat) : Prop where
  ha : ∀ j (h : j < a.length), i ≤ j → t.at (4096 + j) = a[j]
  ho : Area t 4096 o
  hb : Area t 8192 b
  len : o.length ≤ i
  head : ∀ c : UInt64, c.toNat < 4096 → Chain t (t.at c.toNat) (free c)
  sorted : ∀ c, (free c).Pairwise (· < ·)
  sound : ∀ c : UInt64, ∀ j ∈ free c, b[j]? = some c ∧ j ∉ used
  full : ∀ (c : UInt64) (j : Nat), b[j]? = some c → j ∉ used → i - w ≤ j → j ∈ free c
  mark : ∀ j, j < b.length → (t.at (12288 + j) = taken ↔ j ∈ used)

/-- O que fica no fim. -/
structure PE (t t' : Pad) (b : List UInt64) (m : List Nat) (used : List Nat) : Prop where
  ho : ∃ o, Area t' 4096 o ∧ o.map UInt64.toNat = m ∧ o.length ≤ 4096
  hb : Area t' 8192 b
  hm : t'.at 16387 = UInt64.ofNat m.length
  head : ∀ c : UInt64, c.toNat < 4096 → t'.at c.toNat = 0 ∨ ∃ j : Nat, b[j]? = some c
  mark : ∀ j, j < b.length → (t'.at (12288 + j) = taken ↔ j ∈ used)
  frame : ∀ i, 16384 ≤ i → i ≠ 16387 → t'.at i = t.at i

theorem map_getElem? (b : List UInt64) (j : Nat) (x : UInt64) : ((b.map UInt64.toNat)[j]? == some x.toNat) = (b[j]? == some x) := by
  rw [List.getElem?_map, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨y, h1, h2⟩; rw [h1, UInt64.toNat_inj.mp h2]
  · intro h; exact ⟨x, h, rfl⟩

/-- O que fica fora das listas não muda. -/
theorem PI.frame {t t' : Pad} {a b : List UInt64} {w i : Nat} {o : List UInt64} {used : List Nat} {free : UInt64 → List Nat} (h : PI t a b w i o used free)
    (e : ∀ i, 4096 ≤ i → t'.at i = t.at i) : Area t' 4096 o ∧ Area t' 8192 b :=
  ⟨h.ho.congr fun _ _ => e _ (by omega), h.hb.congr fun _ _ => e _ (by omega)⟩

/-- O que sobra da lista sem as posições antes da janela começa pela que a definição procura. -/
theorem find_ok {b : List UInt64} {used : List Nat} {x : UInt64} {L : List Nat} {w i : Nat} (hs : L.Pairwise (· < ·)) (h1 : ∀ j ∈ L, b[j]? = some x ∧ j ∉ used)
    (h2 : ∀ j, b[j]? = some x → j ∉ used → i - w ≤ j → j ∈ L) :
    (List.range' (i - w) (i + w + 1 - (i - w))).find? (fun j => (b.map UInt64.toNat)[j]? == some x.toNat && !used.contains j) =
      match L.dropWhile fun j => decide (j < i - w) with
      | j :: _ => if j ≤ i + w then some j else none
      | [] => none := by
  have good : ∀ j, ((b.map UInt64.toNat)[j]? == some x.toNat && !used.contains j) = true ↔ b[j]? = some x ∧ j ∉ used := by
    intro j; rw [map_getElem?]; simp
  have mem : ∀ j, i - w ≤ j → (j ∈ L ↔ j ∈ L.dropWhile fun j => decide (j < i - w)) := by
    intro j hj
    have e := List.takeWhile_append_dropWhile (p := fun j => decide (j < i - w)) (l := L)
    constructor
    · intro h
      rw [← e, List.mem_append] at h
      rcases h with h | h
      · have := List.all_eq_true.mp (List.all_takeWhile (p := fun j => decide (j < i - w)) (l := L)) j h
        simp only [decide_eq_true_eq] at this; omega
      · exact h
    · exact fun h => (List.dropWhile_sublist _).subset h
  have hs' := hs.sublist (List.dropWhile_sublist (fun j => decide (j < i - w)))
  generalize hD : L.dropWhile (fun j => decide (j < i - w)) = D at mem hs'
  have none_ : (∀ j ∈ D, i + w < j) → (List.range' (i - w) (i + w + 1 - (i - w))).find? (fun j => (b.map UInt64.toNat)[j]? == some x.toNat && !used.contains j) = none := by
    intro q
    rw [List.find?_eq_none]
    intro j hj k
    have hj := List.mem_range'_1.mp hj
    obtain ⟨k1, k2⟩ := (good j).mp k
    have := q j ((mem j hj.1).mp (h2 j k1 k2 hj.1))
    omega
  cases D with
  | nil => exact none_ (by simp)
  | cons j D =>
    have hj : i - w ≤ j := by
      have := List.head?_dropWhile_not (fun j => decide (j < i - w)) L
      rw [hD] at this; simpa using this
    rw [List.pairwise_cons] at hs'
    simp only
    split
    · rename_i q
      rw [List.find?_range'_eq_some]
      refine ⟨(good j).mpr (h1 j ((mem j hj).mpr (List.mem_cons_self ..))), List.mem_range'_1.mpr (by omega), fun k k1 k2 => ?_⟩
      cases e : ((b.map UInt64.toNat)[k]? == some x.toNat && !used.contains k)
      · rfl
      · obtain ⟨e1, e2⟩ := (good k).mp e
        rcases List.mem_cons.mp ((mem k k1).mp (h2 k e1 e2 k1)) with r | r
        · omega
        · have := hs'.1 k r; omega
    · rename_i q
      refine none_ fun k hk => ?_
      rcases List.mem_cons.mp hk with r | r
      · omega
      · have := hs'.1 k r; omega

theorem mark_iff {used : List Nat} {p j : Nat} : j ∈ p :: used ↔ j = p ∨ j ∈ used := List.mem_cons

theorem pairsGo_eq {t : Pad} {la w i m : UInt64} {hla hm} (h : i < la) (x e : UInt64) (hx : x.toNat < 4096) (hi : i.toNat < 4096) (hlo : (lowU i w).toNat ≤ 4096)
    (u : (i + 1).toNat = i.toNat + 1) (u' : (m + 1).toNat ≤ (i + 1).toNat) (ex : t.at (4096 + i.toNat) = x) (ee : skip t (t.at x.toNat) (lowU i w) hlo = e) :
    pairsGo la w hla t i m hm =
      if he : e ≠ 0 ∧ e ≤ i + w + 1 ∧ e ≤ 4096 then
        pairsGo la w hla (take t x e m hx (pred_lt he.1 (UInt64.le_iff_toNat_le.mp he.2.2)).1 (Nat.lt_of_le_of_lt hm hi)) (i + 1) (m + 1) u'
      else pairsGo la w hla (t.putO 0 x ⟨by decide, hx⟩ e) (i + 1) m (by rw [u]; omega) := by
  have gx : t.getO 4096 i ⟨by decide, hi⟩ = x := by rw [Pad.getO_eq]; exact ex
  clear ex
  subst gx
  have ge : skip t (t.getO 0 (t.getO 4096 i ⟨by decide, hi⟩) ⟨by decide, hx⟩) (lowU i w) hlo = e := by rw [← ee, Pad.getO_eq t 0, n0, Nat.zero_add]
  clear ee
  subst ge
  rw [pairsGo, dite_eq_left h]
  exact dite_eq_left (lt4.mpr hx)

theorem pairsGo_ok {a b : List UInt64} (ha : ∀ x ∈ a, x.toNat < 4096) (hb : b.length ≤ 4096) (la w : UInt64) (hla) (hl : la.toNat = a.length) (hw : w.toNat ≤ 4096)
    (n : Nat) (t : Pad) (i m : UInt64) (hm) (hn : a.length - i.toNat = n) (o : List UInt64) (used : List Nat) (free : UInt64 → List Nat)
    (ho : m.toNat = o.length) (h : PI t a b w.toNat i.toNat o used free) (hi : i.toNat ≤ a.length) :
    let r := jaroPairs w.toNat (b.map UInt64.toNat) ((a.drop i.toNat).map UInt64.toNat) i.toNat used
    PE t (pairsGo la w hla t i m hm) b (o.map UInt64.toNat ++ r.1) r.2 := by
  induction n generalizing t i m o used free with
  | zero =>
    have hi' : ¬ i < la := fun k => by have := UInt64.lt_iff_toNat_lt.mp k; omega
    rw [pairsGo, dite_eq_right hi', List.drop_eq_nil_of_le (by omega)]
    simp only [List.map_nil, jaroPairs, List.append_nil]
    have key : ∀ j, (t.put 16387 (by decide) m).at j = if 16387 = j then m else t.at j := fun j => Pad.at_put ..
    have hlen := h.len
    refine ⟨⟨o, h.ho.congr fun j hj => by rw [key, ite_eq_right (by omega)], rfl, by omega⟩, h.hb.congr fun j hj => by rw [key, ite_eq_right (by omega)], ?_, fun c hc => ?_,
      fun j hj => by rw [key, ite_eq_right (by omega)]; exact h.mark j hj, fun j _ j2 => by rw [key, ite_eq_right (Ne.symm j2)]⟩
    · rw [key, ite_eq_left rfl, List.length_map, ← ho]; simp
    · rw [key, ite_eq_right (by omega)]
      have k := h.head c hc
      cases e : free c with
      | nil => rw [e] at k; exact .inl k
      | cons j L => exact .inr ⟨j, (h.sound c j (by rw [e]; exact List.mem_cons_self ..)).1⟩
  | succ n ih =>
    have hi' : i < la := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hil : i.toNat < a.length := by omega
    have u := up hi'
    obtain ⟨x, ex⟩ : ∃ x, x = a[i.toNat] := ⟨_, rfl⟩
    have hx : x.toNat < 4096 := by rw [ex]; exact ha _ (List.getElem_mem hil)
    have gx : t.at (4096 + i.toNat) = x := by rw [ex]; exact h.ha _ hil (Nat.le_refl _)
    have hi4 : i.toNat < 4096 := by omega
    have u2 : (m + 1).toNat ≤ (i + 1).toNat := by rw [u, addN (by rw [n1]; omega), n1]; omega
    have hlo : (lowU i w).toNat ≤ 4096 := by rw [lowU_eq]; omega
    have hch := h.head x hx
    have hsk := skip_ok (hlo := hlo) _ _ hch (h.sorted x)
    have hfind := find_ok (w := w.toNat) (i := i.toNat) (h.sorted x) (h.sound x) (h.full x)
    obtain ⟨e, ee⟩ : ∃ e, e = skip t (t.at x.toNat) (lowU i w) hlo := ⟨_, rfl⟩
    rw [← ee, lowU_eq] at hsk
    rw [pairsGo_eq hi' x e hx hi4 hlo u u2 gx ee.symm, List.drop_eq_getElem_cons hil, ← ex, List.map_cons, jaroPairs, hfind]
    have hD := (h.sorted x).sublist (List.dropWhile_sublist (fun j => decide (j < i.toNat - w.toNat)))
    have hS : ∀ j ∈ (free x).dropWhile (fun j => decide (j < i.toNat - w.toNat)), j ∈ free x := fun j hj => (List.dropWhile_sublist _).subset hj
    have hF : ∀ j, b[j]? = some x → j ∉ used → i.toNat - w.toNat ≤ j → j ∈ (free x).dropWhile (fun j => decide (j < i.toNat - w.toNat)) := by
      intro j j1 j2 j3
      have k := h.full x j j1 j2 j3
      rw [← List.takeWhile_append_dropWhile (p := fun j => decide (j < i.toNat - w.toNat)) (l := free x), List.mem_append] at k
      rcases k with k | k
      · have := List.all_eq_true.mp (List.all_takeWhile (p := fun j => decide (j < i.toNat - w.toNat)) (l := free x)) j k
        simp only [decide_eq_true_eq] at this; omega
      · exact k
    generalize (free x).dropWhile (fun j => decide (j < i.toNat - w.toNat)) = D at hsk hD hS hF
    have iw : (i + w + 1).toNat = i.toNat + w.toNat + 1 := by rw [addN (by rw [addN (by omega), n1]; omega), addN (by omega), n1]
    -- sem par: a lista da letra perde as posições puladas
    have no : PI (t.putO 0 x ⟨by decide, hx⟩ e) a b w.toNat (i.toNat + 1) o used (fun c => if c = x then D else free c) := by
      have key : ∀ j, (t.putO 0 x ⟨by decide, hx⟩ e).at j = if x.toNat = j then e else t.at j := fun j => by rw [Pad.at_putO, n0, Nat.zero_add]
      have fr := h.frame (t' := t.putO 0 x ⟨by decide, hx⟩ e) fun j hj => by rw [key, ite_eq_right (by omega)]
      refine ⟨fun j j1 j2 => by rw [key, ite_eq_right (by omega)]; exact h.ha j j1 (by omega), fr.1, fr.2, Nat.le_succ_of_le h.len, fun c hc => ?_, fun c => ?_, fun c j hj => ?_,
        fun c j j1 j2 j3 => ?_, fun j hj => by rw [key, ite_eq_right (by omega)]; exact h.mark j hj⟩
      · have cg : ∀ {e' L}, Chain t e' L → Chain (t.putO 0 x ⟨by decide, hx⟩ e) e' L := fun q => q.congr fun j _ => by rw [key, ite_eq_right (by omega)]
        simp only [key]
        by_cases q : c = x
        · subst q; rw [ite_eq_left rfl, ite_eq_left rfl]; exact cg hsk
        · rw [ite_eq_right (fun k => q (UInt64.toNat_inj.mp k.symm)), ite_eq_right q]; exact cg (h.head c hc)
      · split
        · exact hD
        · exact h.sorted c
      · split at hj
        · rename_i q; subst q; exact h.sound c j (hS j hj)
        · exact h.sound c j hj
      · split
        · rename_i q; subst q; exact hF j j1 j2 (by omega)
        · exact h.full c j j1 j2 (by omega)
    have none_ : ¬ (e ≠ 0 ∧ e ≤ i + w + 1 ∧ e ≤ 4096) → PE t
        (if he : e ≠ 0 ∧ e ≤ i + w + 1 ∧ e ≤ 4096 then
          pairsGo la w hla (take t x e m hx (pred_lt he.1 (UInt64.le_iff_toNat_le.mp he.2.2)).1 (Nat.lt_of_le_of_lt hm hi4)) (i + 1) (m + 1) u2
        else pairsGo la w hla (t.putO 0 x ⟨by decide, hx⟩ e) (i + 1) m (by rw [u]; omega)) b
        (o.map UInt64.toNat ++ (jaroPairs w.toNat (b.map UInt64.toNat) ((a.drop (i.toNat + 1)).map UInt64.toNat) (i.toNat + 1) used).1)
        (jaroPairs w.toNat (b.map UInt64.toNat) ((a.drop (i.toNat + 1)).map UInt64.toNat) (i.toNat + 1) used).2 := by
      intro q
      rw [dite_eq_right q]
      have k := ih (t.putO 0 x ⟨by decide, hx⟩ e) (i + 1) m (by rw [u]; omega) (by rw [u]; omega) o used _ ho (by rw [u]; exact no) (by rw [u]; omega)
      simp only [u] at k
      exact ⟨k.ho, k.hb, k.hm, k.head, k.mark, fun j j1 j2 => by rw [k.frame j j1 j2, Pad.at_putO, n0, ite_eq_right (by omega)]⟩
    cases D with
    | nil => exact none_ fun q => q.1 hsk
    | cons p D =>
      obtain ⟨c1, c2, c3⟩ := hsk
      simp only
      by_cases q : p ≤ i.toNat + w.toNat
      · have e0 : e ≠ 0 := by rintro rfl; rw [n0] at c1; omega
        have e1 := pred_toNat e0
        have he : e ≠ 0 ∧ e ≤ i + w + 1 ∧ e ≤ 4096 := ⟨e0, UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by rw [n4]; omega)⟩
        rw [dite_eq_left he, ite_eq_left q]
        have ep : (e - 1).toNat = p := by omega
        have key := at_take t x e m hx (by omega) (by omega)
        simp only [ep] at key
        generalize ht : take t x e m hx _ _ = t' at key ⊢
        rw [List.pairwise_cons] at hD
        have sp := h.sound x p (hS p (List.mem_cons_self ..))
        have pl : p < b.length := (List.getElem?_eq_some_iff.mp sp.1).1
        have hlen := h.len
        have fin_ : PI t' a b w.toNat (i.toNat + 1) (o ++ [x]) (p :: used) (fun c => if c = x then D else free c) := by
          refine ⟨fun j j1 j2 => by rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.ha j j1 (by omega), fun j hj => ?_,
            h.hb.congr fun j hj => by rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], by rw [List.length_append, List.length_singleton]; omega,
            fun c hc => ?_, fun c => ?_, fun c j hj => ?_, fun c j j1 j2 j3 => ?_, fun j hj => ?_⟩
          · rw [List.length_append, List.length_singleton] at hj
            rw [key]
            by_cases r : j = o.length
            · subst r; rw [ite_eq_left (by omega)]; simp
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h.ho j (by omega), List.getElem_append_left (by omega)]
          · have cg : ∀ {e' L}, Chain t e' L → p ∉ L → Chain t' e' L := fun k1 k2 => k1.congr fun j hj => by
              have : j ≠ p := fun r => k2 (r ▸ hj)
              rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            simp only [key]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            by_cases q : c = x
            · subst q; rw [ite_eq_left rfl, ite_eq_left rfl]; exact cg c3 fun r => Nat.lt_irrefl _ (hD.1 p r)
            · rw [ite_eq_right (fun k => q (UInt64.toNat_inj.mp k.symm)), ite_eq_right q]
              refine cg (h.head c hc) fun r => q ?_
              have := (h.sound c p r).1
              rw [sp.1] at this; exact (Option.some.inj this).symm
          · split
            · exact hD.2
            · exact h.sorted c
          · split at hj
            · rename_i r; subst r
              have k := h.sound c j (hS j (List.mem_cons_of_mem _ hj))
              exact ⟨k.1, fun r => (mark_iff.mp r).elim (fun r => by have := hD.1 j hj; omega) k.2⟩
            · rename_i r
              have k := h.sound c j hj
              refine ⟨k.1, fun r' => (mark_iff.mp r').elim (fun r' => r ?_) k.2⟩
              subst r'; rw [sp.1] at k; exact (Option.some.inj k.1).symm
          · have j2' : j ≠ p ∧ j ∉ used := ⟨fun r => j2 (mark_iff.mpr (.inl r)), fun r => j2 (mark_iff.mpr (.inr r))⟩
            split
            · rename_i r; subst r
              exact (List.mem_cons.mp (hF j j1 j2'.2 (by omega))).resolve_left j2'.1
            · exact h.full c j j1 j2'.2 (by omega)
          · rw [key, ite_eq_right (by omega), mark_iff]
            by_cases r : j = p
            · rw [ite_eq_left (by omega)]; exact ⟨fun _ => .inl r, fun _ => rfl⟩
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), h.mark j hj]; exact ⟨.inr, fun k => k.resolve_left r⟩
        have um : (m + 1).toNat = m.toNat + 1 := by rw [addN (by rw [n1]; omega), n1]
        have k := ih t' (i + 1) (m + 1) (by rw [u, um]; omega) (by rw [u]; omega) (o ++ [x]) (p :: used) _ (by rw [um, List.length_append, List.length_singleton]; omega)
          (by rw [u]; exact fin_) (by rw [u]; omega)
        simp only [u, List.map_append, List.append_assoc] at k
        exact ⟨k.ho, k.hb, k.hm, k.head, k.mark, fun j j1 j2 => by rw [k.frame j j1 j2, key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]⟩
      · rw [ite_eq_right q]
        exact none_ fun k => by have := UInt64.le_iff_toNat_le.mp k.2.1; omega

/-! ## As trocas -/

/-- Zera a cabeça da letra `y`. -/
@[inline] def clear1 (t : Pad) (y : UInt64) : Pad := if hy : y < 4096 then t.putO 0 y ⟨by decide, lt4.mp hy⟩ 0 else t

theorem at_clear1 (t : Pad) (y : UInt64) (i : Nat) : (clear1 t y).at i = if y.toNat = i ∧ i < 4096 then 0 else t.at i := by
  unfold clear1
  split
  · rename_i h
    have := lt4.mp h
    rw [Pad.at_putO, n0, Nat.zero_add]
    by_cases e : y.toNat = i
    · rw [ite_eq_left e, ite_eq_left ⟨e, by omega⟩]
    · rw [ite_eq_right e, ite_eq_right fun k => e k.1]
  · rename_i h
    rw [ite_eq_right fun k => h (lt4.mpr (by omega))]

/-- Compara os `m` pares dos dois lados, em ordem: os do segundo são as posições tomadas. No caminho, zera as cabeças das listas. -/
def swapsGo (m lb : UInt64) (hm : m.toNat ≤ 4096) (hlb : lb.toNat ≤ 4096) (t : Pad) (j k s : UInt64) : Pad :=
  if h : j < lb then
    have hj := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hlb
    let y := t.getO 8192 j ⟨by decide, hj⟩
    let n := t.getO 12288 j ⟨by decide, hj⟩
    if n = taken then
      if hk : k < m then
        let z := t.getO 4096 k ⟨by decide, Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hk) hm⟩
        swapsGo m lb hm hlb (clear1 t y) (j + 1) (k + 1) (if z = y then s else s + 1)
      else swapsGo m lb hm hlb (clear1 t y) (j + 1) k s
    else swapsGo m lb hm hlb (clear1 t y) (j + 1) k s
  else t.put 16388 (by decide) s
termination_by lb.toNat - j.toNat
decreasing_by all_goals (rw [up h]; have := UInt64.lt_iff_toNat_lt.mp h; omega)

/-- Os elementos de `b` nas posições tomadas, de `j` em diante. -/
def picked (b : List Nat) (used : List Nat) (j : Nat) : List Nat := ((b.drop j).zipIdx j).filterMap fun (y, j) => if used.contains j then some y else none

theorem picked_cons {b used : List Nat} {j : Nat} (h : j < b.length) : picked b used j = if j ∈ used then b[j] :: picked b used (j + 1) else picked b used (j + 1) := by
  unfold picked
  rw [List.drop_eq_getElem_cons h, List.zipIdx_cons, List.filterMap_cons]
  by_cases e : j ∈ used <;> simp [e]

theorem swapsGo_ok {b o : List UInt64} {used : List Nat} (m lb : UInt64) (hm hlb) (hlm : m.toNat = o.length) (hl : lb.toNat = b.length) (n : Nat) (t : Pad) (j k s : UInt64)
    (hn : b.length - j.toNat = n) (hj : j.toNat ≤ b.length) (ho : Area t 4096 o) (hb : Area t 8192 b) (hu : ∀ j, j < b.length → (t.at (12288 + j) = taken ↔ j ∈ used))
    (hh : ∀ c : UInt64, c.toNat < 4096 → t.at c.toNat = 0 ∨ ∃ i : Nat, j.toNat ≤ i ∧ b[i]? = some c) :
    let t' := swapsGo m lb hm hlb t j k s
    t'.at 16388 = s + UInt64.ofNat (diffs ((o.map UInt64.toNat).drop k.toNat) (picked (b.map UInt64.toNat) used j.toNat)) ∧ (∀ c, c < 4096 → t'.at c = 0) ∧
      ∀ i, 4096 ≤ i → i ≠ 16388 → t'.at i = t.at i := by
  induction n generalizing t j k s with
  | zero =>
    have hj' : ¬ j < lb := fun k => by have := UInt64.lt_iff_toNat_lt.mp k; omega
    rw [swapsGo, dite_eq_right hj']
    have key : ∀ i, (t.put 16388 (by decide) s).at i = if 16388 = i then s else t.at i := fun i => Pad.at_put ..
    refine ⟨?_, fun c hc => ?_, fun i _ hi => by rw [key, ite_eq_right (Ne.symm hi)]⟩
    · rw [key, ite_eq_left rfl]
      have : picked (b.map UInt64.toNat) used j.toNat = [] := by unfold picked; rw [List.drop_eq_nil_of_le (by rw [List.length_map]; omega)]; rfl
      rw [this]
      cases (o.map UInt64.toNat).drop k.toNat <;> simp [diffs]
    · rw [key, ite_eq_right (by omega)]
      have ec : (UInt64.ofNat c).toNat = c := ofNat_toNat (by omega)
      have := hh (UInt64.ofNat c) (by omega)
      rw [ec] at this
      refine this.resolve_right fun ⟨i, i1, i2⟩ => ?_
      have := (List.getElem?_eq_some_iff.mp i2).1
      omega
  | succ n ih =>
    have hj' : j < lb := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hjl : j.toNat < b.length := by omega
    have u := up hj'
    have gy : t.at (8192 + j.toNat) = b[j.toNat] := hb _ hjl
    have key := at_clear1 t b[j.toNat]
    have step := fun k s => ih (clear1 t b[j.toNat]) (j + 1) k s (by omega) (by omega) (ho.congr fun i _ => by rw [key, ite_eq_right (by omega)])
      (hb.congr fun i _ => by rw [key, ite_eq_right (by omega)]) (fun i hi => by rw [key, ite_eq_right (by omega)]; exact hu i hi) (fun c hc => by
        rw [key]
        by_cases e : b[j.toNat] = c
        · rw [ite_eq_left ⟨by rw [e], hc⟩]; exact .inl rfl
        · rw [ite_eq_right fun k => e (UInt64.toNat_inj.mp k.1)]
          refine (hh c hc).imp id fun ⟨i, i1, i2⟩ => ⟨i, ?_, i2⟩
          have : i ≠ j.toNat := by
            rintro rfl
            rw [List.getElem?_eq_getElem hjl] at i2; exact e (Option.some.inj i2)
          omega)
    have fr : ∀ {t' : Pad}, (∀ i, 4096 ≤ i → i ≠ 16388 → t'.at i = (clear1 t b[j.toNat]).at i) → ∀ i, 4096 ≤ i → i ≠ 16388 → t'.at i = t.at i :=
      fun q i i1 i2 => by rw [q i i1 i2, key, ite_eq_right (by omega)]
    rw [swapsGo, dite_eq_left hj', picked_cons (by rw [List.length_map]; exact hjl)]
    simp only [Pad.getO_eq, n4, n8, n12, gy, hu _ hjl, List.getElem_map]
    simp only [u] at step
    split
    · split
      · rename_i hk
        have hk' := UInt64.lt_iff_toNat_lt.mp hk
        have hko : k.toNat < o.length := by omega
        have uk := up hk
        have st := step (k + 1) (if t.at (4096 + k.toNat) = b[j.toNat] then s else s + 1)
        refine ⟨?_, st.2.1, fr st.2.2⟩
        rw [st.1, uk, List.drop_eq_getElem_cons (i := k.toNat) (by rw [List.length_map]; exact hko), List.getElem_map, diffs, ho _ hko]
        by_cases e : o[k.toNat] = b[j.toNat]
        · rw [ite_eq_left e, ite_eq_left (by rw [e]), Nat.zero_add]
        · rw [ite_eq_right e, ite_eq_right (fun q => e (UInt64.toNat_inj.mp q)), UInt64.ofNat_add, UInt64.add_assoc]; rfl
      · rename_i hk
        have hk' := mt UInt64.lt_iff_toNat_lt.mpr hk
        have st := step k s
        refine ⟨?_, st.2.1, fr st.2.2⟩
        rw [st.1, List.drop_eq_nil_of_le (as := o.map UInt64.toNat) (by rw [List.length_map]; omega)]
        simp [diffs]
    · exact ⟨(step k s).1, (step k s).2.1, fr (step k s).2.2⟩

/-! ## O começo em comum -/

/-- O começo em comum dos códigos, até 4. -/
def headU (t : Pad) (la lb : UInt64) (i : UInt64) : UInt64 :=
  if h : i < la ∧ i < lb ∧ i < 4 then
    have h4 : i.toNat < 4096 := Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp h.2.2) (by decide)
    if t.getO 4096 i ⟨by decide, h4⟩ = t.getO 8192 i ⟨by decide, h4⟩ then headU t la lb (i + 1) else i
  else i
termination_by la.toNat - i.toNat
decreasing_by rw [up h.1]; have := UInt64.lt_iff_toNat_lt.mp h.1; omega

theorem headU_ok {t : Pad} {a b : List UInt64} {la lb : UInt64} (ha : Area t 4096 a) (hb : Area t 8192 b) (hla : la.toNat = a.length) (hlb : lb.toNat = b.length) (n : Nat) (i : UInt64)
    (hn : 4 - i.toNat = n) : (headU t la lb i).toNat = i.toNat + min (prefixLen ((a.map UInt64.toNat).drop i.toNat) ((b.map UInt64.toNat).drop i.toNat)) (4 - i.toNat) := by
  induction n generalizing i with
  | zero =>
    rw [headU, dite_eq_right fun h => by have : i.toNat < 4 := UInt64.lt_iff_toNat_lt.mp h.2.2; omega]; omega
  | succ n ih =>
    rw [headU]
    by_cases h : i < la ∧ i < lb ∧ i < 4
    · have h1 := UInt64.lt_iff_toNat_lt.mp h.1
      have h2 := UInt64.lt_iff_toNat_lt.mp h.2.1
      rw [dite_eq_left h]
      dsimp only
      rw [Pad.getO_eq, Pad.getO_eq, n4, n8, ha _ (by omega), hb _ (by omega), List.drop_eq_getElem_cons (i := i.toNat) (l := a.map UInt64.toNat) (by rw [List.length_map]; omega),
        List.drop_eq_getElem_cons (i := i.toNat) (l := b.map UInt64.toNat) (by rw [List.length_map]; omega), List.getElem_map, List.getElem_map, prefixLen]
      by_cases e : a[i.toNat] = b[i.toNat]
      · rw [ite_eq_left e, ite_eq_left (by rw [e]), ih (i + 1) (by rw [up h.1]; omega), up h.1]; omega
      · rw [ite_eq_right e, ite_eq_right fun q => e (UInt64.toNat_inj.mp q)]; omega
    · rw [dite_eq_right h]
      have : prefixLen ((a.map UInt64.toNat).drop i.toNat) ((b.map UInt64.toNat).drop i.toNat) = 0 := by
        by_cases k : i.toNat < a.length
        · rw [List.drop_eq_nil_of_le (as := b.map UInt64.toNat) (by
            rw [List.length_map]
            refine Nat.le_of_not_lt fun q => h ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr (by omega), UInt64.lt_iff_toNat_lt.mpr (by show _ < 4; omega)⟩)]
          cases (a.map UInt64.toNat).drop i.toNat <;> rfl
        · rw [List.drop_eq_nil_of_le (as := a.map UInt64.toNat) (by rw [List.length_map]; omega)]; simp [prefixLen]
      omega

/-! ## Tudo junto -/

/-- `jaroScore`, em 64 bits. -/
def scoreU (la lb m t p : UInt64) : Float :=
  if la = 0 ∧ lb = 0 then 1
  else if m = 0 then 0
  else
    let s := (m.toFloat / la.toFloat + m.toFloat / lb.toFloat + (m - t / 2).toFloat / m.toFloat) / 3
    if 0.7 < s then s + p.toFloat * 0.1 * (1 - s) else s

theorem toF_toNat (x : UInt64) : toF x.toNat = x.toFloat := by rw [toF_eq x.toNat_lt]; simp

theorem scoreU_eq {la lb m t p : UInt64} (h : t.toNat ≤ m.toNat) (hp : p.toNat ≤ 4) : scoreU la lb m t p = jaroScore la.toNat lb.toNat m.toNat t.toNat p.toNat := by
  have z : ∀ x : UInt64, (x = 0) = (x.toNat = 0) := fun x => propext UInt64.toNat_inj.symm
  have h2 : (t / 2).toNat = t.toNat / 2 := UInt64.toNat_div ..
  have e : (m - t / 2).toFloat = toF (m.toNat - t.toNat / 2) := by
    rw [← toF_toNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h2]
  unfold scoreU jaroScore
  simp only [z, e, toF_toNat, Nat.min_eq_left hp]

@[inline] def windowU (la lb : UInt64) : UInt64 := lowU ((if la < lb then lb else la) / 2) 1

theorem windowU_eq (la lb : UInt64) : (windowU la lb).toNat = jaroWindow la.toNat lb.toNat := by
  unfold windowU jaroWindow
  rw [lowU_eq, UInt64.toNat_div, n1, show (2 : UInt64).toNat = 2 from rfl]
  split
  · rename_i h; have := UInt64.lt_iff_toNat_lt.mp h; rw [Nat.max_eq_right (by omega)]
  · rename_i h; have := mt UInt64.lt_iff_toNat_lt.mpr h; rw [Nat.max_eq_left (by omega)]

/-- O fim da conta: as trocas e o valor, que fica na palavra 16389. `p` é o começo em comum. -/
@[inline] def jaroEnd (t : Pad) (la lb p : UInt64) (hlb : lb.toNat ≤ 4096) : Pad :=
  let m := t.get 16387 (by decide)
  if hm : m ≤ 4096 then
    let t := swapsGo m lb (UInt64.le_iff_toNat_le.mp hm) hlb t 0 0 0
    let s := t.get 16388 (by decide)
    t.put 16389 (by decide) (scoreU la lb m s p).toBits
  else t

/-- Jaro-Winkler dos códigos que estão no rascunho. -/
def jaroCore (t : Pad) (la lb : UInt64) (hla : la.toNat ≤ 4096) (hlb : lb.toNat ≤ 4096) : Pad :=
  let p := headU t la lb 0
  jaroEnd (pairsGo la (windowU la lb) hla (chain t lb hlb) 0 0 (Nat.le_refl _)) la lb p hlb

theorem jaroEnd_eq {t : Pad} {la lb p : UInt64} {hlb} (m : UInt64) (hm : m.toNat ≤ 4096) (e : t.at 16387 = m) :
    jaroEnd t la lb p hlb = (swapsGo m lb hm hlb t 0 0 0).put 16389 (by decide) (scoreU la lb m ((swapsGo m lb hm hlb t 0 0 0).at 16388) p).toBits := by
  have e' : t.get 16387 (by decide) = m := by rw [Pad.get_eq]; exact e
  clear e
  subst e'
  unfold jaroEnd
  rw [dite_eq_left (UInt64.le_iff_toNat_le.mpr hm)]
  dsimp only
  rw [Pad.get_eq (swapsGo _ _ _ _ _ _ _ _)]; rfl

theorem jaroEnd_ok {t t0 : Pad} {b : List UInt64} {la lb p : UInt64} {hlb} {M : List Nat} {used : List Nat} (h : PE t0 t b M used) (eb : lb.toNat = b.length) (hp : p.toNat ≤ 4) :
    (∀ c, c < 4096 → (jaroEnd t la lb p hlb).at c = 0) ∧
      (jaroEnd t la lb p hlb).at 16389 = (jaroScore la.toNat lb.toNat M.length (diffs M (picked (b.map UInt64.toNat) used 0)) p.toNat).toBits := by
  obtain ⟨⟨o, o1, o2, o3⟩, r2, r3, r4, r5, -⟩ := h
  have lo : M.length = o.length := by rw [← o2, List.length_map]
  have on : (UInt64.ofNat M.length).toNat = M.length := ofNat_toNat (by omega)
  have hm : (UInt64.ofNat M.length).toNat ≤ 4096 := by omega
  rw [jaroEnd_eq _ hm r3]
  obtain ⟨s1, s2, -⟩ := swapsGo_ok (UInt64.ofNat M.length) lb hm hlb (by omega) eb _ t 0 0 0 rfl (Nat.zero_le _) o1 r2 r5 (fun c hc => (r4 c hc).imp id fun ⟨i, i1⟩ => ⟨i, Nat.zero_le _, i1⟩)
  generalize swapsGo (UInt64.ofNat M.length) lb hm hlb t 0 0 0 = t2 at s1 s2 ⊢
  have key : ∀ v i, (t2.put 16389 (by decide) v).at i = if 16389 = i then v else t2.at i := fun v i => Pad.at_put ..
  have le := diffs_le M (picked (b.map UInt64.toNat) used 0)
  have s1 : t2.at 16388 = UInt64.ofNat (diffs M (picked (b.map UInt64.toNat) used 0)) := by
    rw [s1, UInt64.zero_add, o2, n0, List.drop_zero]
  have dn : (UInt64.ofNat (diffs M (picked (b.map UInt64.toNat) used 0))).toNat = diffs M (picked (b.map UInt64.toNat) used 0) := ofNat_toNat (by omega)
  refine ⟨fun c hc => by rw [key, ite_eq_right (by omega)]; exact s2 c hc, ?_⟩
  rw [key, ite_eq_left rfl, s1, scoreU_eq (by rw [on, dn]; exact le) hp, on, dn]

theorem jaroCore_ok {t : Pad} {a b : List UInt64} {la lb : UInt64} {hla hlb} (ha : Area t 4096 a) (hb : Area t 8192 b) (ea : la.toNat = a.length) (eb : lb.toNat = b.length)
    (la4 : ∀ x ∈ a, x.toNat < 4096) (lb4 : ∀ x ∈ b, x.toNat < 4096) (h0 : ∀ c, c < 4096 → t.at c = 0) :
    (∀ c, c < 4096 → (jaroCore t la lb hla hlb).at c = 0) ∧
      (jaroCore t la lb hla hlb).at 16389 = (jaroWinklerList (a.map UInt64.toNat) (b.map UInt64.toNat)).toBits := by
  have nil_ : ∀ c, posL b c b.length = [] := fun c => by unfold posL; rw [Nat.sub_self]; rfl
  obtain ⟨c1, c2⟩ := chain_ok lb4 (by omega) _ lb eb t hlb (Nat.le_refl _) ⟨hb, fun c hc => by rw [h0 _ hc, nil_]; rfl, fun i i1 i2 => by omega⟩
  have hp := headU_ok ha hb ea eb 4 0 rfl
  have hw := windowU_eq la lb
  have hw4 : (windowU la lb).toNat ≤ 4096 := by rw [hw]; unfold jaroWindow; omega
  have start_ : PI (chain t lb hlb) a b (windowU la lb).toNat (0 : UInt64).toNat [] [] (fun c => posL b c 0) :=
    ⟨fun j j1 _ => by rw [c2 _ (by omega) (by omega)]; exact ha j j1, fun j hj => absurd hj (Nat.not_lt_zero _), c1.area, Nat.le_refl _, c1.head, fun c => posL_sorted ..,
      fun c j hj => ⟨(mem_posL.mp hj).2, by simp⟩, fun c j j1 _ _ => mem_posL.mpr ⟨Nat.zero_le _, j1⟩, fun j hj => by simpa using c1.free j (Nat.zero_le _) hj⟩
  have hr := pairsGo_ok la4 (by omega) la (windowU la lb) hla ea hw4 _ (chain t lb hlb) 0 0 (Nat.le_refl _) rfl [] [] _ rfl start_ (Nat.zero_le _)
  simp only [n0, List.drop_zero, List.map_nil, List.nil_append, hw] at hr
  have fin_ := jaroEnd_ok (la := la) (p := headU t la lb 0) (hlb := hlb) hr eb (by rw [hp, n0]; omega)
  have h6 : ∀ la lb m t p, jaroScore la lb m t (min p 4) = jaroScore la lb m t p := by
    intro la lb m t p; unfold jaroScore; rw [Nat.min_assoc, Nat.min_self]
  refine ⟨fin_.1, fin_.2.trans ?_⟩
  rw [hp, n0, Nat.zero_add, Nat.sub_zero, List.drop_zero, List.drop_zero, h6, ea, eb]
  unfold jaroWinklerList jaroCount
  simp only [List.length_map]
  rfl

end Tabulean.Text
