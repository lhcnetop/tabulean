import Tabulean.Text.Lcs

/-! # Hamming e Jaro-Winkler

`diffGo` conta as posições diferentes lendo os dois textos juntos. `jaroWinklerA` segue a definição `jaroWinklerList`, com as posições
já tomadas marcadas numa cópia de um dos textos. -/

namespace Tabulean.Text
open Utf8

/-! ## Hamming -/

/-- Em quantas posições as duas listas são diferentes, até o fim da menor. -/
def diffs {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: a, y :: b => (if x = y then 0 else 1) + diffs a b
  | _, _ => 0

/-- Distância de Hamming: as posições diferentes de dois textos do mesmo comprimento, e `none` se os comprimentos diferem. -/
def hammingList {α : Type} [DecidableEq α] (a b : List α) : Option Nat := if a.length = b.length then some (diffs a b) else none

theorem diffs_comm {α : Type} [DecidableEq α] (a b : List α) : diffs a b = diffs b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b with
    | nil => rfl
    | cons y b => simp only [diffs, ih b, eq_comm]

theorem diffs_le {α : Type} [DecidableEq α] (a b : List α) : diffs a b ≤ a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [diffs]
  | cons x a ih => cases b with
    | nil => simp [diffs]
    | cons y b => have := ih b; simp only [diffs, List.length_cons]; split <;> omega

theorem diffs_zero {α : Type} [DecidableEq α] (a b : List α) (h : a.length = b.length) : diffs a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [diffs]
    | cons => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [diffs, List.cons.injEq, ← this]
      split <;> simp_all

/-- O caractere que começa em `p`. -/
@[inline] def charU (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) : Char :=
  let q := p.toNat
  decChar (byteOr0 d e he q) (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))

theorem Span.char {d : ByteArray} {p e : USize} {c : Char} {l : List Char} (h : Span d p e (c :: l)) (hz : ¬ byteOr0 d e h.size p.toNat < 0x80) :
    charU d p e h.size = c := by
  obtain ⟨z, t, e1, hf, _⟩ := char_bytes c
  have hs := h.enc
  rw [enc_cons, e1, List.cons_append] at hs
  have g : ∀ k, byteOr0 d e h.size (p.toNat + k) = (z :: (t ++ Utf8.enc l)).getD k 0 := by
    intro k; rw [hs, ← byteOr0_eq d e h.size]
  have g0 := g 0
  rw [Nat.add_zero] at g0
  rw [g0] at hz
  unfold charU
  simp only [g0, g 1, g 2, g 3]
  exact decChar_enc c z t _ e1 hz

/-- Conta as posições diferentes, caractere a caractere. O número é o limite de passos. -/
def diffGo (a b : ByteArray) (pe qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) : Nat → (p q : USize) → UInt64 → UInt64
  | 0, _, _, s => s
  | f + 1, p, q, s =>
    if h : p < pe ∧ q < qe then
      let z := a.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h.1) ha)
      let w := b.uget q (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h.2) hb)
      if z < 0x80 && w < 0x80 then diffGo a b pe qe ha hb f (p + 1) (q + 1) (if z = w then s else s + 1)
      else
        let c : Char := if z < 0x80 then Char.ofUInt8 z else charU a p pe ha
        let d : Char := if w < 0x80 then Char.ofUInt8 w else charU b q qe hb
        diffGo a b pe qe ha hb f (nextU a p pe ha) (nextU b q qe hb) (if c = d then s else s + 1)
    else s

/-- O primeiro byte de um trecho: se é ASCII, é o caractere, e o seguinte começa logo depois. -/
theorem Span.ascii {d : ByteArray} {p e : USize} {c : Char} {l : List Char} (h : Span d p e (c :: l)) :
    ∃ hp : p < e, let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) h.size)
      z = byteOr0 d e h.size p.toNat ∧ (z < 0x80 → Char.ofUInt8 z = c ∧ Span d (p + 1) e l) := by
  have hp : p < e := by
    rw [USize.lt_iff_toNat_lt]
    have h1 := h.le
    have h2 : p ≠ e := fun k => by have := h.nil_iff.mp k; cases this
    have : p.toNat ≠ e.toNat := fun k => h2 (USize.toNat_inj.mp k)
    omega
  have hb := bs_cons (USize.lt_iff_toNat_lt.mp hp) h.size
  refine ⟨hp, ?_, fun hz => ?_⟩
  · have := byteOr0_eq d e h.size p.toNat 0
    rw [Nat.add_zero, hb] at this; exact this.symm
  · obtain ⟨z, t, e1, _, _⟩ := char_bytes c
    have hs := h.enc
    rw [enc_cons, e1, List.cons_append, hb] at hs
    obtain ⟨k1, k2⟩ := List.cons.inj hs
    have k1 : z = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) h.size) := k1
    rw [← k1] at hz ⊢
    obtain ⟨rfl, i, rfl⟩ := enc_ascii c z t e1 hz
    have key : ∀ i : Fin 128, String.utf8EncodeChar (Char.ofNat i.val) = [UInt8.ofNat i.val] ∧ Char.ofUInt8 (UInt8.ofNat i.val) = Char.ofNat i.val := by decide +kernel
    rw [(key i).1] at e1
    have hs' := usize_toNat_succ p e hp
    refine ⟨by rw [← (List.cons.inj e1).1]; exact (key i).2, by have := USize.lt_iff_toNat_lt.mp hp; omega, h.size, ?_⟩
    rw [hs', ← k2]; rfl

theorem diffGo_ok {a b : ByteArray} {pe qe : USize} {ha hb} (f : Nat) (p q : USize) (s : UInt64) (l r : List Char) (hl : Span a p pe l) (hr : Span b q qe r)
    (hf : l.length ≤ f) : diffGo a b pe qe ha hb f p q s = s + UInt64.ofNat (diffs l r) := by
  have z : ∀ s : UInt64, s = s + UInt64.ofNat 0 := fun s => by simp
  induction f generalizing p q s l r with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases r <;> exact z s
  | succ f ih =>
    unfold diffGo
    cases l with
    | nil =>
      have := hl.nil_iff.mpr rfl
      subst this
      rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h.1; omega)]
      cases r <;> exact z s
    | cons x l => cases r with
      | nil =>
        have := hr.nil_iff.mpr rfl
        subst this
        rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h.2; omega)]
        exact z s
      | cons y r =>
        obtain ⟨h1, z1, k1⟩ := hl.ascii
        obtain ⟨h2, z2, k2⟩ := hr.ascii
        simp only [List.length_cons] at hf
        have add : ∀ s : UInt64, (if x = y then s else s + 1) + UInt64.ofNat (diffs l r) = s + UInt64.ofNat (diffs (x :: l) (y :: r)) := by
          intro s; simp only [diffs]; split
          · simp
          · rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
        rw [dite_eq_left ⟨h1, h2⟩]
        simp only at z1 k1 z2 k2 ⊢
        generalize ez : a.uget p _ = z at z1 k1 ⊢
        generalize ew : b.uget q _ = w at z2 k2 ⊢
        split
        · rename_i hh
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          obtain ⟨c1, s1⟩ := k1 hh.1
          obtain ⟨c2, s2⟩ := k2 hh.2
          have : (z = w) = (x = y) := by
            rw [← c1, ← c2]
            refine propext ⟨fun k => by rw [k], fun k => ?_⟩
            have inj : ∀ i j : Fin 128, Char.ofUInt8 (UInt8.ofNat i.val) = Char.ofUInt8 (UInt8.ofNat j.val) → i = j := by decide +kernel
            have l1 : z.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hh.1
            have l2 : w.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hh.2
            have := inj ⟨z.toNat, l1⟩ ⟨w.toNat, l2⟩ (by simpa using k)
            exact UInt8.toNat_inj.mp (Fin.mk.inj this)
          simp only [this]
          rw [ih _ _ _ l r s1 s2 (by omega)]; exact add s
        · have c1 : (if z < 0x80 then Char.ofUInt8 z else charU a p pe ha) = x := by
            split
            · rename_i hh; exact (k1 hh).1
            · rename_i hh; exact hl.char (by rw [← z1]; exact hh)
          have c2 : (if w < 0x80 then Char.ofUInt8 w else charU b q qe hb) = y := by
            split
            · rename_i hh; exact (k2 hh).1
            · rename_i hh; exact hr.char (by rw [← z2]; exact hh)
          simp only [c1, c2]
          rw [ih _ _ _ l r hl.next hr.next (by omega)]; exact add s

/-! ## Jaro-Winkler -/

/-- Um caractere de `a` combina com outro igual de `b` a no máximo tantas posições. -/
def jaroWindow (la lb : Nat) : Nat := max la lb / 2 - 1

/-- Cada elemento de `a`, em ordem, fica com o primeiro igual de `b` que ainda está livre e a no máximo `w` posições.
`used` são as posições de `b` já tomadas. Dá os elementos de `a` que acharam par, e as posições tomadas. -/
def jaroPairs (w : Nat) (b : List Nat) : List Nat → Nat → List Nat → List Nat × List Nat
  | [], _, used => ([], used)
  | x :: a, i, used =>
    match (List.range' (i - w) (i + w + 1 - (i - w))).find? (fun j => b[j]? == some x && !used.contains j) with
    | some j => let r := jaroPairs w b a (i + 1) (j :: used); (x :: r.1, r.2)
    | none => jaroPairs w b a (i + 1) used

/-- Quantos pares há, e quantas vezes o `k`-ésimo par de um lado é diferente do `k`-ésimo do outro. -/
def jaroCount (a b : List Nat) : Nat × Nat :=
  let r := jaroPairs (jaroWindow a.length b.length) b a 0 []
  (r.1.length, diffs r.1 (b.zipIdx.filterMap fun (y, j) => if r.2.contains j then some y else none))

/-- A conta final: `m` pares, `t` fora de ordem, `p` caracteres do começo em comum. O bônus do começo conta até 4 caracteres, e só
quando o Jaro passa de 0,7. -/
def jaroScore (la lb m t p : Nat) : Float :=
  if la = 0 ∧ lb = 0 then 1
  else if m = 0 then 0
  else
    let s := (toF m / toF la + toF m / toF lb + toF (m - t / 2) / toF m) / 3
    if 0.7 < s then s + toF (min p 4) * 0.1 * (1 - s) else s

/-- Similaridade de Jaro-Winkler, entre 0 e 1, sobre os códigos dos caracteres. -/
def jaroWinklerList (a b : List Nat) : Float :=
  let r := jaroCount a b
  jaroScore a.length b.length r.1 r.2 (prefixLen a b)

/-- Marca de posição tomada: não é código de caractere. -/
def gone : Nat := 2 ^ 32

/-- O primeiro `x` de `m`, nas `n` posições a partir de `j`; `m.size` se não há. -/
def findGo (m : Array Nat) (x : Nat) (j : Nat) : Nat → Nat
  | 0 => m.size
  | n + 1 => if h : j < m.size then if m[j] == x then j else findGo m x (j + 1) n else m.size

/-- `m` é `b` com as posições de `used` marcadas. -/
def Marks (b : List Nat) (used : List Nat) (m : Array Nat) : Prop :=
  m.size = b.length ∧ ∀ j (h : j < m.size), some m[j] = if used.contains j then some gone else b[j]?

theorem findGo_ok {b used : List Nat} {m : Array Nat} (hm : Marks b used m) {x : Nat} (hx : x ≠ gone) (n j : Nat) :
    match (List.range' j n).find? (fun j => b[j]? == some x && !used.contains j) with
    | some i => findGo m x j n = i ∧ i < m.size
    | none => findGo m x j n = m.size := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.find?_cons, findGo]
    by_cases h : j < m.size
    · rw [dite_eq_left h]
      have k := hm.2 j h
      by_cases e : m[j] = x
      · have u : used.contains j = false := by
          cases u : used.contains j
          · rfl
          · rw [u] at k; simp only [ite_true, Option.some.injEq] at k; exact absurd (e.symm.trans k) hx
        rw [u] at k
        simp only [Bool.false_eq_true, ite_false] at k
        rw [← k, e, u]; simp [h]
      · have : (b[j]? == some x && !used.contains j) = false := by
          cases u : used.contains j
          · rw [u] at k; simp only [Bool.false_eq_true, ite_false] at k; rw [← k]; simp [e]
          · simp
        rw [this, ite_eq_right (by simpa using e)]; exact ih (j + 1)
    · rw [dite_eq_right h]
      have none_ : ∀ n j, m.size ≤ j → (List.range' j n).find? (fun j => b[j]? == some x && !used.contains j) = none := by
        intro n j hj
        rw [List.find?_eq_none]
        intro i hi
        have := (List.mem_range'_1.mp hi).1
        rw [List.getElem?_eq_none (by rw [← hm.1]; omega)]; simp
      have e1 : b[j]? = none := List.getElem?_eq_none (by rw [← hm.1]; omega)
      rw [e1]
      simp only [show ((none : Option Nat) == some x) = false from rfl, Bool.false_and]
      rw [none_ n (j + 1) (by omega)]; trivial

/-- Os pares, a partir da posição `i` de `a`. `o` recebe os elementos de `a` que acharam par. -/
def pairGo (a : Array Nat) (w : Nat) (m o : Array Nat) (i : Nat) : Array Nat × Array Nat :=
  if h : i < a.size then
    let x := a[i]
    let j := findGo m x (i - w) (i + w + 1 - (i - w))
    if h : j < m.size then pairGo a w (m.set j gone) (o.push x) (i + 1) else pairGo a w m o (i + 1)
  else (o, m)
termination_by a.size - i

theorem pairGo_ok {b : List Nat} (a : Array Nat) (w : Nat) (ha : ∀ x ∈ a.toList, x ≠ gone) (m o : Array Nat) (i : Nat) (used : List Nat) (hm : Marks b used m) :
    let r := jaroPairs w b (a.toList.drop i) i used
    (pairGo a w m o i).1.toList = o.toList ++ r.1 ∧ Marks b r.2 (pairGo a w m o i).2 := by
  induction m, o, i using pairGo.induct (a := a) (w := w) generalizing used with
  | case1 m o i h x j hj ih =>
    have f := findGo_ok hm (ha x (by simp [x])) (i + w + 1 - (i - w)) (i - w)
    rw [pairGo, dite_eq_left h]
    simp only
    rw [dite_eq_left hj, List.drop_eq_getElem_cons (by simpa using h), jaroPairs, Array.getElem_toList]
    split at f
    · rename_i j' e
      have ej : j = j' := f.1
      subst ej
      have hm' : Marks b (j :: used) (m.set j gone) := by
        refine ⟨by rw [Array.size_set]; exact hm.1, fun t ht => ?_⟩
        rw [Array.size_set] at ht
        rw [Array.getElem_set, List.contains_cons]
        by_cases q : j = t
        · subst q; simp
        · have : (t == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm q)
          rw [ite_eq_right q, this, Bool.false_or]; exact hm.2 t ht
      have k := ih (j :: used) hm'
      rw [e]
      simp only at k ⊢
      exact ⟨by rw [k.1]; simp [x], k.2⟩
    · have : j = m.size := f
      omega
  | case2 m o i h x j hj ih =>
    have f := findGo_ok hm (ha x (by simp [x])) (i + w + 1 - (i - w)) (i - w)
    rw [pairGo, dite_eq_left h]
    simp only
    rw [dite_eq_right hj, List.drop_eq_getElem_cons (by simpa using h), jaroPairs, Array.getElem_toList]
    split at f
    · rename_i j' e
      have ej : j = j' := f.1
      omega
    · rename_i e
      rw [e]; exact ih used hm
  | case3 m o i h =>
    rw [pairGo, dite_eq_right h, List.drop_eq_nil_of_le (by simpa using h)]
    exact ⟨by simp [jaroPairs], hm⟩

/-- Compara os pares dos dois lados, em ordem: os de `b` são as posições marcadas em `m`. -/
def swapGo (b m o : Array Nat) (j k : Nat) (s : Nat) : Nat :=
  if h : j < b.size ∧ j < m.size then
    if m[j] == gone then
      if hk : k < o.size then swapGo b m o (j + 1) (k + 1) (if o[k] = b[j] then s else s + 1) else s
    else swapGo b m o (j + 1) k s
  else s
termination_by b.size - j

theorem swapGo_ok (b m o : Array Nat) (used : List Nat) (hm : Marks b.toList used m) (hb : ∀ x ∈ b.toList, x ≠ gone) (j k s : Nat) :
    swapGo b m o j k s = s + diffs (o.toList.drop k) (((b.toList.drop j).zipIdx j).filterMap fun (y, j) => if used.contains j then some y else none) := by
  have hs : m.size = b.size := by simpa using hm.1
  induction j, k, s using swapGo.induct (b := b) (m := m) (o := o) with
  | case1 j k s h hg hk ih =>
    have e := hm.2 j h.2
    rw [swapGo, dite_eq_left h, ite_eq_left hg, dite_eq_left hk]
    simp only [dite_eq_ite] at ih
    have u : used.contains j = true := by
      cases u : used.contains j
      · rw [u] at e
        simp only [Bool.false_eq_true, ite_false, List.getElem?_eq_getElem (show j < b.toList.length by simpa using h.1), Option.some.injEq, Array.getElem_toList] at e
        exact absurd ((e.symm.trans (eq_of_beq hg))) (hb _ (by simp))
      · rfl
    rw [ih, List.drop_eq_getElem_cons (l := b.toList) (i := j) (by simpa using h.1), List.zipIdx_cons, List.filterMap_cons]
    simp only [u, ite_true]
    rw [List.drop_eq_getElem_cons (l := o.toList) (i := k) (by simpa using hk)]
    simp only [diffs, Array.getElem_toList]
    split <;> omega
  | case2 j k s h hg hk =>
    rw [swapGo, dite_eq_left h, ite_eq_left hg, dite_eq_right hk, List.drop_eq_nil_of_le (as := o.toList) (by simpa using hk)]
    simp [diffs]
  | case3 j k s h hg ih =>
    have e := hm.2 j h.2
    rw [swapGo, dite_eq_left h, ite_eq_right hg]
    have u : used.contains j = false := by
      cases u : used.contains j
      · rfl
      · rw [u] at e; simp only [ite_true, Option.some.injEq] at e; exact absurd (beq_iff_eq.mpr e) hg
    rw [ih, List.drop_eq_getElem_cons (l := b.toList) (i := j) (by simpa using h.1), List.zipIdx_cons, List.filterMap_cons]
    simp only [u, Bool.false_eq_true, ite_false]
  | case4 j k s h =>
    rw [swapGo, dite_eq_right h, List.drop_eq_nil_of_le (as := b.toList) (by simp; omega)]
    cases o.toList.drop k <;> simp [diffs]

/-- O começo em comum, até 4. -/
def headGo (a b : Array Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => if h : i < a.size ∧ i < b.size then if a[i] = b[i] then headGo a b (i + 1) n else i else i

theorem headGo_ok (a b : Array Nat) (n i : Nat) : headGo a b i n = i + min (prefixLen (a.toList.drop i) (b.toList.drop i)) n := by
  induction n generalizing i with
  | zero => simp [headGo]
  | succ n ih =>
    unfold headGo
    split
    · rename_i h
      rw [List.drop_eq_getElem_cons (l := a.toList) (i := i) (by simpa using h.1), List.drop_eq_getElem_cons (l := b.toList) (i := i) (by simpa using h.2)]
      simp only [prefixLen, Array.getElem_toList]
      split
      · rw [ih]; omega
      · simp
    · rename_i h
      have : prefixLen (a.toList.drop i) (b.toList.drop i) = 0 := by
        by_cases k : i < a.size
        · rw [List.drop_eq_nil_of_le (as := b.toList) (by simp; omega)]; cases a.toList.drop i <;> rfl
        · rw [List.drop_eq_nil_of_le (as := a.toList) (by simp; omega)]; simp [prefixLen]
      omega

/-- `jaroWinklerList`, com os códigos em `Array`. -/
def jaroWinklerA (a b : Array Nat) : Float :=
  let r := pairGo a (jaroWindow a.size b.size) b (Array.emptyWithCapacity a.size) 0
  jaroScore a.size b.size r.1.size (swapGo b r.2 r.1 0 0 0) (headGo a b 0 4)

theorem jaroWinklerA_ok {a b : Array Nat} (ha : ∀ x ∈ a.toList, x ≠ gone) (hb : ∀ x ∈ b.toList, x ≠ gone) :
    jaroWinklerA a b = jaroWinklerList a.toList b.toList := by
  have h0 : Marks b.toList [] b := ⟨by simp, fun j h => by simp [List.getElem?_eq_getElem (show j < b.toList.length by simpa using h)]⟩
  obtain ⟨h1, h2⟩ := pairGo_ok a (jaroWindow a.size b.size) ha b (Array.emptyWithCapacity a.size) 0 [] h0
  have h3 := swapGo_ok b _ (pairGo a (jaroWindow a.size b.size) b (Array.emptyWithCapacity a.size) 0).1 _ h2 hb 0 0 0
  have h4 := headGo_ok a b 4 0
  simp only [List.drop_zero, Nat.zero_add] at h1 h3 h4
  have h5 : (pairGo a (jaroWindow a.size b.size) b (Array.emptyWithCapacity a.size) 0).1.size = (jaroPairs (jaroWindow a.size b.size) b.toList a.toList 0 []).1.length := by
    rw [← Array.length_toList, h1]; simp
  have h6 : ∀ la lb m t p, jaroScore la lb m t (min p 4) = jaroScore la lb m t p := by
    intro la lb m t p; unfold jaroScore; rw [Nat.min_assoc, Nat.min_self]
  unfold jaroWinklerA jaroWinklerList jaroCount
  simp only
  rw [h3, h4, h5, h6, h1]
  simp

end Tabulean.Text
