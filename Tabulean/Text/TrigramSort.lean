import Tabulean.Text.Trigram
import Tabulean.Text.Span

/-! # Os trigramas em ordem

Cada trigrama vira um número de 63 bits (`triCode`), que o Lean guarda sem alocar. `triU` lê os de um texto nos bytes, `sortCodes` os
põe em ordem, e `mergeGo` percorre dois textos em ordem, um trigrama distinto por vez, com as duas contagens (`Runs`). -/

namespace Tabulean.Text
open Utf8

/-! ## Códigos -/

/-- O número de um trigrama: 21 bits por caractere. -/
def triCode : List Char → Nat
  | [a, b, c] => (a.toNat * 2 ^ 21 + b.toNat) * 2 ^ 21 + c.toNat
  | _ => 0

theorem char_lt (c : Char) : c.toNat < 2 ^ 21 - 1 := by
  have h : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  omega

theorem triCode_inj {g h : List Char} (hg : g.length = 3) (hh : h.length = 3) (e : triCode g = triCode h) : g = h := by
  match g, h, hg, hh with
  | [a, b, c], [x, y, z], _, _ =>
    simp only [triCode] at e
    have := char_lt a; have := char_lt b; have := char_lt c; have := char_lt x; have := char_lt y; have := char_lt z
    have e1 : a.toNat = x.toNat := by omega
    have e2 : b.toNat = y.toNat := by omega
    have e3 : c.toNat = z.toNat := by omega
    rw [Char.toNat_inj.mp e1, Char.toNat_inj.mp e2, Char.toNat_inj.mp e3]

theorem triCode_lt (g : List Char) : triCode g < 2 ^ 63 - 1 := by
  unfold triCode
  split
  · rename_i a b c; have := char_lt a; have := char_lt b; have := char_lt c; omega
  · decide

/-- Os códigos dos trigramas de um texto, em ordem de aparição. -/
def triCodes (l : List Char) : List Nat := (trigrams l).map triCode

theorem triCodes_inj (a b : List Char) : ∀ x ∈ trigrams a, ∀ y ∈ trigrams b, triCode x = triCode y → x = y :=
  fun _ hx _ hy => triCode_inj (mem_trigrams_length hx) (mem_trigrams_length hy)

/-- Os três últimos caracteres, dados os anteriores e o próximo. -/
@[inline] def roll (w c : UInt64) : UInt64 := (w &&& 0x3FFFFFFFFFF) * 0x200000 + c

theorem roll_toNat (w c : UInt64) (h : c.toNat < 2 ^ 21) : (roll w c).toNat = w.toNat % 2 ^ 42 * 2 ^ 21 + c.toNat := by
  unfold roll
  have : (w &&& 0x3FFFFFFFFFF).toNat = w.toNat % 2 ^ 42 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 42
  rw [UInt64.toNat_add, UInt64.toNat_mul, this, show (0x200000 : UInt64).toNat = 2 ^ 21 from rfl]
  omega

/-- A saída de `triGo`, nos caracteres. -/
def triC (w : UInt64) (k : Nat) : List Char → List UInt64
  | [] => []
  | c :: l => let w' := roll w c.val.toUInt64; (if 2 ≤ k then [w'] else []) ++ triC w' (k + 1) l

theorem val64 (c : Char) : c.val.toUInt64.toNat = c.toNat := UInt32.toNat_toUInt64 _

theorem triC_two (a b : Char) (w : UInt64) (k : Nat) (hk : 2 ≤ k) (hw : w.toNat % 2 ^ 42 = a.toNat * 2 ^ 21 + b.toNat) (l : List Char) :
    (triC w k l).map UInt64.toNat = triCodes (a :: b :: l) := by
  induction l generalizing a b w k with
  | nil => rfl
  | cons c l ih =>
    have hc := char_lt c; have hb := char_lt b
    have e := roll_toNat w c.val.toUInt64 (by rw [val64]; omega)
    rw [val64, hw] at e
    simp only [triC]
    rw [ite_eq_left hk, List.map_append, ih b c _ _ (by omega) (by rw [e]; omega), List.map_cons, e]
    rfl

theorem triC_eq (l : List Char) : (triC 0 0 l).map UInt64.toNat = triCodes l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: l =>
    have ha := char_lt a; have hb := char_lt b
    have e := roll_toNat 0 a.val.toUInt64 (by rw [val64]; omega)
    have e' := roll_toNat (roll 0 a.val.toUInt64) b.val.toUInt64 (by rw [val64]; omega)
    rw [val64] at e e'
    simp only [triC]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), List.nil_append, List.nil_append]
    exact triC_two a b _ _ (by decide) (by rw [e', e]; simp; omega) l

/-- A saída de `triGo`, nos bytes. -/
def triL (w : UInt64) (k : Nat) : List UInt8 → List UInt64
  | [] => []
  | z :: t =>
    if z < 0x80 then let w' := roll w z.toUInt64; (if 2 ≤ k then [w'] else []) ++ triL w' (k + 1) t
    else if first z then
      let w' := roll w (decChar z (t.getD 0 0) (t.getD 1 0) (t.getD 2 0)).val.toUInt64
      (if 2 ≤ k then [w'] else []) ++ triL w' (k + 1) t
    else triL w k t

theorem triL_skip (w : UInt64) (k : Nat) (t r : List UInt8) (h : ∀ y ∈ t, first y = false) : triL w k (t ++ r) = triL w k r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [List.cons_append, triL, ite_eq_right (fun k => by rw [first_of_lt k] at hy; cases hy), hy]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem triL_enc (w : UInt64) (k : Nat) (l : List Char) : triL w k (enc l) = triC w k l := by
  induction l generalizing w k with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, e, hz, ht⟩ := char_bytes c
    rw [enc_cons, e, List.cons_append, triL]
    by_cases h : z < 0x80
    · obtain ⟨rfl, i, rfl⟩ := enc_ascii c z t e h
      have ez : z.toUInt64 = (Char.ofNat i.val).val.toUInt64 := by
        have : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] ∧ (UInt8.ofNat k.val).toUInt64 = (Char.ofNat k.val).val.toUInt64 := by
          decide +kernel
        rw [(this i).1] at e; cases e; exact (this i).2
      rw [ite_eq_left h, ez, List.nil_append]
      simp only [triC, ih]
    · rw [ite_eq_right h, ite_eq_left hz, decChar_enc c z t _ e h]
      simp only [triC, triL_skip _ _ t _ ht, ih]

/-- Passa por `f`, em ordem, os códigos dos trigramas de `d[p, e)`. `w` tem os últimos caracteres, e `k` quantos já passaram. -/
@[specialize] def triFold {σ : Type} (f : σ → UInt64 → σ) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (w : UInt64) (k : Nat) (o : σ) : σ :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then
      let w' := roll w z.toUInt64
      triFold f d e he (p + 1) w' (k + 1) (if 2 ≤ k then f o w' else o)
    else if first z then
      let q := p.toNat
      let w' := roll w (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))).val.toUInt64
      triFold f d e he (p + 1) w' (k + 1) (if 2 ≤ k then f o w' else o)
    else triFold f d e he (p + 1) w k o
  else o
termination_by e.toNat - p.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ p e h]; omega)

theorem triFold_eq {σ : Type} (f : σ → UInt64 → σ) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (w : UInt64) (k : Nat) (o : σ) :
    triFold f d e he p w k o = (triL w k (bs d p.toNat e.toNat)).foldl f o := by
  have hb : ∀ p : USize, ∀ h : p < e, bs d p.toNat e.toNat = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he) :: bs d (p + 1).toNat e.toNat := by
    intro p h; rw [usize_toNat_succ p e h]; exact bs_cons (USize.lt_iff_toNat_lt.mp h) he
  have q : ∀ p : USize, ∀ h : p < e, ∀ k, byteOr0 d e he (p.toNat + (k + 1)) = (bs d (p + 1).toNat e.toNat).getD k 0 := by
    intro p h k
    rw [← byteOr0_eq d e he, usize_toNat_succ p e h]; congr 1; omega
  have pb : ∀ (o : σ) (k : Nat) (x : UInt64), (if 2 ≤ k then f o x else o) = (if 2 ≤ k then [x] else []).foldl f o := by
    intro o k x; split <;> rfl
  induction p, w, k, o using triFold.induct (f := f) (d := d) (e := e) (he := he) with
  | case1 p w k o h z hz w' ih =>
    rw [triFold, dite_eq_left h]; simp only
    simp only [dite_eq_ite] at ih
    rw [ite_eq_left hz, ih, pb, hb p h, triL, ite_eq_left hz, List.foldl_append]
  | case2 p w k o h z hz hf r w' ih =>
    rw [triFold, dite_eq_left h]; simp only
    simp only [dite_eq_ite] at ih
    rw [ite_eq_right hz, ite_eq_left hf, ih, pb, hb p h, triL, ite_eq_right hz, ite_eq_left hf, ← q p h 0, ← q p h 1, ← q p h 2, List.foldl_append]
  | case3 p w k o h z hz hf ih =>
    rw [triFold, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_right hf, ih, hb p h, triL, ite_eq_right hz, ite_eq_right hf]
  | case4 p w k o h =>
    rw [triFold, dite_eq_right h, bs_nil (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]; rfl

/-- Os códigos dos trigramas, em 64 bits. -/
def codes64 (l : List Char) : List UInt64 := triC 0 0 l

theorem codes64_eq (l : List Char) : (codes64 l).map UInt64.toNat = triCodes l := triC_eq l

theorem Span.triFold {σ : Type} {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) (f : σ → UInt64 → σ) (o : σ) :
    Text.triFold f d e h.size p 0 0 o = (codes64 l).foldl f o := by
  rw [triFold_eq, ← h.enc, triL_enc]; rfl

/-- Acrescenta a `o` os códigos dos trigramas de `d[p, e)`. -/
def triGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (o : Array Nat) : Array Nat := triFold (fun o x => o.push x.toNat) d e he p 0 0 o

theorem toList_triGo {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) (o : Array Nat) :
    (triGo d e h.size p o).toList = o.toList ++ triCodes l := by
  unfold triGo
  rw [h.triFold, ← codes64_eq]
  generalize codes64 l = u
  induction u generalizing o with
  | nil => simp
  | cons x u ih => rw [List.foldl_cons, ih]; simp

/-! ## Em ordem -/

/-- Crescente, com repetição. -/
abbrev Up (l : List Nat) : Prop := l.Pairwise (· ≤ ·)

/-- Desce o elemento `j` até o lugar dele. -/
def sink (a : Array Nat) (j : Nat) (hj : j < a.size) : Array Nat :=
  match j with
  | 0 => a
  | j + 1 => if a[j + 1] < a[j] then sink (a.swap (j + 1) j) j (by rw [Array.size_swap]; omega) else a

theorem sink_perm (a : Array Nat) (j : Nat) (hj : j < a.size) : (sink a j hj).toList.Perm a.toList := by
  induction j generalizing a with
  | zero => exact .refl _
  | succ j ih =>
    unfold sink
    split
    · exact (ih _ _).trans (Array.perm_iff_toList_perm.mp (Array.swap_perm ..))
    · exact .refl _

theorem sink_size (a : Array Nat) (j : Nat) (hj : j < a.size) : (sink a j hj).size = a.size := by
  have := (sink_perm a j hj).length_eq; simpa using this

theorem sink_rest (a : Array Nat) (j : Nat) (hj : j < a.size) (y : Nat) (h : j < y) (hy : y < a.size) :
    (sink a j hj)[y]'(by rw [sink_size]; exact hy) = a[y] := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    unfold sink
    split
    · rw [ih _ _ (by omega) (by rw [Array.size_swap]; exact hy), Array.getElem_swap, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rfl

/-- As posições antes de `m` estão em ordem. -/
def SortedTo (a : Array Nat) (m : Nat) : Prop := ∀ x y (_ : x < y) (_ : y < m) (hy : y < a.size), a[x] ≤ a[y]

theorem sink_up (a : Array Nat) (m j : Nat) (hj : j < a.size)
    (h1 : ∀ x y (_ : x < y) (_ : y < m) (hy : y < a.size), x ≠ j → y ≠ j → a[x] ≤ a[y]) (h2 : ∀ y (_ : j < y) (_ : y < m) (hy : y < a.size), a[j] ≤ a[y]) :
    SortedTo (sink a j hj) m := by
  induction j generalizing a with
  | zero =>
    intro x y hxy hm hy
    unfold sink at hy ⊢
    by_cases e : x = 0
    · subst e; exact h2 y hxy hm hy
    · exact h1 x y hxy hm hy e (by omega)
  | succ j ih =>
    unfold sink
    split
    · rename_i hlt
      refine ih _ _ (fun x y hxy hm hy hx hy' => ?_) (fun y hy hm hy' => ?_)
      · rw [Array.size_swap] at hy
        simp only [Array.getElem_swap]
        rw [ite_eq_right hx, ite_eq_right hy']
        by_cases e1 : x = j + 1
        · subst e1; rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact h1 j y (by omega) hm hy (by omega) (by omega)
        · rw [ite_eq_right e1]
          by_cases e2 : y = j + 1
          · subst e2; rw [ite_eq_left rfl]; exact h1 x j (by omega) (by omega) (by omega) e1 (by omega)
          · rw [ite_eq_right e2]; exact h1 x y hxy hm hy e1 e2
      · rw [Array.size_swap] at hy'
        simp only [Array.getElem_swap]
        rw [ite_eq_right (by omega)]
        simp only [ite_true]
        by_cases e1 : y = j + 1
        · subst e1; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right e1, ite_eq_right (by omega)]; exact h2 y (by omega) hm hy'
    · rename_i hge
      intro x y hxy hm hy
      by_cases e1 : x = j + 1
      · subst e1; exact h2 y hxy hm hy
      · by_cases e2 : y = j + 1
        · subst e2
          by_cases e3 : x = j
          · subst e3; omega
          · have := h1 x j (by omega) (by omega) (by omega) e1 (by omega); omega
        · exact h1 x y hxy hm hy e1 e2

/-- Ordena por inserção, a partir da posição `j`. -/
def insertGo (a : Array Nat) (j : Nat) : Nat → Array Nat
  | 0 => a
  | f + 1 => if h : j < a.size then insertGo (sink a j h) (j + 1) f else a

theorem insertGo_ok (a : Array Nat) (j f : Nat) (hf : a.size ≤ j + f) (h : SortedTo a j) : (insertGo a j f).toList.Perm a.toList ∧ Up (insertGo a j f).toList := by
  have done : ∀ (a : Array Nat) (j : Nat), a.size ≤ j → SortedTo a j → Up a.toList := by
    intro a j hj h
    rw [Up, List.pairwise_iff_getElem]
    intro x y hx hy hxy
    simp only [Array.length_toList] at hx hy
    simpa using h x y hxy (by omega) hy
  induction f generalizing a j with
  | zero => exact ⟨.refl _, done a j hf h⟩
  | succ f ih =>
    unfold insertGo
    split
    · rename_i hj
      have k := ih (sink a j hj) (j + 1) (by rw [sink_size]; omega)
        (sink_up a (j + 1) j hj (fun x y hxy hm hy hx hy' => h x y hxy (by omega) hy) (fun y h1 h2 _ => by omega))
      exact ⟨k.1.trans (sink_perm ..), k.2⟩
    · exact ⟨.refl _, done a j (by omega) h⟩

/-- Junta em `o` duas listas em ordem, a partir das posições `i` e `j`. O número é o limite de passos. -/
def joinGo (a b : Array Nat) (i j : Nat) (o : Array Nat) : Nat → Array Nat
  | 0 => o
  | n + 1 =>
    if h : i < a.size then
      if k : j < b.size then
        if a[i] ≤ b[j] then joinGo a b (i + 1) j (o.push a[i]) n else joinGo a b i (j + 1) (o.push b[j]) n
      else joinGo a b (i + 1) j (o.push a[i]) n
    else if k : j < b.size then joinGo a b i (j + 1) (o.push b[j]) n
    else o

theorem joinGo_ok (a b : Array Nat) (i j : Nat) (o : Array Nat) (n : Nat) (hn : a.size - i + (b.size - j) ≤ n) :
    (joinGo a b i j o n).toList = o.toList ++ List.merge (a.toList.drop i) (b.toList.drop j) (fun x y => decide (x ≤ y)) := by
  have da : ∀ i, a.size ≤ i → a.toList.drop i = [] := fun i h => List.drop_eq_nil_of_le (by simpa using h)
  have db : ∀ j, b.size ≤ j → b.toList.drop j = [] := fun j h => List.drop_eq_nil_of_le (by simpa using h)
  have ca : ∀ i (h : i < a.size), a.toList.drop i = a[i] :: a.toList.drop (i + 1) := fun i h => by
    rw [List.drop_eq_getElem_cons (by simpa using h), Array.getElem_toList]
  have cb : ∀ j (h : j < b.size), b.toList.drop j = b[j] :: b.toList.drop (j + 1) := fun j h => by
    rw [List.drop_eq_getElem_cons (by simpa using h), Array.getElem_toList]
  induction n generalizing i j o with
  | zero => rw [da i (by omega), db j (by omega)]; simp [joinGo]
  | succ n ih =>
    unfold joinGo
    split
    · rename_i h
      split
      · rename_i k
        rw [ca i h, cb j k, List.merge]
        simp only [decide_eq_true_eq]
        split
        · rw [ih _ _ _ (by omega), cb j k]; simp
        · rw [ih _ _ _ (by omega), ca i h]; simp
      · rename_i k
        rw [ih _ _ _ (by omega), db j (by omega), ca i h]; simp
    · rename_i h
      split
      · rename_i k
        rw [ih _ _ _ (by omega), da i (by omega), cb j k]; simp
      · rw [da i (by omega), db j (by omega)]; simp

/-- Os mesmos números, em ordem: por inserção até 32, e daí em diante pela metade. O número é o limite de divisões. -/
def sortGo : Nat → Array Nat → Array Nat
  | 0, a => a.mergeSort
  | f + 1, a =>
    if a.size ≤ 32 then insertGo a 1 a.size
    else
      let h := a.size / 2
      let x := sortGo f (a.extract 0 h)
      let y := sortGo f (a.extract h a.size)
      joinGo x y 0 0 (Array.emptyWithCapacity a.size) (x.size + y.size)

def sortCodes (a : Array Nat) : Array Nat := sortGo 64 a

theorem sortGo_ok (f : Nat) (a : Array Nat) : (sortGo f a).toList.Perm a.toList ∧ Up (sortGo f a).toList := by
  induction f generalizing a with
  | zero =>
    refine ⟨Array.perm_iff_toList_perm.mp (Array.mergeSort_perm ..), ?_⟩
    rw [sortGo, Array.toList_mergeSort]
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) a.toList
    exact this.imp (fun h => of_decide_eq_true h)
  | succ f ih =>
    unfold sortGo
    split
    · exact insertGo_ok a 1 _ (by omega) (fun x y _ _ _ => by omega)
    · simp only
      obtain ⟨p1, u1⟩ := ih (a.extract 0 (a.size / 2))
      obtain ⟨p2, u2⟩ := ih (a.extract (a.size / 2) a.size)
      rw [joinGo_ok _ _ _ _ _ _ (by omega), List.drop_zero, List.drop_zero]
      refine ⟨?_, ?_⟩
      · refine (List.merge_perm_append ..).trans ((p1.append p2).trans ?_)
        rw [← Array.toList_append, Array.extract_append_extract]
        simp [Nat.max_eq_right (Nat.div_le_self a.size 2)]
      · have := List.pairwise_merge (le := fun a b : Nat => decide (a ≤ b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
          (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _ _ (u1.imp decide_eq_true) (u2.imp decide_eq_true)
        exact this.imp (fun h => of_decide_eq_true h)

theorem sortCodes_ok (a : Array Nat) : (sortCodes a).toList.Perm a.toList ∧ Up (sortCodes a).toList := sortGo_ok 64 a

/-! ## Dois textos de uma vez -/

/-- As duas listas, um valor distinto por vez: `rs` tem as contagens de cada valor em `u` e em `v`. -/
inductive Runs : List Nat → List Nat → List (Nat × Nat) → Prop
  | nil : Runs [] [] []
  | cons (x r s : Nat) {u v : List Nat} {rs : List (Nat × Nat)} (h : 0 < r + s) (hu : x ∉ u) (hv : x ∉ v) (t : Runs u v rs) :
      Runs (List.replicate r x ++ u) (List.replicate s x ++ v) ((r, s) :: rs)

/-- A posição depois dos `x` que começam em `i`. -/
def skipGo (a : Array Nat) (x : Nat) (i : Nat) : Nat :=
  if h : i < a.size then if a[i] == x then skipGo a x (i + 1) else i else i
termination_by a.size - i

theorem skipGo_ok (a : Array Nat) (x i : Nat) (hi : i ≤ a.size) : i ≤ skipGo a x i ∧ skipGo a x i ≤ a.size ∧
    a.toList.drop i = List.replicate (skipGo a x i - i) x ++ a.toList.drop (skipGo a x i) ∧ ∀ h : skipGo a x i < a.size, a[skipGo a x i] ≠ x := by
  induction i using skipGo.induct (a := a) (x := x) with
  | case1 i h e ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    rw [skipGo, dite_eq_left h, ite_eq_left e]
    refine ⟨by omega, h2, ?_, h4⟩
    rw [List.drop_eq_getElem_cons (by simpa using h), h3, show skipGo a x (i + 1) - i = (skipGo a x (i + 1) - (i + 1)) + 1 by omega, List.replicate_succ, List.cons_append]
    congr 1; simpa using e
  | case2 i h e =>
    rw [skipGo, dite_eq_left h, ite_eq_right e]
    exact ⟨Nat.le_refl _, hi, by simp, fun _ => by simpa using e⟩
  | case3 i h =>
    rw [skipGo, dite_eq_right h]
    exact ⟨Nat.le_refl _, hi, by simp, fun k => absurd k h⟩

/-- Maior que todo código. -/
def last : Nat := 2 ^ 63 - 1

/-- Percorre as duas listas em ordem; `f` recebe as contagens de cada valor distinto. -/
@[specialize] def mergeGo {σ : Type} (f : σ → Nat → Nat → σ) (a b : Array Nat) (i j : Nat) (s : σ) : Nat → σ
  | 0 => s
  | n + 1 =>
    if i < a.size ∨ j < b.size then
      let y := if h : i < a.size then a[i] else last
      let z := if h : j < b.size then b[j] else last
      let x := if y ≤ z then y else z
      let i' := if y ≤ z then skipGo a x (i + 1) else i
      let j' := if z ≤ y then skipGo b x (j + 1) else j
      mergeGo f a b i' j' (f s (i' - i) (j' - j)) n
    else s

theorem mergeGo_ok {σ : Type} (f : σ → Nat → Nat → σ) (a b : Array Nat) (ha : Up a.toList) (hb : Up b.toList) (la : ∀ x ∈ a.toList, x < last)
    (lb : ∀ x ∈ b.toList, x < last) (i j : Nat) (hi : i ≤ a.size) (hj : j ≤ b.size) (s : σ) (n : Nat) (hn : a.size - i + (b.size - j) ≤ n) :
    ∃ rs, Runs (a.toList.drop i) (b.toList.drop j) rs ∧ mergeGo f a b i j s n = rs.foldl (fun s r => f s r.1 r.2) s := by
  have fin : ∀ (i j : Nat), a.size ≤ i → b.size ≤ j → Runs (a.toList.drop i) (b.toList.drop j) [] := by
    intro i j h1 h2
    rw [List.drop_eq_nil_of_le (by simpa using h1), List.drop_eq_nil_of_le (by simpa using h2)]; exact .nil
  -- um lado: `y` é o primeiro valor, ou `last`, e `x ≤ y`
  have side : ∀ (a : Array Nat), Up a.toList → (∀ x ∈ a.toList, x < last) → ∀ (i x : Nat), i ≤ a.size → ∀ y, y = (if h : i < a.size then a[i] else last) →
      x ≤ y → ∀ i', i' = (if y ≤ x then skipGo a x (i + 1) else i) → x < last →
        i ≤ i' ∧ i' ≤ a.size ∧ (y ≤ x → i < i') ∧ a.toList.drop i = List.replicate (i' - i) x ++ a.toList.drop i' ∧ x ∉ a.toList.drop i' := by
    intro a ha la i x hi y ey hxy i' ei hx
    have rest : ∀ t, t ≤ a.size → (∀ h : t < a.size, x < a[t]) → x ∉ a.toList.drop t := by
      intro t ht h hm
      obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hm
      rw [List.getElem_drop] at e
      simp only [List.length_drop, Array.length_toList] at hk
      have h1 := h (by omega)
      have h2 : a[t] ≤ a[t + k] := by
        by_cases e0 : k = 0
        · subst e0; exact Nat.le_refl _
        · have := List.pairwise_iff_getElem.mp ha t (t + k) (by simp; omega) (by simp; omega) (by omega); simpa using this
      simp only [Array.getElem_toList] at e
      omega
    by_cases h : i < a.size
    · rw [dite_eq_left h] at ey
      by_cases e : y ≤ x
      · rw [ite_eq_left e] at ei
        have exy : a[i] = x := by omega
        obtain ⟨h1, h2, h3, h4⟩ := skipGo_ok a x (i + 1) h
        subst ei
        refine ⟨by omega, h2, fun _ => by omega, ?_, rest _ h2 fun hk => ?_⟩
        · rw [List.drop_eq_getElem_cons (by simpa using h), h3, show skipGo a x (i + 1) - i = (skipGo a x (i + 1) - (i + 1)) + 1 by omega, List.replicate_succ, List.cons_append]
          congr 1
        · have := List.pairwise_iff_getElem.mp ha i (skipGo a x (i + 1)) (by simp; omega) (by simp; omega) (by omega)
          simp only [Array.getElem_toList] at this
          have := h4 hk; omega
      · rw [ite_eq_right e] at ei
        subst ei
        exact ⟨Nat.le_refl _, hi, fun k => absurd k e, by simp, rest _ hi fun _ => by omega⟩
    · rw [dite_eq_right h] at ey
      rw [ite_eq_right (by omega)] at ei
      subst ei
      exact ⟨Nat.le_refl _, hi, fun _ => by omega, by simp, rest _ hi fun k => absurd k h⟩
  induction n generalizing i j s with
  | zero => exact ⟨[], fin i j (by omega) (by omega), rfl⟩
  | succ n ih =>
    unfold mergeGo
    split
    · rename_i h
      simp only
      generalize ey : (if h : i < a.size then a[i] else last) = y
      generalize ez : (if h : j < b.size then b[j] else last) = z
      generalize ex : (if y ≤ z then y else z) = x
      have hx : x < last := by
        have l1 : ∀ h : i < a.size, a[i] < last := fun h => la _ (by simp)
        have l2 : ∀ h : j < b.size, b[j] < last := fun h => lb _ (by simp)
        have l3 : y ≤ last := by rw [← ey]; split; exact Nat.le_of_lt (l1 _); exact Nat.le_refl _
        have l4 : z ≤ last := by rw [← ez]; split; exact Nat.le_of_lt (l2 _); exact Nat.le_refl _
        rcases h with h | h
        · rw [dite_eq_left h] at ey; have := l1 h; split at ex <;> omega
        · rw [dite_eq_left h] at ez; have := l2 h; split at ex <;> omega
      have hxy : x ≤ y ∧ x ≤ z ∧ ((y ≤ z) ↔ y ≤ x) ∧ ((z ≤ y) ↔ z ≤ x) ∧ (y ≤ x ∨ z ≤ x) := by split at ex <;> omega
      simp only [hxy.2.2.1, hxy.2.2.2.1]
      generalize ei : (if y ≤ x then skipGo a x (i + 1) else i) = i'
      generalize ej : (if z ≤ x then skipGo b x (j + 1) else j) = j'
      obtain ⟨a1, a2, a3, a4, a5⟩ := side a ha la i x hi y ey.symm hxy.1 i' ei.symm hx
      obtain ⟨b1, b2, b3, b4, b5⟩ := side b hb lb j x hj z ez.symm hxy.2.1 j' ej.symm hx
      have pos : i < i' ∨ j < j' := hxy.2.2.2.2.imp a3 b3
      obtain ⟨rs, r1, r2⟩ := ih i' j' a2 b2 (f s (i' - i) (j' - j)) (by omega)
      refine ⟨(i' - i, j' - j) :: rs, ?_, r2⟩
      rw [a4, b4]
      exact .cons x _ _ (by omega) a5 b5 r1
    · exact ⟨[], fin i j (by omega) (by omega), rfl⟩

/-! ## As somas -/

theorem dot_runs {u v : List Nat} {rs : List (Nat × Nat)} (h : Runs u v rs) :
    dotL u u = (rs.map fun r => r.1 * r.1).sum ∧ dotL u v = (rs.map fun r => r.1 * r.2).sum ∧ dotL v v = (rs.map fun r => r.2 * r.2).sum := by
  have split : ∀ (x r s : Nat) (u v : List Nat), x ∉ u → x ∉ v → dotL (List.replicate r x ++ u) (List.replicate s x ++ v) = r * s + dotL u v := by
    intro x r s u v hu hv
    unfold dotL
    rw [List.map_append, List.sum_append]
    congr 1
    · simp [List.count_append, List.count_eq_zero.mpr hv, List.map_replicate, List.sum_replicate_nat]
    · congr 1; apply List.map_congr_left; intro y hy
      have : y ≠ x := fun e => hu (e ▸ hy)
      rw [List.count_append, List.count_replicate]
      simp [Ne.symm this]
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x r s h hu hv t ih => simp only [split _ _ _ _ _ hu hu, split _ _ _ _ _ hu hv, split _ _ _ _ _ hv hv, ih, List.map_cons, List.sum_cons, and_self]

theorem card_runs {u v : List Nat} {rs : List (Nat × Nat)} (h : Runs u v rs) :
    common u v = (rs.map fun r => if 0 < r.1 ∧ 0 < r.2 then 1 else 0).sum ∧ card u + card v = rs.length + common u v := by
  have dup : ∀ (x r : Nat) (u : List Nat), x ∉ u → (List.replicate r x ++ u).eraseDups = (if 0 < r then [x] else []) ++ u.eraseDups := by
    intro x r u hu
    induction r with
    | zero => rfl
    | succ r ih =>
      have : (List.replicate r x ++ u).filter (fun b => !b == x) = u := by
        rw [List.filter_append, List.filter_eq_self.mpr (show ∀ y ∈ u, (!y == x) = true from fun y hy => by
          have : y ≠ x := by rintro rfl; exact hu hy
          simpa using this)]
        simp
      rw [List.replicate_succ, List.cons_append, List.eraseDups_cons, this]; simp
  have com : ∀ (x r s : Nat) (u v : List Nat), x ∉ u → x ∉ v →
      common (List.replicate r x ++ u) (List.replicate s x ++ v) = (if 0 < r ∧ 0 < s then 1 else 0) + common u v := by
    intro x r s u v hu hv
    unfold common
    rw [dup x r u hu, List.filter_append, List.length_append]
    congr 1
    · by_cases h1 : 0 < r <;> by_cases h2 : 0 < s <;> simp [h1, h2, hv, Nat.pos_iff_ne_zero.mp] <;> omega
    · congr 1; apply List.filter_congr; intro y hy
      have : y ≠ x := fun e => hu (e ▸ List.mem_eraseDups.mp hy)
      rw [Bool.eq_iff_iff]; simp [List.mem_replicate, this]
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons x r s h hu hv t ih =>
    rw [com x r s _ _ hu hv]
    unfold card at ih ⊢
    rw [dup x r _ hu, dup x s _ hv, List.map_cons, List.sum_cons, ← ih.1]
    refine ⟨rfl, ?_⟩
    simp only [List.length_append, List.length_cons]
    split <;> split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
