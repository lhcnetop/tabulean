import Tabulean.Buf

/-! # Trigramas: cosseno e Jaccard

Os trigramas de um texto são os seus trechos de três caracteres seguidos, com repetição: `"aaaa"` tem `aaa` duas vezes. Um texto com
menos de 3 caracteres não tem nenhum, e aí as medidas são nulas.

* **Cosseno**: o produto das contagens, `dot a b`, dividido por `√(dot a a · dot b b)`. Conta as repetições.
* **Jaccard**: os trigramas em comum divididos pelos que estão em algum dos dois, sem contar repetições.

As comparações com um limite `p / q` usam só inteiros (`cosGe`, `jaccGe`), sem arredondamento. -/

namespace Tabulean.Text

/-! ## Contagens -/

section
variable {α : Type}

theorem sum_map_add (l : List α) (f g : α → Nat) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := h a (List.mem_cons_self ..); have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_mul (l : List α) (k : Nat) (f : α → Nat) : (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_zero (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

variable [BEq α] [LawfulBEq α]

/-- O produto das contagens de duas listas: quantos pares de elementos iguais há. -/
def dotL (u v : List α) : Nat := (u.map fun x => v.count x).sum

theorem sum_single (S : List α) (hS : S.Nodup) (a : α) (f : α → Nat) : (S.map fun g => if a == g then f g else 0).sum = if S.contains a then f a else 0 := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    rw [List.nodup_cons] at hS
    simp only [List.map_cons, List.sum_cons, ih hS.2, List.contains_cons]
    by_cases h : a = b
    · subst h; simp [hS.1]
    · simp [h]

/-- Somar sobre a lista é somar sobre os elementos distintos, cada um vezes a sua contagem. -/
theorem sum_support (S : List α) (hS : S.Nodup) (u : List α) (hu : ∀ x ∈ u, x ∈ S) (f : α → Nat) :
    (u.map f).sum = (S.map fun g => u.count g * f g).sum := by
  induction u with
  | nil => simp [sum_map_zero]
  | cons a u ih =>
    have h1 := sum_single S hS a f
    rw [ite_eq_left (List.contains_iff_mem.mpr (hu a (List.mem_cons_self ..)))] at h1
    rw [List.map_cons, List.sum_cons, ih fun x hx => hu x (List.mem_cons_of_mem _ hx), ← h1, ← sum_map_add]
    congr 2; funext g
    rw [List.count_cons]
    by_cases h : a = g
    · subst h; simp [Nat.add_mul, Nat.add_comm]
    · simp [h]

theorem dot_support (S : List α) (hS : S.Nodup) (u v : List α) (hu : ∀ x ∈ u, x ∈ S) : dotL u v = (S.map fun g => u.count g * v.count g).sum :=
  sum_support S hS u hu _

theorem nodup_dups (l : List α) : l.eraseDups.Nodup := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have hl := List.length_filter_le (fun b => !b == a) l
      rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
      exact ⟨by simp, ih _ (by simp only [List.length_cons] at hn; omega) _ rfl⟩

/-- Uma lista sem repetições com todos os elementos das duas. -/
theorem support_exists (u v : List α) : ∃ S : List α, S.Nodup ∧ (∀ x ∈ u, x ∈ S) ∧ ∀ x ∈ v, x ∈ S :=
  ⟨(u ++ v).eraseDups, nodup_dups _, fun _ h => List.mem_eraseDups.mpr (List.mem_append_left _ h),
    fun _ h => List.mem_eraseDups.mpr (List.mem_append_right _ h)⟩

theorem dot_comm (u v : List α) : dotL u v = dotL v u := by
  obtain ⟨S, hS, hu, hv⟩ := support_exists u v
  rw [dot_support S hS u v hu, dot_support S hS v u hv]
  congr 2; funext g; exact Nat.mul_comm _ _

theorem dot_self_pos {u : List α} (h : u ≠ []) : 0 < dotL u u := by
  cases u with
  | nil => exact absurd rfl h
  | cons a u => simp [dotL, List.count_cons]; omega

theorem two_mul_le (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d x]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d y]; omega

/-- **Cauchy-Schwarz** para contagens. -/
theorem dot_sq_le (u v : List α) : dotL u v ^ 2 ≤ dotL u u * dotL v v := by
  obtain ⟨S, hS, hu, hv⟩ := support_exists u v
  have key : ∀ s t : Nat, 2 * (s * t * dotL u v) ≤ s * s * dotL u u + t * t * dotL v v := by
    intro s t
    rw [dot_support S hS u v hu, dot_support S hS u u hu, dot_support S hS v v hv, ← sum_map_mul, ← sum_map_mul, ← sum_map_mul, ← sum_map_mul, ← sum_map_add]
    refine sum_map_le _ _ _ fun g _ => ?_
    have := two_mul_le (s * u.count g) (t * v.count g)
    have e1 : s * t * (u.count g * v.count g) = s * u.count g * (t * v.count g) := by ac_rfl
    have e2 : s * s * (u.count g * u.count g) = s * u.count g * (s * u.count g) := by ac_rfl
    have e3 : t * t * (v.count g * v.count g) = t * v.count g * (t * v.count g) := by ac_rfl
    rw [e1, e2, e3]; exact this
  by_cases h : v = []
  · subst h
    have : dotL u ([] : List α) = 0 := by rw [dot_comm]; rfl
    rw [this]; simp
  · have hp := dot_self_pos h
    have k := key (dotL v v) (dotL u v)
    generalize dotL v v = B at *
    generalize dotL u u = A at *
    generalize dotL u v = D at *
    have k2 : B * (D * D) ≤ B * (A * B) := by
      have e1 : B * D * D = B * (D * D) := Nat.mul_assoc ..
      have e2 : B * B * A = B * (A * B) := by ac_rfl
      have e3 : D * D * B = B * (D * D) := Nat.mul_comm ..
      rw [e1, e2, e3] at k; omega
    rw [Nat.pow_two]; exact Nat.le_of_mul_le_mul_left k2 hp

/-- Trocar os elementos por códigos diferentes não muda o produto. -/
theorem dot_map {β : Type} [BEq β] [LawfulBEq β] (f : α → β) (u v : List α) (hf : ∀ x ∈ u, ∀ y ∈ v, f x = f y → x = y) : dotL (u.map f) (v.map f) = dotL u v := by
  unfold dotL
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  replace hf := hf x hx
  induction v with
  | nil => rfl
  | cons y v ih =>
    simp only [Function.comp_apply, List.map_cons, List.count_cons] at ih ⊢
    rw [ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
    have := hf y (List.mem_cons_self ..)
    by_cases h : y = x
    · subst h; simp
    · have : ¬ f y = f x := fun k => h (this k.symm).symm
      simp [h, this]

/-! ### Sem repetição -/

/-- Quantos elementos distintos. -/
def card (u : List α) : Nat := u.eraseDups.length

/-- Quantos elementos distintos de `u` estão em `v`. -/
def common (u v : List α) : Nat := (u.eraseDups.filter (v.contains ·)).length

omit [LawfulBEq α] in
theorem common_le (u v : List α) : common u v ≤ card u := List.length_filter_le ..

theorem common_self (u : List α) : common u u = card u := by
  unfold common card
  rw [List.filter_eq_self.mpr fun x hx => by simpa using List.mem_eraseDups.mp hx]

theorem card_pos {u : List α} (h : u ≠ []) : 0 < card u := by
  cases u with
  | nil => exact absurd rfl h
  | cons a u => exact List.length_pos_of_mem (List.mem_eraseDups.mpr (List.mem_cons_self ..))

theorem nodup_length_le {l m : List α} (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have := ih (m := m.erase a) hl.2 fun x hx => by
      have hne : x ≠ a := by intro e; subst e; exact hl.1 hx
      rw [List.mem_erase_of_ne hne]; exact h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem common_comm (u v : List α) : common u v = common v u := by
  have key : ∀ u v : List α, common u v ≤ common v u := fun u v =>
    nodup_length_le ((nodup_dups _).filter _) fun x hx => by
      simp only [List.mem_filter, List.mem_eraseDups, List.contains_iff_mem] at hx ⊢; exact hx.symm
  exact Nat.le_antisymm (key u v) (key v u)

end

/-! ## Trigramas -/

/-- Quantas vezes o trecho `g`, de três caracteres, aparece. -/
def trigramCount (g : List Char) : List Char → Nat
  | [] => 0
  | c :: cs => (if (c :: cs).take 3 = g ∧ g.length = 3 then 1 else 0) + trigramCount g cs

/-- Os trechos de três caracteres seguidos, em ordem. -/
def trigrams : List Char → List (List Char)
  | a :: b :: c :: cs => [a, b, c] :: trigrams (b :: c :: cs)
  | _ => []

/-- O produto das contagens de trigramas. -/
def dot (a b : List Char) : Nat := ((trigrams a).map fun g => trigramCount g b).sum

/-- `cosseno(a, b) ≥ p / q`, em inteiros. `none` se um dos textos não tem trigramas. -/
def cosGe (p q : Nat) (a b : List Char) : Option Bool :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (decide (p ^ 2 * (dot a a * dot b b) ≤ (dot a b) ^ 2 * q ^ 2))

/-- Trigramas distintos em comum, e os que estão em algum dos dois textos. -/
def jaccParts (a b : List Char) : Nat × Nat :=
  let c := common (trigrams a) (trigrams b)
  (c, card (trigrams a) + card (trigrams b) - c)

/-- `jaccard(a, b) ≥ p / q`, em inteiros. `none` se um dos textos não tem trigramas. -/
def jaccGe (p q : Nat) (a b : List Char) : Option Bool :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (decide (p * (jaccParts a b).2 ≤ (jaccParts a b).1 * q))

theorem trigrams_length : (l : List Char) → (trigrams l).length = l.length - 2
  | a :: b :: c :: cs => by rw [trigrams, List.length_cons, trigrams_length (b :: c :: cs)]; simp
  | [] | [_] | [_, _] => rfl

theorem trigrams_nil (l : List Char) : trigrams l = [] ↔ l.length < 3 := by
  rw [← List.length_eq_zero_iff, trigrams_length]; omega

theorem trigrams_getElem? : (l : List Char) → (i : Nat) → (trigrams l)[i]? = if i + 2 < l.length then some ((l.drop i).take 3) else none
  | a :: b :: c :: cs, 0 => by simp [trigrams]
  | a :: b :: c :: cs, i + 1 => by rw [trigrams, List.getElem?_cons_succ, trigrams_getElem? (b :: c :: cs) i]; simp
  | [], i | [_], i | [_, _], i => by simp [trigrams]

theorem mem_trigrams_length {l g : List Char} (h : g ∈ trigrams l) : g.length = 3 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have := trigrams_getElem? l i
  rw [List.getElem?_eq_getElem hi] at this
  split at this
  · rw [Option.some.inj this, List.length_take, List.length_drop]; omega
  · cases this

theorem trigramCount_eq {g : List Char} (hg : g.length = 3) : (l : List Char) → trigramCount g l = (trigrams l).count g
  | a :: b :: c :: cs => by
    rw [trigramCount, trigramCount_eq hg (b :: c :: cs), trigrams, List.count_cons, Nat.add_comm]
    simp [hg]
  | [] => rfl
  | [x] => by
    have : ¬ [x] = g := fun e => by rw [← e] at hg; cases hg
    simp [trigramCount, trigrams, this]
  | [x, y] => by
    have h1 : ¬ [x, y] = g := fun e => by rw [← e] at hg; cases hg
    have h2 : ¬ [y] = g := fun e => by rw [← e] at hg; cases hg
    simp [trigramCount, trigrams, h1, h2]

theorem dot_eq (a b : List Char) : dot a b = dotL (trigrams a) (trigrams b) := by
  unfold dot dotL
  congr 1
  exact List.map_congr_left fun g hg => trigramCount_eq (mem_trigrams_length hg) b

/-! ## Fatos -/

/-- **Só falta o cosseno de textos com menos de 3 caracteres.** -/
theorem cos_none (p q : Nat) (a b : List Char) : cosGe p q a b = none ↔ a.length < 3 ∨ b.length < 3 := by
  unfold cosGe
  split <;> simp_all [trigrams_nil]

/-- **O cosseno é simétrico.** -/
theorem cos_comm (p q : Nat) (a b : List Char) : cosGe p q a b = cosGe p q b a := by
  unfold cosGe
  rw [dot_eq a b, dot_eq b a, dot_comm (trigrams a), Nat.mul_comm (dot a a)]
  simp only [Or.comm (a := trigrams a = [])]

/-- **O cosseno de um texto com ele mesmo é 1.** -/
theorem cos_self (p q : Nat) (a : List Char) (h : trigrams a ≠ []) (hp : p ≤ q) : cosGe p q a a = some true := by
  unfold cosGe
  rw [ite_eq_right (by simpa using h)]
  congr 1
  rw [decide_eq_true_iff, Nat.mul_comm (p ^ 2), ← Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)

/-- **O cosseno nunca passa de 1.** -/
theorem cos_le_one (p q : Nat) (a b : List Char) (h : q < p) : cosGe p q a b ≠ some true := by
  unfold cosGe
  split
  · simp
  · rename_i hn
    rw [not_or] at hn
    simp only [ne_eq, Option.some.injEq, decide_eq_true_eq, Nat.not_le]
    rw [dot_eq, dot_eq, dot_eq]
    have hm : 0 < dotL (trigrams a) (trigrams a) * dotL (trigrams b) (trigrams b) := Nat.mul_pos (dot_self_pos hn.1) (dot_self_pos hn.2)
    calc dotL (trigrams a) (trigrams b) ^ 2 * q ^ 2
        ≤ dotL (trigrams a) (trigrams a) * dotL (trigrams b) (trigrams b) * q ^ 2 := Nat.mul_le_mul_right _ (dot_sq_le _ _)
      _ < dotL (trigrams a) (trigrams a) * dotL (trigrams b) (trigrams b) * p ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) hm
      _ = _ := Nat.mul_comm ..

/-- Só falta o Jaccard de textos com menos de 3 caracteres. -/
theorem jacc_none (p q : Nat) (a b : List Char) : jaccGe p q a b = none ↔ a.length < 3 ∨ b.length < 3 := by
  unfold jaccGe
  split <;> simp_all [trigrams_nil]

/-- O Jaccard é simétrico. -/
theorem jacc_comm (p q : Nat) (a b : List Char) : jaccGe p q a b = jaccGe p q b a := by
  unfold jaccGe jaccParts
  simp only [common_comm (trigrams a) (trigrams b), Nat.add_comm (card (trigrams a))]
  simp only [Or.comm (a := trigrams a = [])]

/-- O Jaccard de um texto com ele mesmo é 1. -/
theorem jacc_self (p q : Nat) (a : List Char) (h : trigrams a ≠ []) (hp : p ≤ q) : jaccGe p q a a = some true := by
  unfold jaccGe jaccParts
  rw [ite_eq_right (by simpa using h)]
  simp only [common_self, Nat.add_sub_cancel]
  rw [decide_eq_true (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp)]

/-- O Jaccard nunca passa de 1. -/
theorem jacc_le_one (p q : Nat) (a b : List Char) (h : q < p) : jaccGe p q a b ≠ some true := by
  unfold jaccGe jaccParts
  split
  · simp
  · rename_i hn
    rw [not_or] at hn
    have h1 := common_le (trigrams a) (trigrams b)
    have h2 := common_le (trigrams b) (trigrams a)
    rw [common_comm] at h2
    have h3 := card_pos hn.1
    simp only [ne_eq, Option.some.injEq, decide_eq_true_eq, Nat.not_le]
    generalize common (trigrams a) (trigrams b) = c at *
    calc c * q ≤ (card (trigrams a) + card (trigrams b) - c) * q := Nat.mul_le_mul_right _ (by omega)
      _ < (card (trigrams a) + card (trigrams b) - c) * p := Nat.mul_lt_mul_of_pos_left h (by omega)
      _ = _ := Nat.mul_comm ..

#guard cosGe 1 1 "aaaa".toList "aaaaa".toList = some true
#guard cosGe 1 2 "ab".toList "abc".toList = none
#guard jaccParts "abcd".toList "bcde".toList = (1, 3)

end Tabulean.Text
