/-! # Distância de Levenshtein: a definição e os seus fatos

`lev xs ys` é o menor número de inserções, remoções e trocas que levam `xs` a `ys`. Toda versão rápida é provada igual a ela.

`levGrid M i j` é a mesma conta vista como tabela: a distância entre os `i` últimos elementos de um texto e os `j` últimos do
outro, se `M i j` diz que o elemento `i` de um (contado do fim) é igual ao `j` do outro. Contar do fim faz `levGrid` seguir a
definição de `lev`, que anda do começo (`levGrid_eq`). -/

namespace Tabulean.Text

/-- Distância de Levenshtein. -/
def lev {α : Type} [DecidableEq α] : List α → List α → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => if x = y then lev xs ys else 1 + min (lev xs ys) (min (lev xs (y :: ys)) (lev (x :: xs) ys))

section Facts
variable {α : Type} [DecidableEq α]

@[simp] theorem lev_nil_left (ys : List α) : lev [] ys = ys.length := by rw [lev]
@[simp] theorem lev_nil_right (xs : List α) : lev xs [] = xs.length := by cases xs <;> simp [lev]
theorem lev_cons (x y : α) (xs ys : List α) :
    lev (x :: xs) (y :: ys) = if x = y then lev xs ys else 1 + min (lev xs ys) (min (lev xs (y :: ys)) (lev (x :: xs) ys)) := by
  rw [lev]
@[simp] theorem lev_cons_self (x : α) (xs ys : List α) : lev (x :: xs) (x :: ys) = lev xs ys := by rw [lev_cons, ite_eq_left rfl]

/-- Um elemento a mais no começo muda a distância em no máximo 1. -/
theorem lev_cons_bounds : (xs ys : List α) → (∀ x, lev (x :: xs) ys ≤ lev xs ys + 1 ∧ lev xs ys ≤ lev (x :: xs) ys + 1) ∧
    (∀ y, lev xs (y :: ys) ≤ lev xs ys + 1 ∧ lev xs ys ≤ lev xs (y :: ys) + 1)
  | [], [] => by simp
  | [], z :: ys => by
    refine ⟨fun x => ?_, fun y => by simp⟩
    have h := (lev_cons_bounds [] ys).1 x
    simp only [lev_nil_left, List.length_cons] at *
    rw [lev_cons]; split <;> simp only [lev_nil_left, List.length_cons] <;> omega
  | w :: xs, [] => by
    refine ⟨fun x => by simp, fun y => ?_⟩
    have h := (lev_cons_bounds xs []).2 y
    simp only [lev_nil_right, List.length_cons] at *
    rw [lev_cons]; split <;> simp only [lev_nil_right, List.length_cons] <;> omega
  | w :: xs, z :: ys => by
    have a := lev_cons_bounds (w :: xs) ys
    have b := lev_cons_bounds xs (z :: ys)
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have h1 := a.1 x
      have h2 := a.2 z
      rw [lev_cons x z]; split <;> omega
    · have h1 := b.2 y
      have h2 := b.1 w
      rw [lev_cons w y]; split <;> omega
termination_by xs ys => xs.length + ys.length

theorem lev_cons_left_le (x : α) (xs ys : List α) : lev (x :: xs) ys ≤ lev xs ys + 1 := ((lev_cons_bounds xs ys).1 x).1
theorem lev_le_cons_left (x : α) (xs ys : List α) : lev xs ys ≤ lev (x :: xs) ys + 1 := ((lev_cons_bounds xs ys).1 x).2
theorem lev_cons_right_le (y : α) (xs ys : List α) : lev xs (y :: ys) ≤ lev xs ys + 1 := ((lev_cons_bounds xs ys).2 y).1
theorem lev_le_cons_right (y : α) (xs ys : List α) : lev xs ys ≤ lev xs (y :: ys) + 1 := ((lev_cons_bounds xs ys).2 y).2

theorem lev_cons_cons_le (x y : α) (xs ys : List α) : lev (x :: xs) (y :: ys) ≤ lev xs ys + 1 := by
  rw [lev_cons]; split <;> omega

/-- **Simetria.** -/
theorem lev_comm : (xs ys : List α) → lev xs ys = lev ys xs
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    rw [lev_cons, lev_cons, lev_comm xs ys, lev_comm xs (y :: ys), lev_comm (x :: xs) ys]
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.min_comm (lev (y :: ys) xs)]
termination_by xs ys => xs.length + ys.length

@[simp] theorem lev_self (xs : List α) : lev xs xs = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa using ih

/-- **Distância zero é igualdade.** -/
theorem lev_eq_zero {xs ys : List α} : lev xs ys = 0 ↔ xs = ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => simpa [eq_comm] using h
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        rw [lev_cons] at h
        split at h
        · rename_i e; rw [e, ih h]
        · omega
  · rintro rfl; exact lev_self _

/-- **Limite inferior**: a diferença de comprimento. -/
theorem lev_lower : (xs ys : List α) → xs.length ≤ ys.length + lev xs ys
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    have h1 := lev_lower xs ys
    have h2 := lev_lower xs (y :: ys)
    have h3 := lev_lower (x :: xs) ys
    simp only [List.length_cons] at *
    rw [lev_cons]; split <;> omega
termination_by xs ys => xs.length + ys.length

/-- **Limite superior**: o maior comprimento. -/
theorem lev_upper : (xs ys : List α) → lev xs ys ≤ max xs.length ys.length
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    have h1 := lev_upper xs ys
    have h2 := lev_cons_cons_le x y xs ys
    simp only [List.length_cons]
    omega

/-- **Desigualdade triangular.** -/
theorem lev_triangle : (xs ys zs : List α) → lev xs zs ≤ lev xs ys + lev ys zs
  | [], ys, zs => by have := lev_lower zs ys; rw [lev_comm zs ys] at this; simpa using this
  | x :: xs, ys, [] => by have := lev_lower (x :: xs) ys; simp only [lev_nil_right]; omega
  | x :: xs, [], z :: zs => by
    have := lev_upper (x :: xs) (z :: zs)
    simp only [lev_nil_left, lev_nil_right]; omega
  | x :: xs, y :: ys, z :: zs => by
    have h1 := lev_triangle xs ys zs
    have h2 := lev_triangle xs (y :: ys) (z :: zs)
    have h3 := lev_triangle (x :: xs) ys (z :: zs)
    have h4 := lev_triangle (x :: xs) (y :: ys) zs
    have a1 := lev_cons_left_le x xs (z :: zs)
    have a2 := lev_cons_right_le z (x :: xs) zs
    have a3 := lev_cons_cons_le x z xs zs
    have b1 := lev_triangle xs ys (z :: zs)
    have b2 := lev_triangle (x :: xs) ys zs
    have d1 := lev_cons x y xs ys
    have d2 := lev_cons y z ys zs
    by_cases e1 : x = y
    · by_cases e2 : y = z
      · subst e1; subst e2; simp only [lev_cons_self]; exact h1
      · rw [ite_eq_left e1] at d1; rw [ite_eq_right e2] at d2; omega
    · by_cases e2 : y = z
      · rw [ite_eq_right e1] at d1; rw [ite_eq_left e2] at d2; omega
      · rw [ite_eq_right e1] at d1; rw [ite_eq_right e2] at d2; omega
termination_by xs ys zs => xs.length + ys.length + zs.length

/-- Um começo comum não conta. -/
theorem lev_append_left (p xs ys : List α) : lev (p ++ xs) (p ++ ys) = lev xs ys := by
  induction p with
  | nil => rfl
  | cons c p ih => simpa using ih

/-- `lev` só depende de quais elementos são iguais. -/
theorem lev_map {β : Type} [DecidableEq β] (f : α → β) (P : α → Prop) (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    (xs ys : List α) → (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) → lev (xs.map f) (ys.map f) = lev xs ys
  | [], ys, _, _ => by simp
  | x :: xs, [], _, _ => by simp
  | x :: xs, y :: ys, hx, hy => by
    have hx' := fun a h => hx a (List.mem_cons_of_mem _ h)
    have hy' := fun a h => hy a (List.mem_cons_of_mem _ h)
    have h1 := lev_map f P hf xs ys hx' hy'
    have h2 := lev_map f P hf xs (y :: ys) hx' hy
    have h3 := lev_map f P hf (x :: xs) ys hx hy'
    simp only [List.map_cons] at *
    rw [lev_cons, lev_cons, h1, h2, h3]
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left (congrArg f e)]
    · rw [ite_eq_right e, ite_eq_right fun h => e (hf _ _ (hx x (List.mem_cons_self ..)) (hy y (List.mem_cons_self ..)) h)]
termination_by xs ys => xs.length + ys.length

end Facts

/-! ## A tabela -/

/-- A distância entre `i` elementos de um lado e `j` do outro, se `M i j` diz quais pares são iguais. -/
def levGrid (M : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, j => j
  | i + 1, 0 => i + 1
  | i + 1, j + 1 => if M i j then levGrid M i j else 1 + min (levGrid M i j) (min (levGrid M i (j + 1)) (levGrid M (i + 1) j))

section Grid
variable (M : Nat → Nat → Bool)

@[simp] theorem levGrid_zero (j : Nat) : levGrid M 0 j = j := by rw [levGrid]
@[simp] theorem levGrid_col0 (i : Nat) : levGrid M i 0 = i := by cases i <;> rw [levGrid]
theorem levGrid_succ (i j : Nat) : levGrid M (i + 1) (j + 1) =
    if M i j then levGrid M i j else 1 + min (levGrid M i j) (min (levGrid M i (j + 1)) (levGrid M (i + 1) j)) := by rw [levGrid]

/-- Vizinhos diferem em no máximo 1. -/
theorem levGrid_bounds : (i j : Nat) → (levGrid M (i + 1) j ≤ levGrid M i j + 1 ∧ levGrid M i j ≤ levGrid M (i + 1) j + 1) ∧
    (levGrid M i (j + 1) ≤ levGrid M i j + 1 ∧ levGrid M i j ≤ levGrid M i (j + 1) + 1)
  | 0, 0 => by simp
  | 0, j + 1 => by
    have h := (levGrid_bounds 0 j).1
    simp only [levGrid_zero] at *
    rw [levGrid_succ]; split <;> simp only [levGrid_zero] <;> omega
  | i + 1, 0 => by
    have h := (levGrid_bounds i 0).2
    simp only [levGrid_col0] at *
    rw [levGrid_succ]; split <;> simp only [levGrid_col0] <;> omega
  | i + 1, j + 1 => by
    have a := levGrid_bounds (i + 1) j
    have b := levGrid_bounds i (j + 1)
    constructor
    · rw [levGrid_succ M (i + 1) j]; split <;> omega
    · rw [levGrid_succ M i (j + 1)]; split <;> omega
termination_by i j => i + j

/-- **Um passo na diagonal**, que é a base da conta por palavras: a distância fica igual se os elementos são iguais ou se algum dos
dois vizinhos já é menor, e senão aumenta 1. -/
theorem levGrid_diag (i j : Nat) : levGrid M (i + 1) (j + 1) =
    levGrid M i j + if M i j ∨ levGrid M (i + 1) j + 1 = levGrid M i j ∨ levGrid M i (j + 1) + 1 = levGrid M i j then 0 else 1 := by
  have a := levGrid_bounds M i j
  rw [levGrid_succ]
  by_cases h : M i j = true
  · simp [h]
  · rw [ite_eq_right h]
    split <;> rename_i k
    · rcases k with k | k | k
      · exact absurd k h
      · omega
      · omega
    · have : ¬ (levGrid M (i + 1) j + 1 = levGrid M i j) := fun x => k (.inr (.inl x))
      have : ¬ (levGrid M i (j + 1) + 1 = levGrid M i j) := fun x => k (.inr (.inr x))
      omega

/-- Faltando `d` colunas, a distância cai no máximo `d`. -/
theorem levGrid_le_add (i j d : Nat) : levGrid M i j ≤ levGrid M i (j + d) + d := by
  induction d with
  | zero => simp
  | succ d ih => have := (levGrid_bounds M i (j + d)).2.2; rw [show j + (d + 1) = j + d + 1 from rfl]; omega

theorem levGrid_le (i j : Nat) : levGrid M i j ≤ i + j := by
  induction j with
  | zero => simp
  | succ j ih => have := (levGrid_bounds M i j).2.1; omega

end Grid

/-- O elemento `i` de `us` é o `j` de `vs`. -/
def sameAt {α : Type} [DecidableEq α] (us vs : List α) (i j : Nat) : Bool := us[i]?.isSome && us[i]? == vs[j]?

/-- **A tabela dá a distância**, com os textos lidos do fim para o começo. -/
theorem levGrid_take {α : Type} [DecidableEq α] (us vs : List α) : (i j : Nat) → i ≤ us.length → j ≤ vs.length →
    levGrid (sameAt us vs) i j = lev (us.take i).reverse (vs.take j).reverse
  | 0, j, _, hj => by simp [Nat.min_eq_left hj]
  | i + 1, 0, hi, _ => by simp [Nat.min_eq_left hi]
  | i + 1, j + 1, hi, hj => by
    have e1 : (us.take (i + 1)).reverse = us[i] :: (us.take i).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    have e2 : (vs.take (j + 1)).reverse = vs[j] :: (vs.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    have h1 := levGrid_take us vs i j (by omega) (by omega)
    have h2 := levGrid_take us vs i (j + 1) (by omega) hj
    have h3 := levGrid_take us vs (i + 1) j hi (by omega)
    have hm : sameAt us vs i j = decide (us[i] = vs[j]) := by
      unfold sameAt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      by_cases h : us[i] = vs[j] <;> simp [h]
    rw [levGrid_succ, hm, h1, h2, h3, e1, e2, lev_cons]
    simp only [decide_eq_true_eq]
termination_by i j => i + j

theorem levGrid_eq {α : Type} [DecidableEq α] (us vs : List α) :
    levGrid (sameAt us vs) us.length vs.length = lev us.reverse vs.reverse := by
  rw [levGrid_take us vs _ _ (Nat.le_refl _) (Nat.le_refl _), List.take_length, List.take_length]

end Tabulean.Text
