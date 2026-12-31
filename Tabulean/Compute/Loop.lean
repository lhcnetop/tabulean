import Tabulean.Word

/-! Laços sobre intervalos de índices.

`foldR f lo hi acc` é a especificação (recursão simples sobre `Nat`). `foldRU` é o mesmo laço
com contador `USize` (vira `goto` em C, sem aritmética de `Nat` no laço); a troca é feita
pelo compilador via `@[csimp]` (`foldR_eq_foldRF`), com prova.

Lemas: `foldR_split` (cortar o intervalo — base para paralelizar) e `foldR_full`
(relação com `List.foldl` sobre `List.finRange`). -/

set_option linter.deprecated false

namespace Tabulean
universe u

/-- Especificação: dobra `f` sobre os índices `lo, lo+1, …, hi-1` que sejam `< n`. -/
def foldR {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) : β :=
  if h : lo < hi ∧ lo < n then foldR f (lo + 1) hi (f acc ⟨lo, h.2⟩) else acc
termination_by hi - lo

theorem foldR_stop {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β)
    (h : ¬ (lo < hi ∧ lo < n)) : foldR f lo hi acc = acc := by
  rw [foldR, dif_neg h]

theorem foldR_step {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β)
    (h1 : lo < hi) (h2 : lo < n) : foldR f lo hi acc = foldR f (lo + 1) hi (f acc ⟨lo, h2⟩) := by
  rw [foldR, dif_pos ⟨h1, h2⟩]

/-- Cortar o intervalo em dois. -/
theorem foldR_split {β : Type u} {n : Nat} (f : β → Fin n → β) (lo mid hi : Nat) (acc : β)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) : foldR f lo hi acc = foldR f mid hi (foldR f lo mid acc) := by
  induction h : mid - lo generalizing lo acc with
  | zero =>
    have : lo = mid := by omega
    subst this; rw [foldR_stop f lo lo acc (by omega)]
  | succ k ih =>
    by_cases hn : lo < n
    · rw [foldR_step f lo hi acc (by omega) hn, foldR_step f lo mid acc (by omega) hn]
      exact ih (lo + 1) _ (by omega) (by omega)
    · rw [foldR_stop f lo hi acc (by omega), foldR_stop f lo mid acc (by omega),
        foldR_stop f mid hi acc (by omega)]

theorem foldR_drop {β : Type u} {n : Nat} (f : β → Fin n → β) (lo : Nat) (acc : β) :
    foldR f lo n acc = ((List.finRange n).drop lo).foldl f acc := by
  induction h : n - lo generalizing lo acc with
  | zero =>
    rw [foldR_stop f lo n acc (by omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ k ih =>
    rw [foldR_step f lo n acc (by omega) (by omega), ih (lo + 1) _ (by omega)]
    conv => rhs; rw [List.drop_eq_getElem_cons (l := List.finRange n) (i := lo) (by simp; omega)]
    simp

/-- Relação com a semântica de listas. -/
theorem foldR_full {β : Type u} {n : Nat} (f : β → Fin n → β) (acc : β) :
    foldR f 0 n acc = (List.finRange n).foldl f acc := by
  rw [foldR_drop]; rfl

/-- O que cada passo estabelece para o seu índice, e os outros passos não desfazem, vale no fim para todos. -/
theorem foldR_all {β : Type u} {n : Nat} (f : β → Fin n → β) (P : β → Fin n → Prop) (h1 : ∀ a i, P (f a i) i) (h2 : ∀ a i j, P a j → P (f a i) j)
    (acc : β) (i : Fin n) : P (foldR f 0 n acc) i := by
  rw [foldR_full]
  have keep : ∀ (l : List (Fin n)) a, P a i → P (l.foldl f a) i := by
    intro l; induction l with
    | nil => intro a h; exact h
    | cons x l ih => intro a h; exact ih _ (h2 a x i h)
  have : ∀ (l : List (Fin n)) a, i ∈ l → P (l.foldl f a) i := by
    intro l; induction l with
    | nil => intro a h; cases h
    | cons x l ih =>
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact keep l _ (h1 a i)
      · exact ih _ h
  exact this _ acc (List.mem_finRange i)

/-- O mesmo laço com contador `USize`. -/
@[specialize] def foldRU {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : USize)
    (hhi : hi.toNat ≤ n) (acc : β) : β :=
  if h : lo < hi then
    foldRU f (lo + 1) hi hhi (f acc ⟨lo.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩)
  else acc
termination_by hi.toNat - lo.toNat
decreasing_by rw [usize_toNat_succ lo hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem foldRU_eq {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : USize)
    (hhi : hi.toNat ≤ n) (acc : β) : foldRU f lo hi hhi acc = foldR f lo.toNat hi.toNat acc := by
  induction lo, acc using foldRU.induct (f := f) (hhi := hhi) with
  | case1 lo acc h ih =>
    have h' := USize.lt_iff_toNat_lt.mp h
    rw [foldRU, dif_pos h, ih, foldR_step f _ _ _ h' (by omega), usize_toNat_succ lo hi h]
  | case2 lo acc h =>
    have h' : ¬ lo.toNat < hi.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    rw [foldRU, dif_neg h, foldR_stop f _ _ _ (by omega)]

@[inline] def foldRF {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) : β :=
  if h : hi ≤ n ∧ hi < USize.size ∧ lo < USize.size then
    foldRU f (USize.ofNat lo) (USize.ofNat hi) (by rw [toNat_ofNat_lt h.2.1]; exact h.1) acc
  else foldR f lo hi acc

@[csimp] theorem foldR_eq_foldRF : @foldR.{u} = @foldRF.{u} := by
  funext β n f lo hi acc
  unfold foldRF
  split
  · rename_i h
    rw [foldRU_eq, toNat_ofNat_lt h.2.1, toNat_ofNat_lt h.2.2]
  · rfl

end Tabulean
