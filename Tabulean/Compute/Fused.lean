import Tabulean.Compute.Agg

/-! Kernels fundidos (ideia do duckdb): filtro e agregado numa passada só, sem materializar
as linhas filtradas.

`cntSumWhere p g T` conta os índices onde `p` vale e soma `g` neles, em blocos de
`blockSize` linhas e `T` tarefas.

* `cntSumWhere_eq`: o resultado não depende de `T` (é a especificação em blocos).
* `cntSumWhere_cnt`: a contagem é exatamente `(List.finRange n).countP p`.
* A soma de `Float` segue a mesma semântica em blocos de `Column.sumF64Spec`: difere da soma
  sequencial só por arredondamento. -/

set_option linter.deprecated false

namespace Tabulean
universe u

/-- Projetar o acumulador comuta com o laço, se comuta com cada passo. -/
theorem foldR_proj {β γ : Type u} {n : Nat} (f : β → Fin n → β) (g : γ → Fin n → γ) (π : β → γ)
    (h : ∀ a i, π (f a i) = g (π a) i) (lo hi : Nat) (acc : β) :
    π (foldR f lo hi acc) = foldR g lo hi (π acc) := by
  induction hk : hi - lo generalizing lo acc with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ k ih =>
    by_cases hn : lo < n
    · rw [foldR_step f lo hi acc (by omega) hn, foldR_step g lo hi _ (by omega) hn, ih (lo + 1) _ (by omega), h]
    · rw [foldR_stop f lo hi acc (by omega), foldR_stop g lo hi _ (by omega)]

/-- Contagem + soma. Estrutura com campos escalares: no laço, o compilador reaproveita a célula. -/
structure CntSum where
  cnt : Nat
  sum : Float

namespace CntSum
@[inline] def zero : CntSum := ⟨0, 0⟩
@[inline] def add (a b : CntSum) : CntSum := ⟨a.cnt + b.cnt, a.sum + b.sum⟩
end CntSum

variable {n : Nat}

@[inline] def csStep (p : Fin n → Bool) (g : Fin n → Float) (a : CntSum) (i : Fin n) : CntSum :=
  if p i then ⟨a.cnt + 1, a.sum + g i⟩ else a

/-- Um bloco: conta e soma a partir de zero. -/
@[inline] def csBlock (p : Fin n → Bool) (g : Fin n → Float) (b : Fin (nBlocks n)) : CntSum :=
  foldR (csStep p g) (b.val * blockSize) ((b.val + 1) * blockSize) CntSum.zero

/-- Especificação: blocos combinados em ordem. -/
def cntSumWhereSpec (p : Fin n → Bool) (g : Fin n → Float) : CntSum :=
  foldR (n := nBlocks n) (fun acc b => acc.add (csBlock p g b)) 0 (nBlocks n) CntSum.zero

/-- Versão paralela (`T` tarefas; `T ≤ 1` = sequencial). -/
@[inline] def cntSumWhere (p : Fin n → Bool) (g : Fin n → Float) (T : Nat := 1) : CntSum :=
  parCombine (nBlocks n) (csBlock p g) CntSum.add CntSum.zero T

/-- **O paralelismo não muda o resultado.** -/
theorem cntSumWhere_eq (p : Fin n → Bool) (g : Fin n → Float) (T : Nat) :
    cntSumWhere p g T = cntSumWhereSpec p g := by
  unfold cntSumWhere cntSumWhereSpec; rw [parCombine_eq]

theorem foldl_count {α : Type} (p : α → Bool) (l : List α) (k : Nat) :
    l.foldl (fun c i => c + if p i then 1 else 0) k = k + l.countP p := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.countP_cons]; by_cases h : p x <;> simp [h] <;> omega

/-- **A contagem é exata**: número de índices que satisfazem `p`. -/
theorem cntSumWhere_cnt (p : Fin n → Bool) (g : Fin n → Float) (T : Nat) :
    (cntSumWhere p g T).cnt = (List.finRange n).countP p := by
  have step : ∀ (a : CntSum) i, (csStep p g a i).cnt = a.cnt + (if p i then 1 else 0) := by
    intro a i; unfold csStep; cases p i <;> simp
  have blk : ∀ b : Fin (nBlocks n), (csBlock p g b).cnt =
      foldR (fun c i => c + (if p i then 1 else 0)) (b.val * blockSize) ((b.val + 1) * blockSize) 0 := by
    intro b; unfold csBlock; exact foldR_proj _ _ CntSum.cnt step _ _ _
  rw [cntSumWhere_eq, cntSumWhereSpec,
    foldR_proj (n := nBlocks n) _ (fun c b => c + (csBlock p g b).cnt) CntSum.cnt (fun a b => rfl)]
  simp only [blk]
  rw [foldR_blocks (fun c i => c + (if p i then 1 else 0)) 0 blockSize (nBlocks n) (nBlocks_cover n) (· + ·)
    (fun acc lo hi => (foldR_hom (· + ·) 0 (fun i => if p i then 1 else 0) Nat.add_assoc Nat.zero_add
      Nat.add_zero lo hi acc).symm), foldR_full, foldl_count]
  simp [CntSum.zero]

end Tabulean
