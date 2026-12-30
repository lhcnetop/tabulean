import Tabulean.Proof.SumFloat

/-! # Um `FloatArray` de zeros, e a leitura com limite conferido -/

namespace Tabulean.GAgg

/-- `fs` com mais `k` zeros. -/
def fzerosGo : Nat → FloatArray → FloatArray
  | 0, fs => fs
  | k + 1, fs => fzerosGo k (fs.push 0)

/-- `k` zeros. -/
def fzeros (k : Nat) : FloatArray := fzerosGo k (.emptyWithCapacity k)

theorem fzerosGo_spec (k : Nat) (fs : FloatArray) : (fzerosGo k fs).size = fs.size + k ∧ ∀ j, fat (fzerosGo k fs) j = fat fs j := by
  induction k generalizing fs with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (fs.push 0)
    refine ⟨a.trans (by rw [size_push]; omega), fun j => (b j).trans ?_⟩
    rw [fat_push]
    split
    · rename_i e; rw [fat_oob _ _ (by omega)]
    · rfl

theorem size_fzeros (k : Nat) : (fzeros k).size = k := (fzerosGo_spec k _).1.trans (Nat.zero_add k)

theorem fat_fzeros (k j : Nat) : fat (fzeros k) j = 0 := ((fzerosGo_spec k _).2 j).trans (fat_oob _ _ (Nat.zero_le _))

/-- O valor na posição `i`, ou zero. -/
@[inline] def fatU (fs : FloatArray) (i : USize) : Float := if h : i < fs.usize then fs.uget i (lt_usizeF h) else 0

theorem fatU_eq (fs : FloatArray) (i : USize) (hs : fs.size < USize.size) : fatU fs i = fat fs i.toNat := by
  unfold fatU
  by_cases h : i.toNat < fs.size
  · rw [dite_eq_left (usizeF_lt hs h), uget_fat]
  · rw [dite_eq_right (fun h' => h (lt_usizeF h')), fat_oob _ _ (by omega)]

theorem zeroEq : ((0 : Float) == 0) = true := by decide +kernel
theorem oneNe : ((1 : Float) == 0) = false := by decide +kernel

end Tabulean.GAgg
