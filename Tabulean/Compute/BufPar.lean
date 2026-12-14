import Tabulean.Compute.Lanes

/-! # `Buf.ofFn` em paralelo

`Buf.ofFnT n f h T` é `Buf.ofFn n f h` calculado em blocos de `blockSize` palavras, em `T` tarefas, e junto por
cópia de bytes (`Cat.catT?`). `get_ofFnT`: a palavra `i` é `f i`, para qualquer `T`. -/

namespace Tabulean

namespace Buf
variable {α : Type} [Word α]

/-- As palavras do bloco `b`. -/
@[inline] def blockFn {n : Nat} (f : Fin n → α) (h : n * Word.width α < USize.size) (b : Fin (nBlocks n)) : (m : Nat) × Buf α m :=
  have hb : b.val * blockSize + min blockSize (n - b.val * blockSize) ≤ n := by
    have := b.isLt; unfold nBlocks blockSize at this; unfold blockSize; omega
  ⟨min blockSize (n - b.val * blockSize), Buf.ofFn _ (fun i => f ⟨b.val * blockSize + i.val, by omega⟩)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)⟩

theorem bufL_blockFn {n : Nat} (f : Fin n → α) (h : n * Word.width α < USize.size) (b : Fin (nBlocks n)) :
    Cat.bufL (blockFn f h b).2 = ((List.ofFn f).drop (b.val * blockSize)).take blockSize := by
  apply List.ext_getElem
  · simp [Cat.bufL, blockFn]
  · intro i h1 h2
    simp only [Cat.bufL, blockFn, List.getElem_ofFn, Buf.get_ofFn, List.getElem_take, List.getElem_drop]

/-- `Buf.ofFn` em `T` tarefas. -/
@[specialize] def ofFnT [Cat.WordAppend α] (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) (T : Nat) : Buf α n :=
  if T ≤ 1 ∨ n ≤ blockSize then ofFn n f h
  else match Cat.catT? (lanes (nBlocks n) T (fun b => blockFn f h b)) n with
    | some b => b
    | none => ofFn n f h

/-- **Especificação de `ofFnT`**. -/
@[simp] theorem get_ofFnT [Cat.WordAppend α] (n : Nat) (f : Fin n → α) (h) (T : Nat) (i : Fin n) : (ofFnT n f h T).get i = f i := by
  unfold ofFnT
  split
  · exact get_ofFn n f h i
  · split
    · rename_i b hb
      rw [Cat.catT?_eq, lanes_get] at hb
      have e := (Cat.bufL_cat? hb).trans
        (flatMap_ofFn_blocks _ (fun p : (m : Nat) × Buf α m => Cat.bufL p.2) (List.ofFn f) (by simp) (bufL_blockFn f h))
      have e := congrArg (fun l : List α => l[i.val]?) e
      simpa [Cat.bufL] using e
    · exact get_ofFn n f h i

end Buf
end Tabulean
