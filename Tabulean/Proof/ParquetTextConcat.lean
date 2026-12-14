import Tabulean.Proof.ParquetTextWF
import Tabulean.Api.Concat

/-! # Textos de `ofRows`, `vstack` e `concat`

As colunas de texto que essas funções criam são bem formadas (`TextWF`). -/

namespace Tabulean.Parquet

theorem colsWF_vstack : ∀ {σ : Schema} {a b : Nat} (xs : Cols σ a) (ys : Cols σ b) (m : Nat) (hm : m ≤ a + b) (h : m * 8 < USize.size),
    EachCol ColWF (xs.vstack ys m hm h)
  | [], _, _, .nil, .nil, _, _, _ => by unfold Cols.vstack; trivial
  | _ :: _, _, _, .cons _ _ xs, .cons _ _ ys, m, hm, h => ⟨colWF_ofFn _ h, colsWF_vstack xs ys m hm h⟩

theorem colsWF_ofRowFn (n : Nat) (h : n * 8 < USize.size) : ∀ (σ : Schema) (f : Fin n → Row σ), EachCol ColWF (Cols.ofRowFn σ n f h)
  | [], _ => trivial
  | _ :: σ, _ => ⟨colWF_ofFn _ h, colsWF_ofRowFn n h σ _⟩

variable {σ : Schema}

theorem dfWF_ofRows (rs : List (Row σ)) : DfWF (DataFrame.ofRows σ rs) := colsWF_ofRowFn ..

/-- Empilhar dá colunas bem formadas, sejam quais forem as entradas. -/
theorem dfWF_vstack (a b : DataFrame σ) : DfWF (a.vstack b) := colsWF_vstack ..

theorem stackPairs_wf : ∀ {l : List (DataFrame σ)}, (∀ d ∈ l, DfWF d) → ∀ d ∈ DataFrame.stackPairs l, DfWF d
  | [], _, d, hd => by simp [DataFrame.stackPairs] at hd
  | [a], h, d, hd => h d hd
  | a :: b :: rest, h, d, hd => by
    rw [DataFrame.stackPairs] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact dfWF_vstack a b
    · exact stackPairs_wf (l := rest) (fun x hx => h x (by simp [hx])) d hd

theorem foldl_vstack_wf : ∀ (l : List (DataFrame σ)) (a : DataFrame σ), DfWF a → DfWF (l.foldl DataFrame.vstack a)
  | [], _, h => h
  | b :: l, a, _ => foldl_vstack_wf l _ (dfWF_vstack a b)

theorem concatGo_wf : ∀ (k : Nat) {l : List (DataFrame σ)}, (∀ d ∈ l, DfWF d) → DfWF (DataFrame.concatGo k l)
  | 0, [], _ => dfWF_ofRows []
  | _ + 1, [], _ => dfWF_ofRows []
  | 0, [a], h => h a (by simp)
  | _ + 1, [a], h => h a (by simp)
  | 0, a :: b :: rest, h => foldl_vstack_wf (b :: rest) a (h a (by simp))
  | k + 1, _ :: _ :: _, h => concatGo_wf k (stackPairs_wf h)

/-- **`concat` de dataframes bem formados é bem formado.** -/
theorem dfWF_concat {dfs : List (DataFrame σ)} (h : ∀ d ∈ dfs, DfWF d) : DfWF (DataFrame.concat dfs) := concatGo_wf _ h

end Tabulean.Parquet
