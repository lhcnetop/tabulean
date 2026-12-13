import Tabulean.Api.Agg

/-! # `concat` vertical (`pl.concat(dfs)`, `df.vstack(other)`)

`DataFrame.concat [a, b, c]` junta as linhas, na ordem. Os frames têm o mesmo schema `σ` no
tipo, então nomes, tipos ou ordem de colunas diferentes são erro de compilação (o polars dá
`ShapeError`/`SchemaError` em execução). Lista vazia dá um frame vazio (no polars é erro: lá
não se sabe o schema).

O contrato é `toRows_concat'`, sem hipóteses: as linhas são a concatenação das linhas, cortada
em `maxRows` (≥ 2^61 − 1 em 64 bits, como em `ofRows`). `toRows_concat` é a forma usual, quando
o total cabe.

**Ponto de ligação**: a versão daqui copia elemento a elemento e junta os frames aos pares
(`O(n log k)` para `k` frames); uma versão rápida copia os buffers de bytes uma vez só. -/

namespace Tabulean

/-- Empilha duas colunas; `m ≤ a + b` linhas. -/
def Column.vstack {t : DType} {a b : Nat} (x : Column t a) (y : Column t b) (m : Nat) (hm : m ≤ a + b)
    (h : m * 8 < USize.size) : Column t m :=
  .ofFn m (fun i => if hi : i.val < a then x.get ⟨i.val, hi⟩ else y.get ⟨i.val - a, by omega⟩) h

/-- Empilha colunas de mesmo schema. -/
def Cols.vstack : {σ : Schema} → {a b : Nat} → Cols σ a → Cols σ b → (m : Nat) → m ≤ a + b →
    m * 8 < USize.size → Cols σ m
  | [], _, _, _, _, _, _, _ => .nil
  | _ :: _, _, _, .cons nm x xs, .cons _ y ys, m, hm, h => .cons nm (x.vstack y m hm h) (xs.vstack ys m hm h)

theorem Cols.row_vstack {σ : Schema} {a b : Nat} (xs : Cols σ a) (ys : Cols σ b) (m : Nat) (hm h) (i : Fin m) :
    (xs.vstack ys m hm h).row i =
      if hi : i.val < a then xs.row ⟨i.val, hi⟩ else ys.row ⟨i.val - a, by omega⟩ := by
  induction σ with
  | nil => cases xs; cases ys; split <;> rfl
  | cons p σ ih =>
    cases xs with
    | cons nm x xs =>
      cases ys with
      | cons _ y ys =>
        have hc : ∀ {u : DType}, u.canon = id := funext (DType.canon_id _)
        by_cases hi : i.val < a
        · refine Eq.trans ?_ (dite_eq_left hi).symm
          simp only [Cols.vstack, Cols.row, ih, Column.vstack, Column.get_ofFn, hc, Option.map_id, hi, dite_true]; rfl
        · refine Eq.trans ?_ (dite_eq_right hi).symm
          simp only [Cols.vstack, Cols.row, ih, Column.vstack, Column.get_ofFn, hc, Option.map_id, hi, dite_false]; rfl

namespace DataFrame
variable {σ : Schema}

/-- `df.vstack(other)`: as linhas de `a` e depois as de `b`. -/
def vstack (a b : DataFrame σ) : DataFrame σ :=
  let m := min (a.nrows + b.nrows) maxRows
  have hm : m * 8 < USize.size := maxRows_spec (Nat.min_le_right _ _)
  { nrows := m, cols := a.cols.vstack b.cols m (Nat.min_le_left _ _) hm, small := hm }

theorem toRows_vstack' (a b : DataFrame σ) : (a.vstack b).toRows = (a.toRows ++ b.toRows).take maxRows := by
  apply List.ext_getElem
  · simp [length_toRows, vstack, Nat.min_comm]
  · intro i h1 h2
    have e : (a.vstack b).toRows[i] = (a.vstack b).row ⟨i, by simpa [length_toRows] using h1⟩ := by
      simp [toRows]
    rw [e, List.getElem_take, List.getElem_append]
    show Cols.row _ _ = _
    simp only [vstack, Cols.row_vstack, length_toRows]
    split <;> simp [toRows, row]

/-- **Especificação de `vstack`** (vale sempre que o resultado cabe). -/
theorem toRows_vstack (a b : DataFrame σ) (h : a.nrows + b.nrows ≤ maxRows) :
    (a.vstack b).toRows = a.toRows ++ b.toRows := by
  rw [toRows_vstack', List.take_of_length_le (by simpa [length_toRows] using h)]

/-- Junta os frames dois a dois. -/
def stackPairs : List (DataFrame σ) → List (DataFrame σ)
  | a :: b :: rest => a.vstack b :: stackPairs rest
  | l => l

/-- Repete `stackPairs` até sobrar um frame (`fuel`: número de frames). -/
def concatGo : (fuel : Nat) → List (DataFrame σ) → DataFrame σ
  | _, [] => ofRows σ []
  | _, [a] => a
  | 0, a :: rest => rest.foldl vstack a
  | k + 1, l => concatGo k (stackPairs l)

/-- `pl.concat(dfs)` (vertical): as linhas de todos os frames, na ordem da lista. -/
def concat (dfs : List (DataFrame σ)) : DataFrame σ := concatGo dfs.length dfs

theorem take_append_congr {α : Type} (m : Nat) {x x' y y' : List α} (hx : x.take m = x'.take m)
    (hy : y.take m = y'.take m) : (x ++ y).take m = (x' ++ y').take m := by
  have key : ∀ x y : List α, (x ++ y).take m = (x.take m ++ y.take m).take m := by
    intro x y
    simp only [List.take_append, List.take_take, Nat.min_self, List.length_take]
    congr 1
    by_cases h : x.length ≤ m
    · rw [Nat.min_eq_right h, Nat.min_eq_left (by omega)]
    · rw [show m - x.length = 0 by omega, show m - min m x.length = 0 by omega]; simp
  rw [key x y, key x' y', hx, hy]

theorem flatMap_stackPairs (l : List (DataFrame σ)) :
    ((stackPairs l).flatMap toRows).take maxRows = (l.flatMap toRows).take maxRows := by
  induction l using stackPairs.induct with
  | case1 a b rest ih =>
    simp only [stackPairs, List.flatMap_cons, ← List.append_assoc]
    exact take_append_congr _ (by rw [toRows_vstack', List.take_take, Nat.min_self]) ih
  | case2 l h => rw [stackPairs]; exact h

theorem toRows_concatGo (k : Nat) (l : List (DataFrame σ)) :
    (concatGo k l).toRows = (l.flatMap toRows).take maxRows := by
  have one : ∀ a : DataFrame σ, a.toRows = a.toRows.take maxRows := fun a =>
    (List.take_of_length_le (by rw [length_toRows]; exact maxRows_of_small a.small)).symm
  induction k, l using concatGo.induct with
  | case1 => simp [concatGo, toRows_ofRows]
  | case2 _ a => simpa [concatGo] using one a
  | case3 a rest _ =>
    simp only [concatGo]
    have : ∀ (rest : List (DataFrame σ)) (a : DataFrame σ),
        (rest.foldl vstack a).toRows = (a.toRows ++ rest.flatMap toRows).take maxRows := by
      intro rest
      induction rest with
      | nil => intro a; simpa using one a
      | cons b rest ih =>
        intro a
        rw [List.foldl_cons, ih, List.flatMap_cons, ← List.append_assoc]
        exact take_append_congr _ (by rw [toRows_vstack', List.take_take, Nat.min_self]) rfl
    rw [this, List.flatMap_cons]
  | case4 k l _ _ ih => rw [concatGo, ih, flatMap_stackPairs] <;> assumption

/-- **Especificação de `concat`**, sem hipóteses. -/
theorem toRows_concat' (dfs : List (DataFrame σ)) :
    (concat dfs).toRows = (dfs.flatMap toRows).take maxRows := toRows_concatGo _ _

/-- **Especificação de `concat`**: concatenar frames é concatenar as listas de linhas (vale
sempre que o total cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_concat (dfs : List (DataFrame σ)) (h : (dfs.map nrows).sum ≤ maxRows) :
    (concat dfs).toRows = dfs.flatMap toRows := by
  rw [toRows_concat', List.take_of_length_le]
  simpa [List.length_flatMap, length_toRows] using h

/-- O número de linhas é a soma. -/
theorem nrows_concat (dfs : List (DataFrame σ)) (h : (dfs.map nrows).sum ≤ maxRows) :
    (concat dfs).nrows = (dfs.map nrows).sum := by
  rw [← length_toRows, toRows_concat dfs h]
  simp [List.length_flatMap, length_toRows]

end DataFrame
end Tabulean
