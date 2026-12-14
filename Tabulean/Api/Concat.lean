import Tabulean.Api.Agg
import Tabulean.Compute.Concat

/-! # `concat` vertical (`pl.concat(dfs)`, `df.vstack(other)`)

`DataFrame.concat [a, b, c]` junta as linhas, na ordem. Os frames têm o mesmo schema `σ` no
tipo, então nomes, tipos ou ordem de colunas diferentes são erro de compilação (o polars dá
`ShapeError`/`SchemaError` em execução). Lista vazia dá um frame vazio (no polars é erro: lá
não se sabe o schema).

O contrato é `toRows_concat'`, sem hipóteses: as linhas são a concatenação das linhas, cortada
em `maxRows` (≥ 2^61 − 1 em 64 bits, como em `ofRows`). `toRows_concat` é a forma usual, quando
o total cabe.

Os buffers são copiados em bloco, uma vez só, qualquer que seja o número de frames, com uma tarefa
por coluna (`Compute/Concat.lean`). -/

namespace Tabulean

/-- Empilha duas colunas; `m ≤ a + b` linhas. -/
def Column.vstack {t : DType} {a b : Nat} (x : Column t a) (y : Column t b) (m : Nat) (_hm : m ≤ a + b)
    (h : m * 8 < USize.size) : Column t m :=
  Column.cat [⟨a, x⟩, ⟨b, y⟩] m h

namespace Cols

def head {nm : String} {t : DType} {σ : Schema} {n : Nat} : Cols ((nm, t) :: σ) n → Column t n
  | .cons _ c _ => c

def tail {nm : String} {t : DType} {σ : Schema} {n : Nat} : Cols ((nm, t) :: σ) n → Cols σ n
  | .cons _ _ rest => rest

/-- Junta as colunas de cada frame, uma tarefa por coluna se `par`. -/
def cat : {σ : Schema} → Pieces (Cols σ) → (m : Nat) → m * 8 < USize.size → (par : Bool) → Cols σ m
  | [], _, _, _, _ => .nil
  | (nm, _) :: _, ps, m, h, par =>
    if par then
      let c := Task.spawn fun _ => Column.cat (ps.map fun p => ⟨p.1, p.2.head⟩) m h
      let rest := cat (ps.map fun p => ⟨p.1, p.2.tail⟩) m h par
      .cons nm c.get rest
    else .cons nm (Column.cat (ps.map fun p => ⟨p.1, p.2.head⟩) m h) (cat (ps.map fun p => ⟨p.1, p.2.tail⟩) m h par)

/-- Uma linha a partir do primeiro valor e do resto. -/
def consRow {nm : String} {t : DType} {σ : Schema} (x : Option t.Val) (r : Row σ) : Row ((nm, t) :: σ) := (x, r)

theorem rows_cons {nm : String} {t : DType} {σ : Schema} {n : Nat} (cs : Cols ((nm, t) :: σ) n) :
    List.ofFn cs.row = List.zipWith consRow cs.head.toL (List.ofFn cs.tail.row) := by
  cases cs
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp only [List.getElem_ofFn, List.getElem_zipWith, Column.toL]; rfl

/-- As linhas de `cat` são as linhas dos frames, uma depois da outra. -/
theorem rows_cat {σ : Schema} (ps : Pieces (Cols σ)) (m : Nat) (h) (par : Bool) (hm : m ≤ (ps.map (·.1)).sum) :
    List.ofFn (cat ps m h par).row = (ps.flatMap (fun p => List.ofFn p.2.row)).take m := by
  induction σ with
  | nil =>
    apply List.ext_getElem
    · simp [List.length_flatMap]; omega
    · intro i _ _; exact Subsingleton.elim (α := Unit) _ _
  | cons c σ ih =>
    obtain ⟨nm, t⟩ := c
    have e : cat ps m h par = .cons nm (Column.cat (ps.map fun p => ⟨p.1, p.2.head⟩) m h)
        (cat (ps.map fun p => ⟨p.1, p.2.tail⟩) m h par) := by
      conv => lhs; rw [cat]
      split <;> rfl
    have hs {P : Nat → Type} (f : (n : Nat) → Cols ((nm, t) :: σ) n → P n) :
        m ≤ ((ps.map fun p => (⟨p.1, f p.1 p.2⟩ : (n : Nat) × P n)).map (·.1)).sum := by
      rw [List.map_map]; exact hm
    rw [rows_cons, e]
    show List.zipWith consRow (Column.cat _ m h).toL (List.ofFn (cat _ m h par).row) = _
    rw [Column.toL_cat _ _ _ (hs fun _ c => c.head), ih _ (hs fun _ c => c.tail), ← List.take_zipWith,
      List.flatMap_map, List.flatMap_map, Cat.zipWith_flatMap _ _ _ _ (fun p => by simp)]
    simp only [rows_cons]

end Cols

/-- Empilha colunas de mesmo schema. -/
def Cols.vstack {σ : Schema} {a b : Nat} (xs : Cols σ a) (ys : Cols σ b) (m : Nat) (_hm : m ≤ a + b)
    (h : m * 8 < USize.size) : Cols σ m :=
  Cols.cat [⟨a, xs⟩, ⟨b, ys⟩] m h (m ≥ 65536)

theorem Cols.row_vstack {σ : Schema} {a b : Nat} (xs : Cols σ a) (ys : Cols σ b) (m : Nat) (hm h) (i : Fin m) :
    (xs.vstack ys m hm h).row i =
      if hi : i.val < a then xs.row ⟨i.val, hi⟩ else ys.row ⟨i.val - a, by omega⟩ := by
  have e := Cols.rows_cat [⟨a, xs⟩, ⟨b, ys⟩] m h (m ≥ 65536) (by simpa using hm)
  have := congrArg (·[i.val]?) e
  simp only [List.getElem?_take, i.isLt, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getElem?_append, List.length_ofFn] at this
  rw [List.getElem?_eq_getElem (by simp)] at this
  split
  · rename_i hi
    rw [ite_eq_left hi, List.getElem?_eq_getElem (by simpa using hi)] at this
    simpa [Cols.vstack] using this
  · rename_i hi
    rw [ite_eq_right hi, List.getElem?_eq_getElem (by simp; omega)] at this
    simpa [Cols.vstack] using this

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

/-- `pl.concat(dfs)` (vertical): as linhas de todos os frames, na ordem da lista. -/
def concat (dfs : List (DataFrame σ)) : DataFrame σ :=
  match dfs with
  | [a] => a
  | dfs =>
    let m := min (dfs.map nrows).sum maxRows
    have hm : m * 8 < USize.size := maxRows_spec (Nat.min_le_right _ _)
    { nrows := m, cols := Cols.cat (dfs.map fun d => ⟨d.nrows, d.cols⟩) m hm (m ≥ 65536), small := hm }

/-- **Especificação de `concat`**, sem hipóteses. -/
theorem toRows_concat' (dfs : List (DataFrame σ)) :
    (concat dfs).toRows = (dfs.flatMap toRows).take maxRows := by
  unfold concat
  split
  · rename_i a
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (List.take_of_length_le (by rw [length_toRows]; exact maxRows_of_small a.small)).symm
  · simp only
    refine (Cols.rows_cat _ _ _ _ (by rw [List.map_map]; exact Nat.min_le_left _ _)).trans ?_
    rw [List.flatMap_map]
    show (dfs.flatMap toRows).take (min (dfs.map nrows).sum maxRows) = _
    have hl : (dfs.flatMap toRows).length = (dfs.map nrows).sum := by simp [List.length_flatMap, length_toRows]
    rw [← hl]
    rcases Nat.le_total (dfs.flatMap toRows).length maxRows with h | h
    · rw [Nat.min_eq_left h, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le h]
    · rw [Nat.min_eq_right h]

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
