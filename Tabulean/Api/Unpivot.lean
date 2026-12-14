import Tabulean.Api.Concat
import Tabulean.Api.Join
import Tabulean.Api.Repeat

/-! # `unpivot`: de colunas para linhas

`df.unpivot ["b", "c"] (index := ["a"])` dá uma linha para cada linha de `df` e cada coluna de `on`: as colunas de `index`,
o nome da coluna e o valor. Primeiro todas as linhas da primeira coluna, depois as da segunda, como no polars. As colunas
de `on` precisam ter o mesmo tipo, e isso é conferido na compilação. -/

namespace Tabulean

/-- As colunas `on` de `σ`, todas do tipo `u`, com o nome de cada uma. -/
class UnpivotOn (σ : Schema) (on : List String) (u : outParam DType) where
  cols : {n : Nat} → Cols σ n → List (String × Column u n)
  row : Row σ → List (String × Option u.Val)
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).map (fun c => (c.1, c.2.get i)) = row (cs.row i)
  names : ∀ {n : Nat} (cs : Cols σ n), (cols cs).map (·.1) = on
  names_row : ∀ r, (row r).map (·.1) = on

instance UnpivotOn.one {σ : Schema} {k : String} {u : DType} [H : HasIdx σ k u] : UnpivotOn σ [k] u where
  cols cs := [(k, cs.getIdx H.idx)]
  row r := [(k, r.getIdx H.idx)]
  row_cols cs i := by simp [Cols.row_getIdx]
  names _ := rfl
  names_row _ := rfl

instance UnpivotOn.cons {σ : Schema} {k k' : String} {ks : List String} {u : DType} [H : HasIdx σ k u] [U : UnpivotOn σ (k' :: ks) u] :
    UnpivotOn σ (k :: k' :: ks) u where
  cols cs := (k, cs.getIdx H.idx) :: U.cols cs
  row r := (k, r.getIdx H.idx) :: U.row r
  row_cols cs i := by rw [List.map_cons, U.row_cols, Cols.row_getIdx]
  names cs := by rw [List.map_cons, U.names]
  names_row r := by rw [List.map_cons, U.names_row]

/-- O texto `s` em `n` linhas, copiado em bytes. -/
def Column.constText (s : String) (n : Nat) (h : n * 8 < USize.size) (T : Nat) : Column .utf8 n :=
  Nat.one_mul n ▸ (Column.ofFnDense (t := .utf8) 1 (fun _ => s) (by have := USize.le_size; omega)).repeatEach n (by rw [Nat.one_mul]; exact h) T

theorem Column.get_constText (s : String) (n : Nat) (h) (T : Nat) (i : Fin n) : (constText s n h T).get i = some s := by
  have key : ∀ (m : Nat) (e : m = n) (c : Column .utf8 m), (∀ j, c.get j = some s) → ∀ i, (e ▸ c : Column .utf8 n).get i = some s := by
    intro m e c hc; subst e; exact hc
  refine key _ (Nat.one_mul n) _ (fun j => ?_) i
  rw [Column.get_repeatEach, Column.get_ofFnDense, DType.canon_id]

namespace DataFrame
variable {σ κ ρ : Schema} {u : DType}

/-- As linhas de `unpivot`: para cada nome de `on`, todas as linhas, com as colunas de `index`, o nome e o valor da coluna `j` de `on`. -/
def unpivotList (df : DataFrame σ) (on index : List String) (variableName valueName : String) [P : Project σ index κ] [U : UnpivotOn σ on u]
    [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ] : List (Row ρ) :=
  on.zipIdx.flatMap fun (nm, j) => df.toRows.map fun r => S.row (P.row r) (some nm, ((U.row r)[j]?.map (·.2)).join, ())

/-- `unpivot(on, index=, variable_name=, value_name=)`: uma linha para cada linha de `df` e cada coluna de `on`, com as colunas
de `index`, o nome da coluna e o valor. -/
def unpivot (df : DataFrame σ) (on : List String) (index : List String := []) (variableName : String := "variable") (valueName : String := "value")
    [P : Project σ index κ] [U : UnpivotOn σ on u] [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ]
    (_distinct : ρ.Distinct := by distinct_columns) : DataFrame ρ :=
  let T := if df.nrows < 65536 then 1 else 16
  let ix := P.cols df.cols
  concat ((U.cols df.cols).map fun c =>
    { nrows := df.nrows, small := df.small
      cols := S.cols ix (.cons variableName (.constText c.1 df.nrows df.small T) (.cons valueName c.2 .nil)) })

/-- **Especificação de `unpivot`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_unpivot (df : DataFrame σ) (on index : List String) (variableName valueName : String)
    [P : Project σ index κ] [U : UnpivotOn σ on u] [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ] {hd : ρ.Distinct}
    (hsize : on.length * df.nrows ≤ maxRows) :
    (df.unpivot on index variableName valueName hd).toRows = df.unpivotList on index variableName valueName := by
  have hn := U.names df.cols
  have hl : (U.cols df.cols).length = on.length := by have := congrArg List.length hn; rwa [List.length_map] at this
  unfold unpivot unpivotList
  rw [toRows_concat _ (by
    have : ∀ l : List (String × Column u df.nrows), (l.map fun _ => df.nrows).sum = l.length * df.nrows := fun l => by
      rw [List.map_const', List.sum_replicate_nat]
    rw [List.map_map]; exact Nat.le_trans (Nat.le_of_eq ((this _).trans (by rw [hl]))) hsize)]
  generalize (if df.nrows < 65536 then 1 else 16) = T
  have hz : on.zipIdx = (U.cols df.cols).zipIdx.map fun c => (c.1.1, c.2) := by
    conv => lhs; rw [← hn]
    rw [List.zipIdx_map]; rfl
  rw [hz, List.flatMap_map, List.flatMap_map]
  conv => lhs; rw [← List.zipIdx_map_fst 0 (U.cols df.cols), List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro ⟨c, j⟩ hc
  have hj : (U.cols df.cols)[j]? = some c := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hc
  simp only [toRows, List.map_ofFn, Function.comp_def]
  congr 1; funext i
  show (S.cols _ _).row i = _
  rw [S.row_cols, P.row_cols]
  have : (U.row (df.row i))[j]? = some (c.1, c.2.get i) := by
    show (U.row (df.cols.row i))[j]? = _
    rw [← U.row_cols, List.getElem?_map, hj]; rfl
  rw [this]
  show S.row _ ((Column.constText c.1 df.nrows df.small T).get i, c.2.get i, ()) = _
  rw [Column.get_constText]; rfl

end DataFrame
end Tabulean
