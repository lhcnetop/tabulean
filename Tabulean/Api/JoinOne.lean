import Tabulean.Api.Schema
import Tabulean.Api.TakeFrame
import Tabulean.Api.TakeLook

/-! # Montar o join em que cada linha da esquerda tem no máximo um par

`df.joinOne right b keep T` junta `df` com as colunas `right` já escolhidas, a partir dos códigos de
`Chain.look?`. Se todas as linhas ficam (left join, ou inner join em que todas têm par), as colunas da esquerda
saem sem cópia. `toRows_joinOne`: são as linhas da definição. -/

namespace Tabulean
namespace DataFrame
variable {σ τ ρ : Schema} {nr : Nat}

/-- `keep`: as linhas sem par ficam, com nulos à direita. -/
def joinOne (df : DataFrame σ) (right : Cols τ nr) (b : Buf UInt32 df.nrows) (keep : Bool) (T : Nat) [A : SAppend σ τ ρ] : DataFrame ρ :=
  let full := Chain.allT (fun j => (b.get j - 1).toNat < nr) T
  let all : DataFrame ρ := { nrows := df.nrows, small := df.small, cols := A.cols df.cols (right.takeLook b full df.small T) }
  if keep || full then all else all.filterSel (fun j => (b.get j - 1).toNat < nr) T

theorem toRows_joinOne (df : DataFrame σ) (right : Cols τ nr) (b : Buf UInt32 df.nrows) (keep : Bool) (T : Nat) [A : SAppend σ τ ρ] :
    (df.joinOne right b keep T).toRows = (List.finRange df.nrows).flatMap fun i =>
      match Chain.rowsOf nr (b.get i) with
      | r :: _ => [A.row (df.row i) (right.row r)]
      | [] => if keep then [A.row (df.row i) (Row.nulls τ)] else [] := by
  have hfull : Chain.allT (fun j => decide ((b.get j - 1).toNat < nr)) T = true → ∀ j, (b.get j - 1).toNat < nr :=
    fun h j => of_decide_eq_true ((Chain.allT_iff _ _).mp h j)
  unfold joinOne
  simp only
  generalize hF : Chain.allT (fun j => decide ((b.get j - 1).toNat < nr)) T = full at hfull
  let all : DataFrame ρ := { nrows := df.nrows, small := df.small, cols := A.cols df.cols (right.takeLook b full df.small T) }
  have hrow : ∀ j : Fin df.nrows, all.row j =
      A.row (df.row j) (match Chain.rowsOf nr (b.get j) with | r :: _ => right.row r | [] => Row.nulls τ) := fun j => by
    show (A.cols _ _).row j = _
    rw [A.row_cols, Cols.row_takeLook _ _ _ hfull]; rfl
  split
  · rename_i hk
    rw [show DataFrame.toRows _ = (List.finRange df.nrows).map all.row by
      simp [toRows, List.finRange, List.map_ofFn]; rfl, ← List.flatMap_singleton' (l := List.map _ _), List.flatMap_map]
    show (List.finRange df.nrows).flatMap _ = _
    congr 1; funext i
    show [all.row i] = _
    rw [hrow]
    by_cases hv : (b.get i - 1).toNat < nr
    · rw [Chain.rowsOf_of_lt hv]
    · have : keep = true := by
        cases keep with
        | true => rfl
        | false => exact absurd (hfull (by simpa using hk) i) hv
      rw [Chain.rowsOf_of_ge hv]; simp [this]
  · rename_i hk
    have hk : keep = false := by cases keep <;> simp_all
    show (all.filterSel _ T).toRows = _
    rw [toRows_filterSel, filterIdx, toRows_take, ofFn_getElem_map, selIdx, Array.toList_filter,
      show (Array.finRange _).toList = List.finRange df.nrows by simp [Array.finRange, List.finRange]]
    show ((List.finRange df.nrows).filter _).map all.row = _
    generalize List.finRange df.nrows = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, ← ih, List.filter_cons]
      by_cases hv : (b.get i - 1).toNat < nr
      · rw [Chain.rowsOf_of_lt hv]
        simp only [hv, decide_true, ite_true, List.map_cons, hrow, Chain.rowsOf_of_lt hv]; rfl
      · rw [Chain.rowsOf_of_ge hv]
        simp [hv, hk]

end DataFrame
end Tabulean
