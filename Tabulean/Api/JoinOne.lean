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

/-- O par da linha `i`; sem par (não acontece nas linhas escolhidas), a linha 0. -/
@[inline] def partner {nl : Nat} (h0 : 0 < nr) (b : Buf UInt32 nl) (i : Fin nl) : Fin nr :=
  let v := (b.get i - 1).toNat
  if h : v < nr then ⟨v, h⟩ else ⟨0, h0⟩

/-- As linhas que têm par. As escolhidas são achadas antes, e cada coluna dos dois lados é copiada uma vez só.
`all`: todas as linhas, para quando os índices não cabem num buffer. -/
def innerOne (df : DataFrame σ) (right : Cols τ nr) (b : Buf UInt32 df.nrows) (T : Nat) (all : Unit → DataFrame ρ) (hall : (all ()).nrows = df.nrows)
    [A : SAppend σ τ ρ] : DataFrame ρ :=
  let seq : Unit → DataFrame ρ := fun _ => (all ()).filterSel (fun j => (b.get (hall ▸ j) - 1).toNat < nr) T
  if h0 : 0 < df.nrows ∧ 0 < nr then
    match selBuf? df.nrows (fun j => (b.get j - 1).toNat < nr) T with
    | some ⟨m, s⟩ =>
      if h : m ≤ df.nrows then
        have hm : m * 8 < USize.size := by have := df.small; omega
        { nrows := m, small := hm
          cols := A.cols (df.cols.takeFn (selAt h0.1 s) hm T) (right.takeFn (fun j => partner h0.2 b (selAt h0.1 s j)) hm T) }
      else seq ()
    | none => seq ()
  else seq ()

/-- `keep`: as linhas sem par ficam, com nulos à direita. -/
def joinOne (df : DataFrame σ) (right : Cols τ nr) (b : Buf UInt32 df.nrows) (keep : Bool) (T : Nat) [A : SAppend σ τ ρ] : DataFrame ρ :=
  let full := Chain.allT (fun j => (b.get j - 1).toNat < nr) T
  let all : Unit → DataFrame ρ := fun _ => { nrows := df.nrows, small := df.small, cols := A.cols df.cols (right.takeLook b full df.small T) }
  if keep || full then all () else df.innerOne right b T all rfl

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
    have hsel : (selIdx df.nrows fun j => decide ((b.get j - 1).toNat < nr)).toList =
        (List.finRange df.nrows).filter fun j => decide ((b.get j - 1).toNat < nr) := by
      rw [selIdx, Array.toList_filter, show (Array.finRange _).toList = List.finRange df.nrows by simp [Array.finRange, List.finRange]]
    -- as linhas escolhidas, com `g i` no lugar da linha `i`
    have pick : ∀ g : Fin df.nrows → Row ρ, (∀ i, (hv : (b.get i - 1).toNat < nr) → g i = A.row (df.row i) (right.row ⟨_, hv⟩)) →
        ((List.finRange df.nrows).filter fun j => decide ((b.get j - 1).toNat < nr)).map g = (List.finRange df.nrows).flatMap fun i =>
          match Chain.rowsOf nr (b.get i) with
          | r :: _ => [A.row (df.row i) (right.row r)]
          | [] => if keep then [A.row (df.row i) (Row.nulls τ)] else [] := by
      intro g hg
      generalize List.finRange df.nrows = l
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons, ← ih, List.filter_cons]
        by_cases hv : (b.get i - 1).toNat < nr
        · rw [Chain.rowsOf_of_lt hv]
          simp only [hv, decide_true, ite_true, List.map_cons, hg i hv]; rfl
        · rw [Chain.rowsOf_of_ge hv]
          simp [hv, hk]
    have hseq : (all.filterSel (fun j => decide ((b.get j - 1).toNat < nr)) T).toRows =
        ((List.finRange df.nrows).filter fun j => decide ((b.get j - 1).toNat < nr)).map all.row := by
      rw [toRows_filterSel, filterIdx, toRows_take, ofFn_getElem_map]
      exact congrArg (List.map all.row) hsel
    have hseq := hseq.trans (pick all.row fun i hv => by rw [hrow, Chain.rowsOf_of_lt hv])
    unfold innerOne
    simp only
    split
    · rename_i h0
      split
      · rename_i m s hs
        split
        · refine Eq.trans ?_ (pick (fun i => A.row (df.row i) (right.row (partner h0.2 b i))) fun i hv => by simp only [partner, hv, dite_true])
          rw [← hsel, ← selBuf?_spec h0.1 hs, List.map_ofFn]
          show List.ofFn (fun j => (A.cols _ _).row j) = _
          congr 1; funext j
          rw [A.row_cols, Cols.row_takeFn, Cols.row_takeFn]; rfl
        · exact hseq
      · exact hseq
    · exact hseq

end DataFrame
end Tabulean
