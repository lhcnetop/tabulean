import Tabulean.Compute.Agg

/-! Filtro paralelo, provado igual a `filterMask`.

* `selIdxT`: os índices selecionados são calculados por blocos de `blockSize` linhas em `T`
  tarefas e concatenados em ordem (`selIdxT_eq : selIdxT n p T = selIdx n p`).
* `filterMaskT`: seleção paralela + gather com uma tarefa por coluna; o predicado da máscara
  é especializado fora do laço conforme a máscara tenha ou não bitmap de validade.
  `filterMaskT_eq : df.filterMaskT mask T = df.filterMask mask`. -/

set_option linter.deprecated false

namespace Tabulean

theorem foldR_pushIf {n : Nat} (p : Fin n → Bool) (lo hi : Nat) (acc : Array (Fin n)) :
    foldR (fun arr i => if p i then arr.push i else arr) lo hi acc
      = acc ++ foldR (fun arr i => if p i then arr.push i else arr) lo hi #[] := by
  induction h : hi - lo generalizing lo acc with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]; simp
  | succ k ih =>
    by_cases hn : lo < n
    · rw [foldR_step _ lo hi acc (by omega) hn, foldR_step _ lo hi #[] (by omega) hn,
        ih (lo + 1) _ (by omega), ih (lo + 1) (if p ⟨lo, hn⟩ then (#[] : Array (Fin n)).push ⟨lo, hn⟩ else #[]) (by omega)]
      by_cases hp : p ⟨lo, hn⟩ <;> simp [hp]
    · rw [foldR_stop _ lo hi acc (by omega), foldR_stop _ lo hi #[] (by omega)]; simp

namespace DataFrame
variable {σ : Schema}

/-- `selIdx` em paralelo (blocos de `blockSize` linhas, `T` tarefas). -/
@[inline] def selIdxT (n : Nat) (p : Fin n → Bool) (T : Nat) : Array (Fin n) :=
  parCombine (nBlocks n)
    (fun b => foldR (fun arr i => if p i then arr.push i else arr) (b.val * blockSize) ((b.val + 1) * blockSize) #[])
    (· ++ ·) #[] T

theorem selIdxT_eq (n : Nat) (p : Fin n → Bool) (T : Nat) : selIdxT n p T = selIdx n p := by
  rw [selIdxT, parCombine_eq, foldR_blocks _ #[] blockSize (nBlocks n) (nBlocks_cover n) (· ++ ·)
    (fun acc lo hi => (foldR_pushIf p lo hi acc).symm), selIdx_eq_selIdxF]
  rfl

theorem take_arr_congr (df : DataFrame σ) (a b : Array (Fin df.nrows)) (e : a = b) (h1 h2) :
    df.take (m := a.size) (fun j => a[j]) h1 = df.take (m := b.size) (fun j => b[j]) h2 := by
  subst e; rfl

@[inline] def filterIdxT (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) : DataFrame σ :=
  df.takeT (fun j : Fin (selIdxT df.nrows p T).size => (selIdxT df.nrows p T)[j])
    (by rw [selIdxT_eq]; have := selIdx_size_le df.nrows p; have := df.small; omega) T

theorem filterIdxT_eq (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) :
    df.filterIdxT p T = df.filterIdx p := by
  unfold filterIdxT filterIdx
  rw [takeT_eq]
  exact take_arr_congr df _ _ (selIdxT_eq df.nrows p T) _ _

/-- `filterMask` com seleção e gather paralelos (`T` tarefas); igual a `filterMask`. -/
def filterMaskT (df : DataFrame σ) (mask : Column .bool df.nrows) (T : Nat) : DataFrame σ :=
  match mask.valid with
  | none => df.filterIdxT (fun i => DType.load .bool mask.data i) T
  | some v => df.filterIdxT (fun i => v.get i && DType.load .bool mask.data i) T

theorem filterMaskT_eq (df : DataFrame σ) (mask : Column .bool df.nrows) (T : Nat) :
    df.filterMaskT mask T = df.filterMask mask := by
  unfold filterMaskT filterMask
  cases mask with
  | mk d vl => cases vl <;> (simp only; rw [filterIdxT_eq]; rfl)

/-- Filtro por valor de uma coluna, sem materializar a máscara: mantém as linhas em que a
coluna `nm` é não nula e satisfaz `f`. Seleção e gather paralelos (`T`).
Especificação: `filterBy_eq` (é `filter` sobre as linhas). -/
@[inline] def filterBy (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (f : t.Val → Bool)
    (T : Nat := 1) : DataFrame σ :=
  let c := df.col nm
  match c.valid with
  | none => df.filterIdxT (fun i => f (t.load c.data i)) T
  | some v => df.filterIdxT (fun i => v.get i && f (t.load c.data i)) T

theorem filterBy_eq (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (f : t.Val → Bool) (T : Nat) :
    df.filterBy nm f T = df.filter (fun r => (r.get nm).any f) := by
  have key : (fun i => ((df.row i).get nm).any f) = fun i =>
      (df.col nm).validAt i && f (t.load (df.col nm).data i) := by
    funext i; rw [row_get, Column.get_eq_validAt]; cases (df.col nm).validAt i <;> rfl
  unfold filterBy filter
  rw [key]
  generalize hc : df.col nm = c
  cases c with
  | mk d vl => cases vl <;> (simp only [Column.validAt]; rw [filterIdxT_eq]; try rfl)

end DataFrame
end Tabulean
