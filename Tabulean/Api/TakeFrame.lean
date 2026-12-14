import Tabulean.Api.Take
import Tabulean.Compute.SelBuf

/-! # Linhas escolhidas de um dataframe

`DataFrame.takeArr` é `take` com `Cols.takeIx`: o texto é copiado em bytes e, se forem todas as linhas em
ordem, nada é copiado. `filterE`, `dropNulls`, `dropNullsIn` e `unique` terminam aqui. `takeFn` recebe os
índices como função: o `sort` lê a permutação dele direto, sem montar um `Array`.

As linhas são as mesmas de `take` e de `filterIdx`; os buffers podem não ser (o texto de linhas nulas, por
exemplo, não é o mesmo). Por isso os teoremas falam de `toRows`. -/

namespace Tabulean

/-- `gather`, com o texto copiado em bytes. Um caso por tipo, para cada um ter o seu laço. -/
@[specialize] def Column.takeFn {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    Column t m :=
  match t, c with
  | .utf8, c => { data := StrBuf.take c.data idx (fun _ => true) h T, valid := c.valid.map (·.gather idx h) }
  | .bool, c => c.gather idx h
  | .int32, c => c.gather idx h
  | .int64, c => c.gather idx h
  | .float64, c => c.gather idx h
  | .float32, c => c.gather idx h
  | .timestamp, c => c.gather idx h

theorem Column.get_takeFn {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h) (T : Nat) (j : Fin m) :
    (c.takeFn idx h T).get j = c.get (idx j) := by
  cases t with
  | utf8 =>
    obtain ⟨d, v⟩ := c
    have := StrBuf.load_take d idx (fun _ => true) h T j rfl
    cases v with
    | none => exact congrArg some this
    | some v =>
      show (if (v.gather _ h).get j then some (StrBuf.load _ j) else none) = _
      rw [Bitmap.get_gather]
      exact congrArg (fun x => if v.get (idx j) = true then some x else none) this
  | _ => exact get_gather c _ h j

/-- Uma tarefa por coluna se `T > 1`; o texto é cortado em blocos. -/
@[specialize] def Cols.takeFn : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Fin n) → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _ => .nil
  | (_, t) :: _, _, _, .cons nm c rest, idx, h, T =>
    if T ≤ 1 ∨ t = .utf8 then
      let c' := c.takeFn idx h T
      .cons nm c' (rest.takeFn idx h T)
    else
      let tk := Task.spawn fun _ => c.takeFn idx h 1
      let rest' := rest.takeFn idx h T
      .cons nm tk.get rest'

theorem Cols.row_takeFn {σ : Schema} {n m : Nat} (cs : Cols σ n) (idx : Fin m → Fin n) (h) (T : Nat) (j : Fin m) :
    (cs.takeFn idx h T).row j = cs.row (idx j) := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    rw [takeFn.eq_def]
    simp only
    split <;> (show (_, _) = _; rw [ih]; simp only [Task.spawn, Column.get_takeFn]; rfl)

namespace DataFrame
variable {σ : Schema}

/-- As linhas `idx 0, idx 1, …`, com até `T` tarefas. -/
@[inline] def takeFn (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h : m * 8 < USize.size) (T : Nat) : DataFrame σ :=
  { nrows := m, cols := df.cols.takeFn idx h T, small := h }

theorem toRows_takeFn (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h) (T : Nat) :
    (df.takeFn idx h T).toRows = (List.ofFn idx).map df.row := by
  rw [List.map_ofFn]
  show List.ofFn (fun j => (df.cols.takeFn idx _ T).row j) = _
  congr 1; funext j
  exact Cols.row_takeFn ..

/-- As linhas `a[0], a[1], …`, com até `T` tarefas. -/
def takeArr (df : DataFrame σ) (a : Array (Fin df.nrows)) (h : a.size * 8 < USize.size) (T : Nat) : DataFrame σ :=
  { nrows := a.size, cols := df.cols.takeIx a rfl h T, small := h }

theorem toRows_takeArr (df : DataFrame σ) (a : Array (Fin df.nrows)) (h) (T : Nat) :
    (df.takeArr a h T).toRows = a.toList.map df.row := by
  rw [← ofFn_getElem_map]
  show List.ofFn (fun j => (df.cols.takeIx a rfl _ T).row j) = _
  congr 1; funext j
  exact Cols.row_takeIx ..

/-- As linhas em que `p` vale: seleção em blocos e cópia, com até `T` tarefas. Com mais de uma, os índices
vão num buffer de 32 bits (`selBuf?`). Se todas as linhas ficam, nada é copiado. -/
@[inline] def filterSel (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) : DataFrame σ :=
  let seq : Unit → DataFrame σ := fun _ =>
    let a := selIdxT df.nrows p T
    have h : a.size * 8 < USize.size := by
      rw [show a = _ from selIdxT_eq ..]; have := selIdx_size_le df.nrows p; have := df.small; omega
    df.takeArr a h T
  if hn : 1 < T ∧ 0 < df.nrows then
    match selBuf? df.nrows p T with
    | some ⟨m, b⟩ =>
      if h : m < df.nrows then df.takeFn (selAt hn.2 b) (by have := df.small; omega) T else seq ()
    | none => seq ()
  else seq ()

/-- **`filterSel` tem as linhas de `filterIdx`.** -/
theorem toRows_filterSel (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) :
    (df.filterSel p T).toRows = (df.filterIdx p).toRows := by
  have hs : ∀ h, (df.takeArr (selIdxT df.nrows p T) h T).toRows = (df.filterIdx p).toRows := fun h => by
    rw [toRows_takeArr, selIdxT_eq, filterIdx, toRows_take, ofFn_getElem_map]
  unfold filterSel
  simp only
  split
  · rename_i hn
    split
    · rename_i m b hb
      split
      · rw [toRows_takeFn, selBuf?_spec hn.2 hb, filterIdx, toRows_take, ofFn_getElem_map]
      · exact hs _
    · exact hs _
  · exact hs _

end DataFrame
end Tabulean
