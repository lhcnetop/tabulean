import Tabulean.Api.Take
import Tabulean.Api.TakeLook
import Tabulean.Compute.SelBuf
import Tabulean.Compute.GatherPar

/-! # Linhas escolhidas de um dataframe

`DataFrame.takeArr` é `take` com `Cols.takeIx`: o texto é copiado em bytes e, se forem todas as linhas em
ordem, nada é copiado. `filterE`, `dropNulls`, `dropNullsIn` e `unique` terminam aqui. `takeFn` recebe os
índices como função: o `sort` lê a permutação dele direto, sem montar um `Array`.

As linhas são as mesmas de `take` e de `filterIdx`; os buffers podem não ser (o texto de linhas nulas, por
exemplo, não é o mesmo). Por isso os teoremas falam de `toRows`. -/

namespace Tabulean

/-- Os textos `idx 0, idx 1, …`, copiados em bytes: blocos de linhas em `T` filas de tarefas. -/
@[specialize] def Column.takeText {n m : Nat} (c : Column .utf8 n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : Column .utf8 m :=
  blocks (fun q len hq => c.lookBase (fun s j => let i := idx ⟨8 * q + j.val, by omega⟩; (s.start i, s.stop i))
      (fun j : Fin len => idx ⟨8 * q + j.val, by omega⟩) (by omega)) T
    fun _ => c.lookBase (fun s j => let i := idx j; (s.start i, s.stop i)) idx h

theorem Column.get_takeText {n m : Nat} (c : Column .utf8 n) (idx : Fin m → Fin n) (h) (T : Nat) (j : Fin m) :
    (c.takeText idx h T).get j = c.get (idx j) := by
  unfold takeText
  rw [get_blocks h _ _ _ fun q len hq i => by rw [get_lookBase _ _ _ _ _ fun _ => rfl, get_lookBase _ _ _ _ _ fun _ => rfl]]
  exact get_lookBase _ _ _ _ _ fun _ => rfl

/-- `gather` em `T` tarefas. -/
@[specialize] def Column.takeFn {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    Column t m :=
  match t, c with
  | .utf8, c => c.takeText idx h T
  | _, c => c.gatherT idx h T

theorem Column.get_takeFn {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h) (T : Nat) (j : Fin m) :
    (c.takeFn idx h T).get j = c.get (idx j) := by
  cases t <;> unfold takeFn <;> first | exact get_takeText .. | exact get_gatherT ..

/-- Até quantas linhas cada coluna é uma tarefa só. Acima disso, as colunas são feitas uma por vez, cada uma em blocos. -/
def takeWhole : Nat := 262144

/-- As linhas `idx 0, idx 1, …` de todas as colunas, com até `T` tarefas. -/
@[specialize] def Cols.takeFn : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Fin n) → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _ => .nil
  | _ :: _, _, m, .cons nm c rest, idx, h, T =>
    if T ≤ 1 ∨ takeWhole < m then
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

/-- As linhas em que `p` vale, com até `T` tarefas. `r` traz os índices num buffer de 32 bits; sem ele, porque a tabela não cabe neles,
os índices vão num `Array`. Se todas as linhas ficam, nada é copiado. -/
@[inline] def takePicked (df : DataFrame σ) (p : Fin df.nrows → Bool) (r : Option ((m : Nat) × Buf UInt32 m)) (T : Nat) : DataFrame σ :=
  let seq : Unit → DataFrame σ := fun _ =>
    let a := selIdxT df.nrows p T
    have h : a.size * 8 < USize.size := by
      rw [show a = _ from selIdxT_eq ..]; have := selIdx_size_le df.nrows p; have := df.small; omega
    df.takeArr a h T
  if hn : 0 < df.nrows then
    match r with
    | some ⟨m, b⟩ =>
      if h : m < df.nrows then df.takeFn (selAt hn b) (by have := df.small; omega) T else df
    | none => seq ()
  else seq ()

/-- **`takePicked` tem as linhas de `filterIdx`.** -/
theorem toRows_takePicked (df : DataFrame σ) (p : Fin df.nrows → Bool) (r : Option ((m : Nat) × Buf UInt32 m)) (T : Nat)
    (hr : ∀ (hn : 0 < df.nrows) (m : Nat) (b : Buf UInt32 m), r = some ⟨m, b⟩ → List.ofFn (selAt hn b) = (selIdx df.nrows p).toList) :
    (df.takePicked p r T).toRows = (df.filterIdx p).toRows := by
  have hs : ∀ h, (df.takeArr (selIdxT df.nrows p T) h T).toRows = (df.filterIdx p).toRows := fun h => by
    rw [toRows_takeArr, selIdxT_eq, filterIdx, toRows_take, ofFn_getElem_map]
  unfold takePicked
  simp only
  split
  · rename_i hn
    split
    · rename_i m b
      have hb := hr hn m b rfl
      rw [filterIdx, toRows_take, ofFn_getElem_map, ← hb]
      split
      · rw [toRows_takeFn]
      · rename_i hm
        have hl := congrArg List.length hb
        rw [selIdx, Array.toList_filter] at hb hl
        rw [show (Array.finRange df.nrows).toList = List.finRange df.nrows by simp [Array.finRange, List.finRange]] at hb hl
        have h1 := List.length_filter_le p (List.finRange df.nrows)
        rw [List.length_ofFn] at hl
        rw [List.length_finRange] at h1
        rw [hb, List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp (by rw [List.length_finRange]; omega))]
        simp [toRows, List.finRange, List.map_ofFn]; rfl
    · exact hs _
  · exact hs _

/-- As linhas em que `p` vale: seleção em blocos e cópia, com até `T` tarefas. -/
@[inline] def filterSel (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) : DataFrame σ := df.takePicked p (selBuf? df.nrows p T) T

/-- **`filterSel` tem as linhas de `filterIdx`.** -/
theorem toRows_filterSel (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) :
    (df.filterSel p T).toRows = (df.filterIdx p).toRows := df.toRows_takePicked p _ T fun hn _ _ h => selBuf?_spec hn h

/-- As linhas com o bit ligado em `m`, com até `T` tarefas. -/
def keepBits (df : DataFrame σ) (m : Bitmap df.nrows) (T : Nat) : DataFrame σ :=
  let T := if df.nrows < 65536 then 1 else T
  df.takePicked (fun i => m.get i) (selBits? m T) T

/-- **Especificação de `keepBits`.** -/
theorem toRows_keepBits (df : DataFrame σ) (m : Bitmap df.nrows) (T : Nat) :
    (df.keepBits m T).toRows = ((List.finRange df.nrows).filter m.get).map df.row := by
  unfold keepBits
  rw [toRows_takePicked _ _ _ _ fun hn _ _ h => selBits?_spec hn h, filterIdx, toRows_take, ofFn_getElem_map, selIdx, Array.toList_filter]
  congr 2
  simp [Array.finRange, List.finRange]

end DataFrame
end Tabulean
