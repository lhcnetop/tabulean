import Frame.Column
import Frame.Compute.Loop

/-! `DataFrame σ`: colunas Arrow com o schema no tipo.

Semântica: `df.toRows : List (Row σ)`. As operações físicas (gather de buffers) vêm com
teoremas que as relacionam à semântica de listas, p.ex. `toRows_filter`. -/

namespace Frame

/-- `n * 8 < USize.size` para `n` literal pequeno (≤ 2^29 linhas): `USize.size ≥ 2^32`. -/
macro "frame_small" : tactic => `(tactic| exact Nat.lt_of_lt_of_le (by decide) USize.le_size)

abbrev Schema := List (String × DType)

namespace Schema
def has : Schema → String → Bool
  | [], _ => false
  | (k, _) :: σ, nm => k == nm || has σ nm

def typeOf : Schema → String → DType
  | [], _ => .bool
  | (k, t) :: σ, nm => if k == nm then t else typeOf σ nm
end Schema

/-- Linha: tupla heterogênea de valores possivelmente nulos. -/
def Row : Schema → Type
  | [] => Unit
  | (_, t) :: σ => Option t.Val × Row σ

/-- Colunas de um schema, todas com `n` linhas. -/
inductive Cols : Schema → Nat → Type where
  | nil {n : Nat} : Cols [] n
  | cons {n : Nat} {σ : Schema} (name : String) {t : DType} (c : Column t n) (rest : Cols σ n) :
      Cols ((name, t) :: σ) n

namespace Cols

def row : {σ : Schema} → {n : Nat} → Cols σ n → Fin n → Row σ
  | [], _, .nil, _ => ()
  | _ :: _, _, .cons _ c rest, i => (c.get i, rest.row i)

@[specialize] def gather : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Fin n) → m * 8 < USize.size → Cols σ m
  | [], _, _, .nil, _, _ => .nil
  | _ :: _, _, _, .cons nm c rest, idx, h => .cons nm (c.gather idx h) (rest.gather idx h)

@[simp] theorem row_gather {σ : Schema} {n m : Nat} (cs : Cols σ n) (idx : Fin m → Fin n) (h) (j : Fin m) :
    (cs.gather idx h).row j = cs.row (idx j) := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih => simp only [gather, row, ih, Column.get_gather]; rfl

/-- `gather` com uma tarefa por coluna (`T > 1`). -/
@[specialize] def gatherT : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Fin n) → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _ => .nil
  | _ :: _, _, _, .cons nm c rest, idx, h, T =>
    if T ≤ 1 then .cons nm (c.gather idx h) (rest.gatherT idx h T)
    else
      let tk := Task.spawn fun _ => c.gather idx h
      let rest' := rest.gatherT idx h T
      .cons nm tk.get rest'

/-- O paralelismo não muda o resultado. -/
theorem gatherT_eq {σ : Schema} {n m : Nat} (cs : Cols σ n) (idx : Fin m → Fin n) (h) (T : Nat) :
    cs.gatherT idx h T = cs.gather idx h := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih => simp only [gatherT, gather, ih]; split <;> rfl

def snoc : {σ : Schema} → {n : Nat} → Cols σ n → (nm : String) → {t : DType} → Column t n → Cols (σ ++ [(nm, t)]) n
  | [], _, .nil, nm, _, c => .cons nm c .nil
  | _ :: _, _, .cons k c0 rest, nm, _, c => .cons k c0 (rest.snoc nm c)

def names : {σ : Schema} → {n : Nat} → Cols σ n → List String
  | [], _, .nil => []
  | _ :: _, _, .cons nm _ rest => nm :: rest.names

end Cols

/-- Evidência, resolvida em tempo de compilação, de que `σ` tem a coluna `nm` de tipo `t`.
Nome inexistente = erro de compilação; o tipo `t` é inferido. -/
class HasCol (σ : Schema) (nm : String) (t : outParam DType) where
  col : {n : Nat} → Cols σ n → Column t n
  rowGet : Row σ → Option t.Val
  rowGet_row : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), rowGet (cs.row i) = (col cs).get i

instance (priority := high) hasColHead {nm : String} {t : DType} {σ : Schema} : HasCol ((nm, t) :: σ) nm t where
  col := fun | .cons _ c _ => c
  rowGet r := r.1
  rowGet_row cs i := by cases cs; rfl

instance hasColTail {nm k : String} {t u : DType} {σ : Schema} [h : HasCol σ nm t] : HasCol ((k, u) :: σ) nm t where
  col := fun | .cons _ _ rest => h.col rest
  rowGet r := h.rowGet r.2
  rowGet_row cs i := by cases cs; exact h.rowGet_row _ i


namespace Cols
def splitL : (σ : Schema) → {τ : Schema} → {n : Nat} → Cols (σ ++ τ) n → Cols σ n
  | [], _, _, _ => .nil
  | _ :: σ, _, _, .cons nm c rest => .cons nm c (splitL σ rest)

def splitR : (σ : Schema) → {τ : Schema} → {n : Nat} → Cols (σ ++ τ) n → Cols τ n
  | [], _, _, cs => cs
  | _ :: σ, _, _, .cons _ _ rest => splitR σ rest
end Cols

def Row.splitL : (σ : Schema) → {τ : Schema} → Row (σ ++ τ) → Row σ
  | [], _, _ => ()
  | _ :: σ, _, r => (r.1, Row.splitL σ r.2)

def Row.splitR : (σ : Schema) → {τ : Schema} → Row (σ ++ τ) → Row τ
  | [], _, r => r
  | _ :: σ, _, r => Row.splitR σ r.2

theorem Cols.row_splitL (σ : Schema) {τ : Schema} {n : Nat} (cs : Cols (σ ++ τ) n) (i : Fin n) :
    Row.splitL σ (cs.row i) = (Cols.splitL σ cs).row i := by
  induction σ with
  | nil => rfl
  | cons p σ ih => cases cs with | cons nm c rest => exact congrArg (Prod.mk _) (ih rest)

theorem Cols.row_splitR (σ : Schema) {τ : Schema} {n : Nat} (cs : Cols (σ ++ τ) n) (i : Fin n) :
    Row.splitR σ (cs.row i) = (Cols.splitR σ cs).row i := by
  induction σ with
  | nil => rfl
  | cons p σ ih => cases cs with | cons nm c rest => exact ih rest

/-- Esquemas construídos por `withColumn` (`σ ++ [(nm, t)]`): procura à direita primeiro. -/
instance (priority := high) hasColAppR {σ τ : Schema} {nm : String} {t : DType} [h : HasCol τ nm t] :
    HasCol (σ ++ τ) nm t where
  col cs := h.col (Cols.splitR σ cs)
  rowGet r := h.rowGet (Row.splitR σ r)
  rowGet_row cs i := by rw [Cols.row_splitR]; exact h.rowGet_row _ i

instance hasColAppL {σ τ : Schema} {nm : String} {t : DType} [h : HasCol σ nm t] :
    HasCol (σ ++ τ) nm t where
  col cs := h.col (Cols.splitL σ cs)
  rowGet r := h.rowGet (Row.splitL σ r)
  rowGet_row cs i := by rw [Cols.row_splitL]; exact h.rowGet_row _ i

/-- Valor de uma coluna (por nome) numa linha. -/
@[inline] def Row.get {σ : Schema} (r : Row σ) (nm : String) {t : DType} [h : HasCol σ nm t] : Option t.Val :=
  h.rowGet r

structure DataFrame (σ : Schema) where
  nrows : Nat
  cols : Cols σ nrows
  small : nrows * 8 < USize.size

namespace DataFrame
variable {σ : Schema}

/-- Linha `i` (denotação). -/
def row (df : DataFrame σ) (i : Fin df.nrows) : Row σ := df.cols.row i

/-- Semântica de um dataframe: a lista de suas linhas. -/
def toRows (df : DataFrame σ) : List (Row σ) := List.ofFn df.row

/-- Coluna por nome; nome checado e tipo inferido em tempo de compilação. -/
@[inline] def col (df : DataFrame σ) (nm : String) {t : DType} [h : HasCol σ nm t] : Column t df.nrows :=
  h.col df.cols

theorem row_get (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (i : Fin df.nrows) :
    (df.row i).get nm = (df.col nm).get i := HasCol.rowGet_row _ _

/-- Reordena/seleciona linhas por índices (o `take` do Arrow). -/
@[inline] def take (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h : m * 8 < USize.size) : DataFrame σ :=
  { nrows := m, cols := df.cols.gather idx h, small := h }

@[simp] theorem row_take (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h) (j : Fin m) :
    (df.take idx h).row j = df.row (idx j) := by
  simp [take, row]

/-- `take` com uma tarefa por coluna; igual a `take` (`takeT_eq`). -/
@[inline] def takeT (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h : m * 8 < USize.size) (T : Nat) :
    DataFrame σ :=
  { nrows := m, cols := df.cols.gatherT idx h T, small := h }

theorem takeT_eq (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h) (T : Nat) :
    df.takeT idx h T = df.take idx h := by
  simp [takeT, take, Cols.gatherT_eq]

/-- Índices das linhas que satisfazem `p`, em ordem. -/
def selIdx (n : Nat) (p : Fin n → Bool) : Array (Fin n) := (Array.finRange n).filter p

theorem selIdx_size_le (n : Nat) (p : Fin n → Bool) : (selIdx n p).size ≤ n := by
  unfold selIdx
  exact Nat.le_trans (Array.size_filter_le) (by simp)

/-- Versão rápida de `selIdx`: um único laço (`foldR` → contador `USize`) com `push`. -/
@[inline] def selIdxF (n : Nat) (p : Fin n → Bool) : Array (Fin n) :=
  foldR (fun arr i => if p i then arr.push i else arr) 0 n (Array.emptyWithCapacity n)

theorem foldl_push_filter {α : Type} (p : α → Bool) (l : List α) (acc : Array α) :
    (l.foldl (fun arr i => if p i then arr.push i else arr) acc).toList = acc.toList ++ l.filter p := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => by_cases hx : p x <;> simp [hx, ih]

@[csimp] theorem selIdx_eq_selIdxF : @selIdx = @selIdxF := by
  funext n p
  apply Array.toList_inj.mp
  rw [selIdx, selIdxF, foldR_full, foldl_push_filter, Array.toList_filter]
  simp [Array.finRange, List.finRange]

/-- Filtra linhas por um predicado (semântico) sobre a linha. -/
@[inline] def filterIdx (df : DataFrame σ) (p : Fin df.nrows → Bool) : DataFrame σ :=
  df.take (fun j : Fin (selIdx df.nrows p).size => (selIdx df.nrows p)[j])
    (by have := selIdx_size_le df.nrows p; have := df.small; omega)

def filter (df : DataFrame σ) (p : Row σ → Bool) : DataFrame σ :=
  df.filterIdx (fun i => p (df.row i))

/-- Filtra por uma máscara booleana (nulo conta como falso, como no polars). -/
def filterMask (df : DataFrame σ) (mask : Column .bool df.nrows) : DataFrame σ :=
  df.filterIdx (fun i => mask.maskAt i)

/-- `filterMask` com gather paralelo por coluna (`T` tarefas); igual a `filterMask`. -/
@[inline] def filterIdxT (df : DataFrame σ) (p : Fin df.nrows → Bool) (T : Nat) : DataFrame σ :=
  df.takeT (fun j : Fin (selIdx df.nrows p).size => (selIdx df.nrows p)[j])
    (by have := selIdx_size_le df.nrows p; have := df.small; omega) T

def filterMaskT (df : DataFrame σ) (mask : Column .bool df.nrows) (T : Nat) : DataFrame σ :=
  df.filterIdxT (fun i => mask.maskAt i) T

theorem filterMaskT_eq (df : DataFrame σ) (mask : Column .bool df.nrows) (T : Nat) :
    df.filterMaskT mask T = df.filterMask mask := by
  simp only [filterMaskT, filterIdxT, filterMask, filterIdx, takeT_eq]

/-- O que `filterMask` significa: mantém as linhas onde a máscara é `some true`. -/
theorem filterMask_spec (df : DataFrame σ) (mask : Column .bool df.nrows) :
    df.filterMask mask = df.filterIdx (fun i => mask.get i == some true) := by
  simp only [filterMask, Column.maskAt_eq]

theorem toRows_take (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows) (h) :
    (df.take idx h).toRows = List.ofFn (fun j => df.row (idx j)) := by
  show List.ofFn (fun j : Fin m => (df.take idx h).row j) = _
  congr 1; funext j; exact row_take df idx h j

theorem ofFn_getElem_map {α β : Type} (xs : Array α) (f : α → β) :
    List.ofFn (fun j : Fin xs.size => f xs[j]) = xs.toList.map f := by
  apply List.ext_getElem <;> simp

/-- **Especificação de `filter`**: filtrar o dataframe é filtrar a lista de linhas. -/
theorem toRows_filter (df : DataFrame σ) (p : Row σ → Bool) :
    (df.filter p).toRows = df.toRows.filter p := by
  rw [filter, filterIdx, toRows_take, ofFn_getElem_map, selIdx, Array.toList_filter,
    toRows]
  have e : List.ofFn df.row = (List.finRange df.nrows).map df.row := by
    simp [List.finRange, List.map_ofFn]; rfl
  rw [e, List.filter_map]
  congr 1
  simp [Array.finRange, List.finRange]
  rfl

end DataFrame
end Frame
