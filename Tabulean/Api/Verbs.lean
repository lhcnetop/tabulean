import Tabulean.Api.Expr
import Tabulean.Api.Schema
import Tabulean.Api.SortSkip
import Tabulean.Api.TakeRange

/-! # Verbos de dataframe (modelo polars) com especificação em listas

Cada operação `op` tem um teorema `toRows_op` dizendo o que ela faz com a lista de linhas.
Esses teoremas são o **contrato** para os kernels rápidos da frente "memória": um kernel novo
só precisa provar o mesmo `toRows_op` (ou ser ligado por `@[csimp]` à versão daqui).

| polars | aqui | contrato |
|---|---|---|
| `df.select(...)` | `df.select sel![…]` | `toRows_select` |
| `df.with_columns(...)` | `df.withColumns sel![…]` | `toRows_withColumns` |
| `df.filter(expr)` | `df.filterE expr` | `toRows_filterE`, `filterE_eq_filter` |
| `df.slice/head/tail` | `slice`, `head`, `tail` | `toRows_slice`, `toRows_head'`, `toRows_tail` |
| `df.sort(...)` | `df.sort [asc e, desc e']` | `toRows_sort` |
| `df.rename/drop/select(nomes)` | `rename`, `drop`, `dropMany`, `selectCols` | `toRows_rename`, … |
| `df.drop_nulls(subset)` | `dropNulls`, `dropNullsIn ["a", "b"]` | `toRows_dropNulls`, `toRows_dropNullsIn` |
| `df.with_row_index(name, offset)` | `withRowIndex` | `toRows_withRowIndex` |

`filterE`: o nome `filter` já é o filtro por predicado de `Tabulean.DataFrame` (frente "memória");
na integração, a sugestão é renomear aquele para `filterRow` e este para `filter`. -/

namespace Tabulean
namespace DataFrame
variable {σ : Schema}

theorem toRows_eq_map (df : DataFrame σ) : df.toRows = (List.finRange df.nrows).map df.row := by
  simp [toRows, List.finRange, List.map_ofFn]; rfl

/-! ## select / with_columns -/

/-- `select`: as colunas de saída são as expressões (vetorizado; colunas passam sem cópia). `threads` é o
número de tarefas; não muda o resultado. -/
def select {τ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) : DataFrame τ :=
  { nrows := df.nrows, cols := es.evalColsT df threads, small := df.small }

theorem toRows_select {τ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) :
    (df.select es threads).toRows = df.toRows.map es.evalRow := by
  show List.ofFn (fun i => (es.evalColsT df threads).row i) = _
  simp [toRows, List.map_ofFn]; rfl

/-- `with_columns`: substitui colunas de mesmo nome e acrescenta as novas ao fim
(todas as expressões são avaliadas sobre o frame *original*, como no polars). -/
def withColumns {τ ρ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) [U : Upsert σ τ ρ] : DataFrame ρ :=
  { nrows := df.nrows, cols := U.cols df.cols (es.evalColsT df threads), small := df.small }

theorem toRows_withColumns {τ ρ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) [U : Upsert σ τ ρ] :
    (df.withColumns es threads).toRows = df.toRows.map (fun r => U.row r (es.evalRow r)) := by
  show List.ofFn (fun i => (U.cols df.cols (es.evalColsT df threads)).row i) = _
  simp only [U.row_cols, Exprs.row_evalColsT, toRows, List.map_ofFn]; rfl

/-! ## filter -/

/-- `filter` por expressão (nulo conta como falso). Calcula a máscara por coluna (`Expr.evalColT`) e
depois copia as linhas escolhidas. `threads` é o número de tarefas; não muda o resultado. -/
def filterE (df : DataFrame σ) (e : Expr σ .bool) (threads : Nat := 16) : DataFrame σ :=
  df.keepBits (trueBits df.small (e.evalColT df threads)) threads

/-- **Especificação de `filterE`**. -/
theorem toRows_filterE (df : DataFrame σ) (e : Expr σ .bool) (threads : Nat := 16) :
    (df.filterE e threads).toRows = df.toRows.filter e.holds := by
  unfold filterE
  rw [toRows_keepBits, toRows_eq_map, List.filter_map]
  congr 1; refine List.filter_congr fun i _ => ?_
  rw [get_trueBits, Expr.get_evalColT, Expr.get_evalCol, Expr.evalM_eq_map_canon e _ DType.bool.canon_id]; rfl

/-- O filtro por expressão tem as linhas do filtro pelo predicado denotado. -/
theorem filterE_eq_filter (df : DataFrame σ) (e : Expr σ .bool) (threads : Nat := 16) :
    (df.filterE e threads).toRows = (df.filter e.holds).toRows := by
  rw [toRows_filterE df e threads, toRows_filter]

/-- Fusão de filtros (para o otimizador e para raciocinar). -/
theorem toRows_filterE_filterE (df : DataFrame σ) (a b : Expr σ .bool) :
    ((df.filterE a).filterE b).toRows = (df.filterE (a &&& b)).toRows := by
  simp only [toRows_filterE, List.filter_filter]
  congr 1; funext r
  show (b.eval r == some true && a.eval r == some true) = (Expr.kand (a.eval r) (b.eval r) == some true)
  generalize a.eval r = x; generalize b.eval r = y
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl

/-! ## slice / head / tail -/

/-- `slice(offset, length)`. Fora da tabela, não há linhas. -/
def slice (df : DataFrame σ) (offset len : Nat) : DataFrame σ :=
  let lo := min offset df.nrows
  df.takeRange lo (min len (df.nrows - lo)) (by omega)

theorem toRows_slice (df : DataFrame σ) (offset len : Nat) :
    (df.slice offset len).toRows = (df.toRows.drop offset).take len := by
  unfold slice
  rw [toRows_takeRange]
  apply List.ext_getElem
  · simp [length_toRows]; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_drop, length_toRows] at h1
    simp only [List.getElem_take, List.getElem_drop]
    congr 2; omega

/-- Primeiras `k` linhas (`head`). -/
def head' (df : DataFrame σ) (k : Nat := 5) : DataFrame σ := df.slice 0 k

theorem toRows_head' (df : DataFrame σ) (k : Nat) : (df.head' k).toRows = df.toRows.take k := by
  simp [head', toRows_slice]

/-- Últimas `k` linhas (`tail`). -/
def tail (df : DataFrame σ) (k : Nat := 5) : DataFrame σ := df.slice (df.nrows - k) k

theorem toRows_tail (df : DataFrame σ) (k : Nat) :
    (df.tail k).toRows = df.toRows.drop (df.nrows - k) := by
  rw [tail, toRows_slice, List.take_of_length_le]
  simp [length_toRows]; omega

/-! ## sort (multi-coluna, estável) -/

/-- Chave de ordenação: expressão, direção e posição dos nulos (polars: nulos primeiro). -/
structure SortKey (σ : Schema) where
  {t : DType}
  e : Expr σ t
  [ord : OrdT t]
  descending : Bool := false
  nullsLast : Bool := false

/-- Ordem ascendente por `e`. -/
def asc {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (nullsLast : Bool := false) : SortKey σ :=
  { e, descending := false, nullsLast }
/-- Ordem descendente por `e`. -/
def desc {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (nullsLast : Bool := false) : SortKey σ :=
  { e, descending := true, nullsLast }

namespace SortKey
variable {σ : Schema}

/-- Comparação de dois valores (possivelmente nulos) segundo a chave. -/
def cmpVals (k : SortKey σ) (x y : Option k.t.Val) : Ordering :=
  let _ := k.ord
  match x, y with
  | none, none => .eq
  | none, some _ => if k.nullsLast then .gt else .lt
  | some _, none => if k.nullsLast then .lt else .gt
  | some a, some b =>
    let c := if OrdT.lt a b then Ordering.lt else if OrdT.lt b a then .gt else .eq
    if k.descending then c.swap else c

/-- Comparação lexicográfica de linhas. -/
def cmpRows (ks : List (SortKey σ)) (r s : Row σ) : Ordering :=
  ks.foldr (fun k acc => (k.cmpVals (k.e.eval r) (k.e.eval s)).then acc) .eq

/-- `r ≤ s` na ordem das chaves. -/
def leRows (ks : List (SortKey σ)) (r s : Row σ) : Bool := cmpRows ks r s != .gt

/-! ### A ordem das linhas é total

`cmpVals` é uma comparação orientada e transitiva para toda chave, por causa das leis de `DType.ordLt`;
a ordem lexicográfica herda as duas propriedades. -/

instance (k : SortKey σ) : Std.OrientedCmp k.cmpVals where
  eq_swap {x y} := by
    have := k.ord
    cases x <;> cases y <;> simp only [cmpVals]
    · rfl
    · cases k.nullsLast <;> rfl
    · cases k.nullsLast <;> rfl
    · rename_i a b
      have h := @OrdT.asymm k.t k.ord a b
      cases hab : @OrdT.lt k.t k.ord a b <;> cases hba : @OrdT.lt k.t k.ord b a <;> cases k.descending <;>
        simp_all

instance (k : SortKey σ) : Std.TransCmp k.cmpVals where
  isLE_trans {x y z} h1 h2 := by
    rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c
    case some.some.some =>
      simp only [cmpVals] at h1 h2 ⊢
      generalize k.descending = d at h1 h2 ⊢
      have t1 := @OrdT.trans_false k.t k.ord a b c
      have t2 := @OrdT.trans_false k.t k.ord c b a
      have a1 := @OrdT.asymm k.t k.ord a b
      have a2 := @OrdT.asymm k.t k.ord b c
      have a3 := @OrdT.asymm k.t k.ord a c
      cases hab : @OrdT.lt k.t k.ord a b <;> cases hba : @OrdT.lt k.t k.ord b a <;>
        cases hbc : @OrdT.lt k.t k.ord b c <;> cases hcb : @OrdT.lt k.t k.ord c b <;>
          cases hac : @OrdT.lt k.t k.ord a c <;> cases hca : @OrdT.lt k.t k.ord c a <;>
            cases d <;> simp_all [Ordering.isLE]
    all_goals revert h1 h2; simp only [cmpVals]; cases k.nullsLast <;> simp [Ordering.isLE]

instance cmpRows_trans : (ks : List (SortKey σ)) → Std.TransCmp (cmpRows ks)
  | [] => { eq_swap := rfl, isLE_trans := fun _ _ => rfl }
  | k :: ks =>
    have := cmpRows_trans ks
    have : Std.TransCmp (fun r s : Row σ => k.cmpVals (k.e.eval r) (k.e.eval s)) :=
      { eq_swap := Std.OrientedCmp.eq_swap (cmp := k.cmpVals)
        isLE_trans := Std.TransCmp.isLE_trans (cmp := k.cmpVals) }
    inferInstanceAs (Std.TransCmp (compareLex (fun r s : Row σ => k.cmpVals (k.e.eval r) (k.e.eval s)) (cmpRows ks)))

theorem leRows_eq (ks : List (SortKey σ)) (r s : Row σ) : leRows ks r s = (cmpRows ks r s).isLE := by
  unfold leRows; cases cmpRows ks r s <;> rfl

/-- A ordem das chaves é transitiva. -/
theorem leRows_trans (ks : List (SortKey σ)) (r s u : Row σ) (h1 : leRows ks r s = true) (h2 : leRows ks s u = true) :
    leRows ks r u = true := by
  rw [leRows_eq] at *; exact Std.TransCmp.isLE_trans h1 h2

/-- Duas linhas são sempre comparáveis. -/
theorem leRows_total (ks : List (SortKey σ)) (r s : Row σ) : (leRows ks r s || leRows ks s r) = true := by
  rw [leRows_eq, leRows_eq, Std.OrientedCmp.eq_swap (cmp := cmpRows ks) (a := s)]
  cases cmpRows ks r s <;> rfl

end SortKey

/-- A chave avaliada sobre o frame. -/
def SortKey.col (k : SortKey σ) (df : DataFrame σ) : SortCol df.nrows := ⟨k.e.evalCol df, k.descending, k.nullsLast⟩

theorem SortKey.cmp_col (k : SortKey σ) (df : DataFrame σ) (i j : Fin df.nrows) :
    (k.col df).cmp i j = k.cmpVals (k.e.eval (df.row i)) (k.e.eval (df.row j)) := by
  rw [SortCol.cmp_eq]
  show SortCol.cmpOpt k.t _ _ ((k.e.evalCol df).get i) ((k.e.evalCol df).get j) = _
  rw [Expr.get_evalCol, Expr.get_evalCol, Expr.evalM_eq_map_canon _ _ k.t.canon_id,
    Expr.evalM_eq_map_canon _ _ k.t.canon_id]
  show SortCol.cmpOpt k.t k.descending k.nullsLast _ _ = _
  have h := @OrdT.asymm k.t k.ord
  cases k.e.eval (df.row i) <;> cases k.e.eval (df.row j) <;> simp only [SortCol.cmpOpt, cmpVals, ← @OrdT.lt_eq k.t k.ord]
  rename_i a b
  have h := @h a b
  revert h
  generalize @OrdT.lt k.t k.ord a b = x
  generalize @OrdT.lt k.t k.ord b a = y
  cases x <;> cases y <;> cases k.descending <;> simp

theorem SortKey.lexCmp_cols (ks : List (SortKey σ)) (df : DataFrame σ) (i j : Fin df.nrows) :
    lexCmp (ks.map fun k : SortKey σ => (k.col df).cmp) i j = SortKey.cmpRows ks (df.row i) (df.row j) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    show (match (k.col df).cmp i j with | .eq => lexCmp (ks.map fun k : SortKey σ => (k.col df).cmp) i j | o => o) = _
    rw [ih, SortKey.cmp_col]
    show _ = (k.cmpVals (k.e.eval (df.row i)) (k.e.eval (df.row j))).then (SortKey.cmpRows ks (df.row i) (df.row j))
    cases k.cmpVals (k.e.eval (df.row i)) (k.e.eval (df.row j)) <;> rfl

/-- Merge sort estável, em série: a definição executável de `sort`. Compara lendo as colunas, sem
montar linhas. -/
def sortMerge (df : DataFrame σ) (ks : List (SortKey σ)) : DataFrame σ :=
  let cmp := lexCmp (ks.map fun k => (k.col df).cmp)
  let idx := ((List.finRange df.nrows).mergeSort fun i j => cmp i j != .gt).toArray
  have hs : idx.size = df.nrows := by simp [idx, List.length_mergeSort]
  df.take (m := idx.size) (fun j => idx[j]) (by rw [hs]; exact df.small)

theorem toRows_sortMerge (df : DataFrame σ) (ks : List (SortKey σ)) :
    (df.sortMerge ks).toRows = df.toRows.mergeSort (SortKey.leRows ks) := by
  rw [sortMerge, toRows_take, ofFn_getElem_map, List.toList_toArray, toRows_eq_map]
  apply List.map_mergeSort
  intro i _ j _
  simp only [SortKey.leRows, SortKey.lexCmp_cols]

/-- `sort`: ordenação estável por várias chaves, com radix sort e a permutação conferida
(`Api/SortFast.lean`). Se as linhas já estão em ordem, devolve a própria tabela, sem copiar
(`Api/SortSkip.lean`). Se a conferência falhar, por exemplo em texto com bytes fora de UTF-8, usa o merge
sort. `threads` é o número de tarefas; o resultado não depende dele (`toRows_sort`). -/
def sort (df : DataFrame σ) (ks : List (SortKey σ)) (threads : Nat := 16) : DataFrame σ :=
  let cs := (ks.map fun k => k.col df).map SortCol.plain
  let T := if df.nrows < 65536 then 1 else threads
  if inOrder cs T then df else
  match sortPerm cs T with
  | some perm =>
    if checkPerm cs perm T then df.takeFn (permAt perm) df.small T
    else df.sortMerge ks
  | none => df.sortMerge ks

/-- **Especificação de `sort`**: é o `mergeSort` (estável) das linhas pela ordem das chaves. -/
theorem toRows_sort (df : DataFrame σ) (ks : List (SortKey σ)) (threads : Nat := 16) :
    (df.sort ks threads).toRows = df.toRows.mergeSort (SortKey.leRows ks) := by
  unfold sort
  have e : lexCmp (((ks.map fun k => k.col df).map SortCol.plain).map (·.cmp)) = fun i j => SortKey.cmpRows ks (df.row i) (df.row j) := by
    funext i j; rw [SortCol.map_plain, List.map_map]; exact SortKey.lexCmp_cols ks df i j
  have : Std.TransCmp (lexCmp (((ks.map fun k => k.col df).map SortCol.plain).map (·.cmp))) := by
    rw [e]
    exact { eq_swap := Std.OrientedCmp.eq_swap (cmp := SortKey.cmpRows ks)
            isLE_trans := Std.TransCmp.isLE_trans (cmp := SortKey.cmpRows ks) }
  dsimp only
  generalize (if df.nrows < 65536 then 1 else threads) = T
  split
  · rename_i h
    have h := inOrder_spec _ _ h
    rw [e] at h
    rw [toRows_eq_map]
    exact (congrArg (List.map df.row) h).trans (List.map_mergeSort fun i _ j _ => rfl)
  split
  · split
    · rename_i perm _ h
      have h := checkPerm_spec _ perm _ h
      rw [e] at h
      rw [toRows_takeFn, h, toRows_eq_map]
      exact List.map_mergeSort fun i _ j _ => rfl
    · exact toRows_sortMerge df ks
  · exact toRows_sortMerge df ks

/-- **O resultado de `sort` está ordenado**: cada linha é `≤` todas as seguintes, com qualquer lista
de chaves, inclusive em floats com `NaN`. -/
theorem sort_pairwise (df : DataFrame σ) (ks : List (SortKey σ)) :
    (df.sort ks).toRows.Pairwise fun r s => SortKey.leRows ks r s = true := by
  rw [toRows_sort]
  exact List.pairwise_mergeSort (SortKey.leRows_trans ks) (SortKey.leRows_total ks) _

/-- `sort` só muda a ordem das linhas. -/
theorem sort_perm (df : DataFrame σ) (ks : List (SortKey σ)) : (df.sort ks).toRows.Perm df.toRows := by
  rw [toRows_sort]; exact List.mergeSort_perm _ _

/-! ## rename / drop / select por nomes -/

def rename {ρ : Schema} (df : DataFrame σ) (old new : String) [R : Rename σ old new ρ] : DataFrame ρ :=
  { nrows := df.nrows, cols := R.cols df.cols, small := df.small }

theorem toRows_rename {ρ : Schema} (df : DataFrame σ) (old new : String) [R : Rename σ old new ρ] :
    (df.rename old new).toRows = df.toRows.map R.row := by
  show List.ofFn (fun i => (R.cols df.cols).row i) = _
  simp only [R.row_cols, toRows, List.map_ofFn]; rfl

def drop {ρ : Schema} (df : DataFrame σ) (nm : String) [D : DropCol σ nm ρ] : DataFrame ρ :=
  { nrows := df.nrows, cols := D.cols df.cols, small := df.small }

theorem toRows_drop {ρ : Schema} (df : DataFrame σ) (nm : String) [D : DropCol σ nm ρ] :
    (df.drop nm).toRows = df.toRows.map D.row := by
  show List.ofFn (fun i => (D.cols df.cols).row i) = _
  simp only [D.row_cols, toRows, List.map_ofFn]; rfl

def dropMany {ρ : Schema} (df : DataFrame σ) (nms : List String) [D : DropCols σ nms ρ] : DataFrame ρ :=
  { nrows := df.nrows, cols := D.cols df.cols, small := df.small }

theorem toRows_dropMany {ρ : Schema} (df : DataFrame σ) (nms : List String) [D : DropCols σ nms ρ] :
    (df.dropMany nms).toRows = df.toRows.map D.row := by
  show List.ofFn (fun i => (D.cols df.cols).row i) = _
  simp only [D.row_cols, toRows, List.map_ofFn]; rfl

/-- `select` por nomes (sem cópia). -/
def selectCols {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] : DataFrame κ :=
  { nrows := df.nrows, cols := P.cols df.cols, small := df.small }

theorem toRows_selectCols {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] :
    (df.selectCols ks).toRows = df.toRows.map P.row := by
  show List.ofFn (fun i => (P.cols df.cols).row i) = _
  simp only [P.row_cols, toRows, List.map_ofFn]; rfl

/-! ## drop_nulls -/

/-- A linha `i` não tem nulos (lê só a validade). -/
def _root_.Tabulean.Cols.noNullsAt : {σ : Schema} → {n : Nat} → Cols σ n → Fin n → Bool
  | [], _, .nil, _ => true
  | _ :: _, _, .cons _ c rest, i => c.validAt i && rest.noNullsAt i

/-- A linha não tem nulos. -/
def _root_.Tabulean.Row.noNulls : {σ : Schema} → Row σ → Bool
  | [], _ => true
  | _ :: _, r => r.1.isSome && Row.noNulls r.2

theorem _root_.Tabulean.Cols.noNullsAt_eq {σ : Schema} {n : Nat} (cs : Cols σ n) (i : Fin n) :
    cs.noNullsAt i = (cs.row i).noNulls := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    simp only [Cols.noNullsAt, Cols.row, ih, Row.noNulls, Column.get_eq_validAt]
    cases c.validAt i <;> rfl

/-- `drop_nulls()`: só as linhas sem nenhum nulo (`NaN` não é nulo). -/
def dropNulls (df : DataFrame σ) : DataFrame σ := df.filterSel df.cols.noNullsAt (if df.nrows < 65536 then 1 else 16)

/-- **Especificação de `dropNulls`**. -/
theorem toRows_dropNulls (df : DataFrame σ) : df.dropNulls.toRows = df.toRows.filter Row.noNulls := by
  rw [← toRows_filter]; unfold dropNulls filter; rw [toRows_filterSel]
  congr 2; funext i; exact Cols.noNullsAt_eq _ _

/-- `drop_nulls(subset=ks)`: só as linhas sem nulo nas colunas `ks`. -/
def dropNullsIn {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] : DataFrame σ :=
  df.filterSel (P.cols df.cols).noNullsAt (if df.nrows < 65536 then 1 else 16)

/-- **Especificação de `dropNullsIn`**. -/
theorem toRows_dropNullsIn {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] :
    (df.dropNullsIn ks).toRows = df.toRows.filter (fun r => (P.row r).noNulls) := by
  rw [← toRows_filter]; unfold dropNullsIn filter; rw [toRows_filterSel]
  congr 2; funext i; rw [Cols.noNullsAt_eq, P.row_cols]; rfl

/-! ## with_row_index -/

/-- `with_row_index(name, offset)`: numera as linhas numa coluna nova, a primeira. É `int64`
(no polars é `UInt32`, tipo que não temos). Nome já existente não compila (polars: `DuplicateError`). -/
def withRowIndex (df : DataFrame σ) (name : String := "index") (offset : Nat := 0)
    (_distinct : Schema.Distinct ((name, .int64) :: σ) := by distinct_columns) : DataFrame ((name, .int64) :: σ) :=
  { nrows := df.nrows, small := df.small,
    cols := .cons name (.ofFnDense df.nrows (fun i => Int64.ofNat (offset + i.val)) df.small) df.cols }

theorem zipIdx_ofFn_map {α β : Type} {n : Nat} (f : Fin n → α) (o : Nat) (g : α × Nat → β) :
    ((List.ofFn f).zipIdx o).map g = List.ofFn fun i => g (f i, o + i.val) := by
  apply List.ext_getElem <;> simp

/-- **Especificação de `withRowIndex`**: a linha de posição `i` ganha `offset + i` na frente. -/
theorem toRows_withRowIndex (df : DataFrame σ) (name : String) (offset : Nat) (h) :
    (df.withRowIndex name offset h).toRows =
      (df.toRows.zipIdx offset).map (β := Row ((name, .int64) :: σ)) (fun ri => (some (Int64.ofNat ri.2), ri.1)) := by
  refine Eq.trans ?_ (zipIdx_ofFn_map _ _ _).symm
  show List.ofFn _ = _
  congr 1; funext i
  exact Prod.ext (Column.get_ofFnDense ..) rfl

/-! ## Utilidades -/

/-- `(linhas, colunas)`. -/
def shape (df : DataFrame σ) : Nat × Nat := (df.nrows, σ.length)

/-- Avalia uma expressão como coluna (como `df.select(e).to_series()`). -/
def eval {t : DType} (df : DataFrame σ) (e : Expr σ t) : Column t df.nrows := e.evalCol df

end DataFrame
end Tabulean
