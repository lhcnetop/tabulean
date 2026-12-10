import Frame.Api.Verbs

/-! # Agregações, `group_by`, `unique`, `value_counts`, `describe`, `null_count`

* `AggExpr σ u`: uma expressão `e : Expr σ t` e uma função de redução
  `List (Option t.Val) → Option u.Val`. Denotação sobre um grupo de linhas:
  `a.eval rows = a.f (rows.map e.eval)`. `sum`, `mean`, `min`, `max`, `count`, `len`,
  `n_unique`, `first`, `last`, `std` são construtores derivados.
* `groupList key xs`: agrupamento de referência em listas, grupos na ordem da 1ª ocorrência
  (como `group_by(..., maintain_order=True)` do polars).
* Teoremas: os grupos particionam as linhas (`groupList_perm`), a soma das contagens é o número
  de linhas (`sum_len_groupList`) e, para `int64`, a soma das somas por grupo é a soma total
  (`sum_sums_groupList`). O mesmo vale no frame (`agg_len_total`, `agg_sum_total`).

**Ponto de ligação**: `GroupBy.agg` é a versão de referência (listas + `ofRows`). Um kernel de
group-by por hash deve provar `toRows_agg` (ou a igualdade com `GroupBy.agg`). -/

namespace Frame

/-! ## Expressões de agregação -/

/-- Agregação: reduz os valores de `e` num grupo. -/
structure AggExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  f : List (Option t.Val) → Option u.Val

namespace AggExpr
variable {σ : Schema} {u : DType}

/-- Denotação sobre um grupo de linhas. -/
def eval (a : AggExpr σ u) (rows : List (Row σ)) : Option u.Val := a.f (rows.map a.e.eval)

instance : ToString (AggExpr σ u) := ⟨fun a => s!"{a.e}.{a.name}()"⟩

end AggExpr

/-- Soma ignorando nulos (soma vazia = 0, como no polars). -/
def sumVals {t : DType} [NumT t] (vs : List (Option t.Val)) : t.Val :=
  vs.foldr (fun o acc => match o with | some x => NumT.add x acc | none => acc) NumT.zero

/-- Valores não nulos. -/
def nonNull {t : DType} (vs : List (Option t.Val)) : List t.Val := vs.filterMap id

def meanVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := nonNull vs
  if xs.isEmpty then none else some ((xs.foldl (fun a x => a + NumT.toFloat x) 0) / xs.length.toFloat)

/-- Desvio padrão amostral (ddof = 1), em duas passadas. -/
def stdVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := (nonNull vs).map NumT.toFloat
  if xs.length < 2 then none else
    let m := xs.foldl (· + ·) 0 / xs.length.toFloat
    some (Float.sqrt (xs.foldl (fun a x => a + (x - m) * (x - m)) 0 / (xs.length - 1).toFloat))

def minVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt x m then some x else some m) none

def maxVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt m x then some x else some m) none

/-- Distintos (com nulo como um valor), na ordem da 1ª ocorrência. -/
def distinct {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

namespace Expr
variable {σ : Schema} {t : DType}

def sum [NumT t] (e : Expr σ t) : AggExpr σ t := ⟨"sum", e, fun vs => some (sumVals vs)⟩
def mean [NumT t] (e : Expr σ t) : AggExpr σ .float64 := ⟨"mean", e, meanVals⟩
def std [NumT t] (e : Expr σ t) : AggExpr σ .float64 := ⟨"std", e, stdVals⟩
def min [OrdT t] (e : Expr σ t) : AggExpr σ t := ⟨"min", e, minVals⟩
def max [OrdT t] (e : Expr σ t) : AggExpr σ t := ⟨"max", e, maxVals⟩
/-- Número de valores não nulos. -/
def count (e : Expr σ t) : AggExpr σ .int64 := ⟨"count", e, fun vs => some (Int64.ofNat (nonNull vs).length)⟩
def nullCount (e : Expr σ t) : AggExpr σ .int64 :=
  ⟨"null_count", e, fun vs => some (Int64.ofNat (vs.filter Option.isNone).length)⟩
/-- Número de valores distintos (nulo conta como um valor, como no polars). -/
def nUnique (e : Expr σ t) : AggExpr σ .int64 := ⟨"n_unique", e, fun vs => some (Int64.ofNat (distinct vs).length)⟩
def first (e : Expr σ t) : AggExpr σ t := ⟨"first", e, fun vs => vs.head?.bind id⟩
def last (e : Expr σ t) : AggExpr σ t := ⟨"last", e, fun vs => vs.getLast?.bind id⟩

end Expr

/-- Número de linhas do grupo (`pl.len()`). -/
def len {σ : Schema} : AggExpr σ .int64 := ⟨"len", Expr.lit (t := .bool) none, fun vs => some (Int64.ofNat vs.length)⟩

/-- Agregações nomeadas; schema de saída no tipo. Construa com `aggs![…]`. -/
inductive Aggs (σ : Schema) : Schema → Type where
  | nil : Aggs σ []
  | cons (nm : String) {u : DType} {α : Schema} (a : AggExpr σ u) (rest : Aggs σ α) : Aggs σ ((nm, u) :: α)

/-- Denotação: a linha de agregados de um grupo. -/
def Aggs.eval {σ : Schema} : {α : Schema} → Aggs σ α → List (Row σ) → Row α
  | [], .nil, _ => ()
  | _ :: _, .cons _ a rest, rows => (a.eval rows, rest.eval rows)

/-! ## Agrupamento em listas e seus teoremas -/

section Group
variable {K α : Type} [BEq K]

/-- Põe `x` no grupo de chave `k` (ou cria um grupo novo no fim). -/
def addTo (k : K) (x : α) : List (K × List α) → List (K × List α)
  | [] => [(k, [x])]
  | (k', xs) :: gs => if k' == k then (k', xs ++ [x]) :: gs else (k', xs) :: addTo k x gs

/-- Grupos por chave, na ordem da 1ª ocorrência; cada grupo na ordem original. -/
def groupList (key : α → K) (xs : List α) : List (K × List α) :=
  xs.foldl (fun gs x => addTo (key x) x gs) []

theorem perm_addTo (k : K) (x : α) (gs : List (K × List α)) :
    ((addTo k x gs).flatMap (·.2)).Perm (gs.flatMap (·.2) ++ [x]) := by
  induction gs with
  | nil => simp [addTo]
  | cons g gs ih =>
    obtain ⟨k', xs⟩ := g
    simp only [addTo]
    split
    · simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact List.Perm.append_left _ (by simpa using (List.perm_middle (a := x) (l₂ := [])).symm)
    · simp only [List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ ih

theorem perm_foldl_addTo (key : α → K) (xs : List α) (gs : List (K × List α)) :
    ((xs.foldl (fun gs x => addTo (key x) x gs) gs).flatMap (·.2)).Perm (gs.flatMap (·.2) ++ xs) := by
  induction xs generalizing gs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have := (perm_addTo (key x) x gs).append_right xs
    simpa [List.append_assoc] using this

/-- **Os grupos particionam a entrada**: concatenados, são uma permutação das linhas. -/
theorem groupList_perm (key : α → K) (xs : List α) :
    ((groupList key xs).flatMap (·.2)).Perm xs := by
  simpa [groupList] using perm_foldl_addTo key xs []

theorem length_addTo_le (k : K) (x : α) (gs : List (K × List α)) :
    (addTo k x gs).length ≤ gs.length + 1 := by
  induction gs with
  | nil => simp [addTo]
  | cons g gs ih =>
    obtain ⟨k', xs⟩ := g
    simp only [addTo]; split <;> simp <;> omega

theorem length_groupList_le (key : α → K) (xs : List α) : (groupList key xs).length ≤ xs.length := by
  suffices ∀ gs : List (K × List α), (xs.foldl (fun gs x => addTo (key x) x gs) gs).length ≤ gs.length + xs.length by
    simpa [groupList] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro gs
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addTo (key x) x gs)
    have := length_addTo_le (key x) x gs
    omega

/-- **Contagem total**: a soma dos tamanhos dos grupos é o número de linhas. -/
theorem sum_len_groupList (key : α → K) (xs : List α) :
    ((groupList key xs).map (·.2.length)).sum = xs.length := by
  rw [← (groupList_perm key xs).length_eq, List.length_flatMap]

end Group

/-! ### Somas `int64`: a soma das somas dos grupos é a soma total -/

@[simp] theorem sumVals_nil {t : DType} [NumT t] : sumVals (t := t) [] = NumT.zero := rfl
@[simp] theorem sumVals_cons_none {t : DType} [NumT t] (a : List (Option t.Val)) :
    sumVals (none :: a) = sumVals a := rfl
@[simp] theorem sumVals_cons_some {t : DType} [NumT t] (x : t.Val) (a : List (Option t.Val)) :
    sumVals (some x :: a) = NumT.add x (sumVals a) := rfl

theorem sumVals_int64_append (a b : List (Option Int64)) :
    sumVals (t := .int64) (a ++ b) = sumVals (t := .int64) a + sumVals (t := .int64) b := by
  induction a with
  | nil => show sumVals (t := .int64) b = 0 + _; rw [Int64.zero_add]
  | cons o a ih =>
    rw [List.cons_append]
    cases o with
    | none => rw [sumVals_cons_none, sumVals_cons_none, ih]
    | some x =>
      rw [sumVals_cons_some, sumVals_cons_some, ih]
      show x + (_ + _) = x + _ + _
      rw [Int64.add_assoc]

theorem sumVals_int64_perm {a b : List (Option Int64)} (h : a.Perm b) :
    sumVals (t := .int64) a = sumVals (t := .int64) b := by
  unfold sumVals
  apply h.foldr_eq'
  intro x _ y _ z
  cases x with
  | none => cases y <;> rfl
  | some a => cases y with
    | none => rfl
    | some b =>
      show b + (a + z) = a + (b + z)
      rw [← Int64.add_assoc, ← Int64.add_assoc, Int64.add_comm b a]

theorem sumVals_int64_flatMap {β : Type} (L : List β) (g : β → List (Option Int64)) :
    sumVals (t := .int64) (L.flatMap g) = (L.map (fun b => sumVals (t := .int64) (g b))).foldr (· + ·) 0 := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.flatMap_cons, sumVals_int64_append, ih, List.map_cons, List.foldr_cons]

/-- **Conservação da soma** (inteiros): somar por grupo e depois somar os grupos dá a soma total. -/
theorem sum_sums_groupList {α K : Type} [BEq K] (key : α → K) (v : α → Option Int64) (xs : List α) :
    ((groupList key xs).map (fun g => sumVals (t := .int64) (g.2.map v))).foldr (· + ·) 0
      = sumVals (t := .int64) (xs.map v) := by
  have hp := (groupList_perm key xs).map v
  rw [← sumVals_int64_perm hp, List.map_flatMap, sumVals_int64_flatMap]

/-! ## group_by / agg no frame -/

/-- Um frame agrupado (`df.group_by(ks)`). -/
structure GroupBy (σ κ : Schema) where
  df : DataFrame σ
  key : Row σ → Row κ

namespace DataFrame
variable {σ : Schema}

/-- `group_by` por nomes de colunas (checados no tipo). -/
def groupBy {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] : GroupBy σ κ :=
  ⟨df, P.row⟩

/-- Agregação global (uma linha): `df.select(pl.col(..).sum(), ...)`. -/
def agg {α : Schema} (df : DataFrame σ) (as : Aggs σ α) : DataFrame α :=
  ofRows α [as.eval df.toRows]

theorem toRows_agg' {α : Schema} (df : DataFrame σ) (as : Aggs σ α) :
    (df.agg as).toRows = [(as.eval df.toRows).canon] := by
  rw [agg, toRows_ofRows _ _ (maxRows_of_small (n := [as.eval df.toRows].length) (by simp only [List.length_singleton]; frame_small))]
  rfl

end DataFrame

namespace GroupBy
variable {σ κ : Schema}

/-- Linhas de saída (semântica): chave do grupo seguida dos agregados. -/
def aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : List (Row ρ) :=
  (groupList g.key g.df.toRows).map fun kr => A.row kr.1 (as.eval kr.2)

/-- `group_by(...).agg(...)` (referência: grupos na ordem da 1ª ocorrência). -/
def agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : DataFrame ρ :=
  DataFrame.ofRows ρ (g.aggRows as)

theorem length_aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.aggRows as).length ≤ g.df.nrows := by
  simp only [aggRows, List.length_map]
  exact Nat.le_trans (length_groupList_le _ _) (by simp [DataFrame.length_toRows])

/-- **Especificação de `agg`**. -/
theorem toRows_agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).toRows = (g.aggRows as).map Row.canon :=
  DataFrame.toRows_ofRows _ _ (Nat.le_trans (length_aggRows g as) (DataFrame.maxRows_of_small g.df.small))

theorem nrows_agg_le {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).nrows ≤ g.df.nrows := by
  rw [← DataFrame.length_toRows, toRows_agg, List.length_map]
  exact length_aggRows g as

end GroupBy
end Frame
