import Tabulean.Api.Verbs
import Tabulean.Compute.Agg

/-! # Agregações, `group_by`, `unique`, `value_counts`, `describe`, `null_count`

* `AggExpr σ u`: uma expressão `e : Expr σ t` e uma função de redução
  `List (Option t.Val × Nat) → Option u.Val` sobre os valores do grupo **com a linha de origem**.
  Denotação sobre um grupo de linhas numeradas: `a.eval rows = a.f (rows.map (e.eval ·.1, ·.2))`.
  `sum`, `mean`, `min`, `max`, `count`, `len`, `n_unique`, `first`, `last`, `std` são
  construtores derivados; só a soma de `float64` usa a linha (ver abaixo).
* **Soma de `float64` em blocos** (`blockSumF`): as linhas são divididas em blocos de
  `blockSize` (65536) pela posição no frame; cada bloco soma seus valores em ordem a partir de
  `0`, e as somas dos blocos em que o grupo aparece são somadas em ordem a partir de `0`. É a
  ordem dos kernels paralelos (`groupAgg`, `sumF64`): o resultado é determinístico, não depende
  do número de threads e difere da soma sequencial só por arredondamento. `mean` de `float64`
  usa a mesma soma. Somas de inteiros são exatas (`Int64` modular) e não mudam.
* `groupList key xs`: agrupamento de referência em listas, grupos na ordem da 1ª ocorrência
  (como `group_by(..., maintain_order=True)` do polars).
* Teoremas: os grupos particionam as linhas (`groupList_perm`), a soma das contagens é o número
  de linhas (`sum_len_groupList`) e, para `int64`, a soma das somas por grupo é a soma total
  (`sum_sums_groupList`). O mesmo vale no frame (`agg_len_total`, `agg_sum_total`).

**Ponto de ligação**: `GroupBy.agg` é a versão de referência (listas + `ofRows`). Um kernel de
group-by por hash deve provar `toRows_agg` (ou a igualdade com `GroupBy.agg`). -/

namespace Tabulean

/-! ## Expressões de agregação -/

/-- Agregação: reduz os valores de `e` num grupo. -/
structure AggExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  f : List (Option t.Val × Nat) → Option u.Val

namespace AggExpr
variable {σ : Schema} {u : DType}

/-- Denotação sobre um grupo de linhas (cada uma com sua posição no frame). -/
def eval (a : AggExpr σ u) (rows : List (Row σ × Nat)) : Option u.Val :=
  a.f (rows.map fun r => (a.e.eval r.1, r.2))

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

/-- **Soma em blocos** de `Float` (nulos ignorados): cada bloco de `blockSize` linhas (pela
posição `i / blockSize`) soma em ordem a partir de `0`; as somas dos blocos presentes são
somadas em ordem a partir de `0`. Uma linha nula ainda abre seu bloco (contribui `+0`). -/
def blockSumF (vs : List (Option Float × Nat)) : Float := go vs 0 none
where
  go : List (Option Float × Nat) → Float → Option (Nat × Float) → Float
    | [], acc, none => acc
    | [], acc, some (_, p) => acc + p
    | (o, i) :: r, acc, cur =>
      let b := i / blockSize
      let (acc, p) := match cur with
        | some (b', p) => if b' == b then (acc, p) else (acc + p, 0)
        | none => (acc, 0)
      go r acc (some (b, match o with | some x => p + x | none => p))

/-- Soma de um grupo: em blocos para `float64`, sequencial (exata) para os demais tipos. -/
def sumPos : (t : DType) → [NumT t] → List (Option t.Val × Nat) → t.Val
  | .float64, _, vs => blockSumF vs
  | _, _, vs => sumVals (vs.map (·.1))

/-- Média: soma em blocos / contagem para `float64`; para os demais, soma em `Float`. -/
def meanPos : (t : DType) → [NumT t] → List (Option t.Val × Nat) → Option Float
  | .float64, _, vs =>
    let k := (nonNull (vs.map (·.1))).length
    if k = 0 then none else some (blockSumF vs / k.toFloat)
  | _, _, vs => meanVals (vs.map (·.1))

/-- Distintos (com nulo como um valor), na ordem da 1ª ocorrência. -/
def distinct {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

namespace Expr
variable {σ : Schema} {t : DType}

def sum [NumT t] (e : Expr σ t) : AggExpr σ t := ⟨"sum", e, fun vs => some (sumPos t vs)⟩
def mean [NumT t] (e : Expr σ t) : AggExpr σ .float64 := ⟨"mean", e, meanPos t⟩
def std [NumT t] (e : Expr σ t) : AggExpr σ .float64 := ⟨"std", e, fun vs => stdVals (vs.map (·.1))⟩
def min [OrdT t] (e : Expr σ t) : AggExpr σ t := ⟨"min", e, fun vs => minVals (vs.map (·.1))⟩
def max [OrdT t] (e : Expr σ t) : AggExpr σ t := ⟨"max", e, fun vs => maxVals (vs.map (·.1))⟩
/-- Número de valores não nulos. -/
def count (e : Expr σ t) : AggExpr σ .int64 :=
  ⟨"count", e, fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length)⟩
def nullCount (e : Expr σ t) : AggExpr σ .int64 :=
  ⟨"null_count", e, fun vs => some (Int64.ofNat ((vs.map (·.1)).filter Option.isNone).length)⟩
/-- Número de valores distintos (nulo conta como um valor, como no polars). -/
def nUnique (e : Expr σ t) : AggExpr σ .int64 :=
  ⟨"n_unique", e, fun vs => some (Int64.ofNat (distinct (vs.map (·.1))).length)⟩
def first (e : Expr σ t) : AggExpr σ t := ⟨"first", e, fun vs => vs.head?.bind (·.1)⟩
def last (e : Expr σ t) : AggExpr σ t := ⟨"last", e, fun vs => vs.getLast?.bind (·.1)⟩

end Expr

/-- Número de linhas do grupo (`pl.len()`). -/
def len {σ : Schema} : AggExpr σ .int64 := ⟨"len", Expr.lit (t := .bool) none, fun vs => some (Int64.ofNat vs.length)⟩

/-- Agregações nomeadas; schema de saída no tipo. Construa com `aggs![…]`. -/
inductive Aggs (σ : Schema) : Schema → Type where
  | nil : Aggs σ []
  | cons (nm : String) {u : DType} {α : Schema} (a : AggExpr σ u) (rest : Aggs σ α) : Aggs σ ((nm, u) :: α)

/-- Denotação: a linha de agregados de um grupo. -/
def Aggs.eval {σ : Schema} : {α : Schema} → Aggs σ α → List (Row σ × Nat) → Row α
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
  ofRows α [as.eval df.toRows.zipIdx]

theorem toRows_agg' {α : Schema} (df : DataFrame σ) (as : Aggs σ α) :
    (df.agg as).toRows = [(as.eval df.toRows.zipIdx).canon] := by
  rw [agg, toRows_ofRows _ _ (maxRows_of_small (n := [as.eval df.toRows.zipIdx].length) (by simp only [List.length_singleton]; frame_small))]
  rfl

end DataFrame

namespace GroupBy
variable {σ κ : Schema}

/-- Linhas do frame numeradas pela posição (a soma de `float64` em blocos usa a posição). -/
def rowsIdx (g : GroupBy σ κ) : List (Row σ × Nat) := g.df.toRows.zipIdx

/-- Linhas de saída (semântica): chave do grupo seguida dos agregados. -/
def aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : List (Row ρ) :=
  (groupList (g.key ·.1) g.rowsIdx).map fun kr => A.row kr.1 (as.eval kr.2)

/-- `group_by(...).agg(...)` (referência: grupos na ordem da 1ª ocorrência). -/
def agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : DataFrame ρ :=
  DataFrame.ofRows ρ (g.aggRows as)

theorem length_aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.aggRows as).length ≤ g.df.nrows := by
  simp only [aggRows, List.length_map]
  exact Nat.le_trans (length_groupList_le _ _) (by simp [rowsIdx, DataFrame.length_toRows])

/-- **Especificação de `agg`**. -/
theorem toRows_agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).toRows = (g.aggRows as).map Row.canon :=
  DataFrame.toRows_ofRows _ _ (Nat.le_trans (length_aggRows g as) (DataFrame.maxRows_of_small g.df.small))

theorem nrows_agg_le {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).nrows ≤ g.df.nrows := by
  rw [← DataFrame.length_toRows, toRows_agg, List.length_map]
  exact length_aggRows g as

end GroupBy

/-! ## Teoremas no frame: contagem e soma conservadas pelo `group_by` -/

namespace GroupBy
variable {σ κ : Schema}

/-- A parte "agregados" das linhas de saída, depois de materializadas. -/
theorem toRows_agg_right {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).toRows.map A.right = (groupList (g.key ·.1) g.rowsIdx).map (fun kr => (as.eval kr.2).canon) := by
  rw [toRows_agg, aggRows, List.map_map, List.map_map]
  congr 1; funext kr
  simp [A.row_canon, A.right_row]

theorem length_rowsIdx (g : GroupBy σ κ) : g.rowsIdx.length = g.df.toRows.length := by
  simp [rowsIdx]

theorem map_eval_rowsIdx {t : DType} (g : GroupBy σ κ) (e : Expr σ t) :
    g.rowsIdx.map (e.eval ·.1) = g.df.toRows.map e.eval := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 g.df.toRows, List.map_map]
  rfl

/-- **`len` por grupo soma o número de linhas** (`df.group_by(ks).agg(n=pl.len())["n"].sum() == df.height`). -/
theorem agg_len_total {ρ : Schema} (g : GroupBy σ κ) (nm : String) [A : SAppend κ [(nm, .int64)] ρ] :
    ((g.agg (.cons nm len .nil)).toRows.map (fun r => (A.right r).first.getD 0)).foldr (· + ·) 0
      = Int64.ofNat g.df.nrows := by
  rw [show (fun r => (A.right r).first.getD 0) = (fun v => v.getD 0) ∘ Row.first ∘ A.right from rfl,
    ← List.map_map, ← List.map_map, toRows_agg_right, List.map_map, List.map_map,
    ← DataFrame.length_toRows, ← length_rowsIdx, ← sum_len_groupList (g.key ·.1) g.rowsIdx]
  generalize groupList (g.key ·.1) g.rowsIdx = gs
  induction gs with
  | nil => rfl
  | cons kr gs ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, Int64.ofNat_add, ih]
    congr 1; simp [len, AggExpr.eval, Aggs.eval, Row.canon, DType.canon]; rfl

/-- **`sum` por grupo soma o total** (inteiros, com aritmética `Int64` modular — exata, sem
erro de arredondamento): `df.group_by(ks).agg(s=pl.col(x).sum())["s"].sum() == df[x].sum()`. -/
theorem agg_sum_total {ρ : Schema} (g : GroupBy σ κ) (nm : String) (e : Expr σ .int64)
    [A : SAppend κ [(nm, .int64)] ρ] :
    ((g.agg (.cons nm e.sum .nil)).toRows.map (fun r => (A.right r).first.getD 0)).foldr (· + ·) 0
      = sumVals (t := .int64) (g.df.toRows.map e.eval) := by
  rw [show (fun r => (A.right r).first.getD 0) = (fun v => v.getD 0) ∘ Row.first ∘ A.right from rfl,
    ← List.map_map, ← List.map_map, toRows_agg_right, List.map_map, List.map_map,
    ← map_eval_rowsIdx, ← sum_sums_groupList (g.key ·.1) (e.eval ·.1) g.rowsIdx]
  congr 1; apply List.map_congr_left; intro kr _
  simp only [Function.comp, Aggs.eval, AggExpr.eval, Expr.sum, sumPos, List.map_map]
  rfl

end GroupBy

/-! ## unique, value_counts, null_count, describe -/

namespace DataFrame
variable {σ : Schema}

theorem length_distinct_le {α : Type} [BEq α] (xs : List α) : (distinct xs).length ≤ xs.length := by
  suffices ∀ acc : List α, (xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).length
      ≤ acc.length + xs.length by simpa [distinct] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := ih acc; omega
    · have := ih (acc ++ [x]); simp at this; omega

/-- `unique()`: remove linhas repetidas, mantendo a 1ª ocorrência e a ordem. -/
def unique (df : DataFrame σ) : DataFrame σ := ofRows σ (distinct df.toRows)

theorem toRows_unique (df : DataFrame σ) : df.unique.toRows = (distinct df.toRows).map Row.canon :=
  toRows_ofRows _ _ (Nat.le_trans (length_distinct_le _) (by rw [length_toRows]; exact maxRows_of_small df.small))

/-- `value_counts(col)`: valores distintos (na ordem da 1ª ocorrência) e suas contagens.
Com `sort := true`, ordena por contagem decrescente (estável). -/
def valueCounts (df : DataFrame σ) (nm : String) {t : DType} [h : HasIdx σ nm t] (sort : Bool := false) :
    DataFrame [(nm, t), ("count", .int64)] :=
  let gs := groupList id (df.toRows.map (·.getIdx h.idx))
  let rows : List (Row [(nm, t), ("count", .int64)]) := gs.map fun g => (g.1, some (Int64.ofNat g.2.length), ())
  let rows := if sort then rows.mergeSort (fun a b => (b.2.1.getD 0) ≤ (a.2.1.getD 0)) else rows
  ofRows _ rows

/-- Contagem de nulos por coluna. -/
def nullCounts (df : DataFrame σ) : List (String × Nat) :=
  go df.cols
where
  go : {σ : Schema} → {n : Nat} → Cols σ n → List (String × Nat)
    | [], _, .nil => []
    | _ :: _, _, .cons nm c rest => (nm, c.nullCount) :: go rest

end DataFrame

/-- Conversão para estatísticas descritivas (tipos sem instância aparecem só com contagens). -/
class ToStat (t : DType) where
  toFloat? : t.Val → Option Float

instance (priority := low) ToStat.fallback {t : DType} : ToStat t := ⟨fun _ => none⟩
instance : ToStat .bool := ⟨fun b => some (if b then 1 else 0)⟩
instance : ToStat .int32 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .int64 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .float64 := ⟨some⟩

/-- Estatísticas de uma coluna, como no `describe()` do polars (quantis pelo método "nearest"). -/
structure ColStats where
  name : String
  count : Nat
  nullCount : Nat
  mean : Option Float
  std : Option Float
  min : Option Float
  q25 : Option Float
  median : Option Float
  q75 : Option Float
  max : Option Float

def ColStats.ofValues (name : String) (vs : List (Option Float)) (nulls : Nat) : ColStats :=
  let xs := (vs.filterMap id).toArray
  let n := xs.size
  let sorted := xs.qsort (· < ·)
  let q (p : Float) : Option Float :=
    if n = 0 then none else
      let i := (p * (n - 1).toFloat).round.toUInt64.toNat
      sorted[Nat.min i (n - 1)]?
  let mean := if n = 0 then none else some (xs.foldl (· + ·) 0 / n.toFloat)
  let std := match mean with
    | some m => if n < 2 then none else some (Float.sqrt (xs.foldl (fun a x => a + (x - m) * (x - m)) 0 / (n - 1).toFloat))
    | none => none
  { name, count := n, nullCount := nulls, mean, std, min := sorted[0]?, q25 := q 0.25, median := q 0.5,
    q75 := q 0.75, max := sorted[n - 1]? }

class DescribeAll (σ : Schema) where
  stats : {n : Nat} → Cols σ n → List ColStats

instance : DescribeAll [] := ⟨fun _ => []⟩
instance {nm : String} {t : DType} {σ : Schema} [ToStat t] [D : DescribeAll σ] : DescribeAll ((nm, t) :: σ) where
  stats := fun
    | .cons nm' c rest =>
      let vs := c.toList
      let fs := vs.map (·.bind ToStat.toFloat?)
      let nulls := (vs.filter Option.isNone).length
      let st := ColStats.ofValues nm' fs nulls
      -- colunas sem conversão numérica: só contagens
      let st := if (vs.filterMap id).length > 0 && (fs.filterMap id).isEmpty then
        { st with count := (vs.filterMap id).length } else st
      st :: D.stats rest

namespace DataFrame
variable {σ : Schema}

/-- Estatísticas descritivas por coluna. -/
def describeStats (df : DataFrame σ) [D : DescribeAll σ] : List ColStats := D.stats df.cols

private def fmtF (o : Option Float) : String :=
  match o with
  | some x => toString x
  | none => "null"

/-- `describe()`: tabela de texto (statistic × colunas). Quando existir `utf8` em `DType`
(frente "disco"), passa a devolver um `DataFrame`. -/
def describe (df : DataFrame σ) [DescribeAll σ] : String := Id.run do
  let st := df.describeStats
  let rows : List (String × (ColStats → String)) :=
    [("count", fun s => toString s.count), ("null_count", fun s => toString s.nullCount),
     ("mean", fun s => fmtF s.mean), ("std", fun s => fmtF s.std), ("min", fun s => fmtF s.min),
     ("25%", fun s => fmtF s.q25), ("50%", fun s => fmtF s.median), ("75%", fun s => fmtF s.q75),
     ("max", fun s => fmtF s.max)]
  let table := ("statistic" :: st.map (·.name)) :: rows.map (fun (lbl, f) => lbl :: st.map f)
  let ncol := st.length + 1
  let widths := (List.range ncol).map fun j => table.foldl (fun m r => Nat.max m ((r.getD j "").length)) 0
  let fmt (r : List String) : String :=
    "│ " ++ " │ ".intercalate ((List.range ncol).map fun j =>
      let s := r.getD j ""; s.pushn ' ' (widths.getD j 0 - s.length)) ++ " │"
  let mut out := fmt table.head! ++ "\n"
  for r in table.tail do out := out ++ fmt r ++ "\n"
  return out

end DataFrame
end Tabulean
