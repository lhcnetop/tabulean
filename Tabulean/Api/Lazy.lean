import Tabulean.Api.Join
import Tabulean.Api.AggPicked

/-! # LazyFrame mínimo: plano lógico, denotação, otimizador provado

`Plan σ` é o plano lógico (como o `LazyFrame` do polars); `Plan.denote` dá sua semântica
como lista de linhas e `Plan.collect` o executa. Teoremas:

* `toRows_collect`: executar = denotar;
* `denote_agg`: `agg` da tabela toda dá uma linha, mesmo sem linhas de entrada, a de `DataFrame.agg`;
* `denote_groupBy`: `group_by(…).agg(…)` no plano tem as linhas de `DataFrame.groupBy`;
* `denote_fuse`: fusão de filtros;
* `denote_pushFilter`: empurrar um filtro para baixo de `with_columns` e de `select` quando o
  predicado só usa colunas que passam intactas (a reescrita do predicado é `Expr.lower`);
* `denote_optimize`: o otimizador inteiro preserva a semântica, e portanto
  `collect_optimize : (p.optimize.collect).toRows = p.collect.toRows`.

O plano é `PlanOf S σ`, em que `S` é o tipo da origem dos dados: `Plan σ` é o caso
`S = DataFrame` (dados na memória), e `Api/Scan.lean` usa um arquivo Parquet ainda não lido.
As reescritas (`pushFilter`, `optimize`) não olham a origem e valem para qualquer `S`. -/

namespace Tabulean

/-- Plano lógico sobre uma origem de dados `S`. -/
inductive PlanOf (S : Schema → Type) : Schema → Type where
  | scan {σ : Schema} (src : S σ) : PlanOf S σ
  | filter {σ : Schema} (p : PlanOf S σ) (e : Expr σ .bool) : PlanOf S σ
  | select {σ τ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) : PlanOf S τ
  | withCols {σ τ ρ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) (U : Upsert σ τ ρ) : PlanOf S ρ
  | sort {σ : Schema} (p : PlanOf S σ) (ks : List (DataFrame.SortKey σ)) : PlanOf S σ
  | slice {σ : Schema} (p : PlanOf S σ) (offset len : Nat) : PlanOf S σ
  | groupAgg {σ κ α ρ : Schema} (p : PlanOf S σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : PlanOf S ρ
  /-- `agg` da tabela toda: uma linha. -/
  | agg {σ α : Schema} (p : PlanOf S σ) (as : Aggs σ α) : PlanOf S α

/-- Como mostrar a origem no `explain`. -/
class ExplainSrc (S : Schema → Type) where
  show' : {σ : Schema} → S σ → String

instance : ExplainSrc DataFrame := ⟨fun df => s!"DF {df.columnNames}; {df.nrows} linhas"⟩

/-- Plano lógico sobre dados na memória. -/
abbrev Plan : Schema → Type := PlanOf DataFrame

namespace Exprs
variable {σ : Schema}

/-- Colunas de saída de um `select` que são cópia direta de uma coluna de entrada. -/
def back : {τ : Schema} → Exprs σ τ → {u : DType} → Idx τ u → Option (Idx σ u)
  | _, .cons _ e _, _, .here => match e with
    | .col jx => some jx
    | _ => none
  | _, .cons _ _ rest, _, .there ix => rest.back ix

theorem back_spec {τ : Schema} (es : Exprs σ τ) {u : DType} (ix : Idx τ u) (jx : Idx σ u)
    (h : es.back ix = some jx) (r : Row σ) : (es.evalRow r).getIdx ix = r.getIdx jx := by
  induction es with
  | nil => cases ix
  | cons nm e rest ih =>
    cases ix with
    | here =>
      cases e <;> simp [back] at h
      subst h; rfl
    | there ix => exact ih ix h

end Exprs

theorem Expr.holds_and {σ : Schema} (a b : Expr σ .bool) (r : Row σ) :
    (a &&& b).holds r = (a.holds r && b.holds r) := by
  show (Expr.kand (a.eval r) (b.eval r) == some true) = ((a.eval r == some true) && (b.eval r == some true))
  generalize a.eval r = x; generalize b.eval r = y
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl

namespace Exprs
variable {σ : Schema}

/-- Uma expressão por coluna de `τ`. -/
def ofIdx : (τ : Schema) → (∀ {t : DType}, Idx τ t → Expr σ t) → Exprs σ τ
  | [], _ => .nil
  | (nm, _) :: τ, f => .cons nm (f .here) (ofIdx τ fun ix => f (.there ix))

theorem evalRow_ofIdx (τ : Schema) (f : ∀ {t : DType}, Idx τ t → Expr σ t) (r : Row σ) (q : Row τ)
    (h : ∀ {t : DType} (ix : Idx τ t), (f ix).eval r = q.getIdx ix) : (ofIdx τ f).evalRow r = q := by
  induction τ with
  | nil => rfl
  | cons p τ ih =>
    refine Prod.ext ?_ (ih _ q.2 fun ix => h (.there ix))
    exact ((f .here).evalM_eq_eval r).trans (h .here)

end Exprs

/-! ## `group_by` no plano -/

/-- Os nomes das agregações, para o `explain`. -/
def Aggs.names {σ : Schema} : {α : Schema} → Aggs σ α → List String
  | _, .nil => []
  | _, .cons nm _ as => nm :: as.names

/-- As linhas de `group_by(key).agg(as)`: uma por grupo, na ordem da 1ª ocorrência. Cada linha leva a posição dela,
de que a soma de `float64` em blocos depende. -/
def groupRows {σ κ α ρ : Schema} (key : Row σ → Row κ) (as : Aggs σ α) (A : SAppend κ α ρ) (rows : List (Row σ)) : List (Row ρ) :=
  (groupList (key ·.1) rows.zipIdx).map fun g => A.row g.1 (as.eval g.2)

/-- Agrupar linhas transformadas, com chaves e agregações que veem os mesmos valores. -/
theorem groupRows_map {σ σ' κ α ρ : Schema} (g : Row σ → Row σ') (key : Row σ → Row κ) (key' : Row σ' → Row κ) (as : Aggs σ α)
    (as' : Aggs σ' α) (A : SAppend κ α ρ) (hk : ∀ r, key' (g r) = key r)
    (ha : ∀ rs : List (Row σ × Nat), as'.eval (rs.map fun r => (g r.1, r.2)) = as.eval rs) (rows : List (Row σ)) :
    groupRows key' as' A (rows.map g) = groupRows key as A rows := by
  unfold groupRows
  rw [show (rows.map g).zipIdx = rows.zipIdx.map fun r => (g r.1, r.2) from List.zipIdx_map .., groupList_map_val, List.map_map]
  simp only [hk]
  apply List.map_congr_left; intro e _
  exact congrArg (A.row e.1) (ha e.2)

/-- De onde vem cada coluna de `P`, para escrever as chaves de `group_by` como expressões. -/
class ProjectSrc {σ : Schema} {ks : List String} {κ : Schema} (P : Project σ ks κ) where
  src : {t : DType} → Idx κ t → Idx σ t
  src_spec : ∀ {t : DType} (ix : Idx κ t) (r : Row σ), (P.row r).getIdx ix = r.getIdx (src ix)

instance ProjectSrc.nil {σ : Schema} : ProjectSrc (Project.nil (σ := σ)) where
  src ix := nomatch ix
  src_spec ix := nomatch ix

/-- `ProjectSrc.src` com uma coluna a mais à esquerda. -/
def ProjectSrc.srcCons {σ κ : Schema} {k : String} {t : DType} (h : Idx σ t) (f : {u : DType} → Idx κ u → Idx σ u) :
    {u : DType} → Idx ((k, t) :: κ) u → Idx σ u
  | _, .here => h
  | _, .there ix => f ix

instance ProjectSrc.cons {σ κ : Schema} {k : String} {ks : List String} {t : DType} [h : HasIdx σ k t] [P : Project σ ks κ]
    [Q : ProjectSrc P] : ProjectSrc (Project.cons (k := k) (h := h) (P := P)) where
  src := srcCons h.idx Q.src
  src_spec ix r := by
    cases ix with
    | here => rfl
    | there ix => exact Q.src_spec ix r

/-- `group_by` por expressões. -/
def DataFrame.groupByE {σ κ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) : GroupBy σ κ :=
  ⟨df, ks.evalRow, ks.evalColsT df 16, fun i => ks.row_evalColsT df 16 i⟩

/-- `agg` com o `SAppend` explícito. Assim o compilador gera uma cópia especializada do kernel, como na chamada direta; a genérica
leva até 50% mais tempo quando há muitos grupos. -/
def GroupBy.aggBy {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : DataFrame ρ := g.agg as

theorem DataFrame.toRows_groupByE {σ κ α ρ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    ((df.groupByE ks).agg as).toRows = groupRows ks.evalRow as A df.toRows := by
  rw [GroupBy.toRows_agg, show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id]; rfl

namespace PlanOf
variable {S : Schema → Type} {σ : Schema}

/-- **Denotação** do plano. -/
def denote : {σ : Schema} → Plan σ → List (Row σ)
  | _, .scan df => df.toRows
  | _, .filter p e => (denote p).filter e.holds
  | _, .select p es => (denote p).map es.evalRow
  | _, .withCols p es U => (denote p).map (fun r => U.row r (es.evalRow r))
  | _, .sort p ks => (denote p).mergeSort (DataFrame.SortKey.leRows ks)
  | _, .slice p o n => ((denote p).drop o).take n
  | _, .groupAgg p ks as A => groupRows ks.evalRow as A (denote p)
  | _, .agg p as => [as.eval (denote p).zipIdx]

mutual
/-- Execução. Um filtro entrega à operação seguinte a tabela de origem e um bit por linha (`picked`), e as linhas são copiadas só no
fim ou antes de uma operação que ainda não lê os bits: `sort`, `slice` e `groupAgg`. -/
def collect : {σ : Schema} → Plan σ → DataFrame σ
  | _, .scan df => df
  | _, .filter p e => ((picked p).filter e).force
  | _, .select p es => (picked p).selectDF es
  | _, .withCols p es U => @DataFrame.withColumns _ _ _ (collect p) es 16 U
  | _, .sort p ks => (collect p).sort ks
  | _, .slice p o n => (collect p).slice o n
  | _, .groupAgg p ks as A => ((collect p).groupByE ks).aggBy as A
  | _, .agg p as => (picked p).agg as

/-- O resultado do plano para uma operação que lê os bits: `filter`, `select`, `withCols` ou `agg`. -/
def picked : {σ : Schema} → Plan σ → Picked σ
  | _, .scan df => .of df
  | _, .filter p e => (picked p).filter e
  | _, .select p es => (picked p).select es
  | _, .withCols p es U => (picked p).withColumns es U
  | _, .sort p ks => .of ((collect p).sort ks)
  | _, .slice p o n => .of ((collect p).slice o n)
  | _, .groupAgg p ks as A => .of (((collect p).groupByE ks).aggBy as A)
  | _, .agg p as => .of ((picked p).agg as)
end

/-- Os dois modos de executar um plano dão as linhas da denotação. -/
theorem toRows_exec (p : Plan σ) : (collect p).toRows = denote p ∧ (picked p).toRows = denote p := by
  induction p with
  | scan df => exact ⟨rfl, Picked.toRows_of df⟩
  | filter p e ih => simp only [collect, picked, denote, Picked.toRows_force, Picked.toRows_filter, ih, and_self]
  | select p es ih => simp only [collect, picked, denote, Picked.toRows_selectDF, Picked.toRows_select, ih, and_self]
  | withCols p es U ih => simp only [collect, picked, denote, DataFrame.toRows_withColumns, Picked.toRows_withColumns, ih, and_self]
  | sort p ks ih => simp only [collect, picked, denote, Picked.toRows_of, DataFrame.toRows_sort, ih, and_self]
  | slice p o n ih => simp only [collect, picked, denote, Picked.toRows_of, DataFrame.toRows_slice, ih, and_self]
  | groupAgg p ks as A ih =>
    have h : (((collect p).groupByE ks).aggBy as A).toRows = groupRows ks.evalRow as A (denote p) := by
      rw [← ih.1]; exact DataFrame.toRows_groupByE _ ks as
    simp only [collect, picked, denote, Picked.toRows_of, h, and_self]
  | agg p as ih => simp only [collect, picked, denote, Picked.toRows_of, Picked.toRows_agg, ih, and_self]

/-- **Executar = denotar.** -/
theorem toRows_collect (p : Plan σ) : (collect p).toRows = denote p := (toRows_exec p).1

/-- **A tabela escolhida que `picked` entrega tem as linhas da denotação.** -/
theorem toRows_picked (p : Plan σ) : (picked p).toRows = denote p := (toRows_exec p).2

/-! ## Regras de reescrita -/

/-- Regra 1: fusão de filtros. -/
theorem denote_fuse (p : Plan σ) (a b : Expr σ .bool) :
    denote (.filter (.filter p a) b) = denote (.filter p (a &&& b)) := by
  simp only [denote, List.filter_filter]
  congr 1; funext r; rw [Expr.holds_and, Bool.and_comm]

/-- Empurra um filtro para o mais fundo possível (funde filtros no caminho). Não passa por `group_by`, nem quando só olha as
chaves: filtrar antes mudaria a posição das linhas, e com ela o arredondamento das somas de `float64`. -/
def pushFilter : {σ : Schema} → PlanOf S σ → Expr σ .bool → PlanOf S σ
  | _, .filter p a, b => pushFilter p (a &&& b)
  | _, .withCols p es U, e => match e.lower U.back with
    | some e' => .withCols (pushFilter p e') es U
    | none => .filter (.withCols p es U) e
  | _, .select p es, e => match e.lower es.back with
    | some e' => .select (pushFilter p e') es
    | none => .filter (.select p es) e
  | _, p, e => .filter p e

theorem filter_map_lower {σ ρ : Schema} (l : List (Row σ)) (g : Row σ → Row ρ) (e : Expr ρ .bool) (e' : Expr σ .bool)
    (heval : ∀ r, e'.eval r = e.eval (g r)) :
    (l.map g).filter e.holds = (l.filter e'.holds).map g := by
  rw [List.filter_map]
  congr 2; funext r; simp [Expr.holds, heval]

/-- Regra 2: **empurrar filtros** (por `with_columns` e `select`) e fundi-los preserva a semântica. -/
theorem denote_pushFilter (p : Plan σ) (e : Expr σ .bool) :
    denote (pushFilter p e) = (denote p).filter e.holds := by
  induction p with
  | scan df => rfl
  | filter p a ih =>
    simp only [pushFilter, ih, denote, List.filter_filter]
    congr 1; funext r; rw [Expr.holds_and, Bool.and_comm]
  | select p es ih =>
    simp only [pushFilter]
    split
    · rename_i e' he
      simp only [denote, ih]
      exact (filter_map_lower _ _ e e' (Expr.eval_lower _ _ (fun ix jx h r => es.back_spec ix jx h r) e e' he)).symm
    · rfl
  | withCols p es U ih =>
    simp only [pushFilter]
    split
    · rename_i e' he
      simp only [denote, ih]
      exact (filter_map_lower _ _ e e'
        (Expr.eval_lower _ _ (fun ix jx h r => U.back_spec ix jx h r (es.evalRow r)) e e' he)).symm
    · rfl
  | sort p ks _ => rfl
  | slice p o n _ => rfl
  | groupAgg p ks as A _ => rfl
  | agg p as _ => rfl

/-- Otimizador: aplica `pushFilter` em todo filtro, de baixo para cima. -/
def optimize : {σ : Schema} → PlanOf S σ → PlanOf S σ
  | _, .scan df => .scan df
  | _, .filter p e => pushFilter (optimize p) e
  | _, .select p es => .select (optimize p) es
  | _, .withCols p es U => .withCols (optimize p) es U
  | _, .sort p ks => .sort (optimize p) ks
  | _, .slice p o n => .slice (optimize p) o n
  | _, .groupAgg p ks as A => .groupAgg (optimize p) ks as A
  | _, .agg p as => .agg (optimize p) as

/-- **O otimizador preserva a semântica.** -/
theorem denote_optimize (p : Plan σ) : denote (optimize p) = denote p := by
  induction p with
  | scan df => rfl
  | filter p e ih => simp only [optimize, denote_pushFilter, ih, denote]
  | select p es ih => simp only [optimize, denote, ih]
  | withCols p es U ih => simp only [optimize, denote, ih]
  | sort p ks ih => simp only [optimize, denote, ih]
  | slice p o n ih => simp only [optimize, denote, ih]
  | groupAgg p ks as A ih => simp only [optimize, denote, ih]
  | agg p as ih => simp only [optimize, denote, ih]

/-- Executar o plano otimizado dá as mesmas linhas. -/
theorem collect_optimize (p : Plan σ) : (collect (optimize p)).toRows = (collect p).toRows := by
  rw [toRows_collect, toRows_collect, denote_optimize]

/-! ## API estilo polars -/

/-- `df.lazy()`. -/
def _root_.Tabulean.DataFrame.lazy (df : DataFrame σ) : Plan σ := .scan df

def withColumns {τ ρ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) [U : Upsert σ τ ρ] : PlanOf S ρ := .withCols p es U
def head (p : PlanOf S σ) (k : Nat := 5) : PlanOf S σ := .slice p 0 k

/-- Um plano agrupado (`lf.group_by(ks)`), à espera de `agg`. -/
structure Grouped (S : Schema → Type) (σ κ : Schema) where
  plan : PlanOf S σ
  keys : Exprs σ κ

/-- `lf.group_by(ks)` por nomes de colunas, conferidos no tipo. -/
def groupBy {κ : Schema} (p : PlanOf S σ) (ks : List String) [P : Project σ ks κ] [Q : ProjectSrc P] : Grouped S σ κ :=
  ⟨p, .ofIdx κ fun ix => .col (Q.src ix)⟩

/-- `lf.group_by(ks).agg(…)`: um grupo por linha, na ordem da 1ª ocorrência (`denote_groupBy`). -/
def Grouped.agg {κ α ρ : Schema} (g : Grouped S σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : PlanOf S ρ := .groupAgg g.plan g.keys as A

/-- **Especificação de `group_by` no plano**: as linhas são as da definição por listas, a mesma de `DataFrame.groupBy`. -/
theorem denote_groupBy {κ α ρ : Schema} (p : Plan σ) (ks : List String) [P : Project σ ks κ] [Q : ProjectSrc P]
    (as : Aggs σ α) [A : SAppend κ α ρ] :
    denote ((p.groupBy ks).agg as) = groupRows P.row as A (denote p) := by
  have e : (p.groupBy ks).keys.evalRow = P.row :=
    funext fun r => Exprs.evalRow_ofIdx κ _ r (P.row r) fun ix => (Q.src_spec ix r).symm
  show groupRows (p.groupBy ks).keys.evalRow as A (denote p) = _
  rw [e]

/-- **Especificação de `agg` no plano**: a linha de `DataFrame.agg` sobre uma tabela com as linhas do plano. -/
theorem denote_agg {α : Schema} (p : Plan σ) (as : Aggs σ α) (df : DataFrame σ) (h : df.toRows = denote p) :
    denote (p.agg as) = (df.agg as).toRows := by
  rw [DataFrame.toRows_agg', Row.canon_id, h]; rfl

/-- `collect()`; otimiza por padrão (`optimize := false` executa o plano como escrito). -/
def run (p : Plan σ) (opt : Bool := true) : DataFrame σ := collect (if opt then optimize p else p)

theorem toRows_run (p : Plan σ) (opt : Bool) : (p.run opt).toRows = denote p := by
  unfold run; split
  · rw [toRows_collect, denote_optimize]
  · rw [toRows_collect]

/-- Plano como texto, com recuo. -/
def explainAux [ExplainSrc S] : {σ : Schema} → PlanOf S σ → String → String
  | _, .scan src, ind => ind ++ ExplainSrc.show' src
  | _, .filter p e, ind => s!"{ind}FILTER {e}
" ++ explainAux p (ind ++ "  ")
  | _, .select p es, ind => s!"{ind}SELECT {es.names}
" ++ explainAux p (ind ++ "  ")
  | _, .withCols p es _, ind => s!"{ind}WITH_COLUMNS {es.names}
" ++ explainAux p (ind ++ "  ")
  | _, .sort p ks, ind => s!"{ind}SORT BY {ks.map (fun k => toString k.e)}
" ++ explainAux p (ind ++ "  ")
  | _, .slice p o n, ind => s!"{ind}SLICE offset={o} len={n}
" ++ explainAux p (ind ++ "  ")
  | _, .groupAgg p ks as _, ind => s!"{ind}AGGREGATE {as.names} BY {ks.names}
" ++ explainAux p (ind ++ "  ")
  | _, .agg p as, ind => s!"{ind}AGGREGATE {as.names}
" ++ explainAux p (ind ++ "  ")

/-- `explain()`: o plano como texto (de cima para baixo, como no polars). -/
def explain [ExplainSrc S] (p : PlanOf S σ) : String := explainAux p ""

end PlanOf

/-! Os nomes `Plan.…` dos teoremas continuam valendo. As funções ficam só em `PlanOf`: com um
apelido em `Plan`, a notação `p.filter` deixaria de achar o argumento `p : Plan σ`. -/
namespace Plan
export PlanOf (toRows_collect denote_fuse filter_map_lower denote_pushFilter denote_optimize
  collect_optimize toRows_run denote_agg denote_groupBy)
end Plan
end Tabulean
