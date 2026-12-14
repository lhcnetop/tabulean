import Tabulean.Api.Join

/-! # LazyFrame mínimo: plano lógico, denotação, otimizador provado

`Plan σ` é o plano lógico (como o `LazyFrame` do polars); `Plan.denote` dá sua semântica
como lista de linhas e `Plan.collect` o executa com os verbos eager. Teoremas:

* `toRows_collect`: executar = denotar;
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

/-- Execução com os verbos eager. -/
def collect : {σ : Schema} → Plan σ → DataFrame σ
  | _, .scan df => df
  | _, .filter p e => (collect p).filterE e
  | _, .select p es => (collect p).select es
  | _, .withCols p es U => @DataFrame.withColumns _ _ _ (collect p) es 16 U
  | _, .sort p ks => (collect p).sort ks
  | _, .slice p o n => (collect p).slice o n

/-- **Executar = denotar.** -/
theorem toRows_collect (p : Plan σ) : (collect p).toRows = denote p := by
  induction p with
  | scan df => rfl
  | filter p e ih => simp only [collect, denote, DataFrame.toRows_filterE, ih]
  | select p es ih => simp only [collect, denote, DataFrame.toRows_select, ih]
  | withCols p es U ih => simp only [collect, denote, DataFrame.toRows_withColumns, ih]
  | sort p ks ih => simp only [collect, denote, DataFrame.toRows_sort, ih]
  | slice p o n ih => simp only [collect, denote, DataFrame.toRows_slice, ih]

/-! ## Regras de reescrita -/

/-- Regra 1: fusão de filtros. -/
theorem denote_fuse (p : Plan σ) (a b : Expr σ .bool) :
    denote (.filter (.filter p a) b) = denote (.filter p (a &&& b)) := by
  simp only [denote, List.filter_filter]
  congr 1; funext r; rw [Expr.holds_and, Bool.and_comm]

/-- Empurra um filtro para o mais fundo possível (funde filtros no caminho). -/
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

/-- Otimizador: aplica `pushFilter` em todo filtro, de baixo para cima. -/
def optimize : {σ : Schema} → PlanOf S σ → PlanOf S σ
  | _, .scan df => .scan df
  | _, .filter p e => pushFilter (optimize p) e
  | _, .select p es => .select (optimize p) es
  | _, .withCols p es U => .withCols (optimize p) es U
  | _, .sort p ks => .sort (optimize p) ks
  | _, .slice p o n => .slice (optimize p) o n

/-- **O otimizador preserva a semântica.** -/
theorem denote_optimize (p : Plan σ) : denote (optimize p) = denote p := by
  induction p with
  | scan df => rfl
  | filter p e ih => simp only [optimize, denote_pushFilter, ih, denote]
  | select p es ih => simp only [optimize, denote, ih]
  | withCols p es U ih => simp only [optimize, denote, ih]
  | sort p ks ih => simp only [optimize, denote, ih]
  | slice p o n ih => simp only [optimize, denote, ih]

/-- Executar o plano otimizado dá as mesmas linhas. -/
theorem collect_optimize (p : Plan σ) : (collect (optimize p)).toRows = (collect p).toRows := by
  rw [toRows_collect, toRows_collect, denote_optimize]

/-! ## API estilo polars -/

/-- `df.lazy()`. -/
def _root_.Tabulean.DataFrame.lazy (df : DataFrame σ) : Plan σ := .scan df

def withColumns {τ ρ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) [U : Upsert σ τ ρ] : PlanOf S ρ := .withCols p es U
def head (p : PlanOf S σ) (k : Nat := 5) : PlanOf S σ := .slice p 0 k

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

/-- `explain()`: o plano como texto (de cima para baixo, como no polars). -/
def explain [ExplainSrc S] (p : PlanOf S σ) : String := explainAux p ""

end PlanOf

/-! Os nomes `Plan.…` dos teoremas continuam valendo. As funções ficam só em `PlanOf`: com um
apelido em `Plan`, a notação `p.filter` deixaria de achar o argumento `p : Plan σ`. -/
namespace Plan
export PlanOf (toRows_collect denote_fuse filter_map_lower denote_pushFilter denote_optimize
  collect_optimize toRows_run)
end Plan
end Tabulean
