import Tabulean.Api.Expr

/-! # As mesmas contas com menos colunas

`Sub τ σ` diz que `τ` são algumas das colunas de `σ`. `Expr.uses` lista as colunas que uma expressão lê, e `lower` a reescreve
para o schema menor (`Sub.eval_find`). `Api/ScanCols.lean` usa isto para ler menos colunas do arquivo, e `Api/Picked.lean`,
para copiar menos colunas depois de um filtro. -/

namespace Tabulean

theorem Expr.evalM_eq_eval {σ : Schema} {t : DType} (e : Expr σ t) (r : Row σ) : e.evalM r = e.eval r :=
  e.evalM_eq_map_canon r t.canon_id

/-! ## Subconjunto de colunas -/

/-- `τ` são algumas das colunas de `σ`, na mesma ordem. -/
inductive Sub : Schema → Schema → Type where
  | nil : Sub [] []
  | keep {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub (p :: τ) (p :: σ)
  | drop {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub τ (p :: σ)

namespace Sub

def row : {τ σ : Schema} → Sub τ σ → Row σ → Row τ
  | _, _, .nil, _ => ()
  | _, _, .keep s, r => (r.1, s.row r.2)
  | _, _, .drop s, r => s.row r.2

/-- A posição da coluna no schema menor, se ela ficou. -/
def find : {τ σ : Schema} → Sub τ σ → {t : DType} → Idx σ t → Option (Idx τ t)
  | _, _, .keep _, _, .here => some .here
  | _, _, .keep s, _, .there ix => (s.find ix).map .there
  | _, _, .drop _, _, .here => none
  | _, _, .drop s, _, .there ix => s.find ix

/-- As colunas de `σ` cujas posições estão em `want`. -/
def of (want : Nat → Bool) : (σ : Schema) → (τ : Schema) × Sub τ σ
  | [] => ⟨[], .nil⟩
  | p :: σ =>
    let ⟨τ, s⟩ := of (fun i => want (i + 1)) σ
    if want 0 then ⟨p :: τ, .keep s⟩ else ⟨τ, .drop s⟩

/-- As mesmas colunas, como expressões. -/
def exprs {ρ : Schema} : {τ σ : Schema} → Sub τ σ → (∀ {t : DType}, Idx σ t → Idx ρ t) → Exprs ρ τ
  | _, _, .nil, _ => .nil
  | (nm, _) :: _, _, .keep s, f => .cons nm (.col (f .here)) (s.exprs fun ix => f (.there ix))
  | _, _, .drop s, f => s.exprs fun ix => f (.there ix)

theorem evalRow_exprs {ρ τ σ : Schema} (s : Sub τ σ) (f : ∀ {t : DType}, Idx σ t → Idx ρ t) (r : Row ρ) (q : Row σ)
    (h : ∀ {t : DType} (ix : Idx σ t), r.getIdx (f ix) = q.getIdx ix) : (s.exprs f).evalRow r = s.row q := by
  induction s with
  | nil => rfl
  | keep s ih => exact Prod.ext (h .here) (ih _ q.2 fun ix => h (.there ix))
  | drop s ih => exact ih _ q.2 fun ix => h (.there ix)

theorem evalRow_cols {τ σ : Schema} (s : Sub τ σ) (r : Row σ) : (s.exprs id).evalRow r = s.row r :=
  s.evalRow_exprs _ r r fun _ => rfl

/-- Só as expressões das colunas que ficaram. -/
def pick {ρ : Schema} : {τ σ : Schema} → Sub τ σ → Exprs ρ σ → Exprs ρ τ
  | _, _, .nil, _ => .nil
  | _, _, .keep s, .cons nm e es => .cons nm e (s.pick es)
  | _, _, .drop s, .cons _ _ es => s.pick es

theorem evalRow_pick {ρ τ σ : Schema} (s : Sub τ σ) (es : Exprs ρ σ) (r : Row ρ) :
    (s.pick es).evalRow r = s.row (es.evalRow r) := by
  induction s with
  | nil => rfl
  | keep s ih => cases es with | cons nm e es => exact congrArg (Prod.mk _) (ih es)
  | drop s ih => cases es with | cons nm e es => exact ih es

/-- A linha menor, completada com os valores de `q`. -/
def fill : {τ σ : Schema} → Sub τ σ → Row σ → Row τ → Row σ
  | _, _, .nil, _, _ => ()
  | _, _, .keep s, q, r => (r.1, s.fill q.2 r.2)
  | _, _, .drop s, q, r => (q.1, s.fill q.2 r)

theorem fill_row {τ σ : Schema} (s : Sub τ σ) (q : Row σ) : s.fill q (s.row q) = q := by
  induction s with
  | nil => rfl
  | keep s ih => exact congrArg (Prod.mk _) (ih q.2)
  | drop s ih => exact congrArg (Prod.mk _) (ih q.2)

theorem fill_find {τ σ : Schema} (s : Sub τ σ) (q : Row σ) {t : DType} (ix : Idx σ t) (jx : Idx τ t)
    (h : s.find ix = some jx) (r : Row τ) : (s.fill q r).getIdx ix = r.getIdx jx := by
  induction s with
  | nil => cases ix
  | keep s ih =>
    cases ix with
    | here => cases h; rfl
    | there ix =>
      simp only [find, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact ih q.2 ix k hk r.2
  | drop s ih =>
    cases ix with
    | here => cases h
    | there ix => exact ih q.2 ix jx h r

/-- Uma expressão reescrita para o schema menor tem o mesmo valor. -/
theorem eval_find {τ σ : Schema} (s : Sub τ σ) {t : DType} (e : Expr σ t) (e' : Expr τ t)
    (h : e.lower s.find = some e') (q : Row σ) : e'.eval (s.row q) = e.eval q := by
  rw [Expr.eval_lower s.find (s.fill q) (fun ix jx hj r => s.fill_find q ix jx hj r) e e' h, s.fill_row]

end Sub

/-! ## Colunas usadas e troca de schema -/

/-- Posições das colunas que a expressão lê. -/
def Expr.uses {σ : Schema} : {t : DType} → Expr σ t → List Nat
  | _, .col ix => [ix.toNat]
  | _, .lit _ => []
  | _, .map _ _ a | _, .mapK _ _ _ a | _, .isNull a => a.uses
  | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => a.uses ++ b.uses
  | _, .cond c a b => c.uses ++ a.uses ++ b.uses

namespace Exprs
variable {σ ρ : Schema}

def uses : {τ : Schema} → Exprs σ τ → List Nat
  | _, .nil => []
  | _, .cons _ e es => e.uses ++ es.uses

def lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : {τ : Schema} → Exprs ρ τ → Option (Exprs σ τ)
  | _, .nil => some .nil
  | _, .cons nm e es => do let e' ← e.lower f; let es' ← es.lower f; pure (.cons nm e' es')

theorem evalRow_lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (r : Row σ) (q : Row ρ)
    {τ : Schema} (hf : ∀ {t : DType} (e : Expr ρ t) (e' : Expr σ t), e.lower f = some e' → e'.eval r = e.eval q)
    (es : Exprs ρ τ) (es' : Exprs σ τ) (h : es.lower f = some es') : es'.evalRow r = es.evalRow q := by
  induction es with
  | nil => cases h; rfl
  | cons nm e es ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e', he, es', hes, rfl⟩ := h
    simp only [evalRow, ih es' hes, Expr.evalM_eq_eval, hf e e' he]; rfl

/-- A expressão de uma coluna. -/
def get : {τ : Schema} → Exprs σ τ → {t : DType} → Idx τ t → Expr σ t
  | _, .cons _ e _, _, .here => e
  | _, .cons _ _ es, _, .there ix => es.get ix

theorem eval_get {τ : Schema} (es : Exprs σ τ) {t : DType} (ix : Idx τ t) (r : Row σ) :
    (es.get ix).eval r = (es.evalRow r).getIdx ix := by
  induction es with
  | nil => cases ix
  | cons nm e es ih =>
    cases ix with
    | here => exact (e.evalM_eq_eval r).symm
    | there ix => exact ih ix

end Exprs

end Tabulean
