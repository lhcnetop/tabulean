# Porta: casos esquecidos


Dadas as hipóteses e a lista de casos de um `when`, acha uma linha que não cai em nenhum caso, ou prova que não há.

**O que promete**: as provas são campos da estrutura `CaseEngine`. `complete` quer dizer que nenhuma linha que cumpre as hipóteses fica de fora; `missing r` traz uma linha que de fato fica de fora. `possiblyMissing` não promete nada: é "não sei". Para as condições `Exact`, essa resposta nunca aparece.

**Só testado**: o texto que descreve a região suspeita e a escolha do exemplo mostrado.

## O que é

```lean
abbrev Guarantees.Pred (σ : Schema) : Type := Expr σ .bool
```

The row satisfies every assumption. A null condition does not hold.

```lean
def Guarantees.Meets {σ : Schema} (assumptions : List (Guarantees.Pred σ)) (r : Row σ) : Prop := ∀ e ∈ assumptions, e.holds r = true
```

The row falls in some case.

```lean
def Guarantees.Covered {σ : Schema} (cases : List (Guarantees.Pred σ)) (r : Row σ) : Prop := ∃ c ∈ cases, c.holds r = true

inductive Coverage (σ : Schema) where
  | complete
  | missing (example_ : Row σ)
  | possiblyMissing (region : String)
```


## O que promete, numa tabela

```lean
structure CaseEngine where
  check : {σ : Schema} → (assumptions cases : List (Pred σ)) → Coverage σ
  /-- `complete`: no row that meets the assumptions is left out. -/
  complete_sound : ∀ {σ : Schema} (as cs : List (Pred σ)), check as cs = .complete → ∀ r, Meets as r → Covered cs r
  /-- `missing`: the example is a real one. -/
  missing_sound : ∀ {σ : Schema} (as cs : List (Pred σ)) (r : Row σ), check as cs = .missing r → Meets as r ∧ ¬ Covered cs r
  /-- The conditions for which the answer is always exact. -/
  Exact : {σ : Schema} → Pred σ → Prop
  exact_decides : ∀ {σ : Schema} (as cs : List (Pred σ)), (∀ e ∈ as ++ cs, Exact e) → ∀ s, check as cs ≠ .possiblyMissing s
  /-- `true`: after the cases `before`, the case `c` never happens. -/
  unreachable : {σ : Schema} → (assumptions before : List (Pred σ)) → Pred σ → Bool
  unreachable_sound : ∀ {σ : Schema} (as before : List (Pred σ)) (c : Pred σ), unreachable as before c = true →
    ∀ r, Meets as r → ¬ Covered before r → c.holds r = false
  /-- `true`: no row at all meets the assumptions. -/
  contradictory : {σ : Schema} → List (Pred σ) → Bool
  contradictory_sound : ∀ {σ : Schema} (as : List (Pred σ)), contradictory as = true → ∀ r, ¬ Meets as r
```


O motor que cumpre a estrutura.

```lean
def Guarantees.caseEngineWith
  (describe : (σ : Schema) → List (Guarantees.Pred σ) → List (Guarantees.Pred σ) → String) :
  Guarantees.CaseEngine
  -- só a assinatura: o corpo não é congelado
```


O tipo já diz tudo, menos o que é `Exact` neste motor. Ele se define pelo funcionamento do motor, então o que interessa é o teorema: toda condição que `handled` aceita é `Exact`.

The engine sees the whole condition: its only unknowns are columns.

```lean
def Guarantees.Exact {σ : Schema} (e : Guarantees.Pred σ) : Prop
```

**The answers are exact** for these conditions: never `possiblyMissing`.

```lean
theorem Guarantees.exact_of_handled {σ : Schema} {e : Guarantees.Pred σ} (h : Guarantees.handled e = true) :
  Guarantees.Exact e
  -- axiomas: propext, Classical.choice, Quot.sound
```

The engine has a rule for each step of the expression.

```lean
def Guarantees.handled {σ : Schema} {t : DType} (e : Expr σ t) : Bool
  -- só a assinatura: o corpo não é congelado
```


## O que promete, em várias tabelas

The content of all the tables.

```lean
abbrev Guarantees.World {k : Nat} (Δ : Fin k → Schema) : Type := (i : Fin k) → List (Row (Δ i))
```

A condition on a row of table `b` that may count related rows of the other tables.

```lean
inductive Cond {k : Nat} (Δ : Fin k → Schema) (b : Fin k) : Type where
  | row (e : Pred (Δ b))
  /-- At least `n` rows of table `i` satisfy `e` together with this one. -/
  | atLeast (n : Nat) (i : Fin k) {ρ : Schema} (A : SAppend (Δ b) (Δ i) ρ) (e : Pred ρ)
  | and (p q : Cond Δ b)
  | or (p q : Cond Δ b)
  | not (p : Cond Δ b)
```

Three-valued, as in `Expr.eval`: the negation of null is null.

```lean
def Guarantees.Cond.eval {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (w : Guarantees.World Δ)
  (r : Row (Δ b)) : Guarantees.Cond Δ b → Option Bool
  | .row e => e.eval r
  | .atLeast n i A e => some (decide (n ≤ (w i).countP fun s => e.holds (A.row r s)))
  | .and p q => Expr.kand (p.eval w r) (q.eval w r)
  | .or p q => Expr.kor (p.eval w r) (q.eval w r)
  | .not p => (p.eval w r).map (!·)

def Guarantees.Cond.holds {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (w : Guarantees.World Δ)
  (r : Row (Δ b)) (c : Guarantees.Cond Δ b) : Bool := c.eval w r == some true
```

Each assumption is about every row of its table.

```lean
def Guarantees.MeetsAll {k : Nat} {Δ : Fin k → Schema} (as : List ((b : Fin k) × Guarantees.Cond Δ b))
  (w : Guarantees.World Δ) : Prop :=
  ∀ a ∈ as, ∀ r ∈ w a.1, a.2.holds w r = true

inductive WorldCoverage {k : Nat} (Δ : Fin k → Schema) (b : Fin k) where
  | complete
  | missing (tables : World Δ) (example_ : Row (Δ b))
  | possiblyMissing (region : String)

structure WorldEngine where
  check : {k : Nat} → {Δ : Fin k → Schema} → {b : Fin k} → List ((b : Fin k) × Cond Δ b) → List (Cond Δ b) → WorldCoverage Δ b
  complete_sound : ∀ {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)),
    check as cs = .complete → ∀ w, MeetsAll as w → ∀ r ∈ w b, ∃ c ∈ cs, c.holds w r = true
  missing_sound : ∀ {k : Nat} {Δ : Fin k → Schema} {b : Fin k} (as : List ((b : Fin k) × Cond Δ b)) (cs : List (Cond Δ b)) (w : World Δ) (r : Row (Δ b)),
    check as cs = .missing w r → MeetsAll as w ∧ r ∈ w b ∧ ∀ c ∈ cs, c.holds w r = false
```

The engine for several tables.

```lean
def Guarantees.worldEngine : Guarantees.WorldEngine
  -- só a assinatura: o corpo não é congelado
```


## Definições de apoio

```lean
structure Gap (σ : Schema) where
  region : List (Pred σ)
  /-- A real row of the region, met by the search. `none`: the engine could not tell whether the region has one. -/
  example_ : Option (Row σ)
  /-- Is it proved that every row of the region is a gap? -/
  whole : Bool
```

Why a case never happens: the assumptions that rule it out, and whether the earlier cases are needed too.

```lean
structure Unreachable (σ : Schema) where
  position : Nat
  because : List (Pred σ)
  /-- Earlier cases that take its rows. -/
  earlier : List Nat
```

**The whole answer.** `contradictory`: no row meets the assumptions, and `why` are the ones that clash. Otherwise, what is left out
of the cases (`all`: is it proved that there is nothing else?) and the cases that never happen.

```lean
inductive Answer (σ : Schema) where
  | contradictory (why : List (Pred σ))
  | cases (gaps : List (Gap σ)) (all : Bool) (dead : List (Unreachable σ))
```

