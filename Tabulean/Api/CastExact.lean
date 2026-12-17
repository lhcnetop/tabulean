import Tabulean.Api.DtUnits
import Tabulean.Api.Verbs

/-! # `castExact`: converter sem perder nada

`cast` arredonda (`timestampNs` para `timestamp`) ou dá nulo (`int64` para `int32`). `castExact` converte uma coluna só se nenhum valor muda:

```lean
match df.castExact "t" .timestamp with
| .ok df => …          -- a coluna `t` agora é `timestamp`, com os mesmos instantes
| .error e => throw (IO.userError e)
```

Um valor não muda se a conversão de volta dá o mesmo valor (`CastT.Exact`). Por isso serve para todo par de tipos com `cast` nos dois sentidos. -/

namespace Tabulean

/-- A ida e a volta dão o mesmo valor, na igualdade da API. -/
def CastT.Exact (t u : DType) [CastT t u] [CastT u t] (x : t.Val) : Prop :=
  ((CastT.cast x : Option u.Val).bind CastT.cast).any (· == x) = true

namespace Expr
variable {σ : Schema} {t : DType}

/-- As linhas em que `cast u` muda o valor. Nulos não contam. -/
def castLoses (e : Expr σ t) (u : DType) [CastT t u] [CastT u t] : Expr σ .bool :=
  .and e.isNotNull (not (.fillNull (((e.cast u).cast t).eq e) (.lit (t := .bool) (some false))))

theorem holds_castLoses (e : Expr σ t) (u : DType) [CastT t u] [CastT u t] (r : Row σ) :
    (e.castLoses u).holds r = true ↔ ∃ x, e.eval r = some x ∧ ¬ CastT.Exact t u x := by
  simp only [castLoses, holds, isNotNull, not, cast, eq, eval, CastT.Exact]
  cases e.eval r with
  | none => simp [kand]
  | some x =>
    simp only [Option.bind_some, Option.isNone_some, Bool.not_false, Option.some.injEq, exists_eq_left']
    cases (CastT.cast x : Option u.Val) with
    | none => simp [kand, lift2]
    | some y =>
      simp only [Option.bind_some]
      cases (CastT.cast y : Option t.Val) with
      | none => simp [kand, lift2]
      | some z => simp only [lift2, Option.any_some]; cases z == x <;> simp [kand]

end Expr

namespace DataFrame
variable {σ : Schema}

/-- A coluna `name` com o tipo `u`, se nenhum valor muda; senão um erro que diz quantos mudam e mostra o primeiro. `cast` é a conversão que
arredonda. -/
def castExact {t : DType} {ρ : Schema} (df : DataFrame σ) (name : String) (u : DType) [HasIdx σ name t] [CastT t u] [CastT u t]
    [Upsert σ [(name, u)] ρ] : Except String (DataFrame ρ) :=
  let e : Expr σ t := Tabulean.col name
  let bad := df.filterE (e.castLoses u)
  if h : bad.nrows = 0 then .ok (df.withColumns (.cons name (e.cast u) .nil))
  else
    let x := match e.eval (bad.row ⟨0, Nat.pos_of_ne_zero h⟩) with | some x => toString x | none => "null"
    .error s!"castExact: column '{name}' has {bad.nrows} of {df.nrows} values that {repr u} cannot hold exactly; the first is {x}. Use cast to round"

/-- **`castExact` só dá certo se nenhum valor muda, e o resultado é o de `cast`.** -/
theorem castExact_ok {t : DType} {ρ : Schema} (df : DataFrame σ) (name : String) (u : DType) [HasIdx σ name t] [CastT t u] [CastT u t]
    [Upsert σ [(name, u)] ρ] (df' : DataFrame ρ) :
    df.castExact name u = .ok df' ↔
      (∀ r ∈ df.toRows, ∀ x, (Tabulean.col name : Expr σ t).eval r = some x → CastT.Exact t u x) ∧
        df' = df.withColumns (.cons name ((Tabulean.col name : Expr σ t).cast u) .nil) := by
  have key : (df.filterE ((Tabulean.col name : Expr σ t).castLoses u)).nrows = 0 ↔
      ∀ r ∈ df.toRows, ∀ x, (Tabulean.col name : Expr σ t).eval r = some x → CastT.Exact t u x := by
    have hl : (df.filterE ((Tabulean.col name : Expr σ t).castLoses u)).nrows =
        (df.toRows.filter ((Tabulean.col name : Expr σ t).castLoses u).holds).length := by
      rw [← toRows_filterE df _]; simp [toRows]
    rw [hl, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    refine forall_congr' fun r => forall_congr' fun _ => ?_
    rw [Expr.holds_castLoses]
    exact ⟨fun h x hx => Classical.byContradiction fun hn => h ⟨x, hx, hn⟩, fun h ⟨x, hx, hn⟩ => hn (h x hx)⟩
  unfold castExact
  simp only
  split
  · rename_i h
    rw [← key]
    exact ⟨fun e => ⟨h, by cases e; rfl⟩, fun e => by rw [e.2]⟩
  · rename_i h
    rw [← key]
    exact ⟨fun e => (by cases e), fun e => absurd e.1 h⟩

end DataFrame
end Tabulean
