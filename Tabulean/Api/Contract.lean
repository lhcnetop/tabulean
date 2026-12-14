import Tabulean.Api.Checked
import Tabulean.Api.Window
import Std.Data.HashSet.Lemmas

/-! # Contratos de dados: regras checadas uma vez, com consequência nos teoremas

```lean
def zonasOk : Contract Zonas := [.notNull "id", .unique "id"]
def corridasOk (zs : DataFrame Zonas) : Contract Corridas :=
  [.notNull "id", .subset "id" zs "id", .between "tarifa" (-100.0) 1000.0]

match zonasOk.check zonas with
| .ok z => …            -- `z.1` é o frame; `z.2` prova cada regra
| .error vs => for v in vs do IO.println v   -- regra, quantas linhas violam e as primeiras
```

Uma `Rule` junta três coisas: a propriedade (`Holds`), o verificador (`bad`, as posições das
linhas que violam) e a prova de que "nenhuma violação" equivale à propriedade (`bad_iff`). Então
um contrato aprovado é uma **hipótese** para os teoremas: `unique` é a hipótese `KeyUnique` de
`nrows_join_left`, e `nrows_join_inner` usa `notNull`, `subset` e `unique`.

Nulos: só `notNull` reclama deles. As outras regras ignoram valores nulos, como `CHECK`,
`UNIQUE` e chave estrangeira no SQL. `NaN` não está em nenhum intervalo e é igual a si mesmo. -/

namespace Tabulean

/-- Uma regra sobre um frame, com verificador correto. -/
structure Rule (σ : Schema) where
  name : String
  /-- O que a regra garante. -/
  Holds : DataFrame σ → Prop
  /-- Posições (a partir de 0) das linhas que violam a regra, em ordem. -/
  bad : DataFrame σ → List Nat
  bad_iff : ∀ df, bad df = [] ↔ Holds df

/-- Posições em que `q` falha. -/
def badIdx (n : Nat) (q : Fin n → Bool) : List Nat := ((List.finRange n).filter (fun i => !q i)).map Fin.val

theorem badIdx_eq_nil {n : Nat} {q : Fin n → Bool} : badIdx n q = [] ↔ ∀ i, q i = true := by
  simp [badIdx, List.filter_eq_nil_iff]

theorem DataFrame.forall_toRows {σ : Schema} (df : DataFrame σ) (p : Row σ → Prop) :
    (∀ r ∈ df.toRows, p r) ↔ ∀ i : Fin df.nrows, p (df.row i) := by
  rw [DataFrame.toRows_eq_map]; simp

namespace Rule
variable {σ τ : Schema} {t : DType}

/-- Toda linha satisfaz `e` (nulo conta como falso), para uma regra qualquer. -/
def expr (name : String) (e : Expr σ .bool) : Rule σ where
  name
  Holds df := AllRows df e.holds
  bad df := let ev := e.evalFn df; badIdx df.nrows fun i => ev i == some true
  bad_iff df := by
    unfold AllRows; rw [badIdx_eq_nil, df.forall_toRows]
    simp only [Expr.evalFn_eq]; rfl

/-- O valor, se não for nulo, está em `[lo, hi]`. -/
def inRange [OrdT t] (lo hi : t.Val) : Option t.Val → Bool
  | none => true
  | some x => OrdT.le lo x && OrdT.le x hi

/-- A coluna `nm` não tem nulos. -/
def notNull (nm : String) [h : HasIdx σ nm t] : Rule σ where
  name := s!"not_null({nm})"
  Holds df := AllRows df fun r => (r.getIdx h.idx).isSome
  bad df := let c := df.cols.getIdx h.idx; badIdx df.nrows c.validAt
  bad_iff df := by
    unfold AllRows; rw [badIdx_eq_nil, df.forall_toRows]
    simp only [DataFrame.row, Cols.row_getIdx, Column.get_eq_validAt]
    constructor <;> intro H i <;> have := H i <;> revert this <;> cases (df.cols.getIdx h.idx).validAt i <;> simp

/-- Os valores não nulos de `nm` estão em `[lo, hi]`. -/
def between (nm : String) [h : HasIdx σ nm t] [OrdT t] (lo hi : t.Val) : Rule σ where
  name := s!"between({nm}, {lo}, {hi})"
  Holds df := AllRows df fun r => inRange lo hi (r.getIdx h.idx)
  bad df := let c := df.cols.getIdx h.idx; badIdx df.nrows fun i => inRange lo hi (c.get i)
  bad_iff df := by
    unfold AllRows; rw [badIdx_eq_nil, df.forall_toRows]
    simp only [DataFrame.row, Cols.row_getIdx]

/-- Chave de hash de um valor possivelmente nulo. -/
def encO (o : Option t.Val) : Option (UInt64 ⊕ String) := o.map t.enc

theorem encO_spec (a b : Option t.Val) : (a == b) = (encO a == encO b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact t.enc_spec _ _

local instance : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

/-- Os valores não nulos de `nm` não se repetem. As violações são **todas** as linhas com valor
repetido (como `is_duplicated` do polars), não só da segunda em diante. -/
def unique (nm : String) [h : HasIdx σ nm t] : Rule σ where
  name := s!"unique({nm})"
  Holds df := df.KeyUnique nm
  bad df :=
    let c := df.cols.getIdx h.idx
    let gs := groupMap (fun i => encO (c.get i)) (List.finRange df.nrows)
    badIdx df.nrows fun i => !c.validAt i || (gs.getD (encO (c.get i)) []).length ≤ 1
  bad_iff df := by
    have hlen : ∀ o : Option t.Val, (df.toRows.filter fun r => r.getIdx h.idx == o).length
        = ((List.finRange df.nrows).filter fun i => encO ((df.cols.getIdx h.idx).get i) == encO o).length := by
      intro o
      rw [DataFrame.toRows_eq_map, List.filter_map, List.length_map]
      congr 2; funext i
      simp only [Function.comp, DataFrame.row, Cols.row_getIdx, encO_spec]
    rw [badIdx_eq_nil]
    simp only [getD_groupMap, ← hlen]
    unfold DataFrame.KeyUnique
    constructor
    · intro H k
      cases hf : df.toRows.filter (fun r => r.getIdx h.idx == some k) with
      | nil => simp
      | cons r rest =>
        rw [← hf]
        have hr : r ∈ df.toRows.filter (fun r => r.getIdx h.idx == some k) := by rw [hf]; simp
        obtain ⟨hr, hk⟩ := List.mem_filter.mp hr
        rw [DataFrame.toRows_eq_map] at hr
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        have Hi := H i
        simp only [DataFrame.row, Cols.row_getIdx] at hk
        have hv : (df.cols.getIdx h.idx).validAt i = true := by
          rw [Column.get_eq_validAt] at hk
          cases hv : (df.cols.getIdx h.idx).validAt i
          · rw [hv] at hk; cases hk
          · rfl
        simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at Hi
        rw [hlen] at Hi ⊢
        rw [encO_spec, beq_iff_eq] at hk
        rwa [hk] at Hi
    · intro H i
      rw [Column.get_eq_validAt]
      cases hv : (df.cols.getIdx h.idx).validAt i
      · rfl
      · simpa using H _

/-- Todo valor não nulo de `nm` aparece na coluna `nm'` de `other` (chave estrangeira). -/
def subset (nm : String) [h : HasIdx σ nm t] (other : DataFrame τ) (nm' : String) [h' : HasIdx τ nm' t] : Rule σ where
  name := s!"subset({nm}, {nm'})"
  Holds df := ∀ r ∈ df.toRows, ∀ x, r.getIdx h.idx = some x → ∃ s ∈ other.toRows, (s.getIdx h'.idx == some x) = true
  bad df :=
    let c := df.cols.getIdx h.idx
    let c' := other.cols.getIdx h'.idx
    let set := Std.HashSet.ofList ((List.finRange other.nrows).map fun j => encO (c'.get j))
    badIdx df.nrows fun i => !c.validAt i || set.contains (encO (c.get i))
  bad_iff df := by
    rw [badIdx_eq_nil, df.forall_toRows]
    refine forall_congr' fun i => ?_
    simp only [DataFrame.row, Cols.row_getIdx, Std.HashSet.contains_ofList, Column.get_eq_validAt (df.cols.getIdx h.idx)]
    cases hv : (df.cols.getIdx h.idx).validAt i
    · simp
    · simp only [Bool.not_true, Bool.false_or, ite_true, List.contains_iff_mem, List.mem_map, Option.some.injEq]
      constructor
      · rintro ⟨j, _, hj⟩ x rfl
        refine ⟨other.row j, by rw [DataFrame.toRows_eq_map]; exact List.mem_map_of_mem (List.mem_finRange j), ?_⟩
        simp only [DataFrame.row, Cols.row_getIdx]
        rw [encO_spec, hj]; exact beq_self_eq_true _
      · intro H
        obtain ⟨s, hs, hx⟩ := H _ rfl
        rw [DataFrame.toRows_eq_map] at hs
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
        simp only [DataFrame.row, Cols.row_getIdx] at hx
        rw [encO_spec, beq_iff_eq] at hx
        exact ⟨j, List.mem_finRange j, hx⟩

end Rule

/-! ## Contratos -/

/-- Um contrato é uma lista de regras. -/
abbrev Contract (σ : Schema) := List (Rule σ)

/-- Uma regra violada, com contraexemplos. -/
structure Violation (σ : Schema) where
  rule : String
  /-- Quantas linhas violam. -/
  count : Nat
  /-- As primeiras linhas que violam, com a posição (a partir de 0). -/
  examples : List (Nat × Row σ)

instance {σ : Schema} : ToString (Violation σ) where
  toString v := s!"{v.rule}: {v.count} linha(s) violam" ++
    String.join (v.examples.map fun (i, r) => s!"\n  linha {i}: {", ".intercalate
      ((σ.map Prod.fst).zip r.toStrings |>.map fun (k, x) => s!"{k}={x}")}")

namespace Contract
variable {σ : Schema}

/-- Todas as regras valem. É uma conjunção: `h.1` é a primeira regra, `h.2.1` a segunda, … -/
def Holds : Contract σ → DataFrame σ → Prop
  | [], _ => True
  | r :: rs, df => r.Holds df ∧ Holds rs df

/-- Uma regra do contrato, pela posição na lista. -/
theorem Holds.rule {c : Contract σ} {df : DataFrame σ} (h : c.Holds df) {r : Rule σ} (hr : r ∈ c) : r.Holds df := by
  induction c with
  | nil => cases hr
  | cons r' rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ih h.2 hr

/-- As regras violadas, com até `k` contraexemplos cada. -/
def violations (c : Contract σ) (df : DataFrame σ) (k : Nat := 5) : List (Violation σ) :=
  c.filterMap fun r => match r.bad df with
    | [] => none
    | b :: bs => some { rule := r.name, count := (b :: bs).length, examples :=
        ((b :: bs).take k).filterMap fun i => if h : i < df.nrows then some (i, df.row ⟨i, h⟩) else none }

/-- **O verificador é correto e completo.** -/
theorem violations_eq_nil (c : Contract σ) (df : DataFrame σ) (k : Nat) : c.violations df k = [] ↔ c.Holds df := by
  induction c with
  | nil => simp [violations, Holds]
  | cons r rs ih =>
    have hb := r.bad_iff df
    unfold violations at ih ⊢
    rw [List.filterMap_cons]
    cases h : r.bad df with
    | nil => simp only [Holds, hb.mp h, true_and]; exact ih
    | cons b bs =>
      refine ⟨fun h' => (by simp at h'), fun h' => ?_⟩
      rw [hb.mpr h'.1] at h; cases h

/-- Checa o contrato. Sucesso devolve o mesmo frame com a prova; falha, as violações. -/
def check (c : Contract σ) (df : DataFrame σ) (k : Nat := 5) : Except (List (Violation σ)) (Checked σ c.Holds) :=
  match h : c.violations df k with
  | [] => .ok ⟨df, (c.violations_eq_nil df k).mp h⟩
  | v :: vs => .error (v :: vs)

/-- Como `check`, mas a falha é um erro de `IO` com o relatório. -/
def checkIO (c : Contract σ) (df : DataFrame σ) (k : Nat := 5) : IO (Checked σ c.Holds) :=
  match c.check df k with
  | .ok d => pure d
  | .error vs => throw (IO.userError ("contrato violado\n" ++ "\n".intercalate (vs.map toString)))

/-- `check` aprova exatamente os frames que cumprem o contrato. -/
theorem check_isOk (c : Contract σ) (df : DataFrame σ) (k : Nat) : (c.check df k).isOk = true ↔ c.Holds df := by
  unfold check
  split
  · rename_i h; simp [Except.isOk, Except.toBool, (c.violations_eq_nil df k).mp h]
  · rename_i v vs h
    refine ⟨fun h' => (by cases h'), fun h' => ?_⟩
    rw [(c.violations_eq_nil df k).mpr h'] at h; cases h

end Contract

/-- **Consequência de um contrato**: se a chave da esquerda não tem nulos (`notNull`) e está toda
na direita (`subset`), e a da direita é única (`unique`), o inner join preserva o número de linhas. -/
theorem DataFrame.nrows_join_inner {σ τ τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ)
    (on : String) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] {hd : ρ.Distinct} (hn : (Rule.notNull (σ := σ) on).Holds df)
    (hs : (Rule.subset (σ := σ) on other on).Holds df) (hu : (Rule.unique (σ := τ) on).Holds other) :
    (df.join other on .inner hd).nrows = df.nrows := by
  have hs : ∀ l ∈ df.toRows, ∀ x, l.getIdx hl.idx = some x →
      ∃ s ∈ other.toRows, (s.getIdx hr.idx == some x) = true := hs
  have one : ∀ l ∈ df.toRows, (joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l other.toRows).length = 1 := by
    intro l hm
    have h1 := hn l hm
    unfold joinMatches
    cases hk : l.getIdx hl.idx with
    | none => simp only [hk] at h1; cases h1
    | some x =>
      obtain ⟨s, hs, hx⟩ := hs l hm x hk
      have h2 := hu x
      have h3 := List.length_pos_of_mem (List.mem_filter (p := fun r => r.getIdx hr.idx == some x) |>.mpr ⟨hs, hx⟩)
      have h2 : (other.toRows.filter fun r => r.getIdx hr.idx == some x).length ≤ 1 := h2
      simp only [hk]; omega
  have hlen : (df.joinList other on .inner).length = df.nrows := by
    rw [← length_toRows, joinList]
    unfold joinRows
    generalize df.toRows = ls at one
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.flatMap_cons, List.length_append, ih fun l' h => one l' (List.mem_cons_of_mem _ h)]
      simp only [List.length_map, one l List.mem_cons_self, List.length_cons]; omega
  rw [← length_toRows, toRows_join _ _ _ _ (by rw [hlen]; exact maxRows_of_small df.small), List.length_map, hlen]

end Tabulean
