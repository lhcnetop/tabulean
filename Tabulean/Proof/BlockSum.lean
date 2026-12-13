import Tabulean.Api.AggCore

/-! # Decomposição de `blockSumF` por bloco

`blockSumF` soma cada bloco a partir de `0` e soma os blocos em ordem. Se `ys` são linhas de
um bloco novo (posterior a todas as de `xs`), então

  `blockSumF (xs ++ ys) = blockSumF xs + localSumO ys`   (`ys ≠ []`)

em que `localSumO` é a soma em ordem a partir de `0` (o que o kernel acumula por bloco). -/

namespace Tabulean.BlockSum

abbrev St := Float × Option (Nat × Float)

/-- Um passo de `blockSumF.go`. -/
def step (s : St) (e : Option Float × Nat) : St :=
  let b := e.2 / blockSize
  let (acc, p) := match s.2 with
    | some (b', p) => if b' == b then (s.1, p) else (s.1 + p, 0)
    | none => (s.1, 0)
  (acc, some (b, match e.1 with | some x => p + x | none => p))

def fin (s : St) : Float := match s.2 with | none => s.1 | some (_, p) => s.1 + p

/-- Soma em ordem a partir de `0` (pulando nulos). -/
def addO (p : Float) (e : Option Float × Nat) : Float := match e.1 with | some x => p + x | none => p
def localSumO (l : List (Option Float × Nat)) : Float := l.foldl addO 0

theorem go_eq (l : List (Option Float × Nat)) (acc : Float) (cur : Option (Nat × Float)) :
    blockSumF.go l acc cur = fin (l.foldl step (acc, cur)) := by
  induction l generalizing acc cur with
  | nil => cases cur <;> rfl
  | cons e r ih =>
    obtain ⟨o, i⟩ := e
    rw [List.foldl_cons, ← ih]
    cases cur with
    | none => rfl
    | some c =>
      obtain ⟨b', p⟩ := c
      simp only [blockSumF.go, step]
      split <;> rfl

theorem blockSumF_eq (l : List (Option Float × Nat)) : blockSumF l = fin (l.foldl step (0, none)) :=
  go_eq l 0 none

/-- Dentro de um bloco: o acumulador só soma. -/
theorem foldl_step_same (ys : List (Option Float × Nat)) (b : Nat) (hb : ∀ e ∈ ys, e.2 / blockSize = b)
    (acc p : Float) : ys.foldl step (acc, some (b, p)) = (acc, some (b, ys.foldl addO p)) := by
  induction ys generalizing p with
  | nil => rfl
  | cons e r ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have he := hb e (List.mem_cons_self ..)
    have : step (acc, some (b, p)) e = (acc, some (b, addO p e)) := by
      simp only [step, he, beq_self_eq_true, ite_true, addO]
    rw [this, ih (fun e h => hb e (List.mem_cons_of_mem _ h))]

/-- O bloco corrente depois de `xs` vem de `s` ou de alguma linha de `xs`. -/
theorem cur_foldl (P : Nat → Prop) (xs : List (Option Float × Nat)) (s : St)
    (hs : ∀ b' p, s.2 = some (b', p) → P b') (hx : ∀ e ∈ xs, P (e.2 / blockSize)) :
    ∀ b' p, (xs.foldl step s).2 = some (b', p) → P b' := by
  induction xs generalizing s with
  | nil => exact hs
  | cons e r ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun e h => hx e (List.mem_cons_of_mem _ h))
    intro b' p h
    simp only [step] at h
    have : b' = e.2 / blockSize := by
      split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm)
    subst this; exact hx e (List.mem_cons_self ..)

theorem fin_append_block (S : St) (ys : List (Option Float × Nat)) (b : Nat)
    (hb : ∀ e ∈ ys, e.2 / blockSize = b) (hne : ys ≠ [])
    (hS : ∀ b' p, S.2 = some (b', p) → b' ≠ b) :
    fin (ys.foldl step S) = fin S + localSumO ys := by
  obtain ⟨S1, S2⟩ := S
  cases ys with
  | nil => exact absurd rfl hne
  | cons y r =>
    have hy := hb y (List.mem_cons_self ..)
    have hr : ∀ e ∈ r, e.2 / blockSize = b := fun e h => hb e (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, localSumO, List.foldl_cons]
    cases S2 with
    | none =>
      have : step (S1, none) y = (S1, some (b, addO 0 y)) := by simp [step, hy, addO]
      rw [this, foldl_step_same r b hr]
      rfl
    | some c =>
      obtain ⟨b', p⟩ := c
      have hne' : b' ≠ b := hS b' p rfl
      have : step (S1, some (b', p)) y = (S1 + p, some (b, addO 0 y)) := by
        have : (b' == b) = false := by simpa using hne'
        simp [step, hy, addO, this]
      rw [this, foldl_step_same r b hr]
      rfl

/-- Acrescentar as linhas de um bloco novo soma a soma local do bloco. -/
theorem blockSumF_append (xs ys : List (Option Float × Nat)) (b : Nat)
    (hx : ∀ e ∈ xs, e.2 / blockSize ≠ b) (hb : ∀ e ∈ ys, e.2 / blockSize = b) (hne : ys ≠ []) :
    blockSumF (xs ++ ys) = blockSumF xs + localSumO ys := by
  rw [blockSumF_eq, blockSumF_eq, List.foldl_append]
  exact fin_append_block _ ys b hb hne
    (cur_foldl (· ≠ b) xs (0, none) (by intro _ _ h; cases h) hx)

theorem blockSumF_nil : blockSumF [] = 0 := rfl

end Tabulean.BlockSum
