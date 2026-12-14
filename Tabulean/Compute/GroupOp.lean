import Tabulean.Compute.Agg

/-! # O que o kernel `groupAgg` acumula em cada grupo

Cada grupo guarda um par de palavras de 64 bits (`Op.St`), as palavras 3 e 4 do layout de
`GroupAgg.lean`. `Op` diz como um valor entra no par (`add`) e como se fundem os pares de dois
blocos (`mrg`). O valor entra já codificado em `UInt64`.

`Op.blocks` é a especificação: cada bloco de `blockSize` linhas acumula a partir do par zero, e os
pares dos blocos são fundidos em ordem. Para `Float` a ordem importa (arredondamento); para as
operações associativas o resultado é o da lista toda em sequência (`blocks_eq_run`). -/

namespace Tabulean.GAgg

/-- Operação de um passe do kernel. -/
inductive Op where
  /-- Só conta os não nulos. -/
  | count
  /-- Soma `Float` (bits) e não nulos. -/
  | sumF
  /-- Soma modular de 64 bits e não nulos. -/
  | sumI
  /-- Maior palavra sem sinal e não nulos. -/
  | maxU
  /-- Menor palavra sem sinal, guardada com os bits invertidos (é o máximo dos invertidos, e o par
  zero continua sendo o de quem não tem valores), e não nulos. -/
  | minU
  /-- Menor `Float` que não é `NaN` (o primeiro, entre iguais) e o estado do 1º valor. -/
  | minF
  /-- Maior `Float` que não é `NaN`, idem. -/
  | maxF
  deriving DecidableEq

/-- Os bits são de um `NaN`? (`Float.isNaN` é uma chamada de função no C gerado.) -/
@[inline] def nanW (x : UInt64) : Bool := x &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000

/-- `b` é estritamente melhor que `a`: maior se `mx`, senão menor. Falso se um deles é `NaN`. -/
@[inline] def betterF (mx : Bool) (a b : UInt64) : Bool :=
  if mx then Float.ofBits a < Float.ofBits b else Float.ofBits b < Float.ofBits a

/-- O melhor entre `a` (anterior) e `b`: fica `a` em caso de empate, e um `NaN` só se os dois forem. -/
@[inline] def pickF (mx : Bool) (a b : UInt64) : UInt64 :=
  if betterF mx a b then b else if nanW a && !nanW b then b else a

namespace Op

/-- Par acumulado de um grupo. O par de um grupo sem valores é zero.

Em `minF`/`maxF` a 2ª palavra não conta: é 0 sem valores, 1 se o 1º valor não é `NaN` e 2 se é. A
definição de `min`/`max` compara com `<` de IEEE, então um `NaN` no começo do grupo fica até o fim e
os outros são ignorados. Um bloco não sabe se começa o grupo: guarda o melhor valor e esse estado. -/
abbrev St := UInt64 × UInt64

/-- 1ª palavra do par `(s, c)` depois do valor `x`. -/
@[inline] def addS (op : Op) (s c x : UInt64) : UInt64 := match op with
  | .count => s
  | .sumF => (Float.ofBits s + Float.ofBits x).toBits
  | .sumI => s + x
  | .maxU => if s < x then x else s
  | .minU => if s < ~~~x then ~~~x else s
  | .minF => if c == 0 then (if nanW x then 0x7FF8000000000000 else x) else pickF false s x
  | .maxF => if c == 0 then (if nanW x then 0x7FF8000000000000 else x) else pickF true s x

/-- 2ª palavra do par `(s, c)` depois do valor `x`. -/
@[inline] def addC (op : Op) (_s c x : UInt64) : UInt64 := match op with
  | .count | .sumF | .sumI | .maxU | .minU => c + 1
  | .minF | .maxF => if c == 0 then (if nanW x then 2 else 1) else c

/-- 1ª palavra da fusão de `(s, c)` com o par `(s', c')` de um bloco posterior. -/
@[inline] def mrgS (op : Op) (s c s' c' : UInt64) : UInt64 := match op with
  | .count => s
  | .sumF => (Float.ofBits s + Float.ofBits s').toBits
  | .sumI => s + s'
  | .maxU | .minU => if s < s' then s' else s
  | .minF => if c' == 0 then s else if c == 0 then s' else pickF false s s'
  | .maxF => if c' == 0 then s else if c == 0 then s' else pickF true s s'

/-- 2ª palavra da fusão. -/
@[inline] def mrgC (op : Op) (_s c _s' c' : UInt64) : UInt64 := match op with
  | .count | .sumF | .sumI | .maxU | .minU => c + c'
  | .minF | .maxF => if c == 0 then c' else c

/-- A 2ª palavra conta os não nulos? -/
def counts : Op → Bool
  | .minF | .maxF => false
  | _ => true

def add (op : Op) (p : St) (x : UInt64) : St := (op.addS p.1 p.2 x, op.addC p.1 p.2 x)
def mrg (op : Op) (p q : St) : St := (op.mrgS p.1 p.2 q.1 q.2, op.mrgC p.1 p.2 q.1 q.2)

/-- Um valor ou nulo (nulos não mudam o par). -/
def addO (op : Op) (p : St) (e : Option UInt64 × Nat) : St := match e.1 with | some x => op.add p x | none => p

/-- Todos os valores em sequência, a partir do par zero. -/
def run (op : Op) (l : List (Option UInt64 × Nat)) : St := l.foldl op.addO (0, 0)

/-- Um passo por blocos: o par dos blocos fechados e o bloco aberto. -/
def step (op : Op) (s : St × Option (Nat × St)) (e : Option UInt64 × Nat) : St × Option (Nat × St) :=
  let b := e.2 / blockSize
  match s.2 with
  | some (b', p) => if b' == b then (s.1, some (b, op.addO p e)) else (op.mrg s.1 p, some (b, op.addO (0, 0) e))
  | none => (s.1, some (b, op.addO (0, 0) e))

/-- Fecha o último bloco. -/
def fin (op : Op) (s : St × Option (Nat × St)) : St := match s.2 with | none => s.1 | some (_, p) => op.mrg s.1 p

/-- **Especificação**: valores com a linha de origem, acumulados por bloco, blocos fundidos em ordem. -/
def blocks (op : Op) (l : List (Option UInt64 × Nat)) : St := op.fin (l.foldl op.step ((0, 0), none))

/-- Codificações que `add` não distingue dão o mesmo par. -/
theorem blocks_congr (op : Op) {α : Type} (l : List α) (f g : α → Option UInt64) (pos : α → Nat)
    (h : ∀ a p i, op.addO p (f a, i) = op.addO p (g a, i)) :
    op.blocks (l.map fun a => (f a, pos a)) = op.blocks (l.map fun a => (g a, pos a)) := by
  have : ∀ (s : St × Option (Nat × St)) a, op.step s (f a, pos a) = op.step s (g a, pos a) := by
    intro s a; simp only [step, h]
  unfold blocks
  rw [List.foldl_map, List.foldl_map]
  simp only [this]

/-! ## Dois blocos e muitos blocos -/

/-- Dentro de um bloco, só o par aberto muda. -/
theorem foldl_step_same (op : Op) (ys : List (Option UInt64 × Nat)) (b : Nat) (hb : ∀ e ∈ ys, e.2 / blockSize = b)
    (acc p : St) : ys.foldl op.step (acc, some (b, p)) = (acc, some (b, ys.foldl op.addO p)) := by
  induction ys generalizing p with
  | nil => rfl
  | cons e r ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have he := hb e (List.mem_cons_self ..)
    have : op.step (acc, some (b, p)) e = (acc, some (b, op.addO p e)) := by
      simp only [step, he, beq_self_eq_true, ite_true]
    rw [this, ih (fun e h => hb e (List.mem_cons_of_mem _ h))]

/-- O bloco aberto depois de `xs` vem de `s` ou de alguma linha de `xs`. -/
theorem cur_foldl (op : Op) (P : Nat → Prop) (xs : List (Option UInt64 × Nat)) (s : St × Option (Nat × St))
    (hs : ∀ b' p, s.2 = some (b', p) → P b') (hx : ∀ e ∈ xs, P (e.2 / blockSize)) :
    ∀ b' p, (xs.foldl op.step s).2 = some (b', p) → P b' := by
  induction xs generalizing s with
  | nil => exact hs
  | cons e r ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun e h => hx e (List.mem_cons_of_mem _ h))
    intro b' p h
    have : b' = e.2 / blockSize := by
      simp only [step] at h
      split at h
      · split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    subst this; exact hx e (List.mem_cons_self ..)

/-- Acrescentar as linhas de um bloco novo funde o par do bloco. -/
theorem blocks_append (op : Op) (xs ys : List (Option UInt64 × Nat)) (b : Nat)
    (hx : ∀ e ∈ xs, e.2 / blockSize ≠ b) (hb : ∀ e ∈ ys, e.2 / blockSize = b) (hne : ys ≠ []) :
    op.blocks (xs ++ ys) = op.mrg (op.blocks xs) (op.run ys) := by
  unfold blocks
  rw [List.foldl_append]
  have hS := cur_foldl op (· ≠ b) xs ((0, 0), none) (by intro _ _ h; cases h) hx
  generalize xs.foldl op.step ((0, 0), none) = S at hS
  obtain ⟨S1, S2⟩ := S
  cases ys with
  | nil => exact absurd rfl hne
  | cons y r =>
    have hy := hb y (List.mem_cons_self ..)
    have hr : ∀ e ∈ r, e.2 / blockSize = b := fun e h => hb e (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, run, List.foldl_cons]
    cases S2 with
    | none =>
      rw [show op.step (S1, none) y = (S1, some (b, op.addO (0, 0) y)) by simp [step, hy], foldl_step_same op r b hr]
      rfl
    | some c =>
      obtain ⟨b', p⟩ := c
      have hne' : (b' == b) = false := by simpa using hS b' p rfl
      rw [show op.step (S1, some (b', p)) y = (op.mrg S1 p, some (b, op.addO (0, 0) y)) by simp [step, hy, hne'],
        foldl_step_same op r b hr]
      rfl

/-- **Operações associativas**: se acumular um valor depois de fundir é o mesmo que fundir depois de
acumular, a divisão em blocos não muda o resultado. -/
theorem blocks_eq_run (op : Op) (h0 : ∀ p, op.mrg p (0, 0) = p)
    (ha : ∀ p q x, op.mrg p (op.add q x) = op.add (op.mrg p q) x) (l : List (Option UInt64 × Nat)) :
    op.blocks l = op.run l := by
  have hO : ∀ p q e, op.mrg p (op.addO q e) = op.addO (op.mrg p q) e := by
    intro p q e; unfold addO; cases e.1 with | none => rfl | some x => exact ha p q x
  have hs : ∀ s e, op.fin (op.step s e) = op.addO (op.fin s) e := by
    intro ⟨a, c⟩ e
    cases c with
    | none => simp [step, fin, hO, h0]
    | some c => obtain ⟨b, p⟩ := c; simp only [step]; split <;> simp [fin, hO, h0]
  have : ∀ (l : List (Option UInt64 × Nat)) s, op.fin (l.foldl op.step s) = l.foldl op.addO (op.fin s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons e l ih => intro s; rw [List.foldl_cons, List.foldl_cons, ih, hs]
  exact this l _

/-- A 2ª palavra conta os não nulos. -/
theorem blocks_snd (op : Op) (hop : op.counts = true) (l : List (Option UInt64 × Nat)) :
    (op.blocks l).2 = UInt64.ofNat (l.filter fun e => e.1.isSome).length := by
  have hc : ∀ p x, (op.add p x).2 = p.2 + 1 := by intro p x; cases op <;> first | rfl | cases hop
  have hm : ∀ p q, (op.mrg p q).2 = p.2 + q.2 := by intro p q; cases op <;> first | rfl | cases hop
  have hO : ∀ p e, (op.addO p e).2 = p.2 + UInt64.ofNat (if e.1.isSome then 1 else 0) := by
    intro p e; unfold addO; cases e.1 <;> simp [hc]
  have hs : ∀ s e, (op.fin (op.step s e)).2 = (op.fin s).2 + UInt64.ofNat (if e.1.isSome then 1 else 0) := by
    intro ⟨a, c⟩ e
    cases c with
    | none => simp [step, fin, hO, hm]
    | some c => obtain ⟨b, p⟩ := c; simp only [step]; split <;> simp [fin, hO, hm, UInt64.add_assoc]
  have : ∀ (l : List (Option UInt64 × Nat)) s, (op.fin (l.foldl op.step s)).2 =
      (op.fin s).2 + UInt64.ofNat (l.filter fun e => e.1.isSome).length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons e l ih =>
      intro s
      rw [List.foldl_cons, ih, hs, UInt64.add_assoc, ← UInt64.ofNat_add, List.filter_cons]
      congr 2
      split <;> simp <;> omega
  have := this l ((0, 0), none)
  rwa [show (op.fin ((0, 0), none)).2 = 0 from rfl, UInt64.zero_add] at this

end Op
end Tabulean.GAgg
