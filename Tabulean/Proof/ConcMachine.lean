/-! # Tarefas em memória compartilhada, com escalonador arbitrário

No Lean, `Task.spawn f` é, para as provas, o valor `f ()`: não há passos, nem ordem entre eles. Aqui há. Uma
tarefa é um programa de passos pequenos (`Prog`): ler uma posição, escrever numa posição, esperar outra tarefa
terminar. O estado (`State`) é a memória e o que falta a cada tarefa. O escalonador é uma lista qualquer de
tarefas: `exec s ts` dá um passo da tarefa `ts[0]`, depois um de `ts[1]`, e assim por diante.

Neste modelo **existe** condição de corrida (`Race`), e ela muda o resultado: veja `Demo`, no fim. O que se prova é
que uma disciplina a evita (`Ok`): cada posição tem no máximo uma dona, só a dona escreve nela, e as outras tarefas
só a leem depois de esperar a dona terminar. Posição sem dona (as entradas) nunca muda.

* `not_race`: com a disciplina, nenhum estado alcançável tem dois passos prontos na mesma posição, um deles escrita.
* `confluent`: se uma execução termina em `f`, toda outra pode ser completada até o mesmo `f`, com os mesmos passos.

`Proof/ConcGraph.lean` aplica isto às formas paralelas da biblioteca. -/

namespace Tabulean.Conc

/-- Função alterada num ponto. -/
def upd {A : Type} [DecidableEq A] {B : A → Type} (f : (a : A) → B a) (a : A) (b : B a) : (x : A) → B x :=
  fun x => if h : x = a then h ▸ b else f x

section upd
variable {A : Type} [DecidableEq A] {B : A → Type}

@[simp] theorem upd_same (f : (a : A) → B a) (a : A) (b : B a) : upd f a b a = b := by simp [upd]

theorem upd_ne (f : (a : A) → B a) {a x : A} (b : B a) (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

@[simp] theorem upd_upd (f : (a : A) → B a) (a : A) (b b' : B a) : upd (upd f a b) a b' = upd f a b' := by
  funext x
  by_cases h : x = a
  · subst h; rw [upd_same, upd_same]
  · rw [upd_ne _ _ h, upd_ne _ _ h, upd_ne _ _ h]

theorem upd_comm (f : (a : A) → B a) {a a' : A} (b : B a) (b' : B a') (h : a ≠ a') :
    upd (upd f a b) a' b' = upd (upd f a' b') a b := by
  funext x
  by_cases h1 : x = a
  · subst h1; rw [upd_ne _ _ h, upd_same, upd_same]
  · by_cases h2 : x = a'
    · subst h2; rw [upd_same, upd_ne _ _ h1, upd_same]
    · rw [upd_ne _ _ h2, upd_ne _ _ h1, upd_ne _ _ h1, upd_ne _ _ h2]

end upd

/-- O que falta a uma tarefa fazer. Entre dois passos ela só mexe no que é dela (as continuações `k`). -/
inductive Prog {Loc : Type} (Tid : Type) (Val : Loc → Type) : Type
  | done
  | read (l : Loc) (k : Val l → Prog Tid Val)
  | write (l : Loc) (v : Val l) (k : Prog Tid Val)
  | wait (t : Tid) (k : Prog Tid Val)

variable {Loc Tid : Type} {Val : Loc → Type}

namespace Prog

def isDone : Prog Tid Val → Bool
  | done => true
  | _ => false

theorem isDone_iff {p : Prog Tid Val} : p.isDone = true ↔ p = done := by cases p <;> simp [isDone]

/-- O próximo passo lê `l`. -/
def Reads (p : Prog Tid Val) (l : Loc) : Prop := ∃ k, p = read l k

/-- O próximo passo escreve em `l`. -/
def Writes (p : Prog Tid Val) (l : Loc) : Prop := ∃ v k, p = write l v k

end Prog

/-- Memória compartilhada e o que falta a cada tarefa. -/
structure State {Loc : Type} (Tid : Type) (Val : Loc → Type) where
  mem : (l : Loc) → Val l
  th : Tid → Prog Tid Val

/-- Todas as tarefas terminaram. -/
def State.Final (s : State Tid Val) : Prop := ∀ t, s.th t = .done

/-- **Condição de corrida**: duas tarefas diferentes têm, ao mesmo tempo, o próximo passo na mesma posição, e
pelo menos um deles é escrita. (Ler e escrever nunca esperam, então os dois passos podem mesmo acontecer juntos.) -/
def Race (s : State Tid Val) : Prop :=
  ∃ t u l, t ≠ u ∧ (s.th t).Writes l ∧ ((s.th u).Writes l ∨ (s.th u).Reads l)

variable [DecidableEq Loc] [DecidableEq Tid]

/-- Um passo da tarefa `t`; `none` se ela terminou ou está esperando. -/
def step (s : State Tid Val) (t : Tid) : Option (State Tid Val) :=
  match s.th t with
  | .done => none
  | .read l k => some { s with th := upd s.th t (k (s.mem l)) }
  | .write l v k => some { mem := upd s.mem l v, th := upd s.th t k }
  | .wait u k => if (s.th u).isDone then some { s with th := upd s.th t k } else none

/-- A execução em que o escalonador escolhe as tarefas `ts`, nessa ordem. -/
def exec (s : State Tid Val) : List Tid → Option (State Tid Val)
  | [] => some s
  | t :: ts => (step s t).bind (exec · ts)

theorem exec_append (s : State Tid Val) (a b : List Tid) : exec s (a ++ b) = (exec s a).bind (exec · b) := by
  induction a generalizing s with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, exec]
    cases step s t with
    | none => rfl
    | some s' => exact ih s'

/-! ## A disciplina -/

/-- A tarefa `t` respeita as donas: escreve só no que é dela e lê só entradas, o que é dela, ou o que é de uma
tarefa que ela já esperou (`K`). -/
def Ok (own : Loc → Option Tid) (t : Tid) : (Tid → Prop) → Prog Tid Val → Prop
  | _, .done => True
  | K, .read l k => (∀ u, own l = some u → u = t ∨ K u) ∧ ∀ v, Ok own t K (k v)
  | K, .write l _ k => own l = some t ∧ Ok own t K k
  | K, .wait u k => Ok own t (fun x => x = u ∨ K x) k

/-- Toda tarefa respeita as donas, e as que ela já esperou terminaram. -/
def Inv (own : Loc → Option Tid) (s : State Tid Val) : Prop :=
  ∃ K : Tid → Tid → Prop, ∀ t, Ok own t (K t) (s.th t) ∧ ∀ u, K t u → s.th u = .done

omit [DecidableEq Loc] [DecidableEq Tid] in
theorem Inv.start {own : Loc → Option Tid} {s : State Tid Val} (h : ∀ t, Ok own t (fun _ => False) (s.th t)) : Inv own s :=
  ⟨fun _ _ => False, fun t => ⟨h t, fun _ h => h.elim⟩⟩

/-- Um passo mantém a disciplina. -/
theorem Inv.step {own : Loc → Option Tid} {s s' : State Tid Val} {t : Tid} (h : Inv own s) (e : step s t = some s') : Inv own s' := by
  obtain ⟨K, hK⟩ := h
  -- quem já tinha terminado continua terminado, porque `t` ainda não tinha
  have keep : ∀ {p : Prog Tid Val}, s.th t ≠ .done → ∀ u, s.th u = .done → upd s.th t p u = .done := by
    intro p hne u hu
    rw [upd_ne _ _ (by rintro rfl; exact hne hu)]
    exact hu
  have ht := (hK t).1
  unfold Conc.step at e
  split at e
  · cases e
  · rename_i l k hp
    cases e
    refine ⟨K, fun x => ⟨?_, fun u hu => keep (by simp [hp]) u ((hK x).2 u hu)⟩⟩
    by_cases hx : x = t
    · subst hx; rw [hp] at ht; simp only [upd_same]; exact ht.2 _
    · simp only [upd_ne _ _ hx]; exact (hK x).1
  · rename_i l v k hp
    cases e
    refine ⟨K, fun x => ⟨?_, fun u hu => keep (by simp [hp]) u ((hK x).2 u hu)⟩⟩
    by_cases hx : x = t
    · subst hx; rw [hp] at ht; simp only [upd_same]; exact ht.2
    · simp only [upd_ne _ _ hx]; exact (hK x).1
  · rename_i w k hp
    split at e
    · rename_i hw
      cases e
      refine ⟨fun x u => (x = t ∧ u = w) ∨ K x u, fun x => ⟨?_, fun u hu => keep (by simp [hp]) u ?_⟩⟩
      · by_cases hx : x = t
        · subst hx; rw [hp] at ht; simp only [upd_same, true_and]; exact ht
        · simp only [upd_ne _ _ hx, hx, false_and, false_or]; exact (hK x).1
      · rcases hu with ⟨-, rfl⟩ | hu
        · exact Prog.isDone_iff.mp hw
        · exact (hK x).2 u hu
    · cases e

theorem Inv.exec {own : Loc → Option Tid} {ts : List Tid} {s s' : State Tid Val} (h : Inv own s) (e : exec s ts = some s') : Inv own s' := by
  induction ts generalizing s with
  | nil => cases e; exact h
  | cons t ts ih =>
    simp only [Conc.exec] at e
    cases h1 : Conc.step s t with
    | none => rw [h1] at e; cases e
    | some a => rw [h1] at e; exact ih (h.step h1) e

omit [DecidableEq Loc] [DecidableEq Tid] in
/-- Quem respeita as donas não corre. -/
theorem Inv.not_race {own : Loc → Option Tid} {s : State Tid Val} (h : Inv own s) : ¬ Race s := by
  obtain ⟨K, hK⟩ := h
  rintro ⟨t, u, l, hne, ⟨v, k, ht⟩, hu⟩
  have h1 := (hK t).1
  rw [ht] at h1
  have h2 := (hK u).1
  rcases hu with ⟨v', k', hu⟩ | ⟨k', hu⟩ <;> rw [hu] at h2
  · exact hne (Option.some.inj (h1.1.symm.trans h2.1))
  · rcases h2.1 t h1.1 with rfl | hKt
    · exact hne rfl
    · have := (hK u).2 t hKt
      rw [ht] at this; cases this

/-- **Sem condição de corrida**: se todas as tarefas respeitam as donas, nenhum estado alcançável, por nenhum
escalonador, tem uma corrida. -/
theorem not_race {own : Loc → Option Tid} {s s' : State Tid Val} {ts : List Tid} (h : ∀ t, Ok own t (fun _ => False) (s.th t))
    (e : exec s ts = some s') : ¬ Race s' := ((Inv.start h).exec e).not_race

/-! ## A ordem não importa -/

/-- Sem corrida, dois passos prontos de tarefas diferentes podem ser dados em qualquer ordem, e chegam ao mesmo estado. -/
theorem diamond {s a b : State Tid Val} {t u : Tid} (h : ¬ Race s) (hne : t ≠ u) (ha : step s t = some a) (hb : step s u = some b) :
    ∃ c, step a u = some c ∧ step b t = some c := by
  have hne' := Ne.symm hne
  have nr : ∀ t u l, t ≠ u → (s.th t).Writes l → ¬ ((s.th u).Writes l ∨ (s.th u).Reads l) := fun t u l h1 h2 h3 => h ⟨t, u, l, h1, h2, h3⟩
  -- um passo de `x` não faz `y` deixar de ter terminado
  have keep : ∀ {x y : Tid} (p : Prog Tid Val), s.th x ≠ .done → (s.th y).isDone = true → (upd s.th x p y).isDone = true := by
    intro x y p hx hy
    rw [upd_ne _ _ (by rintro rfl; exact hx (Prog.isDone_iff.mp hy))]; exact hy
  cases hpt : s.th t <;> cases hpu : s.th u <;> simp only [step, hpt, hpu, reduceCtorEq, Option.some.injEq] at ha hb
  case read.read l k l' k' =>
    subst ha hb
    exact ⟨{ s with th := upd (upd s.th t (k (s.mem l))) u (k' (s.mem l')) }, by simp [step, upd_ne _ _ hne', hpu],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne]⟩
  case read.write l k l' v' k' =>
    have hl : l ≠ l' := by rintro rfl; exact nr u t l hne' ⟨v', k', hpu⟩ (.inr ⟨k, hpt⟩)
    subst ha hb
    exact ⟨{ mem := upd s.mem l' v', th := upd (upd s.th t (k (s.mem l))) u k' }, by simp [step, upd_ne _ _ hne', hpu],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne, upd_ne _ _ hl]⟩
  case write.read l v k l' k' =>
    have hl : l' ≠ l := by rintro rfl; exact nr t u l' hne ⟨v, k, hpt⟩ (.inr ⟨k', hpu⟩)
    subst ha hb
    exact ⟨{ mem := upd s.mem l v, th := upd (upd s.th t k) u (k' (s.mem l')) }, by simp [step, upd_ne _ _ hne', hpu, upd_ne _ _ hl],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne]⟩
  case write.write l v k l' v' k' =>
    have hl : l ≠ l' := by rintro rfl; exact nr t u l hne ⟨v, k, hpt⟩ (.inl ⟨v', k', hpu⟩)
    subst ha hb
    exact ⟨{ mem := upd (upd s.mem l v) l' v', th := upd (upd s.th t k) u k' }, by simp [step, upd_ne _ _ hne', hpu],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne, upd_comm _ _ _ hl]⟩
  case read.wait l k w k' =>
    split at hb <;> cases hb
    rename_i hw
    subst ha
    exact ⟨{ s with th := upd (upd s.th t (k (s.mem l))) u k' }, by simp [step, upd_ne _ _ hne', hpu, keep (x := t) _ (by simp [hpt]) hw],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne]⟩
  case write.wait l v k w k' =>
    split at hb <;> cases hb
    rename_i hw
    subst ha
    exact ⟨{ mem := upd s.mem l v, th := upd (upd s.th t k) u k' }, by simp [step, upd_ne _ _ hne', hpu, keep (x := t) _ (by simp [hpt]) hw],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne]⟩
  case wait.read w k l' k' =>
    split at ha <;> cases ha
    rename_i hw
    subst hb
    exact ⟨{ s with th := upd (upd s.th t k) u (k' (s.mem l')) }, by simp [step, upd_ne _ _ hne', hpu],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne, keep (x := u) _ (by simp [hpu]) hw]⟩
  case wait.write w k l' v' k' =>
    split at ha <;> cases ha
    rename_i hw
    subst hb
    exact ⟨{ mem := upd s.mem l' v', th := upd (upd s.th t k) u k' }, by simp [step, upd_ne _ _ hne', hpu],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne, keep (x := u) _ (by simp [hpu]) hw]⟩
  case wait.wait w k w' k' =>
    split at ha <;> cases ha
    rename_i hw
    split at hb <;> cases hb
    rename_i hw'
    exact ⟨{ s with th := upd (upd s.th t k) u k' }, by simp [step, upd_ne _ _ hne', hpu, keep (x := t) _ (by simp [hpt]) hw'],
      by simp [step, upd_ne _ _ hne, hpt, upd_comm _ _ _ hne, keep (x := u) _ (by simp [hpu]) hw]⟩

/-- Um passo qualquer pode ser trazido para o começo de uma execução que termina. -/
theorem swap_first {own : Loc → Option Tid} {L : List Tid} {s a f : State Tid Val} {t : Tid} (h : Inv own s)
    (hL : exec s L = some f) (hf : f.Final) (ha : step s t = some a) : ∃ M, exec a M = some f ∧ L.Perm (t :: M) := by
  induction L generalizing s a with
  | nil =>
    cases hL
    simp only [step, hf t] at ha; cases ha
  | cons u L ih =>
    simp only [exec] at hL
    cases hb : step s u with
    | none => rw [hb] at hL; cases hL
    | some b =>
      rw [hb] at hL
      by_cases htu : t = u
      · subst htu
        rw [ha] at hb; cases hb
        exact ⟨L, hL, .refl _⟩
      · obtain ⟨c, h1, h2⟩ := diamond h.not_race htu ha hb
        obtain ⟨M, h3, h4⟩ := ih (h.step hb) hL h2
        exact ⟨u :: M, by simp only [exec, h1]; exact h3, (h4.cons u).trans (.swap t u M)⟩

/-- **Toda ordem de execução chega ao mesmo estado.** Se uma execução `L` termina em `f`, qualquer outra, parada em
qualquer ponto, pode ser completada e chega a `f`. Os passos são os mesmos, em outra ordem: ninguém trava e ninguém
roda para sempre. -/
theorem confluent {own : Loc → Option Tid} {L ts : List Tid} {s s' f : State Tid Val} (h : Inv own s)
    (hL : exec s L = some f) (hf : f.Final) (e : exec s ts = some s') : ∃ M, exec s' M = some f ∧ L.Perm (ts ++ M) := by
  induction ts generalizing s L with
  | nil => cases e; exact ⟨L, hL, .refl _⟩
  | cons t ts ih =>
    simp only [exec] at e
    cases ha : step s t with
    | none => rw [ha] at e; cases e
    | some a =>
      rw [ha] at e
      obtain ⟨M, h1, h2⟩ := swap_first h hL hf ha
      obtain ⟨M', h3, h4⟩ := ih (h.step ha) h1 e
      exact ⟨M', h3, h2.trans (h4.cons t)⟩

/-- Numa execução parada (ninguém pode dar um passo), o estado é o final. -/
theorem stuck_eq {own : Loc → Option Tid} {L ts : List Tid} {s s' f : State Tid Val} (h : Inv own s)
    (hL : exec s L = some f) (hf : f.Final) (e : exec s ts = some s') (hs : ∀ t, step s' t = none) : s' = f := by
  obtain ⟨M, h1, _⟩ := confluent h hL hf e
  cases M with
  | nil => cases h1; rfl
  | cons t M => simp only [exec, hs t] at h1; cases h1

/-! ## O modelo não é vazio: sem a disciplina há corrida, e ela muda o resultado

Duas tarefas somam 1 à mesma posição, cada uma com uma leitura e uma escrita. -/
namespace Demo

def inc : Prog Bool (fun _ : Unit => Nat) := .read () fun x => .write () (x + 1) .done

def start : State Bool (fun _ : Unit => Nat) := { mem := fun _ => 0, th := fun _ => inc }

/-- Uma depois da outra: 2. Intercaladas: 1, e a soma de uma delas se perde. -/
theorem lost_update : (exec start [true, true, false, false]).map (·.mem ()) = some 2 ∧
    (exec start [true, false, true, false]).map (·.mem ()) = some 1 := by decide

theorem has_race : ∃ ts s, exec start ts = some s ∧ Race s :=
  ⟨[true], _, rfl, true, false, (), by decide, ⟨_, _, rfl⟩, .inr ⟨_, rfl⟩⟩

end Demo
end Tabulean.Conc
