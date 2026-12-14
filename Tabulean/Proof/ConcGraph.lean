import Tabulean.Proof.ConcMachine

/-! # Grafos de tarefas

A forma das tarefas da biblioteca: cada tarefa tem **uma** posição de memória, a do seu resultado, e monta o
resultado nela. Ela lê a entrada (a closure dada a `Task.spawn`, que ninguém altera) e, depois de esperar outra tarefa,
o resultado dela. `Graph.prog` traduz isto para os passos de `ConcMachine`, e o grafo serve a qualquer escalonador.

A thread principal também entra no grafo. Se ela cria tarefas no meio do trabalho, cada trecho dela é uma tarefa, e
o que a nova tarefa recebe dela é uma espera. O modelo não exige que a tarefa seja criada antes de começar, então ele
permite **mais** ordens que o programa real: o que vale em todas vale nas reais.

* `Graph.not_race`: nenhum estado alcançável tem corrida, para **qualquer** grafo desta forma.
* `Graph.spec`: se as esperas não formam ciclo, toda execução pode ser completada e termina com os mesmos valores (`Yields`).
* `Graph.Yields.stuck`: uma execução só para quando todas terminaram, com esses valores. -/

namespace Tabulean.Conc

/-- Um trecho do trabalho da tarefa `i`, que muda só o resultado dela. -/
inductive Act {N : Type} (I : Type) (V : N → Type) (i : N) : Type
  /-- Calcula com a entrada. -/
  | work (g : I → V i → V i)
  /-- Espera a tarefa `j` e usa o resultado dela (e a entrada). -/
  | use (j : N) (g : I → V j → V i → V i)

/-- As tarefas `N`, com entrada `I` e resultados `V`. -/
structure Graph (N I : Type) (V : N → Type) where
  init : (i : N) → V i
  acts : (i : N) → List (Act I V i)

/-- As posições: a da entrada (`none`) e a do resultado de cada tarefa. -/
def Cell {N : Type} (I : Type) (V : N → Type) : Option N → Type
  | none => I
  | some i => V i

variable {N I : Type} {V : N → Type}

namespace Act

/-- O trecho como conta, sem passos: `x` é a entrada, e `v`, os resultados das tarefas. -/
def app {i : N} (x : I) (v : (j : N) → V j) (a : V i) : Act I V i → V i
  | work g => g x a
  | use j g => g x (v j) a

/-- Os trechos como passos. -/
def prog {i : N} : List (Act I V i) → Prog (Loc := Option N) N (Cell I V)
  | [] => .done
  | work g :: as => .read none fun x => .read (some i) fun a => .write (some i) (g x a) (prog as)
  | use j g :: as => .wait j (.read none fun x => .read (some j) fun b => .read (some i) fun a => .write (some i) (g x b a) (prog as))

end Act

namespace Graph

/-- A tarefa `i` espera a tarefa `j`. -/
def Uses (G : Graph N I V) (i j : N) : Prop := ∃ g, Act.use j g ∈ G.acts i

/-- A tarefa `i` como programa: põe o valor inicial na sua posição e segue. O que havia lá não importa. -/
def prog (G : Graph N I V) (i : N) : Prog (Loc := Option N) N (Cell I V) := .write (some i) (G.init i) (Act.prog (G.acts i))

/-- Estado inicial: entrada `x` e lixo `m` nas outras posições. -/
def start (G : Graph N I V) (x : I) (m : (i : N) → V i) : State (Loc := Option N) N (Cell I V) :=
  { mem := fun | none => x | some i => m i, th := G.prog }

/-- O resultado da tarefa `i`, se os das outras são `v`. -/
def value (G : Graph N I V) (x : I) (v : (j : N) → V j) (i : N) : V i := (G.acts i).foldl (Act.app x v) (G.init i)

/-- `v` são os resultados das tarefas: cada um sai dos outros pela conta da tarefa. -/
def Values (G : Graph N I V) (x : I) (v : (j : N) → V j) : Prop := ∀ i, v i = G.value x v i

/-- `ord` tem todas as tarefas, cada uma depois das que ela espera. É a ordem de uma thread só. -/
structure Order (G : Graph N I V) (ord : List N) : Prop where
  all : ∀ i, i ∈ ord
  nodup : ord.Nodup
  before : ord.Pairwise fun i j => ¬ G.Uses i j
  irrefl : ∀ i, ¬ G.Uses i i

theorem ok_acts {i : N} (as : List (Act I V i)) (K : N → Prop) : Ok (Loc := Option N) (Val := Cell I V) id i K (Act.prog as) := by
  induction as generalizing K with
  | nil => trivial
  | cons a as ih =>
    cases a with
    | work g => exact ⟨fun _ h => (by cases h), fun _ => ⟨fun _ h => .inl (Option.some.inj h).symm, fun _ => ⟨rfl, ih _⟩⟩⟩
    | use j g => exact ⟨fun _ h => (by cases h), fun _ => ⟨fun _ h => .inr (.inl (Option.some.inj h).symm), fun _ => ⟨fun _ h => .inl (Option.some.inj h).symm, fun _ => ⟨rfl, ih _⟩⟩⟩⟩

theorem inv_start (G : Graph N I V) (x : I) (m : (i : N) → V i) : Inv id (G.start x m) :=
  Inv.start fun _ => ⟨rfl, ok_acts _ _⟩

variable [DecidableEq N]

/-- **Sem condição de corrida**, para qualquer grafo de tarefas, entrada e escalonador. -/
theorem not_race (G : Graph N I V) (x : I) (m : (i : N) → V i) {ts : List N} {s : State N (Cell I V)}
    (e : exec (G.start x m) ts = some s) : ¬ Race s := ((G.inv_start x m).exec e).not_race

/-- O que muda quando só a tarefa `i` anda. -/
structure Only (i : N) (s s' : State (Loc := Option N) N (Cell I V)) (a : V i) : Prop where
  th_eq : s'.th i = .done
  mem_eq : s'.mem (some i) = a
  th_ne : ∀ j, j ≠ i → s'.th j = s.th j
  mem_ne : ∀ l, l ≠ some i → s'.mem l = s.mem l

/-- A tarefa `i`, sozinha, faz os trechos `as`, se as que ela espera já terminaram. -/
theorem exec_acts {i : N} (x : I) (v : (j : N) → V j) (as : List (Act I V i)) (s : State N (Cell I V)) (hi : s.th i = Act.prog as)
    (hx : s.mem none = x) (hu : ∀ j g, Act.use j g ∈ as → j ≠ i ∧ s.th j = .done ∧ s.mem (some j) = v j) :
    ∃ n s', exec s (List.replicate n i) = some s' ∧ Only i s s' (as.foldl (Act.app x v) (s.mem (some i))) := by
  induction as generalizing s with
  | nil => exact ⟨0, s, rfl, hi, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    -- depois do 1º trecho
    have next : ∀ (b : V i) (s1 : State N (Cell I V)), s1 = { mem := upd s.mem (some i) b, th := upd s.th i (Act.prog as) } →
        ∃ n s', exec s1 (List.replicate n i) = some s' ∧ Only i s s' (as.foldl (Act.app x v) b) := by
      rintro b _ rfl
      obtain ⟨n, s', e, h⟩ := ih { mem := upd s.mem (some i) b, th := upd s.th i (Act.prog as) } (upd_same ..)
        ((upd_ne s.mem (a := some i) b (by simp)).trans hx) (fun j g hj => by
          obtain ⟨h1, h2, h3⟩ := hu j g (.tail _ hj)
          exact ⟨h1, (upd_ne _ _ h1).trans h2, (upd_ne _ _ (by simpa using h1)).trans h3⟩)
      refine ⟨n, s', e, h.th_eq, ?_, fun j hj => (h.th_ne j hj).trans (upd_ne _ _ hj), fun l hl => (h.mem_ne l hl).trans (upd_ne _ _ hl)⟩
      exact h.mem_eq.trans (congrArg (fun a => as.foldl (Act.app x v) a) (upd_same ..))
    cases a with
    | work g =>
      obtain ⟨n, s', e, h⟩ := next (g x (s.mem (some i))) _ rfl
      refine ⟨n + 3, s', ?_, h⟩
      rw [← e]
      subst hx
      simp [List.replicate_succ, exec, step, hi, Act.prog]
    | use j g =>
      obtain ⟨h1, h2, h3⟩ := hu j g (.head _)
      obtain ⟨n, s', e, h⟩ := next (g x (v j) (s.mem (some i))) _ rfl
      refine ⟨n + 5, s', ?_, h⟩
      subst hx
      rw [← e, ← h3]
      simp [List.replicate_succ, exec, step, hi, Act.prog, h2, Prog.isDone]

/-- Uma thread só, na ordem `ord`, termina tudo, e os resultados são `v`. -/
theorem exec_seq (G : Graph N I V) (x : I) {v : (j : N) → V j} (hv : G.Values x v) (ord : List N) (hn : ord.Nodup)
    (hb : ord.Pairwise fun i j => ¬ G.Uses i j) (hr : ∀ i, ¬ G.Uses i i) (s : State N (Cell I V)) (hx : s.mem none = x)
    (h1 : ∀ i ∈ ord, s.th i = G.prog i) (h2 : ∀ i, i ∉ ord → s.th i = .done ∧ s.mem (some i) = v i) :
    ∃ L f, exec s L = some f ∧ f.Final ∧ f.mem none = x ∧ ∀ i, f.mem (some i) = v i := by
  induction ord generalizing s with
  | nil => exact ⟨[], s, rfl, fun i => (h2 i (by simp)).1, hx, fun i => (h2 i (by simp)).2⟩
  | cons i ord ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hbi, hb⟩ := List.pairwise_cons.mp hb
    -- o 1º passo põe o valor inicial; os outros são `exec_acts`
    obtain ⟨n, s', e, o⟩ := exec_acts x v (G.acts i) { mem := upd s.mem (some i) (G.init i), th := upd s.th i (Act.prog (G.acts i)) }
      (upd_same ..) ((upd_ne s.mem (a := some i) (G.init i) (by simp)).trans hx) (fun j g hj => by
        have hji : j ≠ i := by rintro rfl; exact hr _ ⟨g, hj⟩
        have hjo : j ∉ i :: ord := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hji rfl
          · exact hbi j hm ⟨g, hj⟩
        exact ⟨hji, (upd_ne _ _ hji).trans (h2 j hjo).1, (upd_ne _ _ (by simpa using hji)).trans (h2 j hjo).2⟩)
    have hs : step s i = some { mem := upd s.mem (some i) (G.init i), th := upd s.th i (Act.prog (G.acts i)) } := by
      simp [step, h1 i (.head _), prog]
    obtain ⟨L, f, e', hf⟩ := ih hn hb s' ((o.mem_ne _ (by simp)).trans ((upd_ne s.mem (a := some i) (G.init i) (by simp)).trans hx))
      (fun j hj => by
        have hji : j ≠ i := by rintro rfl; exact hi hj
        exact (o.th_ne j hji).trans ((upd_ne _ _ hji).trans (h1 j (.tail _ hj))))
      (fun j hj => by
        by_cases hji : j = i
        · subst hji
          refine ⟨o.th_eq, o.mem_eq.trans ?_⟩
          exact (congrArg (fun a => (G.acts j).foldl (Act.app x v) a) (upd_same s.mem (some j) (G.init j))).trans (hv j).symm
        · have := h2 j (by simp [hji, hj])
          exact ⟨(o.th_ne j hji).trans ((upd_ne _ _ hji).trans this.1), (o.mem_ne _ (by simpa using hji)).trans ((upd_ne _ _ (by simpa using hji)).trans this.2)⟩)
    refine ⟨i :: (List.replicate n i ++ L), f, ?_, hf⟩
    simp only [exec, hs, Option.bind_some, exec_append, e, e']

/-- **O que se garante de um grafo, para qualquer escalonador.** Há um estado final `f`, com a entrada `x` intacta e o
resultado `v i` na posição de cada tarefa `i`, tal que toda execução, parada em qualquer ponto, está sem corrida e pode
ser completada até `f`. Os passos são sempre os mesmos (`L`), em outra ordem: ninguém trava, ninguém roda para sempre, e
não há outro resultado possível. Vale qualquer que seja o lixo `m` na memória dos resultados. -/
def Yields (G : Graph N I V) (x : I) (v : (j : N) → V j) : Prop :=
  ∀ m, ∃ L f, (exec (G.start x m) L = some f ∧ f.Final ∧ f.mem none = x ∧ ∀ i, f.mem (some i) = v i) ∧
    ∀ ts s, exec (G.start x m) ts = some s → ¬ Race s ∧ ∃ M, exec s M = some f ∧ L.Perm (ts ++ M)

/-- **Toda execução dá os mesmos resultados**, os da conta de cada tarefa, se as esperas não formam ciclo: `ord` põe cada
tarefa depois das que ela espera. -/
theorem spec (G : Graph N I V) {x : I} {v : (j : N) → V j} (hv : G.Values x v) {ord : List N} (ho : G.Order ord) : G.Yields x v := by
  intro m
  obtain ⟨L, f, e, hf, h⟩ := exec_seq G x hv ord ho.nodup ho.before ho.irrefl (G.start x m) rfl (fun _ _ => rfl) (fun i hi => (hi (ho.all i)).elim)
  exact ⟨L, f, ⟨e, hf, h⟩, fun ts s h' => ⟨G.not_race x m h', confluent (G.inv_start x m) e hf h'⟩⟩

omit I V in
theorem exists_nodup (l : List N) : ∃ l' : List N, l'.Nodup ∧ ∀ i ∈ l, i ∈ l' := by
  induction l with
  | nil => exact ⟨[], .nil, fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases ha : a ∈ l'
    · exact ⟨l', h1, fun i hi => (List.mem_cons.mp hi).elim (· ▸ ha) (h2 i)⟩
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨ha, h1⟩, fun i hi => (List.mem_cons.mp hi).elim (· ▸ .head _) (.tail _ <| h2 i ·)⟩

/-- Existe uma ordem de uma thread só se cada tarefa espera apenas tarefas de nível (`rk`) menor; `l` enumera as tarefas. -/
theorem exists_order (G : Graph N I V) (l : List N) (all : ∀ i, i ∈ l) (rk : N → Nat) (h : ∀ i j, G.Uses i j → rk j < rk i) :
    ∃ ord, G.Order ord := by
  let le : N → N → Bool := fun a b => decide (rk a ≤ rk b)
  obtain ⟨l', hn, hl⟩ := exists_nodup l
  refine ⟨l'.mergeSort le, fun i => ?_, ?_, ?_, fun i hi => Nat.lt_irrefl _ (h i i hi)⟩
  · exact (List.mergeSort_perm _ le).mem_iff.mpr (hl i (all i))
  · exact (List.mergeSort_perm _ le).nodup_iff.mpr hn
  · refine (List.pairwise_mergeSort (le := le) (fun a b c => ?_) (fun a b => ?_) _).imp fun {a b} hab hu => ?_
    · simp only [le, decide_eq_true_eq]; omega
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega
    · have := h a b hu
      simp only [le, decide_eq_true_eq] at hab; omega

/-- `spec` com níveis no lugar da ordem. -/
theorem spec_rank (G : Graph N I V) {x : I} {v : (j : N) → V j} (hv : G.Values x v) (l : List N) (all : ∀ i, i ∈ l) (rk : N → Nat)
    (h : ∀ i j, G.Uses i j → rk j < rk i) : G.Yields x v :=
  let ⟨_, ho⟩ := G.exists_order l all rk h
  G.spec hv ho

/-- Uma execução só para (ninguém pode dar um passo) quando todas as tarefas terminaram, com os resultados `v`. -/
theorem Yields.stuck {G : Graph N I V} {x : I} {v : (j : N) → V j} (h : G.Yields x v) {m : (i : N) → V i} {ts : List N}
    {s : State N (Cell I V)} (e : exec (G.start x m) ts = some s) (hs : ∀ t, step s t = none) : s.Final ∧ ∀ i, s.mem (some i) = v i := by
  obtain ⟨L, f, ⟨h1, h2, _, h3⟩, _⟩ := h m
  cases stuck_eq (G.inv_start x m) h1 h2 e hs
  exact ⟨h2, h3⟩

/-- Nenhuma execução dá mais passos do que a de uma thread só: todas param. -/
theorem Yields.bounded {G : Graph N I V} {x : I} {v : (j : N) → V j} (h : G.Yields x v) (m : (i : N) → V i) :
    ∃ k, ∀ ts s, exec (G.start x m) ts = some s → ts.length ≤ k := by
  obtain ⟨L, f, _, h⟩ := h m
  refine ⟨L.length, fun ts s e => ?_⟩
  obtain ⟨M, _, hp⟩ := (h ts s e).2
  have := hp.length_eq
  simp only [List.length_append] at this; omega

end Graph
end Tabulean.Conc
