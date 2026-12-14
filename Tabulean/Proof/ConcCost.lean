/-! # Tempo de um grafo de tarefas com `p` processadores

Cada tarefa `i` custa `c i` unidades de tempo, e só começa quando as que ela espera (`uses i j`) terminaram. A cada
unidade de tempo, o escalonador escolhe até `p` tarefas prontas, e cada uma anda uma unidade. Ele é **guloso** se nunca
deixa processador parado tendo tarefa pronta. Trocar de tarefa no meio é permitido, então os limites valem também para
quem nunca troca.

Com `W` o trabalho total e `S` o maior caminho de esperas, o tempo `t` satisfaz:

* `work_le`: `W ≤ p * t`, para qualquer escalonador;
* `chain_le`: `S ≤ t`, para qualquer escalonador;
* `greedy_le`: `p * t ≤ W + (p - 1) * S`, para o guloso. Logo `t ≤ W / p + S` (`greedy_le_div`);
* `free_le`: `t ≤ S`, se a cada instante todas as prontas andam (há processador livre para todas).

`exists_greedy` mostra que o guloso existe e termina. Custos constantes e processadores iguais são suposições: aqui não
entram cache, largura de banda da memória, nem o custo do próprio escalonador. `docs/concorrencia.md` compara com medições. -/

set_option linter.deprecated false

namespace Tabulean.Conc.Cost

variable {N : Type}

/-- Soma de `r` na lista `l`. -/
def wt (r : N → Nat) (l : List N) : Nat := (l.map r).sum

@[simp] theorem wt_nil (r : N → Nat) : wt r [] = 0 := rfl
@[simp] theorem wt_cons (r : N → Nat) (i : N) (l : List N) : wt r (i :: l) = r i + wt r l := by simp [wt]

theorem wt_mono {r r' : N → Nat} (h : ∀ i, r' i ≤ r i) (l : List N) : wt r' l ≤ wt r l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => have := h i; simp only [wt_cons]; omega

theorem wt_zero {r : N → Nat} (h : ∀ i, r i = 0) (l : List N) : wt r l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [h i, ih]

/-- A tarefa `i` está pronta: falta trabalho, e as que ela espera terminaram. `r` é quanto falta a cada uma. -/
def Ready (uses : N → N → Prop) (r : N → Nat) (i : N) : Prop := 0 < r i ∧ ∀ j, uses i j → r j = 0

/-- Uma unidade de tempo: andam as tarefas `A`, todas prontas, no máximo `p`. `ns` enumera as tarefas. -/
structure Tick (uses : N → N → Prop) (ns : List N) (p : Nat) (A : N → Bool) (r r' : N → Nat) : Prop where
  ready : ∀ i, A i = true → Ready uses r i
  procs : ns.countP A ≤ p
  next : ∀ i, r' i = if A i then r i - 1 else r i

/-- Escalonador guloso: usa os `p` processadores ou todas as tarefas prontas, até tudo terminar. -/
structure Greedy (uses : N → N → Prop) (ns : List N) (p : Nat) (A : N → Bool) (r r' : N → Nat) : Prop extends Tick uses ns p A r r' where
  busy : ∃ i, 0 < r i
  greedy : ns.countP A = p ∨ ∀ i, Ready uses r i → A i = true

/-- `t` unidades de tempo, cada uma com a propriedade `P`. -/
inductive Ticks (P : (N → Bool) → (N → Nat) → (N → Nat) → Prop) : Nat → (N → Nat) → (N → Nat) → Prop
  | zero (r) : Ticks P 0 r r
  | succ {t A r r' r''} (h : P A r r') (hs : Ticks P t r' r'') : Ticks P (t + 1) r r''

theorem Ticks.mono {P Q : (N → Bool) → (N → Nat) → (N → Nat) → Prop} (h : ∀ A r r', P A r r' → Q A r r') {t r r'} (hs : Ticks P t r r') :
    Ticks Q t r r' := by
  induction hs with
  | zero r => exact .zero r
  | succ h1 _ ih => exact .succ (h _ _ _ h1) ih

/-- Caminho de esperas: cada tarefa espera a seguinte. -/
def Path (uses : N → N → Prop) : List N → Prop
  | [] => True
  | [_] => True
  | i :: j :: l => uses i j ∧ Path uses (j :: l)

theorem Path.tail {uses : N → N → Prop} {i : N} {l : List N} (h : Path uses (i :: l)) : Path uses l := by
  cases l with
  | nil => trivial
  | cons j l => exact h.2

variable {uses : N → N → Prop} {ns : List N} {p : Nat} {A : N → Bool} {r r' c : N → Nat}

theorem Tick.le (h : Tick uses ns p A r r') (i : N) : r' i ≤ r i := by rw [h.next i]; split <;> omega

/-- O trabalho feito numa unidade de tempo é o número de tarefas que andam. -/
theorem Tick.wt_add (h : Tick uses ns p A r r') : wt r' ns + ns.countP A = wt r ns := by
  have key : ∀ l : List N, wt r' l + l.countP A = wt r l := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [wt_cons, List.countP_cons, h.next i]
      split
      · rename_i ha; have := (h.ready i ha).1; omega
      · omega
  exact key ns

/-- **O trabalho limita o tempo**: `p` processadores fazem no máximo `p` unidades por vez. -/
theorem work_le {t : Nat} (h : Ticks (Tick uses ns p) t c r) (hr : ∀ i, r i = 0) : wt c ns ≤ p * t := by
  induction h with
  | zero r => rw [wt_zero hr]; exact Nat.zero_le _
  | succ h _ ih => have := h.wt_add; have := h.procs; have := ih hr; rw [Nat.mul_succ]; omega

/-- Quem já andou tinha as suas esperas terminadas. -/
def Started (uses : N → N → Prop) (c r : N → Nat) : Prop := ∀ i j, uses i j → r i < c i → r j = 0

theorem Started.tick (h : Started uses c r) (ht : Tick uses ns p A r r') : Started uses c r' := by
  intro i j hu hi
  have hj := ht.le j
  by_cases ha : A i = true
  · have := (ht.ready i ha).2 j hu; omega
  · rw [ht.next i, if_neg ha] at hi
    have := h i j hu hi; omega

/-- Num caminho, só uma tarefa anda por vez. -/
theorem Started.wt_path (hc : ∀ i, 0 < c i) (h : Started uses c r) (ht : Tick uses ns p A r r') {l : List N} (hl : Path uses l) :
    wt r l ≤ wt r' l + 1 := by
  -- depois de uma tarefa com as esperas terminadas, o resto do caminho terminou
  have zero : ∀ (l : List N) i, Path uses (i :: l) → r i < c i → wt r l = 0 := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons j l ih =>
      intro i hp hi
      have h0 := h i j hp.1 hi
      rw [wt_cons, h0, ih j hp.2 (by have := hc j; omega)]
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have hn := ht.next i
    by_cases ha : A i = true
    · rw [if_pos ha] at hn
      have : wt r l = 0 := by
        cases l with
        | nil => rfl
        | cons j l =>
          have h0 := (ht.ready i ha).2 j hl.1
          rw [wt_cons, h0, zero l j hl.2 (by have := hc j; omega)]
      simp only [wt_cons]; omega
    · rw [if_neg ha] at hn
      have := ih hl.tail
      simp only [wt_cons]; omega

/-- **O maior caminho limita o tempo**, com quantos processadores houver. -/
theorem chain_le {t : Nat} (hc : ∀ i, 0 < c i) (h : Ticks (Tick uses ns p) t c r) (hr : ∀ i, r i = 0) {l : List N} (hl : Path uses l) :
    wt c l ≤ t := by
  have key : ∀ {t r0 r}, Ticks (Tick uses ns p) t r0 r → Started uses c r0 → (∀ i, r i = 0) → wt r0 l ≤ t := by
    intro t r0 r h
    induction h with
    | zero r => intro _ hr; rw [wt_zero hr]; exact Nat.zero_le _
    | succ h _ ih => intro hs hr; have := ih (hs.tick h) hr; have := hs.wt_path hc h hl; omega
  exact key h (fun _ _ _ h => absurd h (Nat.lt_irrefl _)) hr

/-- Se todas as prontas andam, o maior caminho que falta diminui. -/
theorem starved {S : Nat} (ht : Tick uses ns p A r r') (hall : ∀ i, Ready uses r i → A i = true) (hb : ∃ i, 0 < r i)
    (hS : ∀ l, Path uses l → wt r l ≤ S) : ∀ l, Path uses l → wt r' l + 1 ≤ S := by
  -- um caminho com trabalho por fazer pode ser trocado por outro maior
  have key : ∀ (l : List N) i, Path uses (i :: l) → 0 < wt r (i :: l) → ∃ l2, Path uses (i :: l2) ∧ wt r' (i :: l) + 1 ≤ wt r (i :: l2) := by
    intro l
    induction l with
    | nil =>
      intro i _ h0
      simp only [wt_cons, wt_nil] at h0
      by_cases hi : Ready uses r i
      · refine ⟨[], trivial, ?_⟩
        have := ht.next i
        rw [if_pos (hall i hi)] at this
        simp only [wt_cons, wt_nil]; omega
      · have ⟨j, hj, hr⟩ : ∃ j, uses i j ∧ r j ≠ 0 := by
          apply Classical.byContradiction
          intro hn
          exact hi ⟨by omega, fun j hj => Classical.byContradiction fun h => hn ⟨j, hj, h⟩⟩
        refine ⟨[j], ⟨hj, trivial⟩, ?_⟩
        have := ht.le i
        simp only [wt_cons, wt_nil]; omega
    | cons j l ih =>
      intro i hp h0
      have hi := ht.le i
      by_cases hz : 0 < wt r (j :: l)
      · obtain ⟨l2, h1, h2⟩ := ih j hp.2 hz
        exact ⟨j :: l2, ⟨hp.1, h1⟩, by rw [wt_cons, wt_cons r]; omega⟩
      · have hz' := wt_mono ht.le (j :: l)
        rw [wt_cons] at h0
        by_cases hr : Ready uses r i
        · refine ⟨[], trivial, ?_⟩
          have := ht.next i
          rw [if_pos (hall i hr)] at this
          rw [wt_cons, wt_cons r, wt_nil]; omega
        · have ⟨k, hk, hr⟩ : ∃ j, uses i j ∧ r j ≠ 0 := by
            apply Classical.byContradiction
            intro hn
            exact hr ⟨by omega, fun j hj => Classical.byContradiction fun h => hn ⟨j, hj, h⟩⟩
          refine ⟨[k], ⟨hk, trivial⟩, ?_⟩
          rw [wt_cons, wt_cons r, wt_cons r, wt_nil]; omega
  obtain ⟨i, hi⟩ := hb
  have h1 := hS [i] trivial
  simp only [wt_cons, wt_nil] at h1
  intro l hl
  cases l with
  | nil => simp only [wt_nil]; omega
  | cons a l =>
    by_cases h0 : 0 < wt r (a :: l)
    · obtain ⟨l2, h2, h3⟩ := key l a hl h0
      exact Nat.le_trans h3 (hS _ h2)
    · have := wt_mono ht.le (a :: l); omega

/-- Se todas as prontas andam e falta trabalho, alguém anda. (Sem isso, o maior caminho que falta diminuiria para sempre.) -/
theorem starved_pos {S : Nat} (ht : Tick uses ns p A r r') (hall : ∀ i, Ready uses r i → A i = true) (hb : ∃ i, 0 < r i)
    (all : ∀ i, i ∈ ns) (hS : ∀ l, Path uses l → wt r l ≤ S) : 0 < ns.countP A := by
  apply Nat.pos_of_ne_zero
  intro h0
  have e : r' = r := funext fun i => by
    rw [ht.next i, if_neg (List.countP_eq_zero.mp h0 i (all i))]
  subst e
  induction S with
  | zero => exact absurd (starved ht hall hb hS [] trivial) (by simp)
  | succ S ih => exact ih fun l hl => Nat.le_of_succ_le_succ (starved ht hall hb hS l hl)

/-- **Limite do escalonador guloso** (Graham e Brent): `p * t ≤ W + (p - 1) * S`. A cada instante, ou os `p` processadores
trabalham, ou o maior caminho que falta diminui. -/
theorem greedy_le {t S : Nat} (h : Ticks (Greedy uses ns p) t c r) (hp : 0 < p) (all : ∀ i, i ∈ ns)
    (hS : ∀ l, Path uses l → wt c l ≤ S) : p * t ≤ wt c ns + (p - 1) * S := by
  induction h generalizing S with
  | zero r => exact Nat.zero_le _
  | succ h _ ih =>
    have hw := h.toTick.wt_add
    rcases h.greedy with hg | hg
    · have := ih (S := S) fun l hl => Nat.le_trans (wt_mono h.toTick.le l) (hS l hl)
      rw [Nat.mul_succ]; omega
    · have hst := starved h.toTick hg h.busy hS
      have hpos := starved_pos h.toTick hg h.busy all hS
      obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by have := hst [] trivial; omega⟩
      have := ih (S := S) fun l hl => Nat.le_of_succ_le_succ (hst l hl)
      rw [Nat.mul_succ, Nat.mul_succ]; omega

/-- A forma conhecida do limite: `t ≤ W / p + S`. -/
theorem greedy_le_div {t S : Nat} (h : Ticks (Greedy uses ns p) t c r) (hp : 0 < p) (all : ∀ i, i ∈ ns)
    (hS : ∀ l, Path uses l → wt c l ≤ S) : t ≤ wt c ns / p + S := by
  have h1 := greedy_le h hp all hS
  have h2 : (p - 1) * S ≤ p * S := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have h3 : t - S ≤ wt c ns / p := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm, Nat.mul_sub]; omega
  omega

/-- **Com processador livre para todas as prontas**, o tempo é no máximo o maior caminho. -/
theorem free_le {t S : Nat} (h : Ticks (fun A r r' => Greedy uses ns p A r r' ∧ ∀ i, Ready uses r i → A i = true) t c r)
    (hS : ∀ l, Path uses l → wt c l ≤ S) : t ≤ S := by
  induction h generalizing S with
  | zero r => exact Nat.zero_le _
  | succ h _ ih =>
    have hst := starved h.1.toTick h.2 h.1.busy hS
    have := ih (S := S - 1) fun l hl => by have := hst l hl; omega
    have := hst [] trivial
    simp only [wt_nil] at this; omega

/-- Se nunca há mais de `p` tarefas prontas, o guloso com `p` processadores faz andar todas as prontas. -/
theorem greedy_free {t : Nat} (h : Ticks (Greedy uses ns p) t c r) (hn : ns.Nodup)
    (hw : ∀ r, Started uses c r → ∀ l : List N, l.Nodup → (∀ i ∈ l, Ready uses r i) → l.length ≤ p) :
    Ticks (fun A r r' => Greedy uses ns p A r r' ∧ ∀ i, Ready uses r i → A i = true) t c r := by
  have key : ∀ {t r0 r}, Ticks (Greedy uses ns p) t r0 r → Started uses c r0 →
      Ticks (fun A r r' => Greedy uses ns p A r r' ∧ ∀ i, Ready uses r i → A i = true) t r0 r := by
    intro t r0 r h
    induction h with
    | zero r => intro _; exact .zero r
    | @succ _ A r _ _ h _ ih =>
      intro hs
      refine .succ ⟨h, ?_⟩ (ih (hs.tick h.toTick))
      rcases h.greedy with hg | hg
      · -- as `p` que andam são prontas; com mais uma haveria `p + 1`
        intro i hi
        apply Classical.byContradiction
        intro ha
        have := hw r hs (i :: ns.filter A) (List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).2, hn.filter _⟩) (fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi
          · exact h.ready j (List.mem_filter.mp hj).2)
        rw [List.length_cons, ← List.countP_eq_length_filter, hg] at this
        omega
      · exact hg
  exact key h fun _ _ _ h => absurd h (Nat.lt_irrefl _)

/-- Sem ciclo de esperas, o escalonador guloso existe e termina: os limites acima não falam de um caso vazio. -/
theorem exists_greedy (hp : 0 < p) (hn : ns.Nodup) (all : ∀ i, i ∈ ns) (rk : N → Nat) (hrk : ∀ i j, uses i j → rk j < rk i) (c : N → Nat) :
    ∃ t r, Ticks (Greedy uses ns p) t c r ∧ ∀ i, r i = 0 := by
  classical
  induction h : wt c ns using Nat.strongRecOn generalizing c with
  | ind w ih =>
    by_cases hb : ∃ i, 0 < c i
    · -- as `p` primeiras prontas
      let B := (ns.filter fun i => decide (Ready uses c i)).take p
      let A : N → Bool := fun i => decide (i ∈ B)
      let r' : N → Nat := fun i => if A i then c i - 1 else c i
      have hBn : B.Nodup := (hn.filter _).sublist (List.take_sublist ..)
      have hB : ∀ i ∈ B, Ready uses c i := fun i hi => by
        have := List.mem_filter.mp (List.mem_of_mem_take hi); simpa using this.2
      have hcount : ns.countP A = B.length := by
        rw [List.countP_eq_length_filter]
        refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hn.filter _) hBn).mpr fun i => ?_)
        simp [A, List.mem_filter, all i]
      have ht : Tick uses ns p A c r' := ⟨fun i hi => hB i (of_decide_eq_true hi), by rw [hcount]; exact List.length_take_le .., fun _ => rfl⟩
      have hg : Greedy uses ns p A c r' := by
        refine ⟨ht, hb, ?_⟩
        by_cases hl : (ns.filter fun i => decide (Ready uses c i)).length ≤ p
        · refine .inr fun i hi => decide_eq_true ?_
          rw [show B = _ from List.take_of_length_le hl]
          exact List.mem_filter.mpr ⟨all i, decide_eq_true hi⟩
        · refine .inl ?_
          rw [hcount, List.length_take]; omega
      -- alguém anda: a tarefa por fazer de menor nível está pronta
      have hpos : 0 < ns.countP A := by
        have ⟨i, hi⟩ : ∃ i, Ready uses c i := by
          obtain ⟨i, hi⟩ := hb
          induction hk : rk i using Nat.strongRecOn generalizing i with
          | ind k ihk =>
            by_cases hr : Ready uses c i
            · exact ⟨i, hr⟩
            · have ⟨j, hj, h0⟩ : ∃ j, uses i j ∧ c j ≠ 0 := by
                apply Classical.byContradiction
                intro hn
                exact hr ⟨hi, fun j hj => Classical.byContradiction fun h => hn ⟨j, hj, h⟩⟩
              exact ihk (rk j) (hk ▸ hrk i j hj) j (Nat.pos_of_ne_zero h0) rfl
        rcases hg.greedy with h | h
        · omega
        · exact List.countP_pos_iff.mpr ⟨i, all i, h i hi⟩
      have hw := ht.wt_add
      obtain ⟨t, r, h1, h2⟩ := ih (wt r' ns) (by omega) r' rfl
      exact ⟨t + 1, r, .succ hg h1, h2⟩
    · exact ⟨0, c, .zero c, fun i => Nat.eq_zero_of_not_pos fun h => hb ⟨i, h⟩⟩

/-- Limite dos caminhos por um potencial: `h i` é pelo menos o custo de `i` mais o `h` de quem ela espera. -/
theorem path_le {h : N → Nat} (hself : ∀ i, c i ≤ h i) (hu : ∀ i j, uses i j → c i + h j ≤ h i) {S : Nat} (hS : ∀ i, h i ≤ S) :
    ∀ l, Path uses l → wt c l ≤ S := by
  have key : ∀ (l : List N) i, Path uses (i :: l) → wt c (i :: l) ≤ h i := by
    intro l
    induction l with
    | nil => intro i _; simpa using hself i
    | cons j l ih =>
      intro i hp
      have := ih j hp.2
      have := hu i j hp.1
      rw [wt_cons]; omega
  intro l hl
  cases l with
  | nil => exact Nat.zero_le _
  | cons i l => exact Nat.le_trans (key l i hl) (hS i)

end Tabulean.Conc.Cost
