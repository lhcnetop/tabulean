import Tabulean.Proof.ConcShapes
import Tabulean.Proof.ConcCost

/-! # Quando `parCombine` com tarefas é mais rápido

O grafo `timedGraph` é o de `combineGraph` com a thread principal cortada em trechos: criar a tarefa `t` (`mk t`) e juntar o
resultado dela (`join t`). `timedGraph_yields` confirma que ele calcula `parCombine`. Os custos (`Costs`) são parâmetros:

* `s`: criar uma tarefa; `e`: começar a executá-la; `w`: esperar e receber o resultado;
* `block b`: calcular o bloco `b`; `comb b`: combinar o resultado dele.

Com uma thread, o tempo é `seqTime`, a soma dos blocos e das combinações. Com `T` tarefas e processadores livres para elas e
para a thread principal, o tempo é no máximo `parTime`: só os blocos da tarefa mais carregada, mais o que é feito em série.

* `time_le`: o tempo com tarefas é no máximo `parTime`;
* `faster`: se a criação, o início, a espera e a tarefa mais carregada custam menos que todos os blocos, é mais rápido;
* `gain`: o ganho é de pelo menos a diferença; `speedup`: e de pelo menos `k` vezes se `k * parTime ≤ seqTime`;
* `serial_le` e `speedup_le`: os limites. A parte em série sempre fica, e `p` processadores não dão mais que `p` vezes. -/

set_option linter.deprecated false

namespace Tabulean.Conc

open Cost

/-- Trechos de `parCombine` com `T` tarefas. -/
inductive Seg (T : Nat) : Type
  | mk (t : Fin T)  -- a principal cria a tarefa `t`
  | run (t : Fin T)  -- a tarefa `t` calcula os seus blocos
  | join (t : Fin T)  -- a principal espera a tarefa `t` e combina os blocos dela
deriving DecidableEq

abbrev Seg.Val {T : Nat} (β γ : Type) : Seg T → Type
  | mk _ => Unit
  | run _ => Array β
  | join _ => γ

def segs (T : Nat) : List (Seg T) := (List.finRange T).map .mk ++ ((List.finRange T).map .run ++ (List.finRange T).map .join)

theorem mem_segs {T : Nat} (i : Seg T) : i ∈ segs T := by cases i <;> simp [segs]

theorem nodup_segs (T : Nat) : (segs T).Nodup := by
  have nd : ∀ f : Fin T → Seg T, (∀ a b, f a = f b → a = b) → ((List.finRange T).map f).Nodup := fun f h =>
    List.Pairwise.map f (fun _ _ hne e => hne (h _ _ e)) (List.nodup_finRange T)
  unfold segs
  refine List.nodup_append.mpr ⟨nd _ (by simp), List.nodup_append.mpr ⟨nd _ (by simp), nd _ (by simp), by simp⟩, ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨_, rfl⟩ _ (⟨_, rfl⟩ | ⟨_, rfl⟩) h <;> cases h

/-- O trecho anterior. -/
def prev {T : Nat} (t : Fin T) : Fin T := ⟨t.val - 1, by omega⟩

/-- O último. -/
def last {T : Nat} (t : Fin T) : Fin T := ⟨T - 1, by have := t.isLt; omega⟩

/-- `parCombine` com a thread principal em trechos. As criações e as junções são em ordem, e a 1ª junção vem depois da última
criação. -/
def timedGraph {β γ : Type} (nb : Nat) (comb : γ → β → γ) (init : γ) (T : Nat) : Graph (Seg T) (Fin nb → β) (Seg.Val β γ) where
  init := fun | .mk _ => () | .run _ => #[] | .join _ => init
  acts := fun
    | .mk t => if t.val = 0 then [] else [.use (.mk (prev t)) fun _ _ a => a]
    | .run t => .use (.mk t) (fun _ _ a => a) :: (span nb (cut nb T t.val) (cut nb T (t.val + 1))).map fun b => .work fun r a => a.push (r b)
    | .join t => .use (.mk (last t)) (fun _ _ a => a) :: ((if t.val = 0 then [] else [.use (.join (prev t)) fun _ c _ => c]) ++
        [.use (.run t) fun _ rs acc => rs.foldl comb acc])

theorem timedGraph_uses {β γ : Type} {nb : Nat} {comb : γ → β → γ} {init : γ} {T : Nat} {i j : Seg T} :
    (timedGraph nb comb init T).Uses i j ↔ match i, j with
      | .mk t, .mk u => t.val = u.val + 1
      | .run t, .mk u => t = u
      | .join t, .mk u => u = last t
      | .join t, .join u => t.val = u.val + 1
      | .join t, .run u => t = u
      | _, _ => False := by
  constructor
  · rintro ⟨g, h⟩
    cases i with
    | mk t =>
      change _ ∈ ite _ _ _ at h
      split at h
      · cases h
      · cases List.mem_singleton.mp h
        simp only [prev]; omega
    | run t =>
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    | join t =>
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · rcases List.mem_append.mp h with h | h
        · split at h
          · cases h
          · cases List.mem_singleton.mp h
            simp only [prev]; omega
        · cases List.mem_singleton.mp h; rfl
  · have hp : ∀ t u : Fin T, t.val = u.val + 1 → t.val ≠ 0 ∧ prev t = u := fun t u h => ⟨by omega, Fin.ext (by simp only [prev]; omega)⟩
    intro h
    cases i <;> cases j <;> simp only at h
    · obtain ⟨h0, rfl⟩ := hp _ _ h
      exact ⟨_, by change _ ∈ ite _ _ _; rw [if_neg h0]; exact .head _⟩
    · subst h; exact ⟨_, .head _⟩
    · subst h; exact ⟨_, .head _⟩
    · subst h; exact ⟨_, .tail _ (List.mem_append.mpr (.inr (.head _)))⟩
    · obtain ⟨h0, rfl⟩ := hp _ _ h
      exact ⟨_, .tail _ (List.mem_append.mpr (.inl (by rw [if_neg h0]; exact .head _)))⟩

/-- `timedGraph` calcula `parCombine`, em qualquer escalonador: a última junção termina com o valor da função. -/
theorem timedGraph_yields {β γ : Type} (nb : Nat) (r : Fin nb → β) (comb : γ → β → γ) (init : γ) (T : Nat) :
    (timedGraph nb comb init T).Yields r (fun
      | .mk _ => ()
      | .run t => collect r (cut nb T t.val) (cut nb T (t.val + 1))
      | .join t => foldR (fun acc b => comb acc (r b)) 0 (cut nb T (t.val + 1)) init) ∧
    ∀ h : 0 < T, foldR (fun acc b => comb acc (r b)) 0 (cut nb T ((⟨T - 1, by omega⟩ : Fin T).val + 1)) init = parCombine nb r comb init T := by
  refine ⟨Graph.spec_rank _ ?_ (segs T) mem_segs (fun | .mk t => t.val | .run _ => T | .join t => T + 1 + t.val) ?_, fun h => ?_⟩
  · rintro (t | t | t)
    · rfl
    · show _ = List.foldl _ _ (_ :: List.map _ _)
      rw [List.foldl_cons, List.foldl_map]
      exact (foldl_span (fun (a : Array β) b => a.push (r b)) _ _ _).symm
    · have hj : ∀ acc, (collect r (cut nb T t.val) (cut nb T (t.val + 1))).foldl comb acc =
          foldR (fun acc b => comb acc (r b)) (cut nb T t.val) (cut nb T (t.val + 1)) acc := fun acc => by
        rw [collect, collect_foldl, Array.foldl_empty]
      show foldR _ 0 _ init = List.foldl _ _ (_ :: ((ite _ _ _) ++ _))
      rw [foldR_split _ 0 (cut nb T t.val) _ init (Nat.zero_le _) (cut_mono nb T t.val), ← hj]
      split
      · rename_i h0
        show Array.foldl _ _ _ = Array.foldl _ _ _
        rw [show foldR (fun acc b => comb acc (r b)) 0 (cut nb T t.val) init = init by
          rw [h0, show cut nb T 0 = 0 by simp [cut], foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]]; rfl
      · rename_i h0
        show Array.foldl _ _ _ = Array.foldl _ _ _
        have : (prev t).val + 1 = t.val := by simp only [prev]; omega
        rw [show foldR (fun acc b => comb acc (r b)) 0 (cut nb T t.val) init =
          foldR (fun acc b => comb acc (r b)) 0 (cut nb T ((prev t).val + 1)) init by rw [this]]; rfl
  · intro i j h
    have h := timedGraph_uses.mp h
    cases i <;> cases j <;> simp only [last] at h ⊢ <;> first | omega | (subst h; simp only; omega)
  · rw [parCombine_eq]
    congr 1
    simp only [cut]
    rw [show T - 1 + 1 = T by omega, Nat.mul_div_cancel_left _ h]

/-! ## Custos -/

/-- Custos de cada coisa, em unidades de tempo. Criar, começar e esperar custam pelo menos 1. -/
structure Costs (nb : Nat) where
  s : Nat
  e : Nat
  w : Nat
  block : Fin nb → Nat
  comb : Fin nb → Nat
  hs : 0 < s
  he : 0 < e
  hw : 0 < w

/-- Soma de `f` nos blocos `[lo, hi)`. -/
def sumR {nb : Nat} (f : Fin nb → Nat) (lo hi : Nat) : Nat := foldR (fun a b => a + f b) lo hi 0

theorem sumR_split {nb : Nat} (f : Fin nb → Nat) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) : sumR f lo hi = sumR f lo mid + sumR f mid hi := by
  unfold sumR
  rw [foldR_split _ lo mid hi 0 h1 h2, foldR_hom (· + ·) 0 f Nat.add_assoc Nat.zero_add Nat.add_zero mid hi]

theorem cut_zero (nb T : Nat) : cut nb T 0 = 0 := by simp [cut]

theorem cut_last (nb T : Nat) (hT : 0 < T) : cut nb T T = nb := by simp only [cut]; exact Nat.mul_div_cancel_left _ hT

namespace Costs
variable {nb : Nat} (c : Costs nb)

/-- Custo de cada trecho. -/
def seg (T : Nat) : Seg T → Nat
  | .mk _ => c.s
  | .run t => c.e + sumR c.block (cut nb T t.val) (cut nb T (t.val + 1))
  | .join t => c.w + sumR c.comb (cut nb T t.val) (cut nb T (t.val + 1))

/-- Uma thread, sem tarefas: calcula e combina bloco a bloco. -/
def seqTime : Nat := sumR c.block 0 nb + sumR c.comb 0 nb

/-- `T` tarefas com processadores livres: criações, a tarefa mais carregada (`M`), esperas e combinações. -/
def parTime (T M : Nat) : Nat := T * c.s + c.e + M + T * c.w + sumR c.comb 0 nb

theorem seg_pos (T : Nat) (i : Seg T) : 0 < c.seg T i := by
  have := c.hs; have := c.he; have := c.hw
  cases i <;> simp only [seg] <;> omega

/-- O trabalho com tarefas é o de uma thread mais o custo das tarefas. -/
theorem work (T : Nat) (hT : 0 < T) : wt (c.seg T) (segs T) = T * (c.s + c.e + c.w) + c.seqTime := by
  -- soma de `k + (blocos da tarefa t)` sobre as `T` tarefas
  have key : ∀ (f : Fin nb → Nat) k, ((List.finRange T).map fun t => k + sumR f (cut nb T t.val) (cut nb T (t.val + 1))).sum = T * k + sumR f 0 nb := by
    intro f k
    have h : ∀ t, t ≤ T → foldR (n := T) (fun a t => a + (k + sumR f (cut nb T t.val) (cut nb T (t.val + 1)))) 0 t 0 = t * k + sumR f 0 (cut nb T t) := by
      intro t ht
      induction t with
      | zero => rw [foldR_stop_of_ge _ _ _ _ (Nat.le_refl _), cut_zero]; simp [sumR, foldR_stop_of_ge]
      | succ t ih =>
        rw [foldR_split _ 0 t (t + 1) 0 (by omega) (by omega), ih (by omega), foldR_step _ t (t + 1) _ (by omega) (by omega),
          foldR_stop_of_ge _ (t + 1) (t + 1) _ (by omega), sumR_split f 0 (cut nb T t) (cut nb T (t + 1)) (Nat.zero_le _) (cut_mono nb T t), Nat.succ_mul]
        simp only; omega
    have h := h T (Nat.le_refl _)
    rw [foldR_full, cut_last _ _ hT] at h
    rw [← h, List.sum_eq_foldl, List.foldl_map]
  have h0 : ((List.finRange T).map fun _ => c.s).sum = T * c.s := by
    rw [List.map_const', List.sum_replicate_nat, List.length_finRange]
  unfold wt segs
  simp only [List.map_append, List.sum_append, List.map_map]
  have h1 := key c.block c.e
  have h2 := key c.comb c.w
  rw [show (List.map (c.seg T ∘ Seg.mk) (List.finRange T)).sum = T * c.s from h0,
    show (List.map (c.seg T ∘ Seg.run) (List.finRange T)).sum = _ from h1,
    show (List.map (c.seg T ∘ Seg.join) (List.finRange T)).sum = _ from h2]
  unfold seqTime
  rw [Nat.mul_add, Nat.mul_add]; omega

end Costs

section gain
variable {β γ : Type} {nb : Nat} {comb : γ → β → γ} {init : γ} {T p t M : Nat} {c : Costs nb} {r : Seg T → Nat}

/-- Os caminhos do grafo custam no máximo `parTime`. -/
theorem paths_le (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M) :
    ∀ l, Path (timedGraph nb comb init T).Uses l → wt (c.seg T) l ≤ c.parTime T M := by
  have mul : ∀ {a b : Nat} (k : Nat), a ≤ b → a * k ≤ b * k := fun k h => Nat.mul_le_mul_right k h
  have cutle : ∀ t : Fin T, sumR c.comb 0 (cut nb T (t.val + 1)) ≤ sumR c.comb 0 nb := fun t => by
    have hle : cut nb T (t.val + 1) ≤ nb := by
      have := Nat.div_le_div_right (c := T) (mul nb (show t.val + 1 ≤ T from t.isLt))
      rwa [Nat.mul_div_cancel_left _ (by have := t.isLt; omega)] at this
    rw [sumR_split c.comb 0 (cut nb T (t.val + 1)) nb (Nat.zero_le _) hle]; omega
  -- quando cada trecho termina, no máximo
  refine path_le (h := fun
    | .mk t => (t.val + 1) * c.s
    | .run _ => T * c.s + c.e + M
    | .join t => T * c.s + c.e + M + (t.val + 1) * c.w + sumR c.comb 0 (cut nb T (t.val + 1))) ?_ ?_ ?_
  · rintro (t | t | t) <;> simp only [Costs.seg]
    · rw [Nat.succ_mul]; omega
    · have := hM t; omega
    · rw [Nat.succ_mul, sumR_split c.comb 0 (cut nb T t.val) _ (Nat.zero_le _) (cut_mono nb T t.val)]; omega
  · intro i j h
    replace h := timedGraph_uses.mp h
    cases i <;> cases j <;> simp only [Costs.seg] at h ⊢
    · rename_i t u; rw [h, Nat.succ_mul (u.val + 1)]; omega
    · rename_i t u; have := hM t; have := mul c.s (show u.val + 1 ≤ T from u.isLt); omega
    · rename_i t u
      have := mul c.s (show u.val + 1 ≤ T from u.isLt)
      rw [Nat.succ_mul t.val, sumR_split c.comb 0 (cut nb T t.val) _ (Nat.zero_le _) (cut_mono nb T t.val)]; omega
    · rename_i t u
      rw [Nat.succ_mul, sumR_split c.comb 0 (cut nb T t.val) _ (Nat.zero_le _) (cut_mono nb T t.val)]; omega
    · rename_i t u
      rw [Nat.succ_mul t.val, sumR_split c.comb 0 (cut nb T t.val) (cut nb T (t.val + 1)) (Nat.zero_le _) (cut_mono nb T t.val), h]; omega
  · rintro (t | t | t) <;> simp only [Costs.parTime]
    · have := mul c.s (show t.val + 1 ≤ T from t.isLt); omega
    · omega
    · have := mul c.w (show t.val + 1 ≤ T from t.isLt); have := cutle t; omega

/-- Nunca há mais de `T + 1` trechos prontos: um por tarefa e um da thread principal. -/
theorem ready_le (h : Started (timedGraph nb comb init T).Uses (c.seg T) r) {l : List (Seg T)} (hn : l.Nodup)
    (hl : ∀ i ∈ l, Ready (timedGraph nb comb init T).Uses r i) : l.length ≤ T + 1 := by
  have us : ∀ {i j}, (match i, j with
      | .mk t, .mk u => t.val = u.val + 1
      | .run t, .mk u => t = u
      | .join t, .mk u => u = last t
      | .join t, .join u => t.val = u.val + 1
      | .join t, .run u => t = u
      | _, _ => False : Prop) → (timedGraph nb comb init T).Uses i j := fun h => timedGraph_uses.mpr h
  have zero : ∀ {i j}, (timedGraph nb comb init T).Uses i j → r i = 0 → r j = 0 := fun hu h0 => h _ _ hu (by rw [h0]; exact c.seg_pos T _)
  -- terminado um trecho da principal, os anteriores terminaram
  have mks : ∀ k (t u : Fin T), t.val = u.val + k → r (.mk t) = 0 → r (.mk u) = 0 := by
    intro k
    induction k with
    | zero => intro t u h h0; cases Fin.ext h; exact h0
    | succ k ih => intro t u h h0; exact ih ⟨u.val + k, by omega⟩ u rfl (zero (us h) h0)
  have joins : ∀ k (t u : Fin T), t.val = u.val + k → r (.join t) = 0 → r (.join u) = 0 := by
    intro k
    induction k with
    | zero => intro t u h h0; cases Fin.ext h; exact h0
    | succ k ih => intro t u h h0; exact ih ⟨u.val + k, by omega⟩ u rfl (zero (us h) h0)
  have mkmk : ∀ t u : Fin T, u.val < t.val → Ready (timedGraph nb comb init T).Uses r (.mk t) → r (.mk u) = 0 := fun t u h ht =>
    mks (t.val - 1 - u.val) (prev t) u (by simp only [prev]; omega) (ht.2 _ (us (by simp only [prev]; omega)))
  have joinjoin : ∀ t u : Fin T, u.val < t.val → Ready (timedGraph nb comb init T).Uses r (.join t) → r (.join u) = 0 := fun t u h ht =>
    joins (t.val - 1 - u.val) (prev t) u (by simp only [prev]; omega) (ht.2 _ (us (by simp only [prev]; omega)))
  have joinmk : ∀ t u : Fin T, Ready (timedGraph nb comb init T).Uses r (.join t) → r (.mk u) = 0 := fun t u ht =>
    mks (T - 1 - u.val) (last t) u (by simp only [last]; omega) (ht.2 _ (us rfl))
  -- o lugar de cada trecho: o da tarefa, ou o da principal
  let pos : Seg T → Nat := fun | .run t => t.val | _ => T
  have inj : ∀ i j, Ready (timedGraph nb comb init T).Uses r i → Ready (timedGraph nb comb init T).Uses r j → pos i = pos j → i = j := by
    intro i j hi hj he
    have h1 := hi.1; have h2 := hj.1
    cases i <;> cases j <;> rename_i t u <;> simp only [pos] at he
    · rcases Nat.lt_trichotomy t.val u.val with h | h | h
      · have := mkmk u t h hj; omega
      · rw [Fin.ext h]
      · have := mkmk t u h hi; omega
    · omega
    · have := joinmk u t hj; omega
    · omega
    · rw [Fin.ext he]
    · omega
    · have := joinmk t u hi; omega
    · omega
    · rcases Nat.lt_trichotomy t.val u.val with h | h | h
      · have := joinjoin u t h hj; omega
      · rw [Fin.ext h]
      · have := joinjoin t u h hi; omega
  have hnd : (l.map pos).Nodup := by
    refine List.pairwise_map.mpr (hn.imp_of_mem fun {a b} ha hb hne he => hne (inj a b (hl a ha) (hl b hb) he))
  have := hnd.length_le_of_subset (l₂ := List.range (T + 1)) (fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range]
    cases i <;> simp only [pos] <;> omega)
  simpa using this

/-- **Tempo de `parCombine` com `T` tarefas e processadores livres**: no máximo `parTime`. Há um processador para cada tarefa e
um para a thread principal (`T + 1 ≤ p`), o escalonador é guloso, e nenhuma tarefa tem mais que `M` de blocos. -/
theorem time_le (hp : T + 1 ≤ p) (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M)
    (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) : t ≤ c.parTime T M :=
  free_le (greedy_free h (nodup_segs T) fun _ hs _ hn hl => Nat.le_trans (ready_le hs hn hl) hp) (paths_le hM)

/-- **O paralelo é estritamente mais rápido** se criar as tarefas, começar, esperar, e fazer os blocos da mais carregada custa
menos que fazer todos os blocos. -/
theorem faster (hp : T + 1 ≤ p) (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M)
    (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) (hc : T * c.s + c.e + M + T * c.w < sumR c.block 0 nb) :
    t < c.seqTime := by
  have := time_le hp hM h
  unfold Costs.parTime at this; unfold Costs.seqTime; omega

/-- **Ganho mínimo**, em unidades de tempo: a diferença entre os blocos todos e os da tarefa mais carregada, menos o custo das tarefas. -/
theorem gain (hp : T + 1 ≤ p) (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M)
    (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) (hc : T * c.s + c.e + M + T * c.w ≤ sumR c.block 0 nb) :
    t + (sumR c.block 0 nb - (T * c.s + c.e + M + T * c.w)) ≤ c.seqTime := by
  have := time_le hp hM h
  unfold Costs.parTime at this; unfold Costs.seqTime; omega

/-- **Ganho mínimo**, em vezes: pelo menos `k` se `k * parTime ≤ seqTime`. -/
theorem speedup {k : Nat} (hp : T + 1 ≤ p) (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M)
    (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) (hk : k * c.parTime T M ≤ c.seqTime) :
    k * t ≤ c.seqTime := Nat.le_trans (Nat.mul_le_mul_left k (time_le hp hM h)) hk

/-- Com menos processadores que tarefas, ou com outros programas no computador, vale o limite geral do escalonador guloso. -/
theorem time_le_div (hT : 0 < T) (hp : 0 < p) (hM : ∀ t : Fin T, sumR c.block (cut nb T t.val) (cut nb T (t.val + 1)) ≤ M)
    (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) :
    p * t ≤ T * (c.s + c.e + c.w) + c.seqTime + (p - 1) * c.parTime T M := by
  rw [← c.work T hT]
  exact greedy_le h hp mem_segs (paths_le hM)

/-- **O que é feito em série não encolhe**: criar, esperar e combinar limitam o tempo por baixo, com quantos processadores houver. -/
theorem serial_le (hT : 0 < T) (hr : ∀ i, r i = 0) (h : Ticks (Tick (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) :
    T * c.s + T * c.w + sumR c.comb 0 nb ≤ t := by
  -- o caminho das criações, e depois o das junções
  have mks : ∀ k (hk : k < T), ∃ l, Path (timedGraph nb comb init T).Uses (.mk ⟨k, hk⟩ :: l) ∧ wt (c.seg T) (.mk ⟨k, hk⟩ :: l) = (k + 1) * c.s := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨[], trivial, by simp [Costs.seg]⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, h1, h2⟩ := ih (by omega)
      refine ⟨_ :: l, ⟨timedGraph_uses.mpr rfl, h1⟩, ?_⟩
      rw [wt_cons, h2, Nat.succ_mul (k + 1)]; simp only [Costs.seg]; omega
  have joins : ∀ k (hk : k < T), ∃ l, Path (timedGraph nb comb init T).Uses (.join ⟨k, hk⟩ :: l) ∧
      wt (c.seg T) (.join ⟨k, hk⟩ :: l) = T * c.s + (k + 1) * c.w + sumR c.comb 0 (cut nb T (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨l, h1, h2⟩ := mks (T - 1) (by omega)
      refine ⟨_ :: l, ⟨timedGraph_uses.mpr rfl, h1⟩, ?_⟩
      rw [wt_cons, h2, show T - 1 + 1 = T by omega]; simp only [Costs.seg, cut_zero]; omega
    | succ k ih =>
      intro hk
      obtain ⟨l, h1, h2⟩ := ih (by omega)
      refine ⟨_ :: l, ⟨timedGraph_uses.mpr rfl, h1⟩, ?_⟩
      rw [wt_cons, h2, Nat.succ_mul (k + 1), sumR_split c.comb 0 (cut nb T (k + 1)) (cut nb T (k + 1 + 1)) (Nat.zero_le _) (cut_mono nb T (k + 1))]
      simp only [Costs.seg]; omega
  obtain ⟨l, h1, h2⟩ := joins (T - 1) (by omega)
  have := chain_le (c.seg_pos T) h hr h1
  rw [h2, show T - 1 + 1 = T by omega, cut_last _ _ hT] at this
  exact this

/-- **Limite do ganho pelos processadores**: com `p` deles, nenhum escalonador é mais que `p` vezes mais rápido. -/
theorem speedup_le (hT : 0 < T) (hr : ∀ i, r i = 0) (h : Ticks (Tick (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r) :
    c.seqTime < p * t := by
  have h := work_le h hr
  rw [c.work T hT] at h
  have : 0 < T * (c.s + c.e + c.w) := Nat.mul_pos hT (by have := c.hs; omega)
  omega

end gain

/-! ## Blocos de mesmo custo -/

/-- Uma tarefa tem no máximo `nb / T + 1` blocos. -/
theorem cut_sub_le (nb T t : Nat) (hT : 0 < T) : cut nb T (t + 1) ≤ cut nb T t + (nb / T + 1) := by
  simp only [cut]
  have h1 := Nat.div_add_mod nb T
  have h2 := Nat.mod_lt nb hT
  have h3 := Nat.div_add_mod (t * nb) T
  have h4 := Nat.mod_lt (t * nb) hT
  rw [Nat.div_le_iff_le_mul_add_pred hT, Nat.succ_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

theorem sumR_const {nb : Nat} (k lo hi : Nat) (h : hi ≤ nb) : sumR (fun _ : Fin nb => k) lo hi = (hi - lo) * k := by
  induction hd : hi - lo generalizing lo with
  | zero => rw [sumR, foldR_stop_of_ge _ _ _ _ (by omega), Nat.zero_mul]
  | succ d ih =>
    rw [sumR_split _ lo (lo + 1) hi (by omega) (by omega), ih (lo + 1) (by omega), sumR, foldR_step _ lo (lo + 1) _ (by omega) (by omega),
      foldR_stop_of_ge _ _ _ _ (Nat.le_refl _), Nat.succ_mul]
    omega

/-- **Blocos de custo `k`**: com processadores livres, `T` tarefas são estritamente mais rápidas que uma thread quando
`T * (s + w) + e + (nb / T + 1) * k < nb * k`. -/
theorem faster_const {β γ : Type} {nb : Nat} {comb : γ → β → γ} {init : γ} {T p t k : Nat} {c : Costs nb} {r : Seg T → Nat} (hT : 0 < T)
    (hp : T + 1 ≤ p) (hk : c.block = fun _ => k) (h : Ticks (Greedy (timedGraph nb comb init T).Uses (segs T) p) t (c.seg T) r)
    (hc : T * (c.s + c.w) + c.e + (nb / T + 1) * k < nb * k) : t < c.seqTime := by
  have hle : ∀ t : Fin T, cut nb T (t.val + 1) ≤ nb := fun t => by
    have := Nat.div_le_div_right (c := T) (Nat.mul_le_mul_right nb (show t.val + 1 ≤ T from t.isLt))
    rwa [Nat.mul_div_cancel_left _ hT] at this
  refine faster (M := (nb / T + 1) * k) hp (fun t => ?_) h ?_
  · rw [hk, sumR_const _ _ _ (hle t)]
    exact Nat.mul_le_mul_right k (Nat.sub_le_iff_le_add'.mpr (cut_sub_le nb T t.val hT))
  · rw [hk, sumR_const _ _ _ (Nat.le_refl _), Nat.sub_zero]
    rw [Nat.mul_add] at hc; omega

end Tabulean.Conc
