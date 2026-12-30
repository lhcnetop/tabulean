import Tabulean.Compute.Loop

/-! Paralelismo por blocos ("morsels") com prova de equivalência.

Modelo: o intervalo `[0, n)` é cortado em `nb` blocos; `r b` é o resultado do bloco `b`,
e o resultado final combina os blocos **em ordem** com `comb`
(`foldR (fun acc b => comb acc (r b)) 0 nb init`). `parCombine … T` calcula os blocos em `T`
tarefas (`Task.spawn`), cada uma com um intervalo contíguo de blocos, e combina em ordem.

`parCombine_eq`: o resultado **não depende de `T`** e é igual à combinação sequencial —
mesmo para `comb` não associativo (p.ex. soma de `Float`), porque a ordem de combinação
dos blocos é fixa. Para operações associativas (soma de inteiros) `foldR_blocks` mostra
ainda que a versão em blocos é igual ao laço sequencial simples. -/

set_option linter.deprecated false

namespace Tabulean
universe u v

theorem foldR_stop_of_ge {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) (h : hi ≤ lo) :
    foldR f lo hi acc = acc := foldR_stop f lo hi acc (by omega)

/-- Índices `≥ n` não contam. -/
theorem foldR_cap {β : Type u} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) (h : n ≤ hi) :
    foldR f lo hi acc = foldR f lo n acc := by
  by_cases hl : lo ≤ n
  · rw [foldR_split f lo n hi acc hl h, foldR_stop f n hi _ (by omega)]
  · rw [foldR_stop f lo hi acc (by omega), foldR_stop f lo n acc (by omega)]

/-- Dobra com uma operação associativa: o acumulador inicial pode ser fatorado. -/
theorem foldR_hom {β : Type u} {n : Nat} (op : β → β → β) (e : β) (g : Fin n → β)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (lid : ∀ a, op e a = a) (rid : ∀ a, op a e = a)
    (lo hi : Nat) (acc : β) :
    foldR (fun a i => op a (g i)) lo hi acc = op acc (foldR (fun a i => op a (g i)) lo hi e) := by
  induction h : hi - lo generalizing lo acc with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega), rid]
  | succ k ih =>
    by_cases hn : lo < n
    · rw [foldR_step _ lo hi acc (by omega) hn, foldR_step _ lo hi e (by omega) hn,
        ih (lo + 1) _ (by omega), ih (lo + 1) (op e (g ⟨lo, hn⟩)) (by omega), lid, assoc]
    · rw [foldR_stop _ lo hi acc (by omega), foldR_stop _ lo hi e (by omega), rid]

/-- Em blocos de tamanho `B` = sequencial, quando `comb` "absorve" o acumulador. -/
theorem foldR_blocks {β : Type u} {n : Nat} (f : β → Fin n → β) (e : β) (B nb : Nat)
    (hcov : n ≤ nb * B) (comb : β → β → β)
    (hcomb : ∀ acc lo hi, comb acc (foldR f lo hi e) = foldR f lo hi acc) (init : β) :
    foldR (n := nb) (fun acc b => comb acc (foldR f (b.val * B) ((b.val + 1) * B) e)) 0 nb init
      = foldR f 0 n init := by
  have key : ∀ b, b ≤ nb →
      foldR (n := nb) (fun acc b => comb acc (foldR f (b.val * B) ((b.val + 1) * B) e)) 0 b init
        = foldR f 0 (b * B) init := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), Nat.zero_mul, foldR_stop_of_ge _ _ _ _ (by omega)]
    | succ b ih =>
      rw [foldR_split _ 0 b (b + 1) init (by omega) (by omega), ih (by omega),
        foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega)]
      simp only
      rw [hcomb, ← foldR_split f 0 (b * B) ((b + 1) * B) init (Nat.zero_le _)
        (Nat.mul_le_mul_right _ (Nat.le_succ b))]
  rw [key nb (Nat.le_refl _), foldR_cap f 0 _ init hcov]

/-- Resultados dos blocos `lo, …, hi-1`, em ordem. -/
@[inline] def collect {β : Type u} {nb : Nat} (r : Fin nb → β) (lo hi : Nat) : Array β :=
  foldR (fun arr b => arr.push (r b)) lo hi #[]

theorem collect_foldl {β : Type u} {γ : Type v} {nb : Nat} (comb : γ → β → γ) (r : Fin nb → β)
    (lo hi : Nat) (arr0 : Array β) (acc : γ) :
    (foldR (fun arr b => arr.push (r b)) lo hi arr0).foldl comb acc
      = foldR (fun acc b => comb acc (r b)) lo hi (arr0.foldl comb acc) := by
  induction h : hi - lo generalizing lo arr0 with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ k ih =>
    by_cases hn : lo < nb
    · rw [foldR_step _ lo hi arr0 (by omega) hn, foldR_step _ lo hi _ (by omega) hn,
        ih (lo + 1) _ (by omega), Array.foldl_push]
    · rw [foldR_stop _ lo hi arr0 (by omega), foldR_stop _ lo hi _ (by omega)]

/-- Fronteira da tarefa `t` (de `T`) sobre `nb` blocos. -/
@[inline] def cut (nb T t : Nat) : Nat := t * nb / T

theorem cut_mono (nb T t : Nat) : cut nb T t ≤ cut nb T (t + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ t))

/-- Combinação em ordem dos resultados de `nb` blocos, calculados em `T` tarefas. -/
@[specialize] def parCombine {β : Type} {γ : Type u} (nb : Nat) (r : Fin nb → β) (comb : γ → β → γ) (init : γ)
    (T : Nat) : γ :=
  if T ≤ 1 then foldR (fun acc b => comb acc (r b)) 0 nb init
  else
    let ts : Array (Task (Array β)) := Array.ofFn (n := T) fun t =>
      Task.spawn fun _ => collect r (cut nb T t.val) (cut nb T (t.val + 1))
    foldR (n := T) (fun acc t => (ts[t.val]'(by simp [ts])).get.foldl comb acc) 0 T init

/-- **O paralelismo não muda o resultado**, para qualquer número de tarefas `T`. -/
theorem parCombine_eq {β : Type} {γ : Type u} (nb : Nat) (r : Fin nb → β) (comb : γ → β → γ)
    (init : γ) (T : Nat) :
    parCombine nb r comb init T = foldR (fun acc b => comb acc (r b)) 0 nb init := by
  unfold parCombine
  split
  · rfl
  · rename_i hT
    simp only [Array.getElem_ofFn]
    show foldR (n := T) (fun acc t => (collect r (cut nb T t.val) (cut nb T (t.val + 1))).foldl comb acc) 0 T init = _
    simp only [collect, collect_foldl, Array.foldl_empty]
    have key : ∀ t, t ≤ T →
        foldR (n := T) (fun acc (t : Fin T) => foldR (fun acc b => comb acc (r b)) (cut nb T t.val) (cut nb T (t.val + 1)) acc) 0 t init
          = foldR (fun acc b => comb acc (r b)) 0 (cut nb T t) init := by
      intro t ht
      induction t with
      | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; simp [cut]; rw [foldR_stop_of_ge _ _ _ _ (by omega)]
      | succ t ih =>
        rw [foldR_split _ 0 t (t + 1) init (by omega) (by omega), ih (by omega),
          foldR_step _ t (t + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (t + 1) (t + 1) _ (by omega)]
        simp only
        rw [← foldR_split _ 0 (cut nb T t) (cut nb T (t + 1)) init (Nat.zero_le _) (cut_mono nb T t)]
    rw [key T (Nat.le_refl _)]
    simp only [cut]
    rw [Nat.mul_div_cancel_left _ (by omega)]

/-- Tamanho do bloco ("morsel") das operações paralelas. -/
def blockSize : Nat := 65536

/-- Número de blocos para `n` linhas. -/
@[inline] def nBlocks (n : Nat) : Nat := (n + blockSize - 1) / blockSize

theorem nBlocks_cover (n : Nat) : n ≤ nBlocks n * blockSize := by
  unfold nBlocks blockSize; omega

/-! ## `∀ linha, p linha`, em paralelo -/

/-- `p` vale em todas as linhas, por blocos em `T` tarefas. -/
@[specialize] def allRows {n : Nat} (p : Fin n → Bool) (T : Nat) : Bool :=
  parCombine (nBlocks n) (fun b => foldR (fun acc i => acc && p i) (b.val * blockSize) ((b.val + 1) * blockSize) true)
    (fun a b => a && b) true T

theorem allRows_spec {n : Nat} (p : Fin n → Bool) (T : Nat) (h : allRows p T = true) (i : Fin n) : p i = true := by
  unfold allRows at h
  rw [parCombine_eq, foldR_blocks (fun acc i => acc && p i) true blockSize (nBlocks n) (nBlocks_cover n) (fun a b => a && b)
    (fun acc lo hi => (foldR_hom (fun a b => a && b) true p Bool.and_assoc Bool.true_and Bool.and_true lo hi acc).symm),
    foldR_full] at h
  have key : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun acc i => acc && p i) a = true → ∀ i ∈ l, p i = true := by
    intro l
    induction l with
    | nil => intro _ _ i hi; cases hi
    | cons x l ih =>
      intro a ha i hi
      have hx : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun acc i => acc && p i) a = true → a = true := by
        intro l; induction l with
        | nil => intro a h; exact h
        | cons y l ih => intro a h; exact (Bool.and_eq_true_iff.mp (ih _ h)).1
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (Bool.and_eq_true_iff.mp (hx l _ ha)).2
      · exact ih _ ha i hi
  exact key _ _ h i (List.mem_finRange i)

end Tabulean
