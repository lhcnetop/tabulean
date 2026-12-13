/-! # Invariante da sondagem linear (abstrato, em `Nat`)

As tabelas hash de `groupAgg` guardam, em cada slot `q < M`, `0` (vazio) ou `j + 1` (grupo `j`).
Aqui os slots são uma função `S : Nat → Nat`, a chave do grupo `j` é `G j` e `P j` diz se o
grupo está indexado (o grupo da chave nula nunca está). `Inv` é o invariante clássico:

* todo slot ocupado aponta para um grupo indexado, e cada grupo indexado ocupa um slot;
* o caminho de sondagem de cada grupo, de `hash (G j)` até o seu slot, não tem slot vazio;
* chaves dos grupos indexados são distintas;
* menos grupos indexados que slots (o kernel mantém carga ≤ 1/2).

Resultados: a sondagem (`probeN`) acha o grupo da chave se ele existe, senão para no primeiro
slot vazio do caminho (`probe_found`, `probe_absent`); ocupar esse slot preserva o invariante
(`inv_insert`). O argumento de que sempre há slot vazio é a casa dos pombos
(`exists_empty`). -/

namespace Tabulean.HashInv

/-- Sondagem linear: para no slot vazio ou no slot cujo grupo tem a chave `k`. -/
def probeN (M : Nat) (S : Nat → Nat) (G : Nat → UInt64) (k : UInt64) : Nat → Nat → Nat
  | q, 0 => q
  | q, f + 1 => if S q = 0 then q else if G (S q - 1) = k then q else probeN M S G k ((q + 1) % M) f

theorem mod_lt2 (M a : Nat) (ha : a < 2 * M) : a % M = if a < M then a else a - M := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mod_inj (M h d1 d2 : Nat) (hh : h < M) (h1 : d1 < M) (h2 : d2 < M)
    (e : (h + d1) % M = (h + d2) % M) : d1 = d2 := by
  rw [mod_lt2 M _ (by omega), mod_lt2 M _ (by omega)] at e
  split at e <;> split at e <;> omega

theorem step_mod (M q d : Nat) : ((q + 1) % M + d) % M = (q + (d + 1)) % M := by
  rw [Nat.mod_add_mod]; congr 1; omega

theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    have ha := (List.nodup_cons.mp hl).1
    refine ⟨?_, ih (List.nodup_cons.mp hl).2 (fun x hx y hy e => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) e)⟩
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    have := hf a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) e.symm
    subst this; exact ha hy

structure Inv (M : Nat) (S : Nat → Nat) (G : Nat → UInt64) (P : Nat → Bool) (hash : UInt64 → Nat)
    (ng : Nat) : Prop where
  hash_lt : ∀ k, hash k < M
  slot_ok : ∀ q < M, S q ≠ 0 → S q - 1 < ng ∧ P (S q - 1) = true
  placed : ∀ j < ng, P j = true →
    ∃ d < M, S ((hash (G j) + d) % M) = j + 1 ∧ ∀ d' < d, S ((hash (G j) + d') % M) ≠ 0
  inj : ∀ q1 < M, ∀ q2 < M, S q1 = S q2 → S q1 ≠ 0 → q1 = q2
  keys : ∀ j1 < ng, ∀ j2 < ng, P j1 = true → P j2 = true → G j1 = G j2 → j1 = j2
  load : ((List.range ng).filter P).length < M

variable {M : Nat} {S : Nat → Nat} {G : Nat → UInt64} {P : Nat → Bool} {hash : UInt64 → Nat} {ng : Nat}

theorem Inv.pos (I : Inv M S G P hash ng) : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) I.load

/-- Casa dos pombos: há slot vazio em qualquer volta completa. -/
theorem Inv.exists_empty (I : Inv M S G P hash ng) (h0 : Nat) (hh : h0 < M) :
    ∃ d < M, S ((h0 + d) % M) = 0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ d < M, S ((h0 + d) % M) ≠ 0 := fun d hd e => hno ⟨d, hd, e⟩
  let L := (List.range M).map fun d => S ((h0 + d) % M) - 1
  have hpos := I.pos
  have hnd : L.Nodup := by
    apply nodup_map_of_inj _ _ List.nodup_range
    intro x hx y hy e
    simp only [List.mem_range] at hx hy
    have hx' := hall x hx
    have hy' := hall y hy
    have e' : S ((h0 + x) % M) = S ((h0 + y) % M) := by omega
    have := I.inj _ (Nat.mod_lt _ hpos) _ (Nat.mod_lt _ hpos) e' hx'
    exact mod_inj M h0 x y hh hx hy this
  have hsub : L ⊆ (List.range ng).filter P := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    simp only [List.mem_range] at hd
    have := I.slot_ok _ (Nat.mod_lt _ hpos) (hall d hd)
    simp [List.mem_filter, this.1, this.2]
  have := hnd.length_le_of_subset hsub
  simp only [L, List.length_map, List.length_range] at this
  exact absurd I.load (by omega)

/-- A sondagem para no primeiro slot vazio, se os ocupados no caminho não têm a chave. -/
theorem probe_first (k : UInt64) (hM : 0 < M) :
    ∀ (f q : Nat), q < M → (∃ d < f, S ((q + d) % M) = 0) →
      (∀ d < f, S ((q + d) % M) ≠ 0 → G (S ((q + d) % M) - 1) ≠ k) →
      ∃ d < f, probeN M S G k q f = (q + d) % M ∧ S ((q + d) % M) = 0 ∧ ∀ d' < d, S ((q + d') % M) ≠ 0 := by
  intro f
  induction f with
  | zero => intro q _ hz; obtain ⟨d, hd, _⟩ := hz; omega
  | succ f ih =>
    intro q hq hz hne
    have hq0 : (q + 0) % M = q := by simpa using Nat.mod_eq_of_lt hq
    by_cases h0 : S q = 0
    · exact ⟨0, by omega, by simp [probeN, h0, Nat.mod_eq_of_lt hq], by rw [hq0]; exact h0, fun d' hd' => by omega⟩
    · have hk : G (S q - 1) ≠ k := by have := hne 0 (by omega); rw [hq0] at this; exact this h0
      have hp : probeN M S G k q (f + 1) = probeN M S G k ((q + 1) % M) f := by
        simp [probeN, h0, hk]
      obtain ⟨d, hd, hSd⟩ := hz
      have hd0 : d ≠ 0 := by intro e; subst e; rw [hq0] at hSd; exact h0 hSd
      obtain ⟨d'', hd'', hr, hS, hpre⟩ := ih ((q + 1) % M) (Nat.mod_lt _ hM)
        ⟨d - 1, by omega, by rw [step_mod]; rwa [show d - 1 + 1 = d by omega]⟩
        (fun e he hS => by rw [step_mod] at hS ⊢; exact hne (e + 1) (by omega) hS)
      refine ⟨d'' + 1, by omega, ?_, ?_, ?_⟩
      · rw [hp, hr, step_mod]
      · rw [← step_mod]; exact hS
      · intro d' hd'
        cases d' with
        | zero => rw [hq0]; exact h0
        | succ e => rw [← step_mod]; exact hpre e (by omega)

/-- A sondagem para no slot `d` quando os anteriores são ocupados por outras chaves. -/
theorem probe_hit (k : UInt64) (hM : 0 < M) :
    ∀ (f q d : Nat), q < M → d < f → S ((q + d) % M) ≠ 0 → G (S ((q + d) % M) - 1) = k →
      (∀ d' < d, S ((q + d') % M) ≠ 0 ∧ G (S ((q + d') % M) - 1) ≠ k) →
      probeN M S G k q f = (q + d) % M := by
  intro f
  induction f with
  | zero => intro q d _ hd; omega
  | succ f ih =>
    intro q d hq hd hS hG hpre
    have hq0 : (q + 0) % M = q := by simpa using Nat.mod_eq_of_lt hq
    cases d with
    | zero => rw [hq0] at hS hG ⊢; simp [probeN, hS, hG]
    | succ e =>
      have h0 := hpre 0 (by omega); rw [hq0] at h0
      simp only [probeN, h0.1, h0.2, ite_false]
      rw [show (q + (e + 1)) % M = ((q + 1) % M + e) % M from (step_mod M q e).symm]
      apply ih _ e (Nat.mod_lt _ hM) (by omega)
      · rw [step_mod]; exact hS
      · rw [step_mod]; exact hG
      · intro d' hd'; rw [step_mod]; exact hpre (d' + 1) (by omega)

/-- Chave presente: a sondagem acha o slot do grupo. -/
theorem probe_found (I : Inv M S G P hash ng) (j : Nat) (hj : j < ng) (hP : P j = true) :
    S (probeN M S G (G j) (hash (G j)) M) = j + 1 := by
  have hM := I.pos
  obtain ⟨d, hd, hSd, hpre⟩ := I.placed j hj hP
  have hh := I.hash_lt (G j)
  rw [probe_hit (G j) hM M _ d hh hd (by omega) (by rw [hSd]; rfl) ?_]
  · exact hSd
  · intro d' hd'
    refine ⟨hpre d' hd', ?_⟩
    intro e
    have hne := hpre d' hd'
    have ok := I.slot_ok _ (Nat.mod_lt _ hM) hne
    have := I.keys _ ok.1 j hj ok.2 hP e
    -- o slot `d'` guarda o grupo `j`, que está no slot `d`: absurdo pela injetividade
    have hval : S ((hash (G j) + d') % M) = S ((hash (G j) + d) % M) := by rw [hSd]; omega
    have := I.inj _ (Nat.mod_lt _ hM) _ (Nat.mod_lt _ hM) hval hne
    have := mod_inj M _ _ _ hh (by omega) hd this
    omega

/-- Chave ausente: a sondagem para no primeiro slot vazio do caminho. -/
theorem probe_absent (I : Inv M S G P hash ng) (k : UInt64)
    (habs : ∀ j < ng, P j = true → G j ≠ k) :
    ∃ d < M, probeN M S G k (hash k) M = (hash k + d) % M ∧ S ((hash k + d) % M) = 0 ∧
      ∀ d' < d, S ((hash k + d') % M) ≠ 0 := by
  have hM := I.pos
  have hh := I.hash_lt k
  apply probe_first k hM M _ hh (I.exists_empty _ hh)
  intro d _ hne
  have ok := I.slot_ok _ (Nat.mod_lt _ hM) hne
  exact habs _ ok.1 ok.2

/-- Tabela vazia. -/
theorem inv_empty (hM : 0 < M) (hl : ∀ k, hash k < M) (G : Nat → UInt64) (ng : Nat) :
    Inv M (fun _ => 0) G (fun _ => false) hash ng where
  hash_lt := hl
  slot_ok := fun _ _ h => absurd rfl h
  placed := fun _ _ h => by cases h
  inj := fun _ _ _ _ _ h => absurd rfl h
  keys := fun _ _ _ _ h => by cases h
  load := by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]; exact hM

/-- Mudar chaves de grupos não indexados (ou não mudar nenhuma) preserva o invariante. -/
theorem Inv.congr (I : Inv M S G P hash ng) {G' : Nat → UInt64} (hG : ∀ j < ng, P j = true → G' j = G j) :
    Inv M S G' P hash ng where
  hash_lt := I.hash_lt
  slot_ok := I.slot_ok
  placed := fun j hj hP => by rw [hG j hj hP]; exact I.placed j hj hP
  inj := I.inj
  keys := fun j1 h1 j2 h2 p1 p2 e => I.keys j1 h1 j2 h2 p1 p2 (by rw [← hG j1 h1 p1, ← hG j2 h2 p2]; exact e)
  load := I.load

/-- Um grupo a mais, não indexado (o kernel acrescenta e depois indexa, ou é o grupo nulo). -/
theorem Inv.extend (I : Inv M S G P hash ng) {G' : Nat → UInt64} {P' : Nat → Bool}
    (hG : ∀ j < ng, G' j = G j) (hP : ∀ j < ng, P' j = P j) (hn : P' ng = false) :
    Inv M S G' P' hash (ng + 1) where
  hash_lt := I.hash_lt
  slot_ok := fun q hq h => by
    have := I.slot_ok q hq h
    exact ⟨by omega, by rw [hP _ this.1]; exact this.2⟩
  placed := fun j hj hPj => by
    have hj' : j < ng := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h
      · subst h; rw [hn] at hPj; cases hPj
    rw [hG j hj']; exact I.placed j hj' (by rw [← hP j hj']; exact hPj)
  inj := I.inj
  keys := fun j1 h1 j2 h2 p1 p2 e => by
    have h1' : j1 < ng := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact h
      · subst h; rw [hn] at p1; cases p1
    have h2' : j2 < ng := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact h
      · subst h; rw [hn] at p2; cases p2
    rw [hP _ h1'] at p1; rw [hP _ h2'] at p2; rw [hG _ h1', hG _ h2'] at e
    exact I.keys j1 h1' j2 h2' p1 p2 e
  load := by
    rw [List.range_succ, List.filter_append]
    simp only [List.filter_cons, hn, List.filter_nil, Bool.false_eq_true, ite_false, List.append_nil]
    rw [List.filter_congr (fun j hj => hP j (List.mem_range.mp hj))]
    exact I.load

/-- Indexar o grupo `j0` no slot vazio onde a sondagem da sua chave parou. -/
theorem Inv.insert (I : Inv M S G P hash ng) (j0 : Nat) (hj0 : j0 < ng) (hP0 : P j0 = false)
    (habs : ∀ j < ng, P j = true → G j ≠ G j0)
    (hload : ((List.range ng).filter (fun j => if j = j0 then true else P j)).length < M) :
    let q := probeN M S G (G j0) (hash (G j0)) M
    Inv M (fun p => if p = q then j0 + 1 else S p) G (fun j => if j = j0 then true else P j) hash ng := by
  intro q
  have hM := I.pos
  have hh := I.hash_lt (G j0)
  obtain ⟨d, hd, hq0, hS0, hpre⟩ := probe_absent I (G j0) habs
  have hq : q = (hash (G j0) + d) % M := hq0
  have hqM : q < M := by rw [hq]; exact Nat.mod_lt _ hM
  -- slots ocupados de antes têm valor ≤ ng, logo ≠ j0 + 1 (j0 não estava indexado)
  have hold : ∀ p < M, S p ≠ 0 → S p ≠ j0 + 1 := by
    intro p hp hne e
    have := I.slot_ok p hp hne
    rw [e] at this; simp at this; rw [hP0] at this; cases this.2
  refine ⟨I.hash_lt, ?_, ?_, ?_, ?_, hload⟩
  · intro p hp hne
    by_cases e : p = q
    · simp [e, hj0]
    · simp only [e, ite_false] at hne ⊢
      have := I.slot_ok p hp hne
      refine ⟨this.1, ?_⟩
      by_cases e2 : S p - 1 = j0
      · simp [e2]
      · simp [e2, this.2]
  · intro j hj hPj
    by_cases e : j = j0
    · subst e
      refine ⟨d, hd, by simp [hq], ?_⟩
      intro d' hd'
      have hne := hpre d' hd'
      have : (hash (G j) + d') % M ≠ q := by
        rw [hq]; intro e; have := mod_inj M _ _ _ hh (by omega) hd e; omega
      simp [this, hne]
    · simp only [e, ite_false] at hPj
      obtain ⟨d1, hd1, hS1, hpre1⟩ := I.placed j hj hPj
      refine ⟨d1, hd1, ?_, ?_⟩
      · have : (hash (G j) + d1) % M ≠ q := by
          intro e2; rw [e2, hq] at hS1; rw [hS1] at hS0; simp at hS0
        simp [this, hS1]
      · intro d' hd'
        have hne := hpre1 d' hd'
        by_cases e2 : (hash (G j) + d') % M = q
        · simp [e2]
        · simp [e2, hne]
  · intro q1 h1 q2 h2 e hne
    by_cases e1 : q1 = q <;> by_cases e2 : q2 = q
    · rw [e1, e2]
    · simp only [e1, e2, ite_true, ite_false] at e hne
      have hz : S q2 ≠ 0 := by omega
      exact absurd e.symm (hold q2 h2 hz)
    · simp only [e1, e2, ite_true, ite_false] at e hne
      exact absurd e (hold q1 h1 hne)
    · simp only [e1, e2, ite_false] at e hne
      exact I.inj q1 h1 q2 h2 e hne
  · intro j1 h1 j2 h2 p1 p2 e
    by_cases e1 : j1 = j0 <;> by_cases e2 : j2 = j0
    · rw [e1, e2]
    · simp only [e2, ite_false] at p2; subst e1
      exact absurd e.symm (habs j2 h2 p2)
    · simp only [e1, ite_false] at p1; subst e2
      exact absurd e (habs j1 h1 p1)
    · simp only [e1, e2, ite_false] at p1 p2
      exact I.keys j1 h1 j2 h2 p1 p2 e

end Tabulean.HashInv
