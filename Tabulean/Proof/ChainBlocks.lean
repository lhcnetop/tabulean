import Tabulean.Proof.Chain
import Tabulean.Compute.Cells

/-! # 1ª ocorrência em blocos de linhas

Em `Chain.firsts`, cada tarefa lê todas as linhas e cuida de uma parte dos hashes: com mais tarefas do que threads, as linhas são
relidas muitas vezes. Aqui cada tarefa lê só o seu bloco e acha as linhas que são novas dentro dele. As que sobram são poucas quando
há muita repetição, e uma passada por elas, em ordem, dá o resultado. Uma amostra diz se vale a pena: com quase todas as linhas
diferentes, sobrariam quase todas, e `firsts` é melhor. A escolha só afeta o tempo (`firstsB_spec`). -/

namespace Tabulean
open Raw

namespace Chain

/-- Das linhas `row 0, row 1, …`, as que não são iguais a nenhuma anterior. -/
@[specialize] def firstsOf {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) (m : Nat) (row : Fin m → Fin n) : Array (Fin n) :=
  if h : m < 2 ^ 32 then
    let M := buckets m
    (firstsGo (fun k => hash (row k)) (fun _ => true) (fun a b => same (row a) (row b)) (USize.ofNat (M - 1)) (USize.ofNat m)
      (Nat.le_of_eq (toNat_ofNat_lt (Nat.lt_of_lt_of_le h USize.le_size))) 0 (zeros32 M) #[] #[]).map row
  else (DataFrame.selIdx m (isFirst fun a b => same (row a) (row b))).map row

/-- A linha `k` do bloco `t` de `T`. -/
@[inline] def blockRow {n : Nat} (T : Nat) (t : Fin T) (k : Fin (cut n T (t.val + 1) - cut n T t.val)) : Fin n :=
  ⟨cut n T t.val + k.val, by have := k.isLt; have := Cells.cut_le (n := n) T (t.val + 1) t.isLt; omega⟩

/-- As linhas que são novas dentro do seu bloco, em ordem. -/
@[specialize] def locals {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) (T : Nat) : Array (Fin n) :=
  parCombine T (fun t => firstsOf hash same _ (blockRow T t)) (· ++ ·) #[] T

/-- A linha `k` de uma amostra de `m`: um lugar qualquer do trecho `k` de `m`, porque a distância fixa engana com dados periódicos. -/
@[inline] def sampleRow {n m : Nat} (hm : m ≤ n) (k : Fin m) : Fin n :=
  ⟨k.val * (n / m) + (mix (UInt64.ofNat k.val)).toNat % (n / m), by
    have h1 : (k.val + 1) * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right _ k.isLt
    have h2 := Nat.mul_div_le n m
    rw [Nat.succ_mul] at h1
    have := Nat.mod_lt (mix (UInt64.ofNat k.val)).toNat (Nat.div_pos hm (by have := k.isLt; omega))
    omega⟩

/-- Numa amostra de 4096 linhas, quantas são diferentes? -/
@[specialize] def sample {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) : Nat :=
  (firstsOf hash same (min n 4096) (sampleRow (Nat.min_le_left ..))).size

/-- `firsts`, por blocos de linhas se há muita repetição. -/
@[specialize] def firstsB {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) (h : n < USize.size) (T : Nat) : Array (Fin n) :=
  if T ≤ 1 ∨ 7 * min n 4096 < 8 * sample hash same then firsts hash same h T
  else
    let c := locals hash same (min T 1024)
    if c.size ≤ n / 16 then firstsOf hash same c.size (fun k => c[k]) else firsts hash same h T

section
variable {n : Nat} {hash : Fin n → UInt64} {same : Fin n → Fin n → Bool}

theorem toList_firstsOf (S : Equiv hash same) (m : Nat) (row : Fin m → Fin n) :
    (firstsOf hash same m row).toList = ((List.finRange m).filter (isFirst fun a b => same (row a) (row b))).map row := by
  have e : firstsOf hash same m row = (DataFrame.selIdx m (isFirst fun a b => same (row a) (row b))).map row := by
    unfold firstsOf
    split
    · rename_i h
      simp only
      rw [firstsGo_full (hash := fun k => hash (row k)) (same := fun a b => same (row a) (row b))
        ⟨fun _ => S.refl _, fun _ _ => S.symm _ _, fun _ _ _ => S.trans _ _ _, fun _ _ => S.hash_eq _ _⟩ (fun _ => true)
        (fun _ _ _ => rfl) _ (buckets_pos m) (buckets_lt m) h (Nat.lt_of_lt_of_le h USize.le_size)]
      simp
    · rfl
  rw [e, Array.toList_map, DataFrame.selIdx, Array.toList_filter]
  simp [Array.finRange, List.finRange]

theorem mem_firstsOf (S : Equiv hash same) {m : Nat} {row : Fin m → Fin n} {x : Fin n} :
    x ∈ firstsOf hash same m row ↔ ∃ k, (∀ r : Fin m, r.val < k.val → same (row r) (row k) = false) ∧ row k = x := by
  rw [← Array.mem_toList_iff, toList_firstsOf S]
  simp [isFirst_iff]

/-- Se as linhas lidas estão em ordem, as que saem também estão. -/
theorem sorted_firstsOf (S : Equiv hash same) {m : Nat} {row : Fin m → Fin n} (hr : ∀ a b : Fin m, a.val < b.val → (row a).val < (row b).val) :
    (firstsOf hash same m row).toList.Pairwise (·.val < ·.val) := by
  rw [toList_firstsOf S, List.pairwise_map]
  refine List.Pairwise.filter _ (List.Pairwise.imp (fun {a b} h => hr a b h) ?_)
  exact List.pairwise_lt_finRange m

/-- Uma 1ª ocorrência que está entre as linhas lidas sai. -/
theorem first_mem_firstsOf (S : Equiv hash same) {m : Nat} {row : Fin m → Fin n} (hr : ∀ a b : Fin m, a.val < b.val → (row a).val < (row b).val)
    (k : Fin m) (hf : isFirst same (row k) = true) : row k ∈ firstsOf hash same m row :=
  (mem_firstsOf S).mpr ⟨k, fun r h => (isFirst_iff _ _).mp hf _ (hr r k h), rfl⟩

theorem eq_of_sorted : ∀ {l l' : List (Fin n)}, l.Pairwise (·.val < ·.val) → l'.Pairwise (·.val < ·.val) → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], x :: _, _, _, h => absurd ((h x).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: _, [], _, _, h => absurd ((h x).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: l, y :: l', h1, h2, h => by
    have a1 := List.pairwise_cons.mp h1
    have a2 := List.pairwise_cons.mp h2
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_self ..)) with e | e
      · exact e
      rcases List.mem_cons.mp ((h y).mpr (List.mem_cons_self ..)) with e' | e'
      · exact e'.symm
      have := a2.1 _ e; have := a1.1 _ e'; omega
    subst e
    congr 1
    refine eq_of_sorted a1.2 a2.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (a1.1 _ hz) (Nat.lt_irrefl _)
      · exact e
    · rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem _ hz)) with e | e
      · subst e; exact absurd (a2.1 _ hz) (Nat.lt_irrefl _)
      · exact e

/-- Se as linhas lidas estão em ordem e têm todas as 1ªs ocorrências, saem exatamente as 1ªs ocorrências. -/
theorem firstsOf_eq (S : Equiv hash same) (c : Array (Fin n)) (hs : c.toList.Pairwise (·.val < ·.val))
    (hc : ∀ i, isFirst same i = true → i ∈ c) : firstsOf hash same c.size (fun k => c[k]) = DataFrame.selIdx n (isFirst same) := by
  have hr : ∀ a b : Fin c.size, a.val < b.val → (c[a]).val < (c[b]).val := fun a b h => by
    have := List.pairwise_iff_getElem.mp hs a.val b.val (by simp) (by simp) h
    simpa using this
  apply Array.toList_inj.mp
  refine eq_of_sorted (sorted_firstsOf S hr) ?_ fun x => ?_
  · rw [DataFrame.selIdx, Array.toList_filter]
    refine List.Pairwise.filter _ ?_
    simpa [Array.finRange, List.finRange, Fin.lt_def] using List.pairwise_lt_finRange n
  · rw [Array.mem_toList_iff, Array.mem_toList_iff, mem_selIdx]
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := (mem_firstsOf S).mp hx
      rw [isFirst_iff]
      intro r hrk
      cases e : same r c[k] with
      | false => rfl
      | true =>
        obtain ⟨q, h1, h2, h3⟩ := S.exists_first r
        obtain ⟨j, hj, hq⟩ := Array.mem_iff_getElem.mp (hc q h3)
        have hjk : j < k.val := by
          rcases Nat.lt_or_ge j k.val with h | h
          · exact h
          · exfalso
            rcases Nat.eq_or_lt_of_le h with e' | e'
            · subst e'; have : (c[k]).val = q.val := congrArg Fin.val hq; omega
            · have h5 : (c[k]).val < c[j].val := hr k ⟨j, hj⟩ e'; rw [hq] at h5; omega
        have := hk ⟨j, hj⟩ hjk
        rw [show c[(⟨j, hj⟩ : Fin c.size)] = q from hq, S.trans _ _ _ h2 e] at this
        cases this
    · intro hf
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (hc x hf)
      exact first_mem_firstsOf S (row := fun k : Fin c.size => c[k]) hr ⟨j, hj⟩ hf

theorem toList_locals (T : Nat) : (locals hash same T).toList = (List.finRange T).flatMap fun t => (firstsOf hash same _ (blockRow T t)).toList := by
  unfold locals
  rw [parCombine_eq, foldR_full]
  suffices ∀ (l : List (Fin T)) (a : Array (Fin n)), (l.foldl (fun acc b => acc ++ firstsOf hash same _ (blockRow T b)) a).toList =
      a.toList ++ l.flatMap fun t => (firstsOf hash same _ (blockRow T t)).toList by simpa using this (List.finRange T) #[]
  intro l
  induction l with
  | nil => intro a; simp
  | cons t l ih => intro a; rw [List.foldl_cons, ih]; simp

theorem locals_spec (S : Equiv hash same) (T : Nat) (hT : 0 < T) :
    (locals hash same T).toList.Pairwise (·.val < ·.val) ∧ ∀ i, isFirst same i = true → i ∈ locals hash same T := by
  have hr : ∀ t : Fin T, ∀ a b : Fin (cut n T (t.val + 1) - cut n T t.val), a.val < b.val → (blockRow T t a).val < (blockRow T t b).val :=
    fun t a b h => Nat.add_lt_add_left h _
  rw [toList_locals]
  constructor
  · rw [List.pairwise_flatMap]
    refine ⟨fun t _ => sorted_firstsOf S (hr t), ?_⟩
    refine List.Pairwise.imp ?_ (List.pairwise_lt_finRange T)
    intro a b hab x hx y hy
    obtain ⟨k, _, rfl⟩ := (mem_firstsOf S).mp (Array.mem_toList_iff.mp hx)
    obtain ⟨j, _, rfl⟩ := (mem_firstsOf S).mp (Array.mem_toList_iff.mp hy)
    have h1 := k.isLt
    have h2 : cut n T (a.val + 1) ≤ cut n T b.val := by
      unfold cut; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hab)
    show cut n T a.val + k.val < cut n T b.val + j.val
    omega
  · intro i hf
    rw [← Array.mem_toList_iff, toList_locals, List.mem_flatMap]
    have key : ∀ m, m ≤ T → i.val < cut n T m → ∃ t : Fin T, cut n T t.val ≤ i.val ∧ i.val < cut n T (t.val + 1) := by
      intro m
      induction m with
      | zero => intro _ h; simp [cut] at h
      | succ m ih =>
        intro hm h
        rcases Nat.lt_or_ge i.val (cut n T m) with h' | h'
        · exact ih (by omega) h'
        · exact ⟨⟨m, by omega⟩, h', h⟩
    obtain ⟨t, h1, h2⟩ := key T (Nat.le_refl _) (by rw [show cut n T T = n by unfold cut; exact Nat.mul_div_cancel_left _ hT]; exact i.isLt)
    have e : blockRow T t ⟨i.val - cut n T t.val, by omega⟩ = i := Fin.ext (by show cut n T t.val + (i.val - cut n T t.val) = i.val; omega)
    refine ⟨t, List.mem_finRange _, Array.mem_toList_iff.mpr ?_⟩
    have := first_mem_firstsOf S (hr t) ⟨i.val - cut n T t.val, by omega⟩ (by rw [e]; exact hf)
    rwa [e] at this

/-- **`firstsB` são as linhas que são 1ª ocorrência, em ordem**, qualquer que seja o número de tarefas. -/
theorem firstsB_spec (S : Equiv hash same) (hn32 : n < 2 ^ 32) (hn : n < USize.size) (T : Nat) :
    firstsB hash same hn T = DataFrame.selIdx n (isFirst same) := by
  unfold firstsB
  split
  · exact firsts_spec S hn32 hn T
  · simp only
    split
    · obtain ⟨h1, h2⟩ := locals_spec S (min T 1024) (by omega)
      exact firstsOf_eq S _ h1 h2
    · exact firsts_spec S hn32 hn T

end
end Chain
end Tabulean
