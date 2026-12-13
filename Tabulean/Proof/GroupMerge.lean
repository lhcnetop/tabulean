import Tabulean.Api.GroupSpec

/-! # Fusão abstrata de tabelas de grupos

O kernel `groupAgg` funde a tabela de cada bloco na global: para cada grupo do bloco, se a
chave já existe na global os agregados são combinados no lugar, senão o grupo é acrescentado
no fim. Aqui isso é `mergeAbs`, sobre listas `chave × agregado`, e `mergeAbs_map` diz o que
sai quando as duas tabelas estão na forma "lista de chaves distintas ↦ função". -/

namespace Tabulean.GroupMerge

variable {K A : Type} [BEq K] [LawfulBEq K]

/-- Funde a entrada `(k, a)`: combina no grupo `k` se existir, senão acrescenta `lift a`. -/
def mergeOne (comb : A → A → A) (lift : A → A) (k : K) (a : A) : List (K × A) → List (K × A)
  | [] => [(k, lift a)]
  | (k', b) :: t => if k' == k then (k', comb b a) :: t else (k', b) :: mergeOne comb lift k a t

/-- Funde a tabela `L` (em ordem) na tabela `G`. -/
def mergeAbs (comb : A → A → A) (lift : A → A) (G L : List (K × A)) : List (K × A) :=
  L.foldl (fun G e => mergeOne comb lift e.1 e.2 G) G

theorem mergeOne_map (comb : A → A → A) (lift : A → A) (KG : List K) (g : K → A) (hKG : KG.Nodup)
    (k : K) (a : A) :
    mergeOne comb lift k a (KG.map fun k' => (k', g k')) =
      if KG.contains k then KG.map (fun k' => (k', if k' == k then comb (g k') a else g k'))
      else KG.map (fun k' => (k', g k')) ++ [(k, lift a)] := by
  induction KG with
  | nil => simp [mergeOne]
  | cons d D ih =>
    have hd : d ∉ D := (List.nodup_cons.mp hKG).1
    simp only [List.map_cons, mergeOne]
    by_cases e : d = k
    · subst e
      have hm : ∀ k' ∈ D, (k' == d) = false := by
        intro k' hk'; simp only [beq_eq_false_iff_ne]; intro h; subst h; exact hd hk'
      simp only [beq_self_eq_true, ite_true, List.contains_cons, Bool.true_or, List.cons.injEq, true_and]
      exact (List.map_congr_left (fun k' hk' => by simp [hm k' hk'])).symm
    · have e' : (d == k) = false := by simpa using e
      simp only [e', Bool.false_eq_true, ite_false, List.contains_cons]
      rw [ih (List.nodup_cons.mp hKG).2]
      by_cases hk : k ∈ D
      · simp [hk]
      · simp [hk, Ne.symm e]

/-- Combinação pontual do resultado da fusão. -/
def combAt (comb : A → A → A) (lift : A → A) (KG KL : List K) (g l : K → A) (k : K) : A :=
  if KG.contains k then (if KL.contains k then comb (g k) (l k) else g k) else lift (l k)

theorem mergeAbs_map (comb : A → A → A) (lift : A → A) (KG KL : List K) (g l : K → A)
    (hKG : KG.Nodup) (hKL : KL.Nodup) :
    mergeAbs comb lift (KG.map fun k => (k, g k)) (KL.map fun k => (k, l k)) =
      (KG ++ KL.filter (fun k => !KG.contains k)).map fun k => (k, combAt comb lift KG KL g l k) := by
  induction KL generalizing KG g with
  | nil =>
    simp only [mergeAbs, List.map_nil, List.foldl_nil, List.filter_nil, List.append_nil]
    apply List.map_congr_left; intro k hk
    simp [combAt, hk]
  | cons k0 KL ih =>
    have hk0 : k0 ∉ KL := (List.nodup_cons.mp hKL).1
    have hKL' := (List.nodup_cons.mp hKL).2
    simp only [mergeAbs, List.map_cons, List.foldl_cons]
    rw [mergeOne_map comb lift KG g hKG]
    by_cases hin : k0 ∈ KG
    · have hc : KG.contains k0 = true := List.contains_iff_mem.mpr hin
      simp only [hc, ite_true]
      have := ih KG (fun k' => if k' == k0 then comb (g k') (l k0) else g k') hKG hKL'
      simp only [mergeAbs] at this
      rw [this]
      have hf : (k0 :: KL).filter (fun k => !KG.contains k) = KL.filter (fun k => !KG.contains k) := by
        simp [hin]
      rw [hf]
      apply List.map_congr_left; intro k _
      simp only [Prod.mk.injEq, true_and, combAt, List.contains_cons]
      by_cases e : k = k0
      · subst e
        simp [hin, hk0]
      · have e' : (k == k0) = false := by simpa using e
        simp [e']
    · have hc : KG.contains k0 = false := by simpa [List.contains_iff_mem] using hin
      simp only [hc, Bool.false_eq_true, ite_false]
      have hKG2 : (KG ++ [k0]).Nodup := by
        rw [List.nodup_append]; refine ⟨hKG, by simp, ?_⟩
        intro x hx y hy; simp at hy; subst hy; intro e; subst e; exact hin hx
      have := ih (KG ++ [k0]) (fun k' => if k' == k0 then lift (l k0) else g k') hKG2 hKL'
      simp only [mergeAbs] at this
      have hG : KG.map (fun k' => (k', g k')) ++ [(k0, lift (l k0))] =
          (KG ++ [k0]).map (fun k' => (k', if k' == k0 then lift (l k0) else g k')) := by
        simp only [List.map_append, List.map_cons, List.map_nil, beq_self_eq_true, ite_true]
        congr 1
        apply List.map_congr_left; intro k hk
        have : (k == k0) = false := by simp only [beq_eq_false_iff_ne]; intro e; subst e; exact hin hk
        simp [this]
      rw [hG, this]
      have hf : KL.filter (fun k => !(KG ++ [k0]).contains k) = KL.filter (fun k => !KG.contains k) := by
        apply List.filter_congr; intro k hk
        have : k ≠ k0 := by intro e; subst e; exact hk0 hk
        simp [this]
      rw [hf]
      simp only [List.filter_cons, hc, Bool.not_false, ite_true, List.append_assoc, List.singleton_append]
      apply List.map_congr_left; intro k _
      simp only [Prod.mk.injEq, true_and, combAt, List.contains_append, List.contains_cons,
        List.contains_nil, Bool.or_false]
      by_cases e : k = k0
      · subst e
        simp [hin, hk0]
      · have e' : (k == k0) = false := by simpa using e
        simp [e']

end Tabulean.GroupMerge
