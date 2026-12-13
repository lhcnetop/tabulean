import Tabulean.Api.AggCore

/-! # Caracterização de `groupList`

Primeiro degrau da prova de que o kernel `groupAgg` (tabelas por bloco fundidas em ordem)
implementa `group_by().agg()` da API. Aqui só listas: com chaves de igualdade lícita,

  `groupList key xs = (distinct (xs.map key)).map fun k => (k, xs.filter (key · == k))`

ou seja, as chaves saem na ordem da 1ª ocorrência e cada grupo é o filtro das linhas da chave.
O kernel será provado contra esta forma (que não fala de "onde" o grupo está na tabela). -/

namespace Tabulean

/-- Indução pelo fim da lista. -/
theorem list_revInd {β : Type} {P : List β → Prop} (h0 : P []) (h1 : ∀ l a, P l → P (l ++ [a]))
    (l : List β) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => simpa using h0
  | cons a r ih => simpa using h1 _ a ih

section
variable {K α : Type} [BEq K] [LawfulBEq K]

theorem distinct_append_single (l : List K) (a : K) :
    distinct (l ++ [a]) = if (distinct l).contains a then distinct l else distinct l ++ [a] := by
  simp [distinct, List.foldl_append]

theorem mem_distinct (l : List K) (a : K) : a ∈ distinct l ↔ a ∈ l := by
  induction l using list_revInd with
  | h0 => simp [distinct]
  | h1 l b ih =>
    rw [distinct_append_single]
    split
    · rename_i h
      simp only [List.mem_append, List.mem_singleton, ← ih]
      constructor
      · exact Or.inl
      · rintro (h' | rfl)
        · exact h'
        · exact List.contains_iff_mem.mp h
    · simp [ih]

theorem nodup_distinct (l : List K) : (distinct l).Nodup := by
  induction l using list_revInd with
  | h0 => simp [distinct]
  | h1 l b ih =>
    rw [distinct_append_single]
    split
    · exact ih
    · rename_i h
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro e; subst e
      exact h (List.contains_iff_mem.mpr hx)

/-- `addTo` sobre uma tabela "chave ↦ filtro" sem chaves repetidas. -/
theorem addTo_map (k : K) (x : α) (D : List K) (F : K → List α) (hD : D.Nodup) :
    addTo k x (D.map fun k' => (k', F k')) =
      if D.contains k then D.map (fun k' => (k', F k' ++ if k' == k then [x] else []))
      else D.map (fun k' => (k', F k')) ++ [(k, [x])] := by
  induction D with
  | nil => simp [addTo]
  | cons d D ih =>
    have hd : d ∉ D := (List.nodup_cons.mp hD).1
    simp only [List.map_cons, addTo]
    by_cases e : d = k
    · subst e
      have hm : ∀ k' ∈ D, (k' == d) = false := by
        intro k' hk'; simp only [beq_eq_false_iff_ne]; intro h; subst h; exact hd hk'
      simp only [beq_self_eq_true, ite_true, List.contains_cons, Bool.true_or, List.cons.injEq,
        true_and]
      exact (List.map_congr_left (fun k' hk' => by simp [hm k' hk'])).symm
    · have e' : (d == k) = false := by simpa using e
      simp only [e', Bool.false_eq_true, ite_false, List.contains_cons, List.append_nil]
      rw [ih (List.nodup_cons.mp hD).2]
      by_cases hk : k ∈ D
      · simp [hk]
      · simp [hk, Ne.symm e]

theorem groupList_eq (key : α → K) (xs : List α) :
    groupList key xs = (distinct (xs.map key)).map fun k => (k, xs.filter (key · == k)) := by
  induction xs using list_revInd with
  | h0 => simp [groupList, distinct]
  | h1 xs x ih =>
    have hg : groupList key (xs ++ [x]) = addTo (key x) x (groupList key xs) := by
      simp [groupList, List.foldl_append]
    rw [hg, ih, addTo_map _ _ _ _ (nodup_distinct _), List.map_append, List.map_cons, List.map_nil,
      distinct_append_single]
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    split
    · apply List.map_congr_left; intro k _
      by_cases e : k = key x
      · subst e; simp
      · have : (key x == k) = false := by simpa using Ne.symm e
        simp [this, e]
    · rename_i h
      have hno : xs.filter (key · == key x) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy
        simp only [beq_iff_eq]; intro e
        exact h (List.contains_iff_mem.mpr ((mem_distinct _ _).mpr (List.mem_map.mpr ⟨y, hy, e⟩)))
      simp only [List.map_append, List.map_cons, List.map_nil, beq_self_eq_true, ite_true, hno,
        List.nil_append, List.append_cancel_right_eq]
      apply List.map_congr_left; intro k hk
      have : (key x == k) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e
        exact h (List.contains_iff_mem.mpr hk)
      simp [this]

end

end Tabulean
