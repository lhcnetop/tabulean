import Tabulean.Api.GroupSpec
import Std.Data.HashMap.Lemmas

/-! # `groupList` por hash

`groupList` procura o grupo de cada linha percorrendo a lista de grupos: `O(linhas × grupos)`.
`groupListH` guarda a posição de cada grupo numa `Std.HashMap`, indexada por `h x`, qualquer
função que decida a igualdade das chaves. `groupListH_eq`: o resultado é o mesmo.

`groupList_rep` descreve os grupos sem falar da chave: agrupar por duas chaves que decidem a
mesma igualdade dá os mesmos grupos, e a chave de cada um é a da sua primeira linha. -/

namespace Tabulean

section
variable {K L α β : Type} [BEq K]

theorem addTo_map_key [BEq L] (f : K → L) (hf : ∀ a b, (a == b) = (f a == f b)) (k : K) (x : α)
    (gs : List (K × List α)) :
    addTo (f k) x (gs.map fun g => (f g.1, g.2)) = (addTo k x gs).map fun g => (f g.1, g.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨k', ys⟩ := g
    simp only [List.map_cons, addTo, ← hf]
    split <;> simp [ih]

theorem groupList_map_key [BEq L] (f : K → L) (hf : ∀ a b, (a == b) = (f a == f b)) (key : α → K) (xs : List α) :
    groupList (fun x => f (key x)) xs = (groupList key xs).map fun g => (f g.1, g.2) := by
  induction xs using list_revInd with
  | h0 => rfl
  | h1 xs x ih =>
    have e : ∀ {K' : Type} [BEq K'] (key : α → K'),
        groupList key (xs ++ [x]) = addTo (key x) x (groupList key xs) := by
      intro K' _ key; simp [groupList, List.foldl_append]
    rw [e, e, ih, addTo_map_key f hf]

theorem addTo_map_val (g : α → β) (k : K) (x : α) (gs : List (K × List α)) :
    addTo k (g x) (gs.map fun e => (e.1, e.2.map g)) = (addTo k x gs).map fun e => (e.1, e.2.map g) := by
  induction gs with
  | nil => rfl
  | cons e gs ih =>
    obtain ⟨k', ys⟩ := e
    simp only [List.map_cons, addTo]
    split <;> simp [ih]

/-- Agrupar linhas transformadas é transformar as linhas dos grupos. -/
theorem groupList_map_val (g : α → β) (key : β → K) (xs : List α) :
    groupList key (xs.map g) = (groupList (fun x => key (g x)) xs).map fun e => (e.1, e.2.map g) := by
  induction xs using list_revInd with
  | h0 => rfl
  | h1 xs x ih =>
    have e1 : groupList key (xs.map g ++ [g x]) = addTo (key (g x)) (g x) (groupList key (xs.map g)) := by
      simp [groupList, List.foldl_append]
    have e2 : groupList (fun x => key (g x)) (xs ++ [x]) = addTo (key (g x)) x (groupList (fun x => key (g x)) xs) := by
      simp [groupList, List.foldl_append]
    rw [List.map_append, List.map_cons, List.map_nil, e1, e2, ih, addTo_map_val]

theorem head_addTo (x : α) (key : α → K) (gs : List (K × List α))
    (h : ∀ g ∈ gs, ∃ y ys, g.2 = y :: ys ∧ g.1 = key y) :
    ∀ g ∈ addTo (key x) x gs, ∃ y ys, g.2 = y :: ys ∧ g.1 = key y := by
  induction gs with
  | nil => intro g hg; simp [addTo] at hg; subst hg; exact ⟨x, [], rfl, rfl⟩
  | cons e gs ih =>
    obtain ⟨k', zs⟩ := e
    intro g hg
    simp only [addTo] at hg
    have h0 := h (k', zs) (by simp)
    split at hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · obtain ⟨y, ys, e1, e2⟩ := h0
        have e1 : zs = y :: ys := e1
        exact ⟨y, ys ++ [x], by simp [e1], e2⟩
      · exact h g (List.mem_cons_of_mem _ hg)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h0
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) g hg

/-- A chave de um grupo é a da sua primeira linha. -/
theorem head_groupList (key : α → K) (xs : List α) :
    ∀ g ∈ groupList key xs, ∃ y ys, g.2 = y :: ys ∧ g.1 = key y := by
  induction xs using list_revInd with
  | h0 => intro g hg; simp [groupList] at hg
  | h1 xs x ih =>
    have e : groupList key (xs ++ [x]) = addTo (key x) x (groupList key xs) := by
      simp [groupList, List.foldl_append]
    rw [e]; exact head_addTo x key _ ih

/-- **Grupos independem da representação da chave**: se `h` decide a igualdade de `key`, os
dois agrupamentos são imagens dos mesmos grupos `P` (linha representante, linhas). -/
theorem groupList_rep [BEq L] (key : α → K) (h : α → L) (hh : ∀ x y, (key x == key y) = (h x == h y)) (xs : List α) :
    ∃ P : List (α × List α), (∀ p ∈ P, ∃ ys, p.2 = p.1 :: ys) ∧
      groupList key xs = P.map (fun p => (key p.1, p.2)) ∧ groupList h xs = P.map (fun p => (h p.1, p.2)) := by
  let B : BEq α := ⟨fun x y => h x == h y⟩
  refine ⟨@groupList α α B id xs, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, ys, e1, e2⟩ := @head_groupList α α B id xs p hp
    exact ⟨ys, by rw [e1, e2]; rfl⟩
  · exact @groupList_map_key α K α B _ key (fun a b => (hh a b).symm) id xs
  · exact @groupList_map_key α L α B _ h (fun a b => rfl) id xs

end

/-! ## Versão por hash -/

section
variable {K L α : Type} [BEq L] [Hashable L]

@[inline] def hashStep (key : α → K) (h : α → L) (s : Std.HashMap L Nat × Array (K × Array α)) (x : α) :
    Std.HashMap L Nat × Array (K × Array α) :=
  let (m, gs) := s
  let l := h x
  match m[l]? with
  | some i => (m, gs.modify i fun (k, ys) => (k, ys.push x))
  | none => (m.insert l gs.size, gs.push (key x, #[x]))

/-- `groupList key xs`, com a tabela hash indexada por `h`. -/
def groupListH (key : α → K) (h : α → L) (xs : List α) : List (K × List α) :=
  (xs.foldl (hashStep key h) (∅, #[])).2.toList.map fun g => (g.1, g.2.toList)

theorem addTo_hit [BEq K] (k : K) (x : α) (gs : List (K × List α)) (i : Nat) (hi : i < gs.length)
    (h1 : (gs[i].1 == k) = true) (h0 : ∀ j (hj : j < i), (gs[j].1 == k) = false) :
    addTo k x gs = gs.modify i fun g => (g.1, g.2 ++ [x]) := by
  induction gs generalizing i with
  | nil => simp at hi
  | cons g gs ih =>
    obtain ⟨k', ys⟩ := g
    cases i with
    | zero => simp at h1; simp [addTo, h1]
    | succ i =>
      have := h0 0 (by omega)
      simp at this
      simp only [addTo, this, Bool.false_eq_true, ite_false, List.modify_succ_cons]
      rw [ih i (by simpa using hi) (by simpa using h1) (fun j hj => by simpa using h0 (j + 1) (by omega))]

theorem addTo_miss [BEq K] (k : K) (x : α) (gs : List (K × List α)) (h0 : ∀ g ∈ gs, (g.1 == k) = false) :
    addTo k x gs = gs ++ [(k, [x])] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨k', ys⟩ := g
    have := h0 (k', ys) (by simp)
    simp only at this
    simp only [addTo, this, Bool.false_eq_true, ite_false, List.cons_append]
    rw [ih fun g hg => h0 g (List.mem_cons_of_mem _ hg)]

/-- Estado da versão por hash: `hs[i]` é a chave hash do grupo `i`. -/
structure HInv [BEq K] (key : α → K) (h : α → L) (xs : List α) (m : Std.HashMap L Nat) (gs : Array (K × Array α))
    (hs : List L) : Prop where
  len : hs.length = gs.size
  rep : ∀ i (hi : i < hs.length) (hi' : i < gs.size), ∃ y, hs[i] = h y ∧ gs[i].1 = key y
  idx : ∀ (l : L) (i : Nat), m[l]? = some i ↔ hs[i]? = some l
  grp : gs.toList.map (fun g => (g.1, g.2.toList)) = groupList key xs

theorem hashStep_inv [BEq K] [LawfulBEq L] [LawfulHashable L] (key : α → K) (h : α → L)
    (hh : ∀ x y, (key x == key y) = (h x == h y)) (xs : List α) (x : α) (m : Std.HashMap L Nat)
    (gs : Array (K × Array α)) (hs : List L) (H : HInv key h xs m gs hs) :
    ∃ hs', HInv key h (xs ++ [x]) (hashStep key h (m, gs) x).1 (hashStep key h (m, gs) x).2 hs' := by
  have e : groupList key (xs ++ [x]) = addTo (key x) x (groupList key xs) := by
    simp [groupList, List.foldl_append]
  have hkey : ∀ j (hj : j < gs.size), (gs[j].1 == key x) = (hs[j]'(by rw [H.len]; exact hj) == h x) := by
    intro j hj
    obtain ⟨y, e1, e2⟩ := H.rep j (by rw [H.len]; exact hj) hj
    rw [e1, e2, hh]
  have hidx := H.idx (h x)
  cases hm : m[h x]? with
  | some i =>
    have E : hashStep key h (m, gs) x = (m, gs.modify i fun g => (g.1, g.2.push x)) := by simp only [hashStep, hm]
    rw [E]
    have hi := (hidx i).mp hm
    obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
    have hig : i < gs.size := by rw [← H.len]; exact hil
    refine ⟨hs, ?_, ?_, ?_, ?_⟩
    · simp [H.len]
    · intro j hj hj'
      simp only [Array.size_modify] at hj'
      obtain ⟨y, e1, e2⟩ := H.rep j hj hj'
      refine ⟨y, e1, ?_⟩
      simp only [Array.getElem_modify]
      split <;> exact e2
    · exact H.idx
    · rw [e, ← H.grp, addTo_hit _ _ _ i (by simpa using hig)
        (by simp only [List.getElem_map, Array.getElem_toList]; rw [hkey i hig, hie]; simp)
        (by
          intro j hj
          simp only [List.getElem_map, Array.getElem_toList]
          rw [hkey j (by omega)]
          simp only [beq_eq_false_iff_ne]
          intro ej
          have := (hidx j).mpr (List.getElem?_eq_some_iff.mpr ⟨by omega, ej⟩)
          rw [hm] at this; injection this; omega)]
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_map, Array.getElem_toList, Array.getElem_modify, List.getElem_modify]
        split <;> simp
  | none =>
    have E : hashStep key h (m, gs) x = (m.insert (h x) gs.size, gs.push (key x, #[x])) := by simp only [hashStep, hm]
    rw [E]
    refine ⟨hs ++ [h x], ?_, ?_, ?_, ?_⟩
    · simp [H.len]
    · intro j hj hj'
      simp only [Array.size_push] at hj'
      by_cases hl : j < gs.size
      · obtain ⟨y, e1, e2⟩ := H.rep j (by rw [H.len]; exact hl) hl
        refine ⟨y, ?_, ?_⟩
        · rw [List.getElem_append_left (by rw [H.len]; exact hl)]; exact e1
        · simp only [Array.getElem_push, hl, dite_true]; exact e2
      · have : j = gs.size := by omega
        subst this
        refine ⟨x, ?_, ?_⟩
        · rw [List.getElem_append_right (by rw [H.len]; exact Nat.le_refl _)]; simp
        · simp
    · intro l i
      simp only [Std.HashMap.getElem?_insert]
      by_cases hl : h x = l
      · subst hl
        simp only [beq_self_eq_true, ite_true, Option.some.injEq]
        constructor
        · intro e; subst e; rw [← H.len]; simp
        · intro e
          by_cases hi : i < hs.length
          · rw [List.getElem?_append_left hi] at e
            rw [(hidx i).mpr e] at hm; cases hm
          · rw [List.getElem?_append_right (by omega)] at e
            have := (List.getElem?_eq_some_iff.mp e).1
            simp at this; rw [← H.len]; omega
      · have hl' : (h x == l) = false := by simpa using hl
        simp only [hl', Bool.false_eq_true, ite_false]
        rw [H.idx]
        by_cases hi : i < hs.length
        · rw [List.getElem?_append_left hi]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega)]
          constructor
          · intro e; cases e
          · intro e
            obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp e
            simp at h2; exact absurd h2 hl
    · rw [e, ← H.grp, addTo_miss]
      · simp
      · intro g hg
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg'
        simp only [Array.getElem_toList]
        have hj : j < gs.size := by simpa using hj
        rw [hkey j hj]
        simp only [beq_eq_false_iff_ne]
        intro ej
        rw [(hidx j).mpr (List.getElem?_eq_some_iff.mpr ⟨by rw [H.len]; exact hj, ej⟩)] at hm
        cases hm

/-- **A versão por hash é o agrupamento de referência**, se `h` decide a igualdade das chaves. -/
theorem groupListH_eq [BEq K] [LawfulBEq L] [LawfulHashable L] (key : α → K) (h : α → L)
    (hh : ∀ x y, (key x == key y) = (h x == h y)) (xs : List α) : groupListH key h xs = groupList key xs := by
  have : ∃ hs, HInv key h xs (xs.foldl (hashStep key h) (∅, #[])).1 (xs.foldl (hashStep key h) (∅, #[])).2 hs := by
    induction xs using list_revInd with
    | h0 => exact ⟨[], by simp, by simp, by simp, by simp [groupList]⟩
    | h1 xs x ih =>
      obtain ⟨hs, H⟩ := ih
      rw [List.foldl_append]
      exact hashStep_inv key h hh xs x _ _ hs H
  obtain ⟨hs, H⟩ := this
  exact H.grp

end
end Tabulean
