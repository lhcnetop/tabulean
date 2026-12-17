import Tabulean.Api.PartUnique
import Tabulean.Api.AggFast

/-! # Grupos quando chegam mais linhas

A igualdade das chaves não é a do Lean: `0.0` e `-0.0` são a mesma chave, e o grupo fica com a primeira que
apareceu. Os lemas daqui valem para qualquer `==` que seja a igualdade de um código (`Row.enc`, para as linhas). Dizem que:

* os distintos de `xs ++ ys` começam pelos de `xs`, e repetidos já retirados de `ys` não fazem falta;
* `groupList` é cada chave distinta com o filtro das linhas dela (`groupList_eq_filter`). -/

namespace Tabulean

/-- O código de uma linha de chaves. -/
def Row.enc : {κ : Schema} → Row κ → List (Option (UInt64 ⊕ String))
  | [], _ => []
  | (_, t) :: _, r => r.1.map t.enc :: Row.enc r.2

theorem Row.enc_spec {κ : Schema} (a b : Row κ) : (a == b) = (a.enc == b.enc) := by
  induction κ with
  | nil => rfl
  | cons p κ ih =>
    obtain ⟨nm, t⟩ := p
    obtain ⟨x, a⟩ := a
    obtain ⟨y, b⟩ := b
    show (x == y && (a == b)) = (x.map t.enc == y.map t.enc && (a.enc == b.enc))
    rw [ih]
    congr 1
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · exact t.enc_spec _ _

namespace GroupAppend

theorem distinct_snoc' {K : Type} [BEq K] (l : List K) (a : K) :
    distinct (l ++ [a]) = if (distinct l).contains a then distinct l else distinct l ++ [a] := by
  unfold distinct; rw [List.foldl_append]; rfl

theorem distinct_congr_append {K : Type} [BEq K] {a b : List K} (h : distinct a = distinct b) (c : List K) :
    distinct (a ++ c) = distinct (b ++ c) := by
  unfold distinct at h ⊢; rw [List.foldl_append, List.foldl_append, h]

/-- Os distintos de antes continuam na frente, e os novos não estão entre eles. -/
theorem distinct_prefix {K : Type} [BEq K] (a b : List K) :
    ∃ N, distinct (a ++ b) = distinct a ++ N ∧ ∀ k ∈ N, (distinct a).contains k = false := by
  induction b using list_revInd with
  | h0 => exact ⟨[], by simp, by simp⟩
  | h1 b y ih =>
    obtain ⟨N, e, h⟩ := ih
    rw [← List.append_assoc, distinct_snoc', e]
    split
    · exact ⟨N, rfl, h⟩
    · rename_i hc
      refine ⟨N ++ [y], by rw [List.append_assoc], fun k hk => ?_⟩
      rcases List.mem_append.mp hk with hk | hk
      · exact h k hk
      · rw [List.mem_singleton] at hk; subst hk
        rw [List.contains_eq_any_beq, List.any_append, Bool.or_eq_true, not_or] at hc
        rw [List.contains_eq_any_beq]; exact Bool.eq_false_iff.mpr hc.1

theorem distinct_distinct {K : Type} [BEq K] (l : List K) : distinct (distinct l) = distinct l := by
  induction l using list_revInd with
  | h0 => rfl
  | h1 l a ih =>
    rw [distinct_snoc']
    split
    · exact ih
    · rename_i h; rw [distinct_snoc', ih, ite_eq_right h]

section
variable {K C : Type} [BEq K] [BEq C] [LawfulBEq C] (f : K → C) (hf : ∀ a b, (a == b) = (f a == f b))
include hf

omit [LawfulBEq C] in
theorem contains_map (d : List K) (a : K) : d.contains a = (d.map f).contains (f a) := by
  rw [List.contains_eq_any_beq, List.contains_eq_any_beq, List.any_map]
  congr 1; funext x; exact hf a x

omit [LawfulBEq C] in
theorem map_distinct (l : List K) : (distinct l).map f = distinct (l.map f) := by
  induction l using list_revInd with
  | h0 => rfl
  | h1 l a ih =>
    rw [List.map_append, List.map_cons, List.map_nil, distinct_snoc', distinct_snoc', ← ih, ← contains_map f hf]
    split <;> simp

theorem contains_distinct (l : List K) (a : K) : (distinct l).contains a = l.contains a := by
  rw [contains_map f hf, contains_map f hf l, map_distinct f hf, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_distinct]

theorem distinct_append_distinct (xs ys : List K) : distinct (xs ++ distinct ys) = distinct (xs ++ ys) := by
  induction ys using list_revInd with
  | h0 => rfl
  | h1 ys y ih =>
    rw [distinct_snoc', ← List.append_assoc, distinct_snoc' (xs ++ ys)]
    split
    · rename_i h
      rw [contains_distinct f hf] at h
      rw [ih, ite_eq_left]
      rw [contains_distinct f hf, List.contains_eq_any_beq, List.any_append, ← List.contains_eq_any_beq (l := ys), h, Bool.or_true]
    · rw [← List.append_assoc, distinct_snoc', ih]

/-- Tirar antes os repetidos de cada pedaço não muda os distintos do total. -/
theorem distinct_flatMap {β : Type} (g g' : β → List K) (cs : List β) (hg : ∀ c ∈ cs, g' c = distinct (g c)) (xs : List K) :
    distinct (xs ++ cs.flatMap g') = distinct (xs ++ cs.flatMap g) := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, ← List.append_assoc, hg c (by simp),
      distinct_congr_append (distinct_append_distinct f hf xs (g c)), ih (fun c h => hg c (by simp [h]))]

omit [LawfulBEq C] in
theorem addTo_fst {α : Type} [LawfulBEq C] (k : K) (x : α) (gs : List (K × List α)) :
    (addTo k x gs).map (·.1) = if (gs.map (·.1)).contains k then gs.map (·.1) else gs.map (·.1) ++ [k] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨k', zs⟩ := g
    have hs : (k == k') = (k' == k) := by rw [hf, hf, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    simp only [addTo, List.map_cons, List.contains_cons, hs]
    cases h : (k' == k) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.map_cons, ih, Bool.false_or]
      split <;> rfl

theorem groupList_fst {α : Type} (key : α → K) (xs : List α) : (groupList key xs).map (·.1) = distinct (xs.map key) := by
  induction xs using list_revInd with
  | h0 => rfl
  | h1 xs x ih =>
    have e : groupList key (xs ++ [x]) = addTo (key x) x (groupList key xs) := by simp [groupList, List.foldl_append]
    rw [e, addTo_fst f hf, ih, List.map_append, List.map_cons, List.map_nil, distinct_snoc']

/-- **Cada chave distinta com as linhas dela.** -/
theorem groupList_eq_filter {α : Type} (key : α → K) (xs : List α) :
    groupList key xs = (distinct (xs.map key)).map fun k => (k, xs.filter (key · == k)) := by
  obtain ⟨P, _, e1, e2⟩ := groupList_rep key (fun x => f (key x)) (fun x y => hf _ _) xs
  rw [← groupList_fst f hf key xs, e1, List.map_map, List.map_map]
  apply List.map_congr_left
  intro p hp
  refine Prod.ext rfl ?_
  rw [groupList_eq] at e2
  have hm : (f (key p.1), p.2) ∈ P.map (fun p => (f (key p.1), p.2)) := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [← e2] at hm
  obtain ⟨k, _, e⟩ := List.mem_map.mp hm
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only at h1 h2
  subst h1
  show p.2 = xs.filter (key · == key p.1)
  rw [← h2]; exact List.filter_congr fun y _ => (hf _ _).symm

end
end GroupAppend
end Tabulean
