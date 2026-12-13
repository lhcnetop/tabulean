import Tabulean.Proof.GroupMerge
import Tabulean.Proof.BlockSum

/-! # Especificação por blocos do `groupAgg`

`tbl sumf rows`: a tabela de grupos das linhas `rows` (chaves na ordem da 1ª ocorrência; para
cada chave, 1ª linha, linhas, soma `sumf` dos valores e não nulos). Com `sumf = gsum` é a
tabela que a API (`group_by().agg(len, sum, count)` com soma em blocos) descreve; com
`sumf = lsum` é a tabela local de um bloco, como o kernel a monta.

`merge_tbl`: fundir (`mergeAbs`) a tabela global das linhas anteriores com a tabela local de
um bloco novo dá a tabela global das linhas até o fim do bloco. Por indução sobre os blocos,
a fusão em ordem de blocos do kernel produz `tbl gsum` de todas as linhas. -/

namespace Tabulean.GAggSpec
open GroupMerge BlockSum

section
variable {K : Type} [BEq K] [LawfulBEq K]

theorem distinct_append (l1 l2 : List K) :
    distinct (l1 ++ l2) = distinct l1 ++ (distinct l2).filter (fun k => !(distinct l1).contains k) := by
  induction l2 using list_revInd with
  | h0 => simp [distinct]
  | h1 l2 a ih =>
    rw [← List.append_assoc, distinct_append_single, ih, distinct_append_single]
    by_cases h2 : a ∈ l2
    · simp [mem_distinct, h2]
    · by_cases h1 : a ∈ l1
      · simp [List.filter_append, mem_distinct, h1, h2]
      · simp [List.filter_append, mem_distinct, h1, h2]

theorem contains_distinct_map {α : Type} (f : α → K) (l : List α) (k : K) :
    (distinct (l.map f)).contains k = true ↔ l.filter (f · == k) ≠ [] := by
  rw [List.contains_iff_mem, mem_distinct, List.mem_map, Ne, List.filter_eq_nil_iff]
  simp

end

/-- Agregados de um grupo: 1ª linha, linhas, soma dos não nulos, não nulos. -/
structure Agg where
  first : Nat
  len : Nat
  sum : Float
  cnt : Nat

variable {K : Type} [BEq K] [LawfulBEq K] (kk : Nat → K) (vv : Nat → Bool) (vx : Nat → Float)

/-- Valor (ou nulo) e posição da linha `i`, como a API os vê. -/
def optv (i : Nat) : Option Float × Nat := (if vv i then some (vx i) else none, i)

def aggOf (sumf : List Nat → Float) (rs : List Nat) : Agg :=
  ⟨rs.headD 0, rs.length, sumf rs, (rs.filter vv).length⟩

/-- Soma em blocos (a da API). -/
def gsum (rs : List Nat) : Float := blockSumF (rs.map (optv vv vx))
/-- Soma local de um bloco (a do kernel). -/
def lsum (rs : List Nat) : Float := localSumO (rs.map (optv vv vx))

def tbl (sumf : List Nat → Float) (rows : List Nat) : List (K × Agg) :=
  (distinct (rows.map kk)).map fun k => (k, aggOf vv sumf (rows.filter (kk · == k)))

/-- Combinação do kernel (`addInto` sobre um grupo existente). -/
def comb (a b : Agg) : Agg := ⟨a.first, a.len + b.len, a.sum + b.sum, a.cnt + b.cnt⟩
/-- Grupo novo na global (`newGroup` com campos zerados, depois `addInto`). -/
def lift (b : Agg) : Agg := ⟨b.first, b.len, 0 + b.sum, b.cnt⟩

theorem merge_tbl (xs ys : List Nat) (b : Nat) (hx : ∀ i ∈ xs, i / blockSize ≠ b)
    (hy : ∀ i ∈ ys, i / blockSize = b) :
    mergeAbs comb lift (tbl kk vv (gsum vv vx) xs) (tbl kk vv (lsum vv vx) ys) =
      tbl kk vv (gsum vv vx) (xs ++ ys) := by
  unfold tbl
  rw [mergeAbs_map _ _ _ _ _ _ (nodup_distinct _) (nodup_distinct _)]
  conv => rhs; rw [List.map_append, distinct_append]
  apply List.map_congr_left
  intro k hk
  simp only [Prod.mk.injEq, true_and, combAt, List.filter_append]
  have hX := contains_distinct_map kk xs k
  have hY := contains_distinct_map kk ys k
  generalize hXd : xs.filter (kk · == k) = X at hX ⊢
  generalize hYd : ys.filter (kk · == k) = Y at hY ⊢
  have hXb : ∀ i ∈ X, i / blockSize ≠ b := fun i hi => hx i (by rw [← hXd] at hi; exact (List.mem_filter.mp hi).1)
  have hYb : ∀ i ∈ Y, i / blockSize = b := fun i hi => hy i (by rw [← hYd] at hi; exact (List.mem_filter.mp hi).1)
  have hsum : Y ≠ [] → gsum vv vx (X ++ Y) = gsum vv vx X + lsum vv vx Y := by
    intro hne
    unfold gsum lsum
    rw [List.map_append]
    apply blockSumF_append _ _ b
    · intro e he; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; exact hXb i hi
    · intro e he; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; exact hYb i hi
    · simpa using hne
  by_cases cX : (distinct (xs.map kk)).contains k = true
  · simp only [cX, ite_true]
    have hXne := hX.mp cX
    by_cases cY : (distinct (ys.map kk)).contains k = true
    · simp only [cY, ite_true]
      have hYne := hY.mp cY
      obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hXne
      simp only [comb, aggOf, List.headD_cons, List.cons_append, List.length_cons, List.length_append]
      simp only [Agg.mk.injEq, true_and]
      constructor
      · omega
      · constructor
        · exact (hsum hYne).symm
        · simp [List.filter_cons]; split <;> simp <;> omega
    · simp only [cY, Bool.false_eq_true, ite_false]
      have : Y = [] := Classical.byContradiction fun h => cY (hY.mpr h)
      subst this; simp
  · simp only [cX, Bool.false_eq_true, ite_false]
    have hX0 : X = [] := Classical.byContradiction fun h => cX (hX.mpr h)
    subst hX0
    have hYne : Y ≠ [] := by
      intro h; subst h
      simp only [List.mem_append, List.mem_filter] at hk
      rcases hk with hk | ⟨hk, _⟩
      · exact cX (List.contains_iff_mem.mpr hk)
      · exact hY.mp (List.contains_iff_mem.mpr hk) rfl
    have := hsum hYne
    simp only [List.nil_append] at this ⊢
    simp only [lift, aggOf]
    rw [this]
    rfl

/-- Uma linha a mais num grupo existente (`upd` do kernel). -/
def rowUpd (a : Agg) (i : Nat) : Agg :=
  ⟨a.first, a.len + 1, if vv i then a.sum + vx i else a.sum, a.cnt + if vv i then 1 else 0⟩

/-- Grupo novo a partir da linha `i` (`newGroup` com campos zerados, depois `upd`). -/
def newAgg (i : Nat) : Agg := rowUpd vv vx ⟨i, 0, 0, 0⟩ i

theorem lsum_snoc (X : List Nat) (i : Nat) :
    lsum vv vx (X ++ [i]) = if vv i then lsum vv vx X + vx i else lsum vv vx X := by
  simp only [lsum, localSumO, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil, addO, optv]
  split <;> simp_all

/-- Tabela local depois de mais uma linha: atualiza o grupo da chave ou cria um no fim. -/
theorem tbl_snoc (rs : List Nat) (i : Nat) :
    tbl kk vv (lsum vv vx) (rs ++ [i]) =
      if (distinct (rs.map kk)).contains (kk i) then
        (tbl kk vv (lsum vv vx) rs).map fun e => (e.1, if e.1 == kk i then rowUpd vv vx e.2 i else e.2)
      else tbl kk vv (lsum vv vx) rs ++ [(kk i, newAgg vv vx i)] := by
  unfold tbl
  rw [List.map_append, List.map_cons, List.map_nil, distinct_append_single]
  split
  · rename_i hc
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp, Prod.mk.injEq, true_and, List.filter_append, List.filter_cons,
      List.filter_nil]
    by_cases e : k = kk i
    · subst e
      have hne := (contains_distinct_map kk rs (kk i)).mp hc
      generalize rs.filter (fun x => kk x == kk i) = X at hne ⊢
      obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hh : (x :: X' ++ [i]).headD 0 = (x :: X').headD 0 := rfl
      simp only [beq_self_eq_true, ite_true, aggOf, rowUpd, lsum_snoc, hh, List.length_append,
        List.filter_append, List.length_singleton]
      congr 1
      by_cases hv : vv i <;> simp [List.filter_cons, hv]
    · have e1 : (kk i == k) = false := by simpa using Ne.symm e
      have e2 : (k == kk i) = false := by simpa using e
      simp [e1, e2]
  · rename_i hc
    rw [List.map_append, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro k hk
      have e1 : (kk i == k) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e; exact hc (List.contains_iff_mem.mpr hk)
      simp [List.filter_append, e1]
    · have hX : rs.filter (kk · == kk i) = [] := by
        exact Classical.byContradiction fun h => hc ((contains_distinct_map kk rs (kk i)).mpr h)
      simp only [List.filter_append, hX, List.filter_cons, beq_self_eq_true, ite_true, List.filter_nil,
        List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      simp only [aggOf, newAgg, rowUpd, List.headD_cons, List.length_singleton]
      have := lsum_snoc vv vx [] i
      simp only [List.nil_append] at this
      rw [this]
      congr 1
      by_cases hv : vv i <;> simp [hv]

end Tabulean.GAggSpec
