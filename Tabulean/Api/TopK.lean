import Tabulean.Api.Verbs

/-! # `top_k` e `bottom_k`

`df.topK k ks` é `df.sort ks'` e depois `head' k`, com `ks'` em ordem decrescente e os nulos no fim. Para não ordenar a
tabela inteira, a conta começa por um corte: uma amostra de linhas dá um valor `v` da primeira chave, e só as linhas com
a chave até `v` são ordenadas. **Nada se supõe da amostra**: se sobram ao menos `k` linhas, as `k` primeiras são as mesmas
(`mergeSort_filter`, `take_filter_sorted`); se sobram menos, ordena tudo. -/

namespace Tabulean

/-! ## Cortar antes de ordenar -/

section
variable {α : Type} {le : α → α → Bool}

/-- Um `mergeSort` por uma ordem total comuta com `filter`. -/
theorem mergeSort_filter (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) (total : ∀ a b, (le a b || le b a) = true)
    (q : α → Bool) (xs : List α) : (xs.filter q).mergeSort le = (xs.mergeSort le).filter q := by
  have cut : ∀ {a : α} {m₁ m₂ : List α}, (∀ b ∈ m₁, (!le a b) = true) → (∀ b ∈ m₂, le a b = true) → (m₁ ++ m₂).filter (fun b => !le a b) = m₁ ∧
      (m₁ ++ m₂).filter (fun b => le a b) = m₂ := by
    intro a m₁ m₂ h1 h2
    constructor
    · rw [List.filter_append, List.filter_eq_self.mpr h1, List.filter_eq_nil_iff.mpr (fun b hb => by simp [h2 b hb]), List.append_nil]
    · rw [List.filter_append, List.filter_eq_self.mpr h2, List.filter_eq_nil_iff.mpr (fun b hb => by simpa using h1 b hb), List.nil_append]
  have after : ∀ {a : α} {xs l₁ l₂ : List α}, (a :: xs).mergeSort le = l₁ ++ a :: l₂ → ∀ b ∈ l₂, le a b = true := by
    intro a xs l₁ l₂ h b hb
    have := List.pairwise_mergeSort trans total (a :: xs)
    rw [h] at this
    exact List.rel_of_pairwise_cons (List.pairwise_append.mp this).2.1 hb
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a xs
    have h4 := after h1
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq]
      obtain ⟨m₁, m₂, k1, k2, k3⟩ := List.mergeSort_cons trans total a (xs.filter q)
      have k4 := after k1
      rw [ih, h2, List.filter_append] at k2
      have c1 := cut k3 k4
      have c2 := cut (a := a) (m₁ := l₁.filter q) (m₂ := l₂.filter q) (fun b hb => h3 b (List.mem_filter.mp hb).1) (fun b hb => h4 b (List.mem_filter.mp hb).1)
      rw [← k2] at c1
      rw [k1, h1, List.filter_append, List.filter_cons_of_pos hq, ← c1.1, c2.1, ← c1.2, c2.2]
    · rw [List.filter_cons_of_neg hq, ih, h1, h2, List.filter_append, List.filter_append, List.filter_cons_of_neg hq]

/-- Numa lista ordenada, se `q` vale para tudo o que vem antes de quem tem `q`, as `k` primeiras linhas com `q` são as `k` primeiras. -/
theorem take_filter_sorted {q : α → Bool} (hq : ∀ a b, le a b = true → q b = true → q a = true) (k : Nat) (xs : List α)
    (hs : xs.Pairwise fun a b => le a b = true) (hk : k ≤ (xs.filter q).length) : (xs.filter q).take k = xs.take k := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    by_cases ha : q a = true
    · rw [List.filter_cons_of_pos ha] at hk ⊢
      cases k with
      | zero => rfl
      | succ k => rw [List.take_succ_cons, List.take_succ_cons, ih k h2 (by simpa using hk)]
    · have e : (a :: xs).filter q = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact fun hqb => ha (hq a b (h1 b hb) hqb)
      rw [e] at hk
      have : k = 0 := by simpa using hk
      subst this; simp

end

namespace DataFrame
variable {σ : Schema}

/-- Chave de `topK` e `bottomK`: com `reverse`, procura do outro lado (`top_k(reverse=...)`). -/
structure TopKey (σ : Schema) where
  {t : DType}
  e : Expr σ t
  [ord : OrdT t]
  reverse : Bool := false

/-- A chave `e` de `topK` e `bottomK`. -/
def key {t : DType} [OrdT t] (e : Expr σ t) (reverse : Bool := false) : TopKey σ := { e, reverse }

/-- A chave de `sort`: `topK` é decrescente, `bottomK` é crescente, e os nulos ficam no fim nos dois. -/
def TopKey.sortKey (top : Bool) (k : TopKey σ) : SortKey σ :=
  let _ := k.ord
  { e := k.e, descending := top != k.reverse, nullsLast := true }

/-- As linhas com a chave até `v`, na ordem da chave. Nulo não passa. -/
def SortKey.upTo (k : SortKey σ) (v : k.t.Val) : Expr σ .bool :=
  let _ := k.ord
  if k.descending then k.e.ge (.lit v) else k.e.le (.lit v)

theorem SortKey.holds_upTo (k : SortKey σ) (v : k.t.Val) (hn : k.nullsLast = true) (r : Row σ) :
    (k.upTo v).holds r = (k.cmpVals (k.e.eval r) (some v)).isLE := by
  have := k.ord
  have h := @OrdT.asymm k.t k.ord
  unfold Expr.holds upTo cmpVals
  cases hd : k.descending <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · show (Expr.lift2 (fun x y => some (@OrdT.le k.t k.ord x y)) (k.e.eval r) (some v) == some true) = _
    cases k.e.eval r with
    | none => simp [hn, Expr.lift2]
    | some a =>
      simp only [Expr.lift2, @OrdT.le_eq k.t k.ord, ← @OrdT.lt_eq k.t k.ord]
      have h := @h v a; revert h
      generalize @OrdT.lt k.t k.ord a v = x
      generalize @OrdT.lt k.t k.ord v a = y
      cases x <;> cases y <;> simp
  · show (Expr.lift2 (fun x y => some (@OrdT.le k.t k.ord y x)) (k.e.eval r) (some v) == some true) = _
    cases k.e.eval r with
    | none => simp [hn, Expr.lift2]
    | some a =>
      simp only [Expr.lift2, @OrdT.le_eq k.t k.ord, ← @OrdT.lt_eq k.t k.ord]
      have h := @h v a; revert h
      generalize @OrdT.lt k.t k.ord a v = x
      generalize @OrdT.lt k.t k.ord v a = y
      cases x <;> cases y <;> simp

theorem SortKey.upTo_down (k : SortKey σ) (ks : List (SortKey σ)) (v : k.t.Val) (hn : k.nullsLast = true) (r s : Row σ)
    (h : leRows (k :: ks) r s = true) (hs : (k.upTo v).holds s = true) : (k.upTo v).holds r = true := by
  rw [holds_upTo _ _ hn] at hs ⊢
  refine Std.TransCmp.isLE_trans (cmp := k.cmpVals) ?_ hs
  have h : ((k.cmpVals (k.e.eval r) (k.e.eval s)).then (cmpRows ks r s) != .gt) = true := h
  revert h
  cases k.cmpVals (k.e.eval r) (k.e.eval s) <;> simp [Ordering.then]

/-- Um valor da chave que deve deixar passar pouco mais de `k` linhas: o de uma amostra de 4096 linhas a distâncias iguais. -/
def topCut (df : DataFrame σ) (ks : SortKey σ) (k : Nat) : Option ks.t.Val :=
  let m := 4096
  let n := df.nrows
  let s := df.filterSel (fun i => i.val % (n / m) == 0) 1
  let q := k * s.nrows / n
  let r := q + 3 * q.sqrt + 3
  let s := s.sort [ks] 1
  if h : r < s.nrows then (ks.e.evalCol s).get ⟨r, h⟩ else none

/-- As `k` primeiras linhas de `sort ks`. -/
def sortHead (df : DataFrame σ) (ks : List (SortKey σ)) (k : Nat) (threads : Nat := 16) : DataFrame σ :=
  match ks with
  | [] => df.head' k
  | k0 :: ks =>
    if 100000 ≤ df.nrows ∧ k ≤ df.nrows / 8 ∧ k0.nullsLast then
      match df.topCut k0 k with
      | some v =>
        let s := df.filterE (k0.upTo v) threads
        if k ≤ s.nrows then (s.sort (k0 :: ks) threads).head' k else (df.sort (k0 :: ks) threads).head' k
      | none => (df.sort (k0 :: ks) threads).head' k
    else (df.sort (k0 :: ks) threads).head' k

theorem toRows_sortHead (df : DataFrame σ) (ks : List (SortKey σ)) (k : Nat) (threads : Nat := 16) :
    (df.sortHead ks k threads).toRows = (df.toRows.mergeSort (SortKey.leRows ks)).take k := by
  unfold sortHead
  split
  · rw [toRows_head', List.mergeSort_of_pairwise]
    exact List.pairwise_of_forall fun _ _ => rfl
  · rename_i k0 ks
    have all : ((df.sort (k0 :: ks) threads).head' k).toRows = (df.toRows.mergeSort (SortKey.leRows (k0 :: ks))).take k := by
      rw [toRows_head', toRows_sort _ _ threads]
    split
    · rename_i hc
      split
      · rename_i v _
        dsimp only
        split
        · rename_i hk
          rw [toRows_head', toRows_sort _ _ threads, toRows_filterE _ _ threads, mergeSort_filter (SortKey.leRows_trans _) (SortKey.leRows_total _)]
          apply take_filter_sorted (SortKey.upTo_down k0 ks v hc.2.2)
          · exact List.pairwise_mergeSort (SortKey.leRows_trans _) (SortKey.leRows_total _) _
          · rw [← mergeSort_filter (SortKey.leRows_trans _) (SortKey.leRows_total _), List.length_mergeSort, ← toRows_filterE _ _ threads, length_toRows]
            exact hk
        · exact all
      · exact all
    · exact all

/-- `top_k(k, by=ks)`: as `k` linhas com os maiores valores, do maior para o menor. Nulos só entram se faltarem valores.
No empate, vêm primeiro as linhas que estavam antes. -/
def topK (df : DataFrame σ) (k : Nat) (ks : List (TopKey σ)) (threads : Nat := 16) : DataFrame σ :=
  df.sortHead (ks.map (·.sortKey true)) k threads

/-- `bottom_k(k, by=ks)`: as `k` linhas com os menores valores, do menor para o maior. -/
def bottomK (df : DataFrame σ) (k : Nat) (ks : List (TopKey σ)) (threads : Nat := 16) : DataFrame σ :=
  df.sortHead (ks.map (·.sortKey false)) k threads

/-- **Especificação de `topK`**: ordenar tudo e ficar com as `k` primeiras linhas. -/
theorem toRows_topK (df : DataFrame σ) (k : Nat) (ks : List (TopKey σ)) (threads : Nat := 16) :
    (df.topK k ks threads).toRows = (df.toRows.mergeSort (SortKey.leRows (ks.map (·.sortKey true)))).take k := by
  unfold topK; exact toRows_sortHead _ _ _ _

/-- **Especificação de `bottomK`**. -/
theorem toRows_bottomK (df : DataFrame σ) (k : Nat) (ks : List (TopKey σ)) (threads : Nat := 16) :
    (df.bottomK k ks threads).toRows = (df.toRows.mergeSort (SortKey.leRows (ks.map (·.sortKey false)))).take k := by
  unfold bottomK; exact toRows_sortHead _ _ _ _

end DataFrame
end Tabulean
