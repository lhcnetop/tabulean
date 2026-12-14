import Tabulean.Api.Window
import Tabulean.Api.RankKern
import Tabulean.Api.WindowSplit

/-! # `rank`: a posição de cada valor na ordem

`(col "x").rank .min` e `(col "x").rankAverage` são janelas: valem com `withWindows` e aceitam
`over`. A ordem é a de `sort` (`OrdT`): `NaN` é o maior valor e empata consigo mesmo, e `-0.0`
empata com `0.0`. Nulos ficam nulos e não contam.

**O significado** é contar, sem falar em ordenação (`rankSpec`): com `.min`, o posto de `x` é um
mais o número de valores menores que `x`. **A execução** (`rankVals`) ordena uma vez e acha cada
posto por busca binária, em `O(n log n)`; `rankVals_eq` prova que dá o mesmo.

No polars é uma função só, `rank(method="average")`, e o tipo depende do método: `Float64` na média
e `UInt32` nos outros. Aqui a média é `rankAverage`, e os postos são `int64`. -/

namespace Tabulean

/-- O que fazer com empates. -/
inductive RankMethod where
  /-- todos recebem o menor posto do empate -/
  | min
  /-- todos recebem o maior posto do empate -/
  | max
  /-- como `min`, mas o próximo valor recebe o posto seguinte, sem buracos -/
  | dense
  /-- postos distintos, na ordem das linhas -/
  | ordinal
  deriving DecidableEq, Repr

def RankMethod.toStr : RankMethod → String
  | min => "min" | max => "max" | dense => "dense" | ordinal => "ordinal"

section Rank
variable {α K L : Type}

/-! ## Contar por busca binária -/

/-- Primeira posição de `[lo, hi)` em que `p` falha, se `p` vale num prefixo. -/
def bisect (p : K → Bool) (s : Array K) (lo hi : Nat) (h : hi ≤ s.size) : Nat :=
  if hl : lo < hi then
    let m := (lo + hi) / 2
    if p (s[m]'(by omega)) then bisect p s (m + 1) hi h else bisect p s lo m (by omega)
  else lo
termination_by hi - lo

/-- Quantos elementos de `s` cumprem `p`, quando `p` vale num prefixo. -/
def countPrefix (p : K → Bool) (s : Array K) : Nat := bisect p s 0 s.size (Nat.le_refl _)

theorem bisect_spec (p : K → Bool) (s : Array K)
    (mono : ∀ i j (hj : j < s.size) (hij : i ≤ j), p s[j] = true → p (s[i]'(by omega)) = true)
    (lo hi : Nat) (h : hi ≤ s.size) (hlh : lo ≤ hi)
    (h1 : ∀ i (h' : i < s.size), i < lo → p s[i] = true) (h2 : ∀ i (h' : i < s.size), hi ≤ i → p s[i] = false) :
    bisect p s lo hi h ≤ s.size ∧ (∀ i (h' : i < s.size), i < bisect p s lo hi h → p s[i] = true) ∧
      ∀ i (h' : i < s.size), bisect p s lo hi h ≤ i → p s[i] = false := by
  induction lo, hi, h using bisect.induct (p := p) (s := s) with
  | case1 lo hi h hl m hm ih =>
    rw [bisect, dite_eq_left hl]; simp only [m] at hm ih; rw [ite_eq_left hm]
    exact ih (by omega) (fun i hi' hlt => mono i _ (by omega) (by omega) hm) h2
  | case2 lo hi h hl m hm ih =>
    rw [bisect, dite_eq_left hl]; simp only [m] at hm ih; rw [ite_eq_right hm]
    refine ih (by omega) h1 fun i hi' hle => ?_
    cases hp : p s[i] with
    | false => rfl
    | true => exact absurd (mono _ i hi' hle hp) hm
  | case3 lo hi h hl =>
    rw [bisect, dite_eq_right hl]
    exact ⟨by omega, h1, fun i h' hle => h2 i h' (by omega)⟩

/-- **A busca conta**: numa lista ordenada em que `p` só passa de verdadeiro a falso. -/
theorem countPrefix_eq (p : K → Bool) (l : List K) (hs : l.Pairwise fun a b => p b = true → p a = true) :
    countPrefix p l.toArray = l.countP p := by
  have mono : ∀ i j (hj : j < l.toArray.size) (hij : i ≤ j),
      p l.toArray[j] = true → p (l.toArray[i]'(by omega)) = true := by
    intro i j hj hij
    simp only [List.size_toArray] at hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact id
    · simpa using List.pairwise_iff_getElem.mp hs i j (by omega) hj hlt
  obtain ⟨h0, h1, h2⟩ := bisect_spec p l.toArray mono 0 l.toArray.size (Nat.le_refl _) (Nat.zero_le _)
    (fun _ _ h => by omega) (fun _ _ h => by omega)
  unfold countPrefix
  generalize bisect p l.toArray 0 l.toArray.size (Nat.le_refl _) = r at h0 h1 h2
  simp only [List.size_toArray] at h0 h1 h2
  conv => rhs; rw [← List.take_append_drop r l]
  rw [List.countP_append, List.countP_eq_length.mpr, List.countP_eq_zero.mpr, List.length_take, Nat.min_eq_left h0,
    Nat.add_zero]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_drop] at hi
    have := h2 (r + i) (by omega) (by omega)
    simpa using this
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    have := h1 i (by omega) (by omega)
    simpa using this

/-! ## A ordem -/

/-- As leis de uma ordem total a menos de empates (as de `OrdT`). -/
structure LawfulLt (lt : K → K → Bool) : Prop where
  asymm : ∀ {a b}, lt a b = true → lt b a = false
  trans_false : ∀ {a b c}, lt a b = false → lt b c = false → lt a c = false

variable {lt : α → α → Bool}

/-- A lista em ordem crescente de `lt`. -/
def sortLt (lt : K → K → Bool) (xs : List K) : List K := xs.mergeSort fun a b => !lt b a

theorem countPrefix_sortLt {lt : K → K → Bool} (hl : LawfulLt lt) (p : K → Bool) (xs : List K)
    (hp : ∀ a b, lt b a = false → p b = true → p a = true) :
    countPrefix p (sortLt lt xs).toArray = xs.countP p := by
  have hs : (sortLt lt xs).Pairwise fun a b => (!lt b a) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by
      rw [Bool.not_eq_true'] at *; exact hl.trans_false h2 h1) (fun a b => by
      cases h : lt b a with
      | false => simp
      | true => simp [hl.asymm h]) xs
  rw [countPrefix_eq _ _ (hs.imp fun {a b} h => hp a b (by simpa using h))]
  exact (List.mergeSort_perm _ _).countP_eq _

theorem LawfulLt.mono_lt (hl : LawfulLt lt) (x a b : α) (h : lt b a = false) (hb : lt b x = true) : lt a x = true := by
  cases ha : lt a x with
  | true => rfl
  | false => rw [hl.trans_false h ha] at hb; exact hb

theorem LawfulLt.mono_le (hl : LawfulLt lt) (x a b : α) (h : lt b a = false) (hb : (!lt x b) = true) :
    (!lt x a) = true := by
  rw [Bool.not_eq_true'] at *; exact hl.trans_false hb h

/-- Ordem dos pares (valor, posição): pelo valor e, no empate, pela posição. -/
def ltPos (lt : α → α → Bool) (a b : α × Nat) : Bool := lt a.1 b.1 || (!lt b.1 a.1 && decide (a.2 < b.2))

theorem LawfulLt.pos (hl : LawfulLt lt) : LawfulLt (ltPos lt) where
  asymm {a b} h := by
    have h1 := hl.asymm (a := a.1) (b := b.1)
    unfold ltPos at *
    cases e1 : lt a.1 b.1 <;> cases e2 : lt b.1 a.1 <;> simp_all <;> omega
  trans_false {a b c} h1 h2 := by
    have t1 := hl.trans_false (a := a.1) (b := b.1) (c := c.1)
    have t2 := hl.trans_false (a := b.1) (b := c.1) (c := a.1)
    have t3 := hl.trans_false (a := c.1) (b := a.1) (c := b.1)
    unfold ltPos at *
    cases e1 : lt a.1 b.1 <;> cases e2 : lt b.1 a.1 <;> cases e3 : lt b.1 c.1 <;> cases e4 : lt c.1 b.1 <;>
      cases e5 : lt a.1 c.1 <;> cases e6 : lt c.1 a.1 <;> simp_all <;> omega

/-! ## Distintos por hash -/

theorem keys_addTo [BEq K] (hsym : ∀ a b : K, (a == b) = (b == a)) (k : K) (x : α) (gs : List (K × List α)) :
    (addTo k x gs).map (·.1) = if (gs.map (·.1)).contains k then gs.map (·.1) else gs.map (·.1) ++ [k] := by
  induction gs with
  | nil => simp [addTo]
  | cons g gs ih =>
    obtain ⟨k', xs⟩ := g
    unfold addTo
    simp only [List.map_cons, List.contains_cons, hsym k k']
    cases h : k' == k with
    | true => simp
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ite_false, List.map_cons, ih]
      split <;> simp

/-- `distinct` por hash. -/
def distinctH [BEq L] [Hashable L] (h : α → L) (xs : List α) : List α := (groupListH id h xs).map (·.1)

theorem distinctH_eq [BEq α] [BEq L] [Hashable L] [LawfulBEq L] [LawfulHashable L] (h : α → L)
    (hh : ∀ x y : α, (x == y) = (h x == h y)) (xs : List α) : distinctH h xs = distinct xs := by
  have hsym : ∀ a b : α, (a == b) = (b == a) := fun a b => by rw [hh, hh, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
  unfold distinctH
  rw [groupListH_eq id h hh]
  unfold groupList distinct
  suffices ∀ gs : List (α × List α), (xs.foldl (fun gs x => addTo (id x) x gs) gs).map (·.1)
      = xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) (gs.map (·.1)) from this []
  induction xs with
  | nil => intro gs; rfl
  | cons x xs ih =>
    intro gs
    rw [List.foldl_cons, List.foldl_cons, ih, keys_addTo hsym]
    rfl

/-! ## O posto -/

/-- Os valores não nulos, com as posições. -/
def nonNullPos (vs : List (Option α × Nat)) : List (α × Nat) := vs.filterMap fun v => v.1.map fun x => (x, v.2)

/-- **Referência**: o posto do valor `x` da posição `i`, por contagem dos valores não nulos. -/
def rankSpec [BEq α] (lt : α → α → Bool) (m : RankMethod) (vs : List (Option α × Nat)) (x : α) (i : Nat) : Nat :=
  let ps := nonNullPos vs
  match m with
  | .min => ps.countP (fun q => lt q.1 x) + 1
  | .max => ps.countP (fun q => !lt x q.1)
  | .dense => (distinct (ps.map (·.1))).countP (fun y => lt y x) + 1
  | .ordinal => ps.countP (fun q => lt q.1 x || (!lt x q.1 && decide (q.2 < i))) + 1

/-- Os postos de todos os valores, com uma ordenação e uma busca por valor. -/
def rankVals [BEq L] [Hashable L] (lt : α → α → Bool) (h : α → L) (m : RankMethod) (vs : List (Option α × Nat)) :
    List (Option Nat) :=
  match m with
  | .min =>
    let s := (sortLt lt (vs.filterMap (·.1))).toArray
    vs.map fun v => v.1.map fun x => countPrefix (fun y => lt y x) s + 1
  | .max =>
    let s := (sortLt lt (vs.filterMap (·.1))).toArray
    vs.map fun v => v.1.map fun x => countPrefix (fun y => !lt x y) s
  | .dense =>
    let s := (sortLt lt (distinctH h (vs.filterMap (·.1)))).toArray
    vs.map fun v => v.1.map fun x => countPrefix (fun y => lt y x) s + 1
  | .ordinal =>
    let s := (sortLt (ltPos lt) (nonNullPos vs)).toArray
    vs.map fun v => v.1.map fun x => countPrefix (fun q => ltPos lt q (x, v.2)) s + 1

theorem map_nonNullPos (vs : List (Option α × Nat)) : (nonNullPos vs).map (·.1) = vs.filterMap (·.1) := by
  unfold nonNullPos
  rw [List.map_filterMap]
  congr 1; funext v; cases v.1 <;> rfl

/-- **A execução dá os postos da referência.** -/
theorem rankVals_eq [BEq α] [BEq L] [Hashable L] [LawfulBEq L] [LawfulHashable L] (hl : LawfulLt lt) (h : α → L)
    (hh : ∀ x y : α, (x == y) = (h x == h y)) (m : RankMethod) (vs : List (Option α × Nat)) :
    rankVals lt h m vs = vs.map fun v => v.1.map fun x => rankSpec lt m vs x v.2 := by
  cases m <;> unfold rankVals rankSpec <;> dsimp only <;> apply List.map_congr_left <;> intro v _ <;>
    congr 1 <;> funext x
  · rw [countPrefix_sortLt hl _ _ (hl.mono_lt x), ← map_nonNullPos, List.countP_map]; rfl
  · rw [countPrefix_sortLt hl _ _ (hl.mono_le x), ← map_nonNullPos, List.countP_map]; rfl
  · rw [countPrefix_sortLt hl _ _ (hl.mono_lt x), distinctH_eq h hh, map_nonNullPos]
  · rw [countPrefix_sortLt hl.pos _ _ (hl.pos.mono_lt (x, v.2))]; rfl

/-- Os postos médios (média entre o menor e o maior do empate), com uma ordenação. -/
def rankAvgVals (lt : α → α → Bool) (vs : List (Option α × Nat)) : List (Option Float) :=
  let s := (sortLt lt (vs.filterMap (·.1))).toArray
  vs.map fun v => v.1.map fun x =>
    Float.ofNat (countPrefix (fun y => lt y x) s + 1 + countPrefix (fun y => !lt x y) s) / 2

theorem rankAvgVals_eq [BEq α] (hl : LawfulLt lt) (vs : List (Option α × Nat)) :
    rankAvgVals lt vs = vs.map fun v => v.1.map fun x =>
      Float.ofNat (rankSpec lt .min vs x v.2 + rankSpec lt .max vs x v.2) / 2 := by
  unfold rankAvgVals rankSpec; dsimp only; apply List.map_congr_left; intro v _; congr 1; funext x
  rw [countPrefix_sortLt hl _ _ (hl.mono_lt x), countPrefix_sortLt hl _ _ (hl.mono_le x), ← map_nonNullPos,
    List.countP_map, List.countP_map]; rfl

/-- O posto só usa a ordem das posições. -/
theorem rankSpec_map [BEq α] {n : Nat} (m : RankMethod) (L : List (Fin n)) (v : Fin n → Option α) (φ : Fin n → Nat)
    (hφ : ∀ x y, x.val < y.val → φ x < φ y) (x : α) (r : Fin n) :
    rankSpec lt m (L.map fun r => (v r, φ r)) x (φ r) = rankSpec lt m (L.map fun r => (v r, r.val)) x r.val := by
  have hc : ∀ (ψ : Fin n → Nat) (Q : α × Nat → Bool), (nonNullPos (L.map fun r => (v r, ψ r))).countP Q =
      L.countP fun r => (v r).any fun y => Q (y, ψ r) := by
    intro ψ Q
    induction L with
    | nil => rfl
    | cons r l ih =>
      unfold nonNullPos at ih ⊢
      rw [List.map_cons, List.filterMap_cons, List.countP_cons, ← ih]
      cases h : v r <;> simp [List.countP_cons]
  have h1 : (nonNullPos (L.map fun r => (v r, φ r))).map (·.1) = (nonNullPos (L.map fun r => (v r, r.val))).map (·.1) := by
    rw [map_nonNullPos, map_nonNullPos, List.filterMap_map, List.filterMap_map]; rfl
  have hlt : ∀ y, decide (φ y < φ r) = decide (y.val < r.val) := fun y => by
    rcases Nat.lt_trichotomy y.val r.val with h | h | h
    · simp [h, hφ _ _ h]
    · rw [Fin.ext h]; simp
    · have := hφ _ _ h; simp; omega
  cases m <;> simp only [rankSpec]
  · rw [hc, hc]
  · rw [hc, hc]
  · rw [h1]
  · rw [hc, hc]; simp only [hlt]

/-- Então a janela pode ser calculada em pedaços (`Api/WindowSplit.lean`). -/
theorem posFree_rank [BEq α] {β : Type} (g : List (Option α × Nat) → α → Nat → β)
    (hg : ∀ {n : Nat} (L : List (Fin n)) (v : Fin n → Option α) (φ : Fin n → Nat), (∀ x y, x.val < y.val → φ x < φ y) →
      ∀ x r, g (L.map fun r => (v r, φ r)) x (φ r) = g (L.map fun r => (v r, r.val)) x r.val) :
    PosFree (fun vs : List (Option α × Nat) => vs.map fun v => v.1.map fun x => g vs x v.2) := by
  intro n L v φ hφ
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, hg L v φ hφ]

end Rank

/-! ## Na API -/

/-- A ordem de um tipo, ou a contrária. -/
def ordLt (t : DType) [OrdT t] (descending : Bool) (a b : t.Val) : Bool :=
  if descending then OrdT.lt b a else OrdT.lt a b

theorem ordLt_lawful (t : DType) [OrdT t] (d : Bool) : LawfulLt (ordLt t d) where
  asymm {a b} h := by cases d <;> exact OrdT.asymm h
  trans_false {a b c} h1 h2 := by
    cases d
    · exact OrdT.trans_false h1 h2
    · exact OrdT.trans_false (a := c) (b := b) (c := a) h2 h1

/-! ## Numa passada, pela ordem conferida -/

namespace RankKern
variable {n : Nat} {t : DType}

/-- Contar valores não nulos da partição é contar linhas do frame. -/
theorem countP_nonNullPos (c : Column t n) (p : Parts n) (i : Fin n) (Q : t.Val × Nat → Bool) :
    (nonNullPos ((p.rows i).map fun r => (c.get r, r.val))).countP Q =
      (List.finRange n).countP fun r => (c.get r).any (fun y => Q (y, r.val)) && (p.g r == p.g i) := by
  have : ∀ l : List (Fin n), (nonNullPos (l.map fun r => (c.get r, r.val))).countP Q = l.countP fun r => (c.get r).any fun y => Q (y, r.val) := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      unfold nonNullPos at ih ⊢
      rw [List.map_cons, List.filterMap_cons, List.countP_cons, ← ih]
      cases h : c.get r <;> simp [List.countP_cons]
  rw [this, Parts.rows, List.countP_filter]

section Cmp
variable [OrdT t]

theorem cmpOpt_lt (d : Bool) (o : Option t.Val) (x : t.Val) :
    SortCol.cmpOpt t d true o (some x) = .lt ↔ o.any (fun y => ordLt t d y x) = true := by
  cases o with
  | none => simp [SortCol.cmpOpt]
  | some y =>
    simp only [SortCol.cmpOpt, ordLt, OrdT.lt_eq, Option.any_some]
    cases d <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> split <;> simp_all <;> split <;> simp

theorem cmpOpt_gt (d : Bool) (o : Option t.Val) (x : t.Val) :
    SortCol.cmpOpt t d true o (some x) ≠ .gt ↔ o.any (fun y => !ordLt t d x y) = true := by
  cases o with
  | none => simp [SortCol.cmpOpt]
  | some y =>
    have h := @OrdT.asymm t _ x y
    have h' := @OrdT.asymm t _ y x
    simp only [OrdT.lt_eq] at h h'
    simp only [SortCol.cmpOpt, ordLt, OrdT.lt_eq, Option.any_some]
    cases h1 : t.ordLt x y <;> cases h2 : t.ordLt y x <;> cases d <;> simp_all
end Cmp

/-! ### Distintos -/

theorem beq_ordLt (t : DType) [OrdT t] (d : Bool) (a b : t.Val) : (a == b) = (!ordLt t d a b && !ordLt t d b a) := by
  rw [DType.beq_eq_ordLt]; unfold ordLt; simp only [OrdT.lt_eq]
  cases d <;> simp [Bool.and_comm]

theorem beq_per (t : DType) (a b c : t.Val) : (a == b) = (b == a) ∧ ((a == b) = true → (a == c) = (b == c)) := by
  simp only [DType.enc_spec]
  refine ⟨Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact eq_comm), fun h => by rw [beq_iff_eq.mp h]⟩

theorem mem_of_distinct {α : Type} [BEq α] {xs : List α} {y : α} (h : y ∈ distinct xs) : y ∈ xs := by
  have : ∀ (xs acc : List α), y ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc → y ∈ acc ∨ y ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun acc h => .inl h
    | cons x xs ih =>
      intro acc h
      rcases ih _ h with h | h
      · dsimp only at h
        split at h
        · exact .inl h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases this xs [] h with h | h
  · cases h
  · exact h

theorem pairwise_distinct (xs : List t.Val) : (distinct xs).Pairwise fun a b => (a == b) = false := by
  have : ∀ (xs acc : List t.Val), acc.Pairwise (fun a b => (a == b) = false) →
      (xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).Pairwise fun a b => (a == b) = false := by
    intro xs
    induction xs with
    | nil => exact fun acc h => h
    | cons x xs ih =>
      intro acc h
      refine ih _ ?_
      dsimp only
      split
      · exact h
      · rename_i hc
        refine List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
        rw [List.mem_singleton.mp hz, ← Bool.not_eq_true, (beq_per t y x x).1]
        exact fun e => hc (List.contains_iff_exists_mem_beq.mpr ⟨y, hy, e⟩)
  exact this xs [] .nil

theorem distinct_any {xs : List t.Val} {x : t.Val} (h : x ∈ xs) : ∃ y ∈ distinct xs, (y == x) = true := by
  have hrefl : (x == x) = true := by rw [DType.enc_spec]; exact beq_self_eq_true _
  have keep : ∀ (xs acc : List t.Val), ∀ y ∈ acc, y ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc := by
    intro xs
    induction xs with
    | nil => exact fun acc y h => h
    | cons z xs ih => exact fun acc y h => ih _ y (by dsimp only; split; exact h; exact List.mem_append_left _ h)
  have : ∀ (xs acc : List t.Val), x ∈ xs → ∃ y ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc, (y == x) = true := by
    intro xs
    induction xs with
    | nil => exact fun _ h => by cases h
    | cons z xs ih =>
      intro acc h
      rcases List.mem_cons.mp h with rfl | h
      · rw [List.foldl_cons]
        split
        · rename_i hc
          obtain ⟨y, hy, e⟩ := List.contains_iff_exists_mem_beq.mp hc
          exact ⟨y, keep _ _ y hy, by rw [(beq_per t y x x).1]; exact e⟩
        · exact ⟨x, keep _ _ x (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hrefl⟩
      · exact ih _ h
  exact this xs [] h

/-- Se `p` implica `q` e as duas contam igual, coincidem na lista. -/
theorem countP_agree {α : Type} {P Q : α → Bool} {l : List α} (h : ∀ y, P y = true → Q y = true) (e : l.countP P = l.countP Q) :
    ∀ y ∈ l, P y = Q y := by
  induction l with
  | nil => exact fun _ h => by cases h
  | cons z l ih =>
    have hle := List.countP_mono_left (l := l) (fun y _ => h y)
    rw [List.countP_cons, List.countP_cons] at e
    have hz := h z
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · cases hp : P y <;> cases hq : Q y <;> simp_all; omega
    · refine ih ?_ y hy
      cases hp : P z <;> cases hq : Q z <;> simp_all; omega

/-- Acrescentar um valor presente acrescenta exatamente um distinto. -/
theorem countP_tie (x : t.Val) {l : List t.Val} (hl : l.Pairwise fun a b => (a == b) = false) {P Q : t.Val → Bool}
    (h : ∀ y ∈ l, (P y = ((Q y) || (y == x))) ∧ ¬ (Q y = true ∧ (y == x) = true)) (hx : ∃ y ∈ l, (y == x) = true) :
    l.countP P = l.countP Q + 1 := by
  have one : l.countP (· == x) = 1 := by
    clear h
    induction l with
    | nil => obtain ⟨_, h, _⟩ := hx; cases h
    | cons z l ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
      rw [List.countP_cons]
      by_cases hz : (z == x) = true
      · have : l.countP (· == x) = 0 := List.countP_eq_zero.mpr fun y hy e => by
          have := h1 y hy
          rw [(beq_per t z x y).2 hz, (beq_per t x y y).1, e] at this; cases this
        rw [this, ite_eq_left hz]
      · rw [ite_eq_right hz, ih h2 (by
          obtain ⟨y, hy, e⟩ := hx
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd e hz
          · exact ⟨y, hy, e⟩)]
  rw [← one]
  clear one hl hx
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz := h z (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), hz.1]
    have h2 := hz.2
    clear hz h ih
    cases h3 : Q z <;> cases h4 : (z == x)
    · simp
    · simp; omega
    · simp; omega
    · exact absurd ⟨h3, h4⟩ h2

section Spec
variable [OrdT t] {c : Column t n} {d : Bool} {p : Parts n} {a : Fin n → Fin n}

theorem swap_iff {C : Fin n → Fin n → Ordering} [Std.TransCmp C] {i j : Fin n} :
    (C j i = .lt ↔ C i j = .gt) ∧ (C j i = .eq ↔ C i j = .eq) ∧ (C j i = .gt ↔ C i j = .lt) := by
  rw [Std.OrientedCmp.eq_swap (cmp := C) (a := j)]; cases C i j <;> simp [Ordering.swap]

theorem vcmp_of_g {v : Fin n → Fin n → Ordering} {i j : Fin n} (h : p.g i = p.g j) : vcmp p v i j = v i j := by
  unfold vcmp; rw [(gcmp_eq p i j).mpr h]

theorem g_of_vcmp {v : Fin n → Fin n → Ordering} {i j : Fin n} (h : vcmp p v i j = .eq) : p.g i = p.g j := by
  rw [← gcmp_eq]; unfold vcmp at h; cases hg : gcmp p i j <;> rw [hg] at h <;> first | rfl | cases h

omit [OrdT t] in
theorem vkey_cmp (c : Column t n) (d : Bool) (i : Fin n) {x : t.Val} (hx : c.get i = some x) (r : Fin n) :
    (vkey c d).cmp r i = SortCol.cmpOpt t d true (c.get r) (some x) := by
  rw [SortCol.cmp_eq]; show SortCol.cmpOpt t d true (c.get r) (c.get i) = _; rw [hx]

omit [OrdT t] in
theorem start_s [Std.TransCmp (gcmp p)] (S : Sorted (vcmp p (vkey c d).cmp) (gcmp p) a) (q : Nat) (hq : q < n) (k : Nat) (hk : k ≤ q) :
    p.g (a ⟨k, by omega⟩) = p.g (a ⟨q, hq⟩) ↔ blockStart (gcmp p) a q hq ≤ k := by
  rw [← gcmp_eq, blockStart_spec S.nextG q hq k hk]
  split <;> simp <;> omega

variable (h8 : n * 8 < USize.size) (S : Sorted (vcmp p (vkey c d).cmp) (gcmp p) a) (q : Nat) (hq : q < n) {x : t.Val}
  (hx : c.get (a ⟨q, hq⟩) = some x)
include h8 S hx

/-- Menores que `x` na partição: do começo do trecho ao começo do empate. -/
theorem count_lt : (nonNullPos ((p.rows (a ⟨q, hq⟩)).map fun r => (c.get r, r.val))).countP (fun y => ordLt t d y.1 x) =
    blockStart (vcmp p (vkey c d).cmp) a q hq - blockStart (gcmp p) a q hq := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  have hb := blockStart_le (C := vcmp p (vkey c d).cmp) (a := a) q hq
  rw [countP_nonNullPos]
  refine count_interval S _ _ _ (by omega) fun k => ?_
  rw [Bool.and_eq_true, beq_iff_eq, ← cmpOpt_lt, ← vkey_cmp c d _ hx]
  by_cases hk : k.val ≤ q
  · have h1 := start_s S q hq k.val hk
    have h2 := blockStart_spec S.nextC q hq k.val hk
    constructor
    · rintro ⟨h, hg⟩
      rw [vcmp_of_g hg, h] at h2
      refine ⟨h1.mp hg, ?_⟩
      split at h2
      · assumption
      · cases h2
    · rintro ⟨h, h'⟩
      have hg := h1.mpr h
      rw [vcmp_of_g hg, ite_eq_left h'] at h2
      exact ⟨h2, hg⟩
  · constructor
    · rintro ⟨h, hg⟩
      have h3 := blockEnd_spec S.nextC q hq k.val k.isLt (by omega)
      rw [← vcmp_of_g (v := (vkey c d).cmp) hg, swap_iff.1] at h
      rw [h] at h3; split at h3 <;> cases h3
    · omega

/-- Menores ou iguais: do começo do trecho ao fim do empate. -/
theorem count_le : (nonNullPos ((p.rows (a ⟨q, hq⟩)).map fun r => (c.get r, r.val))).countP (fun y => !ordLt t d x y.1) =
    blockEnd (vcmp p (vkey c d).cmp) a q hq - blockStart (gcmp p) a q hq := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  have he := blockEnd_bounds (C := vcmp p (vkey c d).cmp) (a := a) q hq
  have hs := blockStart_le (C := gcmp p) (a := a) q hq
  rw [countP_nonNullPos]
  refine count_interval S _ _ _ he.2 fun k => ?_
  rw [Bool.and_eq_true, beq_iff_eq, ← cmpOpt_gt, ← vkey_cmp c d _ hx]
  by_cases hk : k.val ≤ q
  · have h1 := start_s S q hq k.val hk
    have h2 := blockStart_spec S.nextC q hq k.val hk
    constructor
    · rintro ⟨_, hg⟩; exact ⟨h1.mp hg, by omega⟩
    · rintro ⟨h, _⟩
      have hg := h1.mpr h
      rw [vcmp_of_g hg] at h2
      exact ⟨by rw [h2]; split <;> simp, hg⟩
  · have h3 := blockEnd_spec S.nextC q hq k.val k.isLt (by omega)
    constructor
    · rintro ⟨h, hg⟩
      rw [← vcmp_of_g (v := (vkey c d).cmp) hg, ne_eq, swap_iff.2.2] at h
      refine ⟨by omega, ?_⟩
      split at h3
      · assumption
      · exact absurd h3 h
    · rintro ⟨_, h⟩
      rw [ite_eq_left h] at h3
      have hg := (g_of_vcmp h3).symm
      exact ⟨by rw [← vcmp_of_g (v := (vkey c d).cmp) hg, swap_iff.2.1.mpr h3]; simp, hg⟩

/-- Antes de `i` na ordem, com o empate pela posição: do começo do trecho até ela. -/
theorem count_before : (nonNullPos ((p.rows (a ⟨q, hq⟩)).map fun r => (c.get r, r.val))).countP
      (fun y => ordLt t d y.1 x || (!ordLt t d x y.1 && decide (y.2 < (a ⟨q, hq⟩).val))) = q - blockStart (gcmp p) a q hq := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  rw [countP_nonNullPos]
  refine count_interval S _ _ _ (by omega) fun k => ?_
  have hP : ((c.get (a k)).any (fun y => ordLt t d y x || (!ordLt t d x y && decide ((a k).val < (a ⟨q, hq⟩).val)))) = true ↔
      (vkey c d).cmp (a k) (a ⟨q, hq⟩) = .lt ∨ (vkey c d).cmp (a k) (a ⟨q, hq⟩) ≠ .gt ∧ (a k).val < (a ⟨q, hq⟩).val := by
    rw [vkey_cmp c d _ hx, cmpOpt_lt, cmpOpt_gt]
    cases c.get (a k) <;> simp
  rw [Bool.and_eq_true, beq_iff_eq, hP]
  have hbf : ∀ {i j}, before (vcmp p (vkey c d).cmp) i j = true → p.g i = p.g j →
      (vkey c d).cmp i j = .lt ∨ (vkey c d).cmp i j = .eq ∧ i.val < j.val := fun h hg => by
    rw [before_iff, vcmp_of_g hg] at h; exact h
  constructor
  · rintro ⟨h, hg⟩
    by_cases hk : k.val < q
    · exact ⟨(start_s S q hq k.val (by omega)).mp hg, hk⟩
    · exfalso
      by_cases e : k.val = q
      · obtain rfl : k = ⟨q, hq⟩ := Fin.ext e
        rw [← vcmp_of_g (v := (vkey c d).cmp) hg, Std.ReflCmp.compare_self (cmp := vcmp p (vkey c d).cmp)] at h
        simp at h
      · have hb := S.lt ⟨q, hq⟩ k (by show q < k.val; omega)
        rw [← vcmp_of_g (v := (vkey c d).cmp) hg] at h
        rw [before_iff] at hb
        rcases hb with hb | ⟨hb, hv⟩
        · rw [swap_iff.2.2.mpr hb] at h; simp at h
        · rw [swap_iff.2.1.mpr hb] at h; simp at h; omega
  · rintro ⟨h, hk⟩
    have hg := (start_s S q hq k.val (by omega)).mpr h
    refine ⟨?_, hg⟩
    rcases hbf (S.lt k ⟨q, hq⟩ hk) hg with h | ⟨h, hv⟩
    · exact .inl h
    · exact .inr ⟨by rw [h]; simp, hv⟩

/-- Valores distintos menores: quantos empates o trecho tem antes deste. -/
theorem count_dense : (distinct ((nonNullPos ((p.rows (a ⟨q, hq⟩)).map fun r => (c.get r, r.val))).map (·.1))).countP (fun y => ordLt t d y x) + 1 =
    blockIdx (vcmp p (vkey c d).cmp) (gcmp p) a q hq := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  have zero : ∀ q (hq : q < n) (x : t.Val), c.get (a ⟨q, hq⟩) = some x → blockStart (gcmp p) a q hq = q →
      (distinct ((nonNullPos ((p.rows (a ⟨q, hq⟩)).map fun r => (c.get r, r.val))).map (·.1))).countP (fun y => ordLt t d y x) = 0 := by
    intro q hq x hx h0
    have h1 := count_lt h8 S q hq hx
    have := blockStart_le (C := vcmp p (vkey c d).cmp) (a := a) q hq
    rw [h0, show _ - q = 0 by omega, List.countP_eq_zero] at h1
    rw [List.countP_eq_zero]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (mem_of_distinct hy)
    exact h1 z hz
  have hrows : ∀ i j, p.g i = p.g j → p.rows i = p.rows j := fun i j e => by unfold Parts.rows; rw [e]
  induction q generalizing x with
  | zero => rw [blockIdx, zero 0 hq x hx rfl]
  | succ q ih =>
    have hl := ordLt_lawful t d
    rw [blockIdx]
    split
    · rename_i ht
      have hg := g_of_vcmp ht
      rw [vcmp_of_g hg, vkey_cmp c d _ hx] at ht
      have h1 := mt (cmpOpt_lt d (c.get (a ⟨q, by omega⟩)) x).mpr (by rw [ht]; simp)
      have h2 := (cmpOpt_gt d (c.get (a ⟨q, by omega⟩)) x).mp (by rw [ht]; simp)
      cases hx' : c.get (a ⟨q, by omega⟩) with
      | none => rw [hx'] at h2; simp at h2
      | some x' =>
        rw [hx'] at h1 h2
        simp only [Option.any_some, Bool.not_eq_true, Bool.not_eq_true'] at h1 h2
        rw [← ih (by omega) hx', hrows _ _ hg]
        congr 1
        apply List.countP_congr
        intro y _
        have t1 := @hl.trans_false y x' x
        have t2 := @hl.trans_false y x x'
        cases e1 : ordLt t d y x <;> cases e2 : ordLt t d y x' <;> simp_all
    · rename_i ht
      split
      · rename_i hg'
        have hg := (gcmp_eq p _ _).mp hg'
        have hlt : vcmp p (vkey c d).cmp (a ⟨q, by omega⟩) (a ⟨q + 1, hq⟩) = .lt := by
          have := S.nextC q hq
          cases h : vcmp p (vkey c d).cmp (a ⟨q, by omega⟩) (a ⟨q + 1, hq⟩) <;> simp_all
        rw [vcmp_of_g hg, vkey_cmp c d _ hx, cmpOpt_lt] at hlt
        cases hx' : c.get (a ⟨q, by omega⟩) with
        | none => rw [hx'] at hlt; simp at hlt
        | some x' =>
          rw [hx'] at hlt
          simp only [Option.any_some] at hlt
          rw [← ih (by omega) hx', hrows _ _ hg]
          congr 1
          -- menores que `x` são os menores ou iguais a `x'`
          have c1 := count_lt h8 S (q + 1) hq hx
          have c2 := count_le h8 S q (by omega) hx'
          rw [blockStart, ite_eq_right ht, blockStart, ite_eq_left hg'] at c1
          rw [blockEnd, dite_eq_left hq, ite_eq_right ht, hrows _ _ hg, ← c1] at c2
          have agree := countP_agree (fun y hy => by
            have t1 := @hl.trans_false y.1 x x'
            have hy : (!ordLt t d x' y.1) = true := hy
            cases e : ordLt t d y.1 x with
            | true => rfl
            | false =>
              have := hl.trans_false (Bool.not_eq_true' _ ▸ hy) e
              rw [hlt] at this; cases this) c2
          refine (countP_tie x' (pairwise_distinct _) (fun y hy => ?_) ?_)
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (mem_of_distinct hy)
            rw [← agree z hz, beq_ordLt t d]
            have := hl.asymm (a := z.1) (b := x')
            cases e1 : ordLt t d z.1 x' <;> cases e2 : ordLt t d x' z.1 <;> simp_all
          · refine distinct_any (List.mem_map.mpr ⟨(x', (a ⟨q, by omega⟩).val), ?_, rfl⟩)
            unfold nonNullPos
            rw [List.mem_filterMap]
            refine ⟨(c.get (a ⟨q, by omega⟩), (a ⟨q, by omega⟩).val), List.mem_map.mpr ⟨_, ?_, rfl⟩, by rw [hx']; rfl⟩
            unfold Parts.rows
            rw [List.mem_filter]
            exact ⟨List.mem_finRange _, by rw [hg]; simp⟩
      · rename_i hg
        rw [zero (q + 1) hq x hx (by rw [blockStart, ite_eq_right hg])]

end Spec

/-! ### As colunas -/

/-- Escreve um valor por linha, a partir dos limites da posição dela. -/
@[specialize] def fwd (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (T : Nat) (w : Nat → Nat → Nat → Nat → Nat → UInt64) (h0 : 0 < n) : ByteArray :=
  let k := links c d p perm T
  fwdGo (Bytes.get k) (permAt perm) w 0 h0 0 0 (endGo n (Bytes.get k) 0) 1 (ByteArray.replicate (n * 8) 0)

theorem fwd_spec (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (T w) (h0 : 0 < n) (h8 : n * 8 < USize.size)
    (S : Sorted (vcmp p (vkey c d).cmp) (gcmp p) (permAt perm)) :
    (fwd c d p perm T w h0).size = n * 8 ∧ ∀ k (hk : k < n), (Word.read (fwd c d p perm T w h0) (permAt perm ⟨k, hk⟩).val : UInt64) =
      w (blockStart (gcmp p) (permAt perm) k hk) (blockStart (vcmp p (vkey c d).cmp) (permAt perm) k hk)
        (blockEnd (vcmp p (vkey c d).cmp) (permAt perm) k hk) (blockIdx (vcmp p (vkey c d).cmp) (gcmp p) (permAt perm) k hk) k :=
  fwdGo_spec (links_ok c d p perm T) (fun i j h => (gcmp_eq p i j).mpr (g_of_vcmp h)) S.inj w 0 h0 0 0 _ _ _ (Buf.size_replicate _ _)
    (by rw [Buf.size_replicate]; exact h8) rfl rfl (endGo_eq (links_ok c d p perm T) 0 h0) rfl (fun _ _ h => by omega)

/-- A coluna de uma passada: nula onde a entrada é nula. -/
@[inline] def toCol (u : DType) (c : Column t n) (out : ByteArray) (h8 : n * 8 < USize.size) (hu : u.Store n = Buf UInt64 n) :
    Option (Column u n) :=
  if hz : out.size = n * 8 then some ⟨hu ▸ (⟨out, hz, by rw [hz]; exact h8⟩ : Buf UInt64 n), c.valid⟩ else none

/-- Postos inteiros. `none` se a conferência da ordem recusar. -/
def run (m : RankMethod) (d : Bool) (c : Column t n) (p : Parts n) (h8 : n * 8 < USize.size) (T : Nat) : Option (Column .int64 n) :=
  if h0 : 0 < n then
    match perm c d p (WinKern.tasks n T) with
    | none => none
    | some a => match m with
      | .min => toCol .int64 c (fwd c d p a.1 (WinKern.tasks n T) (fun s b _ _ _ => UInt64.ofNat (b - s + 1)) h0) h8 rfl
      | .max => toCol .int64 c (fwd c d p a.1 (WinKern.tasks n T) (fun s _ e _ _ => UInt64.ofNat (e - s)) h0) h8 rfl
      | .dense => toCol .int64 c (fwd c d p a.1 (WinKern.tasks n T) (fun _ _ _ k _ => UInt64.ofNat k) h0) h8 rfl
      | .ordinal => toCol .int64 c (fwd c d p a.1 (WinKern.tasks n T) (fun s _ _ _ q => UInt64.ofNat (q - s + 1)) h0) h8 rfl
  else none

/-- Postos médios. -/
def runAvg (d : Bool) (c : Column t n) (p : Parts n) (h8 : n * 8 < USize.size) (T : Nat) : Option (Column .float64 n) :=
  if h0 : 0 < n then
    match perm c d p (WinKern.tasks n T) with
    | none => none
    | some a => toCol .float64 c (fwd c d p a.1 (WinKern.tasks n T) (fun s b e _ _ => (Float.ofNat (b - s + 1 + (e - s)) / 2).toBits) h0) h8 rfl
  else none

theorem at_pos {u : DType} (c : Column t n) (p : Parts n) (i : Fin n) (F : t.Val → Nat → u.Val) :
    (((((p.rows i).map fun r => (c.get r, r.val)).map fun v => v.1.map fun x => F x v.2))[(p.before i).length]?).join =
      (c.get i).map fun x => F x i.val := by
  rw [List.map_map, List.getElem?_map, p.getElem?_rows]; rfl

section Ok
variable [OrdT t] {c : Column t n} {d : Bool} {p : Parts n} {h8 : n * 8 < USize.size}

omit [OrdT t] in
theorem get_of {u : DType} (c : Column t n) (data : u.Store n) (F : t.Val → u.Val) (i : Fin n)
    (h : ∀ x, c.get i = some x → u.load data i = F x) : (Column.get ⟨data, c.valid⟩ i) = (c.get i).map F := by
  have e : Column.validAt (⟨data, c.valid⟩ : Column u n) i = c.validAt i := rfl
  rw [Column.get_eq_validAt, e]
  rw [Column.get_eq_validAt] at h ⊢
  cases hv : c.validAt i with
  | false => rfl
  | true => rw [hv] at h; exact congrArg some (h _ rfl)

/-- Toda linha está em alguma posição. -/
theorem pos_of {C G : Fin n → Fin n → Ordering} {a : Fin n → Fin n} (S : Sorted C G a) (i : Fin n) : ∃ (q : Nat) (hq : q < n), a ⟨q, hq⟩ = i := by
  have := S.perm.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨q, e⟩ := List.mem_ofFn.mp this
  exact ⟨q.val, q.isLt, e⟩

theorem run_ok (m : RankMethod) {T : Nat} {out : Column .int64 n} (e : run m d c p h8 T = some out) (i : Fin n) :
    out.get i = (c.get i).map fun x => Int64.ofNat (rankSpec (ordLt t d) m ((p.rows i).map fun r => (c.get r, r.val)) x i.val) := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  unfold run at e
  split at e
  case isFalse => cases e
  rename_i h0
  split at e
  · cases e
  rename_i a _
  have S := sorted p (vkey c d).cmp a.2
  cases m <;> simp only at e <;> unfold toCol at e <;> split at e <;> cases e <;>
    refine get_of c _ _ i fun x hx => ?_ <;>
    obtain ⟨q, hq, rfl⟩ := pos_of S i <;>
    refine (congrArg UInt64.toInt64 ((fwd_spec c d p a.1 _ _ h0 h8 S).2 q hq)).trans ?_ <;>
    simp only [rankSpec]
  · rw [count_lt h8 S q hq hx]; rfl
  · rw [count_le h8 S q hq hx]; rfl
  · rw [count_dense h8 S q hq hx]; rfl
  · rw [count_before h8 S q hq hx]; rfl

theorem runAvg_ok {T : Nat} {out : Column .float64 n} (e : runAvg d c p h8 T = some out) (i : Fin n) :
    out.get i = (c.get i).map fun x => Float.ofNat (rankSpec (ordLt t d) .min ((p.rows i).map fun r => (c.get r, r.val)) x i.val +
      rankSpec (ordLt t d) .max ((p.rows i).map fun r => (c.get r, r.val)) x i.val) / 2 := by
  obtain ⟨_, _⟩ := vcmp_trans p c d h8
  unfold runAvg at e
  split at e
  case isFalse => cases e
  rename_i h0
  split at e
  · cases e
  rename_i a _
  have S := sorted p (vkey c d).cmp a.2
  unfold toCol at e
  split at e
  case isFalse => cases e
  cases e
  refine get_of c _ _ i fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := pos_of S i
  refine (congrArg Float.ofBits ((fwd_spec c d p a.1 _ _ h0 h8 S).2 q hq)).trans ?_
  simp only [rankSpec]
  rw [count_lt h8 S q hq hx, count_le h8 S q hq hx]
  exact Float.ofBits_toBits _

end Ok
end RankKern

namespace Expr
variable {σ : Schema} {t : DType}

local instance : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

theorem rankVals_map [OrdT t] (m : RankMethod) (d : Bool) (vs : List (Option t.Val × Nat)) :
    (rankVals (ordLt t d) t.enc m vs).map (·.map Int64.ofNat) =
      vs.map fun v => v.1.map fun x => Int64.ofNat (rankSpec (ordLt t d) m vs x v.2) := by
  rw [rankVals_eq (ordLt_lawful t d) t.enc t.enc_spec, List.map_map]
  apply List.map_congr_left; intro v _; obtain ⟨o, i⟩ := v; cases o <;> rfl

/-- `.rank(method, descending=…)`: o posto de cada valor, de 1 em diante; nulo fica nulo.
`descending := true` dá o posto 1 ao maior. Para a média dos empates (o padrão do polars), use
`rankAverage`. -/
def rank [OrdT t] (e : Expr σ t) (method : RankMethod) (descending : Bool := false) : WinExpr σ .int64 :=
  { name := s!"rank[{method.toStr}{if descending then ", descending" else ""}]", e, P := .nil
    f := fun vs => (rankVals (ordLt t descending) t.enc method vs).map (·.map Int64.ofNat)
    kern := some (.split (.orLists (RankKern.run method descending) fun c p h T out e i => by
      rw [RankKern.run_ok method e i, rankVals_map]
      exact (RankKern.at_pos (u := .int64) c p i fun x q => Int64.ofNat (rankSpec (ordLt t descending) method _ x q)).symm)
      (by rw [show (fun vs => (rankVals (ordLt t descending) t.enc method vs).map (·.map Int64.ofNat)) = _ from funext (rankVals_map method descending)]
          exact posFree_rank (fun vs x i => Int64.ofNat (rankSpec (ordLt t descending) method vs x i))
            fun L v φ hφ x r => congrArg Int64.ofNat (rankSpec_map method L v φ hφ x r))) }

/-- `.rank(descending=…)`, com a média dos postos em cada empate. -/
def rankAverage [OrdT t] (e : Expr σ t) (descending : Bool := false) : WinExpr σ .float64 :=
  { name := s!"rank[average{if descending then ", descending" else ""}]", e, P := .nil
    f := fun vs => rankAvgVals (ordLt t descending) vs
    kern := some (.split (.orLists (RankKern.runAvg descending) fun c p h T out e i => by
      rw [RankKern.runAvg_ok e i, rankAvgVals_eq (ordLt_lawful t descending)]
      exact (RankKern.at_pos (u := .float64) c p i fun x q => Float.ofNat (rankSpec (ordLt t descending) .min _ x q +
        rankSpec (ordLt t descending) .max _ x q) / 2).symm)
      (by rw [show (fun vs => rankAvgVals (ordLt t descending) vs) = _ from funext (rankAvgVals_eq (ordLt_lawful t descending))]
          exact posFree_rank (fun vs x i => Float.ofNat (rankSpec (ordLt t descending) .min vs x i + rankSpec (ordLt t descending) .max vs x i) / 2)
            fun L v φ hφ x r => by rw [rankSpec_map .min L v φ hφ x r, rankSpec_map .max L v φ hφ x r])) }

/-- **Especificação de `rank`**: cada valor não nulo recebe o posto por contagem (`rankSpec`) dentro
da sua partição. -/
theorem rank_f [OrdT t] (e : Expr σ t) (m : RankMethod) (d : Bool) (vs : List (Option t.Val × Nat)) :
    (e.rank m d).f vs = vs.map fun v => v.1.map fun x => Int64.ofNat (rankSpec (ordLt t d) m vs x v.2) :=
  rankVals_map m d vs

/-- **Especificação de `rankAverage`**: a média entre o menor e o maior posto do empate. -/
theorem rankAverage_f [OrdT t] (e : Expr σ t) (d : Bool) (vs : List (Option t.Val × Nat)) :
    (e.rankAverage d).f vs = vs.map fun v => v.1.map fun x =>
      Float.ofNat (rankSpec (ordLt t d) .min vs x v.2 + rankSpec (ordLt t d) .max vs x v.2) / 2 :=
  rankAvgVals_eq (ordLt_lawful t d) vs

end Expr
end Tabulean
