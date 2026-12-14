import Tabulean.Api.Window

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

namespace Expr
variable {σ : Schema} {t : DType}

local instance : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

/-- `.rank(method, descending=…)`: o posto de cada valor, de 1 em diante; nulo fica nulo.
`descending := true` dá o posto 1 ao maior. Para a média dos empates (o padrão do polars), use
`rankAverage`. -/
def rank [OrdT t] (e : Expr σ t) (method : RankMethod) (descending : Bool := false) : WinExpr σ .int64 :=
  { name := s!"rank[{method.toStr}{if descending then ", descending" else ""}]", e, P := .nil
    f := fun vs => (rankVals (ordLt t descending) t.enc method vs).map (·.map Int64.ofNat) }

/-- `.rank(descending=…)`, com a média dos postos em cada empate. -/
def rankAverage [OrdT t] (e : Expr σ t) (descending : Bool := false) : WinExpr σ .float64 :=
  { name := s!"rank[average{if descending then ", descending" else ""}]", e, P := .nil
    f := fun vs => rankAvgVals (ordLt t descending) vs }

/-- **Especificação de `rank`**: cada valor não nulo recebe o posto por contagem (`rankSpec`) dentro
da sua partição. -/
theorem rank_f [OrdT t] (e : Expr σ t) (m : RankMethod) (d : Bool) (vs : List (Option t.Val × Nat)) :
    (e.rank m d).f vs = vs.map fun v => v.1.map fun x => Int64.ofNat (rankSpec (ordLt t d) m vs x v.2) := by
  show (rankVals _ _ _ _).map _ = _
  rw [rankVals_eq (ordLt_lawful t d) t.enc t.enc_spec, List.map_map]
  apply List.map_congr_left; intro v _; obtain ⟨o, i⟩ := v; cases o <;> rfl

/-- **Especificação de `rankAverage`**: a média entre o menor e o maior posto do empate. -/
theorem rankAverage_f [OrdT t] (e : Expr σ t) (d : Bool) (vs : List (Option t.Val × Nat)) :
    (e.rankAverage d).f vs = vs.map fun v => v.1.map fun x =>
      Float.ofNat (rankSpec (ordLt t d) .min vs x v.2 + rankSpec (ordLt t d) .max vs x v.2) / 2 :=
  rankAvgVals_eq (ordLt_lawful t d) vs

end Expr
end Tabulean
