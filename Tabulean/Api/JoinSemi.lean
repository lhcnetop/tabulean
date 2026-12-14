import Tabulean.Api.JoinWith

/-! # `semiJoin` e `antiJoin` com `nullsEqual`

`df.semiJoin other on (nullsEqual := true)`: nulo casa com nulo, como em `joinWith` (`JoinCols.rel`). A tabela é a de
`JoinKeys.keyPairs`, e daqui sai só a lista das linhas da esquerda com par. -/

namespace Tabulean
namespace JoinKeys
variable {nl nr : Nat} {κ : Schema} {k : String} {t : DType}

/-- Se um dos lados não tem nulos nas chaves, `nullsEqual` não muda nada. -/
theorem relN_eq_rel (nullsEqual : Bool) (cl : Cols κ nl) (cr : Cols κ nr) (h : (nullsEqual && (hasNulls cl && hasNulls cr)) = false)
    (i : Fin nl) (r : Fin nr) : relN nullsEqual (cl.row i) (cr.row r) = rel (cl.row i) (cr.row r) := by
  rw [← relN_false]
  cases nullsEqual with
  | false => rfl
  | true =>
    show (cl.row i == cr.row r) = ((cl.row i).noNulls && cl.row i == cr.row r)
    cases hc : hasNulls cl with
    | false => rw [noNulls_of cl hc]; rfl
    | true =>
      rw [hc] at h
      cases e : (cl.row i == cr.row r) with
      | false => simp
      | true => rw [noNulls_congr _ _ e, noNulls_of cr (by simpa using h)]; rfl

/-- Linhas da esquerda com par (`keep = true`) ou sem par, em que nulo é igual a nulo. -/
def idxN (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (T : Nat) : Array (Fin nl) :=
  match cl, cr with
  | .cons _ c cs, .cons _ d ds =>
    withEq (fillOf c d hl hr) (flagOf c d hl hr :: pairsOfN hl hr cs ds) hl hr (idxRun keep (by omega) T none none)

theorem idxN_eq (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (hr32 : nr < 2 ^ 32) (T : Nat) :
    idxN cl cr keep hl hr T = DataFrame.selIdx nl fun i =>
      (!((List.finRange nr).filter fun r => relN true (cl.row i) (cr.row r)).isEmpty) == keep := by
  cases cl with | cons _ c cs =>
  cases cr with | cons _ d ds =>
  unfold idxN
  obtain ⟨ha, hb, eq, K, e⟩ := withEq_spec (fillOf c d hl hr) (flagOf c d hl hr :: pairsOfN hl hr cs ds) hl hr
    (idxRun keep (by omega) T none none)
  simp only
  rw [e]
  have S : Chain.Sides (validOf (none : Option (Bitmap nr))) hb ha eq := ⟨hr32, by omega, K.hash⟩
  unfold idxRun
  simp only [DataFrame.selIdxT_eq]
  congr 1; funext i
  have hm : Chain.matchesOf (validOf (none : Option (Bitmap nl))) (fun i => i) (validOf (none : Option (Bitmap nr))) eq i =
      (List.finRange nr).filter fun r => relN true ((Cols.cons k c cs).row i) ((Cols.cons k d ds).row r) := by
    unfold Chain.matchesOf
    simp only [validOf, Bool.true_and, ite_true]
    apply List.filter_congr
    intro r _
    show _ = ((Cols.cons k c cs).row i == (Cols.cons k d ds).row r)
    rw [Row.beq_comm, ← pairsOfN_eq hl hr (.cons k c cs) (.cons k d ds) i r, K.eq_all]; rfl
  have := Chain.anyGo_matches S (validOf (none : Option (Bitmap nl))) (fun i => i) (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) i
  rw [hm] at this
  exact congrArg (· == keep) this

/-- Alguma linha é nula? -/
def anyNull {n : Nat} (v : Option (Bitmap n)) : Bool :=
  match v with
  | none => false
  | some b => foldR (fun a i => a || !b.get i) 0 n false

theorem anyNull_eq {n : Nat} (v : Option (Bitmap n)) : anyNull v = (List.finRange n).any fun i => !validOf v i := by
  have key : ∀ (p : Fin n → Bool) (l : List (Fin n)) (a : Bool), l.foldl (fun a i => a || p i) a = (a || l.any p) := by
    intro p l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]
  cases v with
  | none => exact (List.any_eq_false.mpr fun i _ => by simp [validOf]).symm
  | some b => show foldR _ 0 n false = _; rw [foldR_full, key, Bool.false_or]; rfl

theorem any_filter {α : Type} (p : α → Bool) (l : List α) : l.any p = !(l.filter p).isEmpty := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.any_cons, List.filter_cons]; cases p r <;> simp [ih]

theorem relN_some (e : Bool) (x : t.Val) (b : Option t.Val) : relN (κ := [(k, t)]) e (some x, ()) (b, ()) = (b == some x) := by
  have h : (some x == b && true) = (b == some x) := by
    rw [Bool.and_true]
    cases b with
    | none => rfl
    | some y => exact t.beq_comm x y
  cases e
  · exact h
  · exact h

theorem relN_none (e : Bool) (b : Option t.Val) : relN (κ := [(k, t)]) e (none, ()) (b, ()) = (e && b.isNone) := by
  cases e <;> cases b <;> rfl

/-- Linhas da esquerda com par ou sem par. Com uma chave só, uma linha nula casa com todos os nulos da direita ou com nada. -/
def keyIdx (nullsEqual : Bool) (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) :=
  match κ, cl, cr with
  | [], .cons _ c _, .cons _ d _ => matchIdxN c d (nullsEqual && anyNull d.valid) keep hl hr T
  | _ :: _, cl, cr => if nullsEqual && (hasNulls cl && hasNulls cr) then idxN cl cr keep hl hr T else idx cl cr keep hl hr T

theorem keyIdx_eq (nullsEqual : Bool) (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    keyIdx nullsEqual cl cr keep hl hr T = DataFrame.selIdx nl fun i =>
      (!((List.finRange nr).filter fun r => relN nullsEqual (cl.row i) (cr.row r)).isEmpty) == keep := by
  unfold keyIdx
  split
  · rename_i c x d y
    cases x; cases y
    rw [matchIdxN_eq _ _ _ _ _ _ hr32]
    congr 1; funext i
    congr 1
    unfold matchRows
    rw [c.get_eq_validAt, ← validOf_eq]
    show _ = !((List.finRange nr).filter fun r => relN (κ := [(k, t)]) nullsEqual (c.get i, ()) (d.get r, ())).isEmpty
    cases hv : validOf c.valid i with
    | true =>
      have hc : c.get i = some (t.load c.data i) := by rw [c.get_eq_validAt, ← validOf_eq, hv]; rfl
      rw [hc]
      simp only [ite_true]
      congr 2
      apply List.filter_congr
      intro r _
      exact (relN_some nullsEqual _ _).symm
    | false =>
      have hc : c.get i = none := by rw [c.get_eq_validAt, ← validOf_eq, hv]; rfl
      rw [hc, anyNull_eq]
      simp only [relN_none]
      cases nullsEqual with
      | false => simp
      | true =>
        have e : ∀ r : Fin nr, (d.get r).isNone = !validOf d.valid r := by
          intro r
          rw [d.get_eq_validAt, ← validOf_eq]
          cases validOf d.valid r <;> rfl
        simp only [e, Bool.true_and]
        exact any_filter _ _
  · split
    · rename_i h
      rw [(Bool.and_eq_true_iff.mp h).1]; exact idxN_eq _ _ keep hl hr hr32 T
    · rename_i h
      simp only [relN_eq_rel nullsEqual _ _ (by simpa using h)]
      exact idx_eq _ _ keep hl hr hr32 T

end JoinKeys

/-- As chaves `on` com a regra de nulos de `joinWith`. -/
@[reducible] def JoinOn.ofCols {σ τ : Schema} {K : Type} (on : K) (nullsEqual : Bool) [J : JoinCols σ τ on] : JoinOn σ τ on where
  rel := JoinCols.rel on nullsEqual
  inner cl cr h h' T := JoinKeys.keyPairs nullsEqual (J.left cl) (J.right cr) (fun r => r) none h h' T
  inner_spec cl cr h h' T h32 := by
    have := JoinKeys.keyPairs_spec nullsEqual (J.left cl) (J.right cr) (fun r => r) none h h' h32 T
    simp only [J.left_cols, J.right_cols] at this
    rw [flatMap_miss_none] at this
    exact this
  left {_ nr} cl cr h h' T := JoinKeys.keyPairs nullsEqual (J.left cl) (J.right cr) (fun r => r.val) (some nr) h h' T
  left_spec {_ nr} cl cr h h' T h32 := by
    have := JoinKeys.keyPairs_spec nullsEqual (J.left cl) (J.right cr) (fun r => r.val) (some nr) h h' h32 T
    simp only [J.left_cols, J.right_cols] at this
    exact this
  idx cl cr keep h h' T := JoinKeys.keyIdx nullsEqual (J.left cl) (J.right cr) keep h h' T
  idx_eq cl cr keep h h' T h32 := by
    rw [JoinKeys.keyIdx_eq _ _ _ _ _ _ h32]; simp only [J.left_cols, J.right_cols]; rfl

instance {σ τ : Schema} {K : Type} {on : K} [JoinCols σ τ on] : JoinOnNulls σ τ on true := ⟨JoinOn.ofCols on true⟩

namespace DataFrame
variable {σ τ : Schema} {K : Type}

/-- **Especificação de `semiJoin` com `nullsEqual`**: as linhas com algum par, em que nulo é igual a nulo. -/
theorem toRows_semiJoinNulls (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinCols σ τ on] :
    (df.semiJoin other on (nullsEqual := true)).toRows = df.toRows.filter fun l => !(other.toRows.filter (JoinCols.rel on true l)).isEmpty :=
  @toRows_semiJoinOn σ τ K df other on (JoinOn.ofCols on true)

/-- **Especificação de `antiJoin` com `nullsEqual`**: as linhas sem nenhum par, em que nulo é igual a nulo. -/
theorem toRows_antiJoinNulls (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinCols σ τ on] :
    (df.antiJoin other on (nullsEqual := true)).toRows = df.toRows.filter fun l => (other.toRows.filter (JoinCols.rel on true l)).isEmpty :=
  @toRows_antiJoinOn σ τ K df other on (JoinOn.ofCols on true)

end DataFrame
end Tabulean
