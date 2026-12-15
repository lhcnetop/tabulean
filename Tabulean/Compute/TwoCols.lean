import Tabulean.Compute.VecOps

/-! # Contas entre duas colunas que dão nulo para alguns divisores

`Kern2.guardR bad g` é a versão por coluna de `fun x y => if bad y then none else some (g x y)`, a forma de `%` e `//`: um laço
calcula todos os valores e outro procura um `y` proibido. Só quando há algum é montado um bitmap novo; sem nenhum, a validade é a
de `Kern2.total`, sem cópia. -/

namespace Tabulean

/-- Nenhuma linha a partir de `k` tem `p`? -/
@[specialize] def noneFrom {n : Nat} (nU : USize) (hn : nU.toNat = n) (p : (k : USize) → k.toNat < n → Bool) (k : USize) : Bool :=
  if h : k < nU then
    if p k (hn ▸ USize.lt_iff_toNat_lt.mp h) then false else noneFrom nU hn p (k + 1)
  else true
termination_by n - k.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [usize_toNat_succ k nU h]; omega

theorem noneFrom_spec {n : Nat} {nU : USize} {hn : nU.toNat = n} {p : (k : USize) → k.toNat < n → Bool} (g : Fin n → Bool)
    (e : ∀ k h, p k h = g ⟨k.toNat, h⟩) (k : USize) (h : noneFrom nU hn p k = true) (i : Fin n) (hi : k.toNat ≤ i.val) : g i = false := by
  induction k using noneFrom.induct (p := p) (hn := hn) with
  | case1 k hk hp => rw [noneFrom, dite_eq_left hk, if_pos hp] at h; cases h
  | case2 k hk hp ih =>
    rw [noneFrom, dite_eq_left hk, if_neg hp] at h
    by_cases e' : k.toNat = i.val
    · rw [e] at hp
      have : (⟨k.toNat, hn ▸ USize.lt_iff_toNat_lt.mp hk⟩ : Fin n) = i := Fin.ext e'
      rw [this] at hp; simpa using hp
    · exact ih h (by have := usize_toNat_succ k nU hk; omega)
  | case3 k hk => exact absurd (USize.lt_iff_toNat_lt.mpr (by have := i.isLt; omega)) hk

/-- Nulo onde o segundo operando é proibido (`bad`); nas outras linhas, `g`. -/
@[inline] def Kern2.guardR {t u v : DType} (bad : u.Val → Bool) (g : t.Val → u.Val → v.Val) :
    Kern2 (t := t) (u := u) (v := v) (fun x y => if bad y then none else some (g x y)) where
  run {n} h a b := match b with
    | .lit none => Opd.nulls v n h
    | .lit (some y) => if bad y then Opd.nulls v n h else (Kern2.total (t := t) (u := u) (v := v) g).run h a (.lit (some y))
    | .win b qb hb =>
      let r := (Kern2.total (t := t) (u := u) (v := v) g).run h a (.win b qb hb)
      let ob := USize.ofNat (8 * qb)
      if noneFrom (USize.ofNat n) (toNat_ofNat_lt (by omega)) (fun k hk => bad (u.loadOff b.data (8 * qb) ob rfl k (by omega))) 0 then r
      else { data := r.data, valid := andValid h r.valid (some (Bitmap.ofFnB n (fun i => !bad (u.load b.data ⟨8 * qb + i.val, by omega⟩)) h)) }
  ok {n} h a b i := by
    match b with
    | .lit none =>
      refine (Opd.get_nulls h i).trans ?_
      show none = match a.get i, (none : Option u.Val) with | some x, some y => (if bad y then none else some (g x y)) | _, _ => none
      cases a.get i <;> rfl
    | .lit (some y) =>
      show (if bad y then Opd.nulls v n h else _ : Column v n).get i =
        match a.get i, (some y : Option u.Val) with | some x, some y => (if bad y then none else some (g x y)) | _, _ => none
      split
      · rename_i hy
        rw [Opd.get_nulls]; cases a.get i <;> simp [hy]
      · rename_i hy
        refine (Kern2.ok _ h _ _ i).trans ?_
        show (match a.get i, (some y : Option u.Val) with | some x, some y => some (g x y) | _, _ => none) = _
        cases a.get i <;> simp [hy]
    | .win b qb hb =>
      have hr := (Kern2.total (t := t) (u := u) (v := v) g).ok h a (.win b qb hb) i
      dsimp only
      generalize (Kern2.total (t := t) (u := u) (v := v) g).run h a (.win b qb hb) = r at hr ⊢
      have hw := Opd.get_win b qb hb i
      generalize (Opd.win b qb hb).get i = y at hr hw ⊢
      generalize a.get i = x at hr ⊢
      split
      · rename_i hn
        have hb' := noneFrom_spec (fun i => bad (u.load b.data ⟨8 * qb + i.val, by omega⟩)) (fun k hk => by rw [DType.loadOff_eq]) 0 hn i (Nat.zero_le _)
        rw [hr, hw]
        cases vget (winValid b.valid qb n hb) i <;> cases x <;> simp_all
      · rw [Column.get_eq_vget] at hr
        rw [Column.get_eq_vget, vget_andValid]
        have hm : vget (some (Bitmap.ofFnB n (fun i => !bad (u.load b.data ⟨8 * qb + i.val, by omega⟩)) h)) i =
            !bad (u.load b.data ⟨8 * qb + i.val, by omega⟩) := by simp only [vget, Bitmap.ofFnB_eq, Bitmap.get_ofFn]
        rw [hm, hw]
        rw [hw] at hr
        cases hy : bad (u.load b.data ⟨8 * qb + i.val, by omega⟩)
        · rw [Bool.not_false, Bool.and_true, hr]
          cases vget (winValid b.valid qb n hb) i <;> cases x <;> simp_all
        · rw [Bool.not_true, Bool.and_false]
          cases vget (winValid b.valid qb n hb) i <;> cases x <;> simp_all

end Tabulean
