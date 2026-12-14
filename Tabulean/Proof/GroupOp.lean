import Tabulean.Compute.GroupOp
import Tabulean.Proof.FloatKey

/-! # Leis das operações `maxU`, `minF` e `maxF` do `groupAgg`

Fora `NaN`, o `<` de `Float` é uma ordem fraca (`lt_trans`, `not_lt_trans`), o que basta para
escolher o melhor valor bloco a bloco (`extF_run`). Vem do modelo lógico de `Float` do Lean: a
forma desempacotada vira uma tripla de inteiros comparada em ordem lexicográfica (`lt_iff`). -/

namespace Tabulean.GAgg.FloatLt
open Float.Model Float.Model.UnpackedFloat

/-- Classe, expoente e mantissa com sinal. -/
def key : UnpackedFloat → Int × Int × Int
  | .notANumber => (0, 0, 0)
  | .infinity .negative => (-2, 0, 0)
  | .infinity .positive => (2, 0, 0)
  | .zero _ => (0, 0, 0)
  | .finite .negative m e _ => (-1, -e, -m)
  | .finite .positive m e _ => (1, e, m)

def lex (a b : Int × Int × Int) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

instance (a b : Int × Int × Int) : Decidable (lex a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem ult_iff (a b : UnpackedFloat) : a.lt b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ lex (key a) (key b) := by
  have hc : ∀ x y : Nat, compare x y = .lt ↔ x < y := fun _ _ => Nat.compare_eq_lt
  have hi : ∀ x y : Int, compare x y = .lt ↔ x < y := fun _ _ => Int.compare_eq_lt
  have hg : ∀ x y : Nat, compare x y = .gt ↔ y < x := fun _ _ => Nat.compare_eq_gt
  have hj : ∀ x y : Int, compare x y = .gt ↔ y < x := fun _ _ => Int.compare_eq_gt
  have he : ∀ x y : Int, compare x y = .eq ↔ x = y := fun _ _ => Int.compare_eq_eq
  cases a with
  | notANumber => simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN]
  | infinity s =>
    cases b with
    | infinity t => cases s <;> cases t <;> decide
    | notANumber => cases s <;> decide
    | zero t => cases s <;> cases t <;> decide
    | finite t m e h => cases s <;> cases t <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]
  | zero s =>
    cases b with
    | infinity t => cases s <;> cases t <;> decide
    | notANumber => cases s <;> decide
    | zero t => cases s <;> cases t <;> decide
    | finite t m e h => cases t <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]
  | finite s m e h =>
    cases b with
    | infinity t => cases s <;> cases t <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]
    | notANumber => cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN]
    | zero t => cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]
    | finite t m' e' h' =>
      cases s <;> cases t <;>
        simp [UnpackedFloat.lt, UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex, Ordering.then_eq_lt,
          Ordering.swap_eq_lt, Ordering.then_eq_gt, hc, hi, hg, hj, he] <;> omega

theorem lt_iff (a b : Float) : a < b ↔ a.isNaN = false ∧ b.isNaN = false ∧
    lex (key a.toModel.unpack) (key b.toModel.unpack) := ult_iff _ _

theorem lt_trans {a b c : Float} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff] at *
  refine ⟨h1.1, h2.2.1, ?_⟩
  have h1 := h1.2.2; have h2 := h2.2.2
  unfold lex at *; omega

theorem not_lt_trans {a b c : Float} (hb : b.isNaN = false) (h1 : ¬ a < b) (h2 : ¬ b < c) : ¬ a < c := by
  rw [lt_iff] at *
  intro h
  have h1 : ¬ lex _ _ := fun l => h1 ⟨h.1, hb, l⟩
  have h2 : ¬ lex _ _ := fun l => h2 ⟨hb, h.2.1, l⟩
  have h := h.2.2
  unfold lex at *; omega

/-- Todo `NaN` é o mesmo `Float`. -/
theorem nan_eq {a b : Float} (ha : a.isNaN = true) (hb : b.isNaN = true) : a = b := by
  have hn : ∀ x : Float, x.isNaN = true → x.toModel.unpack = .notANumber := by
    intro x h
    have h : x.toModel.unpack.isNaN = true := h
    cases e : x.toModel.unpack <;> simp [e, UnpackedFloat.isNaN] at h ⊢
  have := (FloatKey.unpack_inj64 a b).mp ((hn a ha).trans (hn b hb).symm)
  rw [← Float.ofBits_toBits a, this, Float.ofBits_toBits]

end Tabulean.GAgg.FloatLt

namespace Tabulean.GAgg
open FloatLt

theorem nanW_iff (x : UInt64) : nanW x = true ↔ FloatKey.isNan64 x := by
  rw [← FloatKey.nanTest64]; exact decide_eq_true_iff

theorem nanW_eq (x : UInt64) : nanW x = (Float.ofBits x).isNaN := by
  classical
  have hc : (Float.ofBits 0x7FF8000000000000).isNaN = true := by decide +kernel
  by_cases h : nanW x = true
  · have e := FloatKey.bits_ofBits64 x
    rw [ite_eq_left ((nanW_iff x).mp h)] at e
    have : Float.ofBits x = Float.ofBits 0x7FF8000000000000 := by rw [← e, Float.ofBits_toBits]
    rw [h, this, hc]
  · have e := FloatKey.bits_ofBits64 x
    rw [ite_eq_right (fun k => h ((nanW_iff x).mpr k))] at e
    cases hn : (Float.ofBits x).isNaN with
    | false => simpa using h
    | true =>
      have e2 := nan_eq hn hc
      rw [e2, FloatKey.bits_ofBits64, ite_self] at e
      subst e
      exact absurd (by decide) h

/-- Passar pelos bits só troca um `NaN` pelo canônico. -/
theorem toBits_ofBits (x : UInt64) : (Float.ofBits x).toBits = if nanW x then 0x7FF8000000000000 else x := by
  classical
  rw [FloatKey.bits_ofBits64]
  simp only [nanW_iff]

theorem better_nan {mx : Bool} {a b : UInt64} (h : betterF mx a b = true) : nanW a = false ∧ nanW b = false := by
  rw [nanW_eq, nanW_eq]
  unfold betterF at h
  cases mx <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at h <;> rw [lt_iff] at h
  · exact ⟨h.2.1, h.1⟩
  · exact ⟨h.1, h.2.1⟩

theorem better_trans {mx : Bool} {a b c : UInt64} (h1 : betterF mx a b = true) (h2 : betterF mx b c = true) :
    betterF mx a c = true := by
  unfold betterF at *
  cases mx <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at *
  · exact lt_trans h2 h1
  · exact lt_trans h1 h2

theorem not_better_trans {mx : Bool} {a b c : UInt64} (hb : nanW b = false) (h1 : betterF mx a b = false)
    (h2 : betterF mx b c = false) : betterF mx a c = false := by
  rw [nanW_eq] at hb
  unfold betterF at *
  cases mx <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_false_iff_not] at *
  · exact not_lt_trans hb h2 h1
  · exact not_lt_trans hb h1 h2

/-- Escolher o melhor valor é associativo. -/
theorem pickF_assoc (mx : Bool) (a b c : UInt64) : pickF mx a (pickF mx b c) = pickF mx (pickF mx a b) c := by
  have N1 := @better_nan mx a b
  have N2 := @better_nan mx b c
  have N3 := @better_nan mx a c
  have T1 := @better_trans mx a b c
  have T2 := @not_better_trans mx a b c
  unfold pickF
  cases hab : betterF mx a b <;> cases hbc : betterF mx b c <;> cases hac : betterF mx a c <;>
    cases ha : nanW a <;> cases hb : nanW b <;> cases hc : nanW c <;> simp_all

/-- `minU` ou `maxU`. -/
def Op.extU (mx : Bool) : Op := if mx then .maxU else .minU

theorem extU_run (mx : Bool) (l : List (Option UInt64 × Nat)) : (Op.extU mx).blocks l = (Op.extU mx).run l :=
  Op.blocks_eq_run _ (fun p => by cases mx <;> simp [Op.extU, Op.mrg, Op.mrgS, Op.mrgC]) (fun p q x => by
    cases mx <;>
    · simp only [Op.extU, Bool.false_eq_true, ite_true, ite_false, Op.mrg, Op.add, Op.mrgS, Op.mrgC, Op.addS, Op.addC,
        Prod.mk.injEq, UInt64.add_assoc, and_true]
      simp only [UInt64.lt_iff_toNat_lt]
      repeat' split
      all_goals first | rfl | (apply UInt64.toNat_inj.mp; omega)) l

/-- `minF` ou `maxF`. -/
def Op.extF (mx : Bool) : Op := if mx then .maxF else .minF

theorem extF_add (mx : Bool) (p : Op.St) (x : UInt64) : (Op.extF mx).add p x =
    (if p.2 = 0 then (if nanW x then 0x7FF8000000000000 else x) else pickF mx p.1 x,
     if p.2 = 0 then (if nanW x then 2 else 1) else p.2) := by
  cases mx <;> simp [Op.extF, Op.add, Op.addS, Op.addC]

theorem extF_mrg (mx : Bool) (p q : Op.St) : (Op.extF mx).mrg p q =
    (if q.2 = 0 then p.1 else if p.2 = 0 then q.1 else pickF mx p.1 q.1, if p.2 = 0 then q.2 else p.2) := by
  cases mx <;> simp [Op.extF, Op.mrg, Op.mrgS, Op.mrgC]

theorem nanW_canon : nanW 0x7FF8000000000000 = true := by decide

/-- `pickF` não distingue um `NaN` do canônico. -/
theorem pickF_canon (mx : Bool) (a x : UInt64) :
    pickF mx a (if nanW x then 0x7FF8000000000000 else x) = pickF mx a x := by
  cases h : nanW x with
  | false => rfl
  | true =>
    have h1 : betterF mx a x = false := by
      cases e : betterF mx a x with | false => rfl | true => rw [(better_nan e).2] at h; cases h
    have h2 : betterF mx a 0x7FF8000000000000 = false := by
      cases e : betterF mx a 0x7FF8000000000000 with
      | false => rfl
      | true => have := (better_nan e).2; rw [nanW_canon] at this; cases this
    simp [pickF, h, h1, h2, nanW_canon]

/-- O par não distingue os bits do buffer dos bits do `Float` que eles representam. -/
theorem extF_add_bits (mx : Bool) (p : Op.St) (x : UInt64) :
    (Op.extF mx).add p x = (Op.extF mx).add p (Float.ofBits x).toBits := by
  rw [toBits_ofBits, extF_add, extF_add, pickF_canon]
  cases hx : nanW x <;> simp [hx, nanW_canon]

theorem extF_run (mx : Bool) (l : List (Option UInt64 × Nat)) : (Op.extF mx).blocks l = (Op.extF mx).run l := by
  apply Op.blocks_eq_run
  · intro p
    rw [extF_mrg]
    obtain ⟨s, c⟩ := p
    by_cases h : c = 0 <;> simp [h]
  · intro p q x
    obtain ⟨s, c⟩ := p
    obtain ⟨s', c'⟩ := q
    have h12 : ∀ b : Bool, (if b then (2 : UInt64) else 1) ≠ 0 := by intro b; cases b <;> decide
    rw [extF_add, extF_mrg, extF_mrg, extF_add]
    by_cases hc : c = 0 <;> by_cases hc' : c' = 0 <;>
      simp only [hc, hc', h12, ite_true, ite_false, pickF_canon, pickF_assoc]

/-! ## O que o par significa -/

/-- Fica o primeiro valor; um seguinte o substitui se for estritamente melhor. É a forma de
`minVals` e `maxVals`. -/
def best {α : Type} (better : α → α → Bool) (acc : Option α) (xs : List α) : Option α :=
  xs.foldl (fun acc x => match acc with | none => some x | some m => if better m x then some x else some m) acc

theorem best_some {α : Type} (better : α → α → Bool) (xs : List α) (m : α) : ∃ r, best better (some m) xs = some r := by
  induction xs generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons x xs ih =>
    show ∃ r, best better (if better m x then some x else some m) xs = some r
    split <;> exact ih _

/-- **`min`/`max` por palavras**: se a codificação preserva a ordem, o kernel acha o valor da definição. -/
theorem extU_spec (mx : Bool) {α : Type} (enc : α → UInt64) (dec : UInt64 → α) (better : α → α → Bool)
    (hd : ∀ x, dec (enc x) = x)
    (hb : ∀ a b, better a b = true ↔ if mx then enc a < enc b else enc b < enc a)
    (vs : List (Option α × Nat)) (hl : vs.length < 2 ^ 31) :
    best better none (vs.filterMap (·.1)) =
      let p := (Op.extU mx).blocks (vs.map fun r => (r.1.map enc, r.2))
      if p.2 = 0 then none else some (dec (if mx then p.1 else ~~~p.1)) := by
  have hc := Op.blocks_snd (Op.extU mx) (by cases mx <;> rfl) (vs.map fun r => (r.1.map enc, r.2))
  -- a 1ª palavra guarda o melhor valor até aqui
  have hs : ∀ (vs : List (Option α × Nat)) (p : Op.St) (acc : Option α),
      p.1 = (match acc with | none => 0 | some m => if mx then enc m else ~~~(enc m)) →
      ((vs.map fun r => (r.1.map enc, r.2)).foldl (Op.extU mx).addO p).1 =
        match best better acc (vs.filterMap (·.1)) with | none => 0 | some m => if mx then enc m else ~~~(enc m) := by
    intro vs
    induction vs with
    | nil => intro p acc h; exact h
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro p acc h
      cases o with
      | none => exact ih p acc h
      | some x =>
        refine ih _ _ ?_
        show ((Op.extU mx).add p (enc x)).1 = _
        cases acc with
        | none =>
          cases mx <;> simp only [Op.extU, Bool.false_eq_true, ite_true, ite_false, Op.add, Op.addS] at h ⊢ <;> rw [h] <;>
            simp only [UInt64.lt_iff_toNat_lt] <;> split <;>
            first | rfl | (apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_zero] at *; omega)
        | some m =>
          have hb := hb m x
          cases mx <;> simp only [Op.extU, Bool.false_eq_true, ite_true, ite_false, Op.add, Op.addS] at h hb ⊢ <;> rw [h]
          · have : ~~~(enc m) < ~~~(enc x) ↔ enc x < enc m := by
              have := (enc m).toNat_lt; have := (enc x).toNat_lt
              simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_not, UInt64.size]; omega
            by_cases hm : better m x = true
            · rw [ite_eq_left (this.mpr (hb.mp hm))]; simp [hm]
            · rw [ite_eq_right (fun h => hm (hb.mpr (this.mp h)))]; simp [hm]
          · by_cases hm : better m x = true
            · rw [ite_eq_left (hb.mp hm)]; simp [hm]
            · rw [ite_eq_right (fun h => hm (hb.mpr h))]; simp [hm]
  have h1 := hs vs (0, 0) none rfl
  simp only
  rw [extU_run] at hc ⊢
  rw [hc, Op.run, h1]
  have hlen : ((vs.map fun r => (r.1.map enc, r.2)).filter fun e => e.1.isSome).length = (vs.filterMap (·.1)).length := by
    clear hs h1 hc hl
    induction vs with
    | nil => rfl
    | cons r vs ih => obtain ⟨o, i⟩ := r; cases o <;> simp_all
  have hle := List.length_filterMap_le (fun r : Option α × Nat => r.1) vs
  rw [hlen]
  cases hx : vs.filterMap (·.1) with
  | nil => rfl
  | cons x xs =>
    rw [hx] at hle
    have hne : UInt64.ofNat (x :: xs).length ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at this
      simp at this
    rw [ite_eq_right hne]
    obtain ⟨r, hr⟩ := best_some better xs x
    rw [show best better none (x :: xs) = best better (some x) xs from rfl, hr]
    cases mx <;> simp [hd]

/-- **`min`/`max` de `Float`**, com `NaN` e `-0.0` como na definição. -/
theorem extF_spec (mx : Bool) (vs : List (Option Float × Nat)) :
    best (fun m x : Float => decide (if mx then m < x else x < m)) none (vs.filterMap (·.1)) =
      let p := (Op.extF mx).blocks (vs.map fun r => (r.1.map Float.toBits, r.2))
      if p.2 = 0 then none else some (if p.2 = 2 then Float.ofBits 0x7FF8000000000000 else Float.ofBits p.1) := by
  have hB : ∀ (m x : Float), decide (if mx then m < x else x < m) = betterF mx m.toBits x.toBits := by
    intro m x; unfold betterF; rw [Float.ofBits_toBits, Float.ofBits_toBits]; cases mx <;> simp
  have hC : (Float.ofBits 0x7FF8000000000000).isNaN = true := by rw [← nanW_eq]; exact nanW_canon
  -- o par descreve o melhor valor até aqui
  let I : Op.St → Option Float → Prop := fun p acc => match acc with
    | none => p.2 = 0
    | some m => (p.2 = 2 ∧ m.isNaN = true) ∨ (p.2 = 1 ∧ m.isNaN = false ∧ p.1 = m.toBits)
  have hs : ∀ (vs : List (Option Float × Nat)) (p : Op.St) (acc : Option Float), I p acc →
      I ((vs.map fun r => (r.1.map Float.toBits, r.2)).foldl (Op.extF mx).addO p)
        (best (fun m x : Float => decide (if mx then m < x else x < m)) acc (vs.filterMap (·.1))) := by
    intro vs
    induction vs with
    | nil => intro p acc h; exact h
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro p acc h
      cases o with
      | none => exact ih p acc h
      | some x =>
        refine ih _ _ ?_
        show I ((Op.extF mx).add p x.toBits) _
        rw [extF_add]
        have hx : nanW x.toBits = x.isNaN := by rw [nanW_eq, Float.ofBits_toBits]
        cases acc with
        | none =>
          have h : p.2 = 0 := h
          show I _ (some x)
          cases hn : x.isNaN with
          | true => exact Or.inl ⟨by simp [h, hx, hn], hn⟩
          | false => exact Or.inr ⟨by simp [h, hx, hn], hn, by simp [h, hx, hn]⟩
        | some m =>
          have hm : nanW m.toBits = m.isNaN := by rw [nanW_eq, Float.ofBits_toBits]
          simp only [hB]
          rcases h with ⟨h2, hn⟩ | ⟨h1, hn, hp⟩
          · have hb : betterF mx m.toBits x.toBits = false := by
              cases e : betterF mx m.toBits x.toBits with
              | false => rfl
              | true => have := (better_nan e).1; rw [hm, hn] at this; cases this
            rw [hb]
            exact Or.inl ⟨by simp [h2], hn⟩
          · cases hb : betterF mx m.toBits x.toBits with
            | true => exact Or.inr ⟨by simp [h1], by rw [← hx]; exact (better_nan hb).2, by simp [h1, hp, pickF, hb]⟩
            | false => exact Or.inr ⟨by simp [h1], hn, by simp [h1, hp, pickF, hb, hm, hn]⟩
  have h := hs vs (0, 0) none rfl
  simp only
  rw [extF_run, Op.run]
  generalize List.foldl _ _ _ = p at h ⊢
  generalize best _ none _ = acc at h ⊢
  cases acc with
  | none => have h : p.2 = 0 := h; simp [h]
  | some m =>
    rcases h with ⟨h2, hn⟩ | ⟨h1, hn, hp⟩
    · simp [h2, nan_eq hn hC]
    · simp [h1, hp, Float.ofBits_toBits]

end Tabulean.GAgg
