import Tabulean.Compute.GroupOp

/-! # Leis das operações de `min` e `max` do `groupAgg`

Escolher o melhor valor é associativo em qualquer ordem fraca (`pickF_assoc`), então fundir blocos dá
o mesmo que percorrer o grupo em sequência (`extU_run`, `extF_run`), e o par do kernel é o valor da
definição (`extU_spec`, `extF_spec`). -/

namespace Tabulean.GAgg
open DType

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

/-- A comparação da definição: `NaN` é o pior valor. -/
def fBetter (mx : Bool) (m x : Float) : Bool := if mx then floatLtMax m x else floatLt x m

theorem fBetter_asymm {mx : Bool} {a b : Float} (h : fBetter mx a b = true) : fBetter mx b a = false := by
  cases mx
  · exact floatLt_asymm h
  · exact floatLtMax_asymm h

theorem fBetter_trans_false {mx : Bool} {a b c : Float} (h1 : fBetter mx a b = false) (h2 : fBetter mx b c = false) :
    fBetter mx a c = false := by
  cases mx
  · exact floatLt_trans_false h2 h1
  · exact floatLtMax_trans_false h1 h2

theorem fBetter_nan {mx : Bool} {m x : Float} (h : fBetter mx m x = true) : x.isNaN = false := by
  cases mx
  · exact floatLt_nan h
  · exact floatLtMax_nan h

theorem fBetter_of_nan {mx : Bool} {m x : Float} (hm : m.isNaN = true) (hx : x.isNaN = false) : fBetter mx m x = true := by
  cases mx
  · exact floatLt_nan_right hx hm
  · show floatLtMax m x = true; rw [floatLtMax_eq, hm, hx]; rfl

/-- **Comparar as chaves é comparar os valores.** -/
theorem betterF_eq (mx : Bool) (a b : UInt64) : betterF mx a b = fBetter mx (Float.ofBits a) (Float.ofBits b) := by
  cases mx
  · exact Float64Key.okey_lt b a
  · exact (Float64Key.okey_gt a b).trans (floatLtMax_eq _ _).symm

/-- Escolher o melhor valor é associativo. -/
theorem pickF_assoc (mx : Bool) (a b c : UInt64) : pickF mx a (pickF mx b c) = pickF mx (pickF mx a b) c := by
  have A1 := @fBetter_asymm mx (Float.ofBits a) (Float.ofBits b)
  have A2 := @fBetter_asymm mx (Float.ofBits b) (Float.ofBits c)
  have T1 := @fBetter_trans_false mx (Float.ofBits a) (Float.ofBits b) (Float.ofBits c)
  have T2 := @fBetter_trans_false mx (Float.ofBits a) (Float.ofBits c) (Float.ofBits b)
  unfold pickF
  simp only [betterF_eq]
  by_cases hab : fBetter mx (Float.ofBits a) (Float.ofBits b) = true <;>
    by_cases hbc : fBetter mx (Float.ofBits b) (Float.ofBits c) = true <;>
      by_cases hac : fBetter mx (Float.ofBits a) (Float.ofBits c) = true <;> simp_all

/-- O zero inicial, com os bits invertidos, perde de todos. -/
theorem nan_ones : (Float.ofBits (~~~0)).isNaN = true := by decide +kernel

theorem pickF_ones (mx : Bool) (a : UInt64) : pickF mx a (~~~0) = a := by
  unfold pickF
  cases h : betterF mx a (~~~0) with
  | false => rfl
  | true => have := fBetter_nan ((betterF_eq ..).symm.trans h); rw [nan_ones] at this; cases this

theorem extF_add (mx : Bool) (p : Op.St) (x : UInt64) : (Op.extF mx).add p x = (~~~(pickF mx (~~~p.1) x), p.2 + 1) := by
  cases mx <;> rfl

theorem extF_mrg (mx : Bool) (p q : Op.St) :
    (Op.extF mx).mrg p q = (~~~(pickF mx (~~~p.1) (~~~q.1)), p.2 + q.2) := by
  cases mx <;> rfl

/-- O par não distingue os bits do buffer dos bits do `Float` que eles representam. -/
theorem extF_add_bits (mx : Bool) (p : Op.St) (x : UInt64) :
    (Op.extF mx).add p x = (Op.extF mx).add p (Float.ofBits x).toBits := by
  rw [extF_add, extF_add]
  unfold pickF
  rw [betterF_eq, betterF_eq, Float.ofBits_toBits]
  cases h : fBetter mx (Float.ofBits (~~~p.1)) (Float.ofBits x) with
  | false => rfl
  | true => rw [toBits_ofBits (fBetter_nan h)]

theorem extF_run (mx : Bool) (l : List (Option UInt64 × Nat)) : (Op.extF mx).blocks l = (Op.extF mx).run l :=
  Op.blocks_eq_run _ (fun p => by rw [extF_mrg, pickF_ones]; simp)
    (fun p q x => by
      rw [extF_add, extF_mrg, extF_mrg, extF_add]
      simp only [UInt64.not_not, pickF_assoc, UInt64.add_assoc]) l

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

/-- A contagem só é zero sem valores. -/
theorem cnt_zero {α : Type} (enc : α → UInt64) (vs : List (Option α × Nat)) (hl : vs.length < 2 ^ 31) :
    UInt64.ofNat ((vs.map fun r => (r.1.map enc, r.2)).filter fun e => e.1.isSome).length = 0 ↔ vs.filterMap (·.1) = [] := by
  have hlen : ((vs.map fun r => (r.1.map enc, r.2)).filter fun e => e.1.isSome).length = (vs.filterMap (·.1)).length := by
    clear hl
    induction vs with
    | nil => rfl
    | cons r vs ih => obtain ⟨o, i⟩ := r; cases o <;> simp_all
  have hle := List.length_filterMap_le (fun r : Option α × Nat => r.1) vs
  rw [hlen, ← List.length_eq_zero_iff]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at this
    exact this
  · intro h; rw [h]; rfl

/-- **`min`/`max` por palavras**: se a codificação preserva a ordem, o kernel acha o valor da definição. -/
theorem extU_spec (mx : Bool) {α : Type} (enc : α → UInt64) (dec : UInt64 → α) (better : α → α → Bool)
    (hd : ∀ x, dec (enc x) = x)
    (hb : ∀ a b, better a b = true ↔ if mx then enc a < enc b else enc b < enc a)
    (vs : List (Option α × Nat)) (hl : vs.length < 2 ^ 31) :
    best better none (vs.filterMap (·.1)) =
      let p := (Op.extU mx).blocks (vs.map fun r => (r.1.map enc, r.2))
      if p.2 = 0 then none else some (dec (if mx then p.1 else ~~~p.1)) := by
  have hc := Op.blocks_snd (Op.extU mx) (vs.map fun r => (r.1.map enc, r.2))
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
  cases hx : vs.filterMap (·.1) with
  | nil => rw [ite_eq_left ((cnt_zero enc vs hl).mpr hx)]; rfl
  | cons x xs =>
    rw [ite_eq_right (fun h => by rw [(cnt_zero enc vs hl).mp h] at hx; cases hx)]
    obtain ⟨r, hr⟩ := best_some better xs x
    rw [show best better none (x :: xs) = best better (some x) xs from rfl, hr]
    cases mx <;> simp [hd]

/-- **`min`/`max` de `Float`**, com `NaN` e `-0.0` como na definição. -/
theorem extF_spec (mx : Bool) (vs : List (Option Float × Nat)) (hl : vs.length < 2 ^ 31) :
    best (fBetter mx) none (vs.filterMap (·.1)) =
      let p := (Op.extF mx).blocks (vs.map fun r => (r.1.map Float.toBits, r.2))
      if p.2 = 0 then none else some (Float.ofBits (~~~p.1)) := by
  have hc := Op.blocks_snd (Op.extF mx) (vs.map fun r => (r.1.map Float.toBits, r.2))
  -- a 1ª palavra guarda o melhor valor até aqui
  have hs : ∀ (vs : List (Option Float × Nat)) (p : Op.St) (acc : Option Float),
      (match acc with | none => p.1 = 0 | some m => Float.ofBits (~~~p.1) = m) →
      match best (fBetter mx) acc (vs.filterMap (·.1)) with
      | none => True
      | some m => Float.ofBits (~~~((vs.map fun r => (r.1.map Float.toBits, r.2)).foldl (Op.extF mx).addO p).1) = m := by
    intro vs
    induction vs with
    | nil => intro p acc h; cases acc with | none => exact trivial | some m => exact h
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro p acc h
      cases o with
      | none => exact ih p acc h
      | some x =>
        have hp : Float.ofBits (~~~((Op.extF mx).add p x.toBits).1) =
            if fBetter mx (Float.ofBits (~~~p.1)) x then x else Float.ofBits (~~~p.1) := by
          rw [extF_add]; unfold pickF; rw [betterF_eq, Float.ofBits_toBits]
          split <;> simp [Float.ofBits_toBits]
        cases acc with
        | none =>
          refine ih _ (some x) ?_
          show Float.ofBits (~~~((Op.extF mx).add p x.toBits).1) = x
          have h : p.1 = 0 := h
          rw [hp, h]
          cases hx : x.isNaN with
          | false => rw [fBetter_of_nan nan_ones hx]; rfl
          | true => split; · rfl
                    · exact float_nan_eq nan_ones hx
        | some m =>
          have h : Float.ofBits (~~~p.1) = m := h
          rw [h] at hp
          refine ih _ (if fBetter mx m x then some x else some m) ?_
          cases hb : fBetter mx m x <;> rw [hb] at hp <;> exact hp
  have h1 := hs vs (0, 0) none rfl
  simp only
  rw [extF_run] at hc ⊢
  rw [hc, Op.run]
  cases hx : vs.filterMap (·.1) with
  | nil => rw [ite_eq_left ((cnt_zero _ vs hl).mpr hx)]; rfl
  | cons x xs =>
    rw [ite_eq_right (fun h => by rw [(cnt_zero _ vs hl).mp h] at hx; cases hx)]
    rw [hx] at h1
    obtain ⟨r, hr⟩ := best_some (fBetter mx) xs x
    rw [show best (fBetter mx) none (x :: xs) = best (fBetter mx) (some x) xs from rfl, hr] at h1 ⊢
    exact congrArg some h1.symm

end Tabulean.GAgg
