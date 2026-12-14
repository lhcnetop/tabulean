import Tabulean.Compute.Shift
import Tabulean.Proof.FloatOrder

/-! # `rolling_max` e `rolling_min` em tempo linear

A janela de `w` linhas que termina na linha `i` corta um só começo de bloco de `w` linhas. O melhor valor dela é o melhor entre o
resto do bloco de trás e o começo do bloco de `i`. Duas passadas bastam: de trás para a frente, que deixa em cada posição o melhor
do resto do bloco de trás (`bwd`), e da frente para trás, que junta o começo do bloco (`fwd`). As duas usam o próprio buffer do
resultado. São duas contas por linha, seja qual for a janela.

A conta tem de ser associativa e ter elemento neutro, que faz as vezes dos nulos: `RollLaw`. -/

namespace Tabulean

/-- `better` é uma ordem, e `e` perde de todos. -/
structure RollLaw {V : Type} (better : V → V → Bool) (e : V) : Prop where
  asymm : ∀ a b, better a b = true → better b a = false
  trans : ∀ a b c, better a b = false → better b c = false → better a c = false
  low : ∀ x, better e x = false → x = e
  high : ∀ a, better a e = false

namespace RollLaw
variable {V : Type} {better : V → V → Bool} {e : V}

/-- O melhor de dois: `a` é mais velho e só ganha se for melhor mesmo. -/
@[inline] def best (better : V → V → Bool) (a b : V) : V := if better b a then a else b

theorem best_e (L : RollLaw better e) (a : V) : best better a e = a := by
  unfold best
  cases h : better e a
  · simp [L.low a h]
  · rfl

theorem e_best (L : RollLaw better e) (a : V) : best better e a = a := by
  unfold best; rw [L.high]; rfl

theorem assoc (L : RollLaw better e) (a b c : V) : best better (best better a b) c = best better a (best better b c) := by
  unfold best
  have t1 := L.trans c b a; have t2 := L.trans b c a
  have s1 := L.asymm b a; have s2 := L.asymm c b; have s3 := L.asymm a b
  have t3 := L.trans a b c
  have s4 := L.asymm c a
  have t4 := L.trans b a c
  cases h1 : better b a <;> cases h2 : better c b <;> cases h3 : better c a <;> simp_all

/-- O melhor de uma lista, do mais velho para o mais novo. -/
def fold (better : V → V → Bool) (e : V) (l : List V) : V := l.foldl (best better) e

theorem foldl_best (L : RollLaw better e) (l : List V) (a : V) : l.foldl (best better) a = best better a (fold better e l) := by
  unfold fold
  induction l generalizing a with
  | nil => exact (L.best_e a).symm
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (best better e x), L.e_best, L.assoc]

theorem fold_append (L : RollLaw better e) (l l' : List V) : fold better e (l ++ l') = best better (fold better e l) (fold better e l') := by
  unfold fold; rw [List.foldl_append]; exact L.foldl_best l' _

theorem fold_cons (L : RollLaw better e) (x : V) (l : List V) : fold better e (x :: l) = best better x (fold better e l) := by
  unfold fold; rw [List.foldl_cons, L.e_best]; exact L.foldl_best l x

/-- Os nulos não contam. -/
theorem fold_getD (L : RollLaw better e) (l : List (Option V)) : fold better e (l.map (·.getD e)) = fold better e (l.filterMap id) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.map_cons, L.fold_cons, ih]
    cases o with
    | none => exact L.e_best _
    | some x => exact (L.fold_cons x _).symm

/-- Do mais novo para o mais velho dá no mesmo. -/
theorem foldl_rev (L : RollLaw better e) (xs : List V) (x : V) :
    xs.foldl (fun a x => if better a x then x else a) x = fold better e (xs.reverse ++ [x]) := by
  rw [L.fold_append, show fold better e [x] = x from L.e_best x]
  induction xs generalizing x with
  | nil => exact (L.e_best x).symm
  | cons y xs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, L.fold_append, show fold better e [y] = y from L.e_best y, L.assoc]; rfl

end RollLaw

/-! ## As ordens de `rolling_max` e `rolling_min` -/

section
open Float.Model FloatLt

theorem isNaN_unpack {u : UnpackedFloat} : (tkey u).1 = 3 ↔ u.isNaN = true := by
  unfold tkey; have := key_lt_three u; split <;> simp_all; omega

theorem tkey_low {u : UnpackedFloat} (h : ¬ lex (tkey (.infinity .negative)) (tkey u)) : u = .infinity .negative := by
  rcases u with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h'⟩ <;>
    first | rfl | (exfalso; revert h; simp [tkey, UnpackedFloat.isNaN, key, lex]; done)

theorem tkey_low' (u : UnpackedFloat) : ¬ lex (tkey u) (tkey (.infinity .negative)) := by
  rcases u with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h'⟩ <;> simp [tkey, UnpackedFloat.isNaN, key, lex] 

theorem tkey_top {u : UnpackedFloat} (hn : u.isNaN = false) (h : ¬ lex (tkey u) (tkey (.infinity .positive))) : u = .infinity .positive := by
  rcases u with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h'⟩ <;>
    first | rfl | (exfalso; revert h hn; simp [tkey, UnpackedFloat.isNaN, key, lex]; done)

theorem tkey_top' {u : UnpackedFloat} (hn : u.isNaN = false) : ¬ lex (tkey (.infinity .positive)) (tkey u) := by
  rcases u with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h'⟩ <;> revert hn <;> simp [tkey, UnpackedFloat.isNaN, key, lex]

end

namespace RollLaw
open DType FloatLt

/-- `lt` para o maior. -/
theorem max {V : Type} {lt : V → V → Bool} {e : V} (asymm : ∀ a b, lt a b = true → lt b a = false) (trans : ∀ a b c, lt a b = false → lt b c = false → lt a c = false)
    (low : ∀ x, lt e x = false → x = e) (high : ∀ a, lt a e = false) : RollLaw lt e := ⟨asymm, trans, low, high⟩

def negInf : Float := Float.ofBits 0xFFF0000000000000
def posInf : Float := Float.ofBits 0x7FF0000000000000
def negInf32 : Float32 := Float32.ofBits 0xFF800000
def posInf32 : Float32 := Float32.ofBits 0x7F800000

/-- `u` é um infinito, e positivo se `p`. -/
def isInf (p : Bool) : Float.Model.UnpackedFloat → Bool
  | .infinity .positive => p
  | .infinity .negative => !p
  | _ => false

theorem isInf_neg {u} (h : isInf false u = true) : u = .infinity .negative := by
  rcases u with (_ | _) | _ | (_ | _) | _ <;> first | rfl | cases h
theorem isInf_pos {u} (h : isInf true u = true) : u = .infinity .positive := by
  rcases u with (_ | _) | _ | (_ | _) | _ <;> first | rfl | cases h

theorem unpack_negInf : negInf.toModel.unpack = .infinity .negative := isInf_neg (by decide +kernel)
theorem unpack_posInf : posInf.toModel.unpack = .infinity .positive := isInf_pos (by decide +kernel)
theorem unpack_negInf32 : negInf32.toModel.unpack = .infinity .negative := isInf_neg (by decide +kernel)
theorem unpack_posInf32 : posInf32.toModel.unpack = .infinity .positive := isInf_pos (by decide +kernel)

theorem unpack_inj (a b : Float) (h : a.toModel.unpack = b.toModel.unpack) : a = b := by
  rw [← Float.ofBits_toBits a, (FloatKey.unpack_inj64 a b).mp h, Float.ofBits_toBits]
theorem unpack_inj' (a b : Float32) (h : a.toModel.unpack = b.toModel.unpack) : a = b := by
  rw [← FloatKey.ofBits_toBits32 a, (FloatKey.unpack_inj32 a b).mp h, FloatKey.ofBits_toBits32]

theorem maxF : RollLaw floatLt negInf where
  asymm _ _ := floatLt_asymm
  trans _ _ _ := floatLt_trans_false
  low x h := by
    rw [← Bool.not_eq_true, floatLt_iff, unpack_negInf] at h
    exact unpack_inj _ _ ((tkey_low h).trans unpack_negInf.symm)
  high a := by rw [← Bool.not_eq_true, floatLt_iff, unpack_negInf]; exact tkey_low' _

theorem maxF32 : RollLaw float32Lt negInf32 where
  asymm _ _ := float32Lt_asymm
  trans _ _ _ := float32Lt_trans_false
  low x h := by
    rw [← Bool.not_eq_true, float32Lt_iff, unpack_negInf32] at h
    exact unpack_inj' _ _ ((tkey_low h).trans unpack_negInf32.symm)
  high a := by rw [← Bool.not_eq_true, float32Lt_iff, unpack_negInf32]; exact tkey_low' _

/-- O menor, com `NaN` na frente de todos. -/
theorem minN {V : Type} {lt : V → V → Bool} {nan : V → Bool} {e : V} (asymm : ∀ a b, lt a b = true → lt b a = false)
    (trans : ∀ a b c, lt a b = false → lt b c = false → lt a c = false) (he : nan e = false)
    (low : ∀ x, nan x = false → lt x e = false → x = e) (high : ∀ a, nan a = false → lt e a = false) : RollLaw (fun a x => !nan a && (nan x || lt x a)) e where
  asymm a b h := by
    have := asymm b a
    cases ha : nan a <;> cases hb : nan b <;> simp_all
  trans a b c h1 h2 := by
    have := trans c b a
    cases ha : nan a <;> cases hb : nan b <;> cases hc : nan c <;> simp_all
  low x h := by
    have := low x
    cases hx : nan x <;> simp_all
  high a := by
    have := high a
    cases ha : nan a <;> simp_all

theorem minF : RollLaw (fun a x : Float => !a.isNaN && (x.isNaN || floatLt x a)) posInf := by
  refine minN (fun _ _ => floatLt_asymm) (fun _ _ _ => floatLt_trans_false) (by decide +kernel) (fun x hn h => ?_) fun a hn => ?_
  · rw [← Bool.not_eq_true, floatLt_iff, unpack_posInf] at h
    exact unpack_inj _ _ ((tkey_top hn h).trans unpack_posInf.symm)
  · rw [← Bool.not_eq_true, floatLt_iff, unpack_posInf]; exact tkey_top' hn

theorem minF32 : RollLaw (fun a x : Float32 => !a.isNaN && (x.isNaN || float32Lt x a)) posInf32 := by
  refine minN (fun _ _ => float32Lt_asymm) (fun _ _ _ => float32Lt_trans_false) (by decide +kernel) (fun x hn h => ?_) fun a hn => ?_
  · rw [← Bool.not_eq_true, float32Lt_iff, unpack_posInf32] at h
    exact unpack_inj' _ _ ((tkey_top hn h).trans unpack_posInf32.symm)
  · rw [← Bool.not_eq_true, float32Lt_iff, unpack_posInf32]; exact tkey_top' hn

end RollLaw

/-! ## As duas passadas -/

namespace Roll
open RollLaw

theorem mod_succ {w : Nat} (hw : 0 < w) (j : Nat) : (j + 1) % w = if j % w + 1 = w then 0 else j % w + 1 := by
  have h := Nat.div_add_mod j w
  have hr := Nat.mod_lt j hw
  generalize j / w = q at h
  generalize j % w = r at h hr
  subst h
  split
  · rename_i e
    rw [show w * q + r + 1 = w * (q + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
  · rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

section
variable {α V : Type} [Word α] {len : Nat}

/-- De trás para a frente: em cada posição, o melhor dela até o fim do bloco de `w1 + 1` posições, sem a última. `c` é a posição
de `k - 1` no bloco. Acima de `len`, só acumula. -/
@[specialize] def bwd (y : USize → α) (g : α → α → α) (e : α) (lenU : USize) (hn : lenU.toNat = len) (w1 k c : USize) (s : α)
    (a : ByteArray) (ha : a.size = len * Word.width α) (hus : a.size < USize.size) : {a' : ByteArray // a'.size = len * Word.width α} :=
  if hk : k = 0 then ⟨a, ha⟩
  else
    let j := k - 1
    let s' := if c == w1 then e else g (y j) s
    let c' := if c == 0 then w1 else c - 1
    if hj : j < lenU then
      bwd y g e lenU hn w1 j c' s' (Word.uwrite a j s' ⟨Buf.idx_bound ha _ (hn ▸ USize.lt_iff_toNat_lt.mp hj), hus⟩)
        (by rw [Word.uwrite_eq, Word.size_write]; exact ha) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
    else bwd y g e lenU hn w1 j c' s' a ha hus
termination_by k.toNat
decreasing_by
  all_goals
    have h0 : k.toNat ≠ 0 := fun e => hk (USize.toNat_inj.mp e)
    have h1 : (1 : USize).toNat = 1 := Nat.mod_eq_of_lt (by have := USize.le_size; show 1 < USize.size; omega)
    have : (k - 1).toNat = k.toNat - 1 := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; omega), h1]
    omega

theorem one_toNat : (1 : USize).toNat = 1 := Nat.mod_eq_of_lt (by have := USize.le_size; show 1 < USize.size; omega)
theorem pred_toNat {k : USize} (h : 0 < k.toNat) : (k - 1).toNat = k.toNat - 1 := by
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, one_toNat]; omega), one_toNat]
theorem beq_toNat (a b : USize) : (a == b) = decide (a.toNat = b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact USize.toNat_inj.symm

theorem bwd_spec (dec : α → V) (G : V → V → V) (y : USize → α) (g : α → α → α) (e : α) (hg : ∀ a b, dec (g a b) = G (dec a) (dec b))
    (lenU : USize) (hn : lenU.toNat = len) (w1 : USize) (R : Nat → V) (k c : USize)
    (hR : ∀ j : USize, j.toNat < k.toNat → R j.toNat = if j.toNat % (w1.toNat + 1) = w1.toNat then dec e else G (dec (y j)) (R (j.toNat + 1)))
    (s : α) (a : ByteArray) (ha) (hus) (hc : 0 < k.toNat → c.toNat = (k.toNat - 1) % (w1.toNat + 1))
    (hs : k.toNat % (w1.toNat + 1) = 0 ∨ dec s = R k.toNat) (i : Nat) (hi : i < len) :
    dec (Word.read (bwd y g e lenU hn w1 k c s a ha hus).1 i) = if i < k.toNat then R i else dec (Word.read a i) := by
  induction hq : k.toNat generalizing k c s a with
  | zero =>
    have : k = 0 := USize.toNat_inj.mp hq
    unfold bwd; rw [dite_eq_left this]; simp
  | succ q ih =>
    have hk : ¬ k = 0 := fun e => by rw [e] at hq; cases hq
    have hj : (k - 1).toNat = q := by rw [pred_toNat (by omega), hq]; rfl
    have hc := hc (by omega)
    rw [hq, Nat.add_sub_cancel] at hc
    have hm := mod_succ (Nat.succ_pos w1.toNat) q
    have hml := Nat.mod_lt q (Nat.succ_pos w1.toNat)
    simp only [Nat.succ_eq_add_one] at hm hml
    have hRq := hR (k - 1) (by omega)
    rw [hj] at hRq
    have hs' : dec (if c == w1 then e else g (y (k - 1)) s) = R q := by
      rw [hRq, beq_toNat, hc]
      by_cases h : q % (w1.toNat + 1) = w1.toNat
      · simp [h]
      · rw [hq] at hs
        rw [hm, ite_eq_right (by omega)] at hs
        simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [hg, hs.resolve_left (by omega)]
    have hc' : 0 < (k - 1).toNat → (if c == 0 then w1 else c - 1).toNat = ((k - 1).toNat - 1) % (w1.toNat + 1) := by
      rw [hj]; intro h0
      have hm := mod_succ (Nat.succ_pos w1.toNat) (q - 1)
      have hml := Nat.mod_lt (q - 1) (Nat.succ_pos w1.toNat)
      simp only [Nat.succ_eq_add_one] at hm hml
      rw [show q - 1 + 1 = q by omega] at hm
      rw [beq_toNat, hc, show (0 : USize).toNat = 0 from rfl]
      by_cases h : q % (w1.toNat + 1) = 0
      · simp only [h, decide_true, ite_true]; split at hm <;> omega
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [pred_toNat (by omega), hc]; split at hm <;> omega
    have hR' : ∀ j : USize, j.toNat < (k - 1).toNat → _ := fun j h => hR j (by omega)
    unfold bwd
    rw [dite_eq_right hk]
    simp only
    split
    · rw [ih _ _ hR' _ _ _ _ hc' (.inr (by rw [hj]; exact hs')) hj, Word.uwrite_eq]
      by_cases h1 : i < q
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, hj]
        by_cases h2 : q = i
        · subst h2
          rw [ite_eq_left (show q < q + 1 by omega), Word.read_write_self _ _ _ (by rw [ha]; exact Nat.mul_le_mul_right _ hi) hus, hs']
        · rw [ite_eq_right (show ¬ i < q + 1 by omega), Word.read_write_ne _ _ _ _ h2]
    · rename_i hj'
      have : ¬ q < len := fun h => hj' (by rw [USize.lt_iff_toNat_lt, hj, hn]; exact h)
      rw [ih _ _ hR' _ _ _ _ hc' (.inr (by rw [hj]; exact hs')) hj, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Da frente para trás: junta (`g'`) ao que está em `a` o melhor (`g`) do começo do bloco até a posição. `c` é a posição de `k` no
bloco. `g'` é a mesma conta de `g`, escrita de outro jeito: em `g` o salto quase sempre se prevê, e em `g'` não. -/
@[specialize] def fwd (y : USize → α) (g g' : α → α → α) (lenU : USize) (hn : lenU.toNat = len) (w1 k c : USize) (s : α)
    (a : ByteArray) (ha : a.size = len * Word.width α) (hus : a.size < USize.size) : {a' : ByteArray // a'.size = len * Word.width α} :=
  if h : k < lenU then
    have hk : k.toNat < len := hn ▸ USize.lt_iff_toNat_lt.mp h
    let v := y k
    let s' := if c == 0 then v else g s v
    let c' := if c == w1 then 0 else c + 1
    fwd y g g' lenU hn w1 (k + 1) c' s' (Word.uwrite a k (g' (Word.uread a k ⟨Buf.idx_bound ha _ hk, hus⟩) s') ⟨Buf.idx_bound ha _ hk, hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ha) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨a, ha⟩
termination_by len - k.toNat
decreasing_by rw [usize_toNat_succ k lenU h]; omega

theorem fwd_spec (dec : α → V) (G : V → V → V) (y : USize → α) (g g' : α → α → α) (hg : ∀ a b, dec (g a b) = G (dec a) (dec b))
    (hg' : ∀ a b, dec (g' a b) = G (dec a) (dec b))
    (lenU : USize) (hn : lenU.toNat = len) (w1 : USize) (R : Nat → V) 
    (hR : ∀ j : USize, j.toNat < len → R j.toNat = if j.toNat % (w1.toNat + 1) = 0 then dec (y j) else G (R (j.toNat - 1)) (dec (y j)))
    (k c : USize) (s : α) (a : ByteArray) (ha) (hus) (hk : k.toNat ≤ len) (hc : c.toNat = k.toNat % (w1.toNat + 1))
    (hs : k.toNat % (w1.toNat + 1) = 0 ∨ dec s = R (k.toNat - 1)) (i : Nat) (hi : i < len) :
    dec (Word.read (fwd y g g' lenU hn w1 k c s a ha hus).1 i) = if k.toNat ≤ i then G (dec (Word.read a i)) (R i) else dec (Word.read a i) := by
  induction hq : len - k.toNat generalizing k c s a with
  | zero =>
    have : ¬ k < lenU := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold fwd; rw [dite_eq_right this, ite_eq_right (by omega)]
  | succ q ih =>
    have h : k < lenU := by rw [USize.lt_iff_toNat_lt]; omega
    have hk1 := usize_toNat_succ k lenU h
    have hm := mod_succ (Nat.succ_pos w1.toNat) k.toNat
    have hml := Nat.mod_lt k.toNat (Nat.succ_pos w1.toNat)
    simp only [Nat.succ_eq_add_one] at hm hml
    have hs' : dec (if c == 0 then y k else g s (y k)) = R k.toNat := by
      rw [hR k (by omega), beq_toNat, hc, show (0 : USize).toNat = 0 from rfl]
      by_cases h : k.toNat % (w1.toNat + 1) = 0
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [hg, hs.resolve_left h]
    have hc' : (if c == w1 then 0 else c + 1).toNat = (k + 1).toNat % (w1.toNat + 1) := by
      rw [hk1, hm, beq_toNat, hc]
      by_cases h : k.toNat % (w1.toNat + 1) = w1.toNat
      · simp [h]
      · have := w1.toNat_lt_size
        simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [ite_eq_right (by omega), usize_toNat_add_lt _ _ (by rw [one_toNat, hc]; omega), one_toNat, hc]
    unfold fwd
    rw [dite_eq_left h]
    simp only
    rw [ih _ _ _ _ _ _ (by omega) hc' (.inr (by rw [hk1]; exact hs')) (by omega), hk1, Word.uwrite_eq]
    by_cases h1 : k.toNat = i
    · subst h1
      rw [ite_eq_right (show ¬ k.toNat + 1 ≤ k.toNat by omega), ite_eq_left (Nat.le_refl k.toNat), Word.read_write_self _ _ _ (by rw [ha]; exact Nat.mul_le_mul_right _ hi) hus, hg', hs', Word.uread_eq]
    · rw [Word.read_write_ne _ _ _ _ h1]
      by_cases h2 : k.toNat + 1 ≤ i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Em cada posição `k` de `len`, o melhor das `w1 + 1` posições `k + 1 … k + w1 + 1` de uma sequência: `yb k` é a posição `k + 1`, e
`yf k` a posição `k + w1 + 1`. -/
@[inline] def bestWin (len : Nat) (yb yf : USize → α) (g g' : α → α → α) (e : α) (w1 : USize) (h : len * Word.width α < USize.size) : Buf α len :=
  have hl : (USize.ofNat len).toNat = len := toNat_ofNat_lt (Buf.lt_usize_of Word.width_pos h)
  let a := bwd yb g e (USize.ofNat len) hl w1 (USize.ofNat ((len + w1.toNat) / (w1.toNat + 1) * (w1.toNat + 1))) w1 e
    (ByteArray.replicate (len * Word.width α) 0) (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; exact h)
  let r := fwd yf g g' (USize.ofNat len) hl w1 0 0 e a.1 a.2 (by rw [a.2]; exact h)
  ⟨r.1, r.2, by rw [r.2]; exact h⟩

theorem get_bestWin {better : V → V → Bool} (dec : α → V) (yb yf : USize → α) (g g' : α → α → α) (e : α) (L : RollLaw better (dec e))
    (hg : ∀ a b, dec (g a b) = best better (dec a) (dec b)) (hg' : ∀ a b, dec (g' a b) = best better (dec a) (dec b)) (w1 : USize) (h) (hw : len + w1.toNat < USize.size) (Y : Nat → V)
    (hb : ∀ k : USize, k.toNat < len + w1.toNat → dec (yb k) = Y (k.toNat + 1)) (hf : ∀ k : USize, k.toNat < len → dec (yf k) = Y (k.toNat + w1.toNat + 1)) (i : Fin len) :
    dec ((bestWin len yb yf g g' e w1 h).get i) = fold better (dec e) ((List.range' (i.val + 1) (w1.toNat + 1)).map Y) := by
  have hl : (USize.ofNat len).toNat = len := toNat_ofNat_lt (Buf.lt_usize_of Word.width_pos h)
  have hdm := Nat.div_add_mod (len + w1.toNat) (w1.toNat + 1)
  have hml := Nat.mod_lt (len + w1.toNat) (Nat.succ_pos w1.toNat)
  rw [Nat.mul_comm] at hdm
  have hK : (USize.ofNat ((len + w1.toNat) / (w1.toNat + 1) * (w1.toNat + 1))).toNat = (len + w1.toNat) / (w1.toNat + 1) * (w1.toNat + 1) := toNat_ofNat_lt (by omega)
  have hK0 := Nat.mul_mod_left ((len + w1.toNat) / (w1.toNat + 1)) (w1.toNat + 1)
  simp only [Nat.succ_eq_add_one] at hml
  obtain ⟨K, hKe⟩ : ∃ K, K = (len + w1.toNat) / (w1.toNat + 1) * (w1.toNat + 1) := ⟨_, rfl⟩
  rw [← hKe] at hdm hK0
  replace hK := hK.trans hKe.symm
  let B : Nat → V := fun j => fold better (dec e) ((List.range' (j + 1) (w1.toNat - j % (w1.toNat + 1))).map Y)
  let F : Nat → V := fun j => fold better (dec e) ((List.range' (j - j % (w1.toNat + 1) + w1.toNat + 1) (j % (w1.toNat + 1) + 1)).map Y)
  show dec (Word.read (bestWin len yb yf g g' e w1 h).bytes i.val) = _
  unfold bestWin
  simp only
  rw [fwd_spec dec (best better) yf g g' hg hg' _ hl w1 F ?hF 0 0 _ _ _ _ (Nat.zero_le _) (by simp) (.inl (by simp)) i.val i.isLt, ite_eq_left (show (0 : USize).toNat ≤ i.val from Nat.zero_le _),
    bwd_spec dec (best better) yb g e hg _ hl w1 B _ _ ?hB _ _ _ _ ?hc (.inl (by rw [hK]; exact hK0)) i.val i.isLt, hK, ite_eq_left (by have := i.isLt; omega),
    ← L.fold_append, ← List.map_append]
  · congr 2
    have hi := Nat.mod_lt i.val (Nat.succ_pos w1.toNat)
    have hle := Nat.mod_le i.val (w1.toNat + 1)
    simp only [Nat.succ_eq_add_one] at hi
    rw [show i.val - i.val % (w1.toNat + 1) + w1.toNat + 1 = i.val + 1 + (w1.toNat - i.val % (w1.toNat + 1)) by omega, List.range'_append_1]
    congr 1; omega
  case hF =>
    intro j hj
    have hj' := Nat.mod_lt j.toNat (Nat.succ_pos w1.toNat)
    have hle := Nat.mod_le j.toNat (w1.toNat + 1)
    simp only [Nat.succ_eq_add_one] at hj'
    rw [hf j hj]
    split
    · rename_i h0
      simp only [F, h0, Nat.sub_zero, Nat.zero_add]
      exact L.e_best _
    · rename_i h0
      have hm := mod_succ (Nat.succ_pos w1.toNat) (j.toNat - 1)
      simp only [Nat.succ_eq_add_one] at hm
      rw [show j.toNat - 1 + 1 = j.toNat by omega] at hm
      split at hm
      · exact absurd hm h0
      · simp only [F]
        rw [hm, List.range'_1_concat, List.map_append, L.fold_append]
        congr 1
        · congr 3; omega
        · rw [List.map_cons, List.map_nil, show fold better (dec e) [_] = _ from L.e_best _]
          congr 1; omega
  case hB =>
    intro j hj
    rw [hK] at hj
    rw [hb j (by omega)]
    have hj' := Nat.mod_lt j.toNat (Nat.succ_pos w1.toNat)
    simp only [Nat.succ_eq_add_one] at hj'
    split
    · rename_i h0
      simp only [B, h0, Nat.sub_self]; rfl
    · rename_i h0
      have hm := mod_succ (Nat.succ_pos w1.toNat) j.toNat
      simp only [Nat.succ_eq_add_one] at hm
      rw [ite_eq_right (by omega)] at hm
      simp only [B]
      rw [hm, show w1.toNat - j.toNat % (w1.toNat + 1) = w1.toNat - (j.toNat % (w1.toNat + 1) + 1) + 1 by omega, List.range'_succ, List.map_cons, L.fold_cons]
  case hc =>
    intro h0
    rw [hK] at h0 ⊢
    have hm := mod_succ (Nat.succ_pos w1.toNat) (K - 1)
    have hml := Nat.mod_lt (K - 1) (Nat.succ_pos w1.toNat)
    simp only [Nat.succ_eq_add_one] at hm hml
    rw [show K - 1 + 1 = K by omega, hK0] at hm
    split at hm <;> omega

/-! ## Somas acumuladas -/

/-- `s, s + v k, s + v k + v (k + 1), …`, a partir da posição `k`. -/
@[specialize] def sumsGo (add : α → α → α) (v : USize → α) (lenU : USize) (hn : lenU.toNat = len) (k : USize) (s : α)
    (a : ByteArray) (ha : a.size = len * Word.width α) (hus : a.size < USize.size) : {a' : ByteArray // a'.size = len * Word.width α} :=
  if h : k < lenU then
    have hk : k.toNat < len := hn ▸ USize.lt_iff_toNat_lt.mp h
    sumsGo add v lenU hn (k + 1) (add s (v k)) (Word.uwrite a k s ⟨Buf.idx_bound ha _ hk, hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ha) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨a, ha⟩
termination_by len - k.toNat
decreasing_by rw [usize_toNat_succ k lenU h]; omega

theorem sumsGo_spec (add : α → α → α) (v : USize → α) (lenU : USize) (hn : lenU.toNat = len) (R : Nat → α)
    (hR : ∀ j : USize, j.toNat < len → R (j.toNat + 1) = add (R j.toNat) (v j)) (k : USize) (a : ByteArray) (ha) (hus) (i : Nat) (hi : i < len) :
    Word.read (sumsGo add v lenU hn k (R k.toNat) a ha hus).1 i = if k.toNat ≤ i then R i else Word.read a i := by
  induction hq : len - k.toNat generalizing k a with
  | zero =>
    have : ¬ k < lenU := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold sumsGo; rw [dite_eq_right this, ite_eq_right (by omega)]
  | succ q ih =>
    have h : k < lenU := by rw [USize.lt_iff_toNat_lt]; omega
    have hk1 := usize_toNat_succ k lenU h
    unfold sumsGo
    rw [dite_eq_left h, ← hR k (by omega), ← hk1, ih _ _ _ _ (by omega), hk1, Word.uwrite_eq]
    by_cases h1 : k.toNat = i
    · subst h1
      rw [ite_eq_right (show ¬ k.toNat + 1 ≤ k.toNat by omega), ite_eq_left (Nat.le_refl k.toNat),
        Word.read_write_self _ _ _ (by rw [ha]; exact Nat.mul_le_mul_right _ hi) hus]
    · rw [Word.read_write_ne _ _ _ _ h1]
      by_cases h2 : k.toNat + 1 ≤ i
      · rw [ite_eq_left h2, ite_eq_left (show k.toNat ≤ i by omega)]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ k.toNat ≤ i by omega)]

/-- As somas dos `len` começos de uma sequência; `v k` é a posição `k + 1`. -/
@[inline] def sums (len : Nat) (add : α → α → α) (z : α) (v : USize → α) (h : len * Word.width α < USize.size) : Buf α len :=
  let r := sumsGo add v (USize.ofNat len) (toNat_ofNat_lt (Buf.lt_usize_of Word.width_pos h)) 0 z
    (ByteArray.replicate (len * Word.width α) 0) (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; exact h)
  ⟨r.1, r.2, by rw [r.2]; exact h⟩

theorem get_sums (add : α → α → α) (z : α) (v : USize → α) (h) (Y : Nat → α) (hv : ∀ k : USize, k.toNat < len → v k = Y (k.toNat + 1)) (i : Fin len) :
    (sums len add z v h).get i = ((List.range' 1 i.val).map Y).foldl add z := by
  show Word.read _ i.val = _
  unfold sums
  refine (sumsGo_spec add v _ _ (fun k => ((List.range' 1 k).map Y).foldl add z) (fun j hj => ?_) 0 _ _ _ i.val i.isLt).trans ?_
  · rw [hv j hj, List.range'_1_concat, List.map_append, List.foldl_append, Nat.add_comm 1]; rfl
  · exact ite_eq_left (Nat.zero_le _)

omit [Word α] in
/-- A soma de `w` posições é a diferença de duas somas acumuladas. -/
theorem sums_sub (add sub : α → α → α) (z : α) (assoc : ∀ a b c, add (add a b) c = add a (add b c)) (hz : ∀ a, add a z = a)
    (hz' : ∀ a, add z a = a) (hs : ∀ a b, sub (add a b) a = b) (Y : Nat → α) (k w : Nat) :
    sub (((List.range' 1 (k + w)).map Y).foldl add z) (((List.range' 1 k).map Y).foldl add z) = ((List.range' (k + 1) w).map Y).foldl add z := by
  have key : ∀ (l : List α) (a : α), l.foldl add a = add a (l.foldl add z) := by
    intro l
    induction l with
    | nil => intro a; exact (hz a).symm
    | cons x l ih => intro a; rw [List.foldl_cons, List.foldl_cons, ih, ih (add z x), hz', assoc]
  rw [← List.range'_append_1, List.map_append, List.foldl_append, key, hs, Nat.add_comm 1]

end
end Roll

/-! ## As linhas de uma janela -/

namespace Roll

/-- A linha `lo + j - w` da coluna; nulo se ela não existir. -/
def item {V : Type} {n : Nat} (c : Fin n → Option V) (lo w j : Nat) : Option V :=
  if h : w ≤ lo + j ∧ lo + j - w < n then c ⟨lo + j - w, h.2⟩ else none

/-- Os valores não nulos das últimas `w` linhas até `i`, do mais velho para o mais novo, são os das posições `k + 1 … k + w`. -/
theorem window_eq {V : Type} {n : Nat} (c : Fin n → Option V) (lo w k i : Nat) (hi : i = lo + k) (hn : i < n) :
    ((((((List.finRange n).map c).take (i + 1)).reverse.take w).filterMap id).reverse) = ((List.range' (k + 1) w).map (item c lo w)).filterMap id := by
  rw [← List.filterMap_reverse, List.take_reverse, List.reverse_reverse]
  have e : List.range' (k + 1) w = List.range' (k + 1) (w - (i + 1)) ++ List.range' (k + 1 + (w - (i + 1))) (w - (w - (i + 1))) := by
    rw [List.range'_append_1]; congr 1; omega
  rw [e, List.map_append, List.filterMap_append]
  have e0 : ((List.range' (k + 1) (w - (i + 1))).map (item c lo w)).filterMap id = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    rw [List.mem_range'_1] at hj
    unfold item; rw [dite_eq_right (by omega)]; rfl
  rw [e0, List.nil_append]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp at h1 h2
    simp only [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_finRange, List.getElem_range']
    unfold item
    rw [dite_eq_left (by omega)]
    congr 1; apply Fin.ext
    simp; omega

/-- O valor da linha `r`, ou `e` se ela for nula ou não existir. -/
@[inline] def rowAt {α : Type} {n : Nat} (nU : USize) (hn : nU.toNat = n) (val : Fin n → α) (ok : Fin n → Bool) (e : α) (r : USize) : α :=
  if h : r < nU then
    let i : Fin n := ⟨r.toNat, hn ▸ USize.lt_iff_toNat_lt.mp h⟩
    if ok i then val i else e
  else e

theorem rowAt_eq {α V : Type} {n : Nat} (nU : USize) (hn : nU.toNat = n) (val : Fin n → α) (ok : Fin n → Bool) (e : α) (dec : α → V)
    (r : USize) (c : Fin n → Option V) (hc : ∀ i, c i = if ok i then some (dec (val i)) else none) (lo w j : Nat)
    (hr : r.toNat = if w ≤ lo + j then lo + j - w else r.toNat) (hr' : w ≤ lo + j ∨ n ≤ r.toNat) :
    dec (rowAt nU hn val ok e r) = (item c lo w j).getD (dec e) := by
  unfold rowAt item
  by_cases h : r < nU
  · have h' := USize.lt_iff_toNat_lt.mp h
    rw [hn] at h'
    have hw : w ≤ lo + j := by omega
    rw [ite_eq_left hw] at hr
    rw [dite_eq_left h, dite_eq_left ⟨hw, by omega⟩, hc]
    simp only [hr]
    cases ok ⟨lo + j - w, _⟩ <;> rfl
  · have h' : ¬ r.toNat < n := fun x => h (USize.lt_iff_toNat_lt.mpr (by rw [hn]; exact x))
    rw [dite_eq_right h, dite_eq_right]
    · rfl
    · intro ⟨h1, h2⟩; rw [ite_eq_left h1] at hr; omega

/-- A posição `k + 1`, com a volta do contador quando a linha não existe. -/
theorem back_toNat {n : Nat} (k lo w1 : USize) (h : lo.toNat + k.toNat < USize.size) (hn : n * 2 < USize.size) (hw : w1.toNat ≤ n) :
    (k + (lo - w1)).toNat = (if w1.toNat + 1 ≤ lo.toNat + (k.toNat + 1) then lo.toNat + (k.toNat + 1) - (w1.toNat + 1) else (k + (lo - w1)).toNat) ∧
      (w1.toNat + 1 ≤ lo.toNat + (k.toNat + 1) ∨ n ≤ (k + (lo - w1)).toNat) := by
  rw [USize.toNat_add, USize.toNat_sub]
  have e : USize.size = 2 ^ System.Platform.numBits := rfl
  have h1 := k.toNat_lt_size; have h2 := lo.toNat_lt_size; have h3 := w1.toNat_lt_size
  rw [e] at h h1 h2 h3 hn
  rcases System.Platform.numBits_eq with hb | hb <;> simp only [hb] at h h1 h2 h3 hn ⊢ <;> split <;> omega

theorem count_eq {V : Type} (l : List (Option V)) (h : l.length < 2 ^ 32) :
    (l.map fun o => if o.isSome then (1 : UInt32) else 0).foldl (· + ·) 0 = UInt32.ofNat (l.filterMap id).length := by
  have key : ∀ (l : List (Option V)) (s : Nat), (l.map fun o => if o.isSome then (1 : UInt32) else 0).foldl (· + ·) (UInt32.ofNat s) = UInt32.ofNat (s + (l.filterMap id).length) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons o l ih =>
      intro s
      cases o with
      | none => rw [List.map_cons, List.foldl_cons]; simpa using ih s
      | some x =>
        rw [List.map_cons, List.foldl_cons]
        have := ih (s + 1)
        rw [UInt32.ofNat_add] at this
        simp only [Option.isSome_some, ite_true, List.filterMap_cons, id, List.length_cons]
        rw [show s + ((l.filterMap id).length + 1) = s + 1 + (l.filterMap id).length by omega]
        exact this
  simpa using key l 0

/-- Com nulos: os não nulos antes de cada posição das janelas das linhas `8 * q …`. -/
@[inline] def counts {n : Nat} (v : Bitmap n) (w1 : USize) (q len : Nat) (nU : USize) (hn : nU.toNat = n) (_ : n * 8 < USize.size)
    (hq : 8 * q + len ≤ n) (hw : w1.toNat + 1 ≤ n) : Buf UInt32 (len + (w1.toNat + 1)) :=
  let d := USize.ofNat (8 * q) - w1
  sums (len + (w1.toNat + 1)) (· + ·) (0 : UInt32) (fun k => rowAt nU hn (fun _ => (1 : UInt32)) v.get 0 (k + d)) (by show _ * 4 < _; omega)

/-- Os não nulos da janela são a diferença de duas contagens. -/
theorem counts_sub {V : Type} {n : Nat} (c : Fin n → Option V) (v : Bitmap n) (hc : ∀ i, (c i).isSome = v.get i) (w1 : USize) (q len : Nat)
    (nU : USize) (hn : nU.toNat = n) (h : n * 8 < USize.size) (hq : 8 * q + len ≤ n) (hw : w1.toNat + 1 ≤ n) (h32 : n + 1 < 2 ^ 32) (k : Fin len) (h1 h2) :
    ((counts v w1 q len nU hn h hq hw).get ⟨k.val + (w1.toNat + 1), h1⟩ - (counts v w1 q len nU hn h hq hw).get ⟨k.val, h2⟩).toNat =
      (((List.range' (k.val + 1) (w1.toNat + 1)).map (item c (8 * q) (w1.toNat + 1))).filterMap id).length := by
  have hk := k.isLt
  have hlo : (USize.ofNat (8 * q)).toNat = 8 * q := toNat_ofNat_lt (by omega)
  have hs : ∀ j : USize, j.toNat < len + (w1.toNat + 1) → rowAt nU hn (fun _ => (1 : UInt32)) v.get 0 (j + (USize.ofNat (8 * q) - w1)) =
      (fun o : Option V => if o.isSome then (1 : UInt32) else 0) (item c (8 * q) (w1.toNat + 1) (j.toNat + 1)) := by
    intro j hj
    obtain ⟨b1, b2⟩ := back_toNat (n := n) j (USize.ofNat (8 * q)) w1 (by rw [hlo]; omega) (by omega) (by omega)
    rw [hlo] at b1 b2
    have := rowAt_eq nU hn (fun _ => (1 : UInt32)) v.get 0 id _ (fun i => if v.get i then some (1 : UInt32) else none) (fun _ => rfl) (8 * q) (w1.toNat + 1) (j.toNat + 1) b1 b2
    simp only [id] at this
    rw [this]
    unfold item
    split
    · simp only [hc]; split <;> rfl
    · rfl
  unfold counts
  simp only [get_sums (· + ·) (0 : UInt32) _ _ (fun j => (fun o : Option V => if o.isSome then (1 : UInt32) else 0) (item c (8 * q) (w1.toNat + 1) j)) hs]
  have := sums_sub (· + ·) (· - ·) (0 : UInt32) UInt32.add_assoc (fun a => UInt32.add_zero a) (fun a => UInt32.zero_add a) (fun a b => by rw [UInt32.add_comm, UInt32.add_sub_cancel])
    (fun j => (fun o : Option V => if o.isSome then (1 : UInt32) else 0) (item c (8 * q) (w1.toNat + 1) j)) k.val (w1.toNat + 1)
  rw [this]
  have hcnt := count_eq ((List.range' (k.val + 1) (w1.toNat + 1)).map (item c (8 * q) (w1.toNat + 1))) (by simp; omega)
  rw [List.map_map] at hcnt
  simp only [Function.comp_def] at hcnt
  rw [hcnt]
  apply UInt32.toNat_ofNat_of_lt'
  show _ < 2 ^ 32
  refine Nat.lt_of_le_of_lt (List.length_filterMap_le ..) ?_; simp; omega

/-- Sem nulos, a janela tem todas as linhas que existem. -/
theorem count_dense {V : Type} {n : Nat} (c : Fin n → Option V) (hc : ∀ i, (c i).isSome = true) (w q len : Nat) (hq : 8 * q + len ≤ n) (k : Fin len) :
    (((List.range' (k.val + 1) w).map (item c (8 * q) w)).filterMap id).length = min w (8 * q + k.val + 1) := by
  have hk := k.isLt
  rw [← window_eq c (8 * q) w k.val (8 * q + k.val) rfl (by omega)]
  have all : ∀ l : List (Fin n), ((l.map c).filterMap id).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have := hc x
      cases e : c x with
      | none => rw [e] at this; cases this
      | some y => simp only [List.map_cons, e, List.filterMap_cons, id, List.length_cons]; exact congrArg (· + 1) ih
  rw [← List.map_take, ← List.map_reverse, ← List.map_take, List.length_reverse, all]
  simp only [List.length_take, List.length_reverse, List.length_finRange]
  omega

/-- A validade das janelas das linhas `8 * q …`: pelo menos `m` valores, e não zero, a não ser que `z`. Sem nulos, só depende da
posição; com nulos, vem de duas contagens acumuladas. -/
@[inline] def valid {n : Nat} (v : Option (Bitmap n)) (z : Bool) (w1 : USize) (m q len : Nat) (nU : USize) (hn : nU.toNat = n) (h : n * 8 < USize.size)
    (hq : 8 * q + len ≤ n) (hw : w1.toNat + 1 ≤ n) : Option (Bitmap len) :=
  match v with
  | none => shiftValid (N := n) none (if m ≤ w1.toNat + 1 then m - 1 else n) 0 q len (by omega)
  | some v =>
    let cs := counts v w1 q len nU hn h hq hw
    some (Bitmap.ofFnB len (fun k =>
      let x := (cs.get ⟨k.val + (w1.toNat + 1), by omega⟩ - cs.get ⟨k.val, by omega⟩).toNat
      (z || x != 0) && decide (m ≤ x)) (by omega))

theorem vget_valid {V : Type} {n : Nat} (c : Fin n → Option V) (v : Option (Bitmap n)) (z : Bool) (hc : ∀ i, (c i).isSome = vget v i) (w1 : USize) (m q len : Nat)
    (nU : USize) (hn : nU.toNat = n) (h : n * 8 < USize.size) (hq : 8 * q + len ≤ n) (hw : w1.toNat + 1 ≤ n) (h32 : n + 1 < 2 ^ 32) (k : Fin len) :
    vget (valid v z w1 m q len nU hn h hq hw) k =
      let l := (((List.range' (k.val + 1) (w1.toNat + 1)).map (item c (8 * q) (w1.toNat + 1))).filterMap id).length
      ((z || l != 0) && decide (m ≤ l)) := by
  have hk := k.isLt
  cases v with
  | none =>
    simp only [valid]
    rw [vget_shiftValid, count_dense c (fun i => by rw [hc]; rfl) _ q len hq k]
    simp only [vget]
    rw [Bool.eq_iff_iff]
    simp only [dite_eq_ite, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
    by_cases h2 : m ≤ w1.toNat + 1 <;> simp only [h2, ite_true, ite_false] <;> split <;> simp <;> omega
  | some v =>
    simp only [valid]
    show Bitmap.get _ k = _
    rw [Bitmap.ofFnB_eq, Bitmap.get_ofFn]
    simp only [counts_sub c v hc w1 q len nU hn h hq hw h32 k]

end Roll
end Tabulean
