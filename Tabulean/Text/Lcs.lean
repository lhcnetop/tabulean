import Tabulean.Text.Levenshtein

/-! # Maior subsequência comum

`lcs a b` é o comprimento da maior sequência de caracteres que aparece nos dois textos na mesma ordem, com outros no meio ou não
(`lcs_sublist`, `lcs_max`). `lcsU` calcula com 64 linhas da tabela por palavra: `v` diz em que linhas a tabela **não** sobe em relação
à linha de cima, e a soma `v + (v &&& iguais)` leva de uma linha para a outra o "sobe nesta coluna". -/

namespace Tabulean.Text
open Utf8

/-- O comprimento da maior subsequência comum. -/
def lcs {α : Type} [DecidableEq α] : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => if x = y then lcs xs ys + 1 else max (lcs xs (y :: ys)) (lcs (x :: xs) ys)

section
variable {α : Type} [DecidableEq α]

@[simp] theorem lcs_nil_left (ys : List α) : lcs [] ys = 0 := by rw [lcs]
@[simp] theorem lcs_nil_right (xs : List α) : lcs xs [] = 0 := by cases xs <;> simp [lcs]
theorem lcs_cons (x y : α) (xs ys : List α) : lcs (x :: xs) (y :: ys) = if x = y then lcs xs ys + 1 else max (lcs xs (y :: ys)) (lcs (x :: xs) ys) := by rw [lcs]

/-- **Existe uma subsequência comum com esse comprimento.** -/
theorem lcs_sublist : (a b : List α) → ∃ c : List α, c.Sublist a ∧ c.Sublist b ∧ c.length = lcs a b
  | [], b => ⟨[], .slnil, List.nil_sublist _, by simp⟩
  | x :: a, [] => ⟨[], List.nil_sublist _, .slnil, by simp⟩
  | x :: a, y :: b => by
    rw [lcs_cons]
    by_cases h : x = y
    · obtain ⟨c, h1, h2, h3⟩ := lcs_sublist a b
      rw [ite_eq_left h]
      exact ⟨x :: c, h1.cons_cons x, h ▸ h2.cons_cons x, by simp [h3]⟩
    · rw [ite_eq_right h]
      obtain ⟨c, h1, h2, h3⟩ := lcs_sublist a (y :: b)
      obtain ⟨d, k1, k2, k3⟩ := lcs_sublist (x :: a) b
      by_cases k : lcs a (y :: b) ≤ lcs (x :: a) b
      · exact ⟨d, k1, k2.cons y, by omega⟩
      · exact ⟨c, h1.cons x, h2, by omega⟩
termination_by a b => a.length + b.length

/-- **Nenhuma subsequência comum é mais longa.** -/
theorem lcs_max : (a b c : List α) → c.Sublist a → c.Sublist b → c.length ≤ lcs a b
  | [], b, c, h, _ => by rw [List.sublist_nil.mp h]; simp
  | x :: a, [], c, _, h => by rw [List.sublist_nil.mp h]; simp
  | x :: a, y :: b, c, h1, h2 => by
    rw [lcs_cons]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl]
      cases c with
      | nil => simp
      | cons z c =>
        have := lcs_max a b c (by simpa using h1.tail) (by simpa using h2.tail)
        simp only [List.length_cons]; omega
    · rw [ite_eq_right h]
      cases h1 with
      | cons _ h1 => have := lcs_max a (y :: b) c h1 h2; omega
      | cons_cons _ h1 =>
        rename_i c
        cases h2 with
        | cons _ h2 => have := lcs_max (x :: a) b (x :: c) (h1.cons_cons x) h2; omega
        | cons_cons _ h2 => exact absurd rfl h
termination_by a b => a.length + b.length

theorem lcs_comm (a b : List α) : lcs a b = lcs b a := by
  obtain ⟨c, h1, h2, h3⟩ := lcs_sublist a b
  obtain ⟨d, k1, k2, k3⟩ := lcs_sublist b a
  have := lcs_max b a c h2 h1
  have := lcs_max a b d k2 k1
  omega

theorem lcs_self (a : List α) : lcs a a = a.length := by
  induction a with
  | nil => simp
  | cons x a ih => rw [lcs_cons, ite_eq_left rfl, ih]; rfl

theorem lcs_le (a b : List α) : lcs a b ≤ min a.length b.length := by
  obtain ⟨c, h1, h2, h3⟩ := lcs_sublist a b
  have := h1.length_le; have := h2.length_le; omega

theorem lcs_append_left (c a b : List α) : lcs (c ++ a) (c ++ b) = c.length + lcs a b := by
  induction c with
  | nil => simp
  | cons x c ih => rw [List.cons_append, List.cons_append, lcs_cons, ite_eq_left rfl, ih, List.length_cons]; omega

end

/-! ## A tabela -/

/-- A maior subsequência comum entre `i` elementos de um lado e `j` do outro, se `M i j` diz quais pares são iguais. -/
def lcsGrid (M : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => if M i j then lcsGrid M i j + 1 else max (lcsGrid M i (j + 1)) (lcsGrid M (i + 1) j)

section
variable (M : Nat → Nat → Bool)

@[simp] theorem lcsGrid_zero (j : Nat) : lcsGrid M 0 j = 0 := by rw [lcsGrid]
@[simp] theorem lcsGrid_col0 (i : Nat) : lcsGrid M i 0 = 0 := by cases i <;> rw [lcsGrid]
theorem lcsGrid_succ (i j : Nat) : lcsGrid M (i + 1) (j + 1) = if M i j then lcsGrid M i j + 1 else max (lcsGrid M i (j + 1)) (lcsGrid M (i + 1) j) := by rw [lcsGrid]

/-- Vizinhos sobem 0 ou 1. -/
theorem lcsGrid_bounds : (i j : Nat) → (lcsGrid M i j ≤ lcsGrid M (i + 1) j ∧ lcsGrid M (i + 1) j ≤ lcsGrid M i j + 1) ∧
    (lcsGrid M i j ≤ lcsGrid M i (j + 1) ∧ lcsGrid M i (j + 1) ≤ lcsGrid M i j + 1)
  | 0, 0 => by simp
  | 0, j + 1 => by
    have h := (lcsGrid_bounds 0 j).1
    simp only [lcsGrid_zero] at *
    rw [lcsGrid_succ]; split <;> simp only [lcsGrid_zero] <;> omega
  | i + 1, 0 => by
    have h := (lcsGrid_bounds i 0).2
    simp only [lcsGrid_col0] at *
    rw [lcsGrid_succ]; split <;> simp only [lcsGrid_col0] <;> omega
  | i + 1, j + 1 => by
    have a := lcsGrid_bounds (i + 1) j
    have b := lcsGrid_bounds i (j + 1)
    have c := lcsGrid_bounds i j
    constructor
    · rw [lcsGrid_succ M (i + 1) j]; have := lcsGrid_succ M i j; split <;> split at this <;> omega
    · rw [lcsGrid_succ M i (j + 1)]; have := lcsGrid_succ M i j; split <;> split at this <;> omega
termination_by i j => i + j

theorem lcsGrid_le (i j : Nat) : lcsGrid M i j ≤ j := by
  induction j with
  | zero => simp
  | succ j ih => have := (lcsGrid_bounds M i j).2.2; omega

end

theorem lcsGrid_take {α : Type} [DecidableEq α] (us vs : List α) : (i j : Nat) → i ≤ us.length → j ≤ vs.length →
    lcsGrid (sameAt us vs) i j = lcs (us.take i).reverse (vs.take j).reverse
  | 0, j, _, hj => by simp
  | i + 1, 0, hi, _ => by simp
  | i + 1, j + 1, hi, hj => by
    have e1 : (us.take (i + 1)).reverse = us[i] :: (us.take i).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    have e2 : (vs.take (j + 1)).reverse = vs[j] :: (vs.take j).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    have h1 := lcsGrid_take us vs i j (by omega) (by omega)
    have h2 := lcsGrid_take us vs i (j + 1) (by omega) hj
    have h3 := lcsGrid_take us vs (i + 1) j hi (by omega)
    have hm : sameAt us vs i j = decide (us[i] = vs[j]) := by
      unfold sameAt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      by_cases h : us[i] = vs[j] <;> simp [h]
    rw [lcsGrid_succ, hm, h1, h2, h3, e1, e2, lcs_cons]
    simp only [decide_eq_true_eq]
termination_by i j => i + j

theorem lcsGrid_congr {M N : Nat → Nat → Bool} {m n : Nat} (h : ∀ i j, i < m → j < n → M i j = N i j) :
    (i j : Nat) → i ≤ m → j ≤ n → lcsGrid M i j = lcsGrid N i j
  | 0, j, _, _ => by simp
  | i + 1, 0, _, _ => by simp
  | i + 1, j + 1, hi, hj => by
    rw [lcsGrid_succ, lcsGrid_succ, h i j (by omega) (by omega), lcsGrid_congr h i j (by omega) (by omega), lcsGrid_congr h i (j + 1) (by omega) hj,
      lcsGrid_congr h (i + 1) j hi (by omega)]
termination_by i j => i + j

theorem pairs_fromEnd (l m : List Char) {i j : Nat} (hi : i < l.length) (hj : j < m.length) :
    pairs l.length (fromEnd l) (fromEnd m) i j = sameAt l.reverse m.reverse i j := by
  unfold pairs sameAt fromEnd
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hj)]
  generalize l.reverse[i]'(by simpa using hi) = u
  generalize m.reverse[j]'(by simpa using hj) = v
  by_cases e : u = v
  · simp [hi, e]
  · have h1 : (u.val == v.val) = false := beq_eq_false_iff_ne.mpr fun k => e (Char.ext k)
    have h2 : (u == v) = false := beq_eq_false_iff_ne.mpr e
    simp [hi, h1, h2]

theorem lcsGrid_fromEnd (l m : List Char) : lcsGrid (pairs l.length (fromEnd l) (fromEnd m)) l.length m.length = lcs l m := by
  have h := lcsGrid_take l.reverse m.reverse l.length m.length (by simp) (by simp)
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), List.reverse_reverse, List.reverse_reverse] at h
  rw [← h]
  exact lcsGrid_congr (m := l.length) (n := m.length) (fun i j hi hj => pairs_fromEnd l m hi hj) _ _ (Nat.le_refl _) (Nat.le_refl _)

/-! ## 64 linhas por palavra -/

section
variable (M : Nat → Nat → Bool)

/-- As linhas `r … r + 64` da coluna `j`: o bit `i` diz que a linha `r + i + 1` é igual à de cima. -/
def Flat (r j : Nat) (v : UInt64) : Prop := ∀ i, i < 64 → bit v i = decide (lcsGrid M (r + i + 1) j = lcsGrid M (r + i) j)

/-- A linha `i` sobe ao passar da coluna `j` para a seguinte? -/
def Rise (i j : Nat) (h : Bool) : Prop := h = decide (lcsGrid M i (j + 1) = lcsGrid M i j + 1)

/-- Em que linhas a linha de cima sobe. `e` são os iguais e `h` é a linha acima do bloco. -/
@[inline] def riseIn (e v h : UInt64) : UInt64 := let u := v &&& (e ||| h); ((u + v) ^^^ u ^^^ v) ||| h
/-- Em que linhas a tabela sobe. -/
@[inline] def riseOut (e v i : UInt64) : UInt64 := v &&& (e ||| i)

variable {M}

/-- O passo em um bit. -/
private theorem step1 {a b c d : Nat} {m v h : Bool} (hd : d = if m = true then a + 1 else max c b) (hv : v = decide (b = a)) (hh : h = decide (c = a + 1))
    (h1 : a ≤ b ∧ b ≤ a + 1) (h2 : a ≤ c ∧ c ≤ a + 1) : (v && (m || h)) = decide (d = b + 1) ∧ (v ^^ (h ^^ (v && (m || h)))) = decide (d = c) := by
  subst hv hh hd
  have hb : b = a ∨ b = a + 1 := by omega
  have hc : c = a ∨ c = a + 1 := by omega
  cases m <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> subst hb hc <;> simp <;> omega

theorem lcs_step {r j : Nat} {v e h : UInt64} (hv : Flat M r j v) (he : EqAt M r j e) (hh : Rise M r j (bit h 0)) (h0 : ∀ i, 0 < i → bit h i = false) :
    let i := riseIn e v h
    let o := riseOut e v i
    (∀ k, k < 64 → Rise M (r + k + 1) j (bit o k)) ∧ Flat M r (j + 1) (v ^^^ (i ^^^ o)) := by
  intro i o
  have one : ∀ k, k < 64 → Rise M (r + k) j (bit i k) → Rise M (r + k + 1) j (bit o k) ∧
      bit (v ^^^ (i ^^^ o)) k = decide (lcsGrid M (r + k + 1) (j + 1) = lcsGrid M (r + k) (j + 1)) := by
    intro k hk hi
    have b := lcsGrid_bounds M (r + k) j
    obtain ⟨o1, o2⟩ := step1 (lcsGrid_succ M (r + k) j) (hv k hk) hi b.1 b.2
    rw [← he k hk] at o1 o2
    have eo : bit o k = (bit v k && (bit e k || bit i k)) := by simp only [o, riseOut, bit_and, bit_or]
    exact ⟨eo.trans o1, by rw [bit_xor, bit_xor, eo]; exact o2⟩
  have cin : ∀ k, k < 64 → bit i k = (carryAt (v &&& (e ||| h)) v k || bit h k) := by
    intro k hk
    simp only [i, riseIn, bit_or, bit_xor, bit_add _ _ _ hk]
    cases bit (v &&& (e ||| h)) k <;> cases bit v k <;> cases carryAt (v &&& (e ||| h)) v k <;> simp
  have key : ∀ k, k < 64 → Rise M (r + k) j (bit i k) := by
    intro k
    induction k with
    | zero => intro hk; rw [cin 0 hk, carryAt_zero, Bool.false_or]; exact hh
    | succ k ih =>
      intro hk
      have k1 := ih (by omega)
      have k2 := (one k (by omega) k1).1
      have : bit i (k + 1) = bit o k := by
        rw [cin _ hk, h0 _ (by omega), Bool.or_false, carryAt_succ]
        simp only [o, riseOut, bit_and, bit_or, cin k (by omega)]
        cases bit v k <;> cases bit e k <;> cases bit h k <;> cases carryAt (v &&& (e ||| h)) v k <;> rfl
      rw [this]; exact k2
  exact ⟨fun k hk => (one k hk (key k hk)).1, fun k hk => (one k hk (key k hk)).2⟩

/-- `1` se a linha `i` sobe na coluna `j`. -/
def riseB (M : Nat → Nat → Bool) (i j : Nat) : UInt8 := if lcsGrid M i (j + 1) = lcsGrid M i j + 1 then 1 else 0

theorem riseB_bit (i j : Nat) : Rise M i j (bit (riseB M i j).toUInt64 0) ∧ ∀ k, 0 < k → bit (riseB M i j).toUInt64 k = false := by
  unfold Rise riseB
  split
  · rename_i h; exact ⟨by rw [decide_eq_true h]; decide, fun k hk => by rw [show (1 : UInt8).toUInt64 = 1 from rfl, bit_one]; simp; omega⟩
  · rename_i h; exact ⟨by rw [decide_eq_false h]; decide, fun k hk => by rw [show (0 : UInt8).toUInt64 = 0 from rfl, bit_zero]⟩

theorem rise_byte {i j : Nat} {o s : UInt64} (hs : s.toNat < 64) (h : Rise M i j (bit o s.toNat)) : ((o >>> s) &&& 1).toUInt8 = riseB M i j := by
  rw [shr_and_one _ _ hs, h]
  unfold riseB
  by_cases k : lcsGrid M i (j + 1) = lcsGrid M i j + 1
  · simp only [k, decide_true, ite_true]; rfl
  · simp only [k, decide_false]; rfl

theorem rise_sum {i j : Nat} {o s sc : UInt64} (hs : s.toNat < 64) (h : Rise M i j (bit o s.toNat)) (hc : sc = UInt64.ofNat (lcsGrid M i j)) :
    sc + ((o >>> s) &&& 1) = UInt64.ofNat (lcsGrid M i (j + 1)) := by
  rw [shr_and_one _ _ hs, h, hc]
  have b := (lcsGrid_bounds M i j).2
  by_cases k : lcsGrid M i (j + 1) = lcsGrid M i j + 1
  · simp only [k, decide_true, ite_true, UInt64.ofNat_add]; rfl
  · rw [show lcsGrid M i (j + 1) = lcsGrid M i j by omega]; simp

end

/-- O bloco cuja última linha é a `s`. `H` entra com as subidas da linha de cima e sai com as da última; `sc` soma as da última. -/
@[specialize] def lcsStrip (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (j : USize)
    (v sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat) : {r : ByteArray × UInt64 // r.1.size = nU.toNat} :=
  if h : j < nU then
    have hj : j.toNat < H.size := hH ▸ USize.lt_iff_toNat_lt.mp h
    let b := (H.uget j hj).toUInt64
    let e := eq (y j h)
    let i := riseIn e v b
    let o := riseOut e v i
    let t := (o >>> s) &&& 1
    lcsStrip nU y eq s (j + 1) (v ^^^ (i ^^^ o)) (sc + t) (H.uset j t.toUInt8 hj) ((size_uset8 ..).trans hH)
  else ⟨(H, sc), hH⟩
termination_by nU.toNat - j.toNat
decreasing_by rw [usize_toNat_succ j nU h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- O que `lcsStrip` entrega. -/
def LcsOk (M : Nat → Nat → Bool) (i n : Nat) (o : {r : ByteArray × UInt64 // r.1.size = n}) : Prop :=
  o.1.2 = UInt64.ofNat (lcsGrid M i n) ∧ ∀ t (ht : t < o.1.1.size), o.1.1[t] = riseB M i t

theorem lcsStrip_ok (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (M : Nat → Nat → Bool) (r : Nat)
    (hs : s.toNat < 64) (he : ∀ j h, EqAt M r j.toNat (eq (y j h)))
    (j : USize) (v sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat) (hj : j.toNat ≤ nU.toNat) (hc : Flat M r j.toNat v)
    (hsc : sc = UInt64.ofNat (lcsGrid M (r + s.toNat + 1) j.toNat))
    (hb : ∀ t (ht : t < H.size), H[t] = if t < j.toNat then riseB M (r + s.toNat + 1) t else riseB M r t) :
    LcsOk M (r + s.toNat + 1) nU.toNat (lcsStrip nU y eq s j v sc H hH) := by
  induction j, v, sc, H, hH using lcsStrip.induct (y := y) (eq := eq) (s := s) with
  | case1 j v sc H hH hlt hj' b e i o t ih =>
    have hjn := USize.lt_iff_toNat_lt.mp hlt
    have hs' := usize_toNat_succ j nU hlt
    have eb : b = (riseB M r j.toNat).toUInt64 := by
      have := hb j.toNat hj'
      rw [ite_eq_right (Nat.lt_irrefl _)] at this; exact congrArg UInt8.toUInt64 this
    obtain ⟨o1, o2⟩ := lcs_step (h := b) hc (he j hlt) (by rw [eb]; exact (riseB_bit r j.toNat).1) (by rw [eb]; exact (riseB_bit r j.toNat).2)
    have o1 := o1 s.toNat hs
    unfold lcsStrip
    rw [dite_eq_left hlt]
    refine ih (by omega) (hs' ▸ o2) (hs' ▸ rise_sum hs o1 hsc) fun t ht => ?_
    have ht' : t < H.size := by rw [size_uset8] at ht; exact ht
    rw [hs', getElem_uset8]
    split
    · rename_i q; subst q
      rw [ite_eq_left (Nat.lt_succ_self _)]
      exact rise_byte hs o1
    · rename_i q
      rw [hb t ht']
      by_cases h1 : t < j.toNat
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  | case2 j v sc H hH hlt =>
    have hn : ¬ j.toNat < nU.toNat := fun q => hlt (USize.lt_iff_toNat_lt.mpr q)
    have e : j.toNat = nU.toNat := by omega
    unfold lcsStrip
    rw [dite_eq_right hlt]
    refine ⟨by rw [e] at hsc; exact hsc, fun t ht => ?_⟩
    have ht' : t < H.size := ht
    show H[t] = _
    rw [hb t ht', ite_eq_left (by omega)]

/-- Os blocos a partir da linha `r`. -/
@[specialize] def lcsStrips (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (r : USize) (sc : UInt64)
    (H : ByteArray) (hH : H.size = nU.toNat) : UInt64 :=
  if h : r < mU then
    let c : USize := if mU - r < 64 then mU - r else 64
    have hr := USize.lt_iff_toNat_lt.mp h
    have hc : 0 < c.toNat ∧ r.toNat + c.toNat ≤ mU.toNat := by
      have e := USize.toNat_sub_of_le mU r (USize.le_iff_toNat_le.mpr (by omega))
      have e64 : (64 : USize).toNat = 64 := toNat_ofNat_lt (small 64 (by decide))
      simp only [c]
      split
      · rw [e]; omega
      · rename_i q
        have q := mt USize.lt_iff_toNat_lt.mpr q
        rw [e, e64] at q; rw [e64]; omega
    have hm := mU.toNat_lt_size
    have hd : mU.toNat - (r + c).toNat < mU.toNat - r.toNat := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
    let xs := fun (i : USize) (hi : i < c) => x (r + i) (USize.lt_iff_toNat_lt.mpr (by
      have := USize.lt_iff_toNat_lt.mp hi; rw [usize_toNat_add_lt _ _ (by omega)]; omega))
    let tab := peqGo c xs 0 1 tab0 size_tab0
    let o := lcsStrip nU y (eqOf c xs tab.1 tab.2) (c - 1).toUInt64 0 0xFFFFFFFFFFFFFFFF 0 H hH
    lcsStrips mU nU x y (r + c) o.1.2 o.1.1 o.2
  else sc
termination_by mU.toNat - r.toNat
decreasing_by exact hd

theorem lcsStrips_ok (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (x' y' : Nat → UInt32)
    (hx : ∀ i h, x i h = x' i.toNat) (hy : ∀ j h, y j h = y' j.toNat) (r : USize) (sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat)
    (hr : r.toNat ≤ mU.toNat) (hsc : sc = UInt64.ofNat (lcsGrid (pairs mU.toNat x' y') r.toNat nU.toNat))
    (hb : ∀ t (ht : t < H.size), H[t] = riseB (pairs mU.toNat x' y') r.toNat t) :
    lcsStrips mU nU x y r sc H hH = UInt64.ofNat (lcsGrid (pairs mU.toNat x' y') mU.toNat nU.toNat) := by
  induction r, sc, H, hH using lcsStrips.induct (x := x) (y := y) with
  | case1 r sc H hH h c hr' hc hm hd xs tab o ih =>
    unfold lcsStrips
    rw [dite_eq_left h]
    have e1 : (1 : USize).toNat = 1 := by simp
    have e0 : (0 : USize).toNat = 0 := by simp
    have e64 : (64 : USize).toNat = 64 := toNat_ofNat_lt (small 64 (by decide))
    have es := USize.toNat_sub_of_le mU r (USize.le_iff_toNat_le.mpr (by omega))
    have hc64 : c.toNat ≤ 64 ∧ (c.toNat = 64 ∨ r.toNat + c.toNat = mU.toNat) := by
      simp only [c]
      split
      · rename_i q; have q := USize.lt_iff_toNat_lt.mp q; rw [es, e64] at q; rw [es]; omega
      · rw [e64]; omega
    have ec : (c - 1).toUInt64.toNat = c.toNat - 1 := by
      rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e1]
    have er : (r + c).toNat = r.toNat + c.toNat := usize_toNat_add_lt _ _ (by omega)
    have hxs : ∀ i hi, xs i hi = x' (r.toNat + i.toNat) := by
      intro i hi
      have := USize.lt_iff_toNat_lt.mp hi
      simp only [xs]; rw [hx, usize_toNat_add_lt _ _ (by omega)]
    have ht := peqGo_ok c xs (fun i => x' (r.toNat + i)) hxs 0 1 tab0 size_tab0 (by omega) (by rw [e0]; exact oneBit_zero) (by rw [e0]; exact tab0_ok _)
    have hl : r.toNat + (c - 1).toUInt64.toNat + 1 = r.toNat + c.toNat := by omega
    have key := lcsStrip_ok nU y (eqOf c xs tab.1 tab.2) (c - 1).toUInt64 (pairs mU.toNat x' y') r.toNat (by omega)
      (fun j hj i hi => by
        rw [eqOf_ok hxs ht _ _ hi, hy]
        unfold pairs
        congr 1
        rw [decide_eq_decide]; omega)
      0 0xFFFFFFFFFFFFFFFF 0 H hH (by omega) (by rw [e0]; intro i hi; rw [bit_ones i hi]; simp)
      (by rw [e0, lcsGrid_col0]; rfl)
      (fun t ht => by rw [e0, ite_eq_right (by omega)]; exact hb t ht)
    rw [hl, ← er] at key
    exact ih (by omega) key.1 key.2
  | case2 r sc H hH h =>
    have : ¬ r.toNat < mU.toNat := fun q => h (USize.lt_iff_toNat_lt.mpr q)
    unfold lcsStrips
    rw [dite_eq_right h, hsc, show r.toNat = mU.toNat by omega]

/-- A maior subsequência comum de `x 0 … x (mU - 1)` e `y 0 … y (nU - 1)`. -/
@[inline] def lcsGridU (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) : UInt64 :=
  lcsStrips mU nU x y 0 0 (ByteArray.replicate nU.toNat 0) (Buf.size_replicate _ _)

theorem lcsGridU_ok (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (x' y' : Nat → UInt32)
    (hx : ∀ i h, x i h = x' i.toNat) (hy : ∀ j h, y j h = y' j.toNat) :
    lcsGridU mU nU x y = UInt64.ofNat (lcsGrid (pairs mU.toNat x' y') mU.toNat nU.toNat) := by
  have e0 : (0 : USize).toNat = 0 := by simp
  refine lcsStrips_ok mU nU x y x' y' hx hy 0 0 (ByteArray.replicate nU.toNat 0) (Buf.size_replicate _ _) (by omega) (by rw [e0, lcsGrid_zero]; rfl) fun t ht => ?_
  rw [e0]
  have : riseB (pairs mU.toNat x' y') 0 t = 0 := by unfold riseB; simp only [lcsGrid_zero]; rfl
  rw [this]
  show (ByteArray.replicate nU.toNat 0).data[t] = 0
  simp [ByteArray.replicate]

/-! ## Nos bytes -/

/-- A maior subsequência comum de `a[p, pe)`, com `m` caracteres, e `b[q, qe)`, com `n`. -/
def lcsTable (a b : ByteArray) (p pe q qe m n : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size)
    (hm : m.toNat ≤ pe.toNat ∧ m.toNat * 4 < USize.size) (hn : n.toNat ≤ qe.toNat ∧ n.toNat * 4 < USize.size) : UInt64 :=
  if pe - p = m && qe - q = n then
    lcsGridU m n (byteAtEnd a pe m hm.1 ha) (byteAtEnd b qe n hn.1 hb)
  else
    let ca := codesU a p pe ha m
    let cb := codesU b q qe hb n
    lcsGridU m n (codeAtEnd ca m (size_codesU ..) hm.2) (codeAtEnd cb n (size_codesU ..) hn.2)

theorem lcsTable_ok {a b : ByteArray} {p pe q qe m n : USize} {l r : List Char} (hl : Span a p pe l) (hr : Span b q qe r)
    (hm : m.toNat = l.length) (hn : n.toNat = r.length) {hm' hn'} : lcsTable a b p pe q qe m n hl.size hr.size hm' hn' = UInt64.ofNat (lcs l r) := by
  have key : ∀ (x : (i : USize) → i < m → UInt32) (y : (j : USize) → j < n → UInt32), (∀ i h, x i h = fromEnd l i.toNat) →
      (∀ j h, y j h = fromEnd r j.toNat) → lcsGridU m n x y = UInt64.ofNat (lcs l r) := by
    intro x y hx hy
    have := lcsGridU_ok m n x y (fromEnd l) (fromEnd r) hx hy
    rwa [hm, hn, lcsGrid_fromEnd] at this
  have len : ∀ {d : ByteArray} {p e n : USize} {l : List Char}, Span d p e l → n.toNat = l.length → e - p = n → (enc l).length = l.length := by
    intro d p e n l h hn he
    have := USize.toNat_sub_of_le e p (USize.le_iff_toNat_le.mpr h.le)
    rw [h.enc, length_bs h.size, ← hn, ← he, this]
  unfold lcsTable
  split
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact key _ _ (fun i hi => byteAtEnd_ok hl hm (len hl hm e.1) hm'.1 i hi) (fun j hj => byteAtEnd_ok hr hn (len hr hn e.2) hn'.1 j hj)
  · exact key _ _ (fun i hi => codeAtEnd_ok hl hm hm'.2 i hi) (fun j hj => codeAtEnd_ok hr hn hn'.2 j hj)

/-- A maior subsequência comum de `a[p, pe)` e `b[q, qe)`: o começo em comum, mais a do resto. -/
@[inline] def lcsU (a b : ByteArray) (asc : Bool) (p pe q qe : USize) (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) : UInt64 :=
  let i := stripU a b p pe q qe ha.le hb.le ha.size hb.size (size_lt ha.small) (size_lt hb.small)
  let m0 := lenU a asc p pe ha.size
  let m := lenU a asc (p + i) pe ha.size
  let n := lenU b asc (q + i) qe hb.size
  if h : fits pe m = true ∧ fits qe n = true then
    (m0 - m).toUInt64 + (if m ≤ n then lcsTable a b (p + i) pe (q + i) qe m n ha.size hb.size (fits_ok h.1) (fits_ok h.2)
      else lcsTable b a (q + i) qe (p + i) pe n m hb.size ha.size (fits_ok h.2) (fits_ok h.1))
  else 0

/-- O que se conta do começo em comum. -/
theorem head_len {m0 m : USize} {c l : List Char} (h0 : m0.toNat = (c ++ l).length) (h : m.toNat = l.length) : (m0 - m).toUInt64 = UInt64.ofNat c.length := by
  rw [List.length_append] at h0
  apply UInt64.toNat_inj.mp
  have := m0.toNat_lt_size
  have : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  omega

theorem lcsU_ok {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe)
    (hl : Span a p pe l) (hr : Span b q qe r) : lcsU a b asc p pe q qe ha hb = UInt64.ofNat (lcs l r) := by
  obtain ⟨c, l', r', rfl, rfl, sl, sr, _⟩ := strip_span hl hr ha.edge hb.edge (size_lt ha.small) (size_lt hb.small)
  have s1 := ha.small; have s2 := hb.small
  unfold lcsU
  simp only
  rw [dite_eq_left ⟨fits_of s1 ha.ascii sl, fits_of s2 hb.ascii sr⟩, lcs_append_left, UInt64.ofNat_add,
    head_len (lenU_ok ha.ascii hl (by omega)) (lenU_ok ha.ascii sl (by omega))]
  congr 1
  split
  · exact lcsTable_ok sl sr (lenU_ok ha.ascii sl (by omega)) (lenU_ok hb.ascii sr (by omega))
  · rw [lcs_comm]; exact lcsTable_ok sr sl (lenU_ok hb.ascii sr (by omega)) (lenU_ok ha.ascii sl (by omega))

/-! ## Começo em comum -/

/-- Quantos caracteres do começo os dois textos têm em comum. -/
def prefixLen {α : Type} [DecidableEq α] : List α → List α → Nat
  | x :: a, y :: b => if x = y then prefixLen a b + 1 else 0
  | _, _ => 0

/-- **Os `prefixLen` primeiros são iguais.** -/
theorem prefixLen_take {α : Type} [DecidableEq α] (a b : List α) : a.take (prefixLen a b) = b.take (prefixLen a b) := by
  induction a generalizing b with
  | nil => simp [prefixLen]
  | cons x a ih => cases b with
    | nil => simp [prefixLen]
    | cons y b => unfold prefixLen; split <;> simp [*]

/-- **Nenhum começo em comum é mais longo.** -/
theorem prefixLen_max {α : Type} [DecidableEq α] (c a b : List α) (ha : c <+: a) (hb : c <+: b) : c.length ≤ prefixLen a b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  induction c with
  | nil => simp
  | cons x c ih => simp only [List.cons_append, prefixLen, ite_true, List.length_cons]; omega

@[inline] def prefixU (a b : ByteArray) (asc : Bool) (p pe q qe : USize) (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) : UInt64 :=
  let i := stripU a b p pe q qe ha.le hb.le ha.size hb.size (size_lt ha.small) (size_lt hb.small)
  (lenU a asc p pe ha.size - lenU a asc (p + i) pe ha.size).toUInt64

theorem prefixLen_append {α : Type} [DecidableEq α] (c l r : List α) (h : ∀ x y s t, l = x :: s → r = y :: t → x ≠ y) : prefixLen (c ++ l) (c ++ r) = c.length := by
  induction c with
  | nil => cases l <;> cases r <;> simp [prefixLen]; exact h _ _ _ _ rfl rfl
  | cons x c ih => simp only [List.cons_append, prefixLen, ite_true, ih, List.length_cons]

theorem prefixU_ok {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe)
    (hl : Span a p pe l) (hr : Span b q qe r) : prefixU a b asc p pe q qe ha hb = UInt64.ofNat (prefixLen l r) := by
  obtain ⟨c, l', r', rfl, rfl, sl, sr, hne⟩ := strip_span hl hr ha.edge hb.edge (size_lt ha.small) (size_lt hb.small)
  have s1 := ha.small
  rw [prefixLen_append c l' r' hne]
  exact head_len (lenU_ok ha.ascii hl (by omega)) (lenU_ok ha.ascii sl (by omega))

end Tabulean.Text
