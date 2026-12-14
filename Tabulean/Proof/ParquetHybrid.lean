import Tabulean.Proof.ParquetSnappy
import Tabulean.Proof.ParquetGather8

/-! # Índices do dicionário: ler o híbrido RLE/bit-packed

O formato vira uma relação (`Runs`): uma sequência de trechos que codifica `m` números de `bw` bits. Os dois leitores
devolvem os números codificados: `indices` num buffer de `UInt32` (`indices_runs`), e `gatherDict` direto como valores
do dicionário (`gatherDict_runs`). O que o escritor grava é uma dessas sequências (`ParquetHybridWrite`). -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Escrever itens de largura fixa -/

/-- O byte `i` de uma palavra. -/
def byt (v : UInt64) (i : Nat) : UInt8 := (v >>> (8 * i).toUInt64).toUInt8

theorem byt_bit (v : UInt64) (i k : Nat) (hi : i < 8) (hk : k < 8) : (byt v i).toNat.testBit k = v.toNat.testBit (8 * i + k) := by
  have e : (8 * i).toUInt64.toNat = 8 * i := by simp; omega
  unfold byt
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (a := 8 * i) (by omega),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

theorem u8_ext {x y : UInt8} (h : ∀ k < 8, x.toNat.testBit k = y.toNat.testBit k) : x = y := u8_of_bits fun k hk => h k hk

theorem byt32 (v : UInt64) (i : Nat) (hi : i < 4) : (v.toUInt32 >>> (8 * i).toUInt32).toUInt8 = byt v i := by
  apply u8_ext
  intro k hk
  have e : (8 * i).toUInt32.toNat = 8 * i := by simp; omega
  rw [byt_bit v i k (by omega) hk, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, e, Nat.mod_eq_of_lt (a := 8 * i) (by omega),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]
  simp [hk]; omega

/-- `out'` é `out` com `m` itens de `w` bytes escritos a partir do byte `o`; o item `j` tem os bytes `V j`. -/
structure Wrote (out out' : ByteArray) (o w m : Nat) (V : Nat → Nat → UInt8) : Prop where
  size : out'.size = out.size
  new : ∀ j < m, ∀ i < w, gb out' (o + j * w + i) = V j i
  old : ∀ x, x < o ∨ o + m * w ≤ x → gb out' x = gb out x

theorem Wrote.nil (out : ByteArray) (o w : Nat) (V : Nat → Nat → UInt8) : Wrote out out o w 0 V :=
  ⟨rfl, fun _ h => absurd h (by omega), fun _ _ => rfl⟩

theorem Wrote.append {a b c : ByteArray} {o w m1 m2 m : Nat} {V : Nat → Nat → UInt8} (h1 : Wrote a b o w m1 V)
    (h2 : Wrote b c (o + m1 * w) w m2 fun j => V (m1 + j)) (hm : m = m1 + m2) : Wrote a c o w m V := by
  subst hm
  refine ⟨h2.size.trans h1.size, fun j hj i hi => ?_, fun x hx => ?_⟩
  · by_cases c1 : j < m1
    · have : j * w + w ≤ m1 * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c1
      rw [h2.old _ (Or.inl (by omega))]; exact h1.new j c1 i hi
    · have := h2.new (j - m1) (by omega) i hi
      rw [show m1 + (j - m1) = j by omega] at this
      rw [← this]; congr 1
      have : j * w = m1 * w + (j - m1) * w := by rw [← Nat.add_mul]; congr 1; omega
      omega
  · rw [Nat.add_mul] at hx
    rw [h2.old _ (by omega), h1.old _ (by omega)]

theorem Wrote.at {a b : ByteArray} {o o' w m : Nat} {V : Nat → Nat → UInt8} (h : Wrote a b o w m V) (e : o = o') : Wrote a b o' w m V := e ▸ h

/-- Escrever zero itens é não mudar nada; `V` não importa. -/
theorem Wrote.zero {a b : ByteArray} {o o' w m : Nat} {V V' : Nat → Nat → UInt8} (h : Wrote a b o w m V) (hm : m = 0) (e : o = o') :
    Wrote a b o' w 0 V' := by
  subst hm; subst e; exact ⟨h.size, fun _ h => absurd h (by omega), h.old⟩

theorem wrote_put {w : Nat} (hw : w = 4 ∨ w = 8) (out : ByteArray) (o : Nat) (v : UInt64) (hs : out.size < USize.size)
    (h : o + w ≤ out.size) {V : Nat → Nat → UInt8} (hV : ∀ i < w, byt v i = V 0 i) :
    Wrote out (putVal out w.toUSize o.toUSize v) o w 1 V := by
  have to := toUSize_toNat (n := o) (by omega)
  have key : ∀ x, gb (putVal out w.toUSize o.toUSize v) x = if o ≤ x ∧ x < o + w then byt v (x - o) else gb out x := by
    intro x
    unfold putVal
    rw [w8_beq hw]
    rcases hw with rfl | rfl
    · simp only [show ((4 : Nat) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [wru32_eq _ _ hs (by omega), gb_wr32 _ _ _ _ (by omega) hs, to]
      split
      · exact byt32 v _ (by omega)
      · rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [wru64_eq _ _ hs (by omega), gb_wr64 _ _ _ _ (by omega) hs, to]; rfl
  refine ⟨size_put .., fun j hj i hi => ?_, fun x hx => ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [key, ite_eq_left (by omega), ← hV i hi]; congr 1; omega
  · rw [key, ite_eq_right (by omega)]

theorem w4_put (out : ByteArray) (o : USize) (v : UInt64) : wru32 out o v.toUInt32 = putVal out (4 : Nat).toUSize o v := by
  unfold putVal
  rw [w8_beq (Or.inl rfl)]; rfl

/-! ## Um número de `bw` bits -/

theorem mask_toNat {bw : Nat} (h : bw ≤ 32) : (((1 : UInt64) <<< bw.toUInt64) - 1).toNat = 2 ^ bw - 1 := by
  have e : bw.toUInt64.toNat = bw := by simp; omega
  have h1 : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) h
  have h2 := Nat.two_pow_pos bw
  have h3 : ((1 : UInt64) <<< bw.toUInt64).toNat = 2 ^ bw := by
    rw [UInt64.toNat_shiftLeft, e, Nat.mod_eq_of_lt (a := bw) (by omega)]
    simp [Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h3]; exact h2), h3]; rfl

/-- O leitor tira do bit `B` o número de `bw` bits que está lá. -/
theorem readBits {b : ByteArray} {bw B x : Nat} (hbw : bw ≤ 32) (hB : B < 2 ^ 63) (hBs : B / 8 < USize.size)
    (hbits : ∀ t < bw, bitAt b (B + t) = x.testBit t) (hx : x < 2 ^ bw) :
    ((rdu64 b (B.toUInt64 >>> 3).toUSize >>> (B.toUInt64 &&& 7)) &&& (((1 : UInt64) <<< bw.toUInt64) - 1)).toNat = x := by
  have tB : B.toUInt64.toNat = B := by simp; omega
  have t3 : (B.toUInt64 >>> 3).toNat = B / 8 := by
    rw [UInt64.toNat_shiftRight, tB]; simp [Nat.shiftRight_eq_div_pow]
  have t7 : (B.toUInt64 &&& 7).toNat = B % 8 := by
    rw [UInt64.toNat_and, tB, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have tu : (B.toUInt64 >>> 3).toUSize.toNat = B / 8 := by
    rw [UInt64.toNat_toUSize, t3]; exact Nat.mod_eq_of_lt hBs
  rw [UInt64.toNat_and, mask_toNat hbw, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, t7, rdu64_eq, tu,
    Nat.mod_eq_of_lt (a := B % 8) (by omega)]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow]
  by_cases ht : t < bw
  · rw [Nat.testBit_shiftRight, rd64_testBit _ _ _ (by omega), ← hbits t ht]
    simp only [ht, decide_true, Bool.true_and]; congr 1; omega
  · simp only [ht, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- O item `j` de um trecho bit-packed que começa no byte `q`. -/
def PackedAt (b : ByteArray) (bw q : Nat) (X : Nat → Nat) (m : Nat) : Prop :=
  ∀ j < m, ∀ t < bw, bitAt b (8 * q + j * bw + t) = (X j).testBit t

/-! ## O formato -/

/-- `b[p, e)` codifica `m` números de `bw` bits: `X 0, …, X (m - 1)`. Um trecho RLE repete um número; um bit-packed traz
grupos de 8, e o último pode sobrar. -/
inductive Runs (b : ByteArray) (bw : Nat) : (X : Nat → Nat) → (m p e : Nat) → Prop where
  | nil {X p} : Runs b bw X 0 p p
  | rle {X m p e q} (c : Nat) (h0 : 0 < c) (hc : c ≤ m) (hh : Holds b p (venc 10 (2 * c))) (hq : q = p + (venc 10 (2 * c)).length)
      (hv : (rd32 b q).toNat % 2 ^ (8 * ((bw + 7) / 8)) = X 0) (hX : ∀ j < c, X j = X 0)
      (rest : Runs b bw (fun j => X (c + j)) (m - c) (q + (bw + 7) / 8) e) : Runs b bw X m p e
  | pack {X m p e q} (g : Nat) (h0 : 0 < g) (hm : 0 < m) (hg : 2 * g + 1 < 128 ^ 10) (hh : Holds b p (venc 10 (2 * g + 1)))
      (hq : q = p + (venc 10 (2 * g + 1)).length) (hb : PackedAt b bw q X (min (g * 8) m))
      (rest : Runs b bw (fun j => X (g * 8 + j)) (m - g * 8) (q + g * bw) e) : Runs b bw X m p e

theorem venc_pos (v : Nat) : 0 < (venc 10 v).length := by unfold venc; split <;> simp

theorem Runs.le {b : ByteArray} {bw : Nat} {X : Nat → Nat} {m p e : Nat} (h : Runs b bw X m p e) : p ≤ e ∧ (0 < m → p < e) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, fun h => absurd h (by omega)⟩
  | @rle X m p e q c h0 hc hh hq hv hX rest ih => have := venc_pos (2 * c); omega
  | @pack X m p e q g h0 hm hg hh hq hb rest ih => have := venc_pos (2 * g + 1); omega

/-! ## O leitor, trecho a trecho -/

theorem unpackU_spec {b : ByteArray} {bw : Nat} (hbw : bw ≤ 32) : ∀ (f B o : Nat) (X : Nat → Nat) (out : ByteArray),
    (∀ j < f, ∀ t < bw, bitAt b (B + j * bw + t) = (X j).testBit t) → (∀ j < f, X j < 2 ^ bw) → B + f * bw < 2 ^ 63 →
    (B + f * bw) / 8 < USize.size → out.size < USize.size → o + f * 4 ≤ out.size →
    Wrote out (unpackU b bw.toUInt64 (((1 : UInt64) <<< bw.toUInt64) - 1) out B.toUInt64 o.toUSize f) o 4 f fun j => byt (X j).toUInt64 := by
  intro f
  induction f with
  | zero => intro B o X out _ _ _ _ _ _; exact Wrote.nil ..
  | succ f ih =>
    intro B o X out h1 h2 h3 h4 h5 h6
    have hp : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbw
    rw [Nat.succ_mul] at h3 h4 h6
    unfold unpackU
    dsimp only
    have hv := readBits (b := b) (B := B) (x := X 0) hbw (by omega) (by omega) (fun t ht => by
      have := h1 0 (by omega) t ht; rwa [Nat.zero_mul, Nat.add_zero] at this) (h2 0 (by omega))
    generalize ((rdu64 b (B.toUInt64 >>> 3).toUSize >>> (B.toUInt64 &&& 7)) &&& (((1 : UInt64) <<< bw.toUInt64) - 1)) = v at hv ⊢
    have ev : v = (X 0).toUInt64 := by rw [← hv]; simp
    have e1 : B.toUInt64 + bw.toUInt64 = (B + bw).toUInt64 := by simp
    have e2 : o.toUSize + 4 = (o + 4).toUSize := by
      have := usize_big
      rw [show (4 : USize) = (4 : Nat).toUSize from rfl, ofN_add (by omega)]
    rw [w4_put, e1, e2]
    have w1 := wrote_put (V := fun j => byt (X j).toUInt64) (Or.inl rfl) out o v h5 (by omega) (fun i _ => by rw [ev])
    exact w1.append (ih (B + bw) (o + 4) (fun j => X (1 + j)) _ (fun j hj t ht => by
      rw [← h1 (1 + j) (by omega) t ht]; congr 1; rw [Nat.add_mul]; omega) (fun j hj => h2 _ (by omega)) (by omega) (by omega)
      (by rw [w1.size]; exact h5) (by rw [w1.size]; omega)) (by omega)

theorem dictVal_byt {w : Nat} (hw : w = 4 ∨ w = 8) (d : ByteArray) (ix i : Nat) (hi : i < w) (h : ix * w < USize.size) :
    byt (dictVal d w.toUSize ix.toUSize) i = gb d (ix * w + i) := by
  have hix : ix < USize.size := by rcases hw with rfl | rfl <;> omega
  have t := toUSize_toNat hix
  unfold dictVal
  rw [w8_beq hw]
  rcases hw with rfl | rfl
  · simp only [show ((4 : Nat) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [← byt32 _ _ hi, rdu32_eq, show (ix.toUSize <<< 2).toNat = ix * 4 by have := shl_toNat ix.toUSize 2 4 (by omega) rfl (by rw [t]; exact h); rwa [t] at this,
      UInt32.toUInt32_toUInt64, rd32_byte _ _ _ hi]
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [rdu64_eq, show (ix.toUSize <<< 3).toNat = ix * 8 by have := shl_toNat ix.toUSize 3 8 (by omega) rfl (by rw [t]; exact h); rwa [t] at this]
    exact rd64_byte _ _ _ hi

theorem bpGather_spec {b d : ByteArray} {bw w dn : Nat} (hw : w = 4 ∨ w = 8) (hbw : bw ≤ 32)
    (hdn : dn * w < USize.size) (hdn2 : dn < 2 ^ 64) : ∀ (f B o : Nat) (X : Nat → Nat) (out : ByteArray),
    (∀ j < f, ∀ t < bw, bitAt b (B + j * bw + t) = (X j).testBit t) → (∀ j < f, X j < 2 ^ bw) → (∀ j < f, X j < dn) →
    B + f * bw < 2 ^ 63 → (B + f * bw) / 8 < USize.size → out.size < USize.size → o + f * w ≤ out.size →
    ∃ out', bpGather b bw.toUInt64 (((1 : UInt64) <<< bw.toUInt64) - 1) d dn.toUInt64 w.toUSize out B.toUInt64 o.toUSize f = .ok out' ∧
      Wrote out out' o w f fun j i => gb d (X j * w + i) := by
  intro f
  induction f with
  | zero => intro B o X out _ _ _ _ _ _ _; exact ⟨_, rfl, Wrote.nil ..⟩
  | succ f ih =>
    intro B o X out h1 h2 hd h3 h4 h5 h6
    have hp : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbw
    rw [Nat.succ_mul] at h3 h4 h6
    unfold bpGather
    dsimp only
    have hv := readBits (b := b) (B := B) (x := X 0) hbw (by omega) (by omega) (fun t ht => by
      have := h1 0 (by omega) t ht; rwa [Nat.zero_mul, Nat.add_zero] at this) (h2 0 (by omega))
    have hx0 := hd 0 (by omega)
    have hx2 := h2 0 (by omega)
    have hxw : X 0 * w < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hdn
    generalize ((rdu64 b (B.toUInt64 >>> 3).toUSize >>> (B.toUInt64 &&& 7)) &&& (((1 : UInt64) <<< bw.toUInt64) - 1)) = v at hv ⊢
    have ev : v = (X 0).toUInt64 := by rw [← hv]; simp
    have c : v < dn.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, hv]; simp; omega
    have eu : v.toUSize = (X 0).toUSize := by
      apply USize.toNat_inj.1
      have : X 0 < USize.size := by rcases hw with rfl | rfl <;> omega
      rw [UInt64.toNat_toUSize, hv, toUSize_toNat this]; exact Nat.mod_eq_of_lt this
    have e1 : B.toUInt64 + bw.toUInt64 = (B + bw).toUInt64 := by simp
    have e2 : o.toUSize + w.toUSize = (o + w).toUSize := ofN_add (by omega)
    simp only [c, ↓reduceIte, eu, e1, e2]
    have w1 := wrote_put (V := fun j i => gb d (X j * w + i)) hw out o (dictVal d w.toUSize (X 0).toUSize) h5 (by omega)
      (fun i hi => dictVal_byt hw d _ i hi hxw)
    obtain ⟨out', r1, r2⟩ := ih (B + bw) (o + w) (fun j => X (1 + j)) _ (fun j hj t ht => by
      rw [← h1 (1 + j) (by omega) t ht]; congr 1; rw [Nat.add_mul]; omega) (fun j hj => h2 _ (by omega)) (fun j hj => hd _ (by omega))
      (by omega) (by omega) (by rw [w1.size]; exact h5) (by rw [w1.size]; omega)
    exact ⟨out', r1, w1.append (by rwa [Nat.one_mul]) (by omega)⟩

/-- `fillU` repete a palavra `v`; o último passo pode ser de 4 bytes. -/
theorem fillU_spec (v : UInt64) : ∀ (f o L : Nat) (out : ByteArray), L % 4 = 0 → L < 8 * f → out.size + 8 < USize.size → o + L ≤ out.size →
    (fillU out v o.toUSize (o + L).toUSize f).size = out.size ∧
      ∀ x, gb (fillU out v o.toUSize (o + L).toUSize f) x = if o ≤ x ∧ x < o + L then byt v ((x - o) % 8) else gb out x := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro o L out _ h _ _; omega
  | succ f ih =>
    intro o L out h4 hf hs hL
    have to := toUSize_toNat (n := o) (by omega)
    unfold fillU
    by_cases c : 8 ≤ L
    · have e8 : o.toUSize + 8 = (o + 8).toUSize := by rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega)]
      rw [e8, ite_eq_left ((ofN_le (by omega) (by omega)).2 (by omega))]
      have z := size_wr64' out o.toUSize v
      have g : ∀ x, gb (wru64 out o.toUSize v) x = if o ≤ x ∧ x < o + 8 then byt v (x - o) else gb out x := by
        intro x; rw [wru64_eq _ _ (by omega) (by omega), gb_wr64 _ _ _ _ (by omega) (by omega), to]; rfl
      obtain ⟨i1, i2⟩ := ih (o + 8) (L - 8) (wru64 out o.toUSize v) (by omega) (by omega) (by omega) (by omega)
      rw [show o + 8 + (L - 8) = o + L by omega] at i1 i2
      refine ⟨by omega, fun x => ?_⟩
      rw [i2, g]
      by_cases c1 : o ≤ x ∧ x < o + 8
      · rw [ite_eq_right (by omega), ite_eq_left c1, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
      · by_cases c2 : o + 8 ≤ x ∧ x < o + L
        · rw [ite_eq_left c2, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right c2, ite_eq_right c1, ite_eq_right (by omega)]
    · have n8 : ¬ o.toUSize + 8 ≤ (o + L).toUSize := by
        rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega), ofN_le (by omega) (by omega)]; omega
      rw [ite_eq_right n8]
      by_cases c0 : L = 0
      · subst c0
        rw [Nat.add_zero, ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
        exact ⟨rfl, fun x => by rw [ite_eq_right (by omega)]⟩
      · obtain rfl : L = 4 := by omega
        rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega))]
        refine ⟨size_wru32 .., fun x => ?_⟩
        rw [wru32_eq _ _ (by omega) (by omega), gb_wr32 _ _ _ _ (by omega) (by omega), to]
        split
        · rw [byt32 _ _ (by omega), Nat.mod_eq_of_lt (by omega)]
        · rfl

theorem byt_mod {x i : Nat} (hx : x < 2 ^ 32) (hi : i < 8) (k : Nat) (hk : k < 8) :
    (byt (x.toUInt64 ||| (x.toUInt64 <<< 32)) i).toNat.testBit k = x.testBit (8 * (i % 4) + k) := by
  have e : x.toUInt64.toNat = x := by simp; omega
  rw [byt_bit _ _ _ hi hk, UInt64.toNat_or, Nat.testBit_or, e, UInt64.toNat_shiftLeft, e,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases c : i < 4
  · rw [Nat.mod_eq_of_lt c]; simp [show ¬ 32 ≤ 8 * i + k by omega]
  · have : x.testBit (8 * i + k) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this, show i % 4 = i - 4 by omega]
    simp [show 32 ≤ 8 * i + k by omega, show 8 * i + k < 64 by omega]; congr 1; omega

/-- Repetir um item de 4 bytes, dois por palavra. -/
theorem fill4 {x : Nat} (hx : x < 2 ^ 32) (o c : Nat) (out : ByteArray) (hs : out.size + 8 < USize.size) (h : o + c * 4 ≤ out.size) :
    Wrote out (fillU out (x.toUInt64 ||| (x.toUInt64 <<< 32)) o.toUSize (o + c * 4).toUSize ((c + 1) / 2 + 1)) o 4 c
      fun _ => byt x.toUInt64 := by
  obtain ⟨h1, h2⟩ := fillU_spec (x.toUInt64 ||| (x.toUInt64 <<< 32)) ((c + 1) / 2 + 1) o (c * 4) out (by omega) (by omega) hs h
  refine ⟨h1, fun j hj i hi => ?_, fun y hy => by rw [h2, ite_eq_right (by omega)]⟩
  rw [h2, ite_eq_left (by omega)]
  apply u8_ext
  intro k hk
  rw [byt_mod hx (by omega) k hk, byt_bit _ _ _ (by omega) hk, show (o + j * 4 + i - o) % 8 % 4 = i by omega]
  congr 1; simp; omega

/-- Repetir um item de 8 bytes. -/
theorem fill8 (v : UInt64) (o c : Nat) (out : ByteArray) (hs : out.size + 8 < USize.size) (h : o + c * 8 ≤ out.size) :
    Wrote out (fillU out v o.toUSize (o + c * 8).toUSize (c + 1)) o 8 c fun _ => byt v := by
  obtain ⟨h1, h2⟩ := fillU_spec v (c + 1) o (c * 8) out (by omega) (by omega) hs h
  refine ⟨h1, fun j hj i hi => ?_, fun y hy => by rw [h2, ite_eq_right (by omega)]⟩
  rw [h2, ite_eq_left (by omega), show (o + j * 8 + i - o) % 8 = i by omega]

/-- O número de um trecho RLE. -/
theorem rleVal {b : ByteArray} {bw q x : Nat} (hbw : bw ≤ 32) (h : (rd32 b q).toNat % 2 ^ (8 * ((bw + 7) / 8)) = x) :
    ((rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * ((bw + 7) / 8)).toUInt64) - 1)).toNat = x := by
  rw [UInt64.toNat_and, mask_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt64]; exact h

theorem hdr_even (c : Nat) : ((2 * c) &&& 1 == 0) = true ∧ (2 * c) >>> 1 = c := by
  refine ⟨by rw [Nat.and_one_is_mod]; simp, by rw [Nat.shiftRight_eq_div_pow]; omega⟩
theorem hdr_odd (g : Nat) : ((2 * g + 1) &&& 1 == 0) = false ∧ (2 * g + 1) >>> 1 = g := by
  refine ⟨by rw [Nat.and_one_is_mod]; simp, by rw [Nat.shiftRight_eq_div_pow]; omega⟩

/-- **Índices num buffer:** `hybU32` devolve os números que os trechos codificam. -/
theorem hybU32_runs {b : ByteArray} {bw stop : Nat} (hbw : bw ≤ 32) (hst : stop ≤ b.size) (hb : b.size < USize.size) (hb2 : b.size < 2 ^ 60)
    {X : Nat → Nat} {m p e : Nat} (hR : Runs b bw X m p e) : ∀ (fuel k n : Nat) (out : ByteArray), n = k + m → e ≤ stop → e < p + fuel →
    (∀ j < m, X j < 2 ^ bw) → m < 2 ^ 60 → out.size + 8 < USize.size → 4 * n ≤ out.size →
    ∃ out', hybU32 b stop bw (((1 : UInt64) <<< bw.toUInt64) - 1) fuel p k n out = .ok out' ∧
      Wrote out out' (4 * k) 4 m fun j => byt (X j).toUInt64 := by
  have h128 : 2 ^ 62 < 128 ^ 10 := by decide
  have hp : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbw
  induction hR with
  | @nil X p =>
    intro fuel k n out hn _ hf _ _ _ _
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold hybU32
      simp only [fillF_eq]
      rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, Wrote.nil ..⟩
  | @rle X m p e q c h0 hc hh hq hv hX rest ih =>
    intro fuel k n out hn he hf hlt hm hs hz
    cases fuel with
    | zero => have := rest.le; have := venc_pos (2 * c); omega
    | succ fuel =>
      have hle := rest.le
      have hvp := venc_pos (2 * c)
      obtain ⟨a1, a2⟩ := hdr_even c
      have hx := hlt 0 (by omega)
      have hv' := rleVal hbw hv
      unfold hybU32
      simp only [fillF_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ulebF_eq, uleb_eq (by omega) hh, ← hq]
      simp only [a1, a2, ↓reduceIte]
      rw [ite_eq_right (by omega)]
      generalize (rd32 b q).toUInt64 &&& (((1 : UInt64) <<< (8 * ((bw + 7) / 8)).toUInt64) - 1) = v at hv' ⊢
      have ev : v = (X 0).toUInt64 := by rw [← hv']; simp
      rw [ite_eq_right (by show ¬ _ < v; rw [UInt64.lt_iff_toNat_lt, mask_toNat hbw, hv']; omega), ev, show min c (n - k) = c by omega,
        show 4 * (k + c) = 4 * k + c * 4 by omega]
      have w1 := fill4 (x := X 0) (by omega) (4 * k) c out hs (by omega)
      obtain ⟨out', r1, r2⟩ := ih fuel (k + c) n _ (by omega) he (by omega) (fun j hj => hlt _ (by omega)) (by omega)
        (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
      refine ⟨out', r1, Wrote.append (m1 := c) (m2 := m - c) ⟨w1.size, fun j hj i hi => ?_, w1.old⟩ (r2.at (by omega)) (by omega)⟩
      rw [w1.new j hj i hi, hX j hj]
  | @pack X m p e q g h0 hm0 hg hh hq hbt rest ih =>
    intro fuel k n out hn he hf hlt hm hs hz
    cases fuel with
    | zero => have := rest.le; have := venc_pos (2 * g + 1); omega
    | succ fuel =>
      have hle := rest.le
      have hvp := venc_pos (2 * g + 1)
      obtain ⟨a1, a2⟩ := hdr_odd g
      have hcb : min (g * 8) m * bw ≤ 8 * (g * bw) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 8 g]; exact Nat.mul_le_mul_right _ (by omega)
      unfold hybU32
      simp only [fillF_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ulebF_eq, uleb_eq hg hh, ← hq]
      simp only [a1, a2, Bool.false_eq_true, ↓reduceIte]
      rw [show min (g * 8) (n - k) = min (g * 8) m by omega, ite_eq_right (by omega)]
      have w1 := unpackU_spec (b := b) hbw (min (g * 8) m) (8 * q) (4 * k) X out hbt (fun j hj => hlt j (by omega)) (by omega) (by omega)
        (by omega) (by omega)
      by_cases c : g * 8 ≤ m
      · rw [show min (g * 8) m = g * 8 by omega] at w1 ⊢
        obtain ⟨out', r1, r2⟩ := ih fuel (k + g * 8) n _ (by omega) he (by omega) (fun j hj => hlt _ (by omega)) (by omega)
          (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
        exact ⟨out', r1, w1.append (r2.at (by omega)) (by omega)⟩
      · rw [show min (g * 8) m = m by omega] at w1 ⊢
        obtain ⟨out', r1, r2⟩ := ih fuel (k + m) n _ (by omega) he (by omega) (fun j hj => absurd hj (by omega)) (by omega)
          (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
        exact ⟨out', r1, w1.append (r2.zero (by omega) (by omega)) (by omega)⟩

/-- **Índices direto para valores:** `hybGather` escreve, na linha `k + j`, o valor `X j` do dicionário `d`. -/
theorem hybGather_runs {b d : ByteArray} {bw stop w dn : Nat} (hw : w = 4 ∨ w = 8) (hbw : bw ≤ 32) (hst : stop ≤ b.size)
    (hb : b.size < USize.size) (hb2 : b.size < 2 ^ 60) (hdn : dn * w < USize.size)
    {X : Nat → Nat} {m p e : Nat} (hR : Runs b bw X m p e) : ∀ (fuel k n : Nat) (out : ByteArray), n = k + m → e ≤ stop → e < p + fuel →
    (∀ j < m, X j < 2 ^ bw ∧ X j < dn) → m < 2 ^ 60 → out.size + 8 < USize.size → n * w ≤ out.size →
    ∃ out', hybGather b stop bw (((1 : UInt64) <<< bw.toUInt64) - 1) d dn w fuel p k n out = .ok out' ∧
      Wrote out out' (k * w) w m fun j i => gb d (X j * w + i) := by
  have h128 : 2 ^ 62 < 128 ^ 10 := by decide
  have hp : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbw
  have hdn2 : dn < 2 ^ 64 := by have := usize_le; rcases hw with rfl | rfl <;> omega
  induction hR with
  | @nil X p =>
    intro fuel k n out hn _ hf _ _ _ _
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold hybGather
      simp only [fillF_eq]
      rw [ite_eq_left (by omega)]
      exact ⟨_, rfl, Wrote.nil ..⟩
  | @rle X m p e q c h0 hc hh hq hv hX rest ih =>
    intro fuel k n out hn he hf hlt hm hs hz
    cases fuel with
    | zero => have := rest.le; have := venc_pos (2 * c); omega
    | succ fuel =>
      have hle := rest.le
      have hvp := venc_pos (2 * c)
      obtain ⟨a1, a2⟩ := hdr_even c
      obtain ⟨hx, hx2⟩ := hlt 0 (by omega)
      have hxw : X 0 * w < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hdn
      have hkc : k * w + c * w ≤ out.size := by
        rw [← Nat.add_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hz
      unfold hybGather
      simp only [fillF_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ulebF_eq, uleb_eq (by omega) hh, ← hq]
      simp only [a1, a2, ↓reduceIte]
      rw [ite_eq_right (by omega), rleVal hbw hv, ite_eq_right (by omega), show min c (n - k) = c by omega]
      have w1 : Wrote out (if w = 4 then fillU out (dictVal d w.toUSize (X 0).toUSize ||| (dictVal d w.toUSize (X 0).toUSize <<< 32))
            (4 * k).toUSize (4 * (k + c)).toUSize ((c + 1) / 2 + 1)
          else fillU out (dictVal d w.toUSize (X 0).toUSize) (8 * k).toUSize (8 * (k + c)).toUSize (c + 1)) (k * w) w c
          fun j i => gb d (X j * w + i) := by
        have hV := dictVal_byt hw d (X 0)
        rcases hw with rfl | rfl
        · rw [ite_eq_left rfl, show 4 * k = k * 4 by omega, show 4 * (k + c) = k * 4 + c * 4 by omega]
          obtain ⟨v, e1, e2⟩ : ∃ v < 2 ^ 32, dictVal d (4 : Nat).toUSize (X 0).toUSize = v.toUInt64 := by
            refine ⟨_, (rdu32 d ((X 0).toUSize <<< 2)).toNat_lt, ?_⟩
            unfold dictVal; rw [w8_beq (Or.inl rfl)]; simp
          rw [e2] at hV ⊢
          have w1 := fill4 e1 (k * 4) c out hs hkc
          exact ⟨w1.size, fun j hj i hi => by rw [w1.new j hj i hi, hX j hj, hV i hi hxw], w1.old⟩
        · rw [ite_eq_right (by decide), show 8 * k = k * 8 by omega, show 8 * (k + c) = k * 8 + c * 8 by omega]
          have w1 := fill8 (dictVal d (8 : Nat).toUSize (X 0).toUSize) (k * 8) c out hs hkc
          exact ⟨w1.size, fun j hj i hi => by rw [w1.new j hj i hi, hX j hj, hV i hi hxw], w1.old⟩
      simp only [beq_iff_eq]
      obtain ⟨out', r1, r2⟩ := ih fuel (k + c) n _ (by omega) he (by omega) (fun j hj => hlt _ (by omega)) (by omega)
        (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
      exact ⟨out', r1, w1.append (r2.at (Nat.add_mul ..)) (by omega)⟩
  | @pack X m p e q g h0 hm0 hg hh hq hbt rest ih =>
    intro fuel k n out hn he hf hlt hm hs hz
    cases fuel with
    | zero => have := rest.le; have := venc_pos (2 * g + 1); omega
    | succ fuel =>
      have hle := rest.le
      have hvp := venc_pos (2 * g + 1)
      obtain ⟨a1, a2⟩ := hdr_odd g
      have hcb : min (g * 8) m * bw ≤ 8 * (g * bw) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 8 g]; exact Nat.mul_le_mul_right _ (by omega)
      have hkc : k * w + min (g * 8) m * w ≤ out.size := by
        rw [← Nat.add_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hz
      unfold hybGather
      simp only [fillF_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ulebF_eq, uleb_eq hg hh, ← hq]
      simp only [a1, a2, Bool.false_eq_true, ↓reduceIte]
      rw [show min (g * 8) (n - k) = min (g * 8) m by omega, ite_eq_right (by omega), Nat.mul_comm w k]
      obtain ⟨o1, e1, w1⟩ := bpGather_spec (b := b) (d := d) hw hbw hdn hdn2 (min (g * 8) m) (8 * q) (k * w) X out hbt
        (fun j hj => (hlt j (by omega)).1) (fun j hj => (hlt j (by omega)).2) (by omega) (by omega) (by omega) hkc
      rw [bpRun_eq, e1]
      dsimp only
      by_cases c : g * 8 ≤ m
      · rw [show min (g * 8) m = g * 8 by omega] at w1 ⊢
        obtain ⟨out', r1, r2⟩ := ih fuel (k + g * 8) n _ (by omega) he (by omega) (fun j hj => hlt _ (by omega)) (by omega)
          (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
        exact ⟨out', r1, w1.append (r2.at (Nat.add_mul ..)) (by omega)⟩
      · rw [show min (g * 8) m = m by omega] at w1 ⊢
        obtain ⟨out', r1, r2⟩ := ih fuel (k + m) n _ (by omega) he (by omega) (fun j hj => absurd hj (by omega)) (by omega)
          (by rw [w1.size]; exact hs) (by rw [w1.size]; exact hz)
        exact ⟨out', r1, w1.append (r2.zero (by omega) (Nat.add_mul ..)) (by omega)⟩

/-! ## Uma página inteira de índices -/

theorem indices_runs {b : ByteArray} {bw p e n : Nat} (hbw : bw ≤ 32) (he : e ≤ b.size) (hb : b.size < USize.size) (hb2 : b.size < 2 ^ 60)
    {X : Nat → Nat} (hR : Runs b bw X n p e) (hX : ∀ j < n, X j < 2 ^ bw) (hn : n < 2 ^ 60) (hs : 4 * n + 8 < USize.size) :
    ∃ idx, indices b p e bw n = .ok idx ∧ idx.size = 4 * n ∧ ∀ j < n, ∀ i < 4, gb idx (4 * j + i) = byt (X j).toUInt64 i := by
  have hle := hR.le
  have hz : (ByteArray.replicate (4 * n) 0).size = 4 * n := Buf.size_replicate _ _
  obtain ⟨out', r1, r2⟩ := hybU32_runs hbw he hb hb2 hR (e - p + 1) 0 n (ByteArray.replicate (4 * n) 0) (by omega) (Nat.le_refl _)
    (by omega) hX hn (by rw [hz]; exact hs) (by rw [hz]; exact Nat.le_refl _)
  refine ⟨out', ?_, r2.size.trans hz, fun j hj i hi => ?_⟩
  · unfold indices; rw [ite_eq_right (by omega)]; exact r1
  · rw [← r2.new j hj i hi]; congr 1; omega

theorem gatherDict_runs {b d out : ByteArray} {bw w dn p e row n : Nat} (hw : w = 4 ∨ w = 8) (hbw : bw ≤ 32) (he : e ≤ b.size)
    (hb : b.size < USize.size) (hb2 : b.size < 2 ^ 60) (hdn : dn * w < USize.size) {X : Nat → Nat} (hR : Runs b bw X n p e)
    (hX : ∀ j < n, X j < 2 ^ bw ∧ X j < dn) (hn : n < 2 ^ 60) (hs : out.size + 8 < USize.size) (hz : (row + n) * w ≤ out.size) :
    ∃ out', gatherDict b p e bw d dn w out row n = .ok out' ∧ Wrote out out' (row * w) w n fun j i => gb d (X j * w + i) := by
  have hle := hR.le
  unfold gatherDict; rw [ite_eq_right (by omega)]
  exact hybGather_runs hw hbw he hb hb2 hdn hR (e - p + 1) row (row + n) out rfl (Nat.le_refl _) (by omega) hX hn hs hz

end Tabulean.Parquet
