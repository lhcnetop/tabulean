import Tabulean.Proof.ParquetHybrid

/-! # Índices do dicionário: o que o escritor grava

`hybrid_runs`: o que `E.hybrid` devolve é uma sequência de trechos (`Runs`) que codifica os índices pedidos. Junto com
`indices_runs` e `gatherDict_runs`, dá a ida e volta dos índices. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Bits escritos por palavra -/

theorem bitAt_wr32 (a : ByteArray) (i t : Nat) (v : UInt32) (h : i + 4 ≤ a.size) (hs : a.size < USize.size) (ht : t < 32) :
    bitAt (wr32 a i v) (8 * i + t) = v.toNat.testBit t := by
  rw [bitAt_testBit, gb_wr32 _ _ _ _ h hs, ite_eq_left (by omega)]
  have := byt32 v.toUInt64 ((8 * i + t) / 8 - i) (by omega)
  rw [UInt32.toUInt32_toUInt64] at this
  rw [this, byt_bit _ _ _ (by omega) (by omega), UInt32.toNat_toUInt64]; congr 1; omega

theorem bitAt_wr64 (a : ByteArray) (i t : Nat) (v : UInt64) (h : i + 8 ≤ a.size) (hs : a.size < USize.size) (ht : t < 64) :
    bitAt (wr64 a i v) (8 * i + t) = v.toNat.testBit t := by
  rw [bitAt_testBit, gb_wr64 _ _ _ _ h hs, ite_eq_left (by omega)]
  show (byt v ((8 * i + t) / 8 - i)).toNat.testBit _ = _
  rw [byt_bit _ _ _ (by omega) (by omega)]; congr 1; omega

theorem bitAt_eq {a b : ByteArray} {i : Nat} (h : gb a (i / 8) = gb b (i / 8)) : bitAt a i = bitAt b i := bitAt_congr h rfl

/-! ## Um grupo de 8 -/

/-- O índice `i`, ou zero além de `e`. -/
def idxAt (idx : ByteArray) (e i : Nat) : Nat := if i < e then (rd32 idx (4 * i)).toNat else 0

theorem rdIdx (idx : ByteArray) {i : Nat} (h : 4 * i < USize.size) : rdu32 idx (i.toUSize <<< 2) = rd32 idx (4 * i) := by
  have t := toUSize_toNat (n := i) (by omega)
  have := shl_toNat i.toUSize 2 4 (by omega) rfl (by rw [t]; omega)
  rw [rdu32_eq, Nat.mul_comm 4 i, ← t]; rw [t] at this ⊢; exact congrArg _ this

theorem pack8_go {idx : ByteArray} {i e bw O : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hi : 4 * (i + 8) < USize.size) (he : 4 * e < USize.size)
    (hlt : ∀ k, idxAt idx e k < 2 ^ bw) : ∀ (f j o nb : Nat) (acc : UInt64) (out : ByteArray), f + j = 9 → j ≤ 8 → O ≤ o →
    8 * (o - O) + nb = j * bw → nb < 32 → acc.toNat < 2 ^ nb →
    (∀ t < nb, acc.toNat.testBit t = (idxAt idx e (i + (8 * (o - O) + t) / bw)).testBit ((8 * (o - O) + t) % bw)) →
    O + bw + 8 ≤ out.size → out.size < USize.size →
    let r := E.pack8.go idx i.toUSize e.toUSize bw.toUInt64 out o.toUSize j.toUSize acc nb.toUInt64 f
    r.size = out.size ∧ (∀ x < o, gb r x = gb out x) ∧
      ∀ t, 8 * (o - O) ≤ t → t < 8 * bw → bitAt r (8 * O + t) = (idxAt idx e (i + t / bw)).testBit (t % bw) := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro j o nb acc out h1 h2; omega
  | succ f ih =>
    intro j o nb acc out hf hj hO hnb h32 hacc hbits hz hs
    dsimp only
    have hjb : j * bw ≤ 8 * bw := Nat.mul_le_mul_right _ hj
    have to := toUSize_toNat (n := o) (by omega)
    have tnb : nb.toUInt64.toNat = nb := by simp; omega
    unfold E.pack8.go
    by_cases c : j = 8
    · subst c
      have cj : (8 : Nat).toUSize ≥ 8 := by rw [show (8 : USize) = (8 : Nat).toUSize from rfl]; exact (ofN_le (by omega) (by omega)).2 (Nat.le_refl _)
      rw [ite_eq_left cj]
      by_cases c0 : nb = 0
      · subst c0
        rw [ite_eq_left (by rfl)]
        exact ⟨rfl, fun _ _ => rfl, fun t h1 h2 => by omega⟩
      · rw [ite_eq_right (by
          intro h; have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [tnb] at this; exact c0 this)]
        rw [wru64_eq _ _ hs (by omega), to]
        refine ⟨size_wr64 .., fun x hx => by rw [gb_wr64 _ _ _ _ (by omega) hs, ite_eq_right (by omega)], fun t h1 h2 => ?_⟩
        rw [show 8 * O + t = 8 * o + (t - 8 * (o - O)) by omega, bitAt_wr64 _ _ _ _ (by omega) hs (by omega), hbits _ (by omega)]
        rw [show 8 * (o - O) + (t - 8 * (o - O)) = t by omega]
    · have cj : ¬ j.toUSize ≥ 8 := by
        rw [show (8 : USize) = (8 : Nat).toUSize from rfl]; intro h
        have := (ofN_le (by omega) (by omega)).1 h; omega
      rw [ite_eq_right cj]
      have e1 : i.toUSize + j.toUSize = (i + j).toUSize := ofN_add (by omega)
      have e2 : j.toUSize + 1 = (j + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      have hv : (if (i + j).toUSize < e.toUSize then (rdu32 idx ((i + j).toUSize <<< 2)).toUInt64 else 0).toNat = idxAt idx e (i + j) := by
        unfold idxAt
        by_cases c2 : i + j < e
        · rw [ite_eq_left c2, ite_eq_left ((ofN_lt (by omega) (by omega)).2 c2), rdIdx _ (by omega), UInt32.toNat_toUInt64]
        · rw [ite_eq_right c2, ite_eq_right (fun h => c2 ((ofN_lt (by omega) (by omega)).1 h))]; rfl
      dsimp only
      rw [e1, e2]
      generalize (if (i + j).toUSize < e.toUSize then (rdu32 idx ((i + j).toUSize <<< 2)).toUInt64 else 0) = v at hv ⊢
      have hvl := hlt (i + j)
      rw [← hv] at hvl
      have hpw : v.toNat * 2 ^ nb < 2 ^ (nb + bw) := by
        rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hvl (Nat.two_pow_pos _)
      have hp64 : 2 ^ (nb + bw) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have hshl : (v <<< nb.toUInt64).toNat = v.toNat <<< nb := by
        rw [UInt64.toNat_shiftLeft, tnb, Nat.mod_eq_of_lt (a := nb) (by omega), Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have enb : nb.toUInt64 + bw.toUInt64 = (nb + bw).toUInt64 := by simp
      have hacc' : (acc ||| v <<< nb.toUInt64).toNat < 2 ^ (nb + bw) := by
        rw [UInt64.toNat_or, hshl]
        refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))) ?_
        rw [Nat.shiftLeft_eq]; exact hpw
      have hbits' : ∀ t < nb + bw, (acc ||| v <<< nb.toUInt64).toNat.testBit t =
          (idxAt idx e (i + (8 * (o - O) + t) / bw)).testBit ((8 * (o - O) + t) % bw) := by
        intro t ht
        rw [UInt64.toNat_or, Nat.testBit_or, hshl, Nat.testBit_shiftLeft]
        by_cases c2 : t < nb
        · rw [hbits t c2]; simp [show ¬ nb ≤ t by omega]
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ nb ≤ 2 ^ t)), hv]
          have q1 : 8 * (o - O) + t = (t - nb) + j * bw := by omega
          rw [q1, Nat.add_mul_div_right _ _ hb0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt (show t - nb < bw by omega),
            Nat.mod_eq_of_lt (show t - nb < bw by omega)]
          simp [show nb ≤ t by omega]
      rw [enb]
      generalize acc ||| v <<< nb.toUInt64 = acc' at hacc' hbits' ⊢
      have tnb' : (nb + bw).toUInt64.toNat = nb + bw := by simp; omega
      have hsm : (j + 1) * bw = j * bw + bw := Nat.succ_mul ..
      by_cases c3 : 32 ≤ nb + bw
      · rw [ite_eq_left (by show (32 : UInt64) ≤ _; rw [UInt64.le_iff_toNat_le, tnb']; exact c3)]
        have e4 : o.toUSize + 4 = (o + 4).toUSize := by rw [show (4 : USize) = (4 : Nat).toUSize from rfl, ofN_add (by omega)]
        have e5 : (nb + bw).toUInt64 - 32 = (nb + bw - 32).toUInt64 := by
          apply UInt64.toNat_inj.1
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, tnb']; exact c3), tnb']
          simp; omega
        have hj8 : (j + 1) * bw ≤ 8 * bw := Nat.mul_le_mul_right _ (by omega)
        rw [e4, e5, wru32_eq _ _ hs (by omega), to]
        have hsh : (acc' >>> 32).toNat = acc'.toNat >>> 32 := by rw [UInt64.toNat_shiftRight]; rfl
        obtain ⟨i1, i2, i3⟩ := ih (j + 1) (o + 4) (nb + bw - 32) (acc' >>> 32) (wr32 out o acc'.toUInt32) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by
            rw [hsh, Nat.shiftRight_eq_div_pow]
            exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 32 + (nb + bw - 32) = nb + bw by omega]; exact hacc')) (by
            intro t ht
            rw [hsh, Nat.testBit_shiftRight, hbits' _ (by omega), show 8 * (o - O) + (32 + t) = 8 * (o + 4 - O) + t by omega])
          (by rw [size_wr32]; omega) (by rw [size_wr32]; omega)
        refine ⟨by rw [i1, size_wr32], fun x hx => ?_, fun t h1 h2 => ?_⟩
        · rw [i2 x (by omega), gb_wr32 _ _ _ _ (by omega) hs, ite_eq_right (by omega)]
        · by_cases c4 : 8 * (o + 4 - O) ≤ t
          · exact i3 t c4 h2
          · rw [bitAt_eq (i2 _ (by omega)), show 8 * O + t = 8 * o + (t - 8 * (o - O)) by omega,
              bitAt_wr32 _ _ _ _ (by omega) hs (by omega), UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, hbits' _ (by omega),
              show 8 * (o - O) + (t - 8 * (o - O)) = t by omega]
            simp; omega
      · rw [ite_eq_right (by show ¬ (32 : UInt64) ≤ _; rw [UInt64.le_iff_toNat_le, tnb']; exact c3)]
        exact ih (j + 1) o (nb + bw) acc' out (by omega) (by omega) hO (by omega) (by omega) hacc' hbits' hz hs

/-- `pack8` grava os 8 números a partir de `i`, e não mexe no que vem antes. -/
theorem pack8_spec {idx out : ByteArray} {i e bw o : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hi : 4 * (i + 8) < USize.size)
    (he : 4 * e < USize.size) (hlt : ∀ k, idxAt idx e k < 2 ^ bw) (hz : o + bw + 8 ≤ out.size) (hs : out.size < USize.size) :
    let r := E.pack8 idx i.toUSize e.toUSize bw.toUInt64 out o.toUSize
    r.size = out.size ∧ (∀ x < o, gb r x = gb out x) ∧ PackedAt r bw o (fun j => idxAt idx e (i + j)) 8 := by
  obtain ⟨h1, h2, h3⟩ := pack8_go (O := o) (out := out) hbw hb0 hi he hlt 9 0 o 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (fun t ht => by omega) hz hs
  refine ⟨h1, h2, fun j hj t ht => ?_⟩
  have hjb : j * bw + bw ≤ 8 * bw := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  rw [Nat.add_assoc]
  refine (h3 (j * bw + t) (by omega) (by omega)).trans ?_
  rw [Nat.add_comm (j * bw) t, Nat.add_mul_div_right _ _ hb0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_add]

/-! ## Repetições e varint -/

theorem runLen_spec {idx : ByteArray} {i e : Nat} (he : 4 * e + 8 < USize.size) (v : UInt32) : ∀ (f k : Nat), 0 < k → i + k ≤ e →
    (∀ j < k, rd32 idx (4 * (i + j)) = v) →
    ∃ r, E.runLen idx i.toUSize e.toUSize v k.toUSize f = r.toUSize ∧ 0 < r ∧ i + r ≤ e ∧ ∀ j < r, rd32 idx (4 * (i + j)) = v := by
  intro f
  induction f with
  | zero => intro k h0 h1 h2; exact ⟨k, rfl, h0, h1, h2⟩
  | succ f ih =>
    intro k h0 h1 h2
    unfold E.runLen
    rw [ofN_add (by omega), rdIdx _ (by omega)]
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨h3, h4⟩ := h
      have h3 := (ofN_lt (by omega) (by omega)).1 h3
      rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      refine ih (k + 1) (by omega) (by omega) fun j hj => ?_
      by_cases c : j < k
      · exact h2 j c
      · rw [show j = k by omega]; exact h4
    · exact ⟨k, rfl, h0, h1, h2⟩

theorem or128 : ∀ x : UInt8, x ||| 128 = (x.toNat % 128 + 128).toUInt8 := by
  have : ∀ x : BitVec 8, UInt8.ofBitVec x ||| 128 = (x.toNat % 128 + 128).toUInt8 := by decide +kernel
  exact fun x => this x.toBitVec

theorem putVarint_spec : ∀ (f o v : Nat) (out : ByteArray), v < 2 ^ 64 → o + f ≤ out.size → out.size < USize.size →
    let r := E.putVarint out o.toUSize v.toUInt64 f
    r.size = out.size ∧ Holds r o (venc f v) ∧ ∀ x, x < o ∨ o + (venc f v).length ≤ x → gb r x = gb out x := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro o v out _ _ _; exact ⟨rfl, fun i h => absurd h (by simp [venc]), fun _ _ => rfl⟩
  | succ f ih =>
    intro o v out hv hz hs
    dsimp only
    have tv : v.toUInt64.toNat = v := by simp; omega
    have to := toUSize_toNat (n := o) (by omega)
    unfold E.putVarint venc
    by_cases c : v < 128
    · rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, tv]; exact c), ite_eq_left c, wru8_eq _ _ hs, to]
      refine ⟨size_wr8 .., fun i h => ?_, fun x hx => ?_⟩
      · obtain rfl : i = 0 := by simpa using h
        rw [gb_wr8 _ _ _ _ (by omega)]; simp
      · simp only [List.length_singleton] at hx
        rw [gb_wr8 _ _ _ _ (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, tv]; exact c), ite_eq_right c]
      have e1 : o.toUSize + 1 = (o + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      have e2 : v.toUInt64 >>> 7 = (v / 128).toUInt64 := by
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_shiftRight, tv]; simp [Nat.shiftRight_eq_div_pow]; omega
      have e3 : v.toUInt64.toUInt8 ||| 128 = (v % 128 + 128).toUInt8 := by
        rw [or128, UInt64.toNat_toUInt8, tv]; congr 2; omega
      rw [e1, e2, e3, wru8_eq _ _ hs, to]
      obtain ⟨i1, i2, i3⟩ := ih (o + 1) (v / 128) (wr8 out o (v % 128 + 128).toUInt8) (by omega) (by rw [size_wr8]; omega) (by rw [size_wr8]; omega)
      refine ⟨by rw [i1, size_wr8], fun i h => ?_, fun x hx => ?_⟩
      · cases i with
        | zero => rw [i3 _ (Or.inl (by omega)), gb_wr8 _ _ _ _ (by omega)]; simp
        | succ i => simp only [List.length_cons] at h; rw [show o + (i + 1) = o + 1 + i by omega, i2 i (by omega)]; simp
      · simp only [List.length_cons] at hx
        rw [i3 _ (by omega), gb_wr8 _ _ _ _ (by omega), ite_eq_right (by omega)]

theorem varintLen_eq {v : Nat} (h : v < 2 ^ 35) : E.varintLen v.toUInt64 = (venc 10 v).length.toUSize ∧ (venc 10 v).length ≤ 5 := by
  have tv : v.toUInt64.toNat = v := by simp; omega
  have c : ∀ (k : UInt64) n, k.toNat = n → (v.toUInt64 < k ↔ v < n) := fun k n hk => by rw [UInt64.lt_iff_toNat_lt, tv, hk]
  unfold E.varintLen
  simp only [c 0x80 0x80 rfl, c 0x4000 0x4000 rfl, c 0x200000 0x200000 rfl, c 0x10000000 0x10000000 rfl]
  by_cases h1 : v < 0x80
  · simp [venc, h1]
  by_cases h2 : v < 0x4000
  · simp [venc, h1, h2, show v / 128 < 128 by omega]; rfl
  by_cases h3 : v < 0x200000
  · simp [venc, h1, h2, h3, show ¬ v / 128 < 128 by omega, show v / 128 / 128 < 128 by omega]; rfl
  by_cases h4 : v < 0x10000000
  · simp [venc, h1, h2, h3, h4, show ¬ v / 128 < 128 by omega, show ¬ v / 128 / 128 < 128 by omega, show v / 128 / 128 / 128 < 128 by omega]; rfl
  · simp [venc, h1, h2, h3, h4, show ¬ v / 128 < 128 by omega, show ¬ v / 128 / 128 < 128 by omega,
      show ¬ v / 128 / 128 / 128 < 128 by omega, show v / 128 / 128 / 128 / 128 < 128 by omega]; rfl

/-! ## O laço do escritor -/

/-- `g` grupos bit-packed em `o`, com os `m` primeiros números de `X`, e o resto em trechos: o que falta de um trecho aberto. -/
def Tail (b : ByteArray) (bw : Nat) (X : Nat → Nat) (m o e g : Nat) : Prop :=
  PackedAt b bw o X (min (g * 8) m) ∧ Runs b bw (fun j => X (g * 8 + j)) (m - g * 8) (o + g * bw) e

theorem runs_congr {b : ByteArray} {bw : Nat} {X Y : Nat → Nat} {m m' p p' e : Nat} (h : Runs b bw X m p e) (hX : ∀ j, X j = Y j)
    (hm : m = m') (hp : p = p') : Runs b bw Y m' p' e := by
  obtain rfl : X = Y := funext hX
  subst hm; subst hp; exact h

theorem venc_small {v : Nat} (h : v < 128) : venc 10 v = [v.toUInt8] := by simp [venc, h]

theorem hdr_byte : ∀ n : Fin 64, (n.val.toUInt8 <<< 1 ||| 1) = (2 * n.val + 1).toUInt8 := by decide +kernel

/-- Os trechos são os mesmos em qualquer lugar do arquivo em que os mesmos bytes estiverem. -/
theorem Runs.shift {b b' : ByteArray} {bw d : Nat} {X : Nat → Nat} {m p e : Nat} (h : Runs b bw X m p e) :
    (∀ x, p ≤ x → x < e → gb b' (x + d) = gb b x) → Runs b' bw X m (p + d) (e + d) := by
  induction h with
  | nil => intro _; exact .nil
  | @rle X m p e q c h0 hc hh hq hv hc' rest ih =>
    intro hg
    have hle := rest.le
    refine .rle (q := q + d) c h0 hc (fun i hi => ?_) (by omega) ?_ hc' ?_
    · rw [show p + d + i = p + i + d by omega, hg _ (by omega) (by omega)]; exact hh i hi
    · rw [← hv]
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases c2 : t < 8 * ((bw + 7) / 8)
      · by_cases c3 : t < 32
        · rw [rd32_testBit _ _ _ c3, rd32_testBit _ _ _ c3]
          congr 1
          refine bitAt_congr ?_ (by omega)
          rw [show (8 * (q + d) + t) / 8 = (8 * q + t) / 8 + d by omega]; exact hg _ (by omega) (by omega)
        · have h32 : ∀ x : UInt32, x.toNat.testBit t = false := fun x =>
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [h32, h32]
      · simp [c2]
    · have := ih fun x h1 h2 => hg x (by omega) h2
      rwa [show q + (bw + 7) / 8 + d = q + d + (bw + 7) / 8 by omega] at this
  | @pack X m p e q g h0 hm hg2 hh hq hb rest ih =>
    intro hg
    have hle := rest.le
    refine .pack (q := q + d) g h0 hm hg2 (fun i hi => ?_) (by omega) (fun j hj t ht => ?_) ?_
    · rw [show p + d + i = p + i + d by omega, hg _ (by omega) (by omega)]; exact hh i hi
    · rw [← hb j hj t ht]
      have hjb : j * bw + bw ≤ 8 * (g * bw) := by
        rw [← Nat.succ_mul, ← Nat.mul_assoc, Nat.mul_comm 8 g]; exact Nat.mul_le_mul_right _ (by omega)
      refine bitAt_congr ?_ (by omega)
      rw [show (8 * (q + d) + j * bw + t) / 8 = (8 * q + j * bw + t) / 8 + d by omega]; exact hg _ (by omega) (by omega)
    · have := ih fun x h1 h2 => hg x (by omega) h2
      rwa [show q + g * bw + d = q + d + g * bw by omega] at this

theorem Runs.congr {b : ByteArray} {bw : Nat} {X Y : Nat → Nat} {m p e : Nat} (h : Runs b bw X m p e) (hX : ∀ j < m, X j = Y j) :
    Runs b bw Y m p e := by
  induction h generalizing Y with
  | nil => exact .nil
  | @rle X m p e q c h0 hc hh hq hv hc' rest ih =>
    exact .rle c h0 hc hh hq (by rw [hv]; exact hX 0 (by omega)) (fun j hj => by rw [← hX j (by omega), ← hX 0 (by omega)]; exact hc' j hj)
      (ih fun j hj => hX _ (by omega))
  | @pack X m p e q g h0 hm hg hh hq hb rest ih =>
    exact .pack g h0 hm hg hh hq (fun j hj t ht => by rw [hb j hj t ht, hX j (by omega)]) (ih fun j hj => hX _ (by omega))

/-- O valor gravado por um trecho RLE é lido de volta. -/
theorem rle_value {r a : ByteArray} {q bw : Nat} {v : UInt32} (hbw : bw ≤ 32) (hv : v.toNat < 2 ^ bw) (hq : q + 4 ≤ a.size)
    (hs : a.size < USize.size) (hr : ∀ x < q + (bw + 7) / 8, gb r x = gb (wr32 a q v) x) :
    (rd32 r q).toNat % 2 ^ (8 * ((bw + 7) / 8)) = v.toNat := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow]
  by_cases c : t < 8 * ((bw + 7) / 8)
  · rw [rd32_testBit _ _ _ (by omega), bitAt_eq (hr _ (by omega)), bitAt_wr32 _ _ _ _ hq hs (by omega)]; simp [c]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ bw ≤ 2 ^ t))]; simp [c]

/-- Fora do caso em que se acrescenta um grupo, um trecho aberto é fechado e o laço segue como se não houvesse nenhum. -/
theorem go_close {idx out : ByteArray} {e bw : Nat} {o i hp : USize} {ng : UInt8} (f : Nat) (h0 : ng ≠ 0)
    (hc : ng = 63 ∨ i ≥ e.toUSize ∨ E.runLen idx i e.toUSize (rdu32 idx (i <<< 2)) 1 (e - i.toNat) ≥ 8) :
    E.hybrid.go idx e bw out o i hp ng (f + 1) = E.hybrid.go idx e bw (wru8 out hp (ng <<< 1 ||| 1)) o i hp 0 (f + 1) := by
  have b0 : (ng == 0) = false := by simpa using h0
  unfold E.hybrid.go
  by_cases c1 : i ≥ e.toUSize
  · simp [c1, b0]
  · by_cases c2 : ng = 63
    · subst c2; simp [c1]
    · have b2 : (ng == 63) = false := by simpa using c2
      have c3 := hc.resolve_left c2 |>.resolve_left c1
      simp [c1, b0, b2, c3]

theorem hybrid_go {idx : ByteArray} {e bw : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (he : 4 * e + 64 < USize.size) (he2 : e < 2 ^ 32)
    (hlt : ∀ k, idxAt idx e k < 2 ^ bw) : ∀ (f i o hp ng : Nat) (out : ByteArray), i < e + 8 → 0 < f ∧ e + 1 ≤ i + f → ng ≤ 63 → (0 < ng → hp < o) →
    hp < USize.size → out.size < USize.size → o + (e - i + 7) / 8 * (bw + 10) + 16 ≤ out.size →
    ∃ r E' g, E.hybrid.go idx e bw out o.toUSize i.toUSize hp.toUSize ng.toUInt8 f = (r, E'.toUSize) ∧ r.size = out.size ∧ E' ≤ out.size ∧
      (∀ x < o, (ng = 0 ∨ x ≠ hp) → gb r x = gb out x) ∧
      (ng = 0 → g = 0) ∧ ng + g ≤ 63 ∧ (0 < ng → gb r hp = (2 * (ng + g) + 1).toUInt8) ∧
      Tail r bw (fun j => idxAt idx e (i + j)) (e - i) o E' g := by
  have hU := usize_big
  have h128 : 2 ^ 62 < 128 ^ 10 := by decide
  intro f
  induction f with
  | zero => intro i o hp ng out h1 h2; omega
  | succ f ih =>
    intro i o hp ng out hi hf hng hho hhp hs hz
    -- o laço sem trecho aberto
    have open0 : ∀ (hp : Nat) (out : ByteArray), hp < USize.size → out.size < USize.size → o + (e - i + 7) / 8 * (bw + 10) + 16 ≤ out.size →
        ∃ r E', E.hybrid.go idx e bw out o.toUSize i.toUSize hp.toUSize 0 (f + 1) = (r, E'.toUSize) ∧ r.size = out.size ∧ E' ≤ out.size ∧
          (∀ x < o, gb r x = gb out x) ∧ Runs r bw (fun j => idxAt idx e (i + j)) (e - i) o E' := by
      intro hp out hhp hs hz
      have to := toUSize_toNat (n := o) (by omega)
      have ti := toUSize_toNat (n := i) (by omega)
      unfold E.hybrid.go
      by_cases c : e ≤ i
      · have c' : i.toUSize ≥ e.toUSize := (ofN_le (by omega) (by omega)).2 c
        simp only [c', decide_true, Bool.true_or, ↓reduceIte, beq_self_eq_true]
        exact ⟨out, o, rfl, rfl, by omega, fun _ _ => rfl, by rw [show e - i = 0 by omega]; exact .nil⟩
      · have c' : ¬ i.toUSize ≥ e.toUSize := fun h => c ((ofN_le (by omega) (by omega)).1 h)
        have h63 : ((0 : UInt8) == 63) = false := rfl
        simp only [c', decide_false, Bool.false_or, h63, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [rdIdx _ (by omega), ti]
        obtain ⟨r, r1, r2, r3, r4⟩ := runLen_spec (idx := idx) (i := i) (e := e) (by omega) (rd32 idx (4 * i)) (e - i) 1 (by omega) (by omega)
          (fun j hj => by rw [show i + j = i by omega])
        have r1' : E.runLen idx i.toUSize e.toUSize (rd32 idx (4 * i)) 1 (e - i) = r.toUSize := r1
        rw [r1']
        have hsm : (e - i + 7) / 8 * (bw + 10) = ((e - i + 7) / 8 - 1) * (bw + 10) + (bw + 10) := by
          rw [← Nat.succ_mul]; congr 1; omega
        have hX0 : idxAt idx e i = (rd32 idx (4 * i)).toNat := ite_eq_left (by omega)
        have h8 : (8 : USize) = (8 : Nat).toUSize := rfl
        by_cases c8 : 8 ≤ r
        · rw [ite_eq_left (by rw [h8]; exact (ofN_le (by omega) (by omega)).2 c8)]
          have eh : (r.toUSize <<< 1).toUInt64 = (2 * r).toUInt64 := by
            apply UInt64.toNat_inj.1
            have := shl_toNat r.toUSize 1 2 (by omega) rfl (by rw [toUSize_toNat (by omega)]; omega)
            have e1 : (r.toUSize <<< (1 : USize)).toNat = r.toUSize.toNat * 2 := this
            rw [USize.toNat_toUInt64, e1, toUSize_toNat (by omega)]; simp; omega
          rw [eh]
          obtain ⟨l1, l2⟩ := varintLen_eq (v := 2 * r) (by omega)
          obtain ⟨p1, p2, p3⟩ := putVarint_spec 10 o (2 * r) out (by omega) (by omega) hs
          rw [l1, ofN_add (by omega)]
          generalize E.putVarint out o.toUSize (2 * r).toUInt64 10 = o1 at p1 p2 p3 ⊢
          generalize hl : (venc 10 (2 * r)).length = l at *
          have e2 : (o + l).toUSize + E.hybrid.vb bw = (o + l + (bw + 7) / 8).toUSize := ofN_add (by omega)
          have tol := toUSize_toNat (n := o + l) (by omega)
          rw [e2, ofN_add (by omega), wru32_eq _ _ (by omega) (by omega), tol]
          have hq : (e - (i + r) + 7) / 8 * (bw + 10) ≤ ((e - i + 7) / 8 - 1) * (bw + 10) := Nat.mul_le_mul_right _ (by omega)
          obtain ⟨rr, E', g, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih (i + r) (o + l + (bw + 7) / 8) 0 0 (wr32 o1 (o + l) (rd32 idx (4 * i)))
            (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [size_wr32]; omega) (by rw [size_wr32]; omega)
          obtain rfl := g5 rfl
          have g1' : E.hybrid.go idx e bw (wr32 o1 (o + l) (rd32 idx (4 * i))) (o + l + (bw + 7) / 8).toUSize (i + r).toUSize 0 0 f =
            (rr, E'.toUSize) := g1
          have keep : ∀ x < o + l, gb rr x = gb o1 x := fun x hx => by
            rw [g4 x (by omega) (Or.inl rfl), gb_wr32 _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
          refine ⟨rr, E', g1', by rw [g2, size_wr32, p1], by rw [size_wr32] at g3; omega, fun x hx => by rw [keep x (by omega), p3 x (Or.inl hx)], ?_⟩
          refine .rle r r2 (by omega) (fun k hk => by rw [keep _ (by omega)]; exact p2 k hk) (by rw [hl]) ?_ (fun j hj => ?_)
            (runs_congr g8.2 (fun j => ?_) (by omega) (by omega))
          · show _ = idxAt idx e i
            rw [hX0]
            exact rle_value hbw (by rw [← hX0]; exact hlt i) (by omega) (by omega) (fun x hx => g4 x hx (Or.inl rfl))
          · show idxAt idx e (i + j) = idxAt idx e i
            rw [hX0]; unfold idxAt; rw [ite_eq_left (by omega), r4 j hj]
          · dsimp only; congr 1; omega
        · rw [ite_eq_right (by rw [h8]; intro h; exact c8 ((ofN_le (by omega) (by omega)).1 h))]
          have e1 : o.toUSize + 1 = (o + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
          rw [e1, ofN_add (by omega), h8, ofN_add (by omega)]
          obtain ⟨p1, p2, p3⟩ := pack8_spec (idx := idx) (out := out) (i := i) (e := e) (o := o + 1) hbw hb0 (by omega) (by omega) hlt (by omega) hs
          generalize E.pack8 idx i.toUSize e.toUSize bw.toUInt64 out (o + 1).toUSize = o1 at p1 p2 p3 ⊢
          have hq : (e - (i + 8) + 7) / 8 * (bw + 10) ≤ ((e - i + 7) / 8 - 1) * (bw + 10) := Nat.mul_le_mul_right _ (by omega)
          obtain ⟨rr, E', g, g1, g2, g3, g4, g5, g6, g7, g8⟩ := ih (i + 8) (o + 1 + bw) o 1 o1
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have g1' : E.hybrid.go idx e bw o1 (o + 1 + bw).toUSize (i + 8).toUSize o.toUSize (0 + 1) f = (rr, E'.toUSize) := g1
          obtain ⟨t1, t2⟩ := g8
          have hv := venc_small (v := 2 * (g + 1) + 1) (by omega)
          have hmul : (g + 1) * bw = g * bw + bw := Nat.succ_mul ..
          refine ⟨rr, E', g1', by omega, by omega, fun x hx => by rw [g4 x (by omega) (Or.inr (by omega)), p2 x (by omega)], ?_⟩
          refine .pack (g + 1) (by omega) (by omega) (by omega) ?_ (by rw [hv]) (fun j hj t ht => ?_)
            (runs_congr t2 (fun j => ?_) (by omega) (by simp only [List.length_singleton]; omega))
          · rw [hv]; intro k hk
            obtain rfl : k = 0 := by simpa using hk
            rw [Nat.add_zero, g7 (by omega), Nat.add_comm 1 g]; simp
          · simp only [List.length_singleton]
            by_cases cj : j < 8
            · have hjb : j * bw + bw ≤ 8 * bw := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ cj
              rw [bitAt_eq (g4 _ (by omega) (Or.inr (by omega)))]; exact p3 j cj t ht
            · have := t1 (j - 8) (by omega) t ht
              dsimp only at this ⊢
              rw [show i + 8 + (j - 8) = i + j by omega] at this
              rw [← this]; congr 1
              have : j * bw = (j - 8) * bw + 8 * bw := by rw [← Nat.add_mul]; congr 1; omega
              omega
          · dsimp only; congr 1; omega
    have to := toUSize_toNat (n := o) (by omega)
    have ti := toUSize_toNat (n := i) (by omega)
    by_cases n0 : ng = 0
    · subst n0
      obtain ⟨r, E', a1, a2, a3, a4, a5⟩ := open0 hp out hhp hs hz
      refine ⟨r, E', 0, a1, a2, a3, fun x hx _ => a4 x hx, fun _ => rfl, by omega, fun h => absurd h (by omega), ?_, ?_⟩
      · intro j hj; omega
      · exact runs_congr a5 (fun j => by rw [Nat.zero_mul, Nat.zero_add]) (by omega) (by omega)
    · have hng0 : ng.toUInt8 ≠ 0 := by intro h; have := congrArg UInt8.toNat h; simp at this; omega
      by_cases hc : ng.toUInt8 = 63 ∨ i.toUSize ≥ e.toUSize ∨
        E.runLen idx i.toUSize e.toUSize (rdu32 idx (i.toUSize <<< 2)) 1 (e - i.toUSize.toNat) ≥ 8
      · -- fecha o trecho
        rw [go_close f hng0 hc, wru8_eq _ _ hs, toUSize_toNat hhp]
        have hb := hdr_byte ⟨ng, by omega⟩
        dsimp only at hb
        rw [hb]
        have hho := hho (by omega)
        obtain ⟨r, E', a1, a2, a3, a4, a5⟩ := open0 hp (wr8 out hp (2 * ng + 1).toUInt8) hhp (by rw [size_wr8]; exact hs) (by rw [size_wr8]; exact hz)
        rw [size_wr8] at a2 a3
        refine ⟨r, E', 0, a1, a2, a3, fun x hx h => ?_, fun _ => rfl, by omega, fun _ => ?_, ?_, ?_⟩
        · rw [a4 x hx, gb_wr8 _ _ _ _ (by omega), ite_eq_right (by omega)]
        · rw [a4 hp hho, gb_wr8 _ _ _ _ (by omega), ite_eq_left rfl]; rfl
        · intro j hj; omega
        · exact runs_congr a5 (fun j => by rw [Nat.zero_mul, Nat.zero_add]) (by omega) (by omega)
      · -- acrescenta um grupo
        simp only [not_or] at hc
        obtain ⟨c1, c2, c3⟩ := hc
        have hie : i < e := by
          by_cases h : i < e
          · exact h
          · exact absurd ((ofN_le (by omega) (by omega)).2 (by omega)) c2
        have b0 : (ng.toUInt8 == 0) = false := by simpa using hng0
        have b63 : (ng.toUInt8 == 63) = false := by simpa using c1
        have n63 : ng ≠ 63 := fun h => c1 (by rw [h]; rfl)
        unfold E.hybrid.go
        simp only [c2, decide_false, Bool.false_or, b0, b63, c3, Bool.false_eq_true, ↓reduceIte]
        have h8 : (8 : USize) = (8 : Nat).toUSize := rfl
        have e3 : ng.toUInt8 + 1 = (ng + 1).toUInt8 := by simp
        have hsm : (e - i + 7) / 8 * (bw + 10) = ((e - i + 7) / 8 - 1) * (bw + 10) + (bw + 10) := by
          rw [← Nat.succ_mul]; congr 1; omega
        rw [ofN_add (by omega), h8, ofN_add (by omega), e3]
        obtain ⟨p1, p2, p3⟩ := pack8_spec (idx := idx) (out := out) (i := i) (e := e) (o := o) hbw hb0 (by omega) (by omega) hlt (by omega) hs
        generalize E.pack8 idx i.toUSize e.toUSize bw.toUInt64 out o.toUSize = o1 at p1 p2 p3 ⊢
        have hq : (e - (i + 8) + 7) / 8 * (bw + 10) ≤ ((e - i + 7) / 8 - 1) * (bw + 10) := Nat.mul_le_mul_right _ (by omega)
        have hho := hho (by omega)
        obtain ⟨rr, E', g, g1, g2, g3, g4, g5, g6, g7, t1, t2⟩ := ih (i + 8) (o + bw) hp (ng + 1) o1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hmul : (g + 1) * bw = g * bw + bw := Nat.succ_mul ..
        refine ⟨rr, E', g + 1, g1, by omega, by omega, fun x hx h => by rw [g4 x (by omega) (by omega), p2 x hx], fun h => absurd h n0, by omega,
          fun _ => by rw [g7 (by omega)]; congr 2; omega, fun j hj t ht => ?_, runs_congr t2 (fun j => ?_) (by omega) (by omega)⟩
        · by_cases cj : j < 8
          · have hjb : j * bw + bw ≤ 8 * bw := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ cj
            rw [bitAt_eq (g4 _ (by omega) (Or.inr (by omega)))]; exact p3 j cj t ht
          · have := t1 (j - 8) (by omega) t ht
            dsimp only at this ⊢
            rw [show i + 8 + (j - 8) = i + j by omega] at this
            rw [← this]; congr 1
            have : j * bw = (j - 8) * bw + 8 * bw := by rw [← Nat.add_mul]; congr 1; omega
            omega
        · dsimp only; congr 1; omega

/-- **O que o escritor grava são trechos:** `hybrid` codifica os índices das posições `[s, e)`. -/
theorem hybrid_spec {idx : ByteArray} {s e bw : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hse : s ≤ e) (he : 4 * e + 64 < USize.size)
    (he2 : e < 2 ^ 32) (hlt : ∀ k < e, (rd32 idx (4 * k)).toNat < 2 ^ bw) (hcap : ((e - s) / 8 + 2) * (bw + 10) + 16 < USize.size) :
    (E.hybrid idx s e bw).size ≤ ((e - s) / 8 + 2) * (bw + 10) + 16 ∧
      Runs (E.hybrid idx s e bw) bw (fun j => (rd32 idx (4 * (s + j))).toNat) (e - s) 0 (E.hybrid idx s e bw).size := by
  have hlt' : ∀ k, idxAt idx e k < 2 ^ bw := by
    intro k; unfold idxAt; split
    · exact hlt k (by assumption)
    · exact Nat.two_pow_pos _
  have hz : (ByteArray.replicate (((e - s) / 8 + 2) * (bw + 10) + 16) 0).size = ((e - s) / 8 + 2) * (bw + 10) + 16 := Buf.size_replicate _ _
  have hq : (e - s + 7) / 8 * (bw + 10) ≤ ((e - s) / 8 + 2) * (bw + 10) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r, E', g, g1, g2, g3, g4, g5, g6, g7, t1, t2⟩ := hybrid_go hbw hb0 he he2 hlt' (e - s + 1) s 0 0 0
    (ByteArray.replicate (((e - s) / 8 + 2) * (bw + 10) + 16) 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hz]; exact hcap)
    (by rw [hz]; omega)
  obtain rfl := g5 rfl
  have g1' : E.hybrid.go idx e bw (ByteArray.replicate (((e - s) / 8 + 2) * (bw + 10) + 16) 0) 0 s.toUSize 0 0 (e - s + 1) = (r, E'.toUSize) := g1
  have hh : E.hybrid idx s e bw = r.extract 0 E' := by
    unfold E.hybrid
    simp only [g1']
    rw [toUSize_toNat (by omega)]
  have hsz : (E.hybrid idx s e bw).size = E' := by rw [hh]; simp; omega
  rw [hsz]
  refine ⟨by rw [hz] at g3; exact g3, ?_⟩
  have h1 : Runs r bw (fun j => idxAt idx e (s + j)) (e - s) 0 E' :=
    runs_congr t2 (fun j => by rw [Nat.zero_mul, Nat.zero_add]) (by omega) (by omega)
  have h2 := h1.shift (b' := E.hybrid idx s e bw) (d := 0) (fun x _ h => by rw [hh, Nat.add_zero, gb_extract h])
  rw [Nat.zero_add] at h2
  refine h2.congr fun j hj => ?_
  unfold idxAt; rw [ite_eq_left (by omega)]

theorem size_hybrid {idx : ByteArray} {s e bw : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hse : s ≤ e) (he : 4 * e + 64 < USize.size)
    (he2 : e < 2 ^ 32) (hlt : ∀ k < e, (rd32 idx (4 * k)).toNat < 2 ^ bw) (hcap : ((e - s) / 8 + 2) * (bw + 10) + 16 < USize.size) :
    (E.hybrid idx s e bw).size ≤ ((e - s) / 8 + 2) * (bw + 10) + 16 := (hybrid_spec hbw hb0 hse he he2 hlt hcap).1

theorem hybrid_runs {idx : ByteArray} {s e bw : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hse : s ≤ e) (he : 4 * e + 64 < USize.size)
    (he2 : e < 2 ^ 32) (hlt : ∀ k < e, (rd32 idx (4 * k)).toNat < 2 ^ bw) (hcap : ((e - s) / 8 + 2) * (bw + 10) + 16 < USize.size) :
    Runs (E.hybrid idx s e bw) bw (fun j => (rd32 idx (4 * (s + j))).toNat) (e - s) 0 (E.hybrid idx s e bw).size :=
  (hybrid_spec hbw hb0 hse he he2 hlt hcap).2

theorem byt_rd32 (a : ByteArray) (p i : Nat) (hi : i < 4) : byt (rd32 a p).toNat.toUInt64 i = gb a (p + i) := by
  rw [← rd32_byte a p i hi]
  have := byt32 (rd32 a p).toUInt64 i hi
  rw [UInt32.toUInt32_toUInt64] at this
  rw [this]; congr 1
  apply UInt64.toNat_inj.1
  have := (rd32 a p).toNat_lt
  simp

/-- **Ida e volta dos índices:** ler o que `hybrid` gravou devolve os índices, byte a byte. -/
theorem indices_hybrid {idx : ByteArray} {s e bw : Nat} (hbw : bw ≤ 32) (hb0 : 0 < bw) (hse : s ≤ e) (he : 4 * e + 64 < USize.size)
    (he2 : e < 2 ^ 32) (hlt : ∀ k < e, (rd32 idx (4 * k)).toNat < 2 ^ bw) (hcap : ((e - s) / 8 + 2) * (bw + 10) + 16 < USize.size) :
    ∃ r, indices (E.hybrid idx s e bw) 0 (E.hybrid idx s e bw).size bw (e - s) = .ok r ∧ r.size = 4 * (e - s) ∧
      ∀ j < e - s, ∀ i < 4, gb r (4 * j + i) = gb idx (4 * (s + j) + i) := by
  have hR := hybrid_runs hbw hb0 hse he he2 hlt hcap
  have hz := size_hybrid (idx := idx) (s := s) (e := e) (bw := bw) hbw hb0 hse he he2 hlt hcap
  have hm : ((e - s) / 8 + 2) * (bw + 10) ≤ (2 ^ 29 + 2) * 42 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨r, r1, r2, r3⟩ := indices_runs hbw (Nat.le_refl _) (by omega) (by omega) hR (fun j hj => hlt _ (by omega)) (by omega) (by omega)
  exact ⟨r, r1, r2, fun j hj i hi => by rw [r3 j hj i hi, byt_rd32 _ _ _ hi]⟩

end Tabulean.Parquet
