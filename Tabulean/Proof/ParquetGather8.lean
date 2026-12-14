import Tabulean.Proof.ParquetBits

/-! # Índices bit-packed, 8 por vez

`bpRun_eq`: o laço que trata 8 índices por volta (`bp8`) e o resto dele dão sempre o mesmo que `bpGather`, um por vez. O
leitor usa `bpRun`; as provas continuam falando de `bpGather`. -/

namespace Tabulean.Parquet
open Tabulean.IO
open IO.K

theorem ulebF_eq (b : ByteArray) (p : Nat) : ulebF b p = uleb b p := by
  unfold ulebF
  dsimp only
  split
  · rename_i h
    have key : ∀ x : UInt8, x < 128 → (x &&& 0x80 == 0) = true ∧ (x &&& 0x7f) = x := by
      intro x; revert x
      have : ∀ n : Fin 256, n.val.toUInt8 < 128 → (n.val.toUInt8 &&& 0x80 == 0) = true ∧ (n.val.toUInt8 &&& 0x7f) = n.val.toUInt8 := by decide +kernel
      intro x hx
      have e : x.toNat.toUInt8 = x := by simp
      have := this ⟨x.toNat, x.toNat_lt⟩
      simp only [e] at this
      exact this hx
    obtain ⟨k1, k2⟩ := key _ h
    unfold uleb uleb.go
    simp [k1, k2]
  · rfl

/-! ## Oito escritas -/

theorem usize_uset (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.size) : (a.usetUInt64LE i v h).usize = a.usize := by
  unfold ByteArray.usize; rw [W64.size_uset]

theorem wru64_uset {a : ByteArray} {o : USize} (h : o + 64 ≤ a.usize ∧ o ≤ o + 64) (k : USize) (hk : k.toNat ≤ 56) (v : UInt64) :
    wru64 a (o + k) v = a.usetUInt64LE (o + k) v (fits8 h k hk) := by
  have f := fits8 h k hk
  have hu := usize_le_size a
  have hb := usize_big
  have e64 : (64 : USize).toNat = 64 := toUSize_toNat (n := 64) (by omega)
  have e8 : (8 : USize).toNat = 8 := toUSize_toNat (n := 8) (by omega)
  have h1 := USize.le_iff_toNat_le.1 h.1
  have h2 := USize.le_iff_toNat_le.1 h.2
  have hs : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, e64, ← hs] at h1 h2
  have ho := o.toNat_lt_size
  have g : o.toNat + 64 < USize.size := by
    by_cases c : o.toNat + 64 < USize.size
    · exact c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  rw [Nat.mod_eq_of_lt g] at h1 h2
  have ek : (o + k).toNat = o.toNat + k.toNat := by rw [USize.toNat_add, ← hs, Nat.mod_eq_of_lt (by omega)]
  have ek8 : (o + k + 8).toNat = o.toNat + k.toNat + 8 := by rw [USize.toNat_add, ek, e8, ← hs, Nat.mod_eq_of_lt (by omega)]
  unfold wru64
  rw [dite_eq_left ⟨by rw [USize.le_iff_toNat_le, ek8]; omega, by rw [USize.le_iff_toNat_le, ek8, ek]; omega⟩]

theorem wr8x64_eq (a : ByteArray) (o : USize) (v0 v1 v2 v3 v4 v5 v6 v7 : UInt64) : wr8x64 a o v0 v1 v2 v3 v4 v5 v6 v7 =
    wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 a (o + 0) v0) (o + 8) v1) (o + 16) v2) (o + 24) v3) (o + 32) v4) (o + 40) v5) (o + 48) v6)
      (o + 56) v7 := by
  unfold wr8x64
  split
  · rename_i h
    dsimp only
    rw [wru64_uset h 0 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 8 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 16 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 24 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 32 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 40 (lit8 _ (by decide)),
      wru64_uset (by simp only [usize_uset]; exact h) 48 (lit8 _ (by decide)), wru64_uset (by simp only [usize_uset]; exact h) 56 (lit8 _ (by decide))]
  · rfl

/-! ## Oito índices -/

/-- O campo que `bpGather` lê no bit `B`. -/
def fldAt (b : ByteArray) (mask B : UInt64) : UInt64 := (rdu64 b (B >>> 3).toUSize >>> (B &&& 7)) &&& mask

theorem bpGather_succ (b : ByteArray) (bw mask : UInt64) (d : ByteArray) (dn : UInt64) (w : USize) (out : ByteArray) (B : UInt64) (o : USize) (f : Nat) :
    bpGather b bw mask d dn w out B o (f + 1) = if fldAt b mask B < dn then
      bpGather b bw mask d dn w (putVal out w o (dictVal d w (fldAt b mask B).toUSize)) (B + bw) (o + w) f
      else .error "índice de dicionário fora do intervalo" := rfl

theorem bit_succ (N : Nat) (bw : UInt64) : N.toUInt64 + bw = (N + bw.toNat).toUInt64 := by
  apply UInt64.toNat_inj.1
  simp [UInt64.toNat_add]

theorem mask_bit {bw : UInt64} (h : bw.toNat ≤ 16) (t : Nat) : (((1 : UInt64) <<< bw) - 1).toNat.testBit t = decide (t < bw.toNat) := by
  have h1 : 2 ^ bw.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) h
  have h2 := Nat.two_pow_pos bw.toNat
  have h3 : ((1 : UInt64) <<< bw).toNat = 2 ^ bw.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (a := bw.toNat) (by omega)]
    simp [Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h3]; exact h2), h3]
  exact Nat.testBit_two_pow_sub_one ..

theorem and_mask_bit {bw : UInt64} (h : bw.toNat ≤ 16) (v s : UInt64) (hs : s.toNat < 64) (t : Nat) :
    ((v >>> s) &&& (((1 : UInt64) <<< bw) - 1)).toNat.testBit t = (decide (t < bw.toNat) && v.toNat.testBit (s.toNat + t)) := by
  rw [UInt64.toNat_and, Nat.testBit_and, mask_bit h, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.testBit_shiftRight, Bool.and_comm]

theorem fldAt_bit {b : ByteArray} {bw : UInt64} (h : bw.toNat ≤ 16) {B : Nat} (hB : B < 2 ^ 63) (hBs : B / 8 < USize.size) (t : Nat) :
    (fldAt b (((1 : UInt64) <<< bw) - 1) B.toUInt64).toNat.testBit t = (decide (t < bw.toNat) && bitAt b (B + t)) := by
  have tB : B.toUInt64.toNat = B := by simp; omega
  have t3 : (B.toUInt64 >>> 3).toNat = B / 8 := by
    rw [UInt64.toNat_shiftRight, tB]; simp [Nat.shiftRight_eq_div_pow]
  have t7 : (B.toUInt64 &&& 7).toNat = B % 8 := by
    rw [UInt64.toNat_and, tB, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have tu : (B.toUInt64 >>> 3).toUSize.toNat = B / 8 := by
    rw [UInt64.toNat_toUSize, t3]; exact Nat.mod_eq_of_lt hBs
  unfold fldAt
  rw [and_mask_bit h _ _ (by omega), t7, rdu64_eq, tu]
  by_cases c : t < bw.toNat
  · rw [rd64_testBit _ _ _ (by omega)]; congr 2; omega
  · simp [c]

theorem u64_ext {x y : UInt64} (h : ∀ t, x.toNat.testBit t = y.toNat.testBit t) : x = y := UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq h)

/-- Um campo tirado de uma palavra `v` que tem os bits de `b` a partir do bit `A`. -/
theorem fld_word {b : ByteArray} {bw : UInt64} (h : bw.toNat ≤ 16) {v : UInt64} {A L : Nat} (hv : ∀ t < L, v.toNat.testBit t = bitAt b (A + t))
    {s : UInt64} (hs : s.toNat < 64) (hL : s.toNat + bw.toNat ≤ L) (hB : A + s.toNat < 2 ^ 63) (hBs : (A + s.toNat) / 8 < USize.size) :
    (v >>> s) &&& (((1 : UInt64) <<< bw) - 1) = fldAt b (((1 : UInt64) <<< bw) - 1) (A + s.toNat).toUInt64 := by
  apply u64_ext
  intro t
  rw [and_mask_bit h _ _ hs, fldAt_bit h hB hBs]
  by_cases c : t < bw.toNat
  · rw [hv _ (by omega), Nat.add_assoc]
  · simp [c]

theorem nest8 {α : Type} (p0 p1 p2 p3 p4 p5 p6 p7 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5]
    [Decidable p6] [Decidable p7] (X E : α) :
    (if p0 then if p1 then if p2 then if p3 then if p4 then if p5 then if p6 then if p7 then X else E else E else E else E else E else E else E else E) =
      if p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 then X else E := by
  by_cases c0 : p0
  · by_cases c1 : p1
    · by_cases c2 : p2
      · by_cases c3 : p3
        · by_cases c4 : p4
          · by_cases c5 : p5
            · by_cases c6 : p6 <;> simp [c0, c1, c2, c3, c4, c5, c6]
            · simp [c0, c1, c2, c3, c4, c5]
          · simp [c0, c1, c2, c3, c4]
        · simp [c0, c1, c2, c3]
      · simp [c0, c1, c2]
    · simp [c0, c1]
  · simp [c0]

theorem put8 (out d : ByteArray) (o : USize) (i : UInt64) : putVal out 8 o (dictVal d 8 i.toUSize) = wru64 out o (rdu64 d (i.toUSize <<< 3)) := by
  unfold putVal dictVal; simp only [beq_self_eq_true, ↓reduceIte]

theorem us_add (o : USize) (a b : Nat) : o + USize.ofNat a + USize.ofNat b = o + USize.ofNat (a + b) := by
  rw [USize.add_assoc, ← USize.ofNat_add]

/-- Os 8 campos que `bp8` tira das duas palavras são os que `bpGather` lê um a um. -/
theorem bp8_fields {b : ByteArray} {bw : UInt64} (h : bw.toNat ≤ 16) {Q : Nat} (h1 : Q + bw.toNat + 8 < 2 ^ 60) (h2 : Q + bw.toNat + 8 < USize.size) :
    let m := ((1 : UInt64) <<< bw) - 1
    let x := rdu64 b Q.toUSize
    let y := rdu64 b (Q.toUSize + (bw >>> 1).toUSize) >>> ((bw &&& 1) <<< 2)
    let F := fun k => fldAt b m (8 * Q + k * bw.toNat).toUInt64
    (x &&& m = F 0 ∧ (x >>> bw) &&& m = F 1 ∧ (x >>> (2 * bw)) &&& m = F 2 ∧ (x >>> (3 * bw)) &&& m = F 3) ∧
      y &&& m = F 4 ∧ (y >>> bw) &&& m = F 5 ∧ (y >>> (2 * bw)) &&& m = F 6 ∧ (y >>> (3 * bw)) &&& m = F 7 := by
  intro m x y F
  have hU := usize_big
  have e2 : (2 * bw).toNat = 2 * bw.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by show 2 * _ < _; omega)
  have e3 : (3 * bw).toNat = 3 * bw.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by show 3 * _ < _; omega)
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have tQ : Q.toUSize.toNat = Q := toUSize_toNat (by omega)
  have th : (bw >>> 1).toNat = bw.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have tu : (bw >>> 1).toUSize.toNat = bw.toNat / 2 := by rw [UInt64.toNat_toUSize, th]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have ta : (bw &&& 1).toNat = bw.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
  have ts : ((bw &&& 1) <<< 2).toNat = 4 * (bw.toNat % 2) := by
    rw [UInt64.toNat_shiftLeft, ta, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega
  have tp : (Q.toUSize + (bw >>> 1).toUSize).toNat = Q + bw.toNat / 2 := by
    rw [USize.toNat_add, tQ, tu]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have hx : ∀ t < 64, x.toNat.testBit t = bitAt b (8 * Q + t) := fun t ht => by
    show (rdu64 b Q.toUSize).toNat.testBit t = _
    rw [rdu64_eq, tQ, rd64_testBit _ _ _ ht]
  have hy : ∀ t < 64 - 4 * (bw.toNat % 2), y.toNat.testBit t = bitAt b (8 * Q + 4 * bw.toNat + t) := fun t ht => by
    show (rdu64 b _ >>> _).toNat.testBit t = _
    rw [UInt64.toNat_shiftRight, ts, Nat.mod_eq_of_lt (a := 4 * (bw.toNat % 2)) (by omega), Nat.testBit_shiftRight, rdu64_eq, tp, rd64_testBit _ _ _ (by omega)]
    congr 1; omega
  have X : ∀ (s : UInt64) (k : Nat), s.toNat = k * bw.toNat → k < 4 → (x >>> s) &&& m = F k := by
    intro s k hs hk
    have hk' : k * bw.toNat ≤ 3 * bw.toNat := Nat.mul_le_mul_right _ (by omega)
    have := fld_word h hx (s := s) (by omega) (by omega) (by omega) (by omega)
    rw [hs] at this; exact this
  have Y : ∀ (s : UInt64) (k : Nat), s.toNat = k * bw.toNat → k < 4 → (y >>> s) &&& m = F (4 + k) := by
    intro s k hs hk
    have hk' : k * bw.toNat ≤ 3 * bw.toNat := Nat.mul_le_mul_right _ (by omega)
    have := fld_word h hy (s := s) (by omega) (by omega) (by omega) (by omega)
    rw [hs] at this
    show _ = fldAt b m (8 * Q + (4 + k) * bw.toNat).toUInt64
    rw [Nat.add_mul, ← Nat.add_assoc]; exact this
  have X0 := X 0 0 (by simp) (by omega)
  have Y0 := Y 0 0 (by simp) (by omega)
  rw [UInt64.shiftRight_zero] at X0 Y0
  exact ⟨⟨X0, X bw 1 (by omega) (by omega), X _ 2 e2 (by omega), X _ 3 e3 (by omega)⟩, Y0, Y bw 1 (by omega) (by omega), Y _ 2 e2 (by omega), Y _ 3 e3 (by omega)⟩

theorem bp8_go {b d : ByteArray} {bw dn : UInt64} (h : bw.toNat ≤ 16) (r : Nat) : ∀ (g Q : Nat) (out : ByteArray) (o : USize),
    Q + g * bw.toNat + 8 < 2 ^ 60 → Q + g * bw.toNat + 8 < USize.size →
    bpGather b bw (((1 : UInt64) <<< bw) - 1) d dn 8 out (8 * Q).toUInt64 o (8 * g + r) =
      match bp8 b bw (bw >>> 1).toUSize ((bw &&& 1) <<< 2) (((1 : UInt64) <<< bw) - 1) d dn out Q.toUSize o g with
      | .ok out => bpGather b bw (((1 : UInt64) <<< bw) - 1) d dn 8 out (8 * (Q + g * bw.toNat)).toUInt64 (o + 64 * g.toUSize) r
      | .error e => .error e := by
  intro g
  induction g with
  | zero =>
    intro Q out o _ _
    unfold bp8
    have : o + 64 * (0 : Nat).toUSize = o := by rw [show (0 : Nat).toUSize = 0 from rfl, USize.mul_zero, USize.add_zero]
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, this]
  | succ g ih =>
    intro Q out o h1 h2
    rw [Nat.succ_mul] at h1 h2
    obtain ⟨⟨f0, f1, f2, f3⟩, f4, f5, f6, f7⟩ := bp8_fields (b := b) h (Q := Q) (by omega) (by omega)
    rw [show 8 * (g + 1) + r = 8 * g + r + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [bpGather_succ, put8]
    simp only [bit_succ]
    rw [nest8]
    unfold bp8
    dsimp only
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    generalize ((1 : UInt64) <<< bw) - 1 = m at *
    have n0 : 8 * Q + 0 * bw.toNat = 8 * Q := by omega
    have n1 : 8 * Q + 1 * bw.toNat = 8 * Q + bw.toNat := by omega
    have n2 : 8 * Q + 2 * bw.toNat = 8 * Q + bw.toNat + bw.toNat := by omega
    have n3 : 8 * Q + 3 * bw.toNat = 8 * Q + bw.toNat + bw.toNat + bw.toNat := by omega
    have n4 : 8 * Q + 4 * bw.toNat = 8 * Q + bw.toNat + bw.toNat + bw.toNat + bw.toNat := by omega
    have n5 : 8 * Q + 5 * bw.toNat = 8 * Q + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat := by omega
    have n6 : 8 * Q + 6 * bw.toNat = 8 * Q + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat := by omega
    have n7 : 8 * Q + 7 * bw.toNat = 8 * Q + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat := by omega
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, wr8x64_eq]
    have a2 : o + 8 + 8 = o + 16 := us_add o 8 8
    have a3 : o + 16 + 8 = o + 24 := us_add o 16 8
    have a4 : o + 24 + 8 = o + 32 := us_add o 24 8
    have a5 : o + 32 + 8 = o + 40 := us_add o 32 8
    have a6 : o + 40 + 8 = o + 48 := us_add o 40 8
    have a7 : o + 48 + 8 = o + 56 := us_add o 48 8
    have a8 : o + 56 + 8 = o + 64 := us_add o 56 8
    simp only [a2, a3, a4, a5, a6, a7, a8, USize.add_zero]
    split
    · rw [show 8 * Q + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat + bw.toNat = 8 * (Q + bw.toNat) by omega,
        ih (Q + bw.toNat) _ _ (by omega) (by omega)]
      have eq : (Q + bw.toNat).toUSize = Q.toUSize + bw.toUSize := by
        rw [show (Q + bw.toNat).toUSize = Q.toUSize + bw.toNat.toUSize from USize.ofNat_add ..]
        congr 1
      have eo : o + 64 + 64 * g.toUSize = o + 64 * (g + 1).toUSize := by
        rw [show (g + 1).toUSize = g.toUSize + 1 from USize.ofNat_add .., USize.mul_add, USize.mul_one, USize.add_assoc, USize.add_comm 64]
      rw [eq, eo, show Q + bw.toNat + g * bw.toNat = Q + (g + 1) * bw.toNat by rw [Nat.succ_mul]; omega]
    · rfl

theorem bpRun_eq (b : ByteArray) (bw mask : UInt64) (d : ByteArray) (dn : UInt64) (w : USize) (out : ByteArray) (q : Nat) (o : USize) (c : Nat) :
    bpRun b bw mask d dn w out q o c = bpGather b bw mask d dn w out (8 * q).toUInt64 o c := by
  unfold bpRun
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, h2⟩, rfl⟩, h4⟩, h5⟩ := h
    have hb : bw.toNat ≤ 16 := UInt64.le_iff_toNat_le.1 h2
    have hc : c / 8 * bw.toNat ≤ c * bw.toNat := Nat.mul_le_mul_right _ (Nat.div_le_self ..)
    have hz := (q + c * bw.toNat + 8).toUSize.toNat_lt_size
    have := bp8_go (b := b) (d := d) (dn := dn) hb (c % 8) (c / 8) q out o (by omega) (by omega)
    rw [Nat.div_add_mod] at this
    exact this.symm
  · rfl

/-! ## Repetir uma palavra, 64 bytes por volta -/

theorem fill64_go (v : UInt64) (stop : USize) (r : Nat) : ∀ (k : Nat) (out : ByteArray) (o : USize), o.toNat + 64 * k ≤ stop.toNat →
    fillU out v o stop (8 * k + r) = fillU (fill64 v out o k) v (o + 64 * k.toUSize) stop r := by
  intro k
  have hU := usize_big
  have hst : stop.toNat < USize.size := stop.toNat_lt_size
  induction k with
  | zero =>
    intro out o _
    unfold fill64
    have : o + 64 * (0 : Nat).toUSize = o := by rw [show (0 : Nat).toUSize = 0 from rfl, USize.mul_zero, USize.add_zero]
    rw [this, Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    intro out o h
    have st : ∀ (f i : Nat) (out : ByteArray), i + 8 ≤ 64 →
        fillU out v (o + USize.ofNat i) stop (f + 1) = fillU (wru64 out (o + USize.ofNat i) v) v (o + USize.ofNat (i + 8)) stop f := by
      intro f i out hi
      have e : o + USize.ofNat i + 8 = o + USize.ofNat (i + 8) := us_add o i 8
      have t : (o + USize.ofNat (i + 8)).toNat = o.toNat + (i + 8) := by
        rw [USize.toNat_add, show (USize.ofNat (i + 8)).toNat = i + 8 from toUSize_toNat (by omega)]
        exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
      rw [fillU, e, ite_eq_left (USize.le_iff_toNat_le.2 (by rw [t]; omega))]
    rw [show 8 * (k + 1) + r = 8 * k + r + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    have := st (8 * k + r + 1 + 1 + 1 + 1 + 1 + 1 + 1) 0 out (by omega)
    rw [show o + USize.ofNat 0 = o by rw [show USize.ofNat 0 = 0 from rfl, USize.add_zero]] at this
    rw [this, st _ 8 _ (by omega), st _ 16 _ (by omega), st _ 24 _ (by omega), st _ 32 _ (by omega), st _ 40 _ (by omega), st _ 48 _ (by omega),
      st _ 56 _ (by omega)]
    have t : (o + 64).toNat = o.toNat + 64 := by
      rw [USize.toNat_add, show (64 : USize).toNat = 64 from toUSize_toNat (n := 64) (by omega)]
      exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
    have eo : o + 64 + 64 * k.toUSize = o + 64 * (k + 1).toUSize := by
      rw [show (k + 1).toUSize = k.toUSize + 1 from USize.ofNat_add .., USize.mul_add, USize.mul_one, USize.add_assoc, USize.add_comm 64]
    unfold fill64
    rw [wr8x64_eq, USize.add_zero, ← eo]
    exact ih _ (o + 64) (by rw [t]; omega)

theorem fillF_eq (out : ByteArray) (v : UInt64) (o stop : USize) (f : Nat) : fillF out v o stop f = fillU out v o stop f := by
  unfold fillF
  dsimp only
  split
  · rename_i h
    have h' := USize.le_iff_toNat_le.1 h
    have e : (stop - o).toNat = stop.toNat - o.toNat := USize.toNat_sub_of_le _ _ h
    rw [e]
    generalize hk : min ((stop.toNat - o.toNat) / 64) (f / 8) = k
    have := fill64_go v stop (f - 8 * k) k out o (by omega)
    rw [show 8 * k + (f - 8 * k) = f by omega] at this
    exact this.symm
  · rfl

end Tabulean.Parquet
