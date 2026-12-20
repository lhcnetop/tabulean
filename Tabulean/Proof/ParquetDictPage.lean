import Tabulean.Proof.ParquetDict

/-! # Ler uma página com dicionário

`decodeInto_dict`: decodificar a página das linhas `[s, e)`, com os índices no híbrido e os valores no dicionário, leva a
leitura das linhas `[0, s)` à das linhas `[0, e)`, com ou sem nulos. É o par de `decodeInto_page`, das páginas PLAIN. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

theorem rd32_of_byt {a : ByteArray} {p x : Nat} (hx : x < 2 ^ 32) (h : ∀ i < 4, gb a (p + i) = byt x.toUInt64 i) : (rd32 a p).toNat = x := by
  have e : x.toUInt64.toNat = x := by simp; omega
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases c : t < 32
  · rw [rd32_testBit _ _ _ c, bitAt_testBit, show (8 * p + t) / 8 = p + t / 8 by omega, h _ (by omega), byt_bit _ _ _ (by omega) (by omega), e]
    congr 1; omega
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rd32 a p).toNat_lt (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 32 ≤ 2 ^ t)),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 32 ≤ 2 ^ t))]

/-- As linhas válidas de `[0, r)` da página já receberam o valor `X k` do dicionário (`k` = quantas válidas antes dela). -/
def Gathered (p : Nat → Bool) (w : Nat) (d : ByteArray) (X : Nat → Nat) (out : ByteArray) (ob r : Nat) : Prop :=
  ∀ i < r, p i = true → ∀ j < w, gb out (ob + i * w + j) = gb d (X (cnt p 0 i) * w + j)

theorem gatherSparse_spec {pv idx d : ByteArray} {w dn ob n : Nat} {X : Nat → Nat} (hw : w = 4 ∨ w = 8) (hpv : pv.size < USize.size)
    (hdn : dn * w < USize.size) (hdn2 : dn < 2 ^ 32) (hX : ∀ k < cnt (bitAt pv) 0 n, (rd32 idx (4 * k)).toNat = X k ∧ X k < dn)
    (hn : n * 4 + 64 < USize.size) :
    ∀ (f r : Nat) (out : ByteArray), n - r ≤ f → r ≤ n + 8 → out.size < USize.size → ob + n * w ≤ out.size →
      Gathered (bitAt pv) w d X out ob (min r n) →
      ∃ out', IO.K.gatherSparse w.toUSize d dn.toUInt64 idx pv out ob.toUSize r.toUSize (cnt (bitAt pv) 0 (min r n)).toUSize n.toUSize f = .ok out' ∧
        out'.size = out.size ∧ Gathered (bitAt pv) w d X out' ob n ∧ ∀ j < ob, gb out' j = gb out j := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro r out hf hr hdu hd hP
    rw [show min r n = n by omega] at hP
    exact ⟨_, rfl, rfl, hP, fun _ _ => rfl⟩
  | succ f ih =>
    intro r out hf hr hdu hd hP
    unfold IO.K.gatherSparse
    by_cases h1 : r < n
    · have tr := toUSize_toNat (n := r) (by omega)
      have r8 : r.toUSize + 8 = (r + 8).toUSize := by rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega)]
      have r1 : r.toUSize + 1 = (r + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 h1)]
      rw [show min r n = r by omega] at hP ⊢
      have c7 : (r.toUSize &&& 7 == 0) = (r % 8 == 0) := by
        have e : (r.toUSize &&& 7).toNat = r % 8 := by
          rw [USize.toNat_and, lit_toNat 7 (by decide), tr, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        rw [← USize.toNat_inj, e]; simp
      simp only [c7, gbu_eq _ hpv, shr3, tr, bitAtU_eq _ hpv]
      by_cases h2 : r % 8 = 0 ∧ gb pv (r / 8) = 0
      · simp only [h2.1, h2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, r8]
        have hoff : ∀ i < 8, bitAt pv (r + i) = false := fun i hi => bitAt_zero (by rw [show (r + i) / 8 = r / 8 by omega]; exact h2.2)
        have hc := cnt_byte (a := 0) (Nat.zero_le r) hoff
        have hc' := hc (min (r + 8) n - r) (by omega)
        simp only [Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc'
        rw [show r + (min (r + 8) n - r) = min (r + 8) n by omega] at hc'
        have := ih (r + 8) out (by omega) (by omega) hdu hd (by
          intro i hi hp j hj
          by_cases c : i < r
          · exact hP i c hp j hj
          · have := hoff (i - r) (by omega)
            rw [show r + (i - r) = i by omega, hp] at this; exact absurd this (by decide))
        rwa [hc'] at this
      · rw [ite_eq_right (by simpa using h2)]
        have hc := cnt_succ (bitAt pv) (Nat.zero_le r)
        simp only [Nat.sub_zero] at hc
        have hnw : r * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
        have hcr := cnt_le (bitAt pv) 0 r
        have hm1 : min (r + 1) n = r + 1 := by omega
        by_cases hv : bitAt pv r = true
        · simp only [hv, ↓reduceIte] at hc ⊢
          have hcap := cnt_mono (bitAt pv) 0 (show r + 1 ≤ n by omega)
          obtain ⟨x1, x2⟩ := hX (cnt (bitAt pv) 0 r) (by omega)
          rw [rdIdx _ (by omega)]
          have tx : (rd32 idx (4 * cnt (bitAt pv) 0 r)).toUInt64.toNat = X (cnt (bitAt pv) 0 r) := by rw [UInt32.toNat_toUInt64, x1]
          generalize (rd32 idx (4 * cnt (bitAt pv) 0 r)).toUInt64 = ix at tx ⊢
          rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, tx]; simp; omega)]
          have hxw : X (cnt (bitAt pv) 0 r) * w < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hdn
          have hxu : X (cnt (bitAt pv) 0 r) < USize.size := by omega
          have eu : ix.toUSize = (X (cnt (bitAt pv) 0 r)).toUSize := by
            apply USize.toNat_inj.1
            rw [UInt64.toNat_toUSize, tx, toUSize_toNat hxu]; exact Nat.mod_eq_of_lt hxu
          have eo : ob.toUSize + r.toUSize * w.toUSize = (ob + r * w).toUSize := by
            have : r.toUSize * w.toUSize = (r * w).toUSize := by
              apply USize.toNat_inj.1
              rw [usize_toNat_mul_lt _ _ (by rw [tr, toUSize_toNat (by omega)]; omega), tr, toUSize_toNat (by omega), toUSize_toNat (by omega)]
            rw [this, ofN_add (by omega)]
          have ek : (cnt (bitAt pv) 0 r).toUSize + 1 = (cnt (bitAt pv) 0 (min (r + 1) n)).toUSize := by
            rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega), hm1, hc]
          rw [eu, eo, ek, r1]
          have W := wrote_put (V := fun _ i => gb d (X (cnt (bitAt pv) 0 r) * w + i)) hw out (ob + r * w)
            (dictVal d w.toUSize (X (cnt (bitAt pv) 0 r)).toUSize) hdu (by omega) (fun i hi => dictVal_byt hw d _ i hi hxw)
          obtain ⟨out', j0, j1, j2, j3⟩ := ih (r + 1) _ (by omega) (by omega) (by rw [W.size]; exact hdu) (by rw [W.size]; exact hd) (by
            rw [hm1]
            intro i hi hp j hj
            by_cases c : i < r
            · have : i * w + w ≤ r * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
              rw [W.old _ (Or.inl (by omega))]; exact hP i c hp j hj
            · obtain rfl : i = r := by omega
              have := W.new 0 (by omega) j hj
              rwa [Nat.zero_mul, Nat.add_zero] at this)
          exact ⟨out', j0, j1.trans W.size, j2, fun j hj => by rw [j3 j hj, W.old _ (Or.inl (by omega))]⟩
        · have hv' : bitAt pv r = false := by simpa using hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, r1] at hc ⊢
          have := ih (r + 1) out (by omega) (by omega) hdu hd (by
            rw [hm1]
            intro i hi hp j hj
            by_cases c : i < r
            · exact hP i c hp j hj
            · rw [show i = r by omega, hv'] at hp; exact absurd hp (by decide))
          rwa [hm1, hc] at this
    · rw [show min r n = n by omega] at hP
      rw [ite_eq_right (fun h => h1 ((ofN_lt (by omega) (by omega)).1 h))]
      exact ⟨_, rfl, rfl, hP, fun _ _ => rfl⟩

/-- **Uma página com dicionário:** se os níveis são os das linhas `[s, e)` e os índices apontam, no dicionário, para os valores
dessas linhas, decodificá-la avança de `s` para `e`. -/
theorem decodeInto_dict {t : DType} {p : Nat → Bool} {src pv : ByteArray} {n w s e bw : Nat} {X : Nat → Nat} (ht : width t = w) (hw : 0 < w) (h8 : w ≤ 8)
    (hse : s < e) (hen : e ≤ n) (hs : s % 8 = 0) (hn : n * 8 + 64 < USize.size) (hn60 : e - s < 2 ^ 60) (pg : Page) (pb : PageBuf) (st : ColState)
    (d : Dict) (henc : pg.enc = 8) (hnv : pg.nv = e - s) (hvu : pb.vb.size < USize.size) (hvu2 : pb.vb.size < 2 ^ 60)
    (hl : K.defLevels pb.lb pb.ls pb.le (e - s) = .ok (pv, cnt p s (e - s)))
    (hb : cnt p s (e - s) ≠ e - s → pv.size = (e - s + 7) / 8 ∧ ∀ i, bitAt pv i = (decide (i < e - s) && p (s + i)))
    (hbw : bw ≤ 32) (hbb : gb pb.vb pb.vs = bw.toUInt8) (hve : pb.ve ≤ pb.vb.size) (hR : Runs pb.vb bw X (cnt p s (e - s)) (pb.vs + 1) pb.ve)
    (hX : ∀ j < cnt p s (e - s), X j < 2 ^ bw ∧ X j < d.n) (hdn : d.n * w < USize.size) (hdn2 : d.n < 2 ^ 32)
    (hP : ∀ i, s ≤ i → i < e → p i = true → ∀ k < w, gb d.vals (X (cnt p s (i - s)) * w + k) = gb src (i * w + k))
    (hG : Got p src n w s st) :
    ∃ st', decodeInto t true (some d) pg pb s st = .ok st' ∧ Got p src n w e st' := by
  have hU := usize_big
  have hU2 := usize_le
  have hw48 : w = 4 ∨ w = 8 := by subst ht; cases t <;> simp [width] at hw h8 ⊢
  have hcle := cnt_le p s (e - s)
  have hnw : n * w ≤ n * 8 := Nat.mul_le_mul_left _ (by omega)
  have hew : e * w ≤ n * w := Nat.mul_le_mul_right _ hen
  have e1 : (e - s) * w = e * w - s * w := Nat.sub_mul ..
  have hsw : s * w ≤ e * w := Nat.mul_le_mul_right _ (by omega)
  have hse' : s + (e - s) = e := by omega
  have hp32 : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbw
  have hbt : (gb pb.vb pb.vs).toNat = bw := by rw [hbb]; simp; omega
  have hnull : st.nulls + (e - s - cnt p s (e - s)) = e - cnt p 0 e := by
    have h1 := cnt_le p 0 s
    have h2 := cnt_add p 0 s (e - s)
    rw [hse', Nat.zero_add] at h2
    rw [hG.nulls]; omega
  obtain ⟨vals', valid', hdec, hz, hvz, hbits, hlow, hnew⟩ : ∃ vals' valid',
      decodeInto t true (some d) pg pb s st = .ok ⟨vals', valid', st.nulls + (e - s - cnt p s (e - s))⟩ ∧
      vals'.size = n * w ∧ valid'.size = (n + 7) / 8 ∧ (∀ i, bitAt valid' i = (decide (i < e) && p i)) ∧
      (∀ j < s * w, gb vals' j = gb st.vals j) ∧
      ∀ i, s ≤ i → i < e → p i = true → ∀ k < w, gb vals' (i * w + k) = gb src (i * w + k) := by
    obtain ⟨sv, sb, sn⟩ := st
    obtain ⟨z1, z2, z3, z4, z5⟩ := hG
    dsimp only at z1 z2 z3 z4 z5 ⊢
    by_cases hc : cnt p s (e - s) = e - s
    · -- todas válidas
      have hall := cnt_all.1 hc
      obtain ⟨o1, o2⟩ := setRange_bits sb s e (by omega) (by omega)
      rw [hc] at hR hX
      obtain ⟨out', q1, q2⟩ := gatherDict_runs (d := d.vals) (dn := d.n) (out := sv) (row := s) hw48 hbw hve hvu hvu2 hdn hR hX hn60 (by omega)
        (by rw [hse']; omega)
      refine ⟨out', setRange sb s e, ?_, q2.size.trans z1, by omega, ?_, fun j hj => q2.old _ (Or.inl hj), ?_⟩
      · unfold decodeInto
        cases t <;> simp [width] at ht <;> first
          | (exfalso; omega)
          | (subst ht
             simp only [↓reduceIte, hnv, hl, henc, hc, asPlain_8]
             simp only [bind, Except.bind, pure, Except.pure, ↓reduceIte, width, beq_self_eq_true, Bool.not_true,
               Bool.false_eq_true, hse', hbt, q1]
             rfl)
      · intro i; rw [o2, z3]
        by_cases c1 : i < s
        · simp [c1, show i < e by omega]; omega
        · by_cases c2 : i < e
          · have := hall (i - s) (by omega)
            rw [show s + (i - s) = i by omega] at this
            simp [c1, c2, this]; omega
          · simp [c1, c2]
      · intro i h1 h2 hp k hk
        have e2 : (i - s) * w = i * w - s * w := Nat.sub_mul ..
        have e3 : s * w ≤ i * w := Nat.mul_le_mul_right _ h1
        have := q2.new (i - s) (by omega) k hk
        rw [show s * w + (i - s) * w + k = i * w + k by omega] at this
        rw [this, ← hP i h1 h2 hp k hk, show cnt p s (i - s) = i - s from cnt_all.2 fun m hm => hall m (by omega)]
    · -- com nulos
      obtain ⟨b1, b2⟩ := hb hc
      obtain ⟨o1, o2⟩ := orBits_bits (src := pv) (dst := sb) (sb := 0) (row := s) (c := e - s) (by omega) (by omega) (by omega) hs
        (by omega) (by omega) (fun i hi => by rw [z3]; simp; omega)
      have hcc : ∀ m ≤ e - s, cnt (bitAt pv) 0 m = cnt p s m := fun m hm =>
        cnt_congr fun i hi => by rw [Nat.zero_add, b2]; simp [show i < e - s by omega]
      obtain ⟨idx, i1, i2, i3⟩ := indices_runs hbw hve hvu hvu2 hR (fun j hj => (hX j hj).1) (by omega) (by omega)
      obtain ⟨out', x0, x1, x2, x3⟩ := gatherSparse_spec (pv := pv) (idx := idx) (d := d.vals) (w := w) (dn := d.n) (ob := s * w) (n := e - s) (X := X)
        hw48 (by omega) hdn hdn2 (fun k hk => by
          rw [hcc _ (Nat.le_refl _)] at hk
          have := hX k hk
          exact ⟨rd32_of_byt (by omega) (i3 k hk), this.2⟩) (by omega) (e - s) 0 sv (by omega) (by omega) (by omega) (by omega)
        (by intro i hi; omega)
      have x0' : IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv sv (s * w).toUSize 0 0 (e - s).toUSize (e - s) = .ok out' := by
        have : cnt (bitAt pv) 0 (min 0 (e - s)) = 0 := by rw [Nat.zero_min]; rfl
        rw [this] at x0; exact x0
      refine ⟨out', orBits pv 0 sb s (e - s), ?_, x1.trans z1, by omega, ?_, x3, ?_⟩
      · unfold decodeInto
        have hcb : (cnt p s (e - s) == e - s) = false := by simpa using hc
        cases t <;> simp [width] at ht <;> first
          | (exfalso; omega)
          | (subst ht
             simp only [↓reduceIte, hnv, hl, henc, asPlain_8]
             simp only [bind, Except.bind, pure, Except.pure, ↓reduceIte, width, hcb, Bool.not_true, Bool.false_eq_true, hbt, i1, x0']
             rfl)
      · intro i; rw [o2, z3, b2]
        by_cases c1 : i < s
        · simp [c1, show i < e by omega]
        · by_cases c2 : i < e
          · simp [c1, c2, show i < s + (e - s) by omega, show i - s < e - s by omega, show s + (i - s) = i by omega]
          · simp [c1, c2, show ¬ i < s + (e - s) by omega]
      · intro i h1 h2 hp k hk
        have e2 : (i - s) * w = i * w - s * w := Nat.sub_mul ..
        have e3 : s * w ≤ i * w := Nat.mul_le_mul_right _ h1
        have := x2 (i - s) (by omega) (by rw [b2]; simp [show s + (i - s) = i by omega, hp]; omega) k hk
        rw [hcc _ (by omega), show s * w + (i - s) * w = i * w by omega] at this
        rw [this, hP i h1 h2 hp k hk]
  refine ⟨_, hdec, hz, hvz, hbits, ?_, hnull⟩
  intro i hi hp k hk
  by_cases c : i < s
  · have : i * w + w ≤ s * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
    show gb vals' _ = _
    rw [hlow _ (by omega)]; exact hG.vals i c hp k hk
  · exact hnew i (by omega) hi hp k hk

end Tabulean.Parquet
