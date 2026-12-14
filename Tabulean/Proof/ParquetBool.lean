import Tabulean.Proof.ParquetConcat
import Tabulean.Proof.ParquetDictRoundtrip

/-! # Booleanos: uma página

`compactBits` (escritor) junta os bits das linhas válidas; `expandBits` (leitor) espalha os mesmos bits nas posições
válidas. `decodeInto_bits`: decodificar uma página gravada leva o estado das linhas `[0, s)` ao das linhas `[0, e)`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

theorem setBitU_eq {b : ByteArray} (i : USize) (hs : b.size < USize.size) : setBitU b i = setBit b i.toNat := by
  unfold setBitU setBit
  dsimp only
  rw [wru8_eq _ _ hs, gbu_eq _ hs, shr3, and7]

theorem bitAt_setBitU {b : ByteArray} {i : USize} (hs : b.size < USize.size) (h : i.toNat / 8 < b.size) (j : Nat) :
    bitAt (setBitU b i) j = (bitAt b j || decide (i.toNat = j)) := by
  rw [setBitU_eq i hs, bitAt_setBit _ _ _ h]

theorem usize_succ {r : Nat} (h : r + 1 < USize.size) : r.toUSize + 1 = (r + 1).toUSize := USize.toNat_inj.1 (by
  rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega)]; simp; omega), toUSize_toNat (by omega), toUSize_toNat (by omega)]; simp)

theorem usize_ge {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : (a.toUSize ≥ b.toUSize) ↔ b ≤ a := by
  show b.toUSize ≤ a.toUSize ↔ _; rw [USize.le_iff_toNat_le, toUSize_toNat ha, toUSize_toNat hb]

theorem compactBits_succ (src out : ByteArray) (valid : Option ByteArray) (r b o : USize) (f : Nat) :
    E.compactBits.go src valid out r b o (f + 1) = if r ≥ b then out else if (!okU valid r) = true then E.compactBits.go src valid out (r + 1) b o f
      else E.compactBits.go src valid (if E.bitU src r then setBitU out o else out) (r + 1) b (o + 1) f := rfl

/-- O laço do escritor: os bits válidos de `[a, r)` já estão em `d`, e dali em diante só há zeros. -/
theorem compactBits_go {valid : Option ByteArray} {src : ByteArray} {a b : Nat} (hv : ∀ bm ∈ valid, bm.size < USize.size)
    (hs : src.size < USize.size) (hb : b + 8 < USize.size) :
    ∀ (f r : Nat) (d : ByteArray), a ≤ r → r ≤ b → b - r < f → d.size = (cnt (vbit valid) a (b - a) + 7) / 8 →
      (∀ i, a ≤ i → i < r → vbit valid i = true → bitAt d (cnt (vbit valid) a (i - a)) = bitAt src i) →
      (∀ i, cnt (vbit valid) a (r - a) ≤ i → bitAt d i = false) →
      let d' := E.compactBits.go src valid d r.toUSize b.toUSize (cnt (vbit valid) a (r - a)).toUSize f
      d'.size = d.size ∧ ∀ i, a ≤ i → i < b → vbit valid i = true → bitAt d' (cnt (vbit valid) a (i - a)) = bitAt src i := by
  intro f
  induction f with
  | zero => intro r d _ _ h; omega
  | succ f ih =>
    intro r d har hrb hf hd hP hz
    dsimp only
    have hcb := cnt_le (vbit valid) a (b - a)
    have hcr := cnt_le (vbit valid) a (r - a)
    rw [compactBits_succ]
    simp only [usize_ge (show r < USize.size by omega) (show b < USize.size by omega)]
    by_cases h1 : b ≤ r
    · simp only [h1, ↓reduceIte]
      exact ⟨trivial, fun i h2 h3 hp => hP i h2 (by omega) hp⟩
    simp only [h1, ↓reduceIte]
    have hok := ok_eq hv (r := r) (by omega)
    have hsu := cnt_succ (vbit valid) har
    rw [usize_succ (by omega)]
    by_cases hp : vbit valid r = true
    · rw [hp] at hok
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hp, ↓reduceIte] at hsu
      have hcap := cnt_mono (vbit valid) a (show r + 1 - a ≤ b - a by omega)
      rw [usize_succ (by omega), ← hsu]
      have tc := toUSize_toNat (n := cnt (vbit valid) a (r - a)) (by omega)
      have tr := toUSize_toNat (n := r) (by omega)
      obtain ⟨d2, e2, e3, e4⟩ : ∃ d2, d2 = (if E.bitU src r.toUSize then setBitU d (cnt (vbit valid) a (r - a)).toUSize else d) ∧
          d2.size = d.size ∧ ∀ j, bitAt d2 j = (bitAt d j || (decide (cnt (vbit valid) a (r - a) = j) && bitAt src r)) := by
        refine ⟨_, rfl, by split; exact size_setBitU ..; rfl, fun j => ?_⟩
        rw [bitU_eq _ hs, tr]
        split
        · rename_i h; rw [bitAt_setBitU (by omega) (by rw [tc]; omega), tc, h]; simp
        · rename_i h; simp [h]
      have := ih (r + 1) d2 (by omega) (by omega) (by omega) (by rw [e3, hd]) (by
        intro i i1 i2 hpi
        by_cases c : i < r
        · have := cnt_mono (vbit valid) a (show i + 1 - a ≤ r - a by omega)
          rw [cnt_succ _ i1, hpi, ite_eq_left rfl] at this
          rw [e4, hP i i1 c hpi]; simp; omega
        · obtain rfl : i = r := by omega
          rw [e4, hz _ (Nat.le_refl _)]; simp) (by
        intro i hi
        rw [e4, hz i (by omega)]; simp; omega)
      rw [e3] at this
      rw [e2] at this
      exact this
    · have hp : vbit valid r = false := by simpa using hp
      rw [hp] at hok
      simp only [hok, Bool.not_false, ↓reduceIte]
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsu
      rw [← hsu]
      refine ih (r + 1) d (by omega) (by omega) (by omega) hd (fun i i1 i2 hpi => ?_) (fun i hi => hz i (by omega))
      refine hP i i1 ?_ hpi
      rcases Nat.lt_or_ge i r with h | h
      · exact h
      · obtain rfl : i = r := by omega
        rw [hp] at hpi; cases hpi

/-- Os valores gravados de uma página de booleanos. -/
theorem compactBits_page {valid : Option ByteArray} {src : ByteArray} {a b : Nat} (hv : ∀ bm ∈ valid, bm.size < USize.size)
    (hs : src.size < USize.size) (hab : a ≤ b) (hb : b + 8 < USize.size) :
    let c := cnt (vbit valid) a (b - a)
    (E.compactBits src valid a b c).size = (c + 7) / 8 ∧
      ∀ i, a ≤ i → i < b → vbit valid i = true → bitAt (E.compactBits src valid a b c) (cnt (vbit valid) a (i - a)) = bitAt src i := by
  intro c
  have h0 : cnt (vbit valid) a (a - a) = 0 := by simp [cnt]
  have := compactBits_go hv hs hb (b - a + 1) a (ByteArray.replicate ((c + 7) / 8) 0) (Nat.le_refl _) hab (by omega)
    (Buf.size_replicate ..) (by intro i h1 h2; omega) (fun i _ => bitAt_zero (gb_replicate ..))
  rw [h0, Buf.size_replicate] at this
  exact this

/-- `expandBits`: o bit da linha `i` é o do seu lugar entre as válidas; linhas nulas ficam em zero. -/
theorem expandBits_spec {src pv : ByteArray} {s n : Nat} (hs : src.size < USize.size) (hpv : pv.size < USize.size)
    (hn : n + 1 < USize.size) (hB : 8 * s + cnt (bitAt pv) 0 n < USize.size) :
    ∀ (f r : Nat) (d : ByteArray), r ≤ n → n - r ≤ f → n ≤ 8 * d.size → d.size < USize.size →
      (∀ i, bitAt d i = (decide (i < r) && (bitAt pv i && bitAt src (8 * s + cnt (bitAt pv) 0 i)))) →
      let d' := expandBits src s.toUSize pv d r.toUSize (cnt (bitAt pv) 0 r).toUSize n.toUSize f
      d'.size = d.size ∧ ∀ i, bitAt d' i = (decide (i < n) && (bitAt pv i && bitAt src (8 * s + cnt (bitAt pv) 0 i))) := by
  intro f
  induction f with
  | zero =>
    intro r d h1 h2 _ _ h
    obtain rfl : r = n := by omega
    exact ⟨rfl, h⟩
  | succ f ih =>
    intro r d h1 h2 h3 h4 h
    dsimp only
    have hc := cnt_le (bitAt pv) 0 r
    have tr := toUSize_toNat (n := r) (by omega)
    have tn := toUSize_toNat (n := n) (by omega)
    have ts := toUSize_toNat (n := s) (by omega)
    have tc := toUSize_toNat (n := cnt (bitAt pv) 0 r) (by omega)
    unfold expandBits
    by_cases c : r < n
    · have c' : r.toUSize < n.toUSize := by rw [USize.lt_iff_toNat_lt, tr, tn]; exact c
      simp only [c', ↓reduceIte]
      rw [bitAtU_eq _ hpv, tr, usize_succ (by omega)]
      have hsu := cnt_succ (bitAt pv) (Nat.zero_le r)
      simp only [Nat.sub_zero] at hsu
      have hmo := cnt_mono (bitAt pv) 0 (show r + 1 ≤ n by omega)
      by_cases hp : bitAt pv r = true
      · simp only [hp, ↓reduceIte] at hsu ⊢
        have t3 := shl_toNat s.toUSize 3 8 (by omega) rfl (by rw [ts]; omega)
        have hix : ((s.toUSize <<< (OfNat.ofNat 3 : USize)) + (cnt (bitAt pv) 0 r).toUSize).toNat = 8 * s + cnt (bitAt pv) 0 r := by
          rw [usize_toNat_add_lt _ _ (by rw [t3, ts, tc]; omega), t3, ts, tc]; omega
        rw [bitAtU_eq _ hs, hix, usize_succ (by omega), ← hsu]
        have hz : ∀ d2 : ByteArray, d2 = (if bitAt src (8 * s + cnt (bitAt pv) 0 r) then setBitU d r.toUSize else d) → d2.size = d.size ∧
            ∀ i, bitAt d2 i = (decide (i < r + 1) && (bitAt pv i && bitAt src (8 * s + cnt (bitAt pv) 0 i))) := by
          rintro d2 rfl
          refine ⟨by split; exact size_setBitU ..; rfl, fun i => ?_⟩
          have e : bitAt (if bitAt src (8 * s + cnt (bitAt pv) 0 r) then setBitU d r.toUSize else d) i =
              (bitAt d i || (decide (r = i) && bitAt src (8 * s + cnt (bitAt pv) 0 r))) := by
            split
            · rename_i h; rw [bitAt_setBitU h4 (by rw [tr]; omega), tr, h]; simp
            · rename_i h; simp [h]
          rw [e, h]
          by_cases g : r = i
          · subst g; simp [hp]
          · simp [g, show (i < r + 1) = (i < r) by apply propext; omega]
        obtain ⟨z1, z2⟩ := hz _ rfl
        have := ih (r + 1) _ (by omega) (by omega) (by rw [z1]; exact h3) (by rw [z1]; exact h4) z2
        rw [z1] at this; exact this
      · have hp : bitAt pv r = false := by simpa using hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsu ⊢
        rw [← hsu]
        refine ih (r + 1) d (by omega) (by omega) h3 h4 fun i => ?_
        rw [h]
        by_cases g : r = i
        · subst g; simp [hp]
        · simp [show (i < r + 1) = (i < r) by apply propext; omega]
    · have c' : ¬ r.toUSize < n.toUSize := by rw [USize.lt_iff_toNat_lt, tr, tn]; exact c
      simp only [c', ↓reduceIte]
      obtain rfl : r = n := by omega
      exact ⟨trivial, h⟩

/-- O estado da leitura de uma coluna de booleanos de `n` linhas depois das linhas `[0, r)`. -/
structure GotB (p : Nat → Bool) (src : ByteArray) (n r : Nat) (st : ColState) : Prop where
  size : st.vals.size = (n + 7) / 8
  vsize : st.valid.size = (n + 7) / 8
  bits : ∀ i, bitAt st.valid i = (decide (i < r) && p i)
  vals : ∀ i < r, p i = true → bitAt st.vals i = bitAt src i
  blank : ∀ i, r ≤ i → bitAt st.vals i = false
  nulls : st.nulls = r - cnt p 0 r

/-- Uma página PLAIN de booleanos já localizada: decodificá-la avança de `s` para `e`. -/
theorem decodeInto_bits {p : Nat → Bool} {src pv : ByteArray} {n s e : Nat} (hse : s < e) (hen : e ≤ n) (hs : s % 8 = 0)
    (hn : n * 8 + 64 < USize.size) (pg : Page) (pb : PageBuf) (st : ColState) (d : Option Dict) (henc : pg.enc = 0) (hnv : pg.nv = e - s)
    (hvu : pb.vb.size < USize.size) (hv8 : 8 * pb.ve < USize.size)
    (hl : K.defLevels pb.lb pb.ls pb.le (e - s) = .ok (pv, cnt p s (e - s)))
    (hb : cnt p s (e - s) ≠ e - s → pv.size = (e - s + 7) / 8 ∧ ∀ i, bitAt pv i = (decide (i < e - s) && p (s + i)))
    (hve : pb.ve = pb.vs + (cnt p s (e - s) + 7) / 8) (hvs : pb.ve ≤ pb.vb.size)
    (hP : ∀ i, s ≤ i → i < e → p i = true → bitAt pb.vb (8 * pb.vs + cnt p s (i - s)) = bitAt src i) (hG : GotB p src n s st) :
    ∃ st', decodeInto .bool true d pg pb s st = .ok st' ∧ GotB p src n e st' := by
  have hU := usize_big
  have hU2 := usize_le
  have hcle := cnt_le p s (e - s)
  have hnull : st.nulls + (e - s - cnt p s (e - s)) = e - cnt p 0 e := by
    have h1 := cnt_le p 0 s
    have h2 := cnt_add p 0 s (e - s)
    rw [show s + (e - s) = e by omega, Nat.zero_add] at h2
    rw [hG.nulls]; omega
  obtain ⟨sv, sb, sn⟩ := st
  obtain ⟨z1, z2, z3, z4, z6, z5⟩ := hG
  dsimp only at z1 z2 z3 z4 z5 z6 hnull ⊢
  have hbits : boolBits pg.enc (cnt p s (e - s)) pb.vb pb.vs pb.ve = .ok (pb.vb, pb.vs) := by
    unfold boolBits
    rw [henc]
    simp only
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)]
  rw [decodeInto_eq]
  simp only [pageLevels, ↓reduceIte, hnv, hl, bind, Except.bind, decodeVals, asPlain_bool, decodeValsAt, hbits, pure, Except.pure]
  by_cases hc : cnt p s (e - s) = e - s
  · have hall := cnt_all.1 hc
    obtain ⟨o1, o2⟩ := setRange_bits sb s e (by omega) (by omega)
    obtain ⟨q1, q2⟩ := orBits_any (src := pb.vb) (dst := sv) (sb := pb.vs) (row := s) (c := e - s) (by omega) hvu (by omega) (.inr (by omega))
      (by omega) z6
    have hb1 : (cnt p s (e - s) == e - s) = true := by simpa using hc
    simp only [hb1, ↓reduceIte]
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_, ?_, ?_, hnull⟩
    · simp only [stepValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb1, show s + (e - s) = e by omega]; omega
    · intro i
      simp only [stepValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb1, show s + (e - s) = e by omega]
      rw [o2, z3]
      by_cases c1 : i < s
      · simp [c1, show i < e by omega]; omega
      · by_cases c2 : i < e
        · have := hall (i - s) (by omega)
          rw [show s + (i - s) = i by omega] at this
          simp [c1, c2, this]; omega
        · simp [c1, c2]
    · intro i hi hp
      dsimp only
      rw [q2]
      split
      · rename_i c1; exact z4 i c1 hp
      · rename_i c1
        have := hP i (by omega) hi hp
        rw [show cnt p s (i - s) = i - s from cnt_all.2 fun m hm => hall m (by omega)] at this
        rw [this]; simp; omega
    · intro i hi
      dsimp only
      rw [q2, ite_eq_right (by omega)]; simp; omega
  · obtain ⟨b1, b2⟩ := hb hc
    have hb1 : (cnt p s (e - s) == e - s) = false := by simpa using hc
    have hcc : ∀ m ≤ e - s, cnt (bitAt pv) 0 m = cnt p s m := fun m hm =>
      cnt_congr fun i hi => by rw [Nat.zero_add, b2]; simp [show i < e - s by omega]
    obtain ⟨x1, x2⟩ := expandBits_spec (src := pb.vb) (pv := pv) (s := pb.vs) (n := e - s) hvu (by omega) (by omega)
      (by rw [hcc _ (Nat.le_refl _)]; omega) (e - s) 0
      (ByteArray.replicate ((e - s + 7) / 8) 0) (by omega) (by omega) (by rw [Buf.size_replicate]; omega) (by rw [Buf.size_replicate]; omega)
      (fun i => by rw [bitAt_zero (gb_replicate ..)]; simp)
    have h00 : (cnt (bitAt pv) 0 0).toUSize = 0 := rfl
    rw [h00, Buf.size_replicate] at x1
    rw [h00] at x2
    obtain ⟨o1, o2⟩ := orBits_any (src := pv) (dst := sb) (sb := 0) (row := s) (c := e - s) (by omega) (by omega) (by omega) (.inr (by omega))
      (by omega) (fun i hi => by rw [z3]; simp; omega)
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    generalize hL : expandBits pb.vb pb.vs.toUSize pv (ByteArray.replicate ((e - s + 7) / 8) 0) 0 0 (e - s).toUSize (e - s) = loc at *
    obtain ⟨q1, q2⟩ := orBits_any (src := loc) (dst := sv) (sb := 0) (row := s) (c := e - s) (by omega) (by omega) (by omega) (.inr (by omega))
      (by omega) z6
    refine ⟨_, rfl, by dsimp only; omega, ?_, ?_, ?_, ?_, hnull⟩
    · simp only [stepValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb1]; omega
    · intro i
      simp only [stepValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb1]
      rw [o2, z3, b2]
      by_cases c1 : i < s
      · simp [c1, show i < e by omega]
      · by_cases c2 : i < e
        · simp [c1, c2, show i < s + (e - s) by omega, show i - s < e - s by omega, show s + (i - s) = i by omega]
        · simp [c1, c2, show ¬ i < s + (e - s) by omega]
    · intro i hi hp
      dsimp only
      rw [q2]
      split
      · rename_i c1; exact z4 i c1 hp
      · rename_i c1
        have := hP i (by omega) hi hp
        rw [Nat.mul_zero, Nat.zero_add, x2, b2, hcc _ (by omega), this, show s + (i - s) = i by omega, hp]
        simp [show i < s + (e - s) by omega, show i - s < e - s by omega]
    · intro i hi
      dsimp only
      rw [q2, ite_eq_right (by omega)]; simp; omega

end Tabulean.Parquet
