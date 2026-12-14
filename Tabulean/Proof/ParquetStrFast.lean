import Tabulean.Proof.ParquetStrOffs
import Tabulean.Proof.ParquetDictRead

/-! # Textos: os laços de 16 linhas

`dictTotF_eq`, `dictStrsF_eq` e `shiftOffsF_eq`: os laços que tratam 16 linhas por volta dão o mesmo que os de uma linha por
vez. O leitor usa os primeiros; as provas continuam falando dos outros. -/

namespace Tabulean.Parquet
open Tabulean.IO
open IO.K IO.Snappy

/-! ## Uma palavra de 8 bytes são duas de 4 -/

theorem us_succ {r : Nat} (h : r + 1 < USize.size) : r.toUSize + 1 = (r + 1).toUSize := ofN_add (b := 1) h

theorem sh2 {i : Nat} (h : 4 * i < USize.size) : i.toUSize <<< 2 = (4 * i).toUSize := by
  have ti := toUSize_toNat (n := i) (by omega)
  apply USize.toNat_inj.1
  have := shl_toNat i.toUSize 2 4 (by omega) rfl (by rw [ti]; omega)
  rw [this, ti, toUSize_toNat h]; omega

theorem u32_bits {x y : UInt32} (h : ∀ k < 32, x.toNat.testBit k = y.toNat.testBit k) : x = y := by
  apply UInt32.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases c : k < 32
  · exact h k c
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem lo_bit (v : UInt64) {k : Nat} (hk : k < 32) : v.toUInt32.toNat.testBit k = v.toNat.testBit k := by
  rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]; simp [hk]

theorem hi_bit (v : UInt64) {k : Nat} (hk : k < 32) : (v >>> 32).toUInt32.toNat.testBit k = v.toNat.testBit (32 + k) := by
  rw [lo_bit _ hk, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]; rfl

theorem rd64_lo (a : ByteArray) (p : Nat) : (rd64 a p).toUInt32 = rd32 a p :=
  u32_bits fun k hk => by rw [lo_bit _ hk, rd64_testBit _ _ _ (by omega), rd32_testBit _ _ _ hk]

theorem rd64_hi (a : ByteArray) (p : Nat) : (rd64 a p >>> 32).toUInt32 = rd32 a (p + 4) :=
  u32_bits fun k hk => by rw [hi_bit _ hk, rd64_testBit _ _ _ (by omega), rd32_testBit _ _ _ hk]; congr 1; omega

theorem wr64_split {a : ByteArray} {p : Nat} (v : UInt64) (hs : a.size < USize.size) (h : p + 8 ≤ a.size) :
    wru64 a p.toUSize v = wru32 (wru32 a p.toUSize v.toUInt32) (p + 4).toUSize (v >>> 32).toUInt32 := by
  have t1 := toUSize_toNat (n := p) (by omega)
  have t2 := toUSize_toNat (n := p + 4) (by omega)
  rw [wru64_eq _ _ hs (by omega), wru32_eq (a := a) _ _ hs (by omega), t1]
  have z := size_wr32 a p v.toUInt32
  rw [wru32_eq _ _ (by omega) (by omega), t2]
  apply ext_gb (by rw [size_wr64, size_wr32, z])
  intro j
  rw [gb_wr64 _ _ _ _ h hs, gb_wr32 _ _ _ _ (by omega) (by omega), gb_wr32 _ _ _ _ (by omega) hs]
  by_cases c : p ≤ j ∧ j < p + 4
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left c, byt32 _ _ (by omega)]; rfl
  · by_cases c' : p + 4 ≤ j ∧ j < p + 4 + 4
    · rw [ite_eq_left (by omega), ite_eq_left c', byt32 _ _ (by omega)]
      apply u8_ext
      intro k hk
      have := byt_bit v (j - p) k (by omega) hk
      unfold byt at this
      rw [this, byt_bit _ _ _ (by omega) hk, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
      congr 1; show _ = 32 % 64 + _; omega
    · rw [ite_eq_right (by omega), ite_eq_right c', ite_eq_right c]

theorem size_wr8x64 (a : ByteArray) (o : USize) (v0 v1 v2 v3 v4 v5 v6 v7 : UInt64) : (wr8x64 a o v0 v1 v2 v3 v4 v5 v6 v7).size = a.size := by
  rw [wr8x64_eq]; simp only [size_wr64']

/-- `wr8x64` num cursor `Nat`, como 8 escritas. -/
theorem wr8x64_at (a : ByteArray) {p : Nat} (h : p + 64 < USize.size) (v0 v1 v2 v3 v4 v5 v6 v7 : UInt64) : wr8x64 a p.toUSize v0 v1 v2 v3 v4 v5 v6 v7 =
    wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 a p.toUSize v0) (p + 8).toUSize v1) (p + 16).toUSize v2) (p + 24).toUSize v3)
      (p + 32).toUSize v4) (p + 40).toUSize v5) (p + 48).toUSize v6) (p + 56).toUSize v7 := by
  have e : ∀ k : Nat, k ≤ 56 → p.toUSize + k.toUSize = (p + k).toUSize := fun k hk => ofN_add (by omega)
  rw [wr8x64_eq, ← e 8 (by omega), ← e 16 (by omega), ← e 24 (by omega), ← e 32 (by omega), ← e 40 (by omega), ← e 48 (by omega), ← e 56 (by omega),
    USize.add_zero]
  rfl

/-! ## Deslocar offsets -/

theorem add2_lo (x : UInt64) (b : UInt32) : (add2 x b).toUInt32 = x.toUInt32 + b := by
  unfold add2
  apply u32_bits; intro k hk
  rw [lo_bit _ hk, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt32.toNat_toUInt64]
  simp [show ¬ 32 ≤ k by omega]

theorem add2_hi (x : UInt64) (b : UInt32) : (add2 x b >>> 32).toUInt32 = (x >>> 32).toUInt32 + b := by
  unfold add2
  apply u32_bits; intro k hk
  rw [hi_bit _ hk, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]
  simp [show 32 + k < 64 by omega]

/-- Dois passos de `shiftOffs` são uma palavra de 8 bytes. -/
theorem shiftOffs_two {src dst : ByteArray} {d : Nat} {b : UInt32} {j n f : Nat} (hj : j + 1 < n) (hn : 4 * (d + n) ≤ dst.size) (hs : dst.size < USize.size) :
    shiftOffs src dst d.toUSize b j.toUSize n.toUSize (f + 2) =
      shiftOffs src (wru64 dst (4 * (d + j)).toUSize (add2 (rdu64 src (4 * j).toUSize) b)) d.toUSize b (j + 2).toUSize n.toUSize f := by
  have hU := usize_big
  rw [shiftOffs, ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega)), us_succ (by omega),
    shiftOffs, ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega)), us_succ (by omega), ofN_add (by omega), ofN_add (by omega),
    sh2 (by omega), sh2 (by omega), sh2 (by omega), sh2 (by omega), wr64_split _ hs (by omega), add2_lo, add2_hi, rdu64_eq, rdu32_eq, rdu32_eq,
    toUSize_toNat (n := 4 * j) (by omega), toUSize_toNat (n := 4 * (j + 1)) (by omega), rd64_lo, rd64_hi]
  rw [show 4 * (d + (j + 1)) = 4 * (d + j) + 4 by omega, show 4 * (j + 1) = 4 * j + 4 by omega]

theorem shift16_go {src : ByteArray} {d : Nat} {b : UInt32} {n r : Nat} : ∀ (k j : Nat) (dst : ByteArray), j + 16 * k ≤ n → 4 * (d + n) ≤ dst.size →
    dst.size < USize.size → 4 * n + 64 < USize.size → 4 * (d + n) + 64 < USize.size →
    shiftOffs src dst d.toUSize b j.toUSize n.toUSize (16 * k + r) =
      shiftOffs src (shift16 src dst b (4 * j).toUSize (4 * (d + j)).toUSize k) d.toUSize b (j + 16 * k).toUSize n.toUSize r := by
  intro k
  induction k with
  | zero => intro j dst _ _ _ _ _; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, shift16]
  | succ k ih =>
    intro j dst h1 h2 h3 h4 h5
    have e : ∀ m : Nat, m ≤ 64 → (4 * j).toUSize + m.toUSize = (4 * j + m).toUSize := fun m _ => ofN_add (by omega)
    have step : ∀ (f i : Nat) (dst' : ByteArray), i + 2 ≤ 16 → dst'.size = dst.size →
        shiftOffs src dst' d.toUSize b (j + i).toUSize n.toUSize (f + 2) =
          shiftOffs src (wru64 dst' (4 * (d + j) + 4 * i).toUSize (add2 (rdu64 src ((4 * j).toUSize + (4 * i).toUSize)) b)) d.toUSize b (j + (i + 2)).toUSize
            n.toUSize f := by
      intro f i dst' hi hz
      rw [shiftOffs_two (by omega) (by omega) (by omega), show 4 * (d + (j + i)) = 4 * (d + j) + 4 * i by omega, e _ (by omega),
        show 4 * (j + i) = 4 * j + 4 * i by omega]; rfl
    rw [show 16 * (k + 1) + r = 16 * k + r + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 by omega]
    have s0 := step (16 * k + r + 2 + 2 + 2 + 2 + 2 + 2 + 2) 0 dst (by omega) rfl
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero, show (0 : Nat).toUSize = 0 from rfl, USize.add_zero] at s0
    rw [s0, step _ 2 _ (by omega) (by simp only [size_wr64']), step _ 4 _ (by omega) (by simp only [size_wr64']), step _ 6 _ (by omega) (by simp only [size_wr64']),
      step _ 8 _ (by omega) (by simp only [size_wr64']), step _ 10 _ (by omega) (by simp only [size_wr64']), step _ 12 _ (by omega) (by simp only [size_wr64']),
      step _ 14 _ (by omega) (by simp only [size_wr64'])]
    unfold shift16
    rw [wr8x64_at _ (by omega)]
    have e1 : (4 * j).toUSize + 64 = (4 * (j + 16)).toUSize := by rw [show 4 * (j + 16) = 4 * j + 64 by omega]; exact e 64 (by omega)
    have e2 : (4 * (d + j)).toUSize + 64 = (4 * (d + (j + 16))).toUSize := by
      rw [show 4 * (d + (j + 16)) = 4 * (d + j) + 64 by omega]; exact ofN_add (b := 64) (by omega)
    rw [e1, e2, show j + 16 * (k + 1) = j + 16 + 16 * k by omega]
    rw [← ih (j + 16) _ (by omega) (by simp only [size_wr64']; omega) (by simp only [size_wr64']; omega) h4 h5]
    rfl

theorem shiftOffsF_eq (src dst : ByteArray) (d : Nat) (b : UInt32) (n : Nat) (hn : 0 < n) :
    shiftOffsF src dst d b n = shiftOffs src dst d.toUSize b 1 n.toUSize n := by
  unfold shiftOffsF
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hU := usize_big
    have hs := dst.size.toUSize.toNat_lt_size
    have := shift16_go (src := src) (d := d) (b := b) (n := n) (r := n - 16 * ((n - 1) / 16)) ((n - 1) / 16) 1 dst (by omega) h2 (by omega) (by omega) (by omega)
    rw [show 16 * ((n - 1) / 16) + (n - 16 * ((n - 1) / 16)) = n by omega] at this
    exact this.symm
  · rfl

/-! ## Índices iguais -/

theorem same16_spec {idx : ByteArray} {k : Nat} (hk : 4 * k + 64 < USize.size)
    (h : same16 idx (4 * k).toUSize (rdu64 idx (4 * k).toUSize) = true) : ∀ m < 16, rd32 idx (4 * (k + m)) = rd32 idx (4 * k) := by
  have e : ∀ m : Nat, m ≤ 64 → (4 * k).toUSize + m.toUSize = (4 * k + m).toUSize := fun m _ => ofN_add (by omega)
  have r : ∀ m : Nat, m ≤ 56 → rdu64 idx ((4 * k).toUSize + m.toUSize) = rd64 idx (4 * k + m) := fun m _ => by
    rw [e m (by omega), rdu64_eq, toUSize_toNat (by omega)]
  have r0 : rdu64 idx (4 * k).toUSize = rd64 idx (4 * k) := by rw [rdu64_eq, toUSize_toNat (by omega)]
  unfold same16 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hh : rd32 idx (4 * k + 4) = rd32 idx (4 * k) := by
    rw [← rd64_hi, ← rd64_lo, ← r0]
    apply u32_bits; intro b hb
    rw [lo_bit (rdu64 idx (4 * k).toUSize) hb]
    conv => rhs; rw [h0]
    rw [hi_bit _ hb, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt64.toNat_shiftRight,
      Nat.testBit_shiftRight]
    simp [show ¬ 32 ≤ b by omega]
  have w : ∀ m ≤ 7, rd64 idx (4 * k + 8 * m) = rd64 idx (4 * k) := by
    intro m hm
    rw [← r _ (by omega), ← r0]
    match m, hm with
    | 0, _ => rw [show (8 * 0 : Nat).toUSize = 0 from rfl, USize.add_zero]
    | 1, _ => exact h1.symm
    | 2, _ => exact h2.symm
    | 3, _ => exact h3.symm
    | 4, _ => exact h4.symm
    | 5, _ => exact h5.symm
    | 6, _ => exact h6.symm
    | 7, _ => exact h7.symm
  intro m hm
  rcases Nat.mod_two_eq_zero_or_one m with c | c
  · rw [show 4 * (k + m) = 4 * k + 8 * (m / 2) by omega, ← rd64_lo, w _ (by omega), rd64_lo]
  · rw [show 4 * (k + m) = 4 * k + 8 * (m / 2) + 4 by omega, ← rd64_hi, w _ (by omega), rd64_hi, hh]

theorem dictStrTotal_succ (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) {k : Nat} (hk : 4 * k + 64 < USize.size) (tot : UInt64) (f : Nat) :
    dictStrTotal doffs dn idx k.toUSize tot (f + 1) = if (rd32 idx (4 * k)).toUInt64 < dn then
      dictStrTotal doffs dn idx (k + 1).toUSize (tot + (rdu32 doffs (((rd32 idx (4 * k)).toUInt64.toUSize + 1) <<< 2) -
        rdu32 doffs ((rd32 idx (4 * k)).toUInt64.toUSize <<< 2)).toUInt64) f
      else .error "índice de dicionário fora do intervalo" := by
  rw [dictStrTotal, sh2 (by omega), rdu32_eq, toUSize_toNat (by omega), us_succ (by omega)]

theorem total16_go (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) {n : Nat} (hn : 4 * n + 64 < USize.size) : ∀ (f k : Nat) (tot : UInt64),
    k ≤ n → n - k ≤ f → total16 doffs dn idx k.toUSize n.toUSize tot f = dictStrTotal doffs dn idx k.toUSize tot (n - k) := by
  intro f
  induction f with
  | zero => intro k tot h1 h2; rw [show n - k = 0 by omega]; rfl
  | succ f ih =>
    intro k tot h1 h2
    unfold total16
    by_cases c : k < n
    · rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 c), sh2 (by omega)]
      have ex : (rdu64 idx (4 * k).toUSize).toUInt32 = rd32 idx (4 * k) := by rw [rdu64_eq, toUSize_toNat (by omega), rd64_lo]
      dsimp only
      rw [ex]
      obtain ⟨g, hg⟩ : ∃ g, n - k = g + 1 := ⟨n - k - 1, by omega⟩
      by_cases ci : (rd32 idx (4 * k)).toUInt64 < dn
      · rw [ite_eq_left ci]
        split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨_, h2'⟩, h3⟩ := h
          have h16 : 16 ≤ n - k := by
            have := USize.le_iff_toNat_le.1 (of_decide_eq_true h2')
            rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; omega)),
              toUSize_toNat (by omega), toUSize_toNat (by omega), show (16 : USize).toNat = 16 from toUSize_toNat (n := 16) (by omega)] at this
            exact this
          have hs := same16_spec (by omega) h3
          generalize hL : (rdu32 doffs (((rd32 idx (4 * k)).toUInt64.toUSize + 1) <<< 2) - rdu32 doffs ((rd32 idx (4 * k)).toUInt64.toUSize <<< 2)).toUInt64 = L
          have rep : ∀ m ≤ 16, ∀ (g : Nat) (tot : UInt64), dictStrTotal doffs dn idx k.toUSize tot (m + g) =
              dictStrTotal doffs dn idx (k + m).toUSize (tot + m.toUInt64 * L) g := by
            intro m
            induction m with
            | zero => intro _ g tot; rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.zero_mul, UInt64.add_zero, Nat.zero_add]; rfl
            | succ m ihm =>
              intro hm g tot
              rw [show m + 1 + g = m + (g + 1) by omega, ihm (by omega), dictStrTotal_succ _ _ _ (by omega), hs m (by omega), ite_eq_left ci, hL,
                show (m + 1).toUInt64 = m.toUInt64 + 1 from UInt64.ofNat_add .., UInt64.add_mul, UInt64.one_mul, UInt64.add_assoc]
              rfl
          rw [show k.toUSize + 16 = (k + 16).toUSize from ofN_add (b := 16) (by omega), ih (k + 16) _ (by omega) (by omega),
            show n - k = 16 + (n - (k + 16)) by omega, rep 16 (by omega)]
          rfl
        · rw [us_succ (by omega), ih (k + 1) _ (by omega) (by omega), hg, dictStrTotal_succ _ _ _ (by omega), ite_eq_left ci,
            show n - (k + 1) = g by omega]
      · rw [ite_eq_right ci, hg, dictStrTotal_succ _ _ _ (by omega), ite_eq_right ci]
    · rw [ite_eq_right (by rw [ofN_lt (by omega) (by omega)]; exact c), show n - k = 0 by omega]; rfl

theorem dictTotF_eq (runs : Bool) (doffs : ByteArray) (dn : UInt64) (idx : ByteArray) (pres : Nat) :
    dictTotF runs doffs dn idx pres = dictStrTotal doffs dn idx 0 0 pres := by
  unfold dictTotF
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hU := usize_big
    exact total16_go doffs dn idx (n := pres) (by omega) pres 0 0 (by omega) (by omega)
  · rfl

/-! ## Offsets e dados -/

/-- Os dois buffers têm o mesmo tamanho e os mesmos `o` primeiros bytes. -/
structure Agr (F S : ByteArray) (o : Nat) : Prop where
  size : F.size = S.size
  same : ∀ i < o, gb F i = gb S i

theorem gb_copyBytes {src D : ByteArray} {a o len : Nat} (hs : a + len ≤ src.size) (hz : src.size < USize.size) (hn : o + len ≤ D.size)
    (hu : D.size + 8 < USize.size) {i : Nat} (hi : i < o + len) :
    gb (copyBytes src a.toUSize D o.toUSize len.toUSize) i = if i < o then gb D i else gb src (a + (i - o)) := by
  have hU := usize_big
  have tb := toUSize_toNat (n := o) (by omega)
  have ts := toUSize_toNat (n := a) (by omega)
  have tv := toUSize_toNat (n := len) (by omega)
  have t8 : (o.toUSize + 8).toNat = o + 8 := by
    rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega), toUSize_toNat (by omega)]
  unfold copyBytes
  rw [t8]
  split
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have c1 : len ≤ 8 := by
      have := USize.le_iff_toNat_le.1 c.1; rw [tv, show (8 : USize).toNat = 8 from toUSize_toNat (n := 8) (by omega)] at this
      exact this
    rw [wru64_eq _ _ (by omega) (by rw [tb]; omega), tb, gb_wr64 _ _ _ _ (by omega) (by omega), rdu64_eq, ts]
    by_cases ci : i < o
    · rw [ite_eq_right (by omega), ite_eq_left ci]
    · rw [ite_eq_left (by omega), ite_eq_right ci, rd64_byte _ _ _ (by omega)]
  · rw [tb, ts, tv, gb_copySlice _ _ _ _ _ _ _ hs (by omega)]
    by_cases ci : i < o
    · rw [ite_eq_right (by omega), ite_eq_left ci]
    · rw [ite_eq_left (by omega), ite_eq_right ci]

theorem size_copyB {src D : ByteArray} {a o len : Nat} (hn : o + len ≤ D.size) (hu : D.size + 8 < USize.size) :
    (copyBytes src a.toUSize D o.toUSize len.toUSize).size = D.size :=
  size_copyBytes (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; exact hn)

theorem Agr.copy {F S src : ByteArray} {a o len : Nat} (h : Agr F S o) (hs : a + len ≤ src.size) (hz : src.size < USize.size) (hn : o + len ≤ S.size)
    (hu : S.size + 8 < USize.size) : Agr (copyBytes src a.toUSize F o.toUSize len.toUSize) (copyBytes src a.toUSize S o.toUSize len.toUSize) (o + len) where
  size := by rw [size_copyB (by rw [h.size]; exact hn) (by rw [h.size]; exact hu), size_copyB hn hu]; exact h.size
  same i hi := by
    rw [gb_copyBytes hs hz (by rw [h.size]; exact hn) (by rw [h.size]; exact hu) hi, gb_copyBytes hs hz hn hu hi]
    by_cases c : i < o
    · rw [ite_eq_left c, ite_eq_left c]; exact h.same i c
    · rw [ite_eq_right c, ite_eq_right c]

theorem repCopy_agr {src : ByteArray} {a len : Nat} (hs : a + len ≤ src.size) (hz : src.size < USize.size) : ∀ (m o : Nat) (F S : ByteArray), Agr F S o →
    o + m * len ≤ S.size → S.size + 8 < USize.size →
    Agr (repCopy src a.toUSize len.toUSize F o.toUSize m) (repCopy src a.toUSize len.toUSize S o.toUSize m) (o + m * len) := by
  intro m
  induction m with
  | zero => intro o F S h _ _; rw [Nat.zero_mul, Nat.add_zero]; exact h
  | succ m ih =>
    intro o F S h hn hu
    rw [Nat.succ_mul] at hn
    unfold repCopy
    rw [ofN_add (by omega), show o + (m + 1) * len = o + len + m * len by rw [Nat.succ_mul]; omega]
    exact ih _ _ _ (h.copy hs hz (by omega) hu) (by rw [size_copyB (by omega) hu]; omega) (by rw [size_copyB (by omega) hu]; exact hu)

theorem size_repCopy {src : ByteArray} {a len : Nat} : ∀ (m o : Nat) (S : ByteArray), o + m * len ≤ S.size → S.size + 8 < USize.size →
    (repCopy src a.toUSize len.toUSize S o.toUSize m).size = S.size := by
  intro m
  induction m with
  | zero => intro o S _ _; rfl
  | succ m ih =>
    intro o S hn hu
    rw [Nat.succ_mul] at hn
    unfold repCopy
    have z := size_copyB (src := src) (a := a) (D := S) (o := o) (len := len) (by omega) hu
    rw [ofN_add (by omega), ih _ _ (by omega) (by omega), z]

/-- Um byte repetido `m` vezes. -/
theorem gb_repCopy_one {src : ByteArray} {a : Nat} (hs : a + 1 ≤ src.size) (hz : src.size < USize.size) : ∀ (m o : Nat) (S : ByteArray),
    o + m ≤ S.size → S.size + 8 < USize.size → ∀ i < o + m, gb (repCopy src a.toUSize 1 S o.toUSize m) i = if i < o then gb S i else gb src a := by
  intro m
  induction m with
  | zero => intro o S _ _ i hi; rw [ite_eq_left (by omega)]; rfl
  | succ m ih =>
    intro o S hn hu i hi
    have z := size_copyB (src := src) (a := a) (D := S) (o := o) (len := 1) (by omega) hu
    have g := gb_copyBytes (i := i) (o := o) (len := 1) hs hz (D := S) (by omega) hu
    unfold repCopy
    rw [show o.toUSize + 1 = (o + 1).toUSize from ofN_add (b := 1) (by omega)]
    refine (ih (o + 1) _ (by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, z]; omega) (by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, z]; exact hu) i (by omega)).trans ?_
    by_cases c : i < o
    · rw [ite_eq_left (by omega), ite_eq_left c]; exact (g (by omega)).trans (ite_eq_left c)
    · by_cases c' : i < o + 1
      · rw [ite_eq_left c', ite_eq_right c]
        exact (g c').trans ((ite_eq_right c).trans (by rw [show a + (i - o) = a by omega]))
      · rw [ite_eq_right c', ite_eq_right c]

theorem splat_byt (x : UInt8) (k : Nat) (hk : k < 8) : byt (x.toUInt64 * 0x0101010101010101) k = x := by
  have : ∀ (n : Fin 256) (k : Fin 8), byt (n.val.toUInt8.toUInt64 * 0x0101010101010101) k.val = n.val.toUInt8 := by decide +kernel
  have h := this ⟨x.toNat, x.toNat_lt⟩ ⟨k, hk⟩
  simpa using h

theorem Agr.splat {F S src : ByteArray} {a o : Nat} (h : Agr F S o) (hs : a + 1 ≤ src.size) (hz : src.size < USize.size) (hn : o + 16 ≤ S.size)
    (hu : S.size + 8 < USize.size) :
    let w := (gbu src a.toUSize).toUInt64 * 0x0101010101010101
    Agr (wru64 (wru64 F o.toUSize w) (o.toUSize + 8) w) (repCopy src a.toUSize 1 S o.toUSize 16) (o + 16) := by
  intro w
  have hF := h.size
  have hg : ∀ k < 8, byt w k = gb src a := fun k hk => by
    show byt ((gbu src a.toUSize).toUInt64 * _) k = _
    rw [splat_byt _ _ hk, gbu_eq _ hz, toUSize_toNat (by omega)]
  have e8 : o.toUSize + 8 = (o + 8).toUSize := ofN_add (b := 8) (by omega)
  rw [e8, wru64_eq (a := F) _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega)]
  have z := size_wr64 F o w
  rw [wru64_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega)]
  have zN := size_repCopy (src := src) (a := a) (len := 1) 16 o S (by omega) hu
  refine ⟨by rw [size_wr64, z, hF]; exact zN.symm, fun i hi => ?_⟩
  rw [gb_repCopy_one hs hz 16 o S hn hu i hi, gb_wr64 _ _ _ _ (by omega) (by omega), gb_wr64 _ _ _ _ (by omega) (by omega)]
  by_cases c : i < o
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c]; exact h.same i c
  · rw [ite_eq_right c]
    by_cases c' : i < o + 8
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact hg _ (by omega)
    · rw [ite_eq_left (by omega)]; exact hg _ (by omega)

/-- Os offsets do fim de `m` linhas seguidas, todas com `len` bytes. -/
def offsRep (offs : ByteArray) (r o len : Nat) : Nat → ByteArray
  | 0 => offs
  | m + 1 => offsRep (wru32 offs (4 * (r + 1)).toUSize (o + len).toUInt32) (r + 1) (o + len) len m

theorem size_offsRep (len : Nat) : ∀ (m r o : Nat) (offs : ByteArray), (offsRep offs r o len m).size = offs.size := by
  intro m
  induction m with
  | zero => intro r o offs; rfl
  | succ m ih => intro r o offs; unfold offsRep; rw [ih, size_wru32]

/-- A palavra com os offsets `a` e `b`. -/
theorem pair_lo {v : UInt64} {a b : Nat} (hv : v.toNat = a + b * 2 ^ 32) : v.toUInt32 = a.toUInt32 := by
  apply UInt32.toNat_inj.1; rw [UInt64.toNat_toUInt32, hv]; simp

theorem pair_hi {v : UInt64} {a b : Nat} (hv : v.toNat = a + b * 2 ^ 32) (ha : a < 2 ^ 32) : (v >>> 32).toUInt32 = b.toUInt32 := by
  apply UInt32.toNat_inj.1
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hv, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha]; simp

theorem offsRep_two {offs : ByteArray} {r o len m : Nat} {v : UInt64} (hv : v.toNat = (o + len) + (o + len + len) * 2 ^ 32) (ho : o + len < 2 ^ 32)
    (hs : offs.size < USize.size) (h : 4 * (r + 1) + 8 ≤ offs.size) :
    offsRep offs r o len (m + 2) = offsRep (wru64 offs (4 * (r + 1)).toUSize v) (r + 2) (o + len + len) len m := by
  rw [wr64_split v hs h, pair_lo hv, pair_hi hv ho]; rfl

theorem offsRep_words {offs : ByteArray} {r o len : Nat} (hs : offs.size + 64 < USize.size) (h : 4 * (r + 1) + 64 ≤ offs.size)
    (ho : o + 16 * len < 2 ^ 31) {v0 v1 v2 v3 v4 v5 v6 v7 : UInt64}
    (h0 : v0.toNat = (o + 2 * 0 * len + len) + (o + 2 * 0 * len + len + len) * 2 ^ 32)
    (h1 : v1.toNat = (o + 2 * 1 * len + len) + (o + 2 * 1 * len + len + len) * 2 ^ 32)
    (h2 : v2.toNat = (o + 2 * 2 * len + len) + (o + 2 * 2 * len + len + len) * 2 ^ 32)
    (h3 : v3.toNat = (o + 2 * 3 * len + len) + (o + 2 * 3 * len + len + len) * 2 ^ 32)
    (h4 : v4.toNat = (o + 2 * 4 * len + len) + (o + 2 * 4 * len + len + len) * 2 ^ 32)
    (h5 : v5.toNat = (o + 2 * 5 * len + len) + (o + 2 * 5 * len + len + len) * 2 ^ 32)
    (h6 : v6.toNat = (o + 2 * 6 * len + len) + (o + 2 * 6 * len + len + len) * 2 ^ 32)
    (h7 : v7.toNat = (o + 2 * 7 * len + len) + (o + 2 * 7 * len + len + len) * 2 ^ 32) :
    wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 (wru64 offs (4 * (r + 1)).toUSize v0) (4 * (r + 1) + 8).toUSize v1) (4 * (r + 1) + 16).toUSize v2)
      (4 * (r + 1) + 24).toUSize v3) (4 * (r + 1) + 32).toUSize v4) (4 * (r + 1) + 40).toUSize v5) (4 * (r + 1) + 48).toUSize v6)
      (4 * (r + 1) + 56).toUSize v7 = offsRep offs r o len 16 := by
  have S : ∀ (i m : Nat) (a : ByteArray) (w : UInt64), i ≤ 7 → a.size = offs.size → w.toNat = (o + 2 * i * len + len) + (o + 2 * i * len + len + len) * 2 ^ 32 →
      offsRep a (r + 2 * i) (o + 2 * i * len) len (m + 2) = offsRep (wru64 a (4 * (r + 1) + 8 * i).toUSize w) (r + 2 * (i + 1)) (o + 2 * (i + 1) * len) len m := by
    intro i m a w hi ha hw
    have h3 : 2 * i * len = 2 * (i * len) := Nat.mul_assoc ..
    have h5 : (i + 1) * len = i * len + len := Nat.succ_mul ..
    have h4 : 2 * (i + 1) * len = 2 * (i * len) + len + len := by rw [Nat.mul_assoc, h5]; omega
    have h1 : i * len ≤ 7 * len := Nat.mul_le_mul_right _ hi
    rw [offsRep_two hw (by omega) (by omega) (by omega), h4, h3, show 4 * (r + 2 * i + 1) = 4 * (r + 1) + 8 * i by omega,
      show r + 2 * i + 2 = r + 2 * (i + 1) by omega]
    congr 1; omega
  have s0 := S 0 14 offs v0 (by omega) rfl h0
  have s1 := S 1 12 _ v1 (by omega) (size_wr64' offs (4 * (r + 1)).toUSize v0) h1
  have s2 := S 2 10 _ v2 (by omega) ((size_wr64' _ (4 * (r + 1) + 8).toUSize v1).trans (size_wr64' offs (4 * (r + 1)).toUSize v0)) h2
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at s0 s1 s2
  rw [s0, s1, s2]
  have s3 := S 3 8 (wru64 (wru64 (wru64 offs (4 * (r + 1)).toUSize v0) (4 * (r + 1) + 8).toUSize v1) (4 * (r + 1) + 16).toUSize v2) v3 (by omega) (by simp only [size_wr64']) h3
  simp only [Nat.reduceMul, Nat.reduceAdd] at s3
  rw [s3]
  have s4 := fun a ha => S 4 6 a v4 (by omega) ha h4
  have s5 := fun a ha => S 5 4 a v5 (by omega) ha h5
  have s6 := fun a ha => S 6 2 a v6 (by omega) ha h6
  have s7 := fun a ha => S 7 0 a v7 (by omega) ha h7
  simp only [Nat.reduceMul, Nat.reduceAdd] at s4 s5 s6 s7
  rw [s4 _ (by simp only [size_wr64']), s5 _ (by simp only [size_wr64']), s6 _ (by simp only [size_wr64']), s7 _ (by simp only [size_wr64'])]
  rfl

theorem offsRep_sixteen {offs : ByteArray} {r o len : Nat} (hs : offs.size + 64 < USize.size) (h : 4 * (r + 1) + 64 ≤ offs.size) (hl : len < 2 ^ 16)
    (ho : o + 16 * len < 2 ^ 31) :
    let l := len.toUSize.toUInt64
    let t := l * 0x200000002
    let v := (o.toUSize.toUInt64 + l) + ((o.toUSize.toUInt64 + 2 * l) <<< 32)
    wr8x64 offs ((r.toUSize + 1) <<< 2) v (v + t) (v + 2 * t) (v + 3 * t) (v + 4 * t) (v + 5 * t) (v + 6 * t) (v + 7 * t) = offsRep offs r o len 16 := by
  intro l t v
  have hU := usize_big
  have tl : l.toNat = len := by show len.toUSize.toUInt64.toNat = _; rw [USize.toNat_toUInt64, toUSize_toNat (by omega)]
  have to : o.toUSize.toUInt64.toNat = o := by rw [USize.toNat_toUInt64, toUSize_toNat (by omega)]
  have tt : t.toNat = len * 0x200000002 := by
    show (l * _).toNat = _; rw [UInt64.toNat_mul, tl]; exact Nat.mod_eq_of_lt (by show len * 0x200000002 < _; omega)
  have t2l : (2 * l).toNat = 2 * len := by rw [UInt64.toNat_mul, tl]; exact Nat.mod_eq_of_lt (by show 2 * len < _; omega)
  have tv : v.toNat = (o + len) + (o + 2 * len) * 2 ^ 32 := by
    show ((o.toUSize.toUInt64 + l) + ((o.toUSize.toUInt64 + 2 * l) <<< 32)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add, t2l, to, tl, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
    omega
  have tm : ∀ (c : UInt64) (i : Nat), c.toNat = i → i ≤ 7 → (v + c * t).toNat = (o + 2 * i * len + len) + (o + 2 * i * len + len + len) * 2 ^ 32 := by
    intro c i hc hi
    have h1 : i * len ≤ 7 * len := Nat.mul_le_mul_right _ hi
    have h2 : i * (len * 0x200000002) = i * len * 0x200000002 := (Nat.mul_assoc ..).symm
    have h3 : 2 * i * len = 2 * (i * len) := Nat.mul_assoc ..
    rw [UInt64.toNat_add, UInt64.toNat_mul, hc, tt, tv, h2, h3]
    generalize i * len = z at *
    omega
  have t1 : (v + t).toNat = (o + 2 * 1 * len + len) + (o + 2 * 1 * len + len + len) * 2 ^ 32 := by have := tm 1 1 rfl (by omega); rw [UInt64.one_mul] at this; exact this
  have tv' : v.toNat = (o + 2 * 0 * len + len) + (o + 2 * 0 * len + len + len) * 2 ^ 32 := by rw [tv]; omega
  rw [us_succ (by omega), sh2 (by omega), wr8x64_at _ (by omega)]
  exact offsRep_words hs h ho tv' t1 (tm 2 2 rfl (by omega)) (tm 3 3 rfl (by omega)) (tm 4 4 rfl (by omega)) (tm 5 5 rfl (by omega))
    (tm 6 6 rfl (by omega)) (tm 7 7 rfl (by omega))

/-! ## As linhas da página -/

section
variable {doffs ddata idx valid : ByteArray} {n T : Nat}

/-- Uma linha de `dictStrs`, com o índice `x`, sem nulos. -/
theorem dictStrs_one {R O : Nat} {x : UInt32} {a len : Nat} (hn : 4 * n + 64 < USize.size) (hR : R < n) (hO : O + len < USize.size)
    (hx : rd32 idx (4 * R) = x) (ha : (rdu32 doffs (x.toUSize <<< 2)).toUSize = a.toUSize)
    (hl : (rdu32 doffs ((x.toUSize + 1) <<< 2)).toUSize - (rdu32 doffs (x.toUSize <<< 2)).toUSize = len.toUSize) (offs S : ByteArray) (g : Nat) :
    dictStrs doffs ddata idx valid true R.toUSize R.toUSize n.toUSize O.toUSize offs S (g + 1) =
      dictStrs doffs ddata idx valid true (R + 1).toUSize (R + 1).toUSize n.toUSize (O + len).toUSize
        (wru32 offs (4 * (R + 1)).toUSize (O + len).toUInt32) (copyBytes ddata a.toUSize S O.toUSize len.toUSize) g := by
  have hU := usize_big
  rw [dictStrs, ite_eq_left ((ofN_lt (by omega) (by omega)).2 hR), Bool.true_or, ite_eq_left rfl]
  dsimp only
  have e : (O + len).toUSize.toUInt32 = (O + len).toUInt32 := by
    apply UInt32.toNat_inj.1; rw [USize.toNat_toUInt32, toUSize_toNat hO]; simp
  rw [sh2 (by omega), rdu32_eq idx, toUSize_toNat (n := 4 * R) (by omega), hx, hl, ha, us_succ (by omega), sh2 (by omega), ofN_add hO, e]

theorem dictStrs_rep {x : UInt32} {a len : Nat} (hn : 4 * n + 64 < USize.size)
    (ha : (rdu32 doffs (x.toUSize <<< 2)).toUSize = a.toUSize)
    (hl : (rdu32 doffs ((x.toUSize + 1) <<< 2)).toUSize - (rdu32 doffs (x.toUSize <<< 2)).toUSize = len.toUSize) (g : Nat) :
    ∀ (m R O : Nat) (offs S : ByteArray), R + m ≤ n → O + m * len < USize.size → (∀ i < m, rd32 idx (4 * (R + i)) = x) →
    dictStrs doffs ddata idx valid true R.toUSize R.toUSize n.toUSize O.toUSize offs S (m + g) =
      dictStrs doffs ddata idx valid true (R + m).toUSize (R + m).toUSize n.toUSize (O + m * len).toUSize
        (offsRep offs R O len m) (repCopy ddata a.toUSize len.toUSize S O.toUSize m) g := by
  intro m
  induction m with
  | zero => intro R O offs S _ _ _; simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero]; rfl
  | succ m ih =>
    intro R O offs S h1 h2 h3
    rw [Nat.succ_mul] at h2
    rw [show m + 1 + g = m + g + 1 by omega, dictStrs_one (R := R) (O := O) (len := len) hn (by omega) (by omega) (h3 0 (by omega)) ha hl,
      ih (R + 1) (O + len) _ _ (by omega) (by omega) (fun i hi => by rw [show R + 1 + i = R + (i + 1) by omega]; exact h3 _ (by omega)),
      show R + 1 + m = R + (m + 1) by omega, show O + len + m * len = O + (m + 1) * len by rw [Nat.succ_mul]; omega]
    rw [show repCopy ddata a.toUSize len.toUSize S O.toUSize (m + 1) = repCopy ddata a.toUSize len.toUSize (copyBytes ddata a.toUSize S O.toUSize len.toUSize)
      (O.toUSize + len.toUSize) m from rfl, ofN_add (a := O) (b := len) (by omega)]
    rfl

/-- **O laço com atalho:** quando termina, deu o mesmo que `dictStrs`. `S` é o buffer de `dictStrs`, igual até o byte `O`. -/
theorem dictRuns_go (hn : n < 2 ^ 28) (hT : T < 2 ^ 31) (hz : ddata.size < USize.size) : ∀ (f R O : Nat) (offs F S : ByteArray) (res : ByteArray × ByteArray),
    R ≤ n → offs.size = 4 * (n + 1) → S.size = T → O ≤ T → Agr F S O →
    dictRuns doffs ddata idx R.toUSize n.toUSize O.toUSize offs F f = some res →
    dictStrs doffs ddata idx valid true R.toUSize R.toUSize n.toUSize O.toUSize offs S (n - R) = res := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro R O offs F S res _ _ _ _ _ h; cases h
  | succ f ih =>
    intro R O offs F S res hR hof hS hO hA h
    have hF := hA.size
    have tF : F.usize.toNat = T := by rw [usize_toNat _ (by omega)]; omega
    have tO := toUSize_toNat (n := O) (by omega)
    unfold dictRuns at h
    by_cases c : R < n
    · rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 c), sh2 (by omega)] at h
      have ex : (rdu64 idx (4 * R).toUSize).toUInt32 = rd32 idx (4 * R) := by rw [rdu64_eq, toUSize_toNat (by omega), rd64_lo]
      dsimp only at h
      rw [ex] at h
      generalize hx : rd32 idx (4 * R) = x at h
      have hA' := (rdu32 doffs (x.toUSize <<< 2)).toUSize.toNat_lt_size
      obtain ⟨a, ha, hao⟩ : ∃ a : Nat, (rdu32 doffs (x.toUSize <<< 2)).toUSize = a.toUSize ∧ a < USize.size := ⟨_, by simp, hA'⟩
      have hZ' := (rdu32 doffs ((x.toUSize + 1) <<< 2)).toUSize.toNat_lt_size
      obtain ⟨z, hz', hzo⟩ : ∃ z : Nat, (rdu32 doffs ((x.toUSize + 1) <<< 2)).toUSize = z.toUSize ∧ z < USize.size := ⟨_, by simp, hZ'⟩
      rw [ha, hz'] at h
      by_cases g : (decide (a.toUSize ≤ z.toUSize) && decide (z.toUSize ≤ ddata.usize)) = true
      · rw [ite_eq_left g] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        have g1 := (ofN_le hao hzo).1 g.1
        have g2 := USize.le_iff_toNat_le.1 g.2
        rw [usize_toNat _ hz, toUSize_toNat hzo] at g2
        obtain ⟨len, hlen⟩ : ∃ len, len = z - a := ⟨_, rfl⟩
        have el : z.toUSize - a.toUSize = len.toUSize := by
          apply USize.toNat_inj.1
          rw [USize.toNat_sub_of_le _ _ g.1, toUSize_toNat hzo, toUSize_toNat hao, toUSize_toNat (by omega), hlen]
        rw [el] at h
        have hl : (rdu32 doffs ((x.toUSize + 1) <<< 2)).toUSize - (rdu32 doffs (x.toUSize <<< 2)).toUSize = len.toUSize := by rw [ha, hz', el]
        have tl := toUSize_toNat (n := len) (by omega)
        split at h
        · rename_i q
          simp only [Bool.and_eq_true, decide_eq_true_eq] at q
          obtain ⟨⟨⟨⟨⟨_, q2⟩, q3⟩, q4⟩, q5⟩, _⟩ := q
          have h16 : 16 ≤ n - R := by
            have := USize.le_iff_toNat_le.1 q2
            rw [USize.toNat_sub_of_le _ _ ((ofN_le (by omega) (by omega)).2 (by omega)),
              toUSize_toNat (by omega), toUSize_toNat (by omega), show (16 : USize).toNat = 16 from toUSize_toNat (n := 16) (by omega)] at this
            exact this
          have q4' : len < 65536 := by
            have := USize.lt_iff_toNat_lt.1 q4
            rw [tl, show (65536 : USize).toNat = 65536 from toUSize_toNat (n := 65536) (by omega)] at this; exact this
          have e16 : O.toUSize + 16 * len.toUSize = (O + 16 * len).toUSize := by
            rw [← ofN_add (by omega)]; congr 1
            apply USize.toNat_inj.1
            rw [USize.toNat_mul, tl, toUSize_toNat (by omega), show (16 : USize).toNat = 16 from toUSize_toNat (n := 16) (by omega)]
            exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
          have q5' : O + 16 * len ≤ T := by
            have := USize.le_iff_toNat_le.1 q5; rw [e16, tF, toUSize_toNat (by omega)] at this; exact this
          have hs := same16_spec (by omega) q3
          rw [hx] at hs
          rw [show n - R = 16 + (n - (R + 16)) by omega, dictStrs_rep (by omega) ha hl _ 16 R O offs S (by omega) (by omega) hs]
          rw [e16, show R.toUSize + 16 = (R + 16).toUSize from ofN_add (b := 16) (by omega),
            offsRep_sixteen (r := R) (o := O) (len := len) (by omega) (by omega) (by omega) (by omega)] at h
          refine ih (R + 16) (O + 16 * len) _ _ _ res (by omega) (by rw [size_offsRep]; exact hof) (by rw [size_repCopy _ _ _ (by omega) (by omega)]; exact hS) q5' ?_ h
          split
          · rename_i l1
            have l1' : len = 1 := by
              have := congrArg USize.toNat (beq_iff_eq.1 l1)
              rw [tl, show (1 : USize).toNat = 1 from toUSize_toNat (n := 1) (by omega)] at this; exact this
            rw [l1']
            exact hA.splat (by omega) hz (by omega) (by omega)
          · exact repCopy_agr (by omega) hz 16 O F S hA (by omega) (by omega)
        · split at h
          · rename_i q
            have q' : O + len ≤ T := by
              have := USize.le_iff_toNat_le.1 q
              rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [tF, tO]; exact hO)), tF, tO, tl] at this; omega
            have e : (O + len).toUSize.toUInt32 = (O + len).toUInt32 := by
              apply UInt32.toNat_inj.1; rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; simp
            rw [us_succ (by omega), sh2 (by omega), ofN_add (by omega), e] at h
            rw [show n - R = n - (R + 1) + 1 by omega, dictStrs_one (by omega) c (by omega) hx ha hl]
            exact ih (R + 1) (O + len) _ _ _ res (by omega) (by rw [size_wru32]; exact hof) (by rw [size_copyB (by omega) (by omega)]; exact hS) q'
              (hA.copy (by omega) hz (by omega) (by omega)) h
          · cases h
      · rw [ite_eq_right g] at h; cases h
    · rw [ite_eq_right (by rw [ofN_lt (by omega) (by omega)]; exact c)] at h
      split at h
      · rename_i q
        have q' : O = T := by
          have := congrArg USize.toNat (beq_iff_eq.1 q); rw [tF, tO] at this; exact this
        cases h
        rw [show n - R = 0 by omega]
        show (offs, S) = (offs, F)
        rw [ext_gb hF fun i => ?_]
        by_cases ci : i < O
        · exact hA.same i ci
        · unfold gb; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      · cases h
end

theorem dictStrsF_eq (runs : Bool) (doffs ddata idx valid : ByteArray) (dense : Bool) (n tot : Nat) :
    dictStrsF runs doffs ddata idx valid dense n tot =
      dictStrs doffs ddata idx valid dense 0 0 n.toUSize 0 (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate tot 0) n := by
  unfold dictStrsF
  split
  · rename_i r h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
      obtain ⟨⟨⟨⟨_, rfl⟩, c2⟩, c3⟩, c4⟩ := c
      have := ddata.size.toUSize.toNat_lt_size
      exact (dictRuns_go (T := tot) (by omega) (by omega) (by omega) (n + 1) 0 0 _ _ _ r (by omega) (Buf.size_replicate ..) (Buf.size_replicate ..)
        (by omega) ⟨rfl, fun _ _ => rfl⟩ h).symm
    · cases h
  · rfl

end Tabulean.Parquet
