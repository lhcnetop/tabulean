import Tabulean.Proof.ParquetNulls
import Tabulean.IO.Snappy

/-! # Snappy: descomprimir o que o compressor gravou

O formato vira uma relação (`Enc`): uma sequência de literais e cópias que codifica um texto a partir de uma
posição. O descompressor desfaz qualquer codificação (`loop_enc`), e o que o compressor escreve é uma
(`compressLoop_spec`, em `ParquetSnappy`). -/

namespace Tabulean.IO.Snappy
open Tabulean.Parquet Tabulean.IO.K

/-! ## Índices `USize` sem estouro -/

theorem ofN_add {a b : Nat} (h : a + b < USize.size) : a.toUSize + b.toUSize = (a + b).toUSize := by
  apply USize.toNat_inj.1
  rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; exact h), toUSize_toNat (by omega),
    toUSize_toNat (by omega), toUSize_toNat h]

theorem ofN_sub {a b : Nat} (h : b ≤ a) (ha : a < USize.size) : a.toUSize - b.toUSize = (a - b).toUSize := by
  apply USize.toNat_inj.1
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, toUSize_toNat (by omega), toUSize_toNat ha]; exact h), toUSize_toNat ha,
    toUSize_toNat (by omega), toUSize_toNat (by omega)]

theorem ofN_lt {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : a.toUSize < b.toUSize ↔ a < b := by
  rw [USize.lt_iff_toNat_lt, toUSize_toNat ha, toUSize_toNat hb]

theorem ofN_le {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : a.toUSize ≤ b.toUSize ↔ a ≤ b := by
  rw [USize.le_iff_toNat_le, toUSize_toNat ha, toUSize_toNat hb]

theorem ofN_beq {a b : Nat} (ha : a < USize.size) (hb : b < USize.size) : (a.toUSize == b.toUSize) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  rw [← USize.toNat_inj, toUSize_toNat ha, toUSize_toNat hb]

/-! ## Copiar dentro da saída -/

/-- Os `k` primeiros bytes de `out` são os de `s`. -/
def Good (s out : ByteArray) (k : Nat) : Prop := ∀ i < k, gb out i = gb s i

theorem size_wr64' (a : ByteArray) (i : USize) (v : UInt64) : (wru64 a i v).size = a.size := by
  unfold wru64; split
  · exact W64.size_uset ..
  · rfl

/-- Byte `t` de `s` a distância `off` se repete em `[o + lo, o + len)`. -/
def Per (s : ByteArray) (o off lo len : Nat) : Prop := ∀ m, lo ≤ m → m < len → gb s (o + m) = gb s (o + m - off)

theorem go1_spec {s : ByteArray} {o off len n : Nat} (hn : n + 16 < USize.size) (hl : o + len ≤ n) (hoff : 0 < off) :
    ∀ (f j : Nat) (out : ByteArray), out.size = n → j ≤ len → len ≤ j + f → off ≤ o + j → Per s o off j len → Good s out (min (o + j) (o + len)) →
      let r := lzCopyU.go1 out o.toUSize off.toUSize j.toUSize len.toUSize f
      r.size = n ∧ Good s r (o + len) := by
  intro f
  induction f with
  | zero => intro j out hz _ hf _ _ hG; exact ⟨hz, by rwa [show min (o + j) (o + len) = o + len by omega] at hG⟩
  | succ f ih =>
    intro j out hz hjl hf ho hP hG
    dsimp only
    unfold lzCopyU.go1
    by_cases hj : j < len
    · have c1 : j.toUSize < len.toUSize := (ofN_lt (by omega) (by omega)).2 hj
      have e1 : j.toUSize + 1 = (j + 1).toUSize := ofN_add (b := 1) (by omega)
      rw [show min (o + j) (o + len) = o + j by omega] at hG
      simp only [c1, ↓reduceIte]
      rw [e1, ofN_add (by omega), ofN_sub ho (by omega), gbu_eq _ (by omega), wru8_eq _ _ (by omega), toUSize_toNat (by omega),
        toUSize_toNat (by omega)]
      refine ih (j + 1) _ (by rw [size_wr8]; exact hz) (by omega) (by omega) (by omega) (fun m h1 h2 => hP m (by omega) h2) ?_
      intro i hi
      rw [gb_wr8 _ _ _ _ (by omega)]
      split
      · rename_i h; subst h
        rw [hP j (Nat.le_refl _) hj]; exact hG _ (by omega)
      · exact hG i (by omega)
    · have c1 : ¬ j.toUSize < len.toUSize := fun h => hj ((ofN_lt (by omega) (by omega)).1 h)
      simp only [c1, ↓reduceIte]
      rw [show min (o + j) (o + len) = o + len by omega] at hG
      exact ⟨hz, hG⟩

theorem go8_spec {s : ByteArray} {o off len n : Nat} (hn : n + 16 < USize.size) (hl : o + len ≤ n) (hoff : 8 ≤ off) :
    ∀ (f j : Nat) (out : ByteArray), out.size = n → j ≤ len + 8 → len < j + 8 * f → (j < len → off ≤ o + j) → Per s o off j len →
      Good s out (min (o + j) (o + len)) →
      let r := lzCopyU.go8 out o.toUSize off.toUSize j.toUSize len.toUSize f
      r.size = n ∧ Good s r (o + len) := by
  intro f
  induction f with
  | zero => intro j out hz _ hf _ _ hG; exact ⟨hz, by rwa [show min (o + j) (o + len) = o + len by omega] at hG⟩
  | succ f ih =>
    intro j out hz hjl hf ho hP hG
    dsimp only
    unfold lzCopyU.go8
    by_cases hj : j < len
    · have c1 : j.toUSize < len.toUSize := (ofN_lt (by omega) (by omega)).2 hj
      have e8 : ∀ a, a + 8 < USize.size → a.toUSize + 8 = (a + 8).toUSize := fun a h => ofN_add (b := 8) h
      have hG' := hG
      rw [show min (o + j) (o + len) = o + j by omega] at hG'
      simp only [c1, ↓reduceIte]
      rw [ofN_add (by omega), e8 _ (by omega), toUSize_toNat (by omega), hz]
      by_cases h8 : o + j + 8 ≤ n
      · simp only [h8, ↓reduceIte]
        rw [e8 _ (by omega), ofN_sub (ho hj) (by omega), rdu64_eq, wru64_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega),
          toUSize_toNat (by omega), toUSize_toNat (by omega)]
        refine ih (j + 8) _ (by rw [size_wr64]; exact hz) (by omega) (by omega) (by omega) (fun m h1 h2 => hP m (by omega) h2) ?_
        intro i hi
        rw [gb_mv64 _ _ _ _ _ (by omega) (by omega)]
        split
        · rw [hG' _ (by omega)]
          have := hP (i - o) (by omega) (by omega)
          rw [show o + (i - o) = i by omega] at this
          rw [this]; congr 1; omega
        · exact hG' i (by omega)
      · simp only [h8, ↓reduceIte]
        exact go1_spec hn hl (by omega) 8 j out hz (by omega) (by omega) (ho hj) hP hG
    · have c1 : ¬ j.toUSize < len.toUSize := fun h => hj ((ofN_lt (by omega) (by omega)).1 h)
      simp only [c1, ↓reduceIte]
      rw [show min (o + j) (o + len) = o + len by omega] at hG
      exact ⟨hz, hG⟩

/-- Repetir a cada `off` implica repetir a cada múltiplo de `off`. -/
theorem Per.mul {s : ByteArray} {o off len : Nat} (hoff : 0 < off) (hP : Per s o off 0 len) : ∀ k, 0 < k →
    Per s o (off * k) (off * k - off) len := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ m h1 h2
    rw [Nat.mul_succ] at h1 ⊢
    by_cases hk : k = 0
    · subst hk; simpa using hP m (by omega) h2
    · have h3 := Nat.le_mul_of_pos_right off (show 0 < k by omega)
      have h4 := ih (by omega) (m - off) (by omega) (by omega)
      rw [hP m (by omega) h2, show o + m - off = o + (m - off) by omega, h4]; congr 1; omega

/-- A cópia LZ77 continua a saída: se `s` se repete a cada `off` nos próximos `len` bytes, a saída passa a ter `o + len`
bytes certos. Os que vêm depois podem mudar. -/
theorem lzCopyU_spec {s out : ByteArray} {o off len n : Nat} (hn : n + 16 < USize.size) (hl : o + len ≤ n) (hoff : 0 < off)
    (ho : off ≤ o) (hz : out.size = n) (hP : Per s o off 0 len) (hG : Good s out o) :
    (lzCopyU out o.toUSize off.toUSize len.toUSize).size = n ∧ Good s (lzCopyU out o.toUSize off.toUSize len.toUSize) (o + len) := by
  have hU := usize_big
  unfold lzCopyU
  have c8 : off.toUSize ≥ 8 ↔ 8 ≤ off := ofN_le (a := 8) (by omega) (by omega)
  have tl : len.toUSize.toNat = len := toUSize_toNat (by omega)
  rw [tl]
  by_cases h : 8 ≤ off
  · simp only [c8, h, ↓reduceIte]
    exact go8_spec hn hl h (len / 8 + 2) 0 out hz (by omega) (by omega) (by omega) hP (by rwa [show min (o + 0) (o + len) = o by omega])
  · simp only [c8, h, ↓reduceIte]
    have hk : 8 ≤ off * ((7 + off) / off) ∧ off * ((7 + off) / off) ≤ off + 7 ∧ 0 < (7 + off) / off := by
      have h1 := Nat.div_add_mod (7 + off) off
      have h2 := Nat.mod_lt (7 + off) hoff
      exact ⟨by omega, by omega, Nat.div_pos (by omega) hoff⟩
    obtain ⟨d, hd⟩ : ∃ d, d = off * ((7 + off) / off) := ⟨_, rfl⟩
    have e1 : off.toUSize * ((8 + off.toUSize - 1) / off.toUSize) = d.toUSize := by
      apply USize.toNat_inj.1
      have a1 : (8 + off.toUSize - 1).toNat = 7 + off := by
        rw [show (8 : USize) + off.toUSize = (8 + off).toUSize from ofN_add (a := 8) (by omega),
          show (8 + off).toUSize - 1 = (8 + off - 1).toUSize from ofN_sub (b := 1) (by omega) (by omega), toUSize_toNat (by omega)]; omega
      have a2 : ((8 + off.toUSize - 1) / off.toUSize).toNat = (7 + off) / off := by
        rw [USize.toNat_div, a1, toUSize_toNat (by omega)]
      rw [usize_toNat_mul_lt _ _ (by rw [a2, toUSize_toNat (by omega)]; omega), a2, toUSize_toNat (by omega), toUSize_toNat (by omega), hd]
    have e2 : min len.toUSize (d.toUSize - off.toUSize) = (min len (d - off)).toUSize := by
      rw [ofN_sub (by omega) (by omega)]
      apply USize.toNat_inj.1
      rw [toUSize_toNat (by omega)]
      show (if _ ≤ _ then _ else _ : USize).toNat = _
      split
      · rename_i h; rw [ofN_le (by omega) (by omega)] at h; rw [tl]; omega
      · rename_i h; rw [ofN_le (by omega) (by omega)] at h; rw [toUSize_toNat (by omega)]; omega
    rw [e1, e2]
    obtain ⟨p, hp⟩ : ∃ p, p = min len (d - off) := ⟨_, rfl⟩
    rw [← hp]
    obtain ⟨z1, g1⟩ := go1_spec (s := s) (o := o) (off := off) (len := p) hn (by omega) hoff 8 0 out hz (by omega) (by omega) (by omega)
      (fun m _ h2 => hP m (by omega) (by omega)) (by rwa [show min (o + 0) (o + p) = o by omega])
    have hP2 : Per s o d p len := by
      intro m h1 h2
      by_cases hpl : p = len
      · omega
      · have := hP.mul hoff ((7 + off) / off) hk.2.2 m (by omega) h2
        rw [← hd] at this; exact this
    exact go8_spec (off := d) hn hl (by omega) (len / 8 + 2) p _ z1 (by omega) (by omega) (by omega) hP2
      (by rwa [show min (o + p) (o + len) = o + p by omega])


/-! ## O formato, como relação -/

/-- Bytes do cabeçalho de um literal de `ln > 0` bytes. -/
def hdrLen (ln : Nat) : Nat := if ln ≤ 60 then 1 else if ln ≤ 256 then 2 else if ln ≤ 65536 then 3 else 5

/-- Em `p` está o cabeçalho de um literal de `ln` bytes. -/
structure LitHdr (g : Nat → UInt8) (p ln : Nat) : Prop where
  h1 : ln ≤ 60 → g p = ((ln - 1) * 4).toUInt8
  h2 : 60 < ln → ln ≤ 256 → g p = 240 ∧ g (p + 1) = (ln - 1).toUInt8
  h3 : 256 < ln → ln ≤ 65536 → g p = 244 ∧ g (p + 1) = (ln - 1).toUInt8 ∧ g (p + 2) = ((ln - 1) / 256).toUInt8
  h4 : 65536 < ln → g p = 252 ∧ g (p + 1) = (ln - 1).toUInt8 ∧ g (p + 2) = ((ln - 1) / 256).toUInt8 ∧
    g (p + 3) = ((ln - 1) / 65536).toUInt8 ∧ g (p + 4) = ((ln - 1) / 16777216).toUInt8

/-- Os bytes `g` de `p` até `e` codificam `s` a partir do byte `i`: uma sequência de literais e cópias. -/
inductive Enc (g : Nat → UInt8) (s : ByteArray) (e : Nat) : Nat → Nat → Prop where
  | done : Enc g s e e s.size
  | lit {p i : Nat} (ln : Nat) (h0 : 0 < ln) (hn : i + ln ≤ s.size) (hdr : LitHdr g p ln)
      (data : ∀ k < ln, g (p + hdrLen ln + k) = gb s (i + k)) (h : Enc g s e (p + hdrLen ln + ln) (i + ln)) : Enc g s e p i
  | copy {p i : Nat} (off l : Nat) (h0 : 0 < l) (hl : l ≤ 64) (hn : i + l ≤ s.size) (ho : 0 < off) (hi : off ≤ i) (h16 : off < 65536)
      (b0 : g p = ((l - 1) * 4 + 2).toUInt8) (b1 : g (p + 1) = off.toUInt8) (b2 : g (p + 2) = (off / 256).toUInt8)
      (hP : Per s i off 0 l) (h : Enc g s e (p + 3) (i + l)) : Enc g s e p i

theorem hdrLen_pos (ln : Nat) : 0 < hdrLen ln ∧ hdrLen ln ≤ 5 := by
  unfold hdrLen; split
  · omega
  · split
    · omega
    · split <;> omega

theorem Enc.le {g : Nat → UInt8} {s : ByteArray} {e p i : Nat} (h : Enc g s e p i) : p ≤ e ∧ i ≤ s.size := by
  induction h with
  | done => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | lit ln _ _ _ _ _ ih => omega
  | copy off l _ _ _ _ _ _ _ _ _ _ _ ih => omega

/-- A codificação só depende dos bytes de `[p, e)`, e pode estar em qualquer lugar. -/
theorem Enc.shift {g g' : Nat → UInt8} {s : ByteArray} {e p i a : Nat} (h : Enc g s e p i) :
    (∀ j, p ≤ j → j < e → g' (a + j) = g j) → Enc g' s (a + e) (a + p) i := by
  induction h with
  | done => intro _; exact .done
  | @lit p i ln h0 hn hdr data h ih =>
    intro hg
    have hle := h.le.1
    have hh := hdrLen_pos ln
    refine .lit ln h0 hn ?_ (fun k hk => ?_) ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hdr
      unfold hdrLen at hle
      refine ⟨fun c => ?_, fun c d => ?_, fun c d => ?_, fun c => ?_⟩
      · rw [hg p (by omega) (by omega)]; exact h1 c
      · simp only [show ¬ ln ≤ 60 by omega, d, ↓reduceIte] at hle
        rw [Nat.add_assoc, hg p (by omega) (by omega), hg _ (by omega) (by omega)]; exact h2 c d
      · simp only [show ¬ ln ≤ 60 by omega, show ¬ ln ≤ 256 by omega, d, ↓reduceIte] at hle
        rw [Nat.add_assoc, Nat.add_assoc, hg p (by omega) (by omega), hg _ (by omega) (by omega), hg _ (by omega) (by omega)]; exact h3 c d
      · simp only [show ¬ ln ≤ 60 by omega, show ¬ ln ≤ 256 by omega, show ¬ ln ≤ 65536 by omega, ↓reduceIte] at hle
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, hg p (by omega) (by omega), hg _ (by omega) (by omega),
          hg _ (by omega) (by omega), hg _ (by omega) (by omega), hg _ (by omega) (by omega)]; exact h4 c
    · rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc p, hg _ (by omega) (by omega)]; exact data k hk
    · have := ih fun j h1 h2 => hg j (by omega) h2
      rwa [show a + p + hdrLen ln + ln = a + (p + hdrLen ln + ln) by omega]
  | @copy p i off l h0 hl hn ho hi h16 b0 b1 b2 hP h ih =>
    intro hg
    have hle := h.le.1
    refine .copy off l h0 hl hn ho hi h16 ?_ ?_ ?_ hP ?_
    · rw [hg p (by omega) (by omega)]; exact b0
    · rw [Nat.add_assoc, hg _ (by omega) (by omega)]; exact b1
    · rw [Nat.add_assoc, hg _ (by omega) (by omega)]; exact b2
    · have := ih fun j h1 h2 => hg j (by omega) h2
      rwa [Nat.add_assoc]

/-! ## O descompressor -/

theorem rd32_sum (a : ByteArray) (i : Nat) : (rd32 a i).toNat =
    (gb a i).toNat + 256 * (gb a (i + 1)).toNat + 65536 * (gb a (i + 2)).toNat + 16777216 * (gb a (i + 3)).toNat := by
  have h : ∀ k < 4, (gb a (i + k)).toNat = (rd32 a i).toNat / 2 ^ (8 * k) % 256 := by
    intro k hk
    rw [← rd32_byte a i k hk, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    congr 3
    simp; omega
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have := (rd32 a i).toNat_lt
  simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, show 2 ^ 8 = 256 from rfl, show 2 ^ (8 * 2) = 65536 from rfl,
    show 2 ^ (8 * 3) = 16777216 from rfl] at h0 h1 h2 h3
  omega

theorem tag_lit : ∀ k : Fin 60, ((k.val * 4).toUInt8 &&& 3 == 0) = true ∧ (k.val * 4).toUInt8 >>> 2 = k.val.toUInt8 := by decide +kernel
theorem tag_copy : ∀ k : Fin 64, ((k.val * 4 + 2).toUInt8 &&& 3) = 2 ∧ (k.val * 4 + 2).toUInt8 >>> 2 = k.val.toUInt8 := by decide +kernel

theorem u8_usize (x : UInt8) : x.toUSize = x.toNat.toUSize := by
  apply USize.toNat_inj.1
  rw [UInt8.toNat_toUSize, toUSize_toNat (by have := x.toNat_lt; have := usize_big; omega)]

theorem u32_usize (x : UInt32) (h : x.toNat < USize.size) : x.toUSize = x.toNat.toUSize := by
  apply USize.toNat_inj.1
  rw [toUSize_toNat h, UInt32.toNat_toUSize]

theorem mask32 (x : UInt32) (k : Nat) (hk : k = 1 ∨ k = 2) :
    (x &&& ((1 <<< (8 * (k.toUSize).toUInt32)) - 1)).toNat = x.toNat % 2 ^ (8 * k) := by
  have hU := usize_big
  have : (k.toUSize).toUInt32 = k.toUInt32 := by
    apply UInt32.toNat_inj.1; rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; simp
  rw [this]
  rcases hk with rfl | rfl
  · rw [UInt32.toNat_and, show ((1 <<< (8 * Nat.toUInt32 1)) - 1 : UInt32).toNat = 2 ^ 8 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod]
  · rw [UInt32.toNat_and, show ((1 <<< (8 * Nat.toUInt32 2)) - 1 : UInt32).toNat = 2 ^ 16 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod]

/-- Copiar um literal continua a saída. -/
theorem lit_spec {s src out : ByteArray} {q o ln : Nat} (hs : src.size < USize.size) (hn : s.size + 16 < USize.size)
    (hz : out.size = s.size) (hl : o + ln ≤ s.size) (hq : q + ln ≤ src.size) (hG : Good s out o)
    (data : ∀ k < ln, gb src (q + k) = gb s (o + k)) :
    (lit src q.toUSize out o.toUSize ln.toUSize s.size.toUSize).size = s.size ∧
      Good s (lit src q.toUSize out o.toUSize ln.toUSize s.size.toUSize) (o + ln) := by
  have hU := usize_big
  unfold lit
  have c1 : ln.toUSize ≤ 16 ↔ ln ≤ 16 := ofN_le (b := 16) (by omega) (by omega)
  have c2 : o.toUSize + 16 ≤ s.size.toUSize ↔ o + 16 ≤ s.size := by
    rw [show o.toUSize + 16 = (o + 16).toUSize from ofN_add (b := 16) (by omega), ofN_le (by omega) (by omega)]
  simp only [c1, c2, toUSize_toNat (show q < USize.size by omega), toUSize_toNat (show o < USize.size by omega),
    toUSize_toNat (show ln < USize.size by omega)]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e8 : o.toUSize + 8 = (o + 8).toUSize := ofN_add (b := 8) (by omega)
    refine ⟨by rw [size_wr64', size_wr64']; exact hz, ?_⟩
    rw [e8, wru64_eq _ _ (by rw [size_wr64']; omega) (by rw [size_wr64', toUSize_toNat (by omega)]; omega),
      wru64_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), rdu64_eq, rdu64_eq, toUSize_toNat (by omega),
      toUSize_toNat (by omega), toUSize_toNat (by omega)]
    intro i hi
    rw [gb_mv64 _ _ _ _ _ (by rw [size_wr64]; omega) (by rw [size_wr64]; omega), gb_mv64 _ _ _ _ _ (by omega) (by omega)]
    by_cases c : i < o
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hG i c
    · have d := data (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at d
      by_cases c8 : i < o + 8
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact d
      · by_cases hq8 : q + 8 < USize.size
        · rw [ite_eq_left (by omega), show (q.toUSize + 8).toNat = q + 8 by
            rw [show q.toUSize + 8 = (q + 8).toUSize from ofN_add (b := 8) hq8, toUSize_toNat hq8], ← d]
          congr 1; omega
        · omega
  · refine ⟨(size_copySlice _ _ _ _ _ _ hq (by omega)).trans hz, fun i hi => ?_⟩
    rw [gb_copySlice _ _ _ _ _ _ _ hq (by omega)]
    split
    · rw [data _ (by omega)]; congr 1; omega
    · exact hG i (by omega)

theorem good_all {s out : ByteArray} (hz : out.size = s.size) (h : Good s out s.size) : out = s := by
  apply ByteArray.ext_getElem hz
  intro i h1 h2
  have := h i h2
  rwa [gb_lt h1, gb_lt h2] at this

/-- O que `loop` faz com o cabeçalho de um literal: tamanho e posição dos dados. -/
def litHead (l : USize) (v : UInt32) (p : USize) : USize × USize :=
  if l < 60 then (l + 1, p + 1)
  else
    let nb := l - 59
    ((if nb == 4 then v else v &&& ((1 <<< (8 * nb.toUInt32)) - 1)).toUSize + 1, p + 1 + nb)

/-- **O descompressor desfaz a codificação:** de bytes que codificam `s` a partir do byte `i`, com os `i` primeiros já
na saída, ele completa `s`. -/
theorem loop_enc {src s : ByteArray} {e : Nat} (hs : src.size < USize.size) (he : e ≤ src.size) (hn : s.size + 16 < USize.size)
    (hn32 : s.size < 2 ^ 32) {p i : Nat} (h : Enc (gb src) s e p i) :
    ∀ (fuel : Nat) (out : ByteArray), e - p < fuel → out.size = s.size → Good s out i →
      loop src e.toUSize s.size.toUSize fuel p.toUSize i.toUSize out = .ok s := by
  have hU := usize_big
  induction h with
  | done =>
    intro fuel out hf hz hG
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold loop step
    have : e.toUSize ≥ e.toUSize := USize.le_refl _
    simp only [this, ↓reduceIte, beq_self_eq_true]
    rw [good_all hz hG]
  | @lit p i ln h0 hl hdr data h ih =>
    intro fuel out hf hz hG
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hle := h.le.1
    have hh := hdrLen_pos ln
    unfold loop step
    have c1 : ¬ p.toUSize ≥ e.toUSize := by
      show ¬ e.toUSize ≤ p.toUSize; rw [ofN_le (by omega) (by omega)]; omega
    -- cabeçalho
    obtain ⟨hk, hv⟩ : (gb src p &&& 3 == 0) = true ∧
        litHead (gb src p >>> 2).toUSize (rdu32 src (p.toUSize + 1)) p.toUSize = (ln.toUSize, (p + hdrLen ln).toUSize) := by
      unfold litHead
      dsimp only
      have ep : p.toUSize + 1 = (p + 1).toUSize := ofN_add (b := 1) (by omega)
      have hrd : rdu32 src (p.toUSize + 1) = rd32 src (p + 1) := by rw [ep, rdu32_eq, toUSize_toNat (by omega)]
      have hsum := rd32_sum src (p + 1)
      obtain ⟨h1, h2, h3, h4⟩ := hdr
      have c60 : ∀ k, k < USize.size → (k.toUSize < 60 ↔ k < 60) := fun k hk => ofN_lt (b := 60) hk (by omega)
      have e59 : ∀ k, 59 ≤ k → k < USize.size → k.toUSize - 59 = (k - 59).toUSize := fun k h hk => ofN_sub (b := 59) h hk
      have last : ∀ x : UInt32, x.toNat = ln - 1 → x.toUSize + 1 = ln.toUSize := by
        intro x hx
        rw [u32_usize x (by omega), hx, show (ln - 1).toUSize + 1 = (ln - 1 + 1).toUSize from ofN_add (b := 1) (by omega)]
        congr 1; omega
      unfold hdrLen at hle ⊢
      by_cases a1 : ln ≤ 60
      · have t := tag_lit ⟨ln - 1, by omega⟩
        rw [h1 a1]
        refine ⟨t.1, ?_⟩
        rw [t.2, u8_usize, show (ln - 1).toUInt8.toNat = ln - 1 by simp; omega]
        simp only [c60 _ (show ln - 1 < USize.size by omega), show ln - 1 < 60 by omega, a1, ↓reduceIte]
        rw [ep, show (ln - 1).toUSize + 1 = (ln - 1 + 1).toUSize from ofN_add (b := 1) (by omega)]
        congr 2; omega
      · by_cases a2 : ln ≤ 256
        · obtain ⟨b0, b1⟩ := h2 (by omega) a2
          simp only [a1, a2, ↓reduceIte] at hle ⊢
          rw [b0]
          refine ⟨rfl, ?_⟩
          rw [show ((240 : UInt8) >>> 2).toUSize = Nat.toUSize 60 from u8_usize _]
          rw [e59 _ (by omega) (by omega), show 60 - 59 = 1 from rfl, hrd]
          simp only [c60 60 (by omega), Nat.lt_irrefl, ↓reduceIte,
            show (Nat.toUSize 1 == 4) = false from (ofN_beq (b := 4) (by omega) (by omega)).trans rfl, Bool.false_eq_true]
          have hb : (gb src (p + 1)).toNat = ln - 1 := by rw [b1]; simp; omega
          rw [last _ (by rw [mask32 _ 1 (.inl rfl)]; omega), ep, ofN_add (by omega)]
        · by_cases a3 : ln ≤ 65536
          · obtain ⟨b0, b1, b2⟩ := h3 (by omega) a3
            simp only [a1, a2, a3, ↓reduceIte] at hle ⊢
            rw [b0]
            refine ⟨rfl, ?_⟩
            rw [show ((244 : UInt8) >>> 2).toUSize = Nat.toUSize 61 from u8_usize _]
            rw [e59 _ (by omega) (by omega), show 61 - 59 = 2 from rfl, hrd]
            simp only [c60 61 (by omega), show ¬ 61 < 60 by omega, ↓reduceIte,
              show (Nat.toUSize 2 == 4) = false from (ofN_beq (b := 4) (by omega) (by omega)).trans rfl, Bool.false_eq_true]
            have hb : (gb src (p + 1)).toNat = (ln - 1) % 256 := by rw [b1]; simp
            have hb2 : (gb src (p + 1 + 1)).toNat = (ln - 1) / 256 := by rw [show p + 1 + 1 = p + 2 from rfl, b2]; simp; omega
            rw [last _ (by rw [mask32 _ 2 (.inr rfl)]; omega), ep, ofN_add (by omega)]
          · obtain ⟨b0, b1, b2, b3, b4⟩ := h4 (by omega)
            simp only [a1, a2, a3, ↓reduceIte] at hle ⊢
            rw [b0]
            refine ⟨rfl, ?_⟩
            rw [show ((252 : UInt8) >>> 2).toUSize = Nat.toUSize 63 from u8_usize _]
            rw [e59 _ (by omega) (by omega), show 63 - 59 = 4 from rfl, hrd]
            simp only [c60 63 (by omega), show ¬ 63 < 60 by omega, ↓reduceIte,
              show (Nat.toUSize 4 == 4) = true from (ofN_beq (b := 4) (by omega) (by omega)).trans rfl]
            have hb : (gb src (p + 1)).toNat = (ln - 1) % 256 := by rw [b1]; simp
            have hb2 : (gb src (p + 1 + 1)).toNat = (ln - 1) / 256 % 256 := by rw [show p + 1 + 1 = p + 2 from rfl, b2]; simp
            have hb3 : (gb src (p + 1 + 2)).toNat = (ln - 1) / 65536 % 256 := by rw [show p + 1 + 2 = p + 3 from rfl, b3]; simp
            have hb4 : (gb src (p + 1 + 3)).toNat = (ln - 1) / 16777216 % 256 := by rw [show p + 1 + 3 = p + 4 from rfl, b4]; simp
            rw [last _ (by omega), ep, ofN_add (by omega)]
    simp only [c1, ↓reduceIte, gbu_eq _ hs, toUSize_toNat (show p < USize.size by omega), hk]
    unfold litHead at hv
    dsimp only at hv
    simp only [hv]
    have c2 : ¬ (p + hdrLen ln).toUSize > e.toUSize := by show ¬ e.toUSize < _; rw [ofN_lt (by omega) (by omega)]; omega
    have c3 : ¬ ln.toUSize > e.toUSize - (p + hdrLen ln).toUSize := by
      rw [ofN_sub (by omega) (by omega)]; show ¬ _ < ln.toUSize; rw [ofN_lt (by omega) (by omega)]; omega
    have c4 : ¬ ln.toUSize > s.size.toUSize - i.toUSize := by
      rw [ofN_sub (by omega) (by omega)]; show ¬ _ < ln.toUSize; rw [ofN_lt (by omega) (by omega)]; omega
    simp only [c2, c3, c4, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨z1, g1⟩ := lit_spec hs hn hz hl (by omega) hG data
    rw [ofN_add (by omega), ofN_add (by omega)]
    exact ih f _ (by omega) z1 g1
  | @copy p i off l h0 hl hl2 ho hi h16 b0 b1 b2 hP h ih =>
    intro fuel out hf hz hG
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hle := h.le.1
    unfold loop step
    have c1 : ¬ p.toUSize ≥ e.toUSize := by
      show ¬ e.toUSize ≤ p.toUSize; rw [ofN_le (by omega) (by omega)]; omega
    have t := tag_copy ⟨l - 1, by omega⟩
    dsimp only at t
    have hoff : ((gbu src (p.toUSize + 1)).toUSize ||| ((gbu src (p.toUSize + 2)).toUSize <<< 8)) = off.toUSize := by
      rw [show p.toUSize + 1 = (p + 1).toUSize from ofN_add (b := 1) (by omega),
        show p.toUSize + 2 = (p + 2).toUSize from ofN_add (b := 2) (by omega), gbu_eq _ hs, gbu_eq _ hs, toUSize_toNat (by omega),
        toUSize_toNat (by omega), b1, b2]
      apply USize.toNat_inj.1
      rw [USize.toNat_or, shl_toNat _ 8 256 (by omega) rfl (by rw [UInt8.toNat_toUSize]; have := ((off / 256).toUInt8).toNat_lt; omega),
        toUSize_toNat (by omega), UInt8.toNat_toUSize, UInt8.toNat_toUSize]
      have x1 : off.toUInt8.toNat = off % 256 := by simp
      have x2 : (off / 256).toUInt8.toNat = off / 256 := by simp; omega
      rw [x1, x2, Nat.or_comm, show off / 256 * 256 = (off / 256) <<< 8 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega : off % 256 < 2 ^ 8), Nat.shiftLeft_eq]; omega
    have hlen : ((((l - 1) * 4 + 2).toUInt8) >>> 2).toUSize + 1 = l.toUSize := by
      rw [t.2, u8_usize, show (l - 1).toUInt8.toNat = l - 1 by simp; omega,
        show (l - 1).toUSize + 1 = (l - 1 + 1).toUSize from ofN_add (b := 1) (by omega)]
      congr 1; omega
    simp only [c1, ↓reduceIte, gbu_eq _ hs, toUSize_toNat (show p < USize.size by omega), b0, t.1]
    simp only [gbu_eq _ hs] at hoff
    simp only [show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, hoff, hlen]
    rw [show p.toUSize + 3 = (p + 3).toUSize from ofN_add (b := 3) (by omega)]
    have c2 : ¬ (p + 3).toUSize > e.toUSize := by show ¬ e.toUSize < _; rw [ofN_lt (by omega) (by omega)]; omega
    have c3 : (off.toUSize == 0) = false := (ofN_beq (b := 0) (by omega) (by omega)).trans (by simp; omega)
    have c4 : ¬ off.toUSize > i.toUSize := by show ¬ _ < _; rw [ofN_lt (by omega) (by omega)]; omega
    have c5 : ¬ l.toUSize > s.size.toUSize - i.toUSize := by
      rw [ofN_sub (by omega) (by omega)]; show ¬ _ < l.toUSize; rw [ofN_lt (by omega) (by omega)]; omega
    simp only [c2, c3, c4, c5, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [ofN_add (by omega)]
    refine (fun ⟨z, g⟩ => ih f _ (by omega) z g) (?_ : _ ∧ _)
    have a8 : off.toUSize ≥ 8 ↔ 8 ≤ off := ofN_le (a := 8) (by omega) (by omega)
    have a16 : l.toUSize ≤ 16 ↔ l ≤ 16 := ofN_le (b := 16) (by omega) (by omega)
    have ao : i.toUSize + 16 ≤ s.size.toUSize ↔ i + 16 ≤ s.size := by
      rw [show i.toUSize + 16 = (i + 16).toUSize from ofN_add (b := 16) (by omega), ofN_le (by omega) (by omega)]
    simp only [a8, a16, ao]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have e8 : i.toUSize + 8 = (i + 8).toUSize := ofN_add (b := 8) (by omega)
      refine ⟨by rw [size_wr64', size_wr64']; exact hz, ?_⟩
      rw [e8, wru64_eq _ _ (by rw [size_wr64']; omega) (by rw [size_wr64', toUSize_toNat (by omega)]; omega),
        wru64_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), rdu64_eq, rdu64_eq, ofN_sub (by omega) (by omega),
        ofN_sub (by omega) (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega)]
      have hw := fun j => gb_mv64 out out i (i - off) j (by omega) (by omega)
      have g1 : Good s (wr64 out i (rd64 out (i - off))) (min (i + 8) (i + l)) := by
        intro j hj
        rw [hw]
        split
        · have := hP (j - i) (by omega) (by omega)
          rw [show i + (j - i) = j by omega] at this
          rw [this, hG _ (by omega)]; congr 1; omega
        · exact hG j (by omega)
      intro j hj
      rw [gb_mv64 _ _ _ _ _ (by rw [size_wr64]; omega) (by rw [size_wr64]; omega)]
      split
      · have := hP (j - i) (by omega) (by omega)
        rw [show i + (j - i) = j by omega] at this
        rw [this, g1 _ (by omega)]; congr 1; omega
      · exact g1 j (by omega)
    · exact lzCopyU_spec hn hl2 ho hi hz hP hG

end Tabulean.IO.Snappy
