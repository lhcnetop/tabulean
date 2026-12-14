import Tabulean.Proof.ParquetLevels

/-! # Bits e bytes dos buffers

Contagem de bits (`popcount64_eq`), leitura e escrita de palavras byte a byte, e os acessos com índice
`USize` reduzidos aos de índice `Nat`. É a base das provas com nulos. -/

namespace Tabulean.Parquet
open Tabulean.IO

/-! ## Bits ligados numa palavra -/

/-- Bits ligados de `x` entre os `n` primeiros. -/
def bits (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bits x n + (if x.testBit n then 1 else 0)

/-- Um passo do `popcount64` num byte. -/
def b1 (x : BitVec 8) : BitVec 8 := x - ((x >>> 1) &&& 0x55#8)
def b2 (x : BitVec 8) : BitVec 8 := (x &&& 0x33#8) + ((x >>> 2) &&& 0x33#8)
def b3 (x : BitVec 8) : BitVec 8 := (x + (x >>> 4)) &&& 0x0f#8

theorem and_shr {n : Nat} (hi mh : BitVec n) (lo ml : BitVec 8) (k : Nat) (h : ∀ i < 8, 8 ≤ i + k → ml.getLsbD i = false) :
    ((hi ++ lo) >>> k) &&& (mh ++ ml) = ((hi >>> k) &&& mh) ++ ((lo >>> k) &&& ml) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases c : i < 8
  · simp only [c, ↓reduceIte]
    by_cases d : k + i < 8
    · simp [d]
    · rw [h i c (by omega)]; simp
  · simp only [c, ↓reduceIte, show ¬ k + i < 8 by omega, show k + i - 8 = k + (i - 8) by omega]

theorem add_app {n : Nat} (hi h' : BitVec n) (lo l' : BitVec 8) (h : lo.toNat + l'.toNat < 256) :
    (hi ++ lo) + (h' ++ l') = (hi + h') ++ (lo + l') := by
  apply BitVec.eq_of_toNat_eq
  have e : ∀ {m : Nat} (a : BitVec m) (b : BitVec 8), (a ++ b).toNat = a.toNat * 256 + b.toNat := by
    intro m a b; rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
  rw [BitVec.toNat_add, e, e, e, BitVec.toNat_add, BitVec.toNat_add]
  have : (2 : Nat) ^ (n + 8) = 2 ^ n * 256 := by rw [Nat.pow_add]
  rw [this, Nat.mod_eq_of_lt (a := lo.toNat + l'.toNat) (by omega)]
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  generalize 2 ^ n = N at *
  have := Nat.div_add_mod (hi.toNat + h'.toNat) N
  have hm := Nat.mod_lt (hi.toNat + h'.toNat) hN
  generalize (hi.toNat + h'.toNat) / N = q at *
  generalize (hi.toNat + h'.toNat) % N = r at *
  rw [show hi.toNat * 256 + lo.toNat + (h'.toNat * 256 + l'.toNat) = (r * 256 + (lo.toNat + l'.toNat)) + N * 256 * q by
    have : N * 256 * q = N * q * 256 := by rw [Nat.mul_right_comm]
    omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem sub_app {n : Nat} (hi h' : BitVec n) (lo l' : BitVec 8) (h : l'.toNat ≤ lo.toNat) :
    (hi ++ lo) - (h' ++ l') = (hi - h') ++ (lo - l') := by
  have e : (lo - l').toNat = lo.toNat - l'.toNat := BitVec.toNat_sub_of_le h
  have := lo.isLt
  have k := add_app (hi - h') h' (lo - l') l' (by omega)
  rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel] at k
  rw [← k, BitVec.add_sub_cancel]

theorem shr_app {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo) >>> 4 = (hi >>> 4) ++ ((lo >>> 4) ||| (hi.setWidth 8 <<< 4)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases c : i < 8
  · simp only [c, ↓reduceIte]
    by_cases d : 4 + i < 8
    · simp [d, show i < 4 by omega]
    · simp [d, show ¬ i < 4 by omega, show 4 + i - 8 = i - 4 by omega, show i - 4 < 8 by omega,
        BitVec.getLsbD_of_ge lo (4 + i) (by omega)]
  · simp only [c, ↓reduceIte, show ¬ 4 + i < 8 by omega, show 4 + i - 8 = 4 + (i - 8) by omega]

/-- Metade de cada byte ocupada por números até 4. -/
def Nib (x : BitVec 8) : Prop := x &&& 0x0f#8 ≤ 4#8 ∧ x >>> 4 ≤ 4#8
instance (x) : Decidable (Nib x) := inferInstanceAs (Decidable (_ ∧ _))

theorem b1_le : ∀ x : BitVec 8, ((x >>> 1) &&& 0x55#8).toNat ≤ x.toNat := by decide +kernel
theorem b2_lt : ∀ x : BitVec 8, (x &&& 0x33#8).toNat + ((x >>> 2) &&& 0x33#8).toNat < 256 := by decide +kernel
theorem b3_lo : ∀ x : BitVec 8, ∀ h : BitVec 4, Nib x → h ≤ 4#4 →
    x.toNat + ((x >>> 4) ||| (h.setWidth 8 <<< 4)).toNat < 256 ∧
      (x + ((x >>> 4) ||| (h.setWidth 8 <<< 4))) &&& 0x0f#8 = b3 x := by decide +kernel
theorem b_count : ∀ x : BitVec 8, Nib (b2 (b1 x)) ∧ (b3 (b2 (b1 x))).toNat = bits x.toNat 8 := by decide +kernel

/-- `m` repetido em `k` bytes. -/
def rep (m : BitVec 8) : (k : Nat) → BitVec (8 * k)
  | 0 => 0#0
  | k + 1 => (rep m k ++ m : BitVec (8 * k + 8))

def s1 (k : Nat) (x : BitVec (8 * k)) : BitVec (8 * k) := x - ((x >>> 1) &&& rep 0x55#8 k)
def s2 (k : Nat) (x : BitVec (8 * k)) : BitVec (8 * k) := (x &&& rep 0x33#8 k) + ((x >>> 2) &&& rep 0x33#8 k)
def s3 (k : Nat) (x : BitVec (8 * k)) : BitVec (8 * k) := (x + (x >>> 4)) &&& rep 0x0f#8 k

/-- Soma dos bytes. -/
def sumB : (k : Nat) → BitVec (8 * k) → Nat
  | 0, _ => 0
  | k + 1, x => sumB k ((show BitVec (8 * k + 8) from x).extractLsb' 8 (8 * k)) + ((show BitVec (8 * k + 8) from x).setWidth 8).toNat

theorem and_app {n : Nat} (hi h' : BitVec n) (lo l' : BitVec 8) : (hi ++ lo) &&& (h' ++ l') = (hi &&& h') ++ (lo &&& l') := by
  simp

theorem s1_app (k : Nat) (hi : BitVec (8 * k)) (lo : BitVec 8) : s1 (k + 1) (hi ++ lo : BitVec (8 * k + 8)) = (s1 k hi ++ b1 lo : BitVec (8 * k + 8)) := by
  show (hi ++ lo) - (((hi ++ lo) >>> 1) &&& (rep 0x55#8 k ++ 0x55#8)) = _
  rw [and_shr _ _ _ _ _ (by decide), sub_app _ _ _ _ (b1_le lo)]; rfl

theorem s2_app (k : Nat) (hi : BitVec (8 * k)) (lo : BitVec 8) : s2 (k + 1) (hi ++ lo : BitVec (8 * k + 8)) = (s2 k hi ++ b2 lo : BitVec (8 * k + 8)) := by
  show ((hi ++ lo) &&& (rep 0x33#8 k ++ 0x33#8)) + (((hi ++ lo) >>> 2) &&& (rep 0x33#8 k ++ 0x33#8)) = _
  rw [and_shr _ _ _ _ _ (by decide), and_app, add_app _ _ _ _ (b2_lt lo)]; rfl

theorem s3_app (k : Nat) (hi : BitVec (8 * k)) (lo : BitVec 8) (h1 : Nib lo) (h2 : hi.setWidth 4 ≤ 4#4) :
    s3 (k + 1) (hi ++ lo : BitVec (8 * k + 8)) = (s3 k hi ++ b3 lo : BitVec (8 * k + 8)) := by
  show ((hi ++ lo) + ((hi ++ lo) >>> 4)) &&& (rep 0x0f#8 k ++ 0x0f#8) = _
  have e : (hi.setWidth 8 <<< 4 : BitVec 8) = ((hi.setWidth 4).setWidth 8 <<< 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases c : i < 4
    · simp [c]
    · simp [c, show i - 4 < 4 by omega, show i - 4 < 8 by omega]
  obtain ⟨g1, g2⟩ := b3_lo lo _ h1 h2
  rw [shr_app, e, add_app _ _ _ _ g1, and_app, g2]; rfl

theorem bits_add (x a : Nat) : ∀ b, bits x (a + b) = bits x a + bits (x / 2 ^ a) b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [bits, ih, Nat.testBit_div_two_pow, Nat.add_comm b a]; omega

theorem bits_congr {x y n : Nat} (h : ∀ i < n, x.testBit i = y.testBit i) : bits x n = bits y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bits]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem bits_app {n : Nat} (hi : BitVec n) (lo : BitVec 8) : bits (hi ++ lo).toNat (n + 8) = bits hi.toNat n + bits lo.toNat 8 := by
  have e : (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  have := lo.isLt
  rw [e, Nat.add_comm n 8, bits_add, Nat.add_comm]
  congr 1
  · congr 1; omega
  · apply bits_congr
    intro i hi'
    rw [show hi.toNat * 256 + lo.toNat = 2 ^ 8 * hi.toNat + lo.toNat by omega, Nat.testBit_two_pow_mul_add _ lo.isLt]
    simp [hi']

theorem split8 {n : Nat} (x : BitVec (n + 8)) : x = x.extractLsb' 8 n ++ x.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases c : i < 8
  · simp [c]
  · simp [c, show i - 8 < n by omega, show 8 + (i - 8) = i by omega]

theorem hi_app {n : Nat} (hi : BitVec n) (lo : BitVec 8) : (hi ++ lo).extractLsb' 8 n = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [BitVec.getLsbD_append, hi', show ¬ 8 + i < 8 by omega]

theorem lo_app {n : Nat} (hi : BitVec n) (lo : BitVec 8) {m : Nat} (h : m ≤ 8) : (hi ++ lo).setWidth m = lo.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [BitVec.getLsbD_append, hi', show i < 8 by omega]

theorem nib_lo : ∀ x : BitVec 8, Nib x → x.setWidth 4 ≤ 4#4 := by decide +kernel

theorem swar (k : Nat) (x : BitVec (8 * k)) :
    sumB k (s3 k (s2 k (s1 k x))) = bits x.toNat (8 * k) ∧ (s2 k (s1 k x)).setWidth 4 ≤ 4#4 := by
  induction k with
  | zero => exact ⟨rfl, by rw [BitVec.eq_nil (s2 0 (s1 0 x))]; decide⟩
  | succ k ih =>
    obtain ⟨hi, lo, e⟩ : ∃ (hi : BitVec (8 * k)) (lo : BitVec 8), x = (hi ++ lo : BitVec (8 * k + 8)) :=
      ⟨_, _, split8 (show BitVec (8 * k + 8) from x)⟩
    subst e
    obtain ⟨i1, i2⟩ := ih hi
    obtain ⟨c1, c2⟩ := b_count lo
    rw [s1_app, s2_app, s3_app _ _ _ c1 i2]
    refine ⟨?_, ?_⟩
    · have h3 := lo_app (s3 k (s2 k (s1 k hi))) (b3 (b2 (b1 lo))) (Nat.le_refl 8)
      rw [BitVec.setWidth_eq] at h3
      show sumB k ((s3 k (s2 k (s1 k hi)) ++ b3 (b2 (b1 lo))).extractLsb' 8 (8 * k)) +
        ((s3 k (s2 k (s1 k hi)) ++ b3 (b2 (b1 lo))).setWidth 8).toNat = bits (hi ++ lo).toNat (8 * k + 8)
      rw [hi_app, h3, i1, c2, bits_app]
    · have := lo_app (s2 k (s1 k hi)) (b2 (b1 lo)) (show 4 ≤ 8 by omega)
      show (s2 k (s1 k hi) ++ b2 (b1 lo)).setWidth 4 ≤ 4#4
      rw [this]; exact nib_lo _ c1

theorem bits_le (x : Nat) : ∀ n, bits x n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [bits]; split <;> omega

theorem toNat_split {n : Nat} (x : BitVec (n + 8)) : x.toNat = (x.extractLsb' 8 n).toNat * 256 + (x.setWidth 8).toNat := by
  rw [← Nat.shiftLeft_eq _ 8, Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), ← BitVec.toNat_append, ← split8]

theorem mul_shr (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) (h : c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 ≤ 64) :
    ((((((((c7 * 256 + c6) * 256 + c5) * 256 + c4) * 256 + c3) * 256 + c2) * 256 + c1) * 256 + c0) * 0x0101010101010101 %
      2 ^ 64 / 2 ^ 56) = c7 + c6 + c5 + c4 + c3 + c2 + c1 + c0 := by
  have key : ∀ Y R A T : Nat, Y = R + 2 ^ 56 * T + 2 ^ 64 * A → R < 2 ^ 56 → T ≤ 64 → Y % 2 ^ 64 / 2 ^ 56 = T := by
    intro Y R A T h1 h2 h3; omega
  refine key _ (c0 + 256 * (c0 + c1) + 256 ^ 2 * (c0 + c1 + c2) + 256 ^ 3 * (c0 + c1 + c2 + c3) +
      256 ^ 4 * (c0 + c1 + c2 + c3 + c4) + 256 ^ 5 * (c0 + c1 + c2 + c3 + c4 + c5) +
      256 ^ 6 * (c0 + c1 + c2 + c3 + c4 + c5 + c6))
    ((c1 + c2 + c3 + c4 + c5 + c6 + c7) + 256 * (c2 + c3 + c4 + c5 + c6 + c7) + 256 ^ 2 * (c3 + c4 + c5 + c6 + c7) +
      256 ^ 3 * (c4 + c5 + c6 + c7) + 256 ^ 4 * (c5 + c6 + c7) + 256 ^ 5 * (c6 + c7) + 256 ^ 6 * c7) _ ?_ ?_ h <;> omega

theorem mulsum (x : BitVec (8 * 8)) (h : sumB 8 x ≤ 64) : ((x * 0x0101010101010101#64) >>> 56).toNat = sumB 8 x := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  have key : ∀ (k : Nat) (x : BitVec (8 * k + 8)), x.toNat = (x.extractLsb' 8 (8 * k)).toNat * 256 + (x.setWidth 8).toNat ∧
      sumB (k + 1) x = sumB k (x.extractLsb' 8 (8 * k)) + (x.setWidth 8).toNat := fun k x => ⟨toNat_split x, rfl⟩
  obtain ⟨a0, b0⟩ := key 7 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c0 at *
  generalize BitVec.extractLsb' 8 (8 * 7) x = x at *
  obtain ⟨a0, b0⟩ := key 6 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c1 at *
  generalize BitVec.extractLsb' 8 (8 * 6) x = x at *
  obtain ⟨a0, b0⟩ := key 5 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c2 at *
  generalize BitVec.extractLsb' 8 (8 * 5) x = x at *
  obtain ⟨a0, b0⟩ := key 4 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c3 at *
  generalize BitVec.extractLsb' 8 (8 * 4) x = x at *
  obtain ⟨a0, b0⟩ := key 3 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c4 at *
  generalize BitVec.extractLsb' 8 (8 * 3) x = x at *
  obtain ⟨a0, b0⟩ := key 2 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c5 at *
  generalize BitVec.extractLsb' 8 (8 * 2) x = x at *
  obtain ⟨a0, b0⟩ := key 1 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c6 at *
  generalize BitVec.extractLsb' 8 (8 * 1) x = x at *
  obtain ⟨a0, b0⟩ := key 0 x
  rw [b0] at h ⊢; rw [a0]; clear a0 b0
  generalize BitVec.setWidth 8 x = c7 at *
  rw [BitVec.eq_nil (BitVec.extractLsb' 8 (8 * 0) x)] at h ⊢
  have e : (0x0101010101010101#64).toNat = 0x0101010101010101 := rfl
  have := mul_shr c0.toNat c1.toNat c2.toNat c3.toNat c4.toNat c5.toNat c6.toNat c7.toNat (by simp only [sumB] at h; omega)
  simp only [sumB, Nat.zero_add, e] at h ⊢
  simpa using this

/-- `popcount64` conta os bits ligados. -/
theorem popcount64_eq (x : UInt64) : K.popcount64 x = bits x.toNat 64 := by
  obtain ⟨h, _⟩ := swar 8 x.toBitVec
  have := bits_le x.toNat 64
  have m := mulsum (s3 8 (s2 8 (s1 8 x.toBitVec))) (by rw [h]; exact this)
  rw [h] at m
  rw [show bits x.toNat 64 = bits x.toBitVec.toNat (8 * 8) from rfl, ← m]
  rfl

open IO.K

/-! ## Contagem de linhas -/

/-- Quantos `i` em `[s, s + n)` satisfazem `p`. -/
def cnt (p : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt p s n + (if p (s + n) then 1 else 0)

theorem cnt_add (p : Nat → Bool) (s a : Nat) : ∀ b, cnt p s (a + b) = cnt p s a + cnt p (s + a) b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [cnt, ih, Nat.add_assoc]

theorem cnt_le (p : Nat → Bool) (s : Nat) : ∀ n, cnt p s n ≤ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [cnt]; split <;> omega

theorem cnt_congr {p q : Nat → Bool} {s s' n : Nat} (h : ∀ i < n, p (s + i) = q (s' + i)) : cnt p s n = cnt q s' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cnt]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem cnt_all {p : Nat → Bool} {s n : Nat} : cnt p s n = n ↔ ∀ i < n, p (s + i) = true := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have := cnt_le p s n
    simp only [cnt]
    constructor
    · intro h i hi
      split at h
      · by_cases e : i = n
        · subst e; assumption
        · exact ih.1 (by omega) i (by omega)
      · omega
    · intro h
      rw [ih.2 fun i hi => h i (by omega), h n (by omega)]; simp

theorem cnt_mono (p : Nat → Bool) (s : Nat) {a b : Nat} (h : a ≤ b) : cnt p s a ≤ cnt p s b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [cnt_add]; omega

/-! ## Índices `USize` -/

theorem usize_toNat (a : ByteArray) (hs : a.size < USize.size) : a.usize.toNat = a.size := by
  simp only [ByteArray.usize, Nat.toUSize]
  rw [USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt hs

theorem gbu_eq {a : ByteArray} (i : USize) (hs : a.size < USize.size) : gbu a i = gb a i.toNat := by
  unfold gbu gb
  by_cases h : i < a.usize
  · have : i.toNat < a.size := by rw [← usize_toNat a hs]; exact USize.lt_iff_toNat_lt.1 h
    simp only [h, this, ↓reduceDIte]; rfl
  · have : ¬ i.toNat < a.size := by rw [← usize_toNat a hs]; exact fun h' => h (USize.lt_iff_toNat_lt.2 h')
    simp only [h, this, ↓reduceDIte]

theorem fitsU {a : ByteArray} {i : USize} {k : Nat} (hk : k ≤ 8) (hs : a.size < USize.size) (h : i.toNat + k ≤ a.size) :
    i + OfNat.ofNat k ≤ a.usize ∧ i ≤ i + OfNat.ofNat k := by
  have e := lit_toNat k hk
  have e2 : (i + OfNat.ofNat k).toNat = i.toNat + k := by rw [usize_toNat_add_lt _ _ (by omega), e]
  rw [USize.le_iff_toNat_le, USize.le_iff_toNat_le, e2, usize_toNat a hs]
  omega

theorem ofNat_toNat_self (i : USize) : USize.ofNat i.toNat = i := by simp

theorem rdu64_eq (a : ByteArray) (i : USize) : rdu64 a i = rd64 a i.toNat := by
  unfold rdu64
  split
  · rename_i h
    have := fitsN a i 8 (by decide) h.1 h.2
    unfold rd64
    simp only [ofNat_toNat_self, this, and_self, ↓reduceDIte]
  · rfl

theorem rdu32_eq (a : ByteArray) (i : USize) : rdu32 a i = rd32 a i.toNat := by
  unfold rdu32
  split
  · rename_i h
    have := fitsN a i 4 (by decide) h.1 h.2
    unfold rd32
    simp only [ofNat_toNat_self, this, and_self, ↓reduceDIte]
  · rfl

theorem wru64_eq {a : ByteArray} (i : USize) (v : UInt64) (hs : a.size < USize.size) (h : i.toNat + 8 ≤ a.size) :
    wru64 a i v = wr64 a i.toNat v := by
  have := fitsU (by decide) hs h
  unfold wru64 wr64
  simp only [ofNat_toNat_self, h, and_self, ↓reduceDIte]
  exact dite_eq_left this

theorem wru32_eq {a : ByteArray} (i : USize) (v : UInt32) (hs : a.size < USize.size) (h : i.toNat + 4 ≤ a.size) :
    wru32 a i v = wr32 a i.toNat v := by
  have := fitsU (by decide) hs h
  unfold wru32 wr32
  simp only [ofNat_toNat_self, h, and_self, ↓reduceDIte]
  exact dite_eq_left this

theorem wru8_eq {a : ByteArray} (i : USize) (v : UInt8) (hs : a.size < USize.size) : wru8 a i v = wr8 a i.toNat v := by
  unfold wru8 wr8
  by_cases h : i < a.usize
  · have : i.toNat < a.size := by rw [← usize_toNat a hs]; exact USize.lt_iff_toNat_lt.1 h
    simp only [h, this, ↓reduceDIte]; rfl
  · have : ¬ i.toNat < a.size := by rw [← usize_toNat a hs]; exact fun h' => h (USize.lt_iff_toNat_lt.2 h')
    simp only [h, this, ↓reduceDIte]

theorem shr3 (i : USize) : (i >>> 3).toNat = i.toNat / 8 := by
  rw [USize.toNat_shiftRight, lit_toNat 3 (by decide), Nat.mod_eq_of_lt (by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide), Nat.shiftRight_eq_div_pow]

theorem and7 (i : USize) : (i &&& 7).toUInt8 = (i.toNat % 8).toUInt8 := by
  apply UInt8.toNat_inj.1
  rw [USize.toNat_toUInt8, USize.toNat_and, lit_toNat 7 (by decide)]
  rw [show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem bitU_eq {a : ByteArray} (i : USize) (hs : a.size < USize.size) : E.bitU a i = bitAt a i.toNat := by
  unfold E.bitU bitAt; rw [gbu_eq _ hs, shr3, and7]
theorem bitAtU_eq {a : ByteArray} (i : USize) (hs : a.size < USize.size) : bitAtU a i = bitAt a i.toNat := bitU_eq i hs

/-! ## Palavras, byte a byte -/

theorem rd64_bytes (a : ByteArray) (i : Nat) : rd64 a i =
    (gb a i).toUInt64 ||| ((gb a (i+1)).toUInt64 <<< 8) ||| ((gb a (i+2)).toUInt64 <<< 16) |||
    ((gb a (i+3)).toUInt64 <<< 24) ||| ((gb a (i+4)).toUInt64 <<< 32) ||| ((gb a (i+5)).toUInt64 <<< 40) |||
    ((gb a (i+6)).toUInt64 <<< 48) ||| ((gb a (i+7)).toUInt64 <<< 56) := by
  unfold rd64
  dsimp only
  split
  · rename_i h
    have g : ∀ k (hk : k < 8), a[(USize.ofNat i).toNat + k]'(by omega) = gb a (i + k) := by
      intro k hk; rw [← gb_lt, h.2]
    unfold ByteArray.ugetUInt64LE
    dsimp only
    rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]
    rfl
  · rfl

theorem rd32_bytes (a : ByteArray) (i : Nat) : rd32 a i =
    (gb a i).toUInt32 ||| ((gb a (i+1)).toUInt32 <<< 8) ||| ((gb a (i+2)).toUInt32 <<< 16) |||
    ((gb a (i+3)).toUInt32 <<< 24) := by
  unfold rd32
  dsimp only
  split
  · rename_i h
    have g : ∀ k (hk : k < 4), a[(USize.ofNat i).toNat + k]'(by omega) = gb a (i + k) := by
      intro k hk; rw [← gb_lt, h.2]
    unfold ByteArray.ugetUInt32LE
    dsimp only
    rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
    rfl
  · rfl

theorem bit_testBit (x : UInt8) (k : Nat) (hk : k < 8) : (x >>> k.toUInt8 &&& 1 != 0) = x.toNat.testBit k := by
  have : ∀ x : BitVec 8, ∀ k : Fin 8, (UInt8.ofBitVec x >>> k.val.toUInt8 &&& 1 != 0) = x.toNat.testBit k.val := by decide +kernel
  exact this x.toBitVec ⟨k, hk⟩

theorem rd64_testBit (a : ByteArray) (i k : Nat) (hk : k < 64) : (rd64 a i).toNat.testBit k = bitAt a (8 * i + k) := by
  unfold bitAt
  rw [bit_testBit _ _ (Nat.mod_lt _ (by omega)), rd64_bytes, show (8 * i + k) / 8 = i + k / 8 by omega, show (8 * i + k) % 8 = k % 8 by omega]
  have t : ∀ j, (gb a (i + k / 8)).toNat.testBit j = (gb a (i + k / 8)).toBitVec.getLsbD j := fun _ => rfl
  rw [t, show ∀ x : UInt64, x.toNat.testBit k = x.toBitVec.getLsbD k from fun _ => rfl]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.shiftLeft_eq']
  simp [hk]
  rcases Nat.lt_or_ge k 8 with h1 | h1 <;>
    rcases Nat.lt_or_ge k 16 with h2 | h2 <;>
    rcases Nat.lt_or_ge k 24 with h3 | h3 <;>
    rcases Nat.lt_or_ge k 32 with h4 | h4 <;>
    rcases Nat.lt_or_ge k 40 with h5 | h5 <;>
    rcases Nat.lt_or_ge k 48 with h6 | h6 <;>
    rcases Nat.lt_or_ge k 56 with h7 | h7 <;>
    first
      | omega
      | (simp [h1, h2, h3, h4, h5, h6, h7, lt_eq_false, sub_lt_eq]
         try simp (disch := omega) only [BitVec.getLsbD_of_ge, Bool.or_false, Bool.false_or]
         first
           | (rw [show k / 8 = 0 by omega, show k % 8 = k by omega] <;> rfl)
           | (rw [show k / 8 = 1 by omega, show k % 8 = k - 8 by omega] <;> rfl)
           | (rw [show k / 8 = 2 by omega, show k % 8 = k - 16 by omega] <;> rfl)
           | (rw [show k / 8 = 3 by omega, show k % 8 = k - 24 by omega] <;> rfl)
           | (rw [show k / 8 = 4 by omega, show k % 8 = k - 32 by omega] <;> rfl)
           | (rw [show k / 8 = 5 by omega, show k % 8 = k - 40 by omega] <;> rfl)
           | (rw [show k / 8 = 6 by omega, show k % 8 = k - 48 by omega] <;> rfl)
           | (rw [show k / 8 = 7 by omega, show k % 8 = k - 56 by omega] <;> rfl))

theorem bits_eq_cnt (b : ByteArray) (q : Nat) : ∀ n ≤ 64, bits (rd64 b q).toNat n = cnt (bitAt b) (8 * q) n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [bits, cnt]; rw [ih (by omega), rd64_testBit _ _ _ (by omega)]

theorem popcount64_rd64 (b : ByteArray) (q : Nat) : popcount64 (rd64 b q) = cnt (bitAt b) (8 * q) 64 := by
  rw [popcount64_eq, bits_eq_cnt _ _ _ (Nat.le_refl _)]

/-- `popcount` conta os bits ligados. -/
theorem popcount_go_eq (b : ByteArray) (n i acc : Nat) (hi : i ≤ n) (hm : i % 8 = 0 ∨ n < i + 64) :
    popcount.go b n i acc = acc + cnt (bitAt b) i (n - i) := by
  fun_induction popcount.go b n i acc with
  | case1 i acc h1 ih =>
    rw [ih (by omega) (by omega), popcount64_rd64, show 8 * (i / 8) = i by omega, show n - i = 64 + (n - (i + 64)) by omega,
      cnt_add]; omega
  | case2 i acc h1 h2 ih =>
    simp only [dite_eq_ite] at ih
    rw [ih (by omega) (by omega), show n - i = 1 + (n - (i + 1)) by omega, cnt_add]; simp only [cnt, Nat.add_zero]; omega
  | case3 i acc h1 h2 => rw [show n - i = 0 by omega]; rfl

theorem popcount_eq (b : ByteArray) (n : Nat) : popcount b n = cnt (bitAt b) 0 n := by
  unfold popcount; rw [popcount_go_eq b n 0 0 (by omega) (by omega)]; simp

theorem usize_big : 2 ^ 32 ≤ USize.size := USize.le_size

theorem rangePop_go (bm : ByteArray) (hs : bm.size < USize.size) : ∀ (f : Nat) (q r b : USize) (acc : Nat), r.toNat ≤ b.toNat →
    b.toNat + 64 < USize.size → b.toNat - r.toNat < f → (q.toNat * 8 = r.toNat ∨ b.toNat < r.toNat + 64) →
    E.rangePop.go bm q r b acc f = acc + cnt (bitAt bm) r.toNat (b.toNat - r.toNat) := by
  intro f
  induction f with
  | zero => intro q r b acc _ _ h; omega
  | succ f ih =>
    intro q r b acc hr hb hf hq
    have e64 : (64 : USize).toNat = 64 := by
      rw [USize.toNat_ofNat]; apply Nat.mod_eq_of_lt; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have r64 : (r + 64).toNat = r.toNat + 64 := by rw [usize_toNat_add_lt _ _ (by omega), e64]
    have r1 : (r + 1).toNat = r.toNat + 1 := by rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp
    unfold E.rangePop.go
    by_cases h1 : r + 64 ≤ b
    · simp only [h1, ↓reduceIte]
      rw [USize.le_iff_toNat_le, r64] at h1
      have q8 : (q + 8).toNat = q.toNat + 8 := by
        rw [usize_toNat_add_lt _ _ (by rw [lit_toNat 8 (by decide)]; omega), lit_toNat 8 (by decide)]
      rw [ih _ _ _ _ (by omega) hb (by omega) (by omega), rdu64_eq, popcount64_rd64, r64,
        show 8 * q.toNat = r.toNat by omega, show b.toNat - r.toNat = 64 + (b.toNat - (r.toNat + 64)) by omega, cnt_add]; omega
    · simp only [h1, ↓reduceIte]
      rw [USize.le_iff_toNat_le, r64] at h1
      by_cases h2 : r < b
      · simp only [h2, ↓reduceIte]
        rw [USize.lt_iff_toNat_lt] at h2
        rw [ih _ _ _ _ (by omega) hb (by omega) (by omega), bitU_eq _ hs, r1,
          show b.toNat - r.toNat = 1 + (b.toNat - (r.toNat + 1)) by omega, cnt_add]; simp only [cnt, Nat.add_zero]; omega
      · simp only [h2, ↓reduceIte]
        rw [USize.lt_iff_toNat_lt] at h2
        rw [show b.toNat - r.toNat = 0 by omega]; rfl

theorem toUSize_toNat {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := toNat_ofNat_lt h

/-- `countValid` conta as linhas válidas. -/
theorem countValid_some (bm : ByteArray) (hs : bm.size < USize.size) {a b : Nat} (hab : a ≤ b) (ha : a % 8 = 0)
    (hb : b + 64 < USize.size) : E.countValid (some bm) a b = cnt (bitAt bm) a (b - a) := by
  have ta := toUSize_toNat (n := a) (by omega)
  have tb := toUSize_toNat (n := b) (by omega)
  have tq := toUSize_toNat (n := a / 8) (by omega)
  show E.rangePop.go bm _ _ _ 0 _ = _
  rw [rangePop_go bm hs _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), ta, tb]; simp

/-! ## Escrever, byte a byte -/

theorem u8_of_bits {x y : UInt8} (h : ∀ k < 8, x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) : x = y :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun k hk => h k hk)

/-- O byte `k` de uma palavra lida é o byte `k` a partir da posição lida. -/
theorem rd64_byte (a : ByteArray) (i k : Nat) (hk : k < 8) : (rd64 a i >>> (8 * k).toUInt64).toUInt8 = gb a (i + k) := by
  apply u8_of_bits
  intro j hj
  have h := rd64_testBit a i (8 * k + j) (by omega)
  unfold bitAt at h
  rw [bit_testBit _ _ (Nat.mod_lt _ (by omega)), show (8 * i + (8 * k + j)) / 8 = i + k by omega,
    show (8 * i + (8 * k + j)) % 8 = j by omega] at h
  have e : (8 * k).toUInt64.toNat = 8 * k := by simp; omega
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have : ((8 * k).toUInt64.toBitVec % 64).toNat = 8 * k := by
    rw [BitVec.toNat_umod]; show (8 * k).toUInt64.toNat % 64 = _; rw [e]; omega
  rw [this]; exact h

theorem gb_wr64 (a : ByteArray) (i j : Nat) (v : UInt64) (h : i + 8 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr64 a i v) j = if i ≤ j ∧ j < i + 8 then (v >>> (8 * (j - i)).toUInt64).toUInt8 else gb a j := by
  have hi : (USize.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  have hz := size_wr64 a i v
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    unfold wr64
    simp only [hi, h, and_self, ↓reduceDIte]
    unfold ByteArray.usetUInt64LE
    simp only [hi, getElem_set!']
    by_cases c : i ≤ j ∧ j < i + 8
    · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [c, ↓reduceIte]
      simp [show ¬ i + 7 = j by omega, show ¬ i + 6 = j by omega, show ¬ i + 5 = j by omega, show ¬ i + 4 = j by omega,
        show ¬ i + 3 = j by omega, show ¬ i + 2 = j by omega, show ¬ i + 1 = j by omega, show ¬ i = j by omega]
  · rw [gb_ge (by omega), gb_ge (by omega)]
    simp [show ¬ (i ≤ j ∧ j < i + 8) by omega]

/-- Mover uma palavra de 8 bytes. -/
theorem gb_mv64 (a b : ByteArray) (i p j : Nat) (h : i + 8 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr64 a i (rd64 b p)) j = if i ≤ j ∧ j < i + 8 then gb b (p + (j - i)) else gb a j := by
  rw [gb_wr64 _ _ _ _ h hs]
  split
  · rw [rd64_byte _ _ _ (by omega)]
  · rfl

theorem rd32_testBit (a : ByteArray) (i k : Nat) (hk : k < 32) : (rd32 a i).toNat.testBit k = bitAt a (8 * i + k) := by
  unfold bitAt
  rw [bit_testBit _ _ (Nat.mod_lt _ (by omega)), rd32_bytes, show (8 * i + k) / 8 = i + k / 8 by omega, show (8 * i + k) % 8 = k % 8 by omega]
  have t : ∀ j, (gb a (i + k / 8)).toNat.testBit j = (gb a (i + k / 8)).toBitVec.getLsbD j := fun _ => rfl
  rw [t, show ∀ x : UInt32, x.toNat.testBit k = x.toBitVec.getLsbD k from fun _ => rfl]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.shiftLeft_eq']
  simp [hk]
  rcases Nat.lt_or_ge k 8 with h1 | h1 <;>
    rcases Nat.lt_or_ge k 16 with h2 | h2 <;>
    rcases Nat.lt_or_ge k 24 with h3 | h3 <;>
    first
      | omega
      | (simp [h1, h2, h3, lt_eq_false, sub_lt_eq]
         try simp (disch := omega) only [BitVec.getLsbD_of_ge, Bool.or_false, Bool.false_or]
         first
           | (rw [show k / 8 = 0 by omega, show k % 8 = k by omega] <;> rfl)
           | (rw [show k / 8 = 1 by omega, show k % 8 = k - 8 by omega] <;> rfl)
           | (rw [show k / 8 = 2 by omega, show k % 8 = k - 16 by omega] <;> rfl)
           | (rw [show k / 8 = 3 by omega, show k % 8 = k - 24 by omega] <;> rfl))

theorem rd32_byte (a : ByteArray) (i k : Nat) (hk : k < 4) : (rd32 a i >>> (8 * k).toUInt32).toUInt8 = gb a (i + k) := by
  apply u8_of_bits
  intro j hj
  have h := rd32_testBit a i (8 * k + j) (by omega)
  unfold bitAt at h
  rw [bit_testBit _ _ (Nat.mod_lt _ (by omega)), show (8 * i + (8 * k + j)) / 8 = i + k by omega,
    show (8 * i + (8 * k + j)) % 8 = j by omega] at h
  have e : (8 * k).toUInt32.toNat = 8 * k := by simp; omega
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have : ((8 * k).toUInt32.toBitVec % 32).toNat = 8 * k := by
    rw [BitVec.toNat_umod]; show (8 * k).toUInt32.toNat % 32 = _; rw [e]; omega
  rw [this]; exact h

theorem gb_wr32 (a : ByteArray) (i j : Nat) (v : UInt32) (h : i + 4 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr32 a i v) j = if i ≤ j ∧ j < i + 4 then (v >>> (8 * (j - i)).toUInt32).toUInt8 else gb a j := by
  have hi : (USize.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  have hz := size_wr32 a i v
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    unfold wr32
    simp only [hi, h, and_self, ↓reduceDIte]
    unfold ByteArray.usetUInt32LE
    simp only [hi, getElem_set!']
    by_cases c : i ≤ j ∧ j < i + 4
    · obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · simp only [c, ↓reduceIte]
      simp [show ¬ i + 3 = j by omega, show ¬ i + 2 = j by omega, show ¬ i + 1 = j by omega, show ¬ i = j by omega]
  · rw [gb_ge (by omega), gb_ge (by omega)]
    simp [show ¬ (i ≤ j ∧ j < i + 4) by omega]

/-- Mover uma palavra de 4 bytes. -/
theorem gb_mv32 (a b : ByteArray) (i p j : Nat) (h : i + 4 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr32 a i (rd32 b p)) j = if i ≤ j ∧ j < i + 4 then gb b (p + (j - i)) else gb a j := by
  rw [gb_wr32 _ _ _ _ h hs]
  split
  · rw [rd32_byte _ _ _ (by omega)]
  · rfl

theorem gb_append (a b : ByteArray) (j : Nat) : gb (a ++ b) j = if j < a.size then gb a j else gb b (j - a.size) := by
  split
  · rename_i h
    rw [gb_lt (by simp; omega), gb_lt h, ByteArray.getElem_append_left h]
  · rename_i h
    by_cases c : j - a.size < b.size
    · rw [gb_lt (by simp; omega), gb_lt c, ByteArray.getElem_append_right (by omega)]
    · rw [gb_ge (by simp; omega), gb_ge (by omega)]

theorem gb_extract' (b : ByteArray) (s e j : Nat) : gb (b.extract s e) j = if s + j < e then gb b (s + j) else 0 := by
  by_cases c : s + j < e
  · simp only [c, ↓reduceIte]
    by_cases d : s + j < b.size
    · rw [gb_lt (by simp; omega), gb_lt d]; simp [ByteArray.getElem_extract]
    · rw [gb_ge (by simp; omega), gb_ge (by omega)]
  · simp only [c, ↓reduceIte]; rw [gb_ge (by simp; omega)]

/-- Copiar um trecho, byte a byte. -/
theorem gb_copySlice (src dst : ByteArray) (s d len j : Nat) (ex : Bool) (h1 : s + len ≤ src.size) (h2 : d + len ≤ dst.size) :
    gb (src.copySlice s dst d len ex) j = if d ≤ j ∧ j < d + len then gb src (s + (j - d)) else gb dst j := by
  rw [ByteArray.copySlice_eq_append]
  have e : min len (src.data.size - s) = len := by simp only [ByteArray.size_data]; omega
  have z1 : (dst.extract 0 d).size = d := by simp; omega
  have z2 : (src.extract s (s + len)).size = len := by simp; omega
  rw [e, ByteArray.append_assoc, gb_append, z1, gb_append, z2, gb_extract', gb_extract', gb_extract']
  by_cases c1 : j < d
  · simp [c1, show ¬ d ≤ j by omega]
  · by_cases c2 : j < d + len
    · simp [c1, c2, show d ≤ j by omega, show j - d < len by omega]
    · simp only [c1, c2, ↓reduceIte, show ¬ j - d < len by omega, and_false, ByteArray.size_data]
      rw [show d + len + (j - d - len) = j by omega]
      split
      · rfl
      · rw [gb_ge (by omega)]

theorem size_copySlice (src dst : ByteArray) (s d len : Nat) (ex : Bool) (h1 : s + len ≤ src.size) (h2 : d + len ≤ dst.size) :
    (src.copySlice s dst d len ex).size = dst.size := by
  rw [ByteArray.copySlice_eq_append]; simp; omega

theorem gb_replicate (n i : Nat) : gb (ByteArray.replicate n 0) i = 0 := by
  by_cases c : i < (ByteArray.replicate n 0).size
  · rw [gb_lt c]; simp [ByteArray.replicate, ByteArray.getElem_eq_getElem_data]
  · rw [gb_ge (by omega)]

theorem bitAt_congr {a b : ByteArray} {i j : Nat} (h : gb a (i / 8) = gb b (j / 8)) (hm : i % 8 = j % 8) : bitAt a i = bitAt b j := by
  unfold bitAt; rw [h, hm]

theorem bitAt_zero {a : ByteArray} {i : Nat} (h : gb a (i / 8) = 0) : bitAt a i = false := by
  unfold bitAt; rw [h]; simp

/-! ## Escrever bits -/

theorem size_wru8 (a : ByteArray) (i : USize) (v : UInt8) : (wru8 a i v).size = a.size := by
  unfold wru8; split
  · simp [← ByteArray.size_data, ByteArray.uset]
  · rfl

theorem bitAt_wr8 (a : ByteArray) (p i : Nat) (v : UInt8) (h : p < a.size) :
    bitAt (wr8 a p v) i = if i / 8 = p then v.toNat.testBit (i % 8) else bitAt a i := by
  unfold bitAt
  rw [gb_wr8 _ _ _ _ h]
  split
  · rw [bit_testBit _ _ (Nat.mod_lt _ (by omega))]
  · rfl

theorem bitAt_testBit (a : ByteArray) (i : Nat) : bitAt a i = (gb a (i / 8)).toNat.testBit (i % 8) := by
  unfold bitAt; rw [bit_testBit _ _ (Nat.mod_lt _ (by omega))]

/-- Os `r` bits baixos de um byte. -/
theorem low_bits (x : UInt8) (r k : Nat) (hr : r < 8) (hk : k < 8) :
    (x &&& (((1 : UInt8) <<< r.toUInt8) - 1)).toNat.testBit k = (decide (k < r) && x.toNat.testBit k) := by
  have : ∀ x : BitVec 8, ∀ r k : Fin 8, (UInt8.ofBitVec x &&& (((1 : UInt8) <<< r.val.toUInt8) - 1)).toNat.testBit k.val =
      (decide (k < r) && x.toNat.testBit k.val) := by decide +kernel
  exact this x.toBitVec ⟨r, hr⟩ ⟨k, hk⟩

/-- `setRange` liga os bits `[r, stop)` e mais nenhum. -/
theorem setRange_bits (b : ByteArray) (r stop : Nat) (hs : stop ≤ 8 * b.size) (hu : b.size < USize.size) :
    (setRange b r stop).size = b.size ∧ ∀ i, bitAt (setRange b r stop) i = (bitAt b i || decide (r ≤ i ∧ i < stop)) := by
  fun_induction setRange b r stop with
  | case1 b r h1 h2 ih =>
    simp at h2
    have hz := size_wr64 b (r / 8) 0xFFFFFFFFFFFFFFFF
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
    refine ⟨by omega, fun i => ?_⟩
    rw [i2]
    by_cases c : r ≤ i ∧ i < r + 64
    · rw [bitAt_ff (by rw [gb_wr64_ones _ _ _ (by omega) hu]; simp; omega)]
      simp; omega
    · rw [bitAt_congr (b := b) (j := i) (by rw [gb_wr64_ones _ _ _ (by omega) hu]; simp; omega) rfl]
      congr 1; simp only [decide_eq_decide]; omega
  | case2 b r h1 h2 h3 ih =>
    simp at h3
    have hz := size_wr8 b (r / 8) 0xff
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
    refine ⟨by omega, fun i => ?_⟩
    rw [i2]
    by_cases c : r ≤ i ∧ i < r + 8
    · rw [bitAt_ff (by rw [gb_wr8 _ _ _ _ (by omega)]; simp; omega)]
      simp; omega
    · rw [bitAt_congr (b := b) (j := i) (by rw [gb_wr8 _ _ _ _ (by omega)]; simp; omega) rfl]
      congr 1; simp only [decide_eq_decide]; omega
  | case3 b r h1 h2 h3 ih =>
    have hz : (setBit b r).size = b.size := size_wr8 ..
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega)
    refine ⟨by omega, fun i => ?_⟩
    rw [i2, bitAt_setBit _ _ _ (by omega), Bool.or_assoc]
    congr 1
    rw [← Bool.decide_or]; simp only [decide_eq_decide]; omega
  | case4 b r h => exact ⟨rfl, fun i => by simp [show ¬ (r ≤ i ∧ i < stop) by omega]⟩

/-- O laço de `orBits` com destino alinhado a byte. -/
theorem orBitsGo_bits {src d0 : ByteArray} {sb q c : Nat} (hc : c < 2 ^ 62) (hs : src.size < USize.size) (hd : d0.size < USize.size)
    (h1 : sb + (c + 7) / 8 ≤ src.size) (h2 : q + (c + 7) / 8 ≤ d0.size) :
    ∀ (f j : Nat) (d : ByteArray), d.size = d0.size → j ≤ (c + 7) / 8 → (c + 7) / 8 - j < f →
      (∀ i, bitAt d i = if i < 8 * q then bitAt d0 i else (decide (i < 8 * q + min c (8 * j)) && bitAt src (8 * sb + (i - 8 * q)))) →
      let r := orBitsGo src d sb.toUSize q.toUSize 0 c.toUInt64 j.toUInt64 f
      r.size = d0.size ∧ ∀ i, bitAt r i = if i < 8 * q then bitAt d0 i else (decide (i < 8 * q + c) && bitAt src (8 * sb + (i - 8 * q))) := by
  have hU := usize_big
  have hL : USize.size ≤ 2 ^ 64 := usize_le
  intro f
  induction f with
  | zero => intro j d _ _ h; omega
  | succ f ih =>
    intro j d hdz hj hf hI
    dsimp only
    unfold orBitsGo
    have tj : j.toUInt64.toNat = j := by simp; omega
    have tc : c.toUInt64.toNat = c := by simp; omega
    have tj8 : (j.toUInt64 * 8).toNat = j * 8 := by rw [UInt64.toNat_mul, tj]; show j * 8 % _ = _; omega
    have hcond : j.toUInt64 * 8 < c.toUInt64 ↔ j * 8 < c := by rw [UInt64.lt_iff_toNat_lt, tj8, tc]
    by_cases h : j * 8 < c
    · simp only [hcond, h, ↓reduceIte, beq_self_eq_true]
      have e1 : (sb.toUSize + j.toUInt64.toUSize).toNat = sb + j := by
        have : j.toUInt64.toUSize.toNat = j := by rw [UInt64.toNat_toUSize, tj]; exact Nat.mod_eq_of_lt (by show j < USize.size; omega)
        rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), this]; omega), toUSize_toNat (by omega), this]
      have e2 : (q.toUSize + j.toUInt64.toUSize).toNat = q + j := by
        have : j.toUInt64.toUSize.toNat = j := by rw [UInt64.toNat_toUSize, tj]; exact Nat.mod_eq_of_lt (by show j < USize.size; omega)
        rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), this]; omega), toUSize_toNat (by omega), this]
      rw [gbu_eq _ hs, gbu_eq _ (by omega), wru8_eq _ _ (by omega), e1, e2]
      have ej : j.toUInt64 + 1 = (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.1; rw [UInt64.toNat_add, tj]; simp
      rw [ej]
      refine ih (j + 1) _ (by rw [size_wr8]; exact hdz) (by omega) (by omega) ?_
      have erem : (c.toUInt64 - j.toUInt64 * 8).toNat = c - j * 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, tj8, tc]; omega), tj8, tc]
      have hv : ∀ k < 8, (if c.toUInt64 - j.toUInt64 * 8 ≥ 8 then gb src (sb + j) else
          gb src (sb + j) &&& (((1 : UInt8) <<< (c.toUInt64 - j.toUInt64 * 8).toUInt8) - 1)).toNat.testBit k =
          (decide (k < c - j * 8) && (gb src (sb + j)).toNat.testBit k) := by
        intro k hk
        have e8 : c.toUInt64 - j.toUInt64 * 8 ≥ 8 ↔ 8 ≤ c - j * 8 := by
          show (8 : UInt64) ≤ _ ↔ _
          rw [UInt64.le_iff_toNat_le, erem]; rfl
        by_cases g : 8 ≤ c - j * 8
        · simp only [e8, g, ↓reduceIte]; simp [show k < c - j * 8 by omega]
        · simp only [e8, g, ↓reduceIte]
          have : (c.toUInt64 - j.toUInt64 * 8).toUInt8 = (c - j * 8).toUInt8 := by
            apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, erem]; simp
          rw [this, low_bits _ _ _ (by omega) hk]
      generalize (if c.toUInt64 - j.toUInt64 * 8 ≥ 8 then gb src (sb + j) else
          gb src (sb + j) &&& (((1 : UInt8) <<< (c.toUInt64 - j.toUInt64 * 8).toUInt8) - 1)) = v at hv ⊢
      intro i
      rw [bitAt_wr8 _ _ _ _ (by omega)]
      split
      · rename_i hi
        rw [UInt8.toNat_or, Nat.testBit_or, hv _ (Nat.mod_lt _ (by omega)), ← hi, ← bitAt_testBit, hI i]
        have : bitAt src (8 * sb + (i - 8 * q)) = (gb src (sb + j)).toNat.testBit (i % 8) := by
          rw [bitAt_testBit, show (8 * sb + (i - 8 * q)) / 8 = sb + j by omega, show (8 * sb + (i - 8 * q)) % 8 = i % 8 by omega]
        simp only [show ¬ i < 8 * q by omega, ↓reduceIte, this, show ¬ i < 8 * q + min c (8 * j) by omega, decide_false, Bool.false_and,
          Bool.false_or]
        congr 1; simp only [decide_eq_decide]; omega
      · rename_i hi
        rw [hI i]
        split
        · rfl
        · congr 1; simp only [decide_eq_decide]; omega
    · simp only [hcond, h, ↓reduceIte]
      refine ⟨hdz, fun i => ?_⟩
      rw [hI i, show min c (8 * j) = c by omega]

/-- `orBits` com destino alinhado a byte e zerado dali em diante. -/
theorem orBits_bits {src dst : ByteArray} {sb row c : Nat} (hc60 : c < 2 ^ 62) (hs : src.size < USize.size) (hd : dst.size < USize.size)
    (hr : row % 8 = 0) (h1 : sb + (c + 7) / 8 ≤ src.size) (h2 : row / 8 + (c + 7) / 8 ≤ dst.size)
    (hz : ∀ i, row ≤ i → bitAt dst i = false) :
    (orBits src sb dst row c).size = dst.size ∧ ∀ i, bitAt (orBits src sb dst row c) i =
      if i < row then bitAt dst i else (decide (i < row + c) && bitAt src (8 * sb + (i - row))) := by
  unfold orBits
  by_cases hc : c % 8 = 0
  · simp only [hr, hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine ⟨size_copySlice _ _ _ _ _ _ (by omega) (by omega), fun i => ?_⟩
    have hg := gb_copySlice src dst sb (row / 8) (c / 8) (i / 8) false (by omega) (by omega)
    by_cases g : i < row
    · simp only [g, ↓reduceIte]
      exact bitAt_congr (by rw [hg]; simp; omega) rfl
    · simp only [g, ↓reduceIte]
      by_cases g2 : i < row + c
      · simp only [g2, decide_true, Bool.true_and]
        refine bitAt_congr ?_ (by omega)
        rw [hg]; simp only [show row / 8 ≤ i / 8 ∧ i / 8 < row / 8 + c / 8 by omega, and_self, ↓reduceIte]
        congr 1; omega
      · simp only [g2, decide_false, Bool.false_and]
        exact (bitAt_congr (b := dst) (j := i) (by rw [hg]; simp; omega) rfl).trans (hz i (by omega))
  · simp only [hr, show (c % 8 == 0) = false by simpa using hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have e : 8 * (row / 8) = row := by omega
    have := orBitsGo_bits (sb := sb) (q := row / 8) (c := c) hc60 hs hd h1 h2 ((c + 7) / 8 + 1) 0 dst rfl (by omega) (by omega)
      (by intro i; split
          · rfl
          · rw [hz i (by omega)]; simp; omega)
    rw [e] at this
    exact this

end Tabulean.Parquet
