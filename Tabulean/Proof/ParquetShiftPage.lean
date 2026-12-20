import Tabulean.Proof.ParquetShift
import Tabulean.Proof.ParquetNulls

/-! # Decodificar uma página em qualquer linha: bits e página inteira

`orBits_any` diz que bits `orBits` escreve, com qualquer alinhamento (as páginas de um arquivo de outra ferramenta podem
começar em qualquer linha). `decodeInto_pair` junta tudo: a mesma página, decodificada no buffer do arquivo inteiro e no do
row group, deixa as mesmas linhas nos dois. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

theorem shl_bit (v : UInt8) (s k : Nat) (hs : s < 8) (hk : k < 8) :
    (v <<< s.toUInt8).toNat.testBit k = (decide (s ≤ k) && v.toNat.testBit (k - s)) := by
  have : ∀ x : BitVec 8, ∀ s k : Fin 8, (UInt8.ofBitVec x <<< s.val.toUInt8).toNat.testBit k.val =
      (decide (s ≤ k) && x.toNat.testBit (k.val - s.val)) := by decide +kernel
  exact this v.toBitVec ⟨s, hs⟩ ⟨k, hk⟩

theorem shr_bit (v : UInt8) (s k : Nat) (hs : s < 8) (h0 : 0 < s) (hk : k < 8) :
    (v >>> (8 - s.toUInt8)).toNat.testBit k = v.toNat.testBit (k + 8 - s) := by
  have : ∀ x : BitVec 8, ∀ s k : Fin 8, 0 < s → (UInt8.ofBitVec x >>> (8 - s.val.toUInt8)).toNat.testBit k.val =
      x.toNat.testBit (k.val + 8 - s.val) := by decide +kernel
  exact this v.toBitVec ⟨s, hs⟩ ⟨k, hk⟩ h0

theorem bitAt_or8 (a : ByteArray) (p i : Nat) (v : UInt8) :
    bitAt (wr8 a p (gb a p ||| v)) i = (bitAt a i || (decide (i / 8 = p ∧ p < a.size) && v.toNat.testBit (i % 8))) := by
  by_cases h : p < a.size
  · rw [bitAt_wr8 _ _ _ _ h]
    split
    · rename_i c; rw [UInt8.toNat_or, Nat.testBit_or, bitAt_testBit a i, c]; simp [h]
    · rename_i c; simp [c]
  · have : wr8 a p (gb a p ||| v) = a := by unfold wr8; rw [dite_eq_right h]
    rw [this]; simp [h]

/-- O laço de `orBits`, com destino em qualquer alinhamento. -/
theorem orBitsGo_any {src d0 : ByteArray} {sb row c : Nat} (hc : c < 2 ^ 62) (hs : src.size < USize.size) (hd : d0.size < USize.size)
    (h1 : sb + (c + 7) / 8 < USize.size) (h2 : row + c ≤ 8 * d0.size) :
    ∀ (f j : Nat) (d : ByteArray), d.size = d0.size → j ≤ (c + 7) / 8 → (c + 7) / 8 - j < f →
      (∀ i, bitAt d i = if i < row then bitAt d0 i else (decide (i < row + min c (8 * j)) && bitAt src (8 * sb + (i - row)))) →
      let r := orBitsGo src d sb.toUSize (row / 8).toUSize (row % 8).toUInt8 c.toUInt64 j.toUInt64 f
      r.size = d0.size ∧ ∀ i, bitAt r i = if i < row then bitAt d0 i else (decide (i < row + c) && bitAt src (8 * sb + (i - row))) := by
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
    · simp only [hcond, h, ↓reduceIte]
      have tu : j.toUInt64.toUSize.toNat = j := by rw [UInt64.toNat_toUSize, tj]; exact Nat.mod_eq_of_lt (by show j < USize.size; omega)
      have e1 : (sb.toUSize + j.toUInt64.toUSize).toNat = sb + j := by
        rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), tu]; omega), toUSize_toNat (by omega), tu]
      have e2 : ((row / 8).toUSize + j.toUInt64.toUSize).toNat = row / 8 + j := by
        rw [usize_toNat_add_lt _ _ (by rw [toUSize_toNat (by omega), tu]; omega), toUSize_toNat (by omega), tu]
      have e3 : ((row / 8).toUSize + j.toUInt64.toUSize + 1).toNat = row / 8 + j + 1 := by
        rw [usize_toNat_add_lt _ _ (by rw [e2]; simp; omega), e2]; simp
      have ej : j.toUInt64 + 1 = (j + 1).toUInt64 := by
        apply UInt64.toNat_inj.1; rw [UInt64.toNat_add, tj]; simp
      have erem : (c.toUInt64 - j.toUInt64 * 8).toNat = c - j * 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, tj8, tc]; omega), tj8, tc]
      rw [gbu_eq _ hs, gbu_eq _ (by omega), gbu_eq _ (by omega), e1, e2, e3, ej]
      have hv : ∀ k, (if c.toUInt64 - j.toUInt64 * 8 ≥ 8 then gb src (sb + j) else
          gb src (sb + j) &&& (((1 : UInt8) <<< (c.toUInt64 - j.toUInt64 * 8).toUInt8) - 1)).toNat.testBit k =
          (decide (k < 8 ∧ k < c - j * 8) && bitAt src (8 * (sb + j) + k)) := by
        intro k
        by_cases hk : k < 8
        · have hb : bitAt src (8 * (sb + j) + k) = (gb src (sb + j)).toNat.testBit k := by
            rw [bitAt_testBit, show (8 * (sb + j) + k) / 8 = sb + j by omega, show (8 * (sb + j) + k) % 8 = k by omega]
          rw [hb]
          have e8 : c.toUInt64 - j.toUInt64 * 8 ≥ 8 ↔ 8 ≤ c - j * 8 := by
            show (8 : UInt64) ≤ _ ↔ _
            rw [UInt64.le_iff_toNat_le, erem]; rfl
          by_cases g : 8 ≤ c - j * 8
          · simp only [e8, g, ↓reduceIte]; simp [hk, show k < c - j * 8 by omega]
          · simp only [e8, g, ↓reduceIte]
            have : (c.toUInt64 - j.toUInt64 * 8).toUInt8 = (c - j * 8).toUInt8 := by
              apply UInt8.toNat_inj.1; rw [UInt64.toNat_toUInt8, erem]; simp
            rw [this, low_bits _ _ _ (by omega) hk]; simp [hk]
        · simp only [hk, false_and, decide_false, Bool.false_and]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      generalize (if c.toUInt64 - j.toUInt64 * 8 ≥ 8 then gb src (sb + j) else
          gb src (sb + j) &&& (((1 : UInt8) <<< (c.toUInt64 - j.toUInt64 * 8).toUInt8) - 1)) = v at hv ⊢
      have hsz : (row % 8).toUInt8 == 0 ↔ row % 8 = 0 := by
        simp only [beq_iff_eq]; rw [← UInt8.toNat_inj]; simp; omega
      -- os oito bits novos caem nas linhas `[row + 8j, row + 8j + 8)`
      have fin : ∀ i, (bitAt d i || (decide (row + 8 * j ≤ i ∧ i < row + 8 * j + 8) && v.toNat.testBit (i - row - 8 * j))) =
          if i < row then bitAt d0 i else (decide (i < row + min c (8 * (j + 1))) && bitAt src (8 * sb + (i - row))) := by
        intro i
        rw [hI i, hv]
        by_cases c1 : i < row
        · simp [c1, show ¬ row + 8 * j ≤ i by omega]
        · simp only [c1, ↓reduceIte]
          by_cases c2 : row + 8 * j ≤ i ∧ i < row + 8 * j + 8
          · rw [show 8 * (sb + j) + (i - row - 8 * j) = 8 * sb + (i - row) by omega]
            simp only [c2, and_self, decide_true, Bool.true_and, show ¬ i < row + min c (8 * j) by omega, decide_false, Bool.false_and, Bool.false_or]
            congr 1; simp only [decide_eq_decide]; omega
          · simp only [c2, decide_false, Bool.false_and, Bool.or_false]
            congr 1; simp only [decide_eq_decide]; omega
      by_cases s0 : row % 8 = 0
      · rw [ite_eq_left (hsz.2 s0), wru8_eq _ _ (by omega), e2]
        refine ih (j + 1) _ (by rw [size_wr8]; exact hdz) (by omega) (by omega) fun i => ?_
        rw [← fin i, bitAt_or8]
        congr 1
        by_cases g : row + 8 * j ≤ i ∧ i < row + 8 * j + 8
        · simp only [g, and_self, decide_true, Bool.true_and, show i / 8 = row / 8 + j ∧ row / 8 + j < d.size by omega]
          congr 1; omega
        · simp only [g, show ¬ (i / 8 = row / 8 + j ∧ row / 8 + j < d.size) by omega, decide_false, Bool.false_and]
      · rw [ite_eq_right (fun h => s0 (hsz.1 h)), wru8_eq _ _ (by rw [size_wru8]; omega), wru8_eq _ _ (by omega), e2, e3]
        have o1 : gb d (row / 8 + j + 1) = gb (wr8 d (row / 8 + j) (gb d (row / 8 + j) ||| v <<< (row % 8).toUInt8)) (row / 8 + j + 1) := by
          rw [gb_wr8 _ _ _ _ (by omega), ite_eq_right (by omega)]
        rw [o1]
        refine ih (j + 1) _ (by rw [size_wr8, size_wr8]; exact hdz) (by omega) (by omega) fun i => ?_
        rw [← fin i, bitAt_or8, bitAt_or8, size_wr8, Bool.or_assoc]
        congr 1
        have hm := Nat.mod_lt i (show 8 > 0 by omega)
        rw [shl_bit _ _ _ (Nat.mod_lt _ (by omega)) hm, shr_bit _ _ _ (Nat.mod_lt _ (by omega)) (by omega) hm]
        by_cases g : row + 8 * j ≤ i ∧ i < row + 8 * j + 8
        · simp only [g, and_self, decide_true, Bool.true_and]
          by_cases g2 : i / 8 = row / 8 + j
          · simp only [g2, show row / 8 + j < d.size by omega, and_self, decide_true, Bool.true_and, show row % 8 ≤ i % 8 by omega,
              show ¬ (row / 8 + j = row / 8 + j + 1 ∧ row / 8 + j + 1 < d.size) by omega, decide_false, Bool.false_and, Bool.or_false]
            congr 1; omega
          · by_cases g3 : row / 8 + j + 1 < d.size
            · simp only [g3, show i / 8 = row / 8 + j + 1 by omega, and_self, decide_true, Bool.true_and,
                show ¬ (row / 8 + j + 1 = row / 8 + j) by omega, false_and, decide_false, Bool.false_and, Bool.false_or]
              congr 1; omega
            · rw [hv (i - row - 8 * j)]
              simp only [g2, g3, and_false, false_and, decide_false, Bool.false_and, Bool.false_or]
              simp; intro _ _; omega
        · simp only [g, decide_false, Bool.false_and]
          by_cases g2 : i / 8 = row / 8 + j
          · simp only [show ¬ row % 8 ≤ i % 8 by omega, decide_false, Bool.false_and, Bool.and_false, Bool.false_or,
              show ¬ (i / 8 = row / 8 + j + 1 ∧ row / 8 + j + 1 < d.size) by omega]
          · simp only [g2, false_and, decide_false, Bool.false_and, Bool.false_or]
            rw [hv]; simp; intros; omega
    · simp only [hcond, h, ↓reduceIte]
      refine ⟨hdz, fun i => ?_⟩
      rw [hI i, show min c (8 * j) = c by omega]

/-- **`orBits` em qualquer alinhamento**, num destino zerado da linha `row` em diante. -/
theorem orBits_any {src dst : ByteArray} {sb row c : Nat} (hc60 : c < 2 ^ 62) (hs : src.size < USize.size) (hd : dst.size < USize.size)
    (h1 : c = 0 ∨ sb + (c + 7) / 8 < USize.size) (h2 : row + c ≤ 8 * dst.size) (hz : ∀ i, row ≤ i → bitAt dst i = false) :
    (orBits src sb dst row c).size = dst.size ∧ ∀ i, bitAt (orBits src sb dst row c) i =
      if i < row then bitAt dst i else (decide (i < row + c) && bitAt src (8 * sb + (i - row))) := by
  unfold orBits
  by_cases hc : row % 8 = 0 ∧ c % 8 = 0
  · simp only [hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    obtain ⟨g1, g2⟩ := copySlice_any src dst sb (row / 8) (c / 8) false (by omega)
    refine ⟨g1, fun i => ?_⟩
    have hg := g2 (i / 8)
    by_cases g : i < row
    · simp only [g, ↓reduceIte]
      exact bitAt_congr (by rw [hg, ite_eq_right (by omega)]) rfl
    · simp only [g, ↓reduceIte]
      by_cases g2 : i < row + c
      · simp only [g2, decide_true, Bool.true_and]
        by_cases g3 : i / 8 < row / 8 + min (c / 8) (src.size - sb)
        · rw [ite_eq_left (by omega)] at hg
          exact bitAt_congr (by rw [hg]; congr 1; omega) (by omega)
        · rw [ite_eq_right (by omega)] at hg
          rw [(bitAt_congr (b := dst) (j := i) hg rfl).trans (hz i (by omega))]
          exact (bitAt_zero (gb_ge (by omega))).symm
      · simp only [g2, decide_false, Bool.false_and]
        exact (bitAt_congr (b := dst) (j := i) (by rw [hg, ite_eq_right (by omega)]) rfl).trans (hz i (by omega))
  · rw [ite_eq_right (by simpa using hc)]
    rcases Nat.eq_zero_or_pos c with c0 | c0
    · subst c0
      have : orBitsGo src dst sb.toUSize (row / 8).toUSize (row % 8).toUInt8 (0 : Nat).toUInt64 0 ((0 + 7) / 8 + 1) = dst := by
        simp [orBitsGo]
      rw [this]
      refine ⟨rfl, fun i => ?_⟩
      split
      · rfl
      · rw [hz i (by omega)]; simp; omega
    · exact orBitsGo_any hc60 hs hd (h1.resolve_left (by omega)) h2 ((c + 7) / 8 + 1) 0 dst rfl (by omega) (by omega)
        (by intro i; split
            · rfl
            · rw [hz i (by omega)]; simp; omega)

/-! ## Uma linha de um buffer de valores -/

/-- A linha `i` de `a` e a linha `j` de `b` têm o mesmo conteúdo. -/
def RowEq (t : DType) (a : ByteArray) (i : Nat) (b : ByteArray) (j : Nat) : Prop :=
  if t = .bool then bitAt a i = bitAt b j else ∀ k < width t, gb a (i * width t + k) = gb b (j * width t + k)

/-- Nada foi escrito da linha `r` em diante. -/
def Blank (t : DType) (a : ByteArray) (r : Nat) : Prop :=
  if t = .bool then ∀ i, r ≤ i → bitAt a i = false else ∀ j, r * width t ≤ j → gb a j = 0

def VSize (t : DType) (a : ByteArray) (n : Nat) : Prop := a.size = if t = .bool then (n + 7) / 8 else n * width t

theorem RowEq.refl (t : DType) (a : ByteArray) (i : Nat) : RowEq t a i a i := by unfold RowEq; split <;> simp
theorem RowEq.trans {t : DType} {a b c : ByteArray} {i j k : Nat} (h : RowEq t a i b j) (g : RowEq t b j c k) : RowEq t a i c k := by
  unfold RowEq at *
  split
  · rename_i c; rw [ite_eq_left c] at h g; exact h.trans g
  · rename_i c; rw [ite_eq_right c] at h g; exact fun x hx => (h x hx).trans (g x hx)
theorem RowEq.symm {t : DType} {a b : ByteArray} {i j : Nat} (h : RowEq t a i b j) : RowEq t b j a i := by
  unfold RowEq at *
  split
  · rename_i c; rw [ite_eq_left c] at h; exact h.symm
  · rename_i c; rw [ite_eq_right c] at h; exact fun x hx => (h x hx).symm

/-- O resultado de decodificar os valores de uma página de `nv` linhas, na linha `R` de `S` (de `n`) e na linha `r` de `s` (de `m`). -/
structure PageEq (t : DType) (n m R r nv : Nat) (S S' s s' : ByteArray) : Prop where
  zS : VSize t S' n
  zs : VSize t s' m
  oldS : ∀ i < R, RowEq t S' i S i
  olds : ∀ i < r, RowEq t s' i s i
  new : ∀ i < nv, RowEq t S' (R + i) s' (r + i)
  blankS : Blank t S' (R + nv)
  blanks : Blank t s' (r + nv)

theorem PageEq.of_twin {t : DType} {n m R r nv w : Nat} {S S' s s' : ByteArray} (ht : t ≠ .bool) (hw : width t = w)
    (hS : VSize t S n) (hs : VSize t s m) (bS : Blank t S R) (bs : Blank t s r) (h : Twin (R * w) (r * w) (nv * w) S S' s s') :
    PageEq t n m R r nv S S' s s' := by
  subst hw
  unfold VSize at hS hs
  unfold Blank at bS bs
  rw [ite_eq_right ht] at hS hs bS bs
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · unfold VSize; rw [ite_eq_right ht, h.za, hS]
  · unfold VSize; rw [ite_eq_right ht, h.zb, hs]
  · unfold RowEq; rw [ite_eq_right ht]; intro k hk
    have : i * width t + width t ≤ R * width t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    exact h.ka _ (by omega)
  · unfold RowEq; rw [ite_eq_right ht]; intro k hk
    have : i * width t + width t ≤ r * width t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    exact h.kb _ (by omega)
  · unfold RowEq; rw [ite_eq_right ht]; intro k hk
    have : i * width t + width t ≤ nv * width t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, Nat.add_assoc]
    exact h.eq (fun j hj => by rw [bS _ (by omega), bs _ (by omega)]) _ (by omega)
  · unfold Blank; rw [ite_eq_right ht]; intro j hj
    rw [Nat.add_mul] at hj; rw [h.ka _ (by omega)]; exact bS _ (by omega)
  · unfold Blank; rw [ite_eq_right ht]; intro j hj
    rw [Nat.add_mul] at hj; rw [h.kb _ (by omega)]; exact bs _ (by omega)

theorem PageEq.of_bits {n m R r nv : Nat} {S s src : ByteArray} {sb : Nat} (hn : n * 8 < USize.size) (hm : m * 8 < USize.size)
    (hS : VSize .bool S n) (hs : VSize .bool s m) (bS : Blank .bool S R) (bs : Blank .bool s r) (h1 : R + nv ≤ n) (h2 : r + nv ≤ m)
    (hsrc : src.size < USize.size) (hb : nv = 0 ∨ sb + (nv + 7) / 8 < USize.size) :
    PageEq .bool n m R r nv S (orBits src sb S R nv) s (orBits src sb s r nv) := by
  have hL := usize_le
  simp only [VSize, Blank, ↓reduceIte] at hS hs bS bs
  obtain ⟨a1, a2⟩ := orBits_any (src := src) (dst := S) (sb := sb) (row := R) (c := nv) (by omega) hsrc (by omega) hb (by omega) bS
  obtain ⟨b1, b2⟩ := orBits_any (src := src) (dst := s) (sb := sb) (row := r) (c := nv) (by omega) hsrc (by omega) hb (by omega) bs
  constructor <;> simp only [VSize, Blank, RowEq, ↓reduceIte]
  · omega
  · omega
  · intro i hi; rw [a2, ite_eq_left hi]
  · intro i hi; rw [b2, ite_eq_left hi]
  · intro i hi; rw [a2, b2, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [show R + i < R + nv by omega, show r + i < r + nv by omega, Nat.add_sub_cancel_left]
  · intro i hi; rw [a2, ite_eq_right (by omega)]; simp [show ¬ i < R + nv by omega]
  · intro i hi; rw [b2, ite_eq_right (by omega)]; simp [show ¬ i < r + nv by omega]

/-! ## A página inteira -/

theorem size_setBitU (b : ByteArray) (i : USize) : (setBitU b i).size = b.size := size_wru8 ..

theorem size_packBits (idx : ByteArray) (n : USize) : ∀ (f : Nat) (k : USize) (out : ByteArray), (packBits idx out k n f).size = out.size := by
  intro f
  induction f with
  | zero => intro k out; rfl
  | succ f ih =>
    intro k out; unfold packBits
    split
    · rw [ih]; split
      · exact size_setBitU ..
      · rfl
    · rfl

/-- Onde estão os bits de uma página de booleanos. -/
def boolBits (enc pres : Nat) (vb : ByteArray) (vs ve : Nat) : Except String (ByteArray × Nat) :=
  match enc with
  | 0 => if (ve - vs) * 8 < pres || ve > vb.size || vb.size ≥ USize.size then .error "página BOOLEAN truncada" else .ok (vb, vs)
  | 3 =>
    let len := (rd32 vb vs).toNat
    if vs + 4 + len > ve then .error "RLE booleano além da página"
    else match IO.K.indices vb (vs + 4) (vs + 4 + len) 1 pres with
      | .ok idx => .ok (IO.K.packBits idx (ByteArray.replicate ((pres + 7) / 8) 0) 0 pres.toUSize pres, 0)
      | .error e => .error e
  | e => .error s!"encoding {e} não suportada para BOOLEAN"

theorem boolBits_fits {enc pres vs ve : Nat} {vb : ByteArray} {bits : ByteArray × Nat} (hp : pres * 8 < USize.size)
    (h : boolBits enc pres vb vs ve = .ok bits) : bits.1.size < USize.size ∧ (pres = 0 ∨ bits.2 + (pres + 7) / 8 < USize.size) := by
  have hU := usize_big
  unfold boolBits at h
  split at h
  · split at h
    · cases h
    · rename_i c
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
      cases h; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨by dsimp only; rw [size_packBits, Buf.size_replicate]; omega, by dsimp only; omega⟩
      · cases h
  · cases h

/-- Os valores de uma página, depois dos níveis: a parte de `decodeInto` que escreve em `vals`, já com PLAIN ou
dicionário. -/
def decodeValsAt (t : DType) (dict : Option Dict) (enc nv : Nat) (pv : ByteArray) (pres : Nat) (vb : ByteArray) (vs ve row : Nat)
    (stVals : ByteArray) : Except String ByteArray := do
  let dense := pres == nv
  match t with
  | .bool =>
    let bits ← boolBits enc pres vb vs ve
    if dense then pure (IO.K.orBits bits.1 bits.2 stVals row nv)
    else
      let loc := IO.K.expandBits bits.1 bits.2.toUSize pv (ByteArray.replicate ((nv + 7) / 8) 0) 0 0 nv.toUSize nv
      pure (IO.K.orBits loc 0 stVals row nv)
  | t =>
    let w := width t
    if w == 0 then throw "tipo não suportado"
    match enc with
    | 0 =>
      if ve - vs < pres * w then throw "página PLAIN truncada"
      if dense then pure (vb.copySlice vs stVals (row * w) (nv * w) false)
      else pure (IO.K.expand w.toUSize vb vs.toUSize pv stVals (row * w).toUSize 0 0 nv.toUSize nv)
    | 2 | 8 =>
      let some d := dict | throw "página de dicionário ausente"
      let bw := (gb vb vs).toNat
      if w == 16 then
        let idx ← IO.K.indices vb (vs + 1) ve bw pres
        let c ← IO.K.dictCompact w d.vals d.n idx pres
        if dense then pure (c.copySlice 0 stVals (row * w) (nv * w) false)
        else pure (IO.K.expand w.toUSize c 0 pv stVals (row * w).toUSize 0 0 nv.toUSize nv)
      else if dense then IO.K.gatherDict vb (vs + 1) ve bw d.vals d.n w stVals row nv
      else
        let idx ← IO.K.indices vb (vs + 1) ve bw pres
        IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv stVals (row * w).toUSize 0 0 nv.toUSize nv
    | e => throw s!"encoding de valores não suportada: {e}"

/-- O mesmo, a partir da encoding que está no arquivo. -/
def decodeVals (t : DType) (dict : Option Dict) (enc nv : Nat) (pv : ByteArray) (pres : Nat) (vb : ByteArray) (vs ve row : Nat)
    (stVals : ByteArray) : Except String ByteArray := do
  let v ← asPlain t enc pres vb vs ve
  decodeValsAt t dict v.1 nv pv pres v.2.1 v.2.2.1 v.2.2.2 row stVals

/-- Os níveis de uma página. -/
def pageLevels (optional : Bool) (pb : PageBuf) (nv : Nat) : Except String (ByteArray × Nat) :=
  if optional then IO.K.defLevels pb.lb pb.ls pb.le nv else pure (.empty, nv)

/-- O bitmap de validade depois da página. -/
def stepValid (optional : Bool) (pv : ByteArray) (pres nv row : Nat) (valid : ByteArray) : ByteArray :=
  if !optional then valid else if pres == nv then IO.K.setRange valid row (row + nv) else IO.K.orBits pv 0 valid row nv

set_option maxHeartbeats 800000 in
theorem decodeInto_eq (t : DType) (optional : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) (row : Nat) (st : ColState) :
    decodeInto t optional dict pg pb row st = (do
      let l ← pageLevels optional pb pg.nv
      let vals ← decodeVals t dict pg.enc pg.nv l.1 l.2 pb.vb pb.vs pb.ve row st.vals
      pure ⟨vals, stepValid optional l.1 l.2 pg.nv row st.valid, st.nulls + (pg.nv - l.2)⟩) := by
  obtain ⟨sv, sb, sn⟩ := st
  unfold decodeInto
  have wide : ∀ (l : ByteArray × Nat), (do
      let ⟨pv, pres⟩ := l
      let dense := pres == pg.nv
      let valid := if !optional then sb
        else if dense then IO.K.setRange sb row (row + pg.nv) else IO.K.orBits pv 0 sb row pg.nv
      let vals ← decodeVals t dict pg.enc pg.nv pv pres pb.vb pb.vs pb.ve row sv
      pure (⟨vals, valid, sn + (pg.nv - pres)⟩ : ColState) : Except String ColState) = (do
      let vals ← decodeVals t dict pg.enc pg.nv l.1 l.2 pb.vb pb.vs pb.ve row sv
      pure ⟨vals, stepValid optional l.1 l.2 pg.nv row sb, sn + (pg.nv - l.2)⟩) := fun _ => rfl
  cases hl : pageLevels optional pb pg.nv with
  | error e =>
    unfold pageLevels at hl
    cases optional
    · cases hl
    · simp only [↓reduceIte] at hl ⊢; rw [hl]; rfl
  | ok l =>
    show _ = (decodeVals t dict pg.enc pg.nv l.1 l.2 pb.vb pb.vs pb.ve row sv >>= _)
    rw [← wide l]
    obtain ⟨pv, pres⟩ := l
    unfold pageLevels at hl
    unfold decodeVals decodeValsAt boolBits
    cases optional
    all_goals
      simp only [↓reduceIte, Bool.false_eq_true] at hl ⊢
      first | cases hl | rw [hl]
      generalize pg.enc = enc
      cases t <;> dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals
      clear wide
      (repeat' split) <;> first | with_reducible rfl | (exfalso; simp_all; done) | simp_all

theorem pageLevels_le {optional : Bool} {pb : PageBuf} {nv : Nat} {pv : ByteArray} {pres : Nat}
    (h : pageLevels optional pb nv = .ok (pv, pres)) : pres ≤ nv ∧ pv.size ≤ (nv + 7) / 8 := by
  unfold pageLevels at h
  cases optional
  · cases h; exact ⟨Nat.le_refl _, by simp⟩
  · simp only [↓reduceIte] at h
    unfold IO.K.defLevels at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h
      refine ⟨?_, by simp; omega⟩
      rw [popcount_eq]; exact cnt_le ..

theorem size_expandBits (src : ByteArray) (s : USize) (pv : ByteArray) (n : USize) : ∀ (f : Nat) (r k : USize) (out : ByteArray),
    (expandBits src s pv out r k n f).size = out.size := by
  intro f
  induction f with
  | zero => intro r k out; rfl
  | succ f ih =>
    intro r k out; unfold expandBits
    split
    · split
      · rw [ih]; split
        · exact size_setBitU ..
        · rfl
      · rw [ih]
    · rfl

theorem decodeValsAt_pair {t : DType} (ht : t ≠ .utf8) {dict : Option Dict} {enc nv pres vs ve n m R r : Nat} {pv vb S S' s : ByteArray}
    (hn : n * 8 < USize.size) (hm : m * 8 < USize.size) (hnw : n * width t < USize.size) (hmw : m * width t < USize.size) (hp : pres ≤ nv) (h1 : R + nv ≤ n) (h2 : r + nv ≤ m)
    (hS : VSize t S n) (hs : VSize t s m) (bS : Blank t S R) (bs : Blank t s r)
    (h : decodeValsAt t dict enc nv pv pres vb vs ve R S = .ok S') :
    ∃ s', decodeValsAt t dict enc nv pv pres vb vs ve r s = .ok s' ∧ PageEq t n m R r nv S S' s s' := by
  have hU := usize_big
  by_cases hb : t = .bool
  · subst hb
    unfold decodeValsAt at h ⊢
    dsimp only at h ⊢
    cases hbb : boolBits enc pres vb vs ve with
    | error e => rw [hbb] at h; cases h
    | ok bits =>
    have e1 := boolBits_fits (by omega) hbb
    rw [hbb] at h
    dsimp only [bind, Except.bind] at h ⊢
    split at h
    · rename_i c; rw [ite_eq_left c]
      cases h
      exact ⟨_, rfl, PageEq.of_bits (by omega) (by omega) hS hs bS bs h1 h2 e1.1 (by have := beq_iff_eq.1 c; subst this; exact e1.2)⟩
    · rename_i c; rw [ite_eq_right c]
      cases h
      exact ⟨_, rfl, PageEq.of_bits (by omega) (by omega) hS hs bS bs h1 h2 (by rw [size_expandBits, Buf.size_replicate]; omega) (by omega)⟩
  · have hw : width t = 4 ∨ width t = 8 ∨ width t = 16 := by
      cases t <;> simp [width] at ht hb ⊢
      all_goals (unfold decodeValsAt at h; simp [width, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h)
    have eS := hS; have es := hs
    unfold VSize at eS es; rw [ite_eq_right hb] at eS es
    have f1 := Nat.mul_le_mul_right (width t) h1
    have f2 := Nat.mul_le_mul_right (width t) h2
    rw [Nat.add_mul] at f1 f2
    have hU8 : USize.size % 8 = 0 := by
      unfold USize.size; rcases System.Platform.numBits_eq with e | e <;> rw [e]
    have hnw8 : n * width t + 8 ≤ USize.size ∧ (width t = 4 → n * width t + 8 < USize.size) := by
      rcases hw with h4 | h4 | h4 <;> rw [h4] at hnw ⊢ <;> refine ⟨by omega, fun _ => by omega⟩
    have hmw8 : m * width t + 8 ≤ USize.size ∧ (width t = 4 → m * width t + 8 < USize.size) := by
      rcases hw with h4 | h4 | h4 <;> rw [h4] at hmw ⊢ <;> refine ⟨by omega, fun _ => by omega⟩
    have rS : Room (width t) S := by unfold Room; rw [eS]; exact hnw8
    have rs : Room (width t) s := by unfold Room; rw [es]; exact hmw8
    have nvU : nv.toUSize.toNat = nv := toUSize_toNat (by omega)
    have eqn : ∀ (row : Nat) (st : ByteArray), decodeValsAt t dict enc nv pv pres vb vs ve row st = (do
        let w := width t
        if w == 0 then throw "tipo não suportado"
        match enc with
        | 0 =>
          if ve - vs < pres * w then throw "página PLAIN truncada"
          if pres == nv then pure (vb.copySlice vs st (row * w) (nv * w) false)
          else pure (IO.K.expand w.toUSize vb vs.toUSize pv st (row * w).toUSize 0 0 nv.toUSize nv)
        | 2 | 8 =>
          let some d := dict | throw "página de dicionário ausente"
          let bw := (gb vb vs).toNat
          if w == 16 then do
            let idx ← IO.K.indices vb (vs + 1) ve bw pres
            let c ← IO.K.dictCompact w d.vals d.n idx pres
            if pres == nv then pure (c.copySlice 0 st (row * w) (nv * w) false)
            else pure (IO.K.expand w.toUSize c 0 pv st (row * w).toUSize 0 0 nv.toUSize nv)
          else if pres == nv then IO.K.gatherDict vb (vs + 1) ve bw d.vals d.n w st row nv
          else
            let idx ← IO.K.indices vb (vs + 1) ve bw pres
            IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv st (row * w).toUSize 0 0 nv.toUSize nv
        | e => throw s!"encoding de valores não suportada: {e}") := by
      intro row st; cases t <;> first | (exact absurd rfl hb) | rfl
    have mk : ∀ {x y : ByteArray}, Twin (R * width t) (r * width t) (nv * width t) S x s y → PageEq t n m R r nv S x s y :=
      fun T => PageEq.of_twin hb rfl hS hs bS bs T
    rw [eqn] at h ⊢
    generalize width t = w at *
    have w0 : (w == 0) = false := by rcases hw with rfl | rfl | rfl <;> rfl
    simp only [w0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have dic : ∀ d : Dict, (if w == 16 then do
            let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
            let c ← IO.K.dictCompact w d.vals d.n idx pres
            if pres == nv then pure (c.copySlice 0 S (R * w) (nv * w) false)
            else pure (IO.K.expand w.toUSize c 0 pv S (R * w).toUSize 0 0 nv.toUSize nv)
          else if pres == nv then IO.K.gatherDict vb (vs + 1) ve (gb vb vs).toNat d.vals d.n w S R nv
          else do
            let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
            IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv S (R * w).toUSize 0 0 nv.toUSize nv) = .ok S' →
        ∃ s', (if w == 16 then do
            let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
            let c ← IO.K.dictCompact w d.vals d.n idx pres
            if pres == nv then pure (c.copySlice 0 s (r * w) (nv * w) false)
            else pure (IO.K.expand w.toUSize c 0 pv s (r * w).toUSize 0 0 nv.toUSize nv)
          else if pres == nv then IO.K.gatherDict vb (vs + 1) ve (gb vb vs).toNat d.vals d.n w s r nv
          else do
            let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
            IO.K.gatherSparse w.toUSize d.vals d.n.toUInt64 idx pv s (r * w).toUSize 0 0 nv.toUSize nv) = .ok s' ∧
          PageEq t n m R r nv S S' s s' := by
      intro d h
      by_cases c16 : (w == 16) = true
      · rw [if_pos c16] at h; rw [if_pos c16]
        cases hi : indices vb (vs + 1) ve (gb vb vs).toNat pres with
        | error e => rw [hi] at h; cases h
        | ok idx =>
        cases hc : dictCompact w d.vals d.n idx pres with
        | error e => rw [hi] at h; simp only [bind, Except.bind] at h; rw [hc] at h; cases h
        | ok cv =>
        rw [hi] at h; simp only [bind, Except.bind] at h ⊢; rw [hc] at h; simp only [hc]
        simp only at h
        split at h
        · rename_i c1; rw [if_pos c1]; cases h
          exact ⟨_, rfl, mk (twin_copy (o := R * w) (o' := r * w) (len := nv * w) _ _ _ (by omega) (by omega))⟩
        · rename_i c1; rw [if_neg c1]; cases h
          have := twin_expand hw cv 0 pv nv.toUSize (ob := R * w) (ob' := r * w) nv 0 0 S s (by omega) (by omega)
            (by rw [nvU]; omega) (by rw [nvU]; omega)
          rw [nvU] at this
          exact ⟨_, rfl, mk this⟩
      rw [if_neg c16] at h; rw [if_neg c16]
      have hw : w = 4 ∨ w = 8 := by simp at c16; omega
      split at h
      · rename_i c; rw [ite_eq_left c]
        obtain ⟨y, y1, y2⟩ := twin_gatherDict (row := R) (row' := r) (nv := nv) hw vb _ _ _ _ _ rS rs (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega) h
        exact ⟨y, y1, mk y2⟩
      · rename_i c; rw [ite_eq_right c]
        cases hi : indices vb (vs + 1) ve (gb vb vs).toNat pres with
        | error e => rw [hi] at h; cases h
        | ok idx =>
          rw [hi] at h
          obtain ⟨y, y1, y2⟩ := twin_gatherSparse (ob := R * w) (ob' := r * w) hw _ _ idx pv nv.toUSize nv 0 0 S s S' (by omega) (by omega)
            (by rw [nvU]; omega) (by rw [nvU]; omega) h
          rw [nvU] at y2
          exact ⟨y, y1, mk y2⟩
    rcases enc with _ | _ | _ | _ | _ | _ | _ | _ | _ | enc
    · change (if ve - vs < pres * w then Except.error _ else if pres == nv then Except.ok (vb.copySlice vs S (R * w) (nv * w) false)
        else Except.ok (IO.K.expand w.toUSize vb vs.toUSize pv S (R * w).toUSize 0 0 nv.toUSize nv)) = .ok S' at h
      change ∃ s', (if ve - vs < pres * w then Except.error _ else if pres == nv then Except.ok (vb.copySlice vs s (r * w) (nv * w) false)
        else Except.ok (IO.K.expand w.toUSize vb vs.toUSize pv s (r * w).toUSize 0 0 nv.toUSize nv)) = .ok s' ∧ _
      split at h
      · cases h
      · rename_i c; rw [ite_eq_right c]
        split at h
        · rename_i c; rw [ite_eq_left c]; cases h
          exact ⟨_, rfl, mk (twin_copy (o := R * w) (o' := r * w) (len := nv * w) _ _ _ (by omega) (by omega))⟩
        · rename_i c; rw [ite_eq_right c]; cases h
          have := twin_expand hw vb vs.toUSize pv nv.toUSize (ob := R * w) (ob' := r * w) nv 0 0 S s (by omega) (by omega)
            (by rw [nvU]; omega) (by rw [nvU]; omega)
          rw [nvU] at this
          exact ⟨_, rfl, mk this⟩
    · cases h
    · cases dict with
      | none => cases h
      | some d => exact dic d h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases dict with
      | none => cases h
      | some d => exact dic d h
    · cases h

theorem decodeVals_pair {t : DType} (ht : t ≠ .utf8) {dict : Option Dict} {enc nv pres vs ve n m R r : Nat} {pv vb S S' s : ByteArray}
    (hn : n * 8 < USize.size) (hm : m * 8 < USize.size) (hnw : n * width t < USize.size) (hmw : m * width t < USize.size) (hp : pres ≤ nv) (h1 : R + nv ≤ n) (h2 : r + nv ≤ m)
    (hS : VSize t S n) (hs : VSize t s m) (bS : Blank t S R) (bs : Blank t s r)
    (h : decodeVals t dict enc nv pv pres vb vs ve R S = .ok S') :
    ∃ s', decodeVals t dict enc nv pv pres vb vs ve r s = .ok s' ∧ PageEq t n m R r nv S S' s s' := by
  unfold decodeVals at h ⊢
  cases ha : asPlain t enc pres vb vs ve with
  | error e => rw [ha] at h; cases h
  | ok v =>
    rw [ha] at h
    exact decodeValsAt_pair ht hn hm hnw hmw hp h1 h2 hS hs bS bs h

end Tabulean.Parquet
