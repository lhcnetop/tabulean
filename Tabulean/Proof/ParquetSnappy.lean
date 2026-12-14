import Tabulean.Proof.ParquetSnappyFast

/-! # Snappy: o que o compressor grava

`decompress_compress`: descomprimir o que `compress` devolve dá o texto original, em qualquer posição de um arquivo.
A tabela de hash só precisa de uma propriedade: nunca aponta para a frente. Se aponta para bytes que não casam, o
compressor compara e descarta; a escolha dos casamentos afeta o tamanho, não a correção. -/

namespace Tabulean.IO.Snappy
open Tabulean.Parquet Tabulean.IO.K Tabulean.Thrift

/-! ## O compressor: literais e cópias -/

theorem size_wru32 (a : ByteArray) (i : USize) (v : UInt32) : (wru32 a i v).size = a.size := by
  unfold wru32; split
  · exact W32.size_uset ..
  · rfl

/-- Copiar os dados do literal não mexe no que vem antes. -/
theorem emitData_spec {src out : ByteArray} {a q ln : Nat} (hs : src.size + 16 < USize.size) (hz : out.size + 16 < USize.size)
    (ha : a + ln ≤ src.size) (hq : q + ln ≤ out.size) :
    let r := if ln.toUSize ≤ 16 && q.toUSize + 16 ≤ out.usize then
        wru64 (wru64 out q.toUSize (rdu64 src a.toUSize)) (q.toUSize + 8) (rdu64 src (a.toUSize + 8))
      else src.copySlice a.toUSize.toNat out q.toUSize.toNat ln.toUSize.toNat false
    r.size = out.size ∧ (∀ j < q, gb r j = gb out j) ∧ ∀ k < ln, gb r (q + k) = gb src (a + k) := by
  have hU := usize_big
  have c1 : ln.toUSize ≤ 16 ↔ ln ≤ 16 := ofN_le (b := 16) (by omega) (by omega)
  have c2 : q.toUSize + 16 ≤ out.usize ↔ q + 16 ≤ out.size := by
    rw [show q.toUSize + 16 = (q + 16).toUSize from ofN_add (b := 16) (by omega)]; exact ofN_le (by omega) (by omega)
  simp only [c1, c2, toUSize_toNat (show q < USize.size by omega), toUSize_toNat (show a < USize.size by omega),
    toUSize_toNat (show ln < USize.size by omega)]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have key : ∀ j, gb (wru64 (wru64 out q.toUSize (rdu64 src a.toUSize)) (q.toUSize + 8) (rdu64 src (a.toUSize + 8))) j =
        if q ≤ j ∧ j < q + 16 then gb src (a + (j - q)) else gb out j := by
      intro j
      rw [show q.toUSize + 8 = (q + 8).toUSize from ofN_add (b := 8) (by omega), show a.toUSize + 8 = (a + 8).toUSize from ofN_add (b := 8) (by omega),
        wru64_eq _ _ (by rw [size_wr64']; omega) (by rw [size_wr64', toUSize_toNat (by omega)]; omega),
        wru64_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), rdu64_eq, rdu64_eq, toUSize_toNat (by omega),
        toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega),
        gb_mv64 _ _ _ _ _ (by rw [size_wr64]; omega) (by rw [size_wr64]; omega), gb_mv64 _ _ _ _ _ (by omega) (by omega)]
      by_cases x1 : q + 8 ≤ j ∧ j < q + 8 + 8
      · rw [ite_eq_left x1, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right x1]
        by_cases x2 : q ≤ j ∧ j < q + 8
        · rw [ite_eq_left x2, ite_eq_left (by omega)]
        · rw [ite_eq_right x2, ite_eq_right (by omega)]
    refine ⟨by rw [size_wr64', size_wr64'], fun j hj => by rw [key, ite_eq_right (by omega)], fun k hk => ?_⟩
    rw [key, ite_eq_left (by omega)]; congr 1; omega
  · refine ⟨size_copySlice _ _ _ _ _ _ ha hq, fun j hj => ?_, fun k hk => ?_⟩
    · rw [gb_copySlice _ _ _ _ _ _ _ ha hq, ite_eq_right (by omega)]
    · rw [gb_copySlice _ _ _ _ _ _ _ ha hq, ite_eq_left (by omega)]; congr 1; omega

/-- Bytes ocupados por um literal. -/
def litN (ln : Nat) : Nat := if ln = 0 then 0 else hdrLen ln + ln

theorem litLen_eq {ln : Nat} (h : ln + 5 < USize.size) : litLen ln.toUSize = (litN ln).toUSize := by
  have hU := usize_big
  unfold litLen litN hdrLen
  have c0 : (ln.toUSize == 0) = (ln == 0) := ofN_beq (b := 0) (by omega) (by omega)
  have c1 : ln.toUSize ≤ 60 ↔ ln ≤ 60 := ofN_le (b := 60) (by omega) (by omega)
  have c2 : ln.toUSize ≤ 256 ↔ ln ≤ 256 := ofN_le (b := 256) (by omega) (by omega)
  have c3 : ln.toUSize ≤ 65536 ↔ ln ≤ 65536 := ofN_le (b := 65536) (by omega) (by omega)
  simp only [c0, c1, c2, c3, beq_iff_eq]
  split
  · rfl
  · split
    · rw [Nat.add_comm]; exact ofN_add (b := 1) (by omega)
    · split
      · rw [Nat.add_comm]; exact ofN_add (b := 2) (by omega)
      · split
        · rw [Nat.add_comm]; exact ofN_add (b := 3) (by omega)
        · rw [Nat.add_comm]; exact ofN_add (b := 5) (by omega)

theorem emitLit_spec {src out : ByteArray} {a o ln : Nat} (hs : src.size + 16 < USize.size) (hz : out.size + 16 < USize.size)
    (hn : src.size < 2 ^ 32) (ha : a + ln ≤ src.size) (ho : o + litN ln ≤ out.size) :
    let r := emitLit src a.toUSize ln.toUSize out o.toUSize
    r.size = out.size ∧ (∀ j < o, gb r j = gb out j) ∧
      (0 < ln → LitHdr (gb r) o ln ∧ ∀ k < ln, gb r (o + hdrLen ln + k) = gb src (a + k)) := by
  have hU := usize_big
  intro r
  by_cases h0 : ln = 0
  · have : r = out := by
      simp only [r]; unfold emitLit; subst h0; rfl
    rw [this]; exact ⟨rfl, fun _ _ => rfl, fun h => by omega⟩
  have c0 : (ln.toUSize == 0) = false := (ofN_beq (b := 0) (by omega) (by omega)).trans (by simpa using h0)
  have c1 : ln.toUSize ≤ 60 ↔ ln ≤ 60 := ofN_le (b := 60) (by omega) (by omega)
  have c2 : ln.toUSize ≤ 256 ↔ ln ≤ 256 := ofN_le (b := 256) (by omega) (by omega)
  have c3 : ln.toUSize ≤ 65536 ↔ ln ≤ 65536 := ofN_le (b := 65536) (by omega) (by omega)
  have em : ln.toUSize - 1 = (ln - 1).toUSize := ofN_sub (b := 1) (by omega) (by omega)
  have b8 : ∀ m, m < USize.size → m.toUSize.toUInt8 = m.toUInt8 := by
    intro m hm; apply UInt8.toNat_inj.1; rw [USize.toNat_toUInt8, toUSize_toNat hm]; simp
  -- cabeçalho
  obtain ⟨out1, hr, w1, w2, w3⟩ : ∃ out1, r = (if ln.toUSize ≤ 16 && (o + hdrLen ln).toUSize + 16 ≤ out1.usize then
        wru64 (wru64 out1 (o + hdrLen ln).toUSize (rdu64 src a.toUSize)) ((o + hdrLen ln).toUSize + 8) (rdu64 src (a.toUSize + 8))
      else src.copySlice a.toUSize.toNat out1 (o + hdrLen ln).toUSize.toNat ln.toUSize.toNat false) ∧ out1.size = out.size ∧
      (∀ j < o, gb out1 j = gb out j) ∧ LitHdr (gb out1) o ln := by
    have eo : ∀ k, k ≤ 5 → o.toUSize + k.toUSize = (o + k).toUSize := fun k hk => ofN_add (by unfold litN at ho; simp only [h0, ↓reduceIte] at ho; omega)
    have hw : ∀ (x : ByteArray) (q : Nat) (v : UInt8), x.size = out.size → q < out.size → ∀ j, gb (wru8 x q.toUSize v) j = if j = q then v else gb x j := by
      intro x q v hx hq j
      rw [wru8_eq _ _ (by omega), toUSize_toNat (by omega), gb_wr8 _ _ _ _ (by omega)]
    unfold litN hdrLen at ho
    simp only [h0, ↓reduceIte] at ho
    simp only [r]
    unfold emitLit hdrLen
    simp only [c0, c1, c2, c3, em, Bool.false_eq_true, ↓reduceIte]
    by_cases a1 : ln ≤ 60
    · simp only [a1, ↓reduceIte] at ho ⊢
      refine ⟨wru8 out o.toUSize ((ln - 1).toUSize <<< 2).toUInt8, ?_, size_wru8 .., fun j hj => ?_, fun _ => ?_, fun _ _ => by omega, fun _ _ => by omega,
        fun _ => by omega⟩
      · rw [show o.toUSize + 1 = (o + 1).toUSize from eo 1 (by omega)]
      · rw [hw _ _ _ rfl (by omega), ite_eq_right (by omega)]
      · rw [hw _ _ _ rfl (by omega), ite_eq_left rfl]
        have : (ln - 1).toUSize <<< 2 = ((ln - 1) * 4).toUSize := by
          apply USize.toNat_inj.1
          rw [shl_toNat _ 2 4 (by omega) rfl (by rw [toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega), toUSize_toNat (by omega)]
        rw [this, b8 _ (by omega)]
    · simp only [a1, ↓reduceIte] at ho ⊢
      by_cases a2 : ln ≤ 256
      · simp only [a2, ↓reduceIte] at ho ⊢
        have e1 : o.toUSize + 1 = (o + 1).toUSize := eo 1 (by omega)
        have g := fun j => hw (wru8 out o.toUSize 240) (o + 1) (ln - 1).toUSize.toUInt8 (size_wru8 ..) (by omega) j
        have g0 := hw out o 240 rfl (by omega)
        refine ⟨wru8 (wru8 out o.toUSize 240) (o.toUSize + 1) (ln - 1).toUSize.toUInt8, ?_, by rw [size_wru8, size_wru8], fun j hj => ?_,
          fun _ => by omega, fun _ _ => ?_, fun _ _ => by omega, fun _ => by omega⟩
        · rw [show o.toUSize + 2 = (o + 2).toUSize from eo 2 (by omega)]
        · rw [e1, g, g0, ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [e1]
          exact ⟨by rw [g, g0, ite_eq_right (by omega), ite_eq_left rfl], by rw [g, ite_eq_left rfl, b8 _ (by omega)]⟩
      · simp only [a2, ↓reduceIte] at ho ⊢
        have e1 : o.toUSize + 1 = (o + 1).toUSize := eo 1 (by omega)
        by_cases a3 : ln ≤ 65536
        · simp only [a3, ↓reduceIte] at ho ⊢
          have e2 : o.toUSize + 2 = (o + 2).toUSize := eo 2 (by omega)
          have s8 : ((ln - 1).toUSize >>> 8).toUInt8 = ((ln - 1) / 256).toUInt8 := by
            rw [← b8 _ (show (ln - 1) / 256 < USize.size by omega)]; congr 1
            apply USize.toNat_inj.1
            rw [USize.toNat_shiftRight, toUSize_toNat (by omega), toUSize_toNat (by omega), lit_toNat 8 (by omega), Nat.shiftRight_eq_div_pow]
            rcases System.Platform.numBits_eq with h | h <;> rw [h]
          have g0 := hw out o 244 rfl (by omega)
          have g1 := fun j => hw (wru8 out o.toUSize 244) (o + 1) (ln - 1).toUSize.toUInt8 (size_wru8 ..) (by omega) j
          have g2 := fun j => hw (wru8 (wru8 out o.toUSize 244) (o + 1).toUSize (ln - 1).toUSize.toUInt8) (o + 2)
            ((ln - 1).toUSize >>> 8).toUInt8 (by rw [size_wru8, size_wru8]) (by omega) j
          refine ⟨wru8 (wru8 (wru8 out o.toUSize 244) (o.toUSize + 1) (ln - 1).toUSize.toUInt8) (o.toUSize + 2) ((ln - 1).toUSize >>> 8).toUInt8,
            ?_, by rw [size_wru8, size_wru8, size_wru8], fun j hj => ?_, fun _ => by omega, fun _ _ => by omega, fun _ _ => ?_, fun _ => by omega⟩
          · rw [show o.toUSize + 3 = (o + 3).toUSize from eo 3 (by omega)]
          · rw [e1, e2, g2, g1, g0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [e1, e2]
            exact ⟨by rw [g2, g1, g0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl],
              by rw [g2, g1, ite_eq_right (by omega), ite_eq_left rfl, b8 _ (by omega)], by rw [g2, ite_eq_left rfl, s8]⟩
        · simp only [a3, ↓reduceIte] at ho ⊢
          have g0 := hw out o 252 rfl (by omega)
          have hm : (ln - 1).toUSize.toUInt32.toNat = ln - 1 := by rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; omega
          have g1 : ∀ j, gb (wru32 (wru8 out o.toUSize 252) (o + 1).toUSize (ln - 1).toUSize.toUInt32) j =
              if o + 1 ≤ j ∧ j < o + 1 + 4 then ((ln - 1).toUSize.toUInt32 >>> (8 * (j - (o + 1))).toUInt32).toUInt8 else gb (wru8 out o.toUSize 252) j := by
            intro j
            rw [wru32_eq _ _ (by rw [size_wru8]; omega) (by rw [size_wru8, toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega),
              gb_wr32 _ _ _ _ (by rw [size_wru8]; omega) (by rw [size_wru8]; omega)]
          have gk : ∀ k < 4, gb (wru32 (wru8 out o.toUSize 252) (o + 1).toUSize (ln - 1).toUSize.toUInt32) (o + 1 + k) =
              ((ln - 1) / 2 ^ (8 * k)).toUInt8 := by
            intro k hk
            rw [g1, ite_eq_left (by omega), show o + 1 + k - (o + 1) = k by omega]
            apply UInt8.toNat_inj.1
            rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hm, Nat.shiftRight_eq_div_pow]
            rw [show (8 * k).toUInt32.toNat % 32 = 8 * k by simp; omega]
            simp
          refine ⟨wru32 (wru8 out o.toUSize 252) (o.toUSize + 1) (ln - 1).toUSize.toUInt32, ?_, by rw [size_wru32, size_wru8], fun j hj => ?_,
            fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => ?_⟩
          · rw [show o.toUSize + 5 = (o + 5).toUSize from eo 5 (by omega)]
          · rw [e1, g1, g0, ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [e1]
            refine ⟨by rw [g1, g0, ite_eq_right (by omega), ite_eq_left rfl], ?_, gk 1 (by omega), gk 2 (by omega), gk 3 (by omega)⟩
            have := gk 0 (by omega); simpa using this
  have hp := hdrLen_pos ln
  have hlit : litN ln = hdrLen ln + ln := by unfold litN; simp [h0]
  obtain ⟨z1, z2, z3⟩ := emitData_spec (src := src) (out := out1) (a := a) (q := o + hdrLen ln) (ln := ln) hs (by omega) ha (by omega)
  rw [← hr] at z1 z2 z3
  refine ⟨by omega, fun j hj => by rw [z2 j (by omega), w2 j hj], fun _ => ⟨?_, z3⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := w3
  have hv : ∀ j < hdrLen ln, gb r (o + j) = gb out1 (o + j) := fun j hj => z2 _ (by omega)
  have hv0 := hv 0 (by omega)
  rw [Nat.add_zero] at hv0
  unfold hdrLen at hv
  refine ⟨fun c => ?_, fun c d => ?_, fun c d => ?_, fun c => ?_⟩
  · rw [hv0]; exact h1 c
  · simp only [show ¬ ln ≤ 60 by omega, d, ↓reduceIte] at hv
    rw [hv0, hv 1 (by omega)]; exact h2 c d
  · simp only [show ¬ ln ≤ 60 by omega, show ¬ ln ≤ 256 by omega, d, ↓reduceIte] at hv
    rw [hv0, hv 1 (by omega), hv 2 (by omega)]; exact h3 c d
  · simp only [show ¬ ln ≤ 60 by omega, show ¬ ln ≤ 256 by omega, show ¬ ln ≤ 65536 by omega, ↓reduceIte] at hv
    rw [hv0, hv 1 (by omega), hv 2 (by omega), hv 3 (by omega), hv 4 (by omega)]; exact h4 c

/-- Bytes ocupados pelas cópias de `len` bytes. -/
def copyN (len : Nat) : Nat := 3 * ((len + 63) / 64)

theorem copyLen_eq {len : Nat} (h : len + 63 < USize.size) : copyLen len.toUSize = (copyN len).toUSize := by
  have hU := usize_big
  unfold copyLen copyN
  apply USize.toNat_inj.1
  have a1 : (len.toUSize + 63).toNat = len + 63 := by
    rw [show len.toUSize + 63 = (len + 63).toUSize from ofN_add (b := 63) (by omega), toUSize_toNat h]
  have a2 : ((len.toUSize + 63) / 64).toNat = (len + 63) / 64 := by
    rw [USize.toNat_div, a1, show (64 : USize).toNat = 64 from toUSize_toNat (n := 64) (by omega)]
  have a3 : (3 : USize).toNat = 3 := lit_toNat 3 (by omega)
  rw [usize_toNat_mul_lt _ _ (by rw [a2, a3]; omega), a2, a3, toUSize_toNat (by omega)]

/-- As cópias gravadas por `emitCopy` codificam `len` bytes que se repetem a distância `off`. -/
theorem emitCopy_spec {s : ByteArray} {off : Nat} (h0 : 0 < off) (h16 : off < 65536) :
    ∀ (f : Nat) (out : ByteArray) (o i len : Nat), len ≤ 64 * f → out.size + 16 < USize.size → i + len < USize.size → o + copyN len ≤ out.size →
      off ≤ i → i + len ≤ s.size → Per s i off 0 len →
      let r := emitCopy out o.toUSize off.toUSize len.toUSize f
      r.size = out.size ∧ (∀ j < o, gb r j = gb out j) ∧
        ∀ (g : Nat → UInt8) (e : Nat), (∀ j, o ≤ j → j < o + copyN len → g j = gb r j) → Enc g s e (o + copyN len) (i + len) → Enc g s e o i := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro out o i len h _ _ _ _ _ _
    obtain rfl : len = 0 := by omega
    exact ⟨rfl, fun _ _ => rfl, fun g e _ h => h⟩
  | succ f ih =>
    intro out o i len hf hz hiu ho hi hn hP
    dsimp only
    unfold emitCopy
    have c0 : (len.toUSize == 0) = (len == 0) := ofN_beq (b := 0) (by omega) (by omega)
    by_cases hl : len = 0
    · subst hl
      simp only [c0, beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ _ => trivial, fun g e _ h => h⟩
    have c64 : len.toUSize < 64 ↔ len < 64 := ofN_lt (b := 64) (by omega) (by omega)
    obtain ⟨l, hl2⟩ : ∃ l, l = min len 64 := ⟨_, rfl⟩
    have el : (if len.toUSize < 64 then len.toUSize else 64) = l.toUSize := by
      by_cases h : len < 64
      · rw [ite_eq_left (c64.2 h)]; congr 1; omega
      · rw [ite_eq_right (fun x => h (c64.1 x)), show l = 64 by omega]; rfl
    simp only [c0, show (len == 0) = false by simpa using hl, Bool.false_eq_true, ↓reduceIte, el]
    have hcn : copyN len = 3 + copyN (len - l) := by unfold copyN; omega
    rw [show l.toUSize - 1 = (l - 1).toUSize from ofN_sub (b := 1) (by omega) (by omega), show o.toUSize + 1 = (o + 1).toUSize from
      ofN_add (b := 1) (by omega), show o.toUSize + 2 = (o + 2).toUSize from ofN_add (b := 2) (by omega),
      show o.toUSize + 3 = (o + 3).toUSize from ofN_add (b := 3) (by omega), ofN_sub (by omega) (by omega)]
    have v0 : ((l - 1).toUSize <<< 2 ||| 2).toUInt8 = ((l - 1) * 4 + 2).toUInt8 := by
      have : ((l - 1).toUSize <<< 2 ||| 2).toNat = (l - 1) * 4 + 2 := by
        rw [USize.toNat_or, shl_toNat _ 2 4 (by omega) rfl (by rw [toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega), lit_toNat 2 (by omega)]
        rw [show (l - 1) * 4 = (l - 1) <<< 2 by rw [Nat.shiftLeft_eq], ← Nat.shiftLeft_add_eq_or_of_lt (by omega : 2 < 2 ^ 2)]
      apply UInt8.toNat_inj.1; rw [USize.toNat_toUInt8, this]; simp
    have v1 : off.toUSize.toUInt8 = off.toUInt8 := by
      apply UInt8.toNat_inj.1; rw [USize.toNat_toUInt8, toUSize_toNat (by omega)]; simp
    have v2 : (off.toUSize >>> 8).toUInt8 = (off / 256).toUInt8 := by
      apply UInt8.toNat_inj.1
      rw [USize.toNat_toUInt8, USize.toNat_shiftRight, toUSize_toNat (by omega), lit_toNat 8 (by omega), Nat.shiftRight_eq_div_pow,
        show 8 % System.Platform.numBits = 8 by rcases System.Platform.numBits_eq with h | h <;> rw [h]]
      simp
    rw [v0, v1, v2]
    have hw : ∀ (x : ByteArray) (q : Nat) (v : UInt8), x.size = out.size → q < out.size → ∀ j, gb (wru8 x q.toUSize v) j = if j = q then v else gb x j := by
      intro x q v hx hq j
      rw [wru8_eq _ _ (by omega), toUSize_toNat (by omega), gb_wr8 _ _ _ _ (by omega)]
    have g0 := hw out o ((l - 1) * 4 + 2).toUInt8 rfl (by omega)
    have g1 := hw (wru8 out o.toUSize ((l - 1) * 4 + 2).toUInt8) (o + 1) off.toUInt8 (size_wru8 ..) (by omega)
    have g2 := hw (wru8 (wru8 out o.toUSize ((l - 1) * 4 + 2).toUInt8) (o + 1).toUSize off.toUInt8) (o + 2) (off / 256).toUInt8
      (by rw [size_wru8, size_wru8]) (by omega)
    have hz2 : (wru8 (wru8 (wru8 out o.toUSize ((l - 1) * 4 + 2).toUInt8) (o + 1).toUSize off.toUInt8) (o + 2).toUSize (off / 256).toUInt8).size =
        out.size := by rw [size_wru8, size_wru8, size_wru8]
    generalize wru8 (wru8 (wru8 out o.toUSize ((l - 1) * 4 + 2).toUInt8) (o + 1).toUSize off.toUInt8) (o + 2).toUSize (off / 256).toUInt8 = d at g2 hz2 ⊢
    obtain ⟨r1, r2, r3⟩ := ih d (o + 3) (i + l) (len - l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro m _ h2
      have := hP (l + m) (by omega) (by omega)
      rwa [show i + (l + m) = i + l + m by omega] at this)
    refine ⟨by omega, fun j hj => ?_, fun g e hg h => ?_⟩
    · rw [r2 j (by omega), g2, g1, g0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · refine .copy off l (by omega) (by omega) (by omega) h0 hi h16 ?_ ?_ ?_ (fun m h1 h2 => hP m h1 (by omega)) ?_
      · rw [hg o (by omega) (by omega), r2 _ (by omega), g2, g1, g0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      · rw [hg _ (by omega) (by omega), r2 _ (by omega), g2, g1, ite_eq_right (by omega), ite_eq_left rfl]
      · rw [hg _ (by omega) (by omega), r2 _ (by omega), g2, ite_eq_left rfl]
      · refine r3 g e (fun j h1 h2 => hg j (by omega) (by omega)) ?_
        rwa [show o + 3 + copyN (len - l) = o + copyN len by omega, show i + l + (len - l) = i + len by omega]

/-! ## O compressor: casamentos -/

/-- O byte `t` de uma palavra. -/
def byteN (x t : Nat) : Nat := x / 2 ^ (8 * t) % 256

theorem byteN_low {x : Nat} : ∀ {m : Nat}, (m = 4 ∨ m = 2 ∨ m = 1) → x % 2 ^ (8 * m) = 0 → ∀ t < m, byteN x t = 0 := by
  intro m hm h t ht
  unfold byteN
  rcases hm with rfl | rfl | rfl
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    simp only [show 2 ^ (8 * 4) = 4294967296 from rfl] at h
    rcases this with rfl | rfl | rfl | rfl <;> simp only [show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
      show 2 ^ (8 * 2) = 65536 from rfl, show 2 ^ (8 * 3) = 16777216 from rfl] <;> omega
  · have : t = 0 ∨ t = 1 := by omega
    simp only [show 2 ^ (8 * 2) = 65536 from rfl] at h
    rcases this with rfl | rfl <;> simp only [show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl] <;> omega
  · have : t = 0 := by omega
    subst this; simp only [show 2 ^ (8 * 1) = 256 from rfl, show 2 ^ (8 * 0) = 1 from rfl] at h ⊢; omega

theorem byteN_div (x m t : Nat) : byteN (x / 2 ^ (8 * m)) t = byteN x (m + t) := by
  unfold byteN; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]

/-- Antes do primeiro byte não nulo, todos são nulos. -/
theorem firstByte_spec (x : UInt64) : (firstByte x).toNat < 8 ∧ ∀ t < (firstByte x).toNat, byteN x.toNat t = 0 := by
  have hU := usize_big
  have hand : ∀ (y : UInt64) (k : Nat), (k = 32 ∨ k = 16 ∨ k = 8) → ((y &&& (UInt64.ofNat (2 ^ k - 1)) == 0) = true ↔ y.toNat % 2 ^ k = 0) := by
    intro y k hk
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    have : (UInt64.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by rcases hk with rfl | rfl | rfl <;> rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have h32 := fun y => hand y 32 (.inl rfl)
  have h16 := fun y => hand y 16 (.inr (.inl rfl))
  have h8 := fun y => hand y 8 (.inr (.inr rfl))
  have step1 : ∃ (y : UInt64) (a : Nat), (if x &&& 0xffffffff == 0 then (x >>> 32, (4 : USize)) else (x, 0)) = (y, a.toUSize) ∧ a ≤ 4 ∧
      y.toNat = x.toNat / 2 ^ (8 * a) ∧ ∀ t < a, byteN x.toNat t = 0 := by
    by_cases h : (x &&& 0xffffffff == 0) = true
    · exact ⟨x >>> 32, 4, by rw [ite_eq_left h]; rfl, by omega, by rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl,
        byteN_low (.inl rfl) ((h32 x).1 h)⟩
    · exact ⟨x, 0, by rw [ite_eq_right h]; rfl, by omega, by simp, fun t ht => by omega⟩
  obtain ⟨y, a, e1, a4, hy, ha⟩ := step1
  have step2 : ∃ (z : UInt64) (b : Nat), (if y &&& 0xffff == 0 then (y >>> 16, a.toUSize + 2) else (y, a.toUSize)) = (z, b.toUSize) ∧ b ≤ 6 ∧
      z.toNat = x.toNat / 2 ^ (8 * b) ∧ ∀ t < b, byteN x.toNat t = 0 := by
    by_cases h : (y &&& 0xffff == 0) = true
    · refine ⟨y >>> 16, a + 2, by rw [ite_eq_left h, show a.toUSize + 2 = (a + 2).toUSize from ofN_add (b := 2) (by omega)], by omega, ?_, ?_⟩
      · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hy, Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl
      · intro t ht
        by_cases c : t < a
        · exact ha t c
        · have := byteN_low (.inr (.inl rfl)) ((h16 y).1 h) (t - a) (by omega)
          rw [hy, byteN_div] at this; rwa [show a + (t - a) = t by omega] at this
    · exact ⟨y, a, by rw [ite_eq_right h], by omega, hy, ha⟩
  obtain ⟨z, b, e2, b6, hz, hb⟩ := step2
  have step3 : ∃ c : Nat, (if z &&& 0xff == 0 then b.toUSize + 1 else b.toUSize) = c.toUSize ∧ c < 8 ∧ ∀ t < c, byteN x.toNat t = 0 := by
    by_cases h : (z &&& 0xff == 0) = true
    · refine ⟨b + 1, by rw [ite_eq_left h]; exact ofN_add (b := 1) (by omega), by omega, fun t ht => ?_⟩
      by_cases c : t < b
      · exact hb t c
      · have := byteN_low (.inr (.inr rfl)) ((h8 z).1 h) 0 (by omega)
        rw [hz, byteN_div] at this; rwa [show b + 0 = t by omega] at this
    · exact ⟨b, by rw [ite_eq_right h], by omega, hb⟩
  obtain ⟨c, e3, c8, hc⟩ := step3
  have : firstByte x = c.toUSize := by
    unfold firstByte; simp only [e1, e2, e3]
  rw [this, toUSize_toNat (by omega)]
  exact ⟨c8, hc⟩

theorem byteN_rd64 (a : ByteArray) (i t : Nat) (ht : t < 8) : byteN (rd64 a i).toNat t = (gb a (i + t)).toNat := by
  rw [← rd64_byte a i t ht, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  unfold byteN; congr 3; simp; omega

theorem byteN_xor (x y : UInt64) (t : Nat) (h : byteN (x ^^^ y).toNat t = 0) : byteN x.toNat t = byteN y.toNat t := by
  unfold byteN at *
  rw [UInt64.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, show 256 = 2 ^ 8 from rfl, Nat.xor_mod_two_pow] at h
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  have := congrArg (·.testBit j) h
  simpa [Nat.testBit_xor] using this

/-- `matchLen` só conta bytes iguais, dentro do texto. -/
theorem matchLen_spec {src : ByteArray} {c i n : Nat} (hn : n = src.size) (hs : src.size + 16 < USize.size) (hci : c < i) :
    ∀ (f k : Nat), i + k ≤ n → (∀ m < k, gb src (c + m) = gb src (i + m)) →
      ∃ r, matchLen src c.toUSize i.toUSize n.toUSize k.toUSize f = r.toUSize ∧ k ≤ r ∧ i + r ≤ n ∧
        ∀ m < r, gb src (c + m) = gb src (i + m) := by
  intro f
  induction f with
  | zero => intro k h1 h2; exact ⟨k, rfl, Nat.le_refl _, h1, h2⟩
  | succ f ih =>
    intro k h1 h2
    unfold matchLen
    have c1 : i.toUSize + k.toUSize + 8 ≤ n.toUSize ↔ i + k + 8 ≤ n := by
      rw [ofN_add (by omega), show (i + k).toUSize + 8 = (i + k + 8).toUSize from ofN_add (b := 8) (by omega), ofN_le (by omega) (by omega)]
    by_cases h8 : i + k + 8 ≤ n
    · simp only [c1, h8, ↓reduceIte]
      rw [ofN_add (by omega), ofN_add (by omega), rdu64_eq, rdu64_eq, toUSize_toNat (by omega), toUSize_toNat (by omega)]
      have hb : ∀ t < 8, byteN (rd64 src (c + k) ^^^ rd64 src (i + k)).toNat t = 0 → gb src (c + (k + t)) = gb src (i + (k + t)) := by
        intro t ht h
        have := byteN_xor _ _ _ h
        rw [byteN_rd64 _ _ _ ht, byteN_rd64 _ _ _ ht] at this
        rw [← Nat.add_assoc, ← Nat.add_assoc]; exact UInt8.toNat_inj.1 this
      by_cases hx : (rd64 src (c + k) ^^^ rd64 src (i + k) == 0) = true
      · rw [ite_eq_left hx, show k.toUSize + 8 = (k + 8).toUSize from ofN_add (b := 8) (by omega)]
        obtain ⟨r, r1, r2, r3, r4⟩ := ih (k + 8) (by omega) (by
          intro m hm
          by_cases c : m < k
          · exact h2 m c
          · have := hb (m - k) (by omega) (by rw [beq_iff_eq] at hx; rw [hx]; unfold byteN; simp)
            rwa [show k + (m - k) = m by omega] at this)
        exact ⟨r, r1, by omega, r3, r4⟩
      · rw [ite_eq_right hx]
        obtain ⟨f1, f2⟩ := firstByte_spec (rd64 src (c + k) ^^^ rd64 src (i + k))
        generalize firstByte (rd64 src (c + k) ^^^ rd64 src (i + k)) = q at f1 f2 ⊢
        refine ⟨k + q.toNat, ?_, by omega, by omega, fun m hm => ?_⟩
        · rw [← ofN_add (by omega), show q.toNat.toUSize = q from USize.toNat_inj.1 (toUSize_toNat (by omega))]
        · by_cases c : m < k
          · exact h2 m c
          · have := hb (m - k) (by omega) (f2 _ (by omega))
            rwa [show k + (m - k) = m by omega] at this
    · simp only [c1, h8, ↓reduceIte]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨x1, x2⟩ := h
        rw [ofN_add (by omega)] at x1 x2
        rw [ofN_lt (by omega) (by omega)] at x1
        rw [ofN_add (by omega), gbu_eq _ (by omega), gbu_eq _ (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega)] at x2
        rw [show k.toUSize + 1 = (k + 1).toUSize from ofN_add (b := 1) (by omega)]
        obtain ⟨r, r1, r2, r3, r4⟩ := ih (k + 1) (by omega) (by
          intro m hm
          by_cases c : m < k
          · exact h2 m c
          · rw [show m = k by omega]; exact x2)
        exact ⟨r, r1, by omega, r3, r4⟩
      · exact ⟨k, rfl, Nat.le_refl _, h1, h2⟩

/-! ## O compressor: tabela e laço -/

/-- A tabela guarda posições (mais 1) que já passaram. -/
def Tab (tab : ByteArray) (i : Nat) : Prop := tab.size = 65536 ∧ ∀ h < 16384, (rd32 tab (4 * h)).toNat ≤ i

theorem Tab.mono {tab : ByteArray} {i j : Nat} (h : Tab tab i) (hij : i ≤ j) : Tab tab j :=
  ⟨h.1, fun k hk => Nat.le_trans (h.2 k hk) hij⟩

theorem hash4_spec (v : UInt32) : ∃ h < 16384, hash4 v <<< 2 = (4 * h).toUSize := by
  have hU := usize_big
  refine ⟨(hash4 v).toNat, ?_, ?_⟩
  · unfold hash4
    rw [UInt32.toNat_toUSize, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := ((v * 0x1e35a7bd)).toNat_lt
    simp; omega
  · have h1 : (hash4 v).toNat < 16384 := by
      unfold hash4
      rw [UInt32.toNat_toUSize, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have := ((v * 0x1e35a7bd)).toNat_lt
      simp; omega
    apply USize.toNat_inj.1
    rw [shl_toNat _ 2 4 (by omega) rfl (by omega), toUSize_toNat (by omega), Nat.mul_comm]

theorem Tab.set {tab : ByteArray} {i j : Nat} (hT : Tab tab i) (v : UInt32) (hij : i ≤ j) (hj : j < 2 ^ 32) :
    Tab (wru32 tab (hash4 v <<< 2) j.toUSize.toUInt32) j := by
  have hU := usize_big
  obtain ⟨h, h1, h2⟩ := hash4_spec v
  obtain ⟨t1, t2⟩ := hT
  refine ⟨by rw [size_wru32]; exact t1, fun k hk => ?_⟩
  have hv : j.toUSize.toUInt32.toNat = j := by rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; omega
  rw [h2, wru32_eq _ _ (by omega) (by rw [toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega)]
  have hs := rd32_sum (wr32 tab (4 * h) j.toUSize.toUInt32) (4 * k)
  have g := fun q => gb_wr32 tab (4 * h) q j.toUSize.toUInt32 (by omega) (by omega)
  simp only [g] at hs
  by_cases c : k = h
  · subst c
    have hb : ∀ t < 4, ((j.toUSize.toUInt32 >>> (8 * t).toUInt32).toUInt8).toNat = j / 2 ^ (8 * t) % 256 := by
      intro t ht
      rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hv, Nat.shiftRight_eq_div_pow]
      congr 3; simp; omega
    have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    simp only [show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl, show 2 ^ (8 * 2) = 65536 from rfl,
      show 2 ^ (8 * 3) = 16777216 from rfl] at b0 b1 b2 b3
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show 4 * k - 4 * k = 0 by omega, show 4 * k + 1 - 4 * k = 1 by omega, show 4 * k + 2 - 4 * k = 2 by omega,
      show 4 * k + 3 - 4 * k = 3 by omega, b0, b1, b2, b3] at hs
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ← rd32_sum] at hs
    rw [hs]; exact Nat.le_trans (t2 k hk) hij

/-- O fim do texto vira um literal. -/
theorem finish_lit {src out : ByteArray} {o a n : Nat} (hn : n = src.size) (hs : src.size + 16 < USize.size) (hz : out.size + 16 < USize.size)
    (h32 : src.size < 2 ^ 32) (ha : a ≤ n) (ho : o + litN (n - a) ≤ out.size) :
    ∃ e, (emitLit src a.toUSize (n.toUSize - a.toUSize) out o.toUSize, o.toUSize + litLen (n.toUSize - a.toUSize)) =
        (emitLit src a.toUSize (n - a).toUSize out o.toUSize, e.toUSize) ∧
      e = o + litN (n - a) ∧ (emitLit src a.toUSize (n - a).toUSize out o.toUSize).size = out.size ∧
      (∀ j < o, gb (emitLit src a.toUSize (n - a).toUSize out o.toUSize) j = gb out j) ∧
      Enc (gb (emitLit src a.toUSize (n - a).toUSize out o.toUSize)) src e o a := by
  have hU := usize_big
  obtain ⟨z1, z2, z3⟩ := emitLit_spec (src := src) (out := out) (a := a) (o := o) (ln := n - a) hs hz h32 (by omega) ho
  refine ⟨o + litN (n - a), ?_, rfl, z1, z2, ?_⟩
  · rw [ofN_sub (by omega) (by omega), litLen_eq (by omega), ofN_add (by omega)]
  · by_cases h : n - a = 0
    · have : a = src.size := by omega
      rw [h, this]; exact .done
    · obtain ⟨y1, y2⟩ := z3 (by omega)
      refine .lit (n - a) (by omega) (by omega) y1 y2 ?_
      have : litN (n - a) = hdrLen (n - a) + (n - a) := by unfold litN; simp [h]
      rw [this, ← Nat.add_assoc, show a + (n - a) = src.size by omega]; exact .done

set_option maxHeartbeats 1000000 in
/-- **O compressor escreve uma codificação do texto**, sem mexer no que já estava na saída e dentro do espaço reservado. -/
theorem compressLoop_spec {src : ByteArray} {n pre cap : Nat} (hn : n = src.size) (hn31 : n ≤ 2 ^ 31) (hcap : cap = pre + (n + n / 6 + 64))
    (hpre : pre ≤ 10) :
    ∀ (f : Nat) (tab out : ByteArray) (o i a skip : Nat), Tab tab i → out.size = cap → pre ≤ o → 32 * (o - pre) ≤ 33 * a → a ≤ i → a ≤ n →
      i ≤ n + n / 32 + 2 → 32 ≤ skip → skip ≤ 32 + i →
      ∃ (r : ByteArray) (e : Nat), compressLoop src n.toUSize tab out o.toUSize i.toUSize a.toUSize skip.toUSize f = (r, e.toUSize) ∧
        r.size = cap ∧ e ≤ cap ∧ (∀ j < o, gb r j = gb out j) ∧ Enc (gb r) src e o a ∧ n - a ≤ 64 * (e - o) := by
  have hU := usize_big
  have hfin : ∀ (out : ByteArray) (o a : Nat), out.size = cap → pre ≤ o → 32 * (o - pre) ≤ 33 * a → a ≤ n →
      ∃ (r : ByteArray) (e : Nat), (emitLit src a.toUSize (n.toUSize - a.toUSize) out o.toUSize, o.toUSize + litLen (n.toUSize - a.toUSize)) =
        (r, e.toUSize) ∧ r.size = cap ∧ e ≤ cap ∧ (∀ j < o, gb r j = gb out j) ∧ Enc (gb r) src e o a ∧ n - a ≤ 64 * (e - o) := by
    intro out o a hz h1 h2 h3
    have hl : litN (n - a) ≤ (n - a) + 5 ∧ n - a ≤ litN (n - a) := by
      have := hdrLen_pos (n - a); unfold litN; split <;> omega
    obtain ⟨e, e1, e2, e3, e4, e5⟩ := finish_lit (src := src) (out := out) (o := o) (a := a) hn (by omega) (by omega) (by omega) h3 (by omega)
    exact ⟨_, e, e1, by omega, by omega, e4, e5, by omega⟩
  intro f
  induction f with
  | zero => intro tab out o i a skip _ hz h1 h2 _ h3 _ _ _; exact hfin out o a hz h1 h2 h3
  | succ f ih =>
    intro tab out o i a skip hT hz h1 h2 hai h3 hi hs1 hs2
    unfold compressLoop
    have c1 : i.toUSize + 4 > n.toUSize ↔ n < i + 4 := by
      rw [show i.toUSize + 4 = (i + 4).toUSize from ofN_add (b := 4) (by omega)]; exact ofN_lt (by omega) (by omega)
    by_cases h4 : n < i + 4
    · simp only [c1, h4, ↓reduceIte]; exact hfin out o a hz h1 h2 h3
    simp only [c1, h4, ↓reduceIte]
    obtain ⟨h, hh1, hh2⟩ := hash4_spec (rdu32 src i.toUSize)
    have e1 : i.toUSize + 1 = (i + 1).toUSize := ofN_add (b := 1) (by omega)
    have hK : (rdu32 tab (hash4 (rdu32 src i.toUSize) <<< 2)).toNat ≤ i := by
      rw [hh2, rdu32_eq, toUSize_toNat (by omega)]; exact hT.2 h hh1
    have hT1 : Tab (wru32 tab (hash4 (rdu32 src i.toUSize) <<< 2) (i.toUSize + 1).toUInt32) (i + 1) := by
      rw [e1]; exact hT.set _ (by omega) (by omega)
    generalize wru32 tab (hash4 (rdu32 src i.toUSize) <<< 2) (i.toUSize + 1).toUInt32 = tab1 at hT1 ⊢
    generalize rdu32 tab (hash4 (rdu32 src i.toUSize) <<< 2) = kv at hK ⊢
    obtain ⟨K, hKe⟩ : ∃ K, K = kv.toNat := ⟨_, rfl⟩
    rw [← hKe] at hK
    rw [u32_usize kv (by omega), ← hKe]
    split
    · -- casamento
      rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨k0, k1⟩, k2⟩ := hc
      have hK0 : 0 < K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · subst h; exact absurd rfl k0
        · exact h
      have ec : K.toUSize - 1 = (K - 1).toUSize := ofN_sub (b := 1) (by omega) (by omega)
      rw [e1, ofN_sub (by omega) (by omega)] at k1
      have k1' : i + 1 - K < 65536 := (ofN_lt (b := 65536) (by omega) (by omega)).1 k1
      rw [ec, rdu32_eq, rdu32_eq, toUSize_toNat (by omega), toUSize_toNat (by omega)] at k2
      obtain ⟨c, hcK⟩ : ∃ c, c = K - 1 := ⟨_, rfl⟩
      rw [ec, ← hcK]
      rw [← hcK] at k2
      obtain ⟨len, m1, m2, m3, m4⟩ := matchLen_spec (src := src) (c := c) (i := i) (n := n) hn (by omega) (by omega) n.toUSize.toNat 4 (by omega) (by
        intro m hm
        rw [← rd32_byte src c m hm, ← rd32_byte src i m hm, k2])
      have m1' : matchLen src c.toUSize i.toUSize n.toUSize 4 n.toUSize.toNat = len.toUSize := m1
      rw [m1', ofN_sub (by omega) (by omega), ofN_sub (by omega) (by omega), litLen_eq (by omega), copyLen_eq (by omega), toUSize_toNat (show len < USize.size by omega)]
      -- orçamento
      have hb : litN (i - a) ≤ (i - a) + 5 ∧ 32 * (litN (i - a) + copyN len) ≤ 33 * (i - a + len) ∧ (i - a) ≤ litN (i - a) ∧ len ≤ 64 * copyN len := by
        unfold litN hdrLen copyN
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split <;> omega
      obtain ⟨b1, b2, b3, b4⟩ := hb
      obtain ⟨l1, l2, l3⟩ := emitLit_spec (src := src) (out := out) (a := a) (o := o) (ln := i - a) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [ofN_add (by omega), ofN_add (by omega), ofN_add (by omega)]
      generalize emitLit src a.toUSize (i - a).toUSize out o.toUSize = out1 at l1 l2 l3 ⊢
      obtain ⟨p1, p2, p3⟩ := emitCopy_spec (s := src) (off := i - c) (by omega) (by omega) (len / 64 + 2) out1 (o + litN (i - a)) i len (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by
          intro m _ hm
          rw [show i + m - (i - c) = c + m by omega]; exact (m4 m hm).symm)
      generalize emitCopy out1 (o + litN (i - a)).toUSize (i - c).toUSize len.toUSize (len / 64 + 2) = out2 at p1 p2 p3 ⊢
      have hT2 : Tab (if (i + len).toUSize - 1 + 4 ≤ n.toUSize then
          wru32 tab1 (hash4 (rdu32 src ((i + len).toUSize - 1)) <<< 2) ((i + len).toUSize - 1 + 1).toUInt32 else tab1) (i + len) := by
        split
        · rw [show (i + len).toUSize - 1 = (i + len - 1).toUSize from ofN_sub (b := 1) (by omega) (by omega),
            show (i + len - 1).toUSize + 1 = (i + len - 1 + 1).toUSize from ofN_add (b := 1) (by omega), show i + len - 1 + 1 = i + len by omega]
          exact hT1.set _ (by omega) (by omega)
        · exact hT1.mono (by omega)
      obtain ⟨r, e, r1, r2, r3, r4, r5, r6⟩ := ih _ out2 (o + litN (i - a) + copyN len) (i + len) (i + len) 32 hT2 (by omega) (by omega) (by omega)
        (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)
      refine ⟨r, e, r1, r2, r3, fun j hj => by rw [r4 j (by omega), p2 j (by omega), l2 j hj], ?_, ?_⟩
      · have h5 := p3 (gb r) e (fun j _ hj => r4 j hj) r5
        by_cases h0 : i - a = 0
        · have : litN (i - a) = 0 := by unfold litN; simp [h0]
          rw [this, show i = a by omega] at h5; exact h5
        · obtain ⟨y1, y2⟩ := l3 (by omega)
          have hl : litN (i - a) = hdrLen (i - a) + (i - a) := by unfold litN; simp [h0]
          have hv : ∀ j < o + litN (i - a), gb r j = gb out1 j := fun j hj => by rw [r4 j (by omega), p2 j hj]
          refine .lit (i - a) (by omega) (by omega) ?_ (fun k hk => by rw [hv _ (by omega)]; exact y2 k hk) ?_
          · obtain ⟨q1, q2, q3, q4⟩ := y1
            unfold hdrLen at hl
            refine ⟨fun c => ?_, fun c d => ?_, fun c d => ?_, fun c => ?_⟩
            · rw [hv o (by omega)]; exact q1 c
            · simp only [show ¬ i - a ≤ 60 by omega, d, ↓reduceIte] at hl
              rw [hv o (by omega), hv _ (by omega)]; exact q2 c d
            · simp only [show ¬ i - a ≤ 60 by omega, show ¬ i - a ≤ 256 by omega, d, ↓reduceIte] at hl
              rw [hv o (by omega), hv _ (by omega), hv _ (by omega)]; exact q3 c d
            · simp only [show ¬ i - a ≤ 60 by omega, show ¬ i - a ≤ 256 by omega, show ¬ i - a ≤ 65536 by omega, ↓reduceIte] at hl
              rw [hv o (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)]; exact q4 c
          · rw [hl] at h5
            rwa [show o + hdrLen (i - a) + (i - a) = o + (hdrLen (i - a) + (i - a)) by omega, show a + (i - a) = i by omega]
      · have := r5.le.1; omega
    · -- sem casamento
      have es : i.toUSize + (skip.toUSize >>> 5) = (i + skip / 32).toUSize := by
        have : skip.toUSize >>> 5 = (skip / 32).toUSize := by
          apply USize.toNat_inj.1
          rw [USize.toNat_shiftRight, toUSize_toNat (by omega), toUSize_toNat (by omega), lit_toNat 5 (by omega), Nat.shiftRight_eq_div_pow,
            show 5 % System.Platform.numBits = 5 by rcases System.Platform.numBits_eq with h | h <;> rw [h]]
        rw [this, ofN_add (by omega)]
      rw [es, show skip.toUSize + 1 = (skip + 1).toUSize from ofN_add (b := 1) (by omega)]
      exact ih tab1 out o (i + skip / 32) a (skip + 1) (hT1.mono (by omega)) hz h1 h2 (by omega) h3 (by omega) (by omega) (by omega)

/-! ## O bloco inteiro -/

theorem uleb_eqS {b : ByteArray} {p n : Nat} (hn : n < 128 ^ 10) (h : Holds b p (venc 10 n)) :
    uleb b p = (n, p + (venc 10 n).length) := by
  have : ∀ (f q acc sh : Nat), uleb.go b q acc sh f = K.uleb.go b q acc sh f := by
    intro f
    induction f with
    | zero => intro _ _ _; rfl
    | succ f ih => intro q acc sh; unfold uleb.go K.uleb.go; simp only [ih]
  have h2 := uleb_eq hn h
  unfold K.uleb at h2
  unfold uleb
  rw [this]; exact h2

/-- O preâmbulo: o tamanho do texto em varint. -/
theorem preamble_loop (l : List Nat) : ∀ (o : ByteArray) (v : Nat),
    (forIn (m := Id) l (o, v) fun _ s =>
      if s.snd < 128 then pure (ForInStep.done (s.fst.push s.snd.toUInt8, s.snd))
      else pure (ForInStep.yield (s.fst.push (s.snd % 128 + 128).toUInt8, s.snd / 128))).fst = o ++ ByteArray.mk (venc l.length v).toArray := by
  induction l with
  | nil => intro o v; apply ByteArray.ext; simp [venc, pure]
  | cons x l ih =>
    intro o v
    rw [List.forIn_cons, List.length_cons]
    unfold venc
    by_cases h : v < 128
    · simp only [h, ↓reduceIte]
      show o.push v.toUInt8 = _
      rw [← push_append]; apply ByteArray.ext; simp
    · simp only [h, ↓reduceIte]
      refine (ih _ _).trans ?_
      rw [push_append]

/-- O que `compress` devolve: o tamanho em varint e uma codificação do texto. -/
theorem compress_spec {s : ByteArray} (h31 : s.size ≤ 2 ^ 31) :
    ∃ e, (compress s).size = e ∧ (venc 10 s.size).length ≤ e ∧ Holds (compress s) 0 (venc 10 s.size) ∧
      Enc (gb (compress s)) s e (venc 10 s.size).length 0 ∧ s.size ≤ 64 * (e - (venc 10 s.size).length) := by
  have hU := usize_big
  obtain ⟨V, hV⟩ : ∃ V, V = venc 10 s.size := ⟨_, rfl⟩
  have hp : (forIn (m := Id) [:10] (ByteArray.empty, s.size) fun _ x =>
      if x.snd < 128 then pure (ForInStep.done (x.fst.push x.snd.toUInt8, x.snd))
      else pure (ForInStep.yield (x.fst.push (x.snd % 128 + 128).toUInt8, x.snd / 128))).fst = ByteArray.mk V.toArray := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (preamble_loop _ _ _).trans ?_
    rw [hV]; apply ByteArray.ext; simp
  have hl := length_venc 10 s.size
  rw [← hV] at hl ⊢
  have hPz : (ByteArray.mk V.toArray).size = V.length := by simp [← ByteArray.size_data]
  have hz : (ByteArray.mk V.toArray ++ ByteArray.replicate (s.size + s.size / 6 + 64) 0).size = V.length + (s.size + s.size / 6 + 64) := by
    rw [ByteArray.size_append, hPz, Buf.size_replicate]
  obtain ⟨r, e, r1, r2, r3, r4, r5, r6⟩ := compressLoop_spec (src := s) (pre := V.length) rfl h31 rfl hl (s.size + 1)
    (ByteArray.replicate (4 <<< 14) 0) (ByteArray.mk V.toArray ++ ByteArray.replicate (s.size + s.size / 6 + 64) 0) V.length 0 0 32
    ⟨Buf.size_replicate _ _, fun h _ => by rw [rd32_sum]; simp [gb_replicate]⟩ hz (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) (by omega)
    (by omega) (by omega)
  have hc : compress s = r.extract 0 e := by
    have key : ∀ P : ByteArray, (forIn (m := Id) [:10] (ByteArray.empty, s.size) fun _ x =>
        if x.snd < 128 then pure (ForInStep.done (x.fst.push x.snd.toUInt8, x.snd))
        else pure (ForInStep.yield (x.fst.push (x.snd % 128 + 128).toUInt8, x.snd / 128))).fst = P →
        compress s = (compressLoop s s.size.toUSize (ByteArray.replicate (4 <<< 14) 0) (P ++ ByteArray.replicate (s.size + s.size / 6 + 64) 0)
          P.size.toUSize 0 0 32 (s.size + 1)).1.extract 0 (compressLoop s s.size.toUSize (ByteArray.replicate (4 <<< 14) 0)
          (P ++ ByteArray.replicate (s.size + s.size / 6 + 64) 0) P.size.toUSize 0 0 32 (s.size + 1)).2.toNat := by
      intro P h; subst h; rfl
    have r1' : compressLoop s s.size.toUSize (ByteArray.replicate (4 <<< 14) 0)
      (ByteArray.mk V.toArray ++ ByteArray.replicate (s.size + s.size / 6 + 64) 0) V.length.toUSize 0 0 32 (s.size + 1) = (r, e.toUSize) := r1
    rw [key _ hp, hPz, r1']
    show r.extract 0 e.toUSize.toNat = _
    rw [toUSize_toNat (by omega)]
  have hle := r5.le.1
  have hg : ∀ j < e, gb (compress s) j = gb r j := by
    intro j hj; rw [hc, gb_extract']; simp [hj]
  refine ⟨e, by rw [hc]; simp; omega, hle, fun i hi => ?_, ?_, by omega⟩
  · rw [Nat.zero_add, hg _ (by omega), r4 _ hi, gb_append, ite_eq_left (by omega), gb_lt (by omega)]
    simp [ByteArray.getElem_eq_getElem_data]
  · have := r5.shift (g' := gb (compress s)) (a := 0) (fun j _ h2 => by rw [Nat.zero_add]; exact hg j h2)
    rwa [Nat.zero_add, Nat.zero_add] at this

/-- **Ida e volta do Snappy:** descomprimir o que `compress s` gravou, em qualquer posição de um arquivo, dá `s`. Vale para
textos de até 2 GiB; no Parquet, o tamanho de uma página cabe em 31 bits. -/
theorem decompress_compress {s src : ByteArray} {a : Nat} (h31 : s.size ≤ 2 ^ 31) (hs : src.size < USize.size)
    (ha : a + (compress s).size ≤ src.size) (hb : ∀ j < (compress s).size, gb src (a + j) = gb (compress s) j)
    {x : Option Nat} (hx : ∀ n ∈ x, n = s.size) : decompress src a (a + (compress s).size) x = .ok s := by
  have hU := usize_big
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := compress_spec h31
  rw [e1] at ha hb ⊢
  have hu := uleb_eqS (b := src) (p := a) (n := s.size) (by have : 2 ^ 32 < 128 ^ 10 := by decide
                                                            omega) (by
    intro i hi; rw [hb i (by omega)]; have := e3 i hi; rwa [Nat.zero_add] at this)
  have hl := length_venc 10 s.size
  generalize (venc 10 s.size).length = v at *
  have hm : min (a + e) src.size = a + e := by omega
  have hbig : ¬ s.size > 8 * (a + e - a) * 32 + 64 := by omega
  have ha' : a + e ≤ src.size := by omega
  have hloop := loop_enc hs ha (by omega) (by omega) (e4.shift (g' := gb src) fun j _ h2 => hb j h2) (a + e - (a + v) + 1)
    (ByteArray.replicate s.size 0) (by omega) (Buf.size_replicate _ _) (fun i hi => by omega)
  have hloop := (run_eq (n := s.size) (p := a + v) ha' (by omega)).trans hloop
  unfold decompress
  simp only [hm, hu, hbig, ↓reduceIte]
  cases x with
  | none => exact hloop
  | some n =>
    have : (n != s.size) = false := by simp [hx n rfl]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact hloop

end Tabulean.IO.Snappy
