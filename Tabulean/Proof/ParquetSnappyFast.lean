import Tabulean.Proof.ParquetSnappyDecode

/-! # Snappy: o laço rápido é o laço simples

`loopF` trata de uma vez um literal curto e a cópia seguinte, com máscaras no lugar de desvios. Aqui se prova que ele
dá o mesmo resultado que `loop` (`loopF_eq`), e portanto que `run` é `loop` (`run_eq`). -/

namespace Tabulean.IO.Snappy
open Tabulean.Parquet Tabulean.IO.K

/-! ## Tamanhos -/

theorem size_wru8' (a : ByteArray) (i : USize) (v : UInt8) : (wru8 a i v).size = a.size := by
  unfold wru8; split
  · simp [← ByteArray.size_data, ByteArray.uset]
  · rfl

theorem size_go1 (o off len : USize) : ∀ (f : Nat) (j : USize) (out : ByteArray), (lzCopyU.go1 out o off j len f).size = out.size
  | 0, _, _ => rfl
  | f + 1, j, out => by
    unfold lzCopyU.go1; split
    · rw [size_go1 o off len f, size_wru8']
    · rfl

theorem size_go8 (o off len : USize) : ∀ (f : Nat) (j : USize) (out : ByteArray), (lzCopyU.go8 out o off j len f).size = out.size
  | 0, _, _ => rfl
  | f + 1, j, out => by
    unfold lzCopyU.go8; split
    · split
      · rw [size_go8 o off len f, size_wr64']
      · exact size_go1 ..
    · rfl

theorem size_lzCopyU (out : ByteArray) (o off len : USize) : (lzCopyU out o off len).size = out.size := by
  unfold lzCopyU; split
  · exact size_go8 ..
  · dsimp only; rw [size_go8, size_go1]

theorem size_lit {src out : ByteArray} {q o len osz : USize} (h1 : q.toNat + len.toNat ≤ src.size) (h2 : o.toNat + len.toNat ≤ out.size) :
    (lit src q out o len osz).size = out.size := by
  unfold lit; split
  · rw [size_wr64', size_wr64']
  · exact size_copySlice _ _ _ _ _ _ h1 h2

/-! ## Um passo só depende da continuação nas posições seguintes -/

theorem nb_le (t : UInt8) : (t >>> 2).toUSize.toNat ≤ 63 := by
  rw [UInt8.toNat_toUSize, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := t.toNat_lt
  simp; omega

theorem tn (n : Nat) (h : n < 2 ^ 32) : (OfNat.ofNat n : USize).toNat = n := by
  rw [USize.toNat_ofNat]; apply Nat.mod_eq_of_lt
  have := usize_big
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem step_congr {src : ByteArray} {stop osz : USize} {k k' : USize → USize → ByteArray → Except String ByteArray}
    (hs : stop.toNat + 64 < USize.size) (hsrc : stop.toNat ≤ src.size) {p o : USize} {out : ByteArray} (hz : out.size = osz.toNat)
    (ho : o ≤ osz)
    (h : ∀ p' o' out', p.toNat < p'.toNat → p'.toNat ≤ stop.toNat → o' ≤ osz → out'.size = out.size → k p' o' out' = k' p' o' out') :
    step src stop osz k p o out = step src stop osz k' p o out := by
  have hU := usize_big
  unfold step
  split
  · rfl
  rename_i hp
  have hp : p.toNat < stop.toNat := by
    have : ¬ stop ≤ p := hp
    rwa [USize.le_iff_toNat_le, Nat.not_le] at this
  have add : ∀ a b : USize, a.toNat + b.toNat < USize.size → (a + b).toNat = a.toNat + b.toNat := usize_toNat_add_lt
  rw [USize.le_iff_toNat_le] at ho
  have so := USize.toNat_sub_of_le osz o (USize.le_iff_toNat_le.2 ho)
  have hO := osz.toNat_lt_size
  dsimp only
  split
  · generalize hl : (gbu src p >>> (2 : UInt8)).toUSize = l
    have l63 : l.toNat ≤ 63 := hl ▸ nb_le _
    generalize hx : (if l < 60 then (l + 1, p + 1) else _) = x
    have hq : p.toNat < x.2.toNat ∧ x.2.toNat ≤ p.toNat + 5 := by
      rw [← hx]
      split
      · dsimp only; rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]; omega
      · rename_i h60
        have h60 : 60 ≤ l.toNat := by rw [USize.lt_iff_toNat_lt, tn 60 (by omega)] at h60; omega
        have e : (l - 59).toNat = l.toNat - 59 := by
          rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, tn 59 (by omega)]; omega), tn 59 (by omega)]
        have e1 : (p + 1).toNat = p.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
        dsimp only
        rw [add _ _ (by omega)]; omega
    obtain ⟨len, q⟩ := x
    dsimp only at hq ⊢
    split
    · rfl
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, GT.gt, USize.not_lt] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have sq := USize.toNat_sub_of_le stop q c1
      rw [USize.le_iff_toNat_le] at c1 c2 c3
      rw [sq] at c2; rw [so] at c3
      have e1 := add q len (by omega)
      have e2 := add o len (by omega)
      exact h _ _ _ (by omega) (by omega) (by rw [USize.le_iff_toNat_le]; omega) (size_lit (by omega) (by omega))
  · generalize hq' : (if (gbu src p &&& 3 == 1) = true then p + 2 else if (gbu src p &&& 3 == 2) = true then p + 3 else p + 5) = q
    have hq : p.toNat < q.toNat := by
      rw [← hq']
      split
      · rw [add _ _ (by rw [tn 2 (by omega)]; omega), tn 2 (by omega)]; omega
      · split
        · rw [add _ _ (by rw [tn 3 (by omega)]; omega), tn 3 (by omega)]; omega
        · rw [add _ _ (by rw [tn 5 (by omega)]; omega), tn 5 (by omega)]; omega
    split
    · rfl
    rename_i c1
    have c1 : q.toNat ≤ stop.toNat := by rwa [GT.gt, USize.not_lt, USize.le_iff_toNat_le] at c1
    generalize (if (gbu src p &&& 3 == 1) = true then (gbu src p >>> 2 &&& 7).toUSize + 4 else _) = len
    generalize (if (gbu src p &&& 3 == 1) = true then (gbu src p >>> 5).toUSize <<< 8 ||| (gbu src (p + 1)).toUSize else _) = off
    split
    · rfl
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, GT.gt, USize.not_lt] at hc
      have c3 := hc.2
      rw [USize.le_iff_toNat_le, so] at c3
      have e2 := add o len (by omega)
      refine h _ _ _ hq c1 (by rw [USize.le_iff_toNat_le]; omega) ?_
      split
      · rw [size_wr64', size_wr64']
      · exact size_lzCopyU ..

/-! ## O caminho rápido -/

/-- As duas palavras de uma cópia de até 16 bytes. -/
def cp2 (out : ByteArray) (o off : USize) : ByteArray :=
  let out := wru64 out o (rdu64 out (o - off))
  wru64 out (o + 8) (rdu64 out (o + 8 - off))

theorem size_cp2 (out : ByteArray) (o off : USize) : (cp2 out o off).size = out.size := by
  unfold cp2; rw [size_wr64', size_wr64']

theorem gb_wru {a : ByteArray} {i : USize} {v : UInt64} (hs : a.size < USize.size) (h : i.toNat + 8 ≤ a.size) (j : Nat) :
    gb (wru64 a i v) j = if i.toNat ≤ j ∧ j < i.toNat + 8 then (v >>> (8 * (j - i.toNat)).toUInt64).toUInt8 else gb a j := by
  rw [wru64_eq _ _ hs h]; exact gb_wr64 _ _ _ _ h hs

theorem ext_gb {a b : ByteArray} (hz : a.size = b.size) (h : ∀ i, gb a i = gb b i) : a = b :=
  good_all (s := b) hz fun i _ => h i

/-- Ler 8 bytes só depende desses 8 bytes. -/
theorem rdu64_congr {a b : ByteArray} {i : USize} (h : ∀ j, i.toNat ≤ j → j < i.toNat + 8 → gb a j = gb b j) : rdu64 a i = rdu64 b i := by
  rw [rdu64_eq, rdu64_eq]
  apply UInt64.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · rw [rd64_testBit _ _ _ hk, rd64_testBit _ _ _ hk]
    unfold bitAt
    rw [h _ (by omega) (by omega)]
  · have := (rd64 a i.toNat).toNat_lt; have := (rd64 b i.toNat).toNat_lt
    have hp : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Lixo nas 16 posições que a cópia vai escrever não muda o resultado. -/
theorem cp2_junk {out : ByteArray} {o off : USize} (hs : out.size + 64 < USize.size) (h : o.toNat + 16 ≤ out.size)
    (h8 : 8 ≤ off.toNat) (ho : off.toNat ≤ o.toNat) (x y : UInt64) : cp2 (wru64 (wru64 out o x) (o + 8) y) o off = cp2 out o off := by
  have hU := usize_big
  have e8 : (o + 8).toNat = o.toNat + 8 := by rw [usize_toNat_add_lt _ _ (by rw [tn 8 (by omega)]; omega), tn 8 (by omega)]
  have s1 : (o - off).toNat = o.toNat - off.toNat := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 ho)
  have s2 : (o + 8 - off).toNat = o.toNat + 8 - off.toNat := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), e8]
  have hj : ∀ j, ¬ (o.toNat ≤ j ∧ j < o.toNat + 16) → gb (wru64 (wru64 out o x) (o + 8) y) j = gb out j := by
    intro j hj
    rw [gb_wru (by rw [size_wr64']; omega) (by rw [size_wr64']; omega), gb_wru (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize hb : wru64 (wru64 out o x) (o + 8) y = b at hj
  have zb : b.size = out.size := by rw [← hb, size_wr64', size_wr64']
  unfold cp2
  dsimp only
  have r1 : rdu64 b (o - off) = rdu64 out (o - off) := rdu64_congr fun j h1 h2 => hj j (by omega)
  rw [r1]
  generalize rdu64 out (o - off) = v
  have g1 : ∀ j, ¬ (o.toNat + 8 ≤ j ∧ j < o.toNat + 16) → gb (wru64 b o v) j = gb (wru64 out o v) j := by
    intro j h
    rw [gb_wru (by omega) (by omega), gb_wru (by omega) (by omega)]
    split
    · rfl
    · exact hj j (by omega)
  have r2 : rdu64 (wru64 b o v) (o + 8 - off) = rdu64 (wru64 out o v) (o + 8 - off) := rdu64_congr fun j h1 h2 => g1 j (by omega)
  rw [r2]
  apply ext_gb (by simp only [size_wr64', zb])
  intro j
  have w : ∀ c : ByteArray, c.size = out.size → ∀ v', gb (wru64 (wru64 c o v) (o + 8) v') j =
      if o.toNat + 8 ≤ j ∧ j < o.toNat + 8 + 8 then (v' >>> (8 * (j - (o.toNat + 8))).toUInt64).toUInt8 else gb (wru64 c o v) j := by
    intro c hc v'
    rw [gb_wru (by rw [size_wr64']; omega) (by rw [size_wr64']; omega), e8]
  rw [w _ zb, w _ rfl]
  split
  · rfl
  · exact g1 j (by omega)

/-- Tamanho e distância de uma cópia curta (elementos dos tipos 1 e 2), como `step` os lê. -/
def cpLen (t : UInt8) : USize := if t &&& 3 == 1 then ((t >>> 2) &&& 7).toUSize + 4 else (t >>> 2).toUSize + 1
def cpOff (t b1 b2 : UInt8) : USize :=
  if t &&& 3 == 1 then ((t >>> 5).toUSize <<< 8) ||| b1.toUSize else b1.toUSize ||| (b2.toUSize <<< 8)

theorem step_copy {src : ByteArray} {stop osz : USize} {k : USize → USize → ByteArray → Except String ByteArray} {p o : USize} {out : ByteArray}
    (hs : stop.toNat + 64 < USize.size) (hO : osz.toNat + 64 < USize.size) (hk : gbu src p &&& 3 = 1 ∨ gbu src p &&& 3 = 2)
    (hp : p.toNat + 5 ≤ stop.toNat) (ho : o.toNat + 16 ≤ osz.toNat) (hl : cpLen (gbu src p) ≤ 16)
    (h8 : 8 ≤ cpOff (gbu src p) (gbu src (p + 1)) (gbu src (p + 2))) (hof : cpOff (gbu src p) (gbu src (p + 1)) (gbu src (p + 2)) ≤ o) :
    step src stop osz k p o out = k (p + 1 + (gbu src p &&& 3).toUSize) (o + cpLen (gbu src p))
      (cp2 out o (cpOff (gbu src p) (gbu src (p + 1)) (gbu src (p + 2)))) := by
  have hU := usize_big
  have add : ∀ a b : USize, a.toNat + b.toNat < USize.size → (a + b).toNat = a.toNat + b.toNat := usize_toNat_add_lt
  have c0 : ¬ p ≥ stop := by rw [GE.ge, USize.le_iff_toNat_le]; omega
  have so := USize.toNat_sub_of_le osz o (USize.le_iff_toNat_le.2 (by omega))
  have c3 : ¬ cpLen (gbu src p) > osz - o := by
    rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le, so]
    rw [USize.le_iff_toNat_le, tn 16 (by omega)] at hl; omega
  have c4 : o + 16 ≤ osz := by rw [USize.le_iff_toNat_le, add _ _ (by rw [tn 16 (by omega)]; omega), tn 16 (by omega)]; omega
  have c5 : (cpOff (gbu src p) (gbu src (p + 1)) (gbu src (p + 2)) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h0; rw [h0, USize.le_iff_toNat_le, tn 8 (by omega)] at h8
    exact absurd h8 (by rw [show (0 : USize).toNat = 0 from tn 0 (by omega)]; omega)
  have c6 : ¬ cpOff (gbu src p) (gbu src (p + 1)) (gbu src (p + 2)) > o := by rwa [GT.gt, USize.not_lt]
  have q2 : ¬ p + 2 > stop := by rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le, add _ _ (by rw [tn 2 (by omega)]; omega), tn 2 (by omega)]; omega
  have q3 : ¬ p + 3 > stop := by rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le, add _ _ (by rw [tn 3 (by omega)]; omega), tn 3 (by omega)]; omega
  have e2 : p + 1 + (1 : UInt8).toUSize = p + 2 := by
    apply USize.toNat_inj.1
    have t1 : (1 : UInt8).toUSize.toNat = 1 := by rw [UInt8.toNat_toUSize]; rfl
    have a1 : (p + 1).toNat = p.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
    have a2 : (p + 2).toNat = p.toNat + 2 := by rw [add _ _ (by rw [tn 2 (by omega)]; omega), tn 2 (by omega)]
    rw [add _ _ (by omega)]; omega
  have e3 : p + 1 + (2 : UInt8).toUSize = p + 3 := by
    apply USize.toNat_inj.1
    have t1 : (2 : UInt8).toUSize.toNat = 2 := by rw [UInt8.toNat_toUSize]; rfl
    have a1 : (p + 1).toNat = p.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
    have a2 : (p + 3).toNat = p.toNat + 3 := by rw [add _ _ (by rw [tn 3 (by omega)]; omega), tn 3 (by omega)]
    rw [add _ _ (by omega)]; omega
  unfold step cp2
  unfold cpLen at hl c3 ⊢
  unfold cpOff at h8 hof c5 c6 ⊢
  rcases hk with hk | hk
  · simp only [hk, show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hl c3 h8 hof c5 c6 ⊢
    simp only [c0, q2, c5, c6, c3, GE.ge, h8, hl, c4, e2, decide_true, decide_false, Bool.or_self, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
  · simp only [hk, show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      at hl c3 h8 hof c5 c6 ⊢
    simp only [c0, q3, c5, c6, c3, GE.ge, h8, hl, c4, e3, decide_true, decide_false, Bool.or_self, Bool.and_self, ↓reduceIte, Bool.false_eq_true]

theorem step_lit {src : ByteArray} {stop osz : USize} {k : USize → USize → ByteArray → Except String ByteArray} {p o : USize} {out : ByteArray}
    (hs : stop.toNat + 64 < USize.size) (hO : osz.toNat + 64 < USize.size) (hk : gbu src p &&& 3 = 0)
    (hp : p.toNat + 24 ≤ stop.toNat) (ho : o.toNat + 16 ≤ osz.toNat) (hl : (gbu src p >>> (2 : UInt8)).toUSize + 1 ≤ 16) :
    step src stop osz k p o out = k (p + 1 + ((gbu src p >>> (2 : UInt8)).toUSize + 1)) (o + ((gbu src p >>> (2 : UInt8)).toUSize + 1))
      (wru64 (wru64 out o (rdu64 src (p + 1))) (o + 8) (rdu64 src (p + 1 + 8))) := by
  have hU := usize_big
  have add : ∀ a b : USize, a.toNat + b.toNat < USize.size → (a + b).toNat = a.toNat + b.toNat := usize_toNat_add_lt
  have so := USize.toNat_sub_of_le osz o (USize.le_iff_toNat_le.2 (by omega))
  have l63 := nb_le (gbu src p)
  have a1 : (p + 1).toNat = p.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
  have c0 : ¬ p ≥ stop := by rw [GE.ge, USize.le_iff_toNat_le]; omega
  have c4 : o + 16 ≤ osz := by rw [USize.le_iff_toNat_le, add _ _ (by rw [tn 16 (by omega)]; omega), tn 16 (by omega)]; omega
  unfold step lit
  generalize hle : (gbu src p >>> (2 : UInt8)).toUSize = l at *
  have l1 : (l + 1).toNat = l.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
  have hl' := hl
  rw [USize.le_iff_toNat_le, l1, tn 16 (by omega)] at hl'
  have c60 : l < 60 := by rw [USize.lt_iff_toNat_lt, tn 60 (by omega)]; omega
  have q1 : ¬ (p + 1 : USize) > stop := by rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le]; omega
  have q2 : ¬ ((l + 1 : USize) > (stop - (p + 1 : USize) : USize)) := by
    rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega))]; omega
  have q3 : ¬ ((l + 1 : USize) > osz - o) := by rw [GT.gt, USize.not_lt, USize.le_iff_toNat_le, so]; omega
  simp only [hle, c0, hk, beq_self_eq_true, ↓reduceIte, c60, q1, q2, q3, hl, c4, decide_true, decide_false, Bool.or_self, Bool.and_self, Bool.false_eq_true]

/-! ## As máscaras -/

theorem and_m1 (x : USize) : x &&& (0 - 1) = x := by
  apply USize.toNat_inj.1
  rw [USize.toNat_and]
  have h : (0 - 1 : USize).toNat = 2 ^ System.Platform.numBits - 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt_size]

theorem and_0 (x : USize) : x &&& 0 = 0 := by
  apply USize.toNat_inj.1; simp

theorem low2 (t : UInt8) : t &&& 3 = 0 ∨ t &&& 3 = 1 ∨ t &&& 3 = 2 ∨ t &&& 3 = 3 := by
  have : ∀ k : Fin 256, UInt8.ofFin k &&& 3 = 0 ∨ UInt8.ofFin k &&& 3 = 1 ∨ UInt8.ofFin k &&& 3 = 2 ∨ UInt8.ofFin k &&& 3 = 3 := by
    decide +kernel
  exact this t.toFin

theorem and3 (t : UInt8) : t.toUSize &&& 3 = (t &&& 3).toUSize := by simp

theorem shr2 (t : UInt8) : t.toUSize >>> 2 = (t >>> 2).toUSize := by
  apply USize.toNat_inj.1
  rcases System.Platform.numBits_eq with h | h <;>
    simp [USize.toNat_shiftRight, UInt8.toNat_toUSize, h]

theorem shr5 (t : UInt8) : t.toUSize >>> 5 = (t >>> 5).toUSize := by
  apply USize.toNat_inj.1
  rcases System.Platform.numBits_eq with h | h <;>
    simp [USize.toNat_shiftRight, UInt8.toNat_toUSize, h]

/-- Números pequenos: contas em `USize` são as de `Nat`, nas duas larguras. -/
macro "usz" : tactic => `(tactic| (
  apply USize.toNat_inj.1
  rcases System.Platform.numBits_eq with h | h <;>
    simp [USize.toNat_shiftRight, USize.toNat_sub, USize.size, h]))

/-- A máscara do literal: tudo um se os dois bits baixos são zero, zero se não. -/
theorem mask_lit {t : UInt8} (h : t &&& 3 = 0) : (((t.toUSize &&& 3) + 3) >>> 2) - 1 = (0 - 1 : USize) := by
  rw [and3, h]; congr 1; usz

theorem mask_not {t : UInt8} (h : t &&& 3 = 1 ∨ t &&& 3 = 2) : (((t.toUSize &&& 3) + 3) >>> 2) - 1 = (0 : USize) := by
  rw [and3]; rcases h with h | h <;> rw [h] <;> usz

/-- Tamanho e distância com máscaras são os de `cpLen` e `cpOff`. -/
theorem mask_cp {c : UInt8} (b1 b2 : UInt8) (h : c &&& 3 = 1 ∨ c &&& 3 = 2) :
    let m1 : USize := (c.toUSize &&& 3) - 2
    let a1 : USize := 63 ^^^ (m1 &&& 56)
    let a2 : USize := 255 ^^^ (m1 &&& 255)
    let hi : USize := (b2.toUSize &&& a2) ||| ((c.toUSize >>> 5) &&& m1)
    ((c.toUSize >>> 2) &&& a1) + 1 + (m1 &&& 3) = cpLen c ∧ (hi <<< 8) ||| b1.toUSize = cpOff c b1 b2 := by
  dsimp only
  rw [and3, shr2, shr5]
  unfold cpLen cpOff
  rcases h with h | h <;> rw [h]
  · have e : (1 : UInt8).toUSize - 2 = 0 - 1 := by usz
    have c1 : ∀ x : USize, (0 - 1) &&& x = x := fun x => by rw [USize.and_comm]; exact and_m1 x
    have x1 : (63 : USize) ^^^ 56 = 7 := by usz
    have x2 : (255 : USize) ^^^ 255 = 0 := by usz
    simp only [e, c1, and_m1, x1, x2, and_0, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, by simp⟩
    rw [USize.add_assoc, show (1 : USize) + 3 = 4 by usz]; simp
  · have e : (2 : UInt8).toUSize - 2 = 0 := by usz
    have c1 : ∀ x : USize, 0 &&& x = 0 := fun x => by rw [USize.and_comm]; exact and_0 x
    have c2 : ∀ x : UInt8, x.toUSize &&& 255 = x.toUSize := fun x => by
      apply USize.toNat_inj.1
      rw [USize.toNat_and, tn 255 (by decide), UInt8.toNat_toUSize, Nat.and_two_pow_sub_one_eq_mod _ 8]
      exact Nat.mod_eq_of_lt x.toNat_lt
    have c3 : (c >>> (2 : UInt8)).toUSize &&& (63 : USize) = (c >>> (2 : UInt8)).toUSize := by
      apply USize.toNat_inj.1
      rw [USize.toNat_and, tn 63 (by decide), Nat.and_two_pow_sub_one_eq_mod _ 6]
      exact Nat.mod_eq_of_lt (by have := nb_le c; omega)
    have x0 : ∀ x : USize, x ^^^ 0 = x := fun x => by simp
    simp only [e, c1, x0, c2, c3, and_0, show ((2 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [USize.add_zero], by rw [USize.or_zero, USize.or_comm]⟩

/-- `kd - 1 < 2` só aceita os tipos 1 e 2. -/
theorem kind12 {c : UInt8} (h : (c.toUSize &&& 3) - 1 < 2) : c &&& 3 = 1 ∨ c &&& 3 = 2 := by
  rw [and3] at h
  rcases low2 c with e | e | e | e
  · rw [e, USize.lt_iff_toNat_lt] at h
    rcases System.Platform.numBits_eq with h' | h' <;> simp [USize.size, h'] at h
  · exact .inl e
  · exact .inr e
  · rw [e, USize.lt_iff_toNat_lt] at h
    rcases System.Platform.numBits_eq with h' | h' <;> simp [USize.toNat_sub, h'] at h

/-! ## O resultado -/

/-- **O laço rápido dá o mesmo que o simples**, com qualquer combustível que chegue ao fim. -/
theorem loopF_eq {src : ByteArray} {stop osz : USize} (hs : stop.toNat + 64 < USize.size) (hO : osz.toNat + 64 < USize.size)
    (hsrc : stop.toNat ≤ src.size) :
    ∀ (f f' : Nat) (p o : USize) (out : ByteArray), out.size = osz.toNat → o ≤ osz → stop.toNat - p.toNat < f → stop.toNat - p.toNat < f' →
      loopF src stop osz f p o out = loop src stop osz f' p o out := by
  have hU := usize_big
  have add : ∀ a b : USize, a.toNat + b.toNat < USize.size → (a + b).toNat = a.toNat + b.toNat := usize_toNat_add_lt
  intro f
  induction f with
  | zero => intro f' p o out _ _ h; omega
  | succ f ih =>
    intro f' p o out hz ho hf hf'
    obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    unfold loopF
    extract_lets t m ln p1 c kd m1 a1 len a2 hi off o1
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
      have hk := kind12 h6
      obtain ⟨e1, e2⟩ := mask_cp (c := gbu src p1) (gbu src (p1 + 1)) (gbu src (p1 + 2)) hk
      have e1 : len = cpLen (gbu src p1) := e1
      have e2 : off = cpOff (gbu src p1) (gbu src (p1 + 1)) (gbu src (p1 + 2)) := e2
      have ekd : kd = (gbu src p1 &&& 3).toUSize := and3 _
      rw [USize.lt_iff_toNat_lt] at h1 h3
      have h2 : 24 ≤ stop.toNat - p.toNat := by
        rw [GE.ge, USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), tn 24 (by omega)] at h2; exact h2
      have h4 : 48 ≤ osz.toNat - o.toNat := by
        rw [GE.ge, USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), tn 48 (by omega)] at h4; exact h4
      have kdn : kd.toNat = 1 ∨ kd.toNat = 2 := by
        rw [ekd, UInt8.toNat_toUSize]; rcases hk with h | h <;> rw [h] <;> simp
      have l16 : len.toNat ≤ 16 := by rw [USize.le_iff_toNat_le, tn 16 (by omega)] at h7; exact h7
      rw [e1] at h7 l16; rw [e2] at h8 h9
      -- a cópia, a partir de qualquer saída do tamanho certo
      have copy : ∀ (g g' : Nat) (out' : ByteArray), out'.size = osz.toNat → p1.toNat + 5 ≤ stop.toNat → o1.toNat + 16 ≤ osz.toNat →
          stop.toNat - p1.toNat < g' + 1 → stop.toNat - p1.toNat < f + 1 →
          loopF src stop osz f (p1 + 1 + kd) (o1 + len) (cp2 out' o1 off) = loop src stop osz (g' + 1) p1 o1 out' := by
        intro g g' out' hz' b1 b2 b3 b4
        have a1 : (p1 + 1).toNat = p1.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
        have a2 : (p1 + 1 + kd).toNat = p1.toNat + 1 + kd.toNat := by rw [add _ _ (by omega), a1]
        have a3 : (o1 + len).toNat = o1.toNat + len.toNat := add _ _ (by rw [e1]; omega)
        rw [ih g' _ _ _ (by rw [size_cp2]; exact hz') (by rw [USize.le_iff_toNat_le, a3, e1]; omega) (by omega) (by omega)]
        rw [ekd, e1, e2]
        conv => rhs; unfold loop
        exact (step_copy hs hO hk b1 b2 h7 h8 h9).symm
      rcases low2 (gbu src p) with e | e
      · -- literal e cópia
        have em : m = 0 - 1 := mask_lit e
        have eln : ln = (gbu src p >>> (2 : UInt8)).toUSize + 1 := by
          show ((t >>> 2) + 1) &&& m = _
          rw [em, and_m1]; exact congrArg (· + 1) (shr2 _)
        have ep1 : p1 = p + 1 + ((gbu src p >>> (2 : UInt8)).toUSize + 1) := by
          show p + (((t >>> 2) + 2) &&& m) = _
          rw [em, and_m1, show t >>> 2 = (gbu src p >>> (2 : UInt8)).toUSize from shr2 _]
          apply USize.toNat_inj.1
          simp only [USize.toNat_add, tn 1 (by omega), tn 2 (by omega)]
          simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
        have l63 := nb_le (gbu src p)
        rw [eln] at h5
        have h5' := h5
        have a0 : ((gbu src p >>> (2 : UInt8)).toUSize + 1).toNat = (gbu src p >>> (2 : UInt8)).toUSize.toNat + 1 := by
          rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
        rw [USize.le_iff_toNat_le, tn 16 (by omega), a0] at h5'
        have a1 : (p + 1).toNat = p.toNat + 1 := by rw [add _ _ (by rw [tn 1 (by omega)]; omega), tn 1 (by omega)]
        have np1 : p1.toNat = p.toNat + 1 + ((gbu src p >>> (2 : UInt8)).toUSize.toNat + 1) := by rw [ep1, add _ _ (by omega), a1, a0]
        have no1 : o1.toNat = o.toNat + ((gbu src p >>> (2 : UInt8)).toUSize.toNat + 1) := by
          show (o + ln).toNat = _
          rw [eln, add _ _ (by omega), a0]
        obtain ⟨g', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
        refine (copy 0 g' _ (by rw [size_wr64', size_wr64']; exact hz) (by omega) (by omega) (by omega) (by omega)).trans ?_
        conv => rhs; unfold loop
        rw [step_lit hs hO e (by omega) (by omega) h5]
        rw [← ep1, ← eln]
        have : p + 1 + 8 = p + 9 := by rw [USize.add_assoc]; congr 1; usz
        rw [this]
      · -- só a cópia
        have e : gbu src p &&& 3 = 1 ∨ gbu src p &&& 3 = 2 ∨ gbu src p &&& 3 = 3 := e
        have em : m = 0 := by
          rcases e with e | e | e
          · exact mask_not (.inl e)
          · exact mask_not (.inr e)
          · show (((t &&& 3) + 3) >>> 2) - 1 = (0 : USize)
            rw [show t &&& 3 = _ from and3 _, e]; usz
        have ep1 : p1 = p := by show p + (_ &&& m) = p; rw [em, and_0]; simp
        have eo1 : o1 = o := by show o + (_ &&& m) = o; rw [em, and_0]; simp
        have h8' := h8; have h9' := h9
        rw [← e2, GE.ge, USize.le_iff_toNat_le, tn 8 (by omega)] at h8'
        rw [← e2, USize.le_iff_toNat_le, eo1] at h9'
        have := copy 0 f' out hz (by rw [ep1]; omega) (by rw [eo1]; omega) (by rw [ep1]; omega) (by rw [ep1]; omega)
        show loopF src stop osz f (p1 + 1 + kd) (o1 + len)
          (cp2 (wru64 (wru64 out o (rdu64 src (p + 1))) (o + 8) (rdu64 src (p + 9))) o1 off) = _
        rw [ep1, eo1] at this ⊢
        rw [← this]
        rw [cp2_junk (by omega) (by omega) h8' h9']
    · conv => rhs; unfold loop
      exact step_congr hs hsrc hz ho fun p' o' out' q1 q2 q3 q4 => ih _ _ _ _ (q4.trans hz) q3 (by omega) (by omega)

/-- **`run` é `loop`.** -/
theorem run_eq {src : ByteArray} {stop n p : Nat} (h : stop ≤ src.size) (hp : p < USize.size) :
    run src stop n p = loop src stop.toUSize n.toUSize (stop - p + 1) p.toUSize 0 (ByteArray.replicate n 0) := by
  unfold run
  split
  · rename_i hc
    have e1 := toUSize_toNat (n := stop) (by omega)
    have e2 := toUSize_toNat (n := n) (by omega)
    have e3 := toUSize_toNat hp
    refine loopF_eq (by omega) (by omega) (by omega) _ _ _ _ _ ?_ ?_ (by omega) (by omega)
    · rw [e2]; exact Buf.size_replicate _ _
    · rw [USize.le_iff_toNat_le]; simp
  · rfl

end Tabulean.IO.Snappy
