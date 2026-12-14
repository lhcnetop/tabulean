import Tabulean.Proof.ParquetScan

/-! # Níveis de definição de uma página sem nulos

O escritor grava um run RLE de uns; o leitor liga os bits do bitmap (`setRange_ones`) e os conta
(`popcount_ones`). `defLevels_dense`: a contagem é `n`, ou seja, nenhuma linha vira nula. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.IO

/-! ## Bytes -/

theorem gb_lt {b : ByteArray} {i : Nat} (h : i < b.size) : gb b i = b[i] := by simp [gb, h]
theorem gb_ge {b : ByteArray} {i : Nat} (h : b.size ≤ i) : gb b i = 0 := by simp [gb]; omega

theorem gb_wr8 (a : ByteArray) (i j : Nat) (v : UInt8) (h : i < a.size) :
    gb (wr8 a i v) j = if j = i then v else gb a j := by
  unfold wr8
  simp only [h, ↓reduceDIte]
  have hs : (a.set i v h).size = a.size := by simp [← ByteArray.size_data]
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_set, Array.getElem_set]
    by_cases e : i = j
    · simp [e]
    · simp [e, show ¬ j = i by omega]
  · rw [gb_ge (by omega), gb_ge (by omega)]
    simp [show ¬ j = i by omega]

theorem size_wr8 (a : ByteArray) (i : Nat) (v : UInt8) : (wr8 a i v).size = a.size := by
  unfold wr8; split <;> simp [← ByteArray.size_data]

theorem size_wr64 (a : ByteArray) (i : Nat) (v : UInt64) : (wr64 a i v).size = a.size := by
  unfold wr64; dsimp only; split
  · exact W64.size_uset ..
  · rfl

theorem gb_wr64_ones (a : ByteArray) (i j : Nat) (h : i + 8 ≤ a.size) (hs : a.size < USize.size) :
    gb (wr64 a i 0xFFFFFFFFFFFFFFFF) j = if i ≤ j ∧ j < i + 8 then 0xff else gb a j := by
  have hi : (USize.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  have hz := size_wr64 a i 0xFFFFFFFFFFFFFFFF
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

/-! ## Bits ligados -/

open IO.K

theorem bit_ones : ∀ k : Nat, k < 8 → ((0xff : UInt8) >>> k.toUInt8) &&& 1 != 0 := by
  have : ∀ k : Fin 8, (((0xff : UInt8) >>> k.val.toUInt8) &&& 1 != 0) = true := by decide
  exact fun k h => this ⟨k, h⟩

theorem bit_or (x : UInt8) (a b : Nat) (ha : a < 8) (hb : b < 8) :
    (((x ||| ((1 : UInt8) <<< a.toUInt8)) >>> b.toUInt8) &&& 1 != 0) = ((x >>> b.toUInt8 &&& 1 != 0) || decide (a = b)) := by
  have : ∀ a b : Fin 8, ∀ x : BitVec 8, (((UInt8.ofBitVec x ||| ((1 : UInt8) <<< a.val.toUInt8)) >>> b.val.toUInt8) &&& 1 != 0) =
      ((UInt8.ofBitVec x >>> b.val.toUInt8 &&& 1 != 0) || decide (a = b)) := by decide +kernel
  have := this ⟨a, ha⟩ ⟨b, hb⟩ x.toBitVec
  simpa using this

theorem ones_of_bits (x : UInt8) (h : ∀ k < 8, (x >>> k.toUInt8 &&& 1 != 0) = true) : x = 0xff := by
  have : ∀ x : BitVec 8, (∀ k : Fin 8, (UInt8.ofBitVec x >>> k.val.toUInt8 &&& 1 != 0) = true) → UInt8.ofBitVec x = 0xff := by
    decide +kernel
  exact this x.toBitVec fun k => h k.val k.isLt

theorem bitAt_setBit (b : ByteArray) (i j : Nat) (h : i / 8 < b.size) :
    bitAt (setBit b i) j = (bitAt b j || decide (i = j)) := by
  unfold bitAt setBit
  dsimp only
  rw [gb_wr8 _ _ _ _ h]
  by_cases e : j / 8 = i / 8
  · simp only [e, ↓reduceIte]
    rw [bit_or _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    congr 1
    simp only [decide_eq_decide]; omega
  · simp only [e, ↓reduceIte]
    simp [show ¬ i = j by intro h; subst h; exact e rfl]

/-- Os primeiros `k` bits ligados. -/
def Ones (b : ByteArray) (k : Nat) : Prop := ∀ i < k, bitAt b i = true

theorem bitAt_ff {b : ByteArray} {i : Nat} (h : gb b (i / 8) = 0xff) : bitAt b i = true := by
  unfold bitAt; rw [h]; exact bit_ones _ (Nat.mod_lt _ (by omega))

theorem gb_ones {b : ByteArray} {k j : Nat} (h : Ones b k) (hj : 8 * j + 8 ≤ k) : gb b j = 0xff := by
  apply ones_of_bits
  intro i hi
  have := h (8 * j + i) (by omega)
  unfold bitAt at this
  rwa [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega] at this

/-- `setRange` liga os bits `[r, stop)` e não mexe nos anteriores. -/
theorem setRange_ones (b : ByteArray) (r stop : Nat) (hb : Ones b r) (hr : r ≤ stop) (hs : stop ≤ 8 * b.size)
    (hu : b.size < USize.size) : Ones (setRange b r stop) stop ∧ (setRange b r stop).size = b.size := by
  fun_induction setRange b r stop with
  | case1 b r h1 h2 ih =>
    simp at h2
    have hz := size_wr64 b (r / 8) 0xFFFFFFFFFFFFFFFF
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      by_cases c : i < r
      · have := hb i c
        unfold bitAt at this ⊢
        rw [gb_wr64_ones _ _ _ (by omega) hu]; split
        · exact bit_ones _ (Nat.mod_lt _ (by omega))
        · exact this
      · apply bitAt_ff
        rw [gb_wr64_ones _ _ _ (by omega) hu]; simp; omega
  | case2 b r h1 h2 h3 ih =>
    simp at h3
    have hz := size_wr8 b (r / 8) 0xff
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      by_cases c : i < r
      · have := hb i c
        unfold bitAt at this ⊢
        rw [gb_wr8 _ _ _ _ (by omega)]; split
        · exact bit_ones _ (Nat.mod_lt _ (by omega))
        · exact this
      · apply bitAt_ff
        rw [gb_wr8 _ _ _ _ (by omega)]; simp; omega
  | case3 b r h1 h2 h3 ih =>
    have hz : (setBit b r).size = b.size := size_wr8 ..
    have := ih ?_ (by omega) (by omega) (by omega)
    · rw [hz] at this; exact this
    · intro i hi
      rw [bitAt_setBit _ _ _ (by omega)]
      by_cases c : i < r
      · simp [hb i c]
      · simp; right; omega
  | case4 b r h => 
    have : r = stop := by omega
    subst this; exact ⟨hb, rfl⟩

theorem rd64_ones {b : ByteArray} {i : Nat} (h : ∀ k < 8, gb b (i + k) = 0xff) : rd64 b i = 0xFFFFFFFFFFFFFFFF := by
  unfold rd64
  dsimp only
  split
  · rename_i hc
    have g : ∀ k (hk : k < 8), b[(USize.ofNat i).toNat + k]'(by omega) = 0xff := by
      intro k hk
      rw [← gb_lt, hc.2]; exact h k hk
    unfold ByteArray.ugetUInt64LE
    dsimp only
    rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega), g 6 (by omega),
      g 7 (by omega)]
    decide
  · have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
    decide

/-- Com todos os bits ligados, `popcount` conta todos. -/
theorem popcount_go_ones {b : ByteArray} {n : Nat} (h : Ones b n) (i acc : Nat) (hi : i ≤ n)
    (hm : i % 8 = 0 ∨ n < i + 64) : popcount.go b n i acc = acc + (n - i) := by
  fun_induction popcount.go b n i acc with
  | case1 i acc h1 ih =>
    have e : popcount64 (rd64 b (i / 8)) = 64 := by
      rw [rd64_ones (fun k hk => gb_ones h (by omega))]; decide
    rw [ih (by omega) (by omega), e]; omega
  | case2 i acc h1 h2 ih =>
    simp only [h i h2, ↓reduceIte, ↓reduceDIte] at ih ⊢
    rw [ih (by omega) (by omega)]; omega
  | case3 i acc h1 h2 => omega

theorem popcount_ones {b : ByteArray} {n : Nat} (h : Ones b n) : popcount b n = n := by
  unfold popcount
  rw [popcount_go_ones h 0 0 (by omega) (by omega)]; omega

/-! ## Níveis de definição de uma página sem nulos -/

/-- `l` está em `b` a partir do byte `p`. -/
def Holds (b : ByteArray) (p : Nat) (l : List UInt8) : Prop := ∀ i (h : i < l.length), gb b (p + i) = l[i]

theorem uleb_go (b : ByteArray) (k : Nat) : ∀ (p acc sh v : Nat), v < 128 ^ k → 0 < k → Holds b p (venc k v) →
    uleb.go b p acc sh k = (acc ||| v <<< sh, p + (venc k v).length) := by
  induction k with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro p acc sh v hv _ hb
    unfold uleb.go
    by_cases h : v < 128
    · have hx : gb b p = v.toUInt8 := by
        have := hb 0 (by simp [venc, h]); simpa [venc, h] using this
      obtain ⟨l1, l2, _, _⟩ := low7 v h
      simp only [hx, l1, l2, ↓reduceIte, venc, h, List.length_singleton]
    · have hx : gb b p = ((v % 128) + 128).toUInt8 := by
        have := hb 0 (by simp [venc, h]); simpa [venc, h] using this
      obtain ⟨_, _, l3, l4⟩ := low7 (v % 128) (Nat.mod_lt _ (by omega))
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp at hv; omega
        · exact e
      have I := ih (p + 1) (acc ||| (v % 128) <<< sh) (sh + 7) (v / 128)
        (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [Nat.pow_succ] at hv) hk (by
          intro i hi
          have := hb (i + 1) (by simp [venc, h]; exact hi)
          simp only [venc, h, ite_false, List.getElem_cons_succ] at this
          rw [← this]; congr 1; omega)
      rw [glue] at I
      simp only [hx, l3, l4, Bool.false_eq_true, ↓reduceIte, I, venc, h, List.length_cons]
      congr 1; omega

theorem uleb_eq {b : ByteArray} {p n : Nat} (hn : n < 128 ^ 10) (h : Holds b p (venc 10 n)) :
    uleb b p = (n, p + (venc 10 n).length) := by
  unfold uleb
  rw [uleb_go b 10 p 0 0 n hn (by omega) h]; simp

theorem pushVarint_go (k : Nat) : ∀ (o : ByteArray) (v : Nat), E.pushVarint.go o v k = o ++ ByteArray.mk (venc k v).toArray := by
  induction k with
  | zero => intro o v; apply ByteArray.ext; simp [E.pushVarint.go, venc, ByteArray.data_append]
  | succ k ih =>
    intro o v
    unfold E.pushVarint.go
    by_cases h : v < 128
    · simp only [h, ↓reduceIte, venc]
      rw [← push_append]; apply ByteArray.ext; simp
    · simp only [h, ↓reduceIte, venc, ih, push_append]

/-- Os níveis de `n` linhas todas presentes: um run RLE de `n` uns. -/
def denseLevels (n : Nat) : List UInt8 := venc 10 (n * 2) ++ [1]

theorem defLevels_none (a b cnt : Nat) : E.defLevels none a b cnt = ByteArray.mk (denseLevels (b - a)).toArray := by
  unfold E.defLevels E.pushVarint denseLevels
  simp only [pushVarint_go]
  apply ByteArray.ext; simp

theorem gb_extract {b : ByteArray} {m i : Nat} (h : i < m) : gb (b.extract 0 m) i = gb b i := by
  by_cases c : i < b.size
  · rw [gb_lt (by simp; omega), gb_lt c]; simp [ByteArray.getElem_extract]
  · rw [gb_ge (by simp; omega), gb_ge (by omega)]

/-- **Níveis de uma página sem nulos:** o leitor devolve `n` linhas, todas presentes. -/
theorem defLevels_dense {b : ByteArray} {p n : Nat} (hn : n * 2 < 128 ^ 10) (hu : (n + 7) / 8 + 8 < USize.size)
    (h : Holds b p (denseLevels n)) :
    ∃ bm, K.defLevels b p (p + (denseLevels n).length) n = .ok (bm, n) := by
  have hl : (denseLevels n).length = (venc 10 (n * 2)).length + 1 := by simp [denseLevels]
  have h1 : Holds b p (venc 10 (n * 2)) := by
    intro i hi
    rw [h i (by omega)]; simp only [denseLevels]; rw [List.getElem_append_left hi]
  have h2 : gb b (p + (venc 10 (n * 2)).length) = 1 := by
    rw [h _ (by omega)]; simp [denseLevels]
  have hz : (ByteArray.replicate ((n + 7) / 8 + 8) 0).size = (n + 7) / 8 + 8 := Buf.size_replicate _ _
  obtain ⟨o1, o2⟩ := setRange_ones (ByteArray.replicate ((n + 7) / 8 + 8) 0) 0 n (by intro i hi; omega) (by omega)
    (by omega) (by omega)
  have hr : ∃ bm, defRuns b (p + (denseLevels n).length) (p + (denseLevels n).length - p + 1) p 0 n
      (ByteArray.replicate ((n + 7) / 8 + 8) 0) = .ok bm ∧ Ones bm n := by
    obtain ⟨f, hf⟩ : ∃ f, p + (denseLevels n).length - p + 1 = f + 2 := ⟨(venc 10 (n * 2)).length, by omega⟩
    rw [hf]
    unfold defRuns
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨_, rfl, by intro i hi; omega⟩
    · refine ⟨setRange (ByteArray.replicate ((n + 7) / 8 + 8) 0) 0 n, ?_, o1⟩
      have c1 : ¬ 0 ≥ n := by omega
      have c2 : ¬ p ≥ p + (denseLevels n).length := by omega
      have c3 : (n * 2 &&& 1 == 0) = true := by simp [Nat.and_one_is_mod]
      have c4 : (n * 2) >>> 1 = n := by simp [Nat.shiftRight_eq_div_pow]
      have c5 : ¬ p + (venc 10 (n * 2)).length + 1 > p + (denseLevels n).length := by omega
      simp only [c1, c2, ↓reduceIte, uleb_eq hn h1, c3, c4, h2, c5]
      simp
      unfold defRuns
      simp
  obtain ⟨bm, hb, ho⟩ := hr
  refine ⟨bm.extract 0 ((n + 7) / 8), ?_⟩
  unfold K.defLevels
  rw [hb]
  have : popcount (bm.extract 0 ((n + 7) / 8)) n = n := by
    apply popcount_ones
    intro i hi
    have := ho i hi
    unfold bitAt at this ⊢
    rw [gb_extract (by omega)]; exact this
  simp only [bind, Except.bind, this]
  rfl

end Tabulean.Parquet
