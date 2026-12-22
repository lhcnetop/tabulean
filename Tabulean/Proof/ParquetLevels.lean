import Tabulean.Proof.ParquetScan

/-! # Níveis de definição de uma página sem nulos

O escritor grava um run RLE de uns; o leitor liga os bits do bitmap (`setRange_ones`) e os conta
(`popcount_ones`). `defLevels_dense`: a contagem é `n`, ou seja, nenhuma linha vira nula. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.IO
open IO.K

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
