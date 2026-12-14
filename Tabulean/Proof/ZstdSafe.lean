import Tabulean.IO.ZstdSafe
import Tabulean.Proof.ParquetSnappy

/-! # ZSTD: o que `Zstd.compress` grava volta igual

`decompress_compress`: descomprimir o que `compress` devolve dá o texto original. Se a conferência passou, é ela que diz
isso; se não passou, a página foi num frame sem compressão, e a prova é sobre esse formato (`decompress_stored`). -/

namespace Tabulean.IO.Zstd
open Tabulean.Parquet Tabulean.IO.K Tabulean.Thrift

theorem ext_gb {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, gb a i = gb b i) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i h1 h2
  have := h i
  rwa [gb_lt h1, gb_lt h2] at this

theorem size_rawHeader (n : Nat) (l : Bool) : (rawHeader n l).size = 3 := rfl

/-- Três bytes, juntos. -/
theorem or3 (v : Nat) : (v % 256) ||| ((v / 256 % 256) <<< 8) ||| ((v / 65536) <<< 16) = v := by
  rw [Nat.or_comm, Nat.or_comm (v % 256), Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_comm _ (2 ^ 8),
    ← Nat.two_pow_add_eq_or_of_lt (i := 8) (by omega), ← Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega)]
  omega

/-- O cabeçalho de bloco, lido de volta. -/
theorem header_read {src : ByteArray} {p n : Nat} {l : Bool} (hn : n ≤ 131072)
    (h : ∀ k < 3, gb src (p + k) = gb (rawHeader n l) k) :
    (gb src p).toNat ||| ((gb src (p + 1)).toNat <<< 8) ||| ((gb src (p + 2)).toNat <<< 16) = 8 * n + if l then 1 else 0 := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  rw [Nat.add_zero] at h0
  rw [h0, h1, h2]
  have hv : (8 * n + if l then 1 else 0) < 2 ^ 24 := by split <;> omega
  refine Eq.trans ?_ (or3 _)
  have e0 : gb (rawHeader n l) 0 = ((8 * n + if l then 1 else 0) % 256).toUInt8 := rfl
  have e1 : gb (rawHeader n l) 1 = ((8 * n + if l then 1 else 0) / 256 % 256).toUInt8 := rfl
  have e2 : gb (rawHeader n l) 2 = ((8 * n + if l then 1 else 0) / 65536).toUInt8 := rfl
  rw [e0, e1, e2]
  generalize (8 * n + if l then 1 else 0) = v at hv
  have t : ∀ x, x < 256 → x.toUInt8.toNat = x := fun x hx => by simp; omega
  rw [t _ (by omega), t _ (by omega), t _ (by omega)]

/-- Copiar `n` bytes de `b` para o lugar deles. -/
theorem copy_piece {b src out : ByteArray} {i n p : Nat} (ho : out.size = b.size) (hg : ∀ j < i, gb out j = gb b j)
    (hn : i + n ≤ b.size) (hp : p + n ≤ src.size) (hs : ∀ j < n, gb src (p + j) = gb b (i + j)) :
    (src.copySlice p out i n false).size = b.size ∧ ∀ j < i + n, gb (src.copySlice p out i n false) j = gb b j := by
  refine ⟨by rw [size_copySlice _ _ _ _ _ _ hp (by omega), ho], fun j hj => ?_⟩
  rw [gb_copySlice _ _ _ _ _ _ _ hp (by omega)]
  split
  · rename_i h; rw [hs _ (by omega)]; congr 1; omega
  · exact hg j (by omega)

/-- Os blocos sem compressão, a partir de `i`. -/
theorem blocks_stored {b src : ByteArray} : ∀ (f i p fuel : Nat) (out : ByteArray), (b.size - i) / 131072 < f → i ≤ b.size →
    out.size = b.size → (∀ j < i, gb out j = gb b j) → f ≤ fuel → src.size = p + (storedBlocks b i f).size →
    (∀ j < (storedBlocks b i f).size, gb src (p + j) = gb (storedBlocks b i f) j) →
    blocks src src.size fuel p out i {} = .ok (b, b.size, src.size) := by
  intro f
  induction f with
  | zero => intro i p fuel out h; omega
  | succ f ih =>
    intro i p fuel out hf hi ho hg hfu hz hs
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, n = min 131072 (b.size - i) := ⟨_, rfl⟩
    have hx : (b.extract i (i + n)).size = n := by simp; omega
    simp only [storedBlocks, ← hn] at hz hs
    rw [blocks]
    by_cases hl : b.size ≤ i + n
    · rw [ite_eq_left hl] at hz hs
      have z1 : (rawHeader n true ++ b.extract i (i + n)).size = 3 + n := by rw [ByteArray.size_append, hx]; rfl
      rw [z1] at hz hs
      have hh := header_read (src := src) (p := p) (n := n) (l := true) (by omega) fun k hk => by
        rw [hs k (by omega), gb_append, ite_eq_left (show k < (rawHeader n true).size from hk)]
      simp only [↓reduceIte] at hh
      obtain ⟨c1, c2⟩ := copy_piece (src := src) (p := p + 3) ho hg (by omega) (by omega) (n := n) fun j hj => by
        rw [Nat.add_assoc, hs _ (by omega), gb_append, ite_eq_right (show ¬ 3 + j < (rawHeader n true).size from by rw [size_rawHeader]; omega),
          size_rawHeader, gb_extract', ite_eq_left (by omega)]; congr 1; omega
      have hb : src.copySlice (p + 3) out i n false = b := ext_gb c1 fun j => by
        by_cases hj : j < b.size
        · exact c2 j (by omega)
        · rw [gb_ge (by omega), gb_ge (by omega)]
      have g1 : ¬ p + 3 > src.size := by omega
      have g2 : ¬ p + 3 + n > src.size := by omega
      have g3 : ¬ i + n > out.size := by omega
      have k1 : (8 * n + 1) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have k2 : ((8 * n + 1) >>> 1) &&& 3 = 0 := by
        rw [show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; omega
      have k3 : (8 * n + 1) >>> 3 = n := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp only [hh, g1, k1, k2, k3, g2, g3, hb, ↓reduceIte, bind, Except.bind, pure, Except.pure, beq_self_eq_true]
      rw [show i + n = b.size by omega, show p + 3 + n = src.size by omega]
    · rw [ite_eq_right hl] at hz hs
      have z1 : (rawHeader n false ++ b.extract i (i + n) ++ storedBlocks b (i + n) f).size = 3 + n + (storedBlocks b (i + n) f).size := by
        rw [ByteArray.size_append, ByteArray.size_append, hx]; rfl
      have z2 : (rawHeader n false ++ b.extract i (i + n)).size = 3 + n := by rw [ByteArray.size_append, hx]; rfl
      rw [z1] at hz hs
      have hh := header_read (src := src) (p := p) (n := n) (l := false) (by omega) fun k hk => by
        rw [hs k (by omega), gb_append, ite_eq_left (by omega), gb_append, ite_eq_left (show k < (rawHeader n false).size from hk)]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hh
      obtain ⟨c1, c2⟩ := copy_piece (src := src) (p := p + 3) ho hg (by omega) (by omega) (n := n) fun j hj => by
        rw [Nat.add_assoc, hs _ (by omega), gb_append, ite_eq_left (by omega), gb_append,
          ite_eq_right (show ¬ 3 + j < (rawHeader n false).size from by rw [size_rawHeader]; omega),
          size_rawHeader, gb_extract', ite_eq_left (by omega)]; congr 1; omega
      have g1 : ¬ p + 3 > src.size := by omega
      have g2 : ¬ p + 3 + n > src.size := by omega
      have g3 : ¬ i + n > out.size := by omega
      have k1 : (8 * n) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
      have k2 : ((8 * n) >>> 1) &&& 3 = 0 := by
        rw [show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; omega
      have k3 : (8 * n) >>> 3 = n := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp only [hh, g1, k1, k2, k3, g2, g3, ↓reduceIte, bind, Except.bind, pure, Except.pure, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true]
      refine ih (i + n) (p + 3 + n) fuel _ (by omega) (by omega) c1 c2 (by omega) (by omega) fun j hj => ?_
      rw [show p + 3 + n + j = p + (3 + n + j) by omega, hs _ (by omega), gb_append, ite_eq_right (by omega), z2]
      congr 1; omega

/-- Cada bloco tem ao menos os bytes que guarda. -/
theorem storedBlocks_size {b : ByteArray} : ∀ (f i : Nat), (b.size - i) / 131072 < f → i ≤ b.size →
    b.size - i + (b.size - i) / 131072 + 1 ≤ (storedBlocks b i f).size := by
  intro f
  induction f with
  | zero => intro i h; omega
  | succ f ih =>
    intro i h hi
    rw [storedBlocks]
    dsimp only
    split
    · simp only [ByteArray.size_append, size_rawHeader, ByteArray.size_extract]; omega
    · have := ih (i + min 131072 (b.size - i)) (by omega) (by omega)
      simp only [ByteArray.size_append, size_rawHeader, ByteArray.size_extract]; omega

theorem decompress_stored (b : ByteArray) : decompress (stored b) 0 (stored b).size b.size = .ok b := by
  have hz : (stored b).size = 6 + (storedBlocks b 0 (b.size / 131072 + 1)).size := by
    unfold stored; rw [ByteArray.size_append]; rfl
  have hl := (storedBlocks_size (b := b) (b.size / 131072 + 1) 0 (by omega) (by omega))
  have hh : ∀ k < 6, gb (stored b) k = gb storedHeader k := fun k hk => by
    unfold stored; rw [gb_append, ite_eq_left (show k < storedHeader.size from hk)]
  have hB := blocks_stored (b := b) (src := stored b) (b.size / 131072 + 1) 0 6 ((stored b).size - 6 + 1) (ByteArray.replicate b.size 0)
    (by omega) (by omega) (Buf.size_replicate ..) (fun j hj => by omega) (by omega) hz (fun j hj => by
      unfold stored; rw [gb_append, ite_eq_right (show ¬ 6 + j < storedHeader.size from by change ¬ 6 + j < 6; omega)]
      congr 1; change 6 + j - 6 = j; omega)
  have hm : rd32 (stored b) 0 = 0xFD2FB528 := by
    rw [rd32_bytes, hh 0 (by omega), hh (0 + 1) (by omega), hh (0 + 2) (by omega), hh (0 + 3) (by omega)]; decide +kernel
  have h4 : gb (stored b) (0 + 4) = 0 := by rw [hh _ (by omega)]; rfl
  have hF : frame (stored b) 0 (stored b).size (ByteArray.replicate b.size 0) 0 true = .ok (b, b.size, (stored b).size) := by
    unfold frame
    simp only [hm, h4]
    simp [bind, Except.bind, pure, Except.pure, hB]
    omega
  unfold decompress
  rw [Nat.min_self]
  simp only [Nat.sub_zero]
  rw [framesLoop, hF]
  simp [bind, Except.bind, pure, Except.pure]

theorem checked_iff {b z : ByteArray} (h : checked b z = true) : decompress z 0 z.size b.size = .ok b ∧ b.size ≤ 64 * z.size := by
  unfold checked at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  have h := h.2
  split at h
  · rename_i t ht; rw [ht, eq_of_beq h]
  · cases h

/-- **ZSTD, ida e volta**: descomprimir o que `compress` devolve dá o texto original. -/
theorem decompress_compress (b : ByteArray) : decompress (compress b) 0 (compress b).size b.size = .ok b := by
  unfold compress
  dsimp only
  generalize (if b.size ≤ 64 * (Enc.encode b).size then Enc.encode b else Enc.encode b (b.size / 64 + 1)) = z
  by_cases h : checked b z = true
  · rw [ite_eq_left h]; exact (checked_iff h).1
  · rw [ite_eq_right h]; exact decompress_stored b

/-- O resultado não é mais de 64 vezes menor que o texto. -/
theorem compress_ratio (b : ByteArray) : b.size ≤ 64 * (compress b).size := by
  unfold compress
  dsimp only
  generalize (if b.size ≤ 64 * (Enc.encode b).size then Enc.encode b else Enc.encode b (b.size / 64 + 1)) = z
  by_cases h : checked b z = true
  · rw [ite_eq_left h]; exact (checked_iff h).2
  · rw [ite_eq_right h]
    have hz : (stored b).size = 6 + (storedBlocks b 0 (b.size / 131072 + 1)).size := by
      unfold stored; rw [ByteArray.size_append]; rfl
    have := (storedBlocks_size (b := b) (b.size / 131072 + 1) 0 (by omega) (by omega))
    omega

end Tabulean.IO.Zstd
