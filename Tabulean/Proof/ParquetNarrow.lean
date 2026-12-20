import Tabulean.Parquet
import Tabulean.IO.ParquetWrite
import Tabulean.Proof.ParquetBits

/-! # Inteiros de 8 e 16 bits no Parquet

O arquivo os guarda em palavras de 32 bits: gravar alarga (`widen`), ler estreita (`mkStore`), e a ida e volta não perde nada. -/

namespace Tabulean

theorem split16 (lo hi : UInt8) : (lo.toUInt16 ||| hi.toUInt16 <<< 8).toUInt8 = lo ∧ ((lo.toUInt16 ||| hi.toUInt16 <<< 8) >>> 8).toUInt8 = hi := by
  constructor <;>
  · apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight, UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
    have h1 : k < 16 := by omega
    have h2 : 8 + k < 16 := by omega
    simp [hk, h1, h2]

theorem Buf.ext8 {n : Nat} {a b : Buf UInt8 n} (h : ∀ i, a.get i = b.get i) : a = b := by
  obtain ⟨a, ha, ha'⟩ := a
  obtain ⟨b, hb, hb'⟩ := b
  have hz : a.size = n * 1 := ha
  have hz' : b.size = n * 1 := hb
  have : a = b := by
    apply ByteArray.ext_getElem (by omega)
    intro i h1 h2
    have := h ⟨i, by omega⟩
    simp only [Buf.get, Word.read, W8.read] at this
    rwa [dite_eq_left h1, dite_eq_left h2] at this
  subst this; rfl

theorem Buf.ext16 {n : Nat} {a b : Buf UInt16 n} (h : ∀ i, a.get i = b.get i) : a = b := by
  obtain ⟨a, ha, ha'⟩ := a
  obtain ⟨b, hb, hb'⟩ := b
  have hz : a.size = n * 2 := ha
  have hz' : b.size = n * 2 := hb
  have : a = b := by
    apply ByteArray.ext_getElem (by omega)
    intro i h1 h2
    have := h ⟨i / 2, by omega⟩
    simp only [Buf.get, Word.read, W16.read] at this
    rw [dite_eq_left ⟨by omega, ha'⟩, dite_eq_left ⟨by omega, hb'⟩] at this
    unfold ByteArray.ugetUInt16LE at this
    simp only [toNat_ofNat_lt (show i / 2 * 2 < USize.size by omega), Nat.add_zero] at this
    have l := congrArg UInt16.toUInt8 this
    have g := congrArg (fun x : UInt16 => (x >>> 8).toUInt8) this
    simp only [(split16 _ _).1, (split16 _ _).2] at l g
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · have : i / 2 * 2 = i := by omega
      simpa only [this] using l
    · have : i / 2 * 2 + 1 = i := by omega
      simpa only [this] using g
  subst this; rfl

theorem narrow_wide8 (s : Bool) (x : UInt8) : (IO.wide8 s x).toUInt8 = x := by
  cases s
  · show x.toUInt32.toUInt8 = x; simp
  · apply UInt8.eq_of_toBitVec_eq
    show (x.toBitVec.signExtend 32).setWidth 8 = x.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have : k < 32 := by omega
    simp [BitVec.getElem_signExtend, hk, this]
theorem narrow_wide16 (s : Bool) (x : UInt16) : (IO.wide16 s x).toUInt16 = x := by
  cases s
  · show x.toUInt32.toUInt16 = x; simp
  · apply UInt16.eq_of_toBitVec_eq
    show (x.toBitVec.signExtend 32).setWidth 16 = x.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have : k < 32 := by omega
    simp [BitVec.getElem_signExtend, hk, this]

namespace Parquet
open Tabulean.IO

/-! ### Colunas de 8 e 16 bits: gravar alarga, e ler estreita -/

theorem size_widen {α : Type} [Word α] {n : Nat} (hn : n * 4 < USize.size) (f : α → UInt32) (d : Buf α n) : (widen f d).size = n * 4 := by
  unfold widen; rw [dite_eq_left hn]; exact Buf.size_eq _

theorem buf32_rd {n : Nat} (b : Buf UInt32 n) (i : Fin n) : b.get i = rd32 b.bytes (i.val * 4) := by
  have hb : b.bytes.size = n * 4 := b.size_eq
  have hu := b.lt_usize
  have hi := i.isLt
  show W32.read b.bytes i.val = _
  unfold W32.read rd32
  rw [dite_eq_left ⟨by omega, by omega⟩]
  dsimp only
  rw [dite_eq_left (by rw [toNat_ofNat_lt (by omega)]; omega)]

theorem rd32_widen {α : Type} [Word α] {n : Nat} (hn : n * 4 < USize.size) (f : α → UInt32) (d : Buf α n) (i : Fin n) :
    rd32 (widen f d) (i.val * 4) = f (d.get i) := by
  unfold widen; rw [dite_eq_left hn, ← buf32_rd]; exact Buf.get_ofFn ..

/-- Ler o que `widen` gravou devolve o buffer. -/
theorem mkStore_wide8 {n : Nat} (hn : n * 8 < USize.size) (c : ColBufs) (s : Bool) (d : Buf UInt8 n) (h : c.vals = widen (wide8 s) d) :
    mkStore.go n c .w8 = .ok d := by
  refine (dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨by rw [h]; exact size_widen (by omega) _ d, hn⟩)).trans
    (congrArg Except.ok (Buf.ext8 fun i => ?_))
  rw [Buf.get_ofFn, h, rd32_widen (by omega)]; exact narrow_wide8 s _

/-- Ler o que `widen` gravou devolve o buffer. -/
theorem mkStore_wide16 {n : Nat} (hn : n * 8 < USize.size) (c : ColBufs) (s : Bool) (d : Buf UInt16 n) (h : c.vals = widen (wide16 s) d) :
    mkStore.go n c .w16 = .ok d := by
  refine (dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨by rw [h]; exact size_widen (by omega) _ d, hn⟩)).trans
    (congrArg Except.ok (Buf.ext16 fun i => ?_))
  rw [Buf.get_ofFn, h, rd32_widen (by omega)]; exact narrow_wide16 s _

theorem rd32_rowEq {a b : ByteArray} {i j : Nat} (h : ∀ k < 4, gb a (i * 4 + k) = gb b (j * 4 + k)) : rd32 a (i * 4) = rd32 b (j * 4) := by
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [rd32_bytes, rd32_bytes, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-! ## Decimais de 128 bits

O arquivo os guarda em 16 bytes *big-endian* (`bigEndian128`); o leitor separa as duas palavras (`half128`). -/

theorem size_bigEndian128 {n : Nat} (d : Buf128 n) : (bigEndian128 d).size = n * 16 := by
  simp [bigEndian128, ByteArray.size]

theorem half128_lo {n : Nat} (d : Buf128 n) (h : n * 8 < USize.size) : half128 (bigEndian128 d) n 15 h = d.lo := by
  obtain ⟨⟨a, ha, ha'⟩, hi⟩ := d
  have hz : a.size = n * 8 := ha
  simp only [half128, Buf.mk.injEq]
  apply ByteArray.ext_getElem (by rw [hz]; exact Array.size_ofFn ..)
  intro k h1 h2
  have hk : k < n * 8 := by rw [hz] at h2; exact h2
  have hj : 16 * (k / 8) + 15 - k % 8 < (bigEndian128 (⟨⟨a, ha, ha'⟩, hi⟩ : Buf128 n)).size := by
    rw [size_bigEndian128]; omega
  simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  rw [gb, dif_pos hj]
  simp only [bigEndian128, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  rw [if_neg (by omega), gb, dif_pos (by omega)]
  congr 1; omega

theorem half128_hi {n : Nat} (d : Buf128 n) (h : n * 8 < USize.size) : half128 (bigEndian128 d) n 7 h = d.hi := by
  obtain ⟨lo, ⟨a, ha, ha'⟩⟩ := d
  have hz : a.size = n * 8 := ha
  simp only [half128, Buf.mk.injEq]
  apply ByteArray.ext_getElem (by rw [hz]; exact Array.size_ofFn ..)
  intro k h1 h2
  have hk : k < n * 8 := by rw [hz] at h2; exact h2
  have hj : 16 * (k / 8) + 7 - k % 8 < (bigEndian128 (⟨lo, ⟨a, ha, ha'⟩⟩ : Buf128 n)).size := by
    rw [size_bigEndian128]; omega
  simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  rw [gb, dif_pos hj]
  simp only [bigEndian128, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
  rw [if_pos (by omega), gb, dif_pos (by omega)]
  congr 1; omega

theorem mkStore_w128 {n : Nat} (hn : n * 8 < USize.size) (c : ColBufs) (d : Buf128 n) (h : c.vals = bigEndian128 d) :
    mkStore.go n c .w128 = .ok d := by
  have hs : c.vals.size = n * 16 ∧ n * 8 < USize.size := ⟨by rw [h, size_bigEndian128], hn⟩
  unfold mkStore.go
  rw [dif_pos hs]
  simp only [h, half128_lo, half128_hi]
  rfl

theorem buf64_rd {n : Nat} (b : Buf UInt64 n) (i : Fin n) : b.get i = rd64 b.bytes (i.val * 8) := by
  have hb : b.bytes.size = n * 8 := b.size_eq
  have hu := b.lt_usize
  have hi := i.isLt
  show W64.read b.bytes i.val = _
  unfold W64.read rd64
  rw [dite_eq_left ⟨by omega, by omega⟩]
  dsimp only
  rw [dite_eq_left (by rw [toNat_ofNat_lt (by omega)]; omega)]

/-- Os 8 bytes `a[p], a[p-1], …, a[p-7]` como palavra (o primeiro é o menos significativo): uma palavra de um valor *big-endian*. -/
def be8 (a : ByteArray) (p : Nat) : UInt64 := rd64 ⟨Array.ofFn (n := 8) fun k => gb a (p - k.val)⟩ 0

theorem gb_ofFn {N : Nat} (f : Fin N → UInt8) (j : Nat) : gb ⟨Array.ofFn f⟩ j = if h : j < N then f ⟨j, h⟩ else 0 := by
  unfold gb
  by_cases h : j < N
  · rw [dif_pos (by simpa [ByteArray.size] using h), dif_pos h]; simp [ByteArray.getElem_eq_getElem_data]
  · rw [dif_neg (by simpa [ByteArray.size] using h), dif_neg h]

theorem half128_get {n : Nat} (b : ByteArray) (o : Nat) (h : n * 8 < USize.size) (i : Fin n) :
    (half128 b n o h).get i = be8 b (i.val * 16 + o) := by
  have hi := i.isLt
  have e : ∀ m < 8, gb (half128 b n o h).bytes (i.val * 8 + m) = gb ⟨Array.ofFn (n := 8) fun k => gb b (i.val * 16 + o - k.val)⟩ (0 + m) := by
    intro m hm
    rw [gb_ofFn, dif_pos (by omega)]
    simp only [half128]
    rw [gb_ofFn, dif_pos (by omega)]
    congr 1
    rw [show (i.val * 8 + m) / 8 = i.val by omega, show (i.val * 8 + m) % 8 = m by omega]
    omega
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  rw [buf64_rd, be8, rd64_bytes, rd64_bytes, e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega),
    e 6 (by omega), e 7 (by omega)]

theorem be8_congr {a b : ByteArray} {i j : Nat} (h : ∀ k < 16, gb a (i * 16 + k) = gb b (j * 16 + k)) {o : Nat} (ho : o < 16)
    (h7 : 7 ≤ o) : be8 a (i * 16 + o) = be8 b (j * 16 + o) := by
  unfold be8
  congr 3
  funext k
  have := k.isLt
  rw [show i * 16 + o - k.val = i * 16 + (o - k.val) by omega, show j * 16 + o - k.val = j * 16 + (o - k.val) by omega]
  exact h _ (by omega)

end Parquet
end Tabulean
