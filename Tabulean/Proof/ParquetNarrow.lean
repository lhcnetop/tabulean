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

end Parquet
end Tabulean
