import Tabulean.Compute.TextCmp

/-! # Ler uma coluna de texto com índices `USize`

O começo de uma linha (`offU`), o teste de que uma posição está entre caracteres (`edgeU`) e os bytes de uma palavra. São as
mesmas leituras de `TextBuf.start`, `TextBuf.stop` e `Utf8.edge`, sem passar por `Nat` a cada linha. -/

namespace Tabulean
namespace TextIx
variable {n : Nat}

theorem byte_nat (u : UInt64) (k : Nat) (hk : k < 8) : ((u >>> (8 * UInt64.ofNat k)).toUInt8).toNat = u.toNat / 2 ^ (8 * k) % 256 := by
  have hs : (8 * UInt64.ofNat k).toNat % 64 = 8 * k := by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]

/-- O byte em `p` começa um caractere, ou `p` é o fim. -/
@[inline] def edgeU (d : ByteArray) (dU : USize) (hd : dU.toNat = d.size) (p : USize) : Bool :=
  if h : p < dU then decide ((d.uget p (by have := USize.lt_iff_toNat_lt.mp h; omega)).IsUTF8FirstByte) else true

theorem edgeU_eq (d : ByteArray) (dU : USize) (hd : dU.toNat = d.size) (p : USize) : edgeU d dU hd p = Utf8.edge d p.toNat := by
  unfold edgeU Utf8.edge
  by_cases h : p < dU
  · have h' := USize.lt_iff_toNat_lt.mp h
    rw [dite_eq_left h, dite_eq_left (show p.toNat < d.size by omega)]; rfl
  · have h' : ¬ p.toNat < dU.toNat := fun x => h (USize.lt_iff_toNat_lt.mpr x)
    rw [dite_eq_right h, dite_eq_right (show ¬ p.toNat < d.size by omega)]

/-- Começo da linha `k` (o fim da linha `k - 1`). -/
@[inline] def offU (s : TextBuf n) (k : USize) (h : k.toNat < n + 1) : USize := (s.offsets.getOff 0 (USize.ofNat 0) rfl k (by omega)).toUSize

theorem offU_eq (s : TextBuf n) (k : USize) (h : k.toNat < n + 1) : (offU s k h).toNat = (s.offsets.get ⟨k.toNat, h⟩).toNat := by
  unfold offU
  rw [Buf.getOff_eq]
  simp [Nat.zero_add]

end TextIx
end Tabulean
