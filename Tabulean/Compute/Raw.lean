import Tabulean.Word

/-! Acesso a palavras em `ByteArray` com índice `USize` e teste de limites barato
(`i < a.usize / w`, um shift e uma comparação). Usado pelos kernels de "rascunho"
(histogramas, tabelas hash, permutações) que não são vistos pela semântica das colunas:
fora dos limites, leitura dá `0` e escrita não faz nada (nunca há acesso inválido). -/

namespace Tabulean.Raw

theorem usize_le (a : ByteArray) : a.usize.toNat ≤ a.size := by
  simp only [ByteArray.usize, Nat.toUSize]
  rw [USize.toNat_ofNat']
  exact Nat.mod_le _ _

theorem ok (a : ByteArray) (i : USize) (w : Nat) (hw : w < 2 ^ 32) (h : i < a.usize / USize.ofNat w) :
    (i * USize.ofNat w).toNat + w ≤ a.size := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_div] at h1
  have h2 := usize_le a
  have h3 : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hw USize.le_size)
  rw [h3] at h1
  have := a.usize.toNat_lt_size
  have hs : USize.size = 2 ^ System.Platform.numBits := rfl
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at h1
    · exact h0
  have : i.toNat * w + w ≤ a.usize.toNat := by
    have := (Nat.lt_div_iff_mul_lt hw0).mp h1
    have := Nat.div_mul_le_self a.usize.toNat w
    have : (i.toNat + 1) * w ≤ a.usize.toNat / w * w := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this; omega
  rw [USize.toNat_mul, h3, Nat.mod_eq_of_lt (by omega)]
  omega

@[inline] def rd64 (a : ByteArray) (i : USize) : UInt64 :=
  if h : i < a.usize / 8 then a.ugetUInt64LE (i * 8) (ok a i 8 (by decide) h) else 0
@[inline] def wr64 (a : ByteArray) (i : USize) (v : UInt64) : ByteArray :=
  if h : i < a.usize / 8 then a.usetUInt64LE (i * 8) v (ok a i 8 (by decide) h) else a
@[inline] def rd32 (a : ByteArray) (i : USize) : UInt32 :=
  if h : i < a.usize / 4 then a.ugetUInt32LE (i * 4) (ok a i 4 (by decide) h) else 0
@[inline] def wr32 (a : ByteArray) (i : USize) (v : UInt32) : ByteArray :=
  if h : i < a.usize / 4 then a.usetUInt32LE (i * 4) v (ok a i 4 (by decide) h) else a

/-- Buffer zerado de `k` palavras de 64 bits. -/
@[inline] def zeros64 (k : Nat) : ByteArray := ByteArray.replicate (k * 8) 0
@[inline] def zeros32 (k : Nat) : ByteArray := ByteArray.replicate (k * 4) 0

end Tabulean.Raw
