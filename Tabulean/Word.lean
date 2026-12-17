
/-! Leitura/escrita de palavras little-endian em `ByteArray`, indexadas por *palavra*.

`read`/`write` são totais: fora dos limites (ou se o buffer não cabe em `USize`), `read`
devolve `0` e `write` não faz nada. Assim os lemas ficam não-dependentes
(`read_write_self`, `read_write_ne`, `size_write`), e é só isso que o resto da biblioteca
usa para provar as especificações das colunas.

Implementação: `ByteArray.ugetUInt32LE`/`usetUInt32LE`/… (Lean ≥ 4.38), um load/store nativo. -/

namespace Tabulean

theorem toNat_ofNat_lt {n : Nat} (h : n < USize.size) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt' h

theorem getElem_set!' (a : ByteArray) (i j : Nat) (v : UInt8) (hj : j < (a.set! i v).size) :
    (a.set! i v)[j] = if i = j then v else a[j]'(by simpa using hj) := by
  by_cases hi : i < a.size
  · exact ByteArray.getElem_set! a i j v hi _
  · have hne : i ≠ j := by simp at hj; omega
    simp only [hne, if_false]
    rw [ByteArray.getElem_set!_ne a i j v hne]

theorem lt_eq_false {a b : Nat} (h : b ≤ a) : (a < b) = False := by simp; omega
theorem sub_lt_eq {a b c : Nat} (h : b ≤ a) : (a - b < c) = (a < b + c) := by simp; omega

theorem uget_congr_UInt16 (a : ByteArray) {j k : USize} (e : j = k) (h1 h2) :
    a.ugetUInt16LE j h1 = a.ugetUInt16LE k h2 := by subst e; rfl
theorem uset_congr_UInt16 (a : ByteArray) (v : UInt16) {j k : USize} (e : j = k) (h1 h2) :
    a.usetUInt16LE j v h1 = a.usetUInt16LE k v h2 := by subst e; rfl
theorem uget_congr_UInt32 (a : ByteArray) {j k : USize} (e : j = k) (h1 h2) :
    a.ugetUInt32LE j h1 = a.ugetUInt32LE k h2 := by subst e; rfl
theorem uset_congr_UInt32 (a : ByteArray) (v : UInt32) {j k : USize} (e : j = k) (h1 h2) :
    a.usetUInt32LE j v h1 = a.usetUInt32LE k v h2 := by subst e; rfl
theorem uget_congr_UInt64 (a : ByteArray) {j k : USize} (e : j = k) (h1 h2) :
    a.ugetUInt64LE j h1 = a.ugetUInt64LE k h2 := by subst e; rfl
theorem uset_congr_UInt64 (a : ByteArray) (v : UInt64) {j k : USize} (e : j = k) (h1 h2) :
    a.usetUInt64LE j v h1 = a.usetUInt64LE k v h2 := by subst e; rfl

/-! ### Aritmética de índices `USize` sem estouro (para os laços rápidos) -/

theorem usize_toNat_mul_lt (a b : USize) (h : a.toNat * b.toNat < USize.size) : (a * b).toNat = a.toNat * b.toNat := by
  rw [USize.toNat_mul]; exact Nat.mod_eq_of_lt h
theorem usize_toNat_add_lt (a b : USize) (h : a.toNat + b.toNat < USize.size) : (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h
theorem usize_toNat_succ (k n : USize) (h : k < n) : (k + 1).toNat = k.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h; have := n.toNat_lt_size
  rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp
theorem usize_toNat_mulc (i : USize) (c : Nat) (hc : c < 2^32) (h : i.toNat * c < USize.size) :
    (i * USize.ofNat c).toNat = i.toNat * c := by
  have hc' : (USize.ofNat c).toNat = c := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hc USize.le_size)
  rw [usize_toNat_mul_lt _ _ (by rw [hc']; exact h), hc']

/-- Remontagem little-endian de um `UInt16` a partir dos seus bytes (prova bit a bit, sem axiomas nativos). -/
theorem reassemble_UInt16 (v : UInt16) : (v.toUInt8.toUInt16 ||| (v >>> 8).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hk]
  rcases Nat.lt_or_ge k 8 with h1 | h1 <;>
    first | omega | simp [h1, hk, lt_eq_false, sub_lt_eq]

/-- Remontagem little-endian de um `UInt32` a partir dos seus bytes (prova bit a bit, sem axiomas nativos). -/
theorem reassemble_UInt32 (v : UInt32) : (v.toUInt8.toUInt32 ||| (v >>> 8).toUInt8.toUInt32 <<< 8 ||| (v >>> 16).toUInt8.toUInt32 <<< 16 ||| (v >>> 24).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hk]
  rcases Nat.lt_or_ge k 8 with h1 | h1 <;>
    rcases Nat.lt_or_ge k 16 with h2 | h2 <;>
    rcases Nat.lt_or_ge k 24 with h3 | h3 <;>
    first | omega | simp [h1, h2, h3, hk, lt_eq_false, sub_lt_eq]

/-- Remontagem little-endian de um `UInt64` a partir dos seus bytes (prova bit a bit, sem axiomas nativos). -/
theorem reassemble_UInt64 (v : UInt64) : (v.toUInt8.toUInt64 ||| (v >>> 8).toUInt8.toUInt64 <<< 8 ||| (v >>> 16).toUInt8.toUInt64 <<< 16 ||| (v >>> 24).toUInt8.toUInt64 <<< 24 ||| (v >>> 32).toUInt8.toUInt64 <<< 32 ||| (v >>> 40).toUInt8.toUInt64 <<< 40 ||| (v >>> 48).toUInt8.toUInt64 <<< 48 ||| (v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hk]
  rcases Nat.lt_or_ge k 8 with h1 | h1 <;>
    rcases Nat.lt_or_ge k 16 with h2 | h2 <;>
    rcases Nat.lt_or_ge k 24 with h3 | h3 <;>
    rcases Nat.lt_or_ge k 32 with h4 | h4 <;>
    rcases Nat.lt_or_ge k 40 with h5 | h5 <;>
    rcases Nat.lt_or_ge k 48 with h6 | h6 <;>
    rcases Nat.lt_or_ge k 56 with h7 | h7 <;>
    first | omega | simp [h1, h2, h3, h4, h5, h6, h7, hk, lt_eq_false, sub_lt_eq]

namespace W16

@[inline] def read (a : ByteArray) (i : Nat) : UInt16 :=
  if h : i * 2 + 2 ≤ a.size ∧ a.size < USize.size then
    a.ugetUInt16LE (USize.ofNat (i * 2)) (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else 0

@[inline] def write (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray :=
  if h : i * 2 + 2 ≤ a.size ∧ a.size < USize.size then
    a.usetUInt16LE (USize.ofNat (i * 2)) v (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else a

theorem size_uset (a : ByteArray) (i : USize) (v : UInt16) (h : i.toNat + 2 ≤ a.size) :
    (a.usetUInt16LE i v h).size = a.size := by
  unfold ByteArray.usetUInt16LE; simp only [ByteArray.size_set!]

theorem size_write (a : ByteArray) (i : Nat) (v : UInt16) : (write a i v).size = a.size := by
  unfold write; split
  · exact size_uset ..
  · rfl

theorem uset_get_outside (a : ByteArray) (i : USize) (v : UInt16) (h : i.toNat + 2 ≤ a.size)
    (k : Nat) (hout : k < i.toNat ∨ i.toNat + 2 ≤ k) :
    (a.usetUInt16LE i v h)[k]! = a[k]! := by
  unfold ByteArray.usetUInt16LE
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 1) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat) k _ (by omega)]

theorem uget_congr (a b : ByteArray) (i : USize) (ha : i.toNat + 2 ≤ a.size) (hb : i.toNat + 2 ≤ b.size)
    (heq : ∀ k (hka : k < a.size) (hkb : k < b.size), i.toNat ≤ k → k < i.toNat + 2 → a[k] = b[k]) :
    a.ugetUInt16LE i ha = b.ugetUInt16LE i hb := by
  unfold ByteArray.ugetUInt16LE
  dsimp only
  rw [heq (i.toNat + 0) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 1) (by omega) (by omega) (by omega) (by omega)]

theorem read_write_self (a : ByteArray) (i : Nat) (v : UInt16)
    (h1 : (i + 1) * 2 ≤ a.size) (h2 : a.size < USize.size) : read (write a i v) i = v := by
  have hb : i * 2 + 2 ≤ a.size := by rw [Nat.succ_mul] at h1; exact h1
  unfold read write
  simp only [hb, h2, and_self, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (by simp only [size_uset]; exact eq_true ⟨hb, h2⟩)]
  unfold ByteArray.ugetUInt16LE ByteArray.usetUInt16LE
  simp only [toNat_ofNat_lt (show i * 2 < USize.size by omega)]
  simp only [getElem_set!']
  simp
  exact reassemble_UInt16 v

theorem read_write_ne (a : ByteArray) (i j : Nat) (v : UInt16) (hij : i ≠ j) :
    read (write a i v) j = read a j := by
  unfold write
  split
  · rename_i hw
    unfold read
    simp only [size_uset]
    split
    · rename_i hr
      apply uget_congr
      intro k hka hkb hlo hhi
      rw [← getElem!_pos _ k hka, ← getElem!_pos _ k hkb]
      apply uset_get_outside
      rw [toNat_ofNat_lt (by omega)] at hlo hhi ⊢
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · right; omega
      · left; omega
    · rfl
  · rfl

/-- Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime). -/
@[inline] def uread (a : ByteArray) (i : USize) (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) : UInt16 :=
  a.ugetUInt16LE (i * USize.ofNat 2) (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

@[inline] def uwrite (a : ByteArray) (i : USize) (v : UInt16) (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt16LE (i * USize.ofNat 2) v (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

theorem uidx_eq (i : USize) (h : i.toNat * 2 + 2 ≤ USize.size) : USize.ofNat (i.toNat * 2) = i * USize.ofNat 2 := by
  apply USize.toNat_inj.mp
  rw [usize_toNat_mulc _ _ (by decide) (by omega), toNat_ofNat_lt (by omega)]

theorem uread_eq (a : ByteArray) (i : USize) (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) :
    uread a i h = read a i.toNat := by
  unfold uread read; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uget_congr_UInt16 a e.symm _ _

theorem uwrite_eq (a : ByteArray) (i : USize) (v : UInt16) (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) :
    uwrite a i v h = write a i.toNat v := by
  unfold uwrite write; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uset_congr_UInt16 a v e.symm _ _

end W16

namespace W32

@[inline] def read (a : ByteArray) (i : Nat) : UInt32 :=
  if h : i * 4 + 4 ≤ a.size ∧ a.size < USize.size then
    a.ugetUInt32LE (USize.ofNat (i * 4)) (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else 0

@[inline] def write (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  if h : i * 4 + 4 ≤ a.size ∧ a.size < USize.size then
    a.usetUInt32LE (USize.ofNat (i * 4)) v (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else a

theorem size_uset (a : ByteArray) (i : USize) (v : UInt32) (h : i.toNat + 4 ≤ a.size) :
    (a.usetUInt32LE i v h).size = a.size := by
  unfold ByteArray.usetUInt32LE; simp only [ByteArray.size_set!]

theorem size_write (a : ByteArray) (i : Nat) (v : UInt32) : (write a i v).size = a.size := by
  unfold write; split
  · exact size_uset ..
  · rfl

theorem uset_get_outside (a : ByteArray) (i : USize) (v : UInt32) (h : i.toNat + 4 ≤ a.size)
    (k : Nat) (hout : k < i.toNat ∨ i.toNat + 4 ≤ k) :
    (a.usetUInt32LE i v h)[k]! = a[k]! := by
  unfold ByteArray.usetUInt32LE
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 3) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 2) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 1) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat) k _ (by omega)]

theorem uget_congr (a b : ByteArray) (i : USize) (ha : i.toNat + 4 ≤ a.size) (hb : i.toNat + 4 ≤ b.size)
    (heq : ∀ k (hka : k < a.size) (hkb : k < b.size), i.toNat ≤ k → k < i.toNat + 4 → a[k] = b[k]) :
    a.ugetUInt32LE i ha = b.ugetUInt32LE i hb := by
  unfold ByteArray.ugetUInt32LE
  dsimp only
  rw [heq (i.toNat + 0) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 1) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 2) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 3) (by omega) (by omega) (by omega) (by omega)]

theorem read_write_self (a : ByteArray) (i : Nat) (v : UInt32)
    (h1 : (i + 1) * 4 ≤ a.size) (h2 : a.size < USize.size) : read (write a i v) i = v := by
  have hb : i * 4 + 4 ≤ a.size := by rw [Nat.succ_mul] at h1; exact h1
  unfold read write
  simp only [hb, h2, and_self, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (by simp only [size_uset]; exact eq_true ⟨hb, h2⟩)]
  unfold ByteArray.ugetUInt32LE ByteArray.usetUInt32LE
  simp only [toNat_ofNat_lt (show i * 4 < USize.size by omega)]
  simp only [getElem_set!']
  simp
  exact reassemble_UInt32 v

theorem read_write_ne (a : ByteArray) (i j : Nat) (v : UInt32) (hij : i ≠ j) :
    read (write a i v) j = read a j := by
  unfold write
  split
  · rename_i hw
    unfold read
    simp only [size_uset]
    split
    · rename_i hr
      apply uget_congr
      intro k hka hkb hlo hhi
      rw [← getElem!_pos _ k hka, ← getElem!_pos _ k hkb]
      apply uset_get_outside
      rw [toNat_ofNat_lt (by omega)] at hlo hhi ⊢
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · right; omega
      · left; omega
    · rfl
  · rfl

/-- Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime). -/
@[inline] def uread (a : ByteArray) (i : USize) (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) : UInt32 :=
  a.ugetUInt32LE (i * USize.ofNat 4) (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

@[inline] def uwrite (a : ByteArray) (i : USize) (v : UInt32) (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt32LE (i * USize.ofNat 4) v (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

theorem uidx_eq (i : USize) (h : i.toNat * 4 + 4 ≤ USize.size) : USize.ofNat (i.toNat * 4) = i * USize.ofNat 4 := by
  apply USize.toNat_inj.mp
  rw [usize_toNat_mulc _ _ (by decide) (by omega), toNat_ofNat_lt (by omega)]

theorem uread_eq (a : ByteArray) (i : USize) (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) :
    uread a i h = read a i.toNat := by
  unfold uread read; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uget_congr_UInt32 a e.symm _ _

theorem uwrite_eq (a : ByteArray) (i : USize) (v : UInt32) (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) :
    uwrite a i v h = write a i.toNat v := by
  unfold uwrite write; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uset_congr_UInt32 a v e.symm _ _

end W32

namespace W64

@[inline] def read (a : ByteArray) (i : Nat) : UInt64 :=
  if h : i * 8 + 8 ≤ a.size ∧ a.size < USize.size then
    a.ugetUInt64LE (USize.ofNat (i * 8)) (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else 0

@[inline] def write (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if h : i * 8 + 8 ≤ a.size ∧ a.size < USize.size then
    a.usetUInt64LE (USize.ofNat (i * 8)) v (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
  else a

theorem size_uset (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.size) :
    (a.usetUInt64LE i v h).size = a.size := by
  unfold ByteArray.usetUInt64LE; simp only [ByteArray.size_set!]

theorem size_write (a : ByteArray) (i : Nat) (v : UInt64) : (write a i v).size = a.size := by
  unfold write; split
  · exact size_uset ..
  · rfl

theorem uset_get_outside (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.size)
    (k : Nat) (hout : k < i.toNat ∨ i.toNat + 8 ≤ k) :
    (a.usetUInt64LE i v h)[k]! = a[k]! := by
  unfold ByteArray.usetUInt64LE
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 7) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 6) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 5) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 4) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 3) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 2) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat + 1) k _ (by omega)]
  rw [ByteArray.getElem!_set!_ne _ (i.toNat) k _ (by omega)]

theorem uget_congr (a b : ByteArray) (i : USize) (ha : i.toNat + 8 ≤ a.size) (hb : i.toNat + 8 ≤ b.size)
    (heq : ∀ k (hka : k < a.size) (hkb : k < b.size), i.toNat ≤ k → k < i.toNat + 8 → a[k] = b[k]) :
    a.ugetUInt64LE i ha = b.ugetUInt64LE i hb := by
  unfold ByteArray.ugetUInt64LE
  dsimp only
  rw [heq (i.toNat + 0) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 1) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 2) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 3) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 4) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 5) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 6) (by omega) (by omega) (by omega) (by omega)]
  rw [heq (i.toNat + 7) (by omega) (by omega) (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
theorem read_write_self (a : ByteArray) (i : Nat) (v : UInt64)
    (h1 : (i + 1) * 8 ≤ a.size) (h2 : a.size < USize.size) : read (write a i v) i = v := by
  have hb : i * 8 + 8 ≤ a.size := by rw [Nat.succ_mul] at h1; exact h1
  unfold read write
  simp only [hb, h2, and_self, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (by simp only [size_uset]; exact eq_true ⟨hb, h2⟩)]
  unfold ByteArray.ugetUInt64LE ByteArray.usetUInt64LE
  simp only [toNat_ofNat_lt (show i * 8 < USize.size by omega)]
  simp only [getElem_set!']
  simp
  exact reassemble_UInt64 v

theorem uset_get_outside' (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat + 8 ≤ a.size)
    (k : Nat) (hk : k < a.size) (hout : k < i.toNat ∨ i.toNat + 8 ≤ k) :
    (a.usetUInt64LE i v h)[k]'(by rw [size_uset]; exact hk) = a[k] := by
  have := uset_get_outside a i v h k hout
  rwa [getElem!_pos _ k (by rw [size_uset]; exact hk), getElem!_pos a k hk] at this

theorem read_write_ne (a : ByteArray) (i j : Nat) (v : UInt64) (hij : i ≠ j) :
    read (write a i v) j = read a j := by
  unfold write
  split
  · rename_i hw
    unfold read
    simp only [size_uset]
    split
    · rename_i hr
      apply uget_congr
      intro k hka hkb hlo hhi
      have hi8 : (USize.ofNat (i * 8)).toNat = i * 8 := toNat_ofNat_lt (by omega)
      have hj8 : (USize.ofNat (j * 8)).toNat = j * 8 := toNat_ofNat_lt (by omega)
      exact uset_get_outside' a _ v _ k hkb (by
        rw [hi8]; rw [hj8] at hlo hhi
        rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
        · right; omega
        · left; omega)
    · rfl
  · rfl

/-- Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime). -/
@[inline] def uread (a : ByteArray) (i : USize) (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) : UInt64 :=
  a.ugetUInt64LE (i * USize.ofNat 8) (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

@[inline] def uwrite (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt64LE (i * USize.ofNat 8) v (by rw [usize_toNat_mulc _ _ (by decide) (by omega)]; exact h.1)

theorem uidx_eq (i : USize) (h : i.toNat * 8 + 8 ≤ USize.size) : USize.ofNat (i.toNat * 8) = i * USize.ofNat 8 := by
  apply USize.toNat_inj.mp
  rw [usize_toNat_mulc _ _ (by decide) (by omega), toNat_ofNat_lt (by omega)]

theorem uread_eq (a : ByteArray) (i : USize) (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) :
    uread a i h = read a i.toNat := by
  unfold uread read; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uget_congr_UInt64 a e.symm _ _

theorem uwrite_eq (a : ByteArray) (i : USize) (v : UInt64) (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) :
    uwrite a i v h = write a i.toNat v := by
  unfold uwrite write; rw [dif_pos h]
  have e := uidx_eq i (by omega)
  exact uset_congr_UInt64 a v e.symm _ _

end W64

/-- Uma palavra de largura fixa armazenável em bytes, com as leis de leitura após escrita. -/
class Word (α : Type) where
  width : Nat
  width_pos : 0 < width
  zero : α
  read : ByteArray → Nat → α
  write : ByteArray → Nat → α → ByteArray
  size_write (a : ByteArray) (i : Nat) (v : α) : (write a i v).size = a.size
  read_write_self (a : ByteArray) (i : Nat) (v : α) :
    (i + 1) * width ≤ a.size → a.size < USize.size → read (write a i v) i = v
  read_write_ne (a : ByteArray) (i j : Nat) (v : α) : i ≠ j → read (write a i v) j = read a j
  /-- Versões rápidas (índice `USize`, sem teste de limites em runtime), iguais às de especificação. -/
  uread (a : ByteArray) (i : USize) : i.toNat * width + width ≤ a.size ∧ a.size < USize.size → α
  uwrite (a : ByteArray) (i : USize) (v : α) : i.toNat * width + width ≤ a.size ∧ a.size < USize.size → ByteArray
  uread_eq (a : ByteArray) (i : USize) (h) : uread a i h = read a i.toNat
  uwrite_eq (a : ByteArray) (i : USize) (v : α) (h) : uwrite a i v h = write a i.toNat v

instance : Word UInt16 where
  width := 2
  width_pos := by decide
  zero := 0
  read := W16.read
  write := W16.write
  size_write := W16.size_write
  read_write_self := W16.read_write_self
  read_write_ne := W16.read_write_ne
  uread := W16.uread
  uwrite := W16.uwrite
  uread_eq := W16.uread_eq
  uwrite_eq := W16.uwrite_eq

instance : Word UInt32 where
  width := 4
  width_pos := by decide
  zero := 0
  read := W32.read
  write := W32.write
  size_write := W32.size_write
  read_write_self := W32.read_write_self
  read_write_ne := W32.read_write_ne
  uread := W32.uread
  uwrite := W32.uwrite
  uread_eq := W32.uread_eq
  uwrite_eq := W32.uwrite_eq

instance : Word UInt64 where
  width := 8
  width_pos := by decide
  zero := 0
  read := W64.read
  write := W64.write
  size_write := W64.size_write
  read_write_self := W64.read_write_self
  read_write_ne := W64.read_write_ne
  uread := W64.uread
  uwrite := W64.uwrite
  uread_eq := W64.uread_eq
  uwrite_eq := W64.uwrite_eq

end Tabulean
