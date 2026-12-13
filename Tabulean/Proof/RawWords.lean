import Tabulean.Compute.Raw
import Tabulean.Buf

/-! # Leis de leitura/escrita dos acessos `Raw` (índice `USize`)

`Raw.rd64`/`wr64`/`rd32`/`wr32` são os acessos dos kernels de rascunho (tabelas hash,
acumuladores). Aqui eles são reduzidos a `W64.read`/`write` e `W32.read`/`write` (índice
`Nat`), que já têm as leis de leitura após escrita, e ganham os lemas que as provas de
`groupAgg` usam: tamanho, leitura após escrita, buffer zerado e extensão por `++`.

Todas as leis supõem `a.size < USize.size` (o buffer cabe no espaço de endereços); é o caso
de todo buffer que os kernels criam, desde que o número de linhas seja limitado. -/

namespace Tabulean.Raw

theorem usize_toNat (a : ByteArray) (hs : a.size < USize.size) : a.usize.toNat = a.size := by
  simp only [ByteArray.usize, Nat.toUSize]
  rw [USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt hs

theorem cond8 (a : ByteArray) (i : USize) (hs : a.size < USize.size) :
    i < a.usize / 8 ↔ i.toNat * 8 + 8 ≤ a.size := by
  rw [USize.lt_iff_toNat_lt, USize.toNat_div, usize_toNat a hs]
  have : (8 : USize).toNat = 8 := by simp
  rw [this]; omega

theorem cond4 (a : ByteArray) (i : USize) (hs : a.size < USize.size) :
    i < a.usize / 4 ↔ i.toNat * 4 + 4 ≤ a.size := by
  rw [USize.lt_iff_toNat_lt, USize.toNat_div, usize_toNat a hs]
  have : (4 : USize).toNat = 4 := by simp
  rw [this]; omega

theorem idx8 (i : USize) (h : i.toNat * 8 + 8 ≤ USize.size) : i * 8 = USize.ofNat (i.toNat * 8) :=
  (W64.uidx_eq i h).symm

theorem idx4 (i : USize) (h : i.toNat * 4 + 4 ≤ USize.size) : i * 4 = USize.ofNat (i.toNat * 4) :=
  (W32.uidx_eq i h).symm

theorem rd64_eq (a : ByteArray) (i : USize) (hs : a.size < USize.size) : rd64 a i = W64.read a i.toNat := by
  unfold rd64 W64.read
  by_cases h : i < a.usize / 8
  · have h' := (cond8 a i hs).mp h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ⟨h', hs⟩)]
    exact uget_congr_UInt64 a (idx8 i (by omega)) _ _
  · have h' : ¬(i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) := fun h2 => h ((cond8 a i hs).mpr h2.1)
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

theorem wr64_eq (a : ByteArray) (i : USize) (v : UInt64) (hs : a.size < USize.size) :
    wr64 a i v = W64.write a i.toNat v := by
  unfold wr64 W64.write
  by_cases h : i < a.usize / 8
  · have h' := (cond8 a i hs).mp h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ⟨h', hs⟩)]
    exact uset_congr_UInt64 a v (idx8 i (by omega)) _ _
  · have h' : ¬(i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) := fun h2 => h ((cond8 a i hs).mpr h2.1)
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

theorem rd32_eq (a : ByteArray) (i : USize) (hs : a.size < USize.size) : rd32 a i = W32.read a i.toNat := by
  unfold rd32 W32.read
  by_cases h : i < a.usize / 4
  · have h' := (cond4 a i hs).mp h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ⟨h', hs⟩)]
    exact uget_congr_UInt32 a (idx4 i (by omega)) _ _
  · have h' : ¬(i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) := fun h2 => h ((cond4 a i hs).mpr h2.1)
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

theorem wr32_eq (a : ByteArray) (i : USize) (v : UInt32) (hs : a.size < USize.size) :
    wr32 a i v = W32.write a i.toNat v := by
  unfold wr32 W32.write
  by_cases h : i < a.usize / 4
  · have h' := (cond4 a i hs).mp h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ⟨h', hs⟩)]
    exact uset_congr_UInt32 a v (idx4 i (by omega)) _ _
  · have h' : ¬(i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) := fun h2 => h ((cond4 a i hs).mpr h2.1)
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

@[simp] theorem size_wr64 (a : ByteArray) (i : USize) (v : UInt64) : (wr64 a i v).size = a.size := by
  unfold wr64; split
  · exact W64.size_uset ..
  · rfl

@[simp] theorem size_wr32 (a : ByteArray) (i : USize) (v : UInt32) : (wr32 a i v).size = a.size := by
  unfold wr32; split
  · exact W32.size_uset ..
  · rfl

theorem rd64_wr64_self (a : ByteArray) (i : USize) (v : UInt64) (hs : a.size < USize.size)
    (hi : i.toNat * 8 + 8 ≤ a.size) : rd64 (wr64 a i v) i = v := by
  rw [rd64_eq _ _ (by simpa using hs), wr64_eq _ _ _ hs]
  exact W64.read_write_self a _ v (by rw [Nat.succ_mul]; exact hi) hs

theorem rd64_wr64_ne (a : ByteArray) (i j : USize) (v : UInt64) (hs : a.size < USize.size) (hij : i ≠ j) :
    rd64 (wr64 a i v) j = rd64 a j := by
  rw [rd64_eq _ _ (by simpa using hs), wr64_eq _ _ _ hs, rd64_eq _ _ hs]
  exact W64.read_write_ne a _ _ v (fun e => hij (USize.toNat_inj.mp e))

theorem rd32_wr32_self (a : ByteArray) (i : USize) (v : UInt32) (hs : a.size < USize.size)
    (hi : i.toNat * 4 + 4 ≤ a.size) : rd32 (wr32 a i v) i = v := by
  rw [rd32_eq _ _ (by simpa using hs), wr32_eq _ _ _ hs]
  exact W32.read_write_self a _ v (by rw [Nat.succ_mul]; exact hi) hs

theorem rd32_wr32_ne (a : ByteArray) (i j : USize) (v : UInt32) (hs : a.size < USize.size) (hij : i ≠ j) :
    rd32 (wr32 a i v) j = rd32 a j := by
  rw [rd32_eq _ _ (by simpa using hs), wr32_eq _ _ _ hs, rd32_eq _ _ hs]
  exact W32.read_write_ne a _ _ v (fun e => hij (USize.toNat_inj.mp e))

/-- Leitura após escrita, numa forma só: igual se for o mesmo índice, senão a leitura antiga. -/
theorem rd64_wr64 (a : ByteArray) (i j : USize) (v : UInt64) (hs : a.size < USize.size)
    (hi : i.toNat * 8 + 8 ≤ a.size) : rd64 (wr64 a i v) j = if i = j then v else rd64 a j := by
  split
  · rename_i h; subst h; exact rd64_wr64_self a i v hs hi
  · rename_i h; exact rd64_wr64_ne a i j v hs h

theorem rd32_wr32 (a : ByteArray) (i j : USize) (v : UInt32) (hs : a.size < USize.size)
    (hi : i.toNat * 4 + 4 ≤ a.size) : rd32 (wr32 a i v) j = if i = j then v else rd32 a j := by
  split
  · rename_i h; subst h; exact rd32_wr32_self a i v hs hi
  · rename_i h; exact rd32_wr32_ne a i j v hs h

theorem getElem_replicate (n : Nat) (v : UInt8) (i : Nat) (h : i < (ByteArray.replicate n v).size) :
    (ByteArray.replicate n v)[i] = v := by
  simp [ByteArray.replicate, ByteArray.getElem_eq_getElem_data]

@[simp] theorem size_zeros64 (k : Nat) : (zeros64 k).size = k * 8 := Buf.size_replicate _ _
@[simp] theorem size_zeros32 (k : Nat) : (zeros32 k).size = k * 4 := Buf.size_replicate _ _

theorem rd64_zeros (k : Nat) (i : USize) (hs : k * 8 < USize.size) : rd64 (zeros64 k) i = 0 := by
  rw [rd64_eq _ _ (by simpa using hs)]
  unfold W64.read
  split
  · unfold ByteArray.ugetUInt64LE zeros64; simp [getElem_replicate]
  · rfl

theorem rd32_zeros (k : Nat) (i : USize) (hs : k * 4 < USize.size) : rd32 (zeros32 k) i = 0 := by
  rw [rd32_eq _ _ (by simpa using hs)]
  unfold W32.read
  split
  · unfold ByteArray.ugetUInt32LE zeros32; simp [getElem_replicate]
  · rfl

theorem rd64_append_left (a b : ByteArray) (i : USize) (hs : (a ++ b).size < USize.size)
    (hi : i.toNat * 8 + 8 ≤ a.size) : rd64 (a ++ b) i = rd64 a i := by
  have hsa : a.size < USize.size := by rw [ByteArray.size_append] at hs; omega
  rw [rd64_eq _ _ hs, rd64_eq _ _ hsa]
  unfold W64.read
  have hab : i.toNat * 8 + 8 ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [dite_eq_left_of_eq_true (eq_true ⟨hab, hs⟩), dite_eq_left_of_eq_true (eq_true ⟨hi, hsa⟩)]
  apply W64.uget_congr
  intro k hka hkb _ _
  exact ByteArray.getElem_append_left hkb

end Tabulean.Raw
