import Tabulean.Api.Take
import Tabulean.Compute.TextFn

/-! # Coluna de texto escrita linha a linha

`TextBuf.put? w` monta uma coluna em que cada linha `j` acrescenta os seus bytes ao fim do buffer (`w j`). É o caminho
das funções cujo resultado não é um trecho do texto de entrada, como `replace`. -/

namespace Tabulean

namespace Utf8

/-- Acrescenta `d[p, q)` a `a`. -/
@[inline] def putBytes (a d : ByteArray) (p q : Nat) : ByteArray := d.copySlice p a a.size (q - p) false

theorem putBytes_eq (a d : ByteArray) (p q : Nat) : putBytes a d p q = a ++ d.extract p q := by
  ext1
  simp only [putBytes, ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract]
  rw [show a.size = a.data.size from rfl, Array.extract_size, Array.extract_eq_empty_of_le (as := a.data) (i := _ + _) (by omega), Array.append_empty]
  congr 1
  by_cases h : p ≤ q
  · rw [Nat.add_sub_cancel' h]
  · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]

theorem toList_putBytes (a d : ByteArray) (p q : Nat) : (putBytes a d p q).data.toList = a.data.toList ++ bs d p q := by
  rw [putBytes_eq, ByteArray.data_append, Array.toList_append, bs_extract]

end Utf8

namespace StrPut
variable {m : Nat}

/-- Escreve as linhas a partir de `k`: os bytes em `d` e o fim de cada uma em `o`. -/
@[specialize] def go (w : Fin m → ByteArray → ByteArray) (mU : USize) (hm : mU.toNat = m) (k : USize) (d o : ByteArray)
    (ho : o.size = (m + 1) * Word.width UInt32) (hus : o.size < USize.size) :
    {r : ByteArray × ByteArray // r.2.size = (m + 1) * Word.width UInt32} :=
  if h : k < mU then
    have hk : k.toNat < m := hm ▸ USize.lt_iff_toNat_lt.mp h
    let d := w ⟨k.toNat, hk⟩ d
    go w mU hm (k + 1) d (Word.uwrite o (k + 1) (UInt32.ofNat d.size) ⟨Buf.idx_bound ho _ (by rw [usize_toNat_succ k mU h]; omega), hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ho) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨(d, o), ho⟩
termination_by m - k.toNat
decreasing_by rw [usize_toNat_succ k mU h]; omega

theorem go_spec (v : Fin m → ByteArray) (w : Fin m → ByteArray → ByteArray) (hw : ∀ j a, w j a = a ++ v j) (mU : USize) (hm : mU.toNat = m)
    (k : USize) (d o : ByteArray) (ho hus) (hk : k.toNat ≤ m) (hd : d = Slices.cat v k.toNat) :
    (go w mU hm k d o ho hus).1.1 = Slices.cat v m ∧ ∀ j, j ≤ m →
      Word.read (α := UInt32) (go w mU hm k d o ho hus).1.2 j = if j ≤ k.toNat then Word.read o j else UInt32.ofNat (Slices.cat v j).size := by
  induction k, d, o, ho, hus using go.induct (w := w) (hm := hm) with
  | case1 k d o ho hus h hk' d' ih =>
    have hs := usize_toNat_succ k mU h
    have hd' : d' = Slices.cat v (k + 1).toNat := by
      rw [hs, Slices.cat_succ v _ hk', ← hd]; exact hw _ _
    rw [go, dite_eq_left h]
    obtain ⟨i1, i2⟩ := ih (by omega) hd'
    refine ⟨i1, fun j hj => (i2 j hj).trans ?_⟩
    rw [Word.uwrite_eq, hs]
    by_cases h1 : j ≤ k.toNat
    · rw [ite_eq_left (by omega), ite_eq_left h1, Word.read_write_ne _ _ _ _ (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = k.toNat + 1
      · subst h2
        rw [ite_eq_left (Nat.le_refl _), Word.read_write_self _ _ _ (by rw [ho]; exact Nat.mul_le_mul_right _ (by omega)) hus, hd', hs]
      · rw [ite_eq_right (by omega)]
  | case2 k d o ho hus h =>
    have : ¬ k.toNat < m := fun h' => h (USize.lt_iff_toNat_lt.mpr (hm ▸ h'))
    rw [go, dite_eq_right h]
    refine ⟨by rw [hd, show k.toNat = m by omega], fun j hj => by rw [ite_eq_left (by omega)]⟩

/-- Todas as linhas. -/
@[inline] def run (w : Fin m → ByteArray → ByteArray) (h : m * 8 < USize.size) :
    {r : ByteArray × ByteArray // r.2.size = (m + 1) * Word.width UInt32} :=
  go w (USize.ofNat m) (toNat_ofNat_lt (by omega)) 0 .empty
    (Word.write (ByteArray.replicate ((m + 1) * Word.width UInt32) 0) 0 (0 : UInt32)) (by rw [Word.size_write, Buf.size_replicate])
    (by rw [Word.size_write, Buf.size_replicate]; exact TextBuf.offs_small m h)

theorem run_spec (v : Fin m → ByteArray) (w : Fin m → ByteArray → ByteArray) (hw : ∀ j a, w j a = a ++ v j) (h : m * 8 < USize.size) :
    (run w h).1.1 = Slices.cat v m ∧ ∀ i, i ≤ m → Word.read (α := UInt32) (run w h).1.2 i = UInt32.ofNat (Slices.cat v i).size := by
  obtain ⟨k1, k2⟩ := go_spec v w hw (USize.ofNat m) (toNat_ofNat_lt (by omega)) 0 .empty
    (Word.write (ByteArray.replicate ((m + 1) * Word.width UInt32) 0) 0 (0 : UInt32)) (by rw [Word.size_write, Buf.size_replicate])
    (by rw [Word.size_write, Buf.size_replicate]; exact TextBuf.offs_small m h) (by simp) (by simp [Slices.cat, foldR_stop_of_ge])
  refine ⟨k1, fun i hi => (k2 i hi).trans ?_⟩
  split
  · rename_i h0
    have h0 : i = 0 := by simpa using h0
    rw [h0, show Slices.cat v 0 = .empty from foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]
    exact Word.read_write_self _ _ _ (by rw [Buf.size_replicate]; exact Nat.mul_le_mul_right _ (by omega))
      (by rw [Buf.size_replicate]; exact TextBuf.offs_small m h)
  · rfl

end StrPut

namespace TextBuf
variable {m : Nat}

/-- Coluna em que a linha `j` são os bytes que `w j` acrescenta. `none` se não couber em posições `int32`. -/
@[inline] def put? (w : Fin m → ByteArray → ByteArray) (h : m * 8 < USize.size) : Option (TextBuf m) :=
  let r := StrPut.run w h
  if r.1.1.size < 2 ^ 31 then some { offsets := ⟨r.1.2, r.2, by rw [r.2]; exact offs_small m h⟩, data := r.1.1 } else none

/-- **O texto da linha `j`** é o dos bytes `v j`, se `w j` acrescenta `v j`. -/
theorem load_put? {w : Fin m → ByteArray → ByteArray} (v : Fin m → ByteArray) (hw : ∀ j a, w j a = a ++ v j) {h : m * 8 < USize.size}
    {r : TextBuf m} (e : put? w h = some r) (j : Fin m) : r.load j = Utf8.decode (v j) 0 (v j).size := by
  unfold put? at e
  obtain ⟨k1, k2⟩ := StrPut.run_spec v w hw h
  simp only at e
  split at e
  · rename_i hb
    cases e
    rw [k1] at hb
    have hs : ∀ i, i ≤ m → (Slices.cat v i).size < 2 ^ 32 := fun i hi => by have := Slices.size_cat_le v i hi; omega
    show Utf8.decode (StrPut.run w h).1.1 (UInt32.toNat (Word.read (α := UInt32) (StrPut.run w h).1.2 j.val)) (UInt32.toNat (Word.read (α := UInt32) (StrPut.run w h).1.2 (j.val + 1))) = _
    rw [k2 _ (by omega), k2 _ j.isLt, UInt32.toNat_ofNat_of_lt' (hs _ (by omega)), UInt32.toNat_ofNat_of_lt' (hs _ j.isLt), k1,
      Utf8.decode_extract, Slices.extract_cat]
  · cases e

/-- O mesmo, com os caracteres: `w j` acrescenta os bytes dos caracteres `l j`. -/
theorem load_put?_enc {w : Fin m → ByteArray → ByteArray} (l : Fin m → List Char)
    (hw : ∀ j a, (w j a).data.toList = a.data.toList ++ Utf8.enc (l j)) {h : m * 8 < USize.size}
    {r : TextBuf m} (e : put? w h = some r) (j : Fin m) : r.load j = String.ofList (l j) := by
  rw [load_put? (fun j => (Utf8.enc (l j)).toByteArray) (fun j a => ?_) e j]
  · apply Utf8.decode_of_bs
    rw [← Utf8.bs_extract, ByteArray.extract_zero_size]; simp
  · apply ByteArray.ext; apply Array.toList_inj.mp
    rw [hw, ByteArray.data_append, Array.toList_append]; simp

end TextBuf
end Tabulean
