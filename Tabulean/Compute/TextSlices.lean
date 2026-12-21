import Tabulean.Utf8
import Tabulean.Compute.Par

/-! # Copiar trechos de um texto em bytes

`TextBuf.slices? d lo hi` monta a coluna com os textos `d[lo j, hi j)`, sem criar uma `String` por linha. É a cópia de linhas de `take` e a
conversão da forma `dict` para o layout Arrow (`StrBuf.text?`). Vale também para texto com UTF-8 inválido: cada trecho decodifica para o
mesmo valor (`Utf8.decode_extract`). -/

set_option linter.deprecated false

namespace Tabulean

/-! ## Texto: decodificar um trecho é decodificar a cópia dele -/

namespace Utf8

theorem lossyGo_congr (b b' : ByteArray) (stop stop' : Nat) (i i' : Nat) (acc : String) (h : stop - i = stop' - i')
    (hb : ∀ k, i + k < stop → byteAt b (i + k) = byteAt b' (i' + k)) : lossyGo b stop i acc = lossyGo b' stop' i' acc := by
  induction hd : stop - i using Nat.strongRecOn generalizing i i' acc with
  | _ d ih =>
  subst hd
  rw [lossyGo.eq_def b, lossyGo.eq_def b']
  by_cases h0 : i < stop
  · have h0' : i' < stop' := by omega
    rw [if_pos h0, if_pos h0']
    have step : ∀ (k : Nat) (s : String), 0 < k → lossyGo b stop (i + k) s = lossyGo b' stop' (i' + k) s := fun k s hk =>
      ih (stop - (i + k)) (by omega) _ _ _ (by omega)
        (fun j hj => by have := hb (k + j) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) rfl
    have e0 : byteAt b i = byteAt b' i' := hb 0 h0
    have d1 : (i + 1 < stop) = (i' + 1 < stop') := by rw [eq_iff_iff]; omega
    have d2 : (i + 2 < stop) = (i' + 2 < stop') := by rw [eq_iff_iff]; omega
    have d3 : (i + 3 < stop) = (i' + 3 < stop') := by rw [eq_iff_iff]; omega
    simp only [e0, d1, d2, d3]
    by_cases h1 : i + 1 < stop
    · have e1 := hb 1 h1
      simp only [e1]
      by_cases h2 : i + 2 < stop
      · have e2 := hb 2 h2
        simp only [e2]
        by_cases h3 : i + 3 < stop
        · have e3 := hb 3 h3
          simp only [e3, step _ _ (Nat.succ_pos _)]
        · have h3' : ¬ i' + 3 < stop' := by omega
          simp only [h3', step _ _ (Nat.succ_pos _), decide_false, Bool.and_false, Bool.false_and]
          rfl
      · have h2' : ¬ i' + 2 < stop' := by omega
        have h3' : ¬ i' + 3 < stop' := by omega
        simp only [h2', h3', step _ _ (Nat.succ_pos _), decide_false, Bool.and_false, Bool.false_and]
        rfl
    · have h1' : ¬ i' + 1 < stop' := by omega
      have h2' : ¬ i' + 2 < stop' := by omega
      have h3' : ¬ i' + 3 < stop' := by omega
      simp only [h1', h2', h3', step _ _ (Nat.succ_pos _), decide_false, Bool.and_false, Bool.false_and]
      rfl
  · rw [if_neg h0, if_neg (by omega)]

theorem byteAt_extract (b : ByteArray) (s t k : Nat) (h : s + k < min t b.size) : byteAt (b.extract s t) k = byteAt b (s + k) := by
  unfold byteAt
  rw [dif_pos (by rw [ByteArray.size_extract]; omega), dif_pos (by omega), ByteArray.getElem_extract]

/-- **O valor de um trecho depende só dos bytes dele.** -/
theorem decode_extract (b : ByteArray) (s t : Nat) :
    decode b s t = decode (b.extract s t) 0 (b.extract s t).size := by
  unfold decode
  rw [ByteArray.extract_zero_size]
  cases String.fromUTF8? (b.extract s t) with
  | some _ => rfl
  | none =>
    refine lossyGo_congr _ _ _ _ _ _ _ (by rw [ByteArray.size_extract]; omega) fun k hk => ?_
    rw [Nat.zero_add, byteAt_extract _ _ _ _ hk]

end Utf8

/-! ## Colar trechos -/

namespace Slices
variable {m : Nat}

theorem foldR_append (w : Fin m → ByteArray) (lo hi : Nat) (acc : ByteArray) :
    foldR (fun a j => a ++ w j) lo hi acc = acc ++ foldR (fun a j => a ++ w j) lo hi .empty := by
  induction h : hi - lo generalizing lo acc with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega), ByteArray.append_empty]
  | succ k ih =>
    by_cases hn : lo < m
    · rw [foldR_step _ lo hi acc (by omega) hn, foldR_step _ lo hi ByteArray.empty (by omega) hn, ih (lo + 1) (acc ++ w ⟨lo, hn⟩) (by omega),
        ih (lo + 1) (ByteArray.empty ++ w ⟨lo, hn⟩) (by omega), ByteArray.empty_append, ByteArray.append_assoc]
    · rw [foldR_stop _ lo hi acc (by omega), foldR_stop _ lo hi ByteArray.empty (by omega), ByteArray.append_empty]

/-- Os `k` primeiros trechos colados. -/
def cat (w : Fin m → ByteArray) (k : Nat) : ByteArray := foldR (fun a j => a ++ w j) 0 k .empty

theorem cat_succ (w : Fin m → ByteArray) (k : Nat) (hk : k < m) : cat w (k + 1) = cat w k ++ w ⟨k, hk⟩ := by
  unfold cat
  rw [foldR_split _ 0 k (k + 1) _ (by omega) (by omega), foldR_step _ k (k + 1) _ (by omega) hk,
    foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]

theorem cat_split (w : Fin m → ByteArray) (k : Nat) (hk : k ≤ m) : ∃ r, cat w m = cat w k ++ r := by
  refine ⟨foldR (fun a j => a ++ w j) k m .empty, ?_⟩
  unfold cat
  rw [foldR_split _ 0 k m _ (by omega) hk, foldR_append]

theorem size_cat_le (w : Fin m → ByteArray) (k : Nat) (hk : k ≤ m) : (cat w k).size ≤ (cat w m).size := by
  obtain ⟨r, hr⟩ := cat_split w k hk
  rw [hr, ByteArray.size_append]; omega

/-- O trecho `j` está entre os tamanhos acumulados. -/
theorem extract_cat (w : Fin m → ByteArray) (j : Fin m) :
    (cat w m).extract (cat w j.val).size (cat w (j.val + 1)).size = w j := by
  obtain ⟨r, hr⟩ := cat_split w (j.val + 1) j.isLt
  have e : ∀ (x y : ByteArray) (i : Nat), (x ++ y).extract i x.size = x.extract i x.size := fun x y i => by
    ext1; simp [← ByteArray.size_data]
  rw [hr, e, cat_succ w j.val j.isLt]
  exact ByteArray.extract_append_eq_right rfl (ByteArray.size_append)

/-- Cola os bytes `[lo j, hi j)` de `d`, em `T` tarefas. -/
@[specialize] def bytes (d : ByteArray) (lo hi : Fin m → Nat) (T : Nat) : ByteArray :=
  parCombine (nBlocks m) (fun b => foldR (fun a j => let s := lo j; d.copySlice s a a.size (hi j - s) false)
    (b.val * blockSize) ((b.val + 1) * blockSize) .empty) (· ++ ·) .empty T

theorem bytes_eq (d : ByteArray) (lo hi : Fin m → Nat) (T : Nat) :
    bytes d lo hi T = cat (fun j => d.extract (lo j) (hi j)) m := by
  have e : (fun (a : ByteArray) (j : Fin m) => d.copySlice (lo j) a a.size (hi j - lo j) false) =
      fun a j => a ++ d.extract (lo j) (hi j) := by
    funext a j
    ext1
    simp only [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract]
    rw [show a.size = a.data.size from rfl, Array.extract_size, Array.extract_eq_empty_of_le (as := a.data) (i := _ + _) (by omega), Array.append_empty]
    congr 1
    by_cases h : lo j ≤ hi j
    · rw [Nat.add_sub_cancel' h]
    · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]
  unfold bytes
  simp only [e]
  rw [parCombine_eq, foldR_blocks _ ByteArray.empty blockSize (nBlocks m) (nBlocks_cover m) (· ++ ·)
    (fun acc lo hi => (foldR_append _ lo hi acc).symm)]
  rfl

/-- Fins dos trechos: escreve `pos + len k + … + len j` na posição `j + 1`, para `j ≥ k`. -/
@[specialize] def endsGo (len : Fin m → Nat) (mU : USize) (hm : mU.toNat = m) (k : USize) (pos : UInt32) (a : ByteArray)
    (ha : a.size = (m + 1) * Word.width UInt32) (hus : a.size < USize.size) : {a' : ByteArray // a'.size = (m + 1) * Word.width UInt32} :=
  if h : k < mU then
    have hk : k.toNat < m := hm ▸ USize.lt_iff_toNat_lt.mp h
    let p := pos + UInt32.ofNat (len ⟨k.toNat, hk⟩)
    endsGo len mU hm (k + 1) p (Word.uwrite a (k + 1) p ⟨Buf.idx_bound ha _ (by rw [usize_toNat_succ k mU h]; omega), hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ha) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨a, ha⟩
termination_by m - k.toNat
decreasing_by rw [usize_toNat_succ k mU h]; omega

theorem endsGo_spec (w : Fin m → ByteArray) (len : Fin m → Nat) (hl : ∀ j, len j = (w j).size) (mU : USize) (hm : mU.toNat = m)
    (k : USize) (pos : UInt32) (a : ByteArray) (ha hus) (hk : k.toNat ≤ m) (hp : pos = UInt32.ofNat (cat w k.toNat).size) (j : Nat) (hj : j ≤ m) :
    Word.read (α := UInt32) (endsGo len mU hm k pos a ha hus).1 j =
      if j ≤ k.toNat then Word.read a j else UInt32.ofNat (cat w j).size := by
  induction k, pos, a, ha, hus using endsGo.induct (len := len) (hm := hm) with
  | case1 k pos a ha hus h hk' p ih =>
    have hs := usize_toNat_succ k mU h
    have hp' : p = UInt32.ofNat (cat w (k + 1).toNat).size := by
      rw [hs, cat_succ w _ hk', ByteArray.size_append, UInt32.ofNat_add, ← hl, ← hp]
    rw [endsGo, dif_pos h, ih (by omega) hp', Word.uwrite_eq, hs]
    by_cases h1 : j ≤ k.toNat
    · rw [if_pos (by omega), if_pos h1, Word.read_write_ne _ _ _ _ (by omega)]
    · rw [if_neg h1]
      by_cases h2 : j = k.toNat + 1
      · subst h2
        rw [if_pos (Nat.le_refl _), Word.read_write_self _ _ _ (by rw [ha]; exact Nat.mul_le_mul_right _ (by omega)) hus, hp', hs]
      · rw [if_neg (by omega)]
  | case2 k pos a ha hus h =>
    have : ¬ k.toNat < m := fun h' => h (USize.lt_iff_toNat_lt.mpr (hm ▸ h'))
    rw [endsGo, dif_neg h, if_pos (by omega)]

/-- Posições dos trechos no layout Arrow. -/
@[inline] def ends (len : Fin m → Nat) (h : m * 8 < USize.size) : Buf UInt32 (m + 1) :=
  let r := endsGo len (USize.ofNat m) (toNat_ofNat_lt (by omega)) 0 0
    (Word.write (ByteArray.replicate ((m + 1) * Word.width UInt32) 0) 0 (0 : UInt32)) (by rw [Word.size_write, Buf.size_replicate])
    (by rw [Word.size_write, Buf.size_replicate]; exact TextBuf.offs_small m h)
  ⟨r.1, r.2, by rw [r.2]; exact TextBuf.offs_small m h⟩

theorem get_ends (w : Fin m → ByteArray) (len : Fin m → Nat) (hl : ∀ j, len j = (w j).size) (h) (j : Fin (m + 1)) :
    (ends len h).get j = UInt32.ofNat (cat w j.val).size := by
  have := endsGo_spec w len hl (USize.ofNat m) (toNat_ofNat_lt (by omega)) 0 0
    (Word.write (ByteArray.replicate ((m + 1) * Word.width UInt32) 0) 0 (0 : UInt32)) (by rw [Word.size_write, Buf.size_replicate])
    (by rw [Word.size_write, Buf.size_replicate]; exact TextBuf.offs_small m h) (by simp)
    (by simp [cat, foldR_stop_of_ge]) j.val (by omega)
  refine this.trans ?_
  split
  · rename_i h0
    have h0 : j.val = 0 := by simpa using h0
    rw [h0, show cat w 0 = .empty from foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]
    exact Word.read_write_self _ _ _ (by rw [Buf.size_replicate]; exact Nat.mul_le_mul_right _ (by omega))
      (by rw [Buf.size_replicate]; exact TextBuf.offs_small m h)
  · rfl

end Slices

namespace TextBuf
variable {m : Nat}

/-- Coluna com os textos `d[lo j, hi j)`, copiados em bytes. `none` se não couber em posições `int32`. -/
@[specialize] def slices? (d : ByteArray) (lo hi : Fin m → Nat) (h : m * 8 < USize.size) (T : Nat) : Option (TextBuf m) :=
  let b := Slices.bytes d lo hi T
  if b.size < 2 ^ 31 then
    some { offsets := Slices.ends (fun j => min (hi j) d.size - lo j) h, data := b }
  else none

theorem load_slices? {d : ByteArray} {lo hi : Fin m → Nat} {h : m * 8 < USize.size} {T : Nat} {r : TextBuf m}
    (e : slices? d lo hi h T = some r) (j : Fin m) : r.load j = Utf8.decode d (lo j) (hi j) := by
  unfold slices? at e
  simp only at e
  split at e
  · rename_i hb
    cases e
    rw [Slices.bytes_eq] at hb
    have hs : ∀ k, k ≤ m → (Slices.cat (fun j => d.extract (lo j) (hi j)) k).size < 2 ^ 32 := fun k hk => by
      have := Slices.size_cat_le (fun j => d.extract (lo j) (hi j)) k hk; omega
    show Utf8.decode (Slices.bytes d lo hi T) (UInt32.toNat _) (UInt32.toNat _) = _
    rw [Slices.bytes_eq, Slices.get_ends (fun j => d.extract (lo j) (hi j)) _ (fun j => ByteArray.size_extract.symm),
      Slices.get_ends (fun j => d.extract (lo j) (hi j)) _ (fun j => ByteArray.size_extract.symm),
      UInt32.toNat_ofNat_of_lt' (hs _ (by omega)), UInt32.toNat_ofNat_of_lt' (hs _ (by simp; omega)),
      Utf8.decode_extract, Slices.extract_cat, ← Utf8.decode_extract]
  · cases e

/-- Trechos de bytes ASCII são ASCII. -/
theorem ascii_slices {d : ByteArray} {lo hi : Fin m → Nat} {h : m * 8 < USize.size} {T : Nat} {r : TextBuf m}
    (e : slices? d lo hi h T = some r) (ha : Utf8.Ascii d) : Utf8.Ascii r.data := by
  have key : ∀ k ≤ m, Utf8.Ascii (Slices.cat (fun j => d.extract (lo j) (hi j)) k) := by
    intro k
    induction k with
    | zero => intro _; rw [show Slices.cat _ 0 = .empty from foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]; exact .empty
    | succ k ih => intro hk; rw [Slices.cat_succ _ k hk]; exact (ih (by omega)).append (ha.extract _ _)
  unfold slices? at e
  simp only at e
  split at e
  · cases e; dsimp only; rw [Slices.bytes_eq]; exact key m (Nat.le_refl _)
  · cases e

end TextBuf

end Tabulean
