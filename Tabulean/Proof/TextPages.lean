import Tabulean.Proof.ParquetStrFast
import Tabulean.IO.Delta
import Tabulean.Compute.TextFacts

/-! # Os textos de uma página

Os offsets que os laços do leitor calculam, em qualquer página que ele aceite, e os bytes que eles copiam do dicionário (`dictStrs_offs`):
se todo valor do dicionário é ASCII, ou UTF-8 válido, a página também é. O leitor usa isto para não conferir o texto de novo (`DictFacts`). -/

namespace Tabulean.Parquet
open Tabulean.IO
open IO.K IO.Snappy

theorem rdu32_off {b : ByteArray} {i : Nat} (h : i * 4 < USize.size) : rdu32 b (i.toUSize <<< 2) = rd32 b (4 * i) := by
  have ti := toUSize_toNat (n := i) (by omega)
  have e : (i.toUSize <<< 2).toNat = 4 * i := by
    have := shl_toNat i.toUSize 2 4 (by omega) rfl (by rw [ti]; omega); rw [this, ti]; omega
  rw [rdu32_eq, e]

theorem dictTotal_mono {d idx : ByteArray} {dn : UInt64} : ∀ (K : Nat) (k : USize) (tot : UInt64) (T : Nat), tot.toNat + K * 2 ^ 32 < 2 ^ 64 →
    dictStrTotal d dn idx k tot K = .ok T → tot.toNat ≤ T := by
  intro K
  induction K with
  | zero => intro p tot T _ h; cases h; exact Nat.le_refl _
  | succ K ih =>
    intro k tot T hw h
    unfold dictStrTotal at h
    dsimp only at h
    split at h
    · generalize rdu32 d _ - rdu32 d _ = l at h
      have hl := UInt32.toNat_lt l
      have e : (tot + l.toUInt64).toNat = tot.toNat + l.toNat := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64]; exact Nat.mod_eq_of_lt (by omega)
      have := ih _ _ T (by rw [e]; omega) h
      omega
    · cases h

/-- `P` vale para o texto vazio e para a junção de dois textos em que vale: ASCII e UTF-8 válido são assim. -/
structure Joins (P : ByteArray → Prop) : Prop where
  empty : P .empty
  append : ∀ {a b}, P a → P b → P (a ++ b)

theorem joins_ascii : Joins Utf8.Ascii := ⟨Utf8.Ascii.empty, Utf8.Ascii.append⟩
theorem joins_utf8 : Joins ByteArray.IsValidUTF8 := ⟨ByteArray.isValidUTF8_empty, ByteArray.IsValidUTF8.append⟩

/-- Os `n` valores do dicionário estão dentro de `vals`, e `P` vale em cada um. -/
def Entries (P : ByteArray → Prop) (offs vals : ByteArray) (n : Nat) : Prop :=
  vals.size < USize.size ∧ ∀ j < n, offAt offs j ≤ offAt offs (j + 1) ∧ offAt offs (j + 1) ≤ vals.size ∧ P (vals.extract (offAt offs j) (offAt offs (j + 1)))

/-- Copiar `[a, a + len)` para a posição `o` junta esse trecho aos `o` primeiros bytes. -/
theorem extract_copyBytes {src D : ByteArray} {a o len : Nat} (hs : a + len ≤ src.size) (hz : src.size < USize.size) (hn : o + len ≤ D.size)
    (hu : D.size + 8 < USize.size) :
    (copyBytes src a.toUSize D o.toUSize len.toUSize).extract 0 (o + len) = D.extract 0 o ++ src.extract a (a + len) := by
  have hc := size_copyB (src := src) (a := a) hn hu
  have z : (D.extract 0 o).size = o := by simp; omega
  apply ext_gb
  · rw [ByteArray.size_append, z, ByteArray.size_extract, ByteArray.size_extract, hc]; omega
  · intro i
    rw [gb_append, z, gb_extract', gb_extract', gb_extract']
    by_cases c : i < o + len
    · rw [ite_eq_left (by omega), Nat.zero_add, gb_copyBytes hs hz hn hu c]
      by_cases c2 : i < o
      · rw [ite_eq_left c2, ite_eq_left c2, ite_eq_left (by omega)]
      · rw [ite_eq_right c2, ite_eq_right c2, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Dicionário:** os offsets de uma página de índices, e o que vale nos bytes dela. `K` é quantas linhas válidas faltam. -/
theorem dictStrs_offs {d vals idx pv : ByteArray} {all : Bool} {dn n T : Nat} {E : Nat} (hn : n * 8 < USize.size) (hT : T < 2 ^ 31)
    (hdn : dn * 8 < USize.size) (hdn2 : dn < 2 ^ 31) (hd : OffsTo d dn dn E)
    (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (f r K o : Nat) (k : USize) (tot : UInt64) (offs data : ByteArray), r + f = n →
      K = (if all then f else cnt (bitAt pv) r f) → tot.toNat = o → o + K * 2 ^ 32 < 2 ^ 64 → OffsTo offs n r o → data.size = T →
      dictStrTotal d dn.toUInt64 idx k tot K = .ok T →
      let R := dictStrs d vals idx pv all r.toUSize k n.toUSize o.toUSize offs data f
      OffsTo R.1 n n T ∧ R.2.size = T ∧ ∀ P, Joins P → Entries P d vals dn → P (data.extract 0 o) → P R.2 := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro r K o k tot offs data hr hK ho _ hO hd h
    have : K = 0 := by rw [hK]; split <;> rfl
    subst this; cases h
    obtain rfl : r = n := by omega
    subst ho; exact ⟨hO, hd, fun P _ _ hp => by rwa [show tot.toNat = data.size from hd.symm, ByteArray.extract_zero_size] at hp⟩
  | succ f ih =>
    intro r K o k tot offs data hr hK ho hw hO hds h
    dsimp only
    unfold dictStrs
    rw [ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega))]
    have r1 : r.toUSize + 1 = (r + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
    have cell : (all || bitAtU pv r.toUSize) = (all || bitAt pv r) := by
      rcases hpv with h | h
      · simp [h]
      · rw [bitAtU_eq _ h, toUSize_toNat (by omega)]
    rw [cell, r1]
    have cs : cnt (bitAt pv) r (f + 1) = (if bitAt pv r then 1 else 0) + cnt (bitAt pv) (r + 1) f := by
      have := cnt_add (bitAt pv) r 1 f
      rw [Nat.add_comm 1 f] at this; rw [this]; simp [cnt]
    by_cases c : (all || bitAt pv r) = true
    · rw [ite_eq_left c]
      obtain ⟨K', hK1, hK2⟩ : ∃ K', K = K' + 1 ∧ K' = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        cases all
        · simp only [Bool.false_or] at c
          rw [cs] at hK; simp only [c, Bool.false_eq_true, ↓reduceIte] at hK ⊢
          exact ⟨_, by omega, rfl⟩
        · simp only [↓reduceIte] at hK ⊢; exact ⟨f, hK, rfl⟩
      subst hK1
      unfold dictStrTotal at h
      dsimp only at h ⊢
      generalize rdu32 idx (k <<< 2) = ix at *
      split at h
      case isFalse => cases h
      rename_i hix
      have hix : ix.toNat < dn := by
        have := UInt64.lt_iff_toNat_lt.1 hix
        rw [UInt32.toNat_toUInt64, show dn.toUInt64.toNat = dn from Nat.mod_eq_of_lt (by omega)] at this; exact this
      have eu : ix.toUInt64.toUSize = ix.toNat.toUSize := by
        apply USize.toNat_inj.1; rw [toUSize_toNat (by omega)]; simp
      have eu' : ix.toUSize = ix.toNat.toUSize := by
        apply USize.toNat_inj.1; rw [toUSize_toNat (by omega)]; simp
      have e1 : ix.toNat.toUSize + 1 = (ix.toNat + 1).toUSize := by rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
      rw [eu, e1, rdu32_off (by omega), rdu32_off (by omega)] at h
      rw [eu', e1, rdu32_off (by omega), rdu32_off (by omega)]
      have hm := hd.mono ix.toNat (ix.toNat + 1) (by omega) (by omega)
      unfold offAt at hm
      generalize ha : rd32 d (4 * ix.toNat) = a at *
      generalize hz' : rd32 d (4 * (ix.toNat + 1)) = z at *
      have hz := UInt32.toNat_lt z
      have el : (z - a).toNat = z.toNat - a.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 hm)
      have tz : z.toUSize.toNat = z.toNat := by simp
      have ta : a.toUSize.toNat = a.toNat := by simp
      have tl : (z.toUSize - a.toUSize).toNat = z.toNat - a.toNat := by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), tz, ta]
      generalize hlen : z.toNat - a.toNat = len at *
      have e : (tot + (z - a).toUInt64).toNat = o + len := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, ho, el]; exact Nat.mod_eq_of_lt (by omega)
      have hm2 := dictTotal_mono _ _ _ T (by rw [e]; omega) h
      rw [e] at hm2
      have eo : o.toUSize + (z.toUSize - a.toUSize) = (o + len).toUSize := by
        rw [← ofN_add (by omega)]; congr 1; apply USize.toNat_inj.1; rw [tl, toUSize_toNat (by omega)]
      rw [eo]
      obtain ⟨i1, i2, i3⟩ := ih (r + 1) K' (o + len) (k + 1) _ _ (copyBytes vals a.toUSize data o.toUSize (z.toUSize - a.toUSize)) (by omega) hK2 e (by omega)
        (hO.step (by omega) hn (by omega)) (by rw [size_copyBytes (by rw [tl, toUSize_toNat (by omega)]; omega), hds]) h
      refine ⟨i1, i2, fun P hP hE hp => i3 P hP hE ?_⟩
      obtain ⟨hv, he⟩ := hE
      obtain ⟨_, e2, e3⟩ := he ix.toNat hix
      unfold offAt at e2 e3
      rw [ha, hz'] at e3; rw [hz'] at e2
      have ua : a.toUSize = a.toNat.toUSize := by apply USize.toNat_inj.1; rw [ta, toUSize_toNat (by omega)]
      have ul : z.toUSize - a.toUSize = len.toUSize := by apply USize.toNat_inj.1; rw [tl, toUSize_toNat (by omega)]
      rw [ua, ← ua, ul, ua, extract_copyBytes (by omega) hv (by omega) (by omega), show a.toNat + len = z.toNat by omega]
      exact hP.append hp e3
    · rw [ite_eq_right c]
      have c' : all = false ∧ bitAt pv r = false := by simpa using c
      have hK2 : K = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        rw [cs] at hK; simp only [c', Bool.false_eq_true, ↓reduceIte] at hK ⊢; omega
      have hm := dictTotal_mono _ k tot T (by rw [ho]; exact hw) h
      exact ih (r + 1) K o k tot _ _ (by omega) hK2 ho hw (hO.step (len := 0) (by omega) hn (by omega)) hds h

theorem toUSize_of64 (s : Nat) : s.toUInt64.toUSize = s.toUSize := by
  apply USize.toNat_inj.1
  have hd : 2 ^ System.Platform.numBits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by rcases System.Platform.numBits_eq with h | h <;> omega)
  rw [UInt64.toNat_toUSize]
  show s % 2 ^ 64 % 2 ^ System.Platform.numBits = s % 2 ^ System.Platform.numBits
  rw [Nat.mod_mod_of_dvd _ hd]

/-- PLAIN desde a primeira linha. -/
theorem plainStrs_page {b pv : ByteArray} {all : Bool} {stop : UInt64} {n T D K s : Nat} (hn : n * 8 < USize.size) (hn2 : n < 2 ^ 31) (hT : T < 2 ^ 31) (hD : T ≤ D)
    (hpv : all = true ∨ pv.size < USize.size) (hK : K = (if all then n else cnt (bitAt pv) 0 n))
    (h : plainStrTotal b stop s.toUInt64 0 K = .ok T) :
    let R := plainStrs b pv all s.toUSize 0 n.toUSize 0 (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate D 0) false n
    OffsTo R.1 n n T ∧ R.2.1.size = D := by
  have hKn : K ≤ n := by rw [hK]; split; exact Nat.le_refl _; exact cnt_le ..
  have := plainStrs_offs hn hT hD hpv n 0 K 0 s.toUInt64 0 _ (ByteArray.replicate D 0) false (by omega) hK rfl (by omega) (offsTo_zeros n)
    (Buf.size_replicate ..) h
  rw [toUSize_of64] at this; exact this

theorem textRows_spec {offs data : ByteArray} {tot : UInt32} {n : Nat} (hn : n * 8 < USize.size) (hD : data.size < USize.size) :
    ∀ f i, i + f = n → textRows offs data tot (i + 1).toUSize (rd32 offs (4 * i)) f = true →
      (∀ j, i ≤ j → j < n → offAt offs j ≤ offAt offs (j + 1)) ∧ offAt offs n = tot.toNat ∧
      ∀ j, i ≤ j → j ≤ n → offAt offs j < tot.toNat → (gb data (offAt offs j) &&& 0xC0 == 0x80) = false := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro i hi h
    have hi : i = n := by omega
    subst hi
    unfold textRows at h
    have e : offAt offs i = tot.toNat := by unfold offAt; rw [beq_iff_eq.1 h]
    exact ⟨fun j _ _ => by omega, e, fun j h1 h2 h3 => by rw [show j = i by omega] at h3; omega⟩
  | succ f ih =>
    intro i hi h
    unfold textRows at h
    rw [rdu32_off (by omega)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e : (i + 1).toUSize + 1 = (i + 1 + 1).toUSize := by
      apply USize.toNat_inj.1
      rw [USize.toNat_add, toUSize_toNat (by omega), toUSize_toNat (by omega), lit_toNat 1 (by omega)]
      exact Nat.mod_eq_of_lt (show i + 1 + 1 < USize.size by omega)
    rw [e] at h3
    obtain ⟨m, l, g⟩ := ih (i + 1) (by omega) h3
    refine ⟨fun j a b => ?_, l, fun j a b c => ?_⟩
    · by_cases q : j = i
      · subst q; exact UInt32.le_iff_toNat_le.1 h2
      · exact m j (by omega) b
    · by_cases q : j = i
      · subst q
        rcases h1 with h1 | h1
        · unfold offAt at c; rw [h1] at c; omega
        · rw [gbu_eq _ hD] at h1
          have : (rd32 offs (4 * j)).toUSize.toNat = offAt offs j := by
            unfold offAt; rw [UInt32.toNat_toUSize]
          rw [this] at h1
          simpa using h1
      · exact g j (by omega) b c

/-! ## Cortar um texto válido -/

/-- O byte não é continuação de um caractere. -/
abbrev Head (x : UInt8) : Prop := (x &&& 0xC0 == 0x80) = false

theorem head_first : ∀ n < 248, Head n.toUInt8 → n.toUInt8.IsUTF8FirstByte := by
  unfold UInt8.IsUTF8FirstByte Head
  decide +kernel

theorem encodeChar_lt (c : Char) : ∀ x ∈ String.utf8EncodeChar c, x.toNat < 248 := by
  have k : ∀ n < 248, (UInt8.ofNat n).toNat < 248 := fun n h => by rw [UInt8.toNat_ofNat']; omega
  intro x hx
  unfold String.utf8EncodeChar at hx
  dsimp only at hx
  split at hx
  · simp only [List.mem_singleton] at hx; subst hx; exact k _ (by omega)
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact k _ (by omega)
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact k _ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact k _ (by omega)

theorem utf8_lt {b : ByteArray} (h : b.IsValidUTF8) {i : Nat} (hi : i < b.size) : b[i].toNat < 248 := by
  obtain ⟨m, rfl⟩ := h
  have : (m.utf8Encode)[i] ∈ m.flatMap String.utf8EncodeChar := by
    simp only [ByteArray.getElem_eq_getElem_data]
    exact Array.getElem_mem_toList _
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.1 this
  exact encodeChar_lt c _ hc

theorem utf8_pos {b : ByteArray} (h : b.IsValidUTF8) {k : Nat} (hk : k = b.size ∨ k < b.size ∧ Head (gb b k)) :
    (⟨k⟩ : String.Pos.Raw).IsValid (String.ofByteArray b h) := by
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
  rcases hk with rfl | ⟨h1, h2⟩
  · exact .inl rfl
  · refine .inr ⟨by simpa [String.Pos.Raw.lt_iff] using h1, ?_⟩
    show (b[k]).IsUTF8FirstByte
    rw [gb_lt h1] at h2
    have := head_first b[k].toNat (utf8_lt h h1)
    rw [show b[k].toNat.toUInt8 = b[k] by simp] at this
    exact this h2

/-- Uma fatia de um texto válido, com os dois cortes entre caracteres, é um texto válido. -/
theorem utf8_cut {b : ByteArray} (h : b.IsValidUTF8) {i j : Nat} (hij : i ≤ j) (hj : j ≤ b.size) (h1 : i = b.size ∨ i < b.size ∧ Head (gb b i))
    (h2 : j = b.size ∨ j < b.size ∧ Head (gb b j)) : (b.extract i j).IsValidUTF8 :=
  (String.Pos.Raw.isValidUTF8_extract_iff (s := String.ofByteArray b h) ⟨i⟩ ⟨j⟩ (by simpa [String.Pos.Raw.le_iff] using hij)
    (by simpa [String.Pos.Raw.le_iff] using hj)).2 (.inr ⟨utf8_pos h h1, utf8_pos h h2⟩)

/-! ## O que se sabe dos valores de um dicionário -/

/-- Os offsets de um dicionário de `n` textos crescem a partir de zero. -/
def DictOffs (offs : ByteArray) (n : Nat) : Prop := n < 2 ^ 31 ∧ n * 8 < USize.size ∧ ∃ E, OffsTo offs n n E

/-- O que já se conferiu dos `n` valores de um dicionário de textos, com a prova. -/
inductive DictFacts (offs vals : ByteArray) (n : Nat) where
  | unknown
  | utf8 (hd : DictOffs offs n) (h : Entries ByteArray.IsValidUTF8 offs vals n)
  | ascii (hd : DictOffs offs n) (h : Entries Utf8.Ascii offs vals n)

/-- Bytes que já se sabe serem UTF-8 válido: são só ASCII? -/
def _root_.Tabulean.TextFacts.ofValid (d : ByteArray) (hv : d.IsValidUTF8) : TextFacts d :=
  if h : d.size < 2 ^ 32 then if ha : Utf8.asciiT d h 1 = true then .ascii (Utf8.asciiT_spec ha) else .utf8 hv else .utf8 hv

/-- Confere os offsets de um dicionário (os bytes já foram conferidos): cada valor é um trecho entre dois caracteres. -/
def DictFacts.of (offs vals : ByteArray) (n : Nat) (hv : vals.IsValidUTF8) : DictFacts offs vals n :=
  let tot := rd32 offs (4 * n)
  if h : (n < 2 ^ 31 ∧ offs.size = 4 * (n + 1) ∧ n * 8 < USize.size ∧ vals.size < USize.size ∧ rd32 offs 0 = 0) ∧ textRows offs vals tot 1 0 n = true ∧
      tot.toNat ≤ vals.size ∧ (gb vals tot.toNat &&& 0xC0 == 0x80) = false then
    have key := textRows_spec h.1.2.2.1 h.1.2.2.2.1 n 0 (by omega) (by rw [Nat.mul_zero, h.1.2.2.2.2]; exact h.2.1)
    have up : ∀ i j, i ≤ j → j ≤ n → offAt offs i ≤ offAt offs j := fun i j hij => by
      induction hij with
      | refl => intro _; exact Nat.le_refl _
      | step _ ih => intro hj; exact Nat.le_trans (ih (by omega)) (key.1 _ (Nat.zero_le _) hj)
    have mono : ∀ j ≤ n, offAt offs j ≤ tot.toNat := fun j hj => key.2.1 ▸ up j n hj (Nat.le_refl _)
    have hd : DictOffs offs n := ⟨h.1.1, h.1.2.2.1, _, h.1.2.1, by unfold offAt; rw [Nat.mul_zero, h.1.2.2.2.2]; rfl, up, rfl⟩
    match TextFacts.ofValid vals hv with
    | .ascii ha => .ascii hd ⟨h.1.2.2.2.1, fun j hj => ⟨key.1 j (Nat.zero_le _) hj, Nat.le_trans (mono _ hj) h.2.2.1, ha.extract _ _⟩⟩
    | _ => .utf8 hd ⟨h.1.2.2.2.1, fun j hj => ⟨key.1 j (Nat.zero_le _) hj, Nat.le_trans (mono _ hj) h.2.2.1, by
        have e : ∀ i ≤ n, offAt offs i = vals.size ∨ offAt offs i < vals.size ∧ Head (gb vals (offAt offs i)) := fun i hi => by
          have := mono i hi
          have hh : Head (gb vals (offAt offs i)) := by
            by_cases c : offAt offs i < tot.toNat
            · exact key.2.2 i (Nat.zero_le _) hi c
            · rw [show offAt offs i = tot.toNat by omega]; exact h.2.2.2
          by_cases c : offAt offs i = vals.size
          · exact .inl c
          · exact .inr ⟨by have := h.2.2.1; omega, hh⟩
        exact utf8_cut hv (key.1 j (Nat.zero_le _) hj) (Nat.le_trans (mono _ hj) h.2.2.1) (e _ (by omega)) (e _ hj)⟩⟩
  else .unknown

end Tabulean.Parquet
