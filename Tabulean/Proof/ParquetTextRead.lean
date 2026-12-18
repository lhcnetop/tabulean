import Tabulean.Proof.ParquetTextWF
import Tabulean.Proof.ParquetConcat

/-! # Textos lidos de um arquivo

`readBytes_wf`: se a leitura de um arquivo qualquer dá certo, as colunas de texto são bem formadas (`TextWF`). O leitor valida o
UTF-8 do buffer de cada página e confere que nenhum valor começa no meio de um caractere; aqui se prova que isso basta para cada linha. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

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

theorem checkStrRange_ok {b : ByteArray} {s e : Nat} {u : Unit} (h : checkStrRange b s e = .ok u) :
    s ≤ e ∧ e ≤ b.size ∧ b.size < 2 ^ 62 ∧ b.size < USize.size := by
  unfold checkStrRange at h; split at h
  · assumption
  · cases h

theorem checkUtf8_ok {b : ByteArray} {bad : Bool} {u : Unit} (h : checkUtf8 b bad = .ok u) : bad = false ∧ b.IsValidUTF8 := by
  unfold checkUtf8 at h
  split at h
  · cases h
  · rename_i c
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at c
    exact ⟨c.1, ByteArray.validateUTF8_eq_true_iff.1 c.2⟩

/-! ## PLAIN -/

/-- Cada valor não vazio já escrito, antes da posição `o`, começa num caractere. -/
def Heads (offs data : ByteArray) (r o : Nat) : Prop := ∀ i ≤ r, offAt offs i < o → Head (gb data (offAt offs i))

theorem toUSize_self64 (x : UInt64) : x.toUSize = x.toNat.toUSize := by
  apply USize.toNat_inj.1; rw [UInt64.toNat_toUSize]; rfl

/-- `plainStrs_offs`, com o começo de cada valor. -/
theorem plainStrs_heads {b pv : ByteArray} {all : Bool} {stop n T D : Nat} (hn : n * 8 < USize.size) (hT : T < 2 ^ 31) (hD : T ≤ D) (hD8 : D + 8 < USize.size)
    (hpv : all = true ∨ pv.size < USize.size) (hb : b.size < USize.size) (hb62 : b.size < 2 ^ 62) (hst : stop ≤ b.size) :
    ∀ (f r K o : Nat) (p tot : UInt64) (offs data : ByteArray) (bad : Bool), r + f = n →
      K = (if all then f else cnt (bitAt pv) r f) → tot.toNat = o → o + K * 2 ^ 32 < 2 ^ 64 → OffsTo offs n r o → data.size = D → p.toNat ≤ stop →
      (bad = false → Heads offs data r o) → plainStrTotal b stop.toUInt64 p tot K = .ok T →
      let R := plainStrs b pv all p.toUSize r.toUSize n.toUSize o.toUSize offs data bad f
      R.2.2 = false → Heads R.1 R.2.1 n T := by
  have hU := usize_big
  have ts : stop.toUInt64.toNat = stop := by simp; omega
  intro f
  induction f with
  | zero =>
    intro r K o p tot offs data bad hr hK ho _ hO hd _ hH h
    have : K = 0 := by rw [hK]; split <;> rfl
    subst this; cases h
    obtain rfl : r = n := by omega
    subst ho; exact hH
  | succ f ih =>
    intro r K o p tot offs data bad hr hK ho hw hO hd hp hH h
    dsimp only
    unfold plainStrs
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
      unfold plainStrTotal at h
      dsimp only at h ⊢
      split at h
      · cases h
      rename_i hgt
      have hl := UInt32.toNat_lt (rdu32 b p.toUSize)
      generalize rdu32 b p.toUSize = len at *
      have hgt' : p.toNat + 4 + len.toNat ≤ stop := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, ts, UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64, show (4 : UInt64).toNat = 4 from rfl] at hgt
        omega
      have hl2 : len.toUInt64.toUSize = len.toUSize := by simp
      have tl : len.toUSize = len.toNat.toUSize := by apply USize.toNat_inj.1; rw [toUSize_toNat (by omega)]; simp
      have e : (tot + len.toUInt64).toNat = o + len.toNat := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, ho]; exact Nat.mod_eq_of_lt (by omega)
      have hm2 := total_mono _ _ _ T (by rw [e]; omega) h
      rw [e] at hm2
      have eo : o.toUSize + len.toUSize = (o + len.toNat).toUSize := by rw [tl, ofN_add (by omega)]
      have ep : p.toUSize + 4 + len.toUSize = (p + 4 + len.toUInt64).toUSize := by
        rw [UInt64.toUSize_add, UInt64.toUSize_add, hl2]; congr 2
      have ea : p.toUSize + 4 = (p.toNat + 4).toUSize := by
        rw [toUSize_self64, show (4 : USize) = (4 : Nat).toUSize from rfl, ofN_add (by omega)]
      have t4 : (p.toNat + 4).toUSize.toNat = p.toNat + 4 := toUSize_toNat (by omega)
      have hlen0 : decide (len.toUSize > 0) = decide (0 < len.toNat) := by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, gt_iff_lt, USize.lt_iff_toNat_lt]; simp
      rw [eo, ep]
      refine ih (r + 1) K' (o + len.toNat) _ _ _ _ _ (by omega) hK2 e (by omega) (hO.step (by omega) hn (by omega)) ?_ ?_ ?_ h
      · rw [ea, tl, size_copyB (by omega) (by omega), hd]
      · rw [UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64, show (4 : UInt64).toNat = 4 from rfl]; omega
      · intro hbad
        rw [hlen0, ea, gbu_eq _ hb, t4] at hbad
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq] at hbad
        obtain ⟨hb1, hb2⟩ := hbad
        have g := offAt_wr (b := offs) (i := r + 1) (v := o + len.toNat) hO.size (by omega) hn (by omega)
        intro i hi hlt
        rw [g] at hlt ⊢
        by_cases ci : i = r + 1
        · rw [ite_eq_left ci] at hlt; omega
        · rw [ite_eq_right ci] at hlt ⊢
          rw [ea, tl, gb_copyBytes (by omega) hb (by omega) (by omega) hlt]
          have hm := hO.mono i r (by omega) (Nat.le_refl _)
          rw [hO.last] at hm
          by_cases co : offAt offs i < o
          · rw [ite_eq_left co]; exact hH hb1 i (by omega) co
          · rw [ite_eq_right co, show p.toNat + 4 + (offAt offs i - o) = p.toNat + 4 by omega]; exact hb2 (by omega)
    · rw [ite_eq_right c]
      have c' : all = false ∧ bitAt pv r = false := by simpa using c
      have hK2 : K = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        rw [cs] at hK; simp only [c', Bool.false_eq_true, ↓reduceIte] at hK ⊢; omega
      have hm := total_mono _ p tot T (by rw [ho]; exact hw) h
      refine ih (r + 1) K o p tot _ _ _ (by omega) hK2 ho hw (hO.step (len := 0) (by omega) hn (by omega)) hd hp (fun hb1 i hi hlt => ?_) h
      have g := offAt_wr (b := offs) (i := r + 1) (v := o) hO.size (by omega) hn (by omega)
      rw [g] at hlt ⊢
      by_cases ci : i = r + 1
      · rw [ite_eq_left ci] at hlt; omega
      · rw [ite_eq_right ci] at hlt ⊢; exact hH hb1 i (by omega) hlt

/-- Todas as linhas têm UTF-8 válido. -/
def Utf8Rows (offs data : ByteArray) (n : Nat) : Prop := ∀ i < n, (slice offs data i).IsValidUTF8

theorem plainStrs_utf8 {b pv : ByteArray} {all : Bool} {n T D K s stop : Nat} (hn : n * 8 < USize.size) (hn2 : n < 2 ^ 31) (hT : T < 2 ^ 31) (hD : T ≤ D) (hD8 : D ≤ T + 8)
    (hpv : all = true ∨ pv.size < USize.size) (hr : s ≤ stop ∧ stop ≤ b.size ∧ b.size < 2 ^ 62 ∧ b.size < USize.size) (hK : K = (if all then n else cnt (bitAt pv) 0 n))
    (h : plainStrTotal b stop.toUInt64 s.toUInt64 0 K = .ok T) :
    let R := plainStrs b pv all s.toUSize 0 n.toUSize 0 (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate D 0) false n
    R.2.2 = false → Heads R.1 R.2.1 n T := by
  have hU := usize_big
  have hKn : K ≤ n := by rw [hK]; split; exact Nat.le_refl _; exact cnt_le ..
  have := plainStrs_heads hn hT hD (by omega) hpv hr.2.2.2 hr.2.2.1 hr.2.1 n 0 K 0 s.toUInt64 0 _ (ByteArray.replicate D 0) false (by omega) hK rfl (by omega) (offsTo_zeros n)
    (Buf.size_replicate ..) (by simp; omega) (fun _ i _ h => by omega) h
  rw [toUSize_of64] at this; exact this

theorem rows_of_heads {offs data : ByteArray} {n T : Nat} (hO : OffsTo offs n n T) (hz : T ≤ data.size) (hu : data.IsValidUTF8) (hH : Heads offs data n T)
    (hT : T = data.size ∨ T < data.size ∧ Head (gb data T)) : Utf8Rows offs data n := by
  have cut : ∀ i ≤ n, offAt offs i = data.size ∨ offAt offs i < data.size ∧ Head (gb data (offAt offs i)) := by
    intro i hi
    have hm := hO.mono i n hi (Nat.le_refl _)
    rw [hO.last] at hm
    by_cases c : offAt offs i < T
    · exact .inr ⟨by omega, hH i hi c⟩
    · rw [show offAt offs i = T by omega]; exact hT
  intro i hi
  have hm := hO.mono (i + 1) n (by omega) (Nat.le_refl _)
  rw [hO.last] at hm
  exact utf8_cut hu (hO.mono i (i + 1) (by omega) (by omega)) (by omega) (cut i (by omega)) (cut (i + 1) (by omega))

/-! ## Dicionário -/

/-- Os textos do dicionário estão dentro dos dados e têm UTF-8 válido. -/
def DictU (d : Dict) : Prop := offAt d.offs d.n ≤ d.vals.size ∧ d.vals.size < USize.size ∧ Utf8Rows d.offs d.vals d.n

theorem decodeDict_utf8 {bs : ByteArray} {codec : Nat} {dp : DictPage} {d : Dict} (h : decodeDict .utf8 bs codec dp = .ok d) : DictU d := by
  have hU := usize_big
  unfold decodeDict at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i v _
  obtain ⟨b, s, e⟩ := v
  simp only [beq_self_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hr
  split at h
  · cases h
  rename_i T hT
  split at h
  · cases h
  rename_i hc2
  split at h
  · cases h
  rename_i hc3
  cases h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  have ht := checkStrTotal_ok hc2
  obtain ⟨u1, u2⟩ := checkUtf8_ok hc3
  obtain ⟨o1, o2⟩ := plainStrs_page c2 c1 ht (Nat.le_add_right _ 8) (.inl rfl) rfl hT
  have hH := plainStrs_utf8 c2 c1 ht (Nat.le_add_right _ 8) (Nat.le_refl _) (.inl rfl) (checkStrRange_ok hr) rfl hT u1
  have gw := fun j => gb_wr64 _ T j 0 (by rw [o2]; exact Nat.le_refl _) (by rw [o2]; omega)
  refine ⟨by dsimp only; rw [o1.last, size_wr64, o2]; omega, by dsimp only; rw [size_wr64, o2]; omega, ?_⟩
  refine rows_of_heads o1 (by rw [size_wr64, o2]; omega) u2 (fun i hi hlt => ?_) (.inr ⟨by rw [size_wr64, o2]; omega, ?_⟩)
  · rw [gw, ite_eq_right (by omega)]; exact hH i hi hlt
  · rw [gw, ite_eq_left (by omega)]; simp [Head]

theorem slice_empty {offs data : ByteArray} {i : Nat} (h : offAt offs (i + 1) ≤ offAt offs i) : (slice offs data i).IsValidUTF8 := by
  have : slice offs data i = .empty := by apply ByteArray.size_eq_zero_iff.1; unfold slice; simp; omega
  rw [this]; exact ByteArray.isValidUTF8_empty

theorem dictStrs_utf8 {d vals idx pv : ByteArray} {all : Bool} {dn n T : Nat} {E : Nat} (hn : n * 8 < USize.size) (hT : T < 2 ^ 31)
    (hdn : dn * 8 < USize.size) (hdn2 : dn < 2 ^ 31) (hd : OffsTo d dn dn E) (hE : E ≤ vals.size) (hvs : vals.size < USize.size) (hu : Utf8Rows d vals dn)
    (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (f r K o : Nat) (k : USize) (tot : UInt64) (offs data : ByteArray), r + f = n →
      K = (if all then f else cnt (bitAt pv) r f) → tot.toNat = o → o + K * 2 ^ 32 < 2 ^ 64 → OffsTo offs n r o → data.size = T → Utf8Rows offs data r →
      dictStrTotal d dn.toUInt64 idx k tot K = .ok T →
      let R := dictStrs d vals idx pv all r.toUSize k n.toUSize o.toUSize offs data f
      Utf8Rows R.1 R.2 n := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro r K o k tot offs data hr hK ho _ hO hd hR h
    obtain rfl : r = n := by omega
    exact hR
  | succ f ih =>
    intro r K o k tot offs data hr hK ho hw hO hds hR h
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
    have hlast := hO.last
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
      have hmE := hd.mono (ix.toNat + 1) dn (by omega) (Nat.le_refl _)
      rw [hd.last] at hmE
      have hv := hu ix.toNat hix
      have da : offAt d ix.toNat = (rd32 d (4 * ix.toNat)).toNat := rfl
      have dz : offAt d (ix.toNat + 1) = (rd32 d (4 * (ix.toNat + 1))).toNat := rfl
      generalize rd32 d (4 * ix.toNat) = a at *
      generalize rd32 d (4 * (ix.toNat + 1)) = z at *
      rw [da, dz] at hm
      rw [dz] at hmE
      have hz := UInt32.toNat_lt z
      have el : (z - a).toNat = z.toNat - a.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 hm)
      have ta : a.toUSize = a.toNat.toUSize := by apply USize.toNat_inj.1; rw [toUSize_toNat (by omega)]; simp
      have tl : z.toUSize - a.toUSize = (z.toNat - a.toNat).toUSize := by
        apply USize.toNat_inj.1
        have tz : z.toUSize.toNat = z.toNat := by simp
        have ta : a.toUSize.toNat = a.toNat := by simp
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), tz, ta, toUSize_toNat (by omega)]
      generalize hlen : z.toNat - a.toNat = len at *
      have e : (tot + (z - a).toUInt64).toNat = o + len := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, ho, el]; exact Nat.mod_eq_of_lt (by omega)
      have hm2 := dictTotal_mono _ _ _ T (by rw [e]; omega) h
      rw [e] at hm2
      rw [tl, ta, ofN_add (by omega)]
      have sz := size_copyB (src := vals) (D := data) (a := a.toNat) (o := o) (len := len) (by omega) (by omega)
      have gc := fun i hi => gb_copyBytes (src := vals) (D := data) (a := a.toNat) (o := o) (len := len) (i := i) (by omega) hvs (by omega) (by omega) hi
      have g := offAt_wr (b := offs) (i := r + 1) (v := o + len) hO.size (by omega) hn (by omega)
      refine ih (r + 1) K' (o + len) _ _ _ _ (by omega) hK2 e (by omega) (hO.step (by omega) hn (by omega)) (by rw [sz, hds]) (fun i hi => ?_) h
      by_cases ci : i = r
      · subst ci
        have g0 := g i
        have g1 := g (i + 1)
        rw [ite_eq_right (by omega), hlast] at g0
        rw [ite_eq_left rfl] at g1
        rw [slice_ext (o' := d) (d' := vals) (j := ix.toNat)]
        · exact hv
        all_goals try simp only [g0, g1]
        · omega
        · rw [sz]; omega
        · rw [da, dz]; omega
        · rw [dz]; omega
        · rw [da, dz]; omega
        · intro j hj
          rw [gc _ (by omega), ite_eq_right (by omega), da]; congr 1; omega
      · have h1 := hO.mono i (i + 1) (by omega) (by omega)
        have h2 := hO.mono (i + 1) r (by omega) (Nat.le_refl _)
        rw [hlast] at h2
        have g0 := g i
        have g1 := g (i + 1)
        rw [ite_eq_right (by omega)] at g0 g1
        rw [slice_ext (o' := offs) (d' := data) (j := i)]
        · exact hR i (by omega)
        all_goals try simp only [g0, g1]
        · exact h1
        · rw [sz]; omega
        · exact h1
        · omega
        · intro j hj
          rw [gc _ (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right c]
      have c' : all = false ∧ bitAt pv r = false := by simpa using c
      have hK2 : K = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        rw [cs] at hK; simp only [c', Bool.false_eq_true, ↓reduceIte] at hK ⊢; omega
      have hm := dictTotal_mono _ k tot T (by rw [ho]; exact hw) h
      have g := offAt_wr (b := offs) (i := r + 1) (v := o) hO.size (by omega) hn (by omega)
      refine ih (r + 1) K o k tot _ _ (by omega) hK2 ho hw (hO.step (len := 0) (by omega) hn (by omega)) hds (fun i hi => ?_) h
      by_cases ci : i = r
      · subst ci
        exact slice_empty (by rw [g i, g (i + 1), ite_eq_left rfl, ite_eq_right (by omega), hlast]; exact Nat.le_refl _)
      · have : slice (wru32 offs ((r + 1).toUSize <<< 2) o.toUSize.toUInt32) data i = slice offs data i := by
          unfold slice; rw [g i, g (i + 1), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [this]; exact hR i (by omega)

/-! ## O fragmento de uma página -/

/-- As linhas do fragmento têm UTF-8 válido. -/
def FragU (f : Frag) : Prop := Utf8Rows f.offs f.vals f.nv

theorem decodeStrPage_utf8 {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (hd : ∀ d, dict = some d → StrDict d ∧ DictU d)
    (h : decodeStrPage opt dict pg pb = .ok f) : FragU f := by
  have hU := usize_big
  rw [decodeStrPage_eq] at h
  cases hc : checkStrCount pg.nv with
  | error e => rw [hc] at h; cases h
  | ok u =>
  cases hl : pageLevels opt pb pg.nv with
  | error e => rw [hc, hl] at h; cases h
  | ok l =>
  rw [hc, hl] at h
  replace h : strTail dict pg pb l.1 l.2 = .ok f := h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  obtain ⟨pv, pres⟩ := l
  unfold strTail at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨l1, l2⟩ := pageLevels_le hl
  have l3 := levels_cnt hl
  have hpv : (pg.nv - pres == 0) = true ∨ (if (pg.nv - pres == 0) = true then ByteArray.empty else pv).size < USize.size := by
    by_cases c : (pg.nv - pres == 0) = true
    · exact .inl c
    · rw [ite_eq_right c]; right; omega
  have hK : pres = if (pg.nv - pres == 0) = true then pg.nv else cnt (bitAt (if (pg.nv - pres == 0) = true then ByteArray.empty else pv)) 0 pg.nv := by
    by_cases c : pg.nv - pres = 0
    · simp only [c, beq_self_eq_true, ↓reduceIte] at l3 ⊢; exact l3
    · have c' : (pg.nv - pres == 0) = false := by simpa using c
      simp only [c, c', Bool.false_eq_true, ↓reduceIte] at l3 ⊢; exact l3
  have dictCase : ∀ {d : Dict} {idx : ByteArray} {T : Nat}, StrDict d ∧ DictU d → T < 2 ^ 31 → dictStrTotal d.offs d.n.toUInt64 idx 0 0 pres = .ok T →
      let R := dictStrs d.offs d.vals idx (if (pg.nv - pres == 0) = true then ByteArray.empty else pv) (pg.nv - pres == 0) 0 0 pg.nv.toUSize 0
        (ByteArray.replicate (4 * (pg.nv + 1)) 0) (ByteArray.replicate T 0) pg.nv
      Utf8Rows R.1 R.2 pg.nv := by
    intro d idx T hdd ht hT
    obtain ⟨⟨d1, d2, E, d3⟩, u1, u2, u3⟩ := hdd
    rw [d3.last] at u1
    exact dictStrs_utf8 (vals := d.vals) c2 ht d2 d1 d3 u1 u2 u3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) (fun i hi => absurd hi (Nat.not_lt_zero _)) hT
  split at h
  · split at h
    · cases h
    rename_i hr
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨u1, u2⟩ := checkUtf8_ok hc3
    obtain ⟨o1, o2⟩ := plainStrs_page c2 c1 ht (Nat.le_refl _) hpv hK hT
    exact rows_of_heads o1 (Nat.le_of_eq o2.symm) u2 (plainStrs_utf8 c2 c1 ht (Nat.le_refl _) (Nat.le_add_right _ 8) hpv (checkStrRange_ok hr) hK hT u1) (.inl o2.symm)
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    exact dictCase (hd d rfl) (checkStrTotal_ok hc2) hT
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    exact dictCase (hd d rfl) (checkStrTotal_ok hc2) hT
  · split at h
    · cases h
    rename_i t _
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, hH, hu⟩ := checkTextRows_ok c2 ht hc3
    exact rows_of_heads o1 (Nat.le_refl _) (checkUtf8_ok hu).2 hH (.inl rfl)
  · split at h
    · cases h
    rename_i t _
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    rename_i hc3
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, hH, hu⟩ := checkTextRows_ok c2 ht hc3
    exact rows_of_heads o1 (Nat.le_refl _) (checkUtf8_ok hu).2 hH (.inl rfl)
  · cases h

theorem fragPages_utf8 {opt : Bool} {d : Except String (Option Dict)} {buf : Page → Except String PageBuf} (hd : ∀ x, d = .ok (some x) → StrDict x ∧ DictU x) :
    ∀ (ps : List Page) (fs : List Frag), fragPages opt d buf ps = .ok fs → ∀ f ∈ fs, FragU f := by
  intro ps
  induction ps with
  | nil => intro fs h; cases h; simp
  | cons p ps ih =>
    intro fs h
    unfold fragPages at h
    cases d with
    | error e => cases h
    | ok d =>
    cases hb : buf p with
    | error e => simp only [hb] at h; cases h
    | ok pb =>
    cases hf : decodeStrPage opt d p pb with
    | error e => simp only [hb, bind, Except.bind, hf] at h; cases h
    | ok f =>
    cases hg : fragPages opt (.ok d) buf ps with
    | error e => simp only [hb, bind, Except.bind, hf, hg] at h; cases h
    | ok gs =>
    simp only [hb, bind, Except.bind, hf, hg, pure, Except.pure] at h
    cases h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact decodeStrPage_utf8 (fun x hx => hd x (by rw [hx])) hf
    · exact ih gs hg x hx

theorem dictOf_utf8 {bs : ByteArray} {ch : Chunk} : ∀ x, dictOf .utf8 bs ch = .ok (some x) → StrDict x ∧ DictU x := by
  intro x h
  refine ⟨dictOf_ok x h, ?_⟩
  unfold dictOf at h
  split at h
  · cases h
  · cases hd : decodeDict .utf8 bs ch.codec _ with
    | error e => rw [hd] at h; cases h
    | ok d => rw [hd] at h; cases h; exact decodeDict_utf8 hd

theorem groupFrags_utf8 {bs : ByteArray} {nm : String} {opt : Bool} {rg : RG} {fs : List Frag} (h : groupFrags bs nm opt rg = .ok fs) : ∀ f ∈ fs, FragU f := by
  unfold groupFrags at h
  cases hc : chunkOf bs nm rg with
  | error e => rw [hc] at h; cases h
  | ok ch => rw [hc] at h; exact fragPages_utf8 dictOf_utf8 _ fs h

/-! ## A coluna montada -/

theorem asmStep_utf8 {n tot : Nat} {an : Bool} {s : AsmSt} {L : List (Option String)} {f : Frag} (hn : n * 8 < USize.size) (ht : tot < 2 ^ 31)
    (h : Asm n tot an s L) (hf : FragOK f) (hu : FragU f) (hr : s.2.1 + f.nv ≤ n) (hb : s.2.2.2.2 + flen f ≤ tot)
    (hs : Utf8Rows s.2.2.2.1 s.2.2.1 s.2.1) : Utf8Rows (asmStep an s f).2.2.2.1 (asmStep an s f).2.2.1 (asmStep an s f).2.1 := by
  have hU := usize_big
  obtain ⟨valid, row, data, offs, base⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 hr hb hs
  have fl : flen f = f.vals.size := hf.offs.last
  have fz := hf.offs.zero
  have fm := hf.offs.mono
  have fe : offAt f.offs f.nv = flen f := rfl
  obtain ⟨o1, o2⟩ := shiftOffs_spec (src := f.offs) (d := row) (B := base) (m := f.nv + 1) hn (by omega)
    (fun j hj => by have := fm j f.nv (by omega) (Nat.le_refl _); omega) (f.nv + 1) 1 offs (by omega) (by omega) h4
  change ∀ i, offAt (shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1)) i = _ at o2
  obtain ⟨d1, d2⟩ := copySlice_any f.vals data 0 base (flen f) false (by omega)
  unfold asmStep
  dsimp only
  generalize shiftOffs f.offs offs row.toUSize base.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1) = O at *
  generalize f.vals.copySlice 0 data base (flen f) false = D at *
  have oOld : ∀ i ≤ row, offAt O i = offAt offs i := fun i hi => by rw [o2, ite_eq_right (by omega)]
  have oNew : ∀ i ≤ f.nv, offAt O (row + i) = offAt f.offs i + base := by
    intro i hi
    by_cases c : i = 0
    · subst c; rw [Nat.add_zero, oOld _ (Nat.le_refl _), h5, fz]; omega
    · rw [o2, ite_eq_left (by omega)]; congr 2; omega
  intro i hi
  by_cases c : i < row
  · have m := h6 i c
    have g0 := oOld i (by omega)
    have g1 := oOld (i + 1) (by omega)
    rw [slice_ext (o' := offs) (d' := data) (j := i)]
    · exact hs i c
    all_goals try simp only [g0, g1]
    · omega
    · omega
    · omega
    · omega
    · intro k hk; rw [d2, ite_eq_right (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, i = row + k := ⟨i - row, by omega⟩
    have a := fm k (k + 1) (by omega) (by omega)
    have b := fm (k + 1) f.nv (by omega) (Nat.le_refl _)
    have g0 := oNew k (by omega)
    have g1 : offAt O (row + k + 1) = _ := oNew (k + 1) (by omega)
    rw [slice_ext (o' := f.offs) (d' := f.vals) (j := k)]
    · exact hu k (by omega)
    all_goals try simp only [g0, g1]
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro x hx; rw [d2, ite_eq_left (by omega)]; congr 1; omega

theorem asmFold_utf8 {n tot : Nat} {an : Bool} (hn : n * 8 < USize.size) (ht : tot < 2 ^ 31) : ∀ (fs : List Frag) (s : AsmSt) (L : List (Option String)),
    Asm n tot an s L → (∀ f ∈ fs, FragOK f) → (∀ f ∈ fs, FragU f) → s.2.1 + nvs fs ≤ n → s.2.2.2.2 + flens fs ≤ tot → (an = false → ∀ f ∈ fs, f.nulls = 0) →
    Utf8Rows s.2.2.2.1 s.2.2.1 s.2.1 → let R := fs.foldl (asmStep an) s; Utf8Rows R.2.2.2.1 R.2.2.1 R.2.1 := by
  intro fs
  induction fs with
  | nil => intro s L _ _ _ _ _ _ h; exact h
  | cons f fs ih =>
    intro s L h hf hu hr hb ha hs
    simp only [nvs, flens, List.map_cons, List.sum_cons] at hr hb
    have h1 := asmStep_ok hn ht h (hf f (by simp)) (by omega) (by omega) (fun a => ha a f (by simp))
    exact ih _ _ h1 (fun x hx => hf x (by simp [hx])) (fun x hx => hu x (by simp [hx])) (by simp only [asmStep, nvs]; omega) (by simp only [asmStep, flens]; omega)
      (fun a x hx => ha a x (by simp [hx])) (asmStep_utf8 hn ht h (hf f (by simp)) (hu f (by simp)) (by omega) (by omega) hs)

theorem mkColumn_data {n : Nat} {c : ColBufs} {col : Column .utf8 n} (h : mkColumn .utf8 n c = .ok col) :
    col.data.offsets.bytes = c.offs ∧ col.data.data = c.vals ∧ col.data.boxed = none := by
  have key : ∀ s : StrBuf n, mkStore .utf8 n c = .ok s → s.offsets.bytes = c.offs ∧ s.data = c.vals ∧ s.boxed = none := by
    intro s hs
    have hs : mkStore.go n c .str = .ok s := hs
    unfold mkStore.go at hs
    dsimp only at hs
    split at hs
    · cases hs; exact ⟨rfl, rfl, rfl⟩
    · cases hs
  unfold mkColumn at h
  cases hs : mkStore .utf8 n c with
  | error e =>
    rw [hs] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · split at h <;> cases h
  | ok s =>
    rw [hs] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h; exact key s hs
    · split at h
      · cases h; exact key s hs
      · cases h

theorem assembleStr_wf {n : Nat} (hn : n * 8 < USize.size) {fs : List Frag} (hf : ∀ f ∈ fs, FragOK f) (hu : ∀ f ∈ fs, FragU f) (hs : nvs fs = n)
    {c : ColBufs} (hc : assembleStr n fs = .ok c) {col : Column .utf8 n} (hm : mkColumn .utf8 n c = .ok col) : TextWF col := by
  have hU := usize_big
  rw [assembleStr_eq] at hc
  split at hc
  · cases hc
  rename_i ht
  have ht : flens fs < 2 ^ 31 := by omega
  cases hc
  obtain ⟨m1, m2, m3⟩ := mkColumn_data hm
  dsimp only at m1 m2
  have ha : fs.any (·.nulls > 0) = false → ∀ f ∈ fs, f.nulls = 0 := fun a f hx => by
    have := List.any_eq_false.1 a f hx
    simpa using this
  generalize fs.any (·.nulls > 0) = an at *
  have hi := asmInit_ok n (flens fs) an
  obtain ⟨h, hr⟩ := asmFold_ok hn ht fs _ [] hi hf (by simp only [asmInit]; omega) (by simp only [asmInit]; omega) ha
  have hR := asmFold_utf8 hn ht fs _ [] hi hf hu (by simp only [asmInit]; omega) (by simp only [asmInit]; omega) ha
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  dsimp only at hR
  generalize fs.foldl (asmStep an) (asmInit n (flens fs) an) = s at *
  have hr : s.2.1 = n := by simp only [asmInit] at hr; omega
  obtain ⟨_, h2, h3, _, h5, h6, _, _⟩ := h
  rw [hr] at h5 h6 hR
  refine ⟨fun _ => ?_, fun a e => by rw [m3] at e; cases e⟩
  have hst : ∀ i : Fin n, col.data.start i = offAt s.2.2.2.1 i.val ∧ col.data.stop i = offAt s.2.2.2.1 (i.val + 1) := by
    intro i; simp only [StrBuf.start, StrBuf.stop, buf32_rd, offAt, Nat.mul_comm 4, m1, and_self]
  rw [m1, m2]
  refine ⟨fun i hi => (h6 i hi).1, by omega, by omega, by omega, fun i _ => ?_⟩
  rw [(hst i).1, (hst i).2]
  exact hR i.val i.isLt

theorem nvs_groups {bs : ByteArray} {nm : String} {opt : Bool} : ∀ {l : List RG}, (∀ rg ∈ l, groupFrags bs nm opt rg = .ok (gf bs nm opt rg)) →
    nvs (l.flatMap (gf bs nm opt)) = rowsOf l
  | [], _ => rfl
  | rg :: l, h => by
    rw [List.flatMap_cons, nvs_append, rowsOf_cons, (groupFrags_ok (h rg (by simp))).2, nvs_groups fun x hx => h x (by simp [hx])]

/-- **Uma coluna de texto lida de qualquer arquivo é bem formada.** -/
theorem colRead_wf {bs : ByteArray} {nm : String} {t : DType} {opt : Bool} {l : List RG} {n : Nat} (hl : n = rowsOf l) (hn : n * 8 < USize.size) {col : Column t n}
    (h : colRead bs nm t opt l n = .ok col) : ColWF t n col := by
  by_cases ht : t = .utf8
  case neg => cases t <;> first | exact trivial | exact absurd rfl ht
  subst ht
  unfold colRead at h
  cases h1 : chunksFrom bs nm l 0 with
  | error e => rw [h1] at h; cases h
  | ok cs =>
  rw [h1] at h
  replace h : (finishCol .utf8 opt bs n cs >>= mkColumn .utf8 n) = .ok col := h
  rw [str_finish] at h
  cases h2 : fragChunks .utf8 opt bs cs with
  | error e => rw [h2] at h; cases h
  | ok fs =>
  rw [h2] at h
  replace h : (assembleStr n fs >>= mkColumn .utf8 n) = .ok col := h
  obtain ⟨i1, i2⟩ := frags_split l 0 cs fs h1 h2
  have hv : nvs fs = n := by
    rw [hl, i2]; exact nvs_groups i1
  cases h3 : assembleStr n fs with
  | error e => rw [h3] at h; cases h
  | ok c =>
  rw [h3] at h
  refine assembleStr_wf hn (fun f hf => ?_) (fun f hf => ?_) hv h3 h
  all_goals
    subst i2
    obtain ⟨rg, r1, r2⟩ := List.mem_flatMap.1 hf
  · exact (groupFrags_ok (i1 rg r1)).1 f r2
  · exact groupFrags_utf8 (i1 rg r1) f r2

theorem colsRead_wf {bs : ByteArray} {fm : FileMeta} {l : List RG} {n : Nat} (hl : n = rowsOf l) (hn : n * 8 < USize.size) : ∀ {σ : Schema} {cs : Cols σ n},
    colsRead bs fm l n σ = .ok cs → EachCol ColWF cs
  | [], .nil, _ => trivial
  | (_, _) :: _, _, h => by
    obtain ⟨leaf, c, rest, _, h2, h3, rfl⟩ := colsRead_cons h
    exact ⟨colRead_wf hl hn h2, colsRead_wf hl hn h3⟩

theorem colsWF_nanos_go (fm : FileMeta) {n : Nat} (h : n * 8 < USize.size) : ∀ {σ : Schema} (cs : Cols σ n), EachCol ColWF cs →
    EachCol ColWF (nanosCols.go fm h cs)
  | [], .nil, _ => trivial
  | (_, t) :: _, .cons _ c rest, hc => ⟨by cases t <;> first | exact hc.1 | exact trivial, colsWF_nanos_go fm h rest hc.2⟩

theorem colsWF_nanos (fm : FileMeta) {n : Nat} (h : n * 8 < USize.size) {σ : Schema} (cs : Cols σ n) (hc : EachCol ColWF cs) :
    EachCol ColWF (nanosCols fm h cs) := by
  unfold nanosCols
  split
  · exact colsWF_nanos_go fm h cs hc
  · exact hc

/-- **O que se lê de qualquer arquivo tem as colunas de texto bem formadas.** -/
theorem readBytes_wf {σ : Schema} {bs : ByteArray} {par : Bool} {df : DataFrame σ} (h : readBytes σ bs par = .ok df) : DfWF df := by
  obtain ⟨fm, cs, _, h2, h3, h4⟩ := readBytes_inv h
  show EachCol ColWF df.cols
  rw [h4]; exact colsWF_nanos fm _ cs (colsRead_wf h2 df.small h3)

/-- **Ler, gravar e ler de novo:** o que veio de um arquivo, gravado com quaisquer opções, volta com as mesmas linhas. Só se
pedem os limites de tamanho. -/
theorem read_write_read {σ : Schema} {bs0 : ByteArray} {par0 : Bool} {df : DataFrame σ} (h0 : readBytes σ bs0 par0 = .ok df) (o : WriteOpts)
    (h : WriteLimits df o) (ht : EachCol TextFits df.cols) (parallel : Bool := true) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows :=
  read_write_wf df o h (readBytes_wf h0) ht parallel

end Tabulean.Parquet
