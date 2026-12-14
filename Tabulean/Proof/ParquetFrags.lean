import Tabulean.Proof.ParquetStrFast

/-! # Textos: os fragmentos de uma coluna

`decodeStrPage_ok`: toda página de texto aceita vira um fragmento bem formado (`FragOK`). -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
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

/-- **Dicionário:** os offsets de uma página de índices. `K` é quantas linhas válidas faltam. -/
theorem dictStrs_offs {d vals idx pv : ByteArray} {all : Bool} {dn n T : Nat} {E : Nat} (hn : n * 8 < USize.size) (hT : T < 2 ^ 31)
    (hdn : dn * 8 < USize.size) (hdn2 : dn < 2 ^ 31) (hd : OffsTo d dn dn E)
    (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (f r K o : Nat) (k : USize) (tot : UInt64) (offs data : ByteArray), r + f = n →
      K = (if all then f else cnt (bitAt pv) r f) → tot.toNat = o → o + K * 2 ^ 32 < 2 ^ 64 → OffsTo offs n r o → data.size = T →
      dictStrTotal d dn.toUInt64 idx k tot K = .ok T →
      let R := dictStrs d vals idx pv all r.toUSize k n.toUSize o.toUSize offs data f
      OffsTo R.1 n n T ∧ R.2.size = T := by
  have hU := usize_big
  intro f
  induction f with
  | zero =>
    intro r K o k tot offs data hr hK ho _ hO hd h
    have : K = 0 := by rw [hK]; split <;> rfl
    subst this; cases h
    obtain rfl : r = n := by omega
    subst ho; exact ⟨hO, hd⟩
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
      generalize rd32 d (4 * ix.toNat) = a at *
      generalize rd32 d (4 * (ix.toNat + 1)) = z at *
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
      refine ih (r + 1) K' (o + len) _ _ _ _ (by omega) hK2 e (by omega) (hO.step (by omega) hn (by omega)) ?_ h
      rw [size_copyBytes (by rw [tl, toUSize_toNat (by omega)]; omega), hds]
    · rw [ite_eq_right c]
      have c' : all = false ∧ bitAt pv r = false := by simpa using c
      have hK2 : K = (if all then f else cnt (bitAt pv) (r + 1) f) := by
        rw [cs] at hK; simp only [c', Bool.false_eq_true, ↓reduceIte] at hK ⊢; omega
      have hm := dictTotal_mono _ k tot T (by rw [ho]; exact hw) h
      exact ih (r + 1) K o k tot _ _ (by omega) hK2 ho hw (hO.step (len := 0) (by omega) hn (by omega)) hds h

/-! ## O fragmento de uma página -/

/-- Um fragmento bem formado. -/
structure FragOK (f : Frag) : Prop where
  small : f.nv * 8 < USize.size
  offs : OffsTo f.offs f.nv f.nv f.vals.size
  len : f.vals.size < 2 ^ 31
  valid : f.nulls ≠ 0 → f.valid.size ≤ (f.nv + 7) / 8

theorem FragOK.of {f : Frag} {T : Nat} (h1 : f.nv * 8 < USize.size) (h2 : OffsTo f.offs f.nv f.nv T) (h3 : f.vals.size = T) (h4 : T < 2 ^ 31)
    (h5 : f.nulls ≠ 0 → f.valid.size ≤ (f.nv + 7) / 8) : FragOK f := ⟨h1, by rw [h3]; exact h2, by omega, h5⟩

theorem levels_cnt {opt : Bool} {pb : PageBuf} {nv : Nat} {pv : ByteArray} {pres : Nat} (h : pageLevels opt pb nv = .ok (pv, pres)) :
    pres = if nv - pres = 0 then nv else cnt (bitAt pv) 0 nv := by
  have hle := (pageLevels_le h).1
  unfold pageLevels at h
  cases opt
  · cases h; simp
  · simp only [↓reduceIte] at h
    unfold IO.K.defLevels at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rw [popcount_eq] at hle ⊢; split <;> omega

theorem checkStrCount_ok {n : Nat} {u : Unit} (h : checkStrCount n = .ok u) : n < 2 ^ 31 ∧ n * 8 < USize.size := by
  unfold checkStrCount at h; split at h
  · cases h
  · omega

theorem checkStrTotal_ok {n : Nat} {u : Unit} (h : checkStrTotal n = .ok u) : n < 2 ^ 31 := by
  unfold checkStrTotal at h; split at h
  · cases h
  · omega

/-- Um dicionário de textos bem formado. -/
def StrDict (d : Dict) : Prop := d.n < 2 ^ 31 ∧ d.n * 8 < USize.size ∧ ∃ E, OffsTo d.offs d.n d.n E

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

theorem decodeDict_ok {bs : ByteArray} {codec : Nat} {dp : DictPage} {d : Dict} (h : decodeDict .utf8 bs codec dp = .ok d) : StrDict d := by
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
  split at h
  · cases h
  rename_i T hT
  split at h
  · cases h
  rename_i hc2
  split at h
  · cases h
  cases h
  obtain ⟨c1, c2⟩ := checkStrCount_ok hc
  exact ⟨c1, c2, T, (plainStrs_page c2 c1 (checkStrTotal_ok hc2) (Nat.le_add_right _ 8) (.inl rfl) rfl hT).1⟩

/-! ## Páginas DELTA: o que a conferência garante -/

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

/-- Uma página aceita por `checkTextRows` tem offsets crescentes, que vão de 0 ao fim dos dados, e nenhum cai no meio de um caractere. -/
theorem checkTextRows_ok {offs data : ByteArray} {n : Nat} {u : Unit} (hn : n * 8 < USize.size) (hT : data.size < 2 ^ 31)
    (h : checkTextRows offs data n = .ok u) : OffsTo offs n n data.size ∧
      (∀ j ≤ n, offAt offs j < data.size → (gb data (offAt offs j) &&& 0xC0 == 0x80) = false) ∧ checkUtf8 data false = .ok u := by
  unfold checkTextRows at h
  split at h
  · rename_i c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have e : data.size.toUInt32.toNat = data.size := by simp; omega
    obtain ⟨m, l, g⟩ := textRows_spec hn c2 n 0 (by omega) (by rw [Nat.mul_zero, c3]; exact c4)
    rw [e] at l g
    refine ⟨⟨c1, by unfold offAt; rw [Nat.mul_zero, c3]; rfl, fun i j hij => ?_, l⟩, fun j hj => g j (Nat.zero_le _) hj, h⟩
    induction hij with
    | refl => intro _; exact Nat.le_refl _
    | step _ ih => intro hj; exact Nat.le_trans (ih (by omega)) (m _ (Nat.zero_le _) hj)
  · cases h

/-- `decodeStrPage` depois dos níveis. -/
def strTail (dict : Option Dict) (pg : Page) (pb : PageBuf) (valid : ByteArray) (pres : Nat) : Except String Frag := do
  let nv := pg.nv
  let nulls := nv - pres
  let valid := if nulls == 0 then .empty else valid
  let dense := nulls == 0
  let (vb, vs, ve) := (pb.vb, pb.vs, pb.ve)
  let empty := ByteArray.replicate (4 * (nv + 1)) 0
  match pg.enc with
  | 0 =>
    checkStrRange vb vs ve
    let tot ← IO.K.plainStrTotal vb ve.toUInt64 vs.toUInt64 0 pres
    checkStrTotal tot
    let (offs, data, bad) := IO.K.plainStrs vb valid dense vs.toUSize 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) false nv
    checkUtf8 data bad
    pure { nv, vals := data, offs, valid, nulls }
  | 2 | 8 =>
    let some d := dict | throw "página de dicionário ausente"
    let idx ← IO.K.indices vb (vs + 1) ve (gb vb vs).toNat pres
    let tot ← IO.K.dictStrTotal d.offs d.n.toUInt64 idx 0 0 pres
    checkStrTotal tot
    let (offs, data) := IO.K.dictStrs d.offs d.vals idx valid dense 0 0 nv.toUSize 0 empty (ByteArray.replicate tot 0) nv
    pure { nv, vals := data, offs, valid, nulls }
  | 6 | 7 =>
    let t ← deltaText (pg.enc == 7) vb vs ve pres
    checkStrTotal t.2.size
    let offs := lenOffs t.1 valid dense 0 0 0 empty nv
    checkTextRows offs t.2 nv
    pure { nv, vals := t.2, offs, valid, nulls }
  | e => throw s!"encoding {e} não suportada para BYTE_ARRAY"

theorem decodeStrPage_eq (opt : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) : decodeStrPage opt dict pg pb = (do
    checkStrCount pg.nv
    let l ← pageLevels opt pb pg.nv
    strTail dict pg pb l.1 l.2) := by
  unfold decodeStrPage pageLevels
  simp only [dictTotF_eq, dictStrsF_eq]
  cases opt <;> rfl

theorem decodeStrPage_ok {opt : Bool} {dict : Option Dict} {pg : Page} {pb : PageBuf} {f : Frag} (hd : ∀ d, dict = some d → StrDict d)
    (h : decodeStrPage opt dict pg pb = .ok f) : FragOK f ∧ f.nv = pg.nv := by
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
  have hval : pg.nv - pres ≠ 0 → (if (pg.nv - pres == 0) = true then ByteArray.empty else pv).size ≤ (pg.nv + 7) / 8 := by
    intro c; rw [ite_eq_right (by simpa using c)]; exact l2
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    split at h
    · cases h
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨o1, o2⟩ := plainStrs_page c2 c1 ht (Nat.le_refl _) hpv hK hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    rename_i idx _
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨d1, d2, E, d3⟩ := hd d rfl
    obtain ⟨o1, o2⟩ := dictStrs_offs (vals := d.vals) c2 ht d2 d1 d3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
  · split at h
    case h_2 => cases h
    rename_i d
    split at h
    · cases h
    rename_i idx _
    split at h
    · cases h
    rename_i T hT
    split at h
    · cases h
    rename_i hc2
    cases h
    have ht := checkStrTotal_ok hc2
    obtain ⟨d1, d2, E, d3⟩ := hd d rfl
    obtain ⟨o1, o2⟩ := dictStrs_offs (vals := d.vals) c2 ht d2 d1 d3 hpv pg.nv 0 pres 0 0 0 _ (ByteArray.replicate T 0) (by omega) hK rfl (by omega)
      (offsTo_zeros pg.nv) (Buf.size_replicate ..) hT
    exact ⟨.of c2 o1 o2 ht hval, rfl⟩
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
    obtain ⟨o1, _⟩ := checkTextRows_ok c2 ht hc3
    exact ⟨.of c2 o1 rfl ht hval, rfl⟩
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
    obtain ⟨o1, _⟩ := checkTextRows_ok c2 ht hc3
    exact ⟨.of c2 o1 rfl ht hval, rfl⟩
  · cases h

end Tabulean.Parquet
