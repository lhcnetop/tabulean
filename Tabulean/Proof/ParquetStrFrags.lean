import Tabulean.Proof.ParquetStrDict

/-! # Textos: um chunk vira fragmentos com as suas linhas

`str_chunk`: as páginas de um chunk de texto, com ou sem dicionário, são lidas como fragmentos cujas linhas, juntas, são as
linhas gravadas. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- Uma coluna de texto de `n` linhas: offsets em ordem, e UTF-8 válido nas linhas que têm valor. -/
structure Texts (c : RawCol) (n : Nat) (offs data : ByteArray) : Prop where
  type : c.t = .utf8
  valid : ValidOK c.valid n
  vals : c.vals = .str offs data
  ok : OffsOK offs data n
  utf8 : ∀ i < n, vbit c.valid i = true → (slice offs data i).IsValidUTF8

/-- As linhas de uma página têm no máximo 512 MiB de texto. -/
def PageText (o : WriteOpts) (offs : ByteArray) (n : Nat) : Prop :=
  ∀ s e, s ≤ e → e ≤ n → e ≤ s + max 8 (o.pageRows / 8 * 8) → offAt offs e - offAt offs s ≤ 2 ^ 29

theorem vrows_length (valid : Option ByteArray) (offs data : ByteArray) (a m : Nat) : (vrows valid offs data a m).length = m := by simp [vrows]

theorem vrows_some (valid : Option ByteArray) (offs data : ByteArray) (a m i : Nat) (h : i < (vrows valid offs data a m).length) :
    (vrows valid offs data a m)[i].isSome = vbit valid (a + i) := by
  simp only [vrows, List.getElem_map, List.getElem_range', Nat.one_mul, vrow]
  split <;> simp_all

theorem Texts.somes {c : RawCol} {n : Nat} {offs data : ByteArray} (h : Texts c n offs data) {a m : Nat} (hm : a + m ≤ n) :
    ∀ v ∈ somes (vrows c.valid offs data a m), v.IsValidUTF8 := by
  intro v hv
  simp only [Parquet.somes, vrows, List.mem_filterMap, List.mem_map, List.mem_range', id] at hv
  obtain ⟨_, ⟨i, ⟨k, hk, rfl⟩, rfl⟩, hv⟩ := hv
  unfold vrow at hv
  split at hv
  · rename_i hb
    obtain rfl := Option.some.inj hv
    exact h.utf8 _ (by omega) hb
  · cases hv

/-- O que o leitor acha numa página de dados com as linhas `[s, e)` e os valores `V`. -/
theorem strPage_of {o : WriteOpts} {c : RawCol} {n s e enc : Nat} {offs data V bs : ByteArray} (hT : Texts c n offs data) (hL : ReadLimits o n bs)
    (hP : PageSmall s e) (hse : s < e) (hen : e ≤ n) (hV : V.size ≤ 2 ^ 30) (pre suf : ByteArray)
    (hbs : bs = pre ++ (dataPageOf o (e - s) (e - s - E.countValid c.valid s e) enc (E.defLevels c.valid s e (E.countValid c.valid s e)) V).bytes ++ suf) :
    let p := dataRec o (e - s) (e - s - E.countValid c.valid s e) enc (E.defLevels c.valid s e (E.countValid c.valid s e)) V pre.size s
    ∃ pb, pageBuf true bs o.codec.id p = .ok pb ∧ StrPage (vrows c.valid offs data s (e - s)) V p pb := by
  have hU := usize_big
  have hrows := hL.rows
  have h60 := hL.file60
  have hok := hT.ok
  have hcv := countValid_eq hT.valid (Nat.le_of_lt hse) hen hP.1 (by omega)
  have hls := levels_small hT.valid (by omega) hP hse hen
  obtain ⟨pb, e2, hloc, hvb⟩ := pageBuf_data o (e - s) (e - s - E.countValid c.valid s e) enc pre suf s (by rw [← hbs]; exact hL.file)
    (show (E.defLevels c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 29 by omega) hV
  rw [← hbs] at e2 hvb
  refine ⟨pb, e2, ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hloc
  have hlv := defLevels_page (b := pb.lb) (p := pb.ls) hT.valid hse hen hP.1 (by omega) x1
  dsimp only at hlv
  rw [← hcv] at hlv
  obtain ⟨pv, k1, k2⟩ := hlv (by omega) x7
  rw [← x3] at k1
  have hl := length_somes c.valid offs data (e - s) s
  have hcl := cnt_le (vbit c.valid) s (e - s)
  have hp2 := hP.2
  have hst := hok.somes_le c.valid (e - s) s (by omega)
  have hmn := hok.le n (Nat.le_refl _) (s + (e - s)) (by omega)
  have hlast := hok.last
  refine ⟨(vrows_length ..).symm, by rw [vrows_length]; omega, by rw [vrows_length]; omega, by unfold txt; omega,
    ⟨pv, _, by rw [vrows_length]; exact k1, by rw [hl, hcv], fun hc i hi => ?_, fun hc => ?_⟩, ⟨by omega, x8⟩, x4, x2, by omega⟩
  · rw [vrows_length] at hc hi
    rw [vrows_some]
    exact cnt_all.1 (hcv.symm.trans hc) i hi
  · rw [vrows_length] at hc
    obtain ⟨q1, q2⟩ := k2 hc
    refine ⟨by omega, fun i hi => ?_⟩
    rw [vrows_some, q2]
    rw [vrows_length] at hi
    simp [hi]

theorem plainVals_str {o : WriteOpts} {c : RawCol} {n s e : Nat} {offs data : ByteArray} (hT : Texts c n offs data) (hpg : o.pageRows ≤ 2 ^ 27)
    (hpt : PageText o offs n) (hP : s % 8 = 0) (hse : s < e) (hen : e ≤ n) (hl : e ≤ s + max 8 (o.pageRows / 8 * 8)) :
    plainVals c s e (E.countValid c.valid s e) = encVs (somes (vrows c.valid offs data s (e - s))) ∧
      (encVs (somes (vrows c.valid offs data s (e - s)))).size ≤ 2 ^ 30 := by
  have hU := usize_big
  have hok := hT.ok
  have hn := hok.small
  have hlast := hok.last
  have hcv := countValid_eq hT.valid (Nat.le_of_lt hse) hen hP (by omega)
  have hln := length_somes c.valid offs data (e - s) s
  have hcl := cnt_le (vbit c.valid) s (e - s)
  have hst := hok.somes_le c.valid (e - s) s (by omega)
  have := hpt s e (Nat.le_of_lt hse) hen hl
  rw [show s + (e - s) = e by omega] at hst
  refine ⟨?_, by rw [size_encVs]; omega⟩
  unfold plainVals
  rw [hT.vals, hcv]
  exact plainStr_eq hok (fun bm h => (hT.valid bm h).2) (Nat.le_of_lt hse) hen (by omega)

/-- Uma página PLAIN gravada é lida como um fragmento com as suas linhas. -/
theorem plainStr_page {o : WriteOpts} {c : RawCol} {n a b : Nat} {offs data bs : ByteArray} (hT : Texts c n offs data) (hL : ReadLimits o n bs)
    (hpt : PageText o offs n) (hb : b ≤ n) {s e : Nat} {p : Page} (h : Sits bs (max 8 (o.pageRows / 8 * 8)) a b (plainPage o c) (plainAt o c) s e p)
    (d : Option Dict) : ∃ pb, pageBuf true bs o.codec.id p = .ok pb ∧ ∃ f, decodeStrPage true d p pb = .ok f ∧ FragIs (vrows c.valid offs data s (e - s)) f := by
  have hU := usize_big
  have hpg := hL.pageRows
  have hrows := hL.rows
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, pre, suf, hbs, rfl⟩ := h
  have hP : PageSmall s e := ⟨h2, by omega⟩
  obtain ⟨v1, v2⟩ := plainVals_str hT hpg hpt h2 h3 (by omega) h5
  change bs = pre ++ (dataPageOf o _ _ 0 _ (plainVals c s e _)).bytes ++ suf at hbs
  unfold plainAt
  dsimp only
  rw [v1] at hbs ⊢
  obtain ⟨pb, k1, k2⟩ := strPage_of hT hL hP h3 (by omega) v2 pre suf hbs
  exact ⟨pb, k1, decodeStr_plain k2 rfl (hT.somes (by omega))⟩

/-! ## A sequência de páginas -/

/-- `fs` são fragmentos com as linhas `rs`, em ordem. -/
def FragsAre (rs : List (Option ByteArray)) (fs : List Frag) : Prop :=
  fs.flatMap fragRows = rs.map (Option.map strOf) ∧ flens fs = (txt rs).size

theorem frags_pages {Q : Nat → Nat → Page → Prop} {valid : Option ByteArray} {offs data : ByteArray} {d : Option Dict} {buf : Page → Except String PageBuf}
    {s r : Nat} {ps : List Page} (h : Pages Q s ps r) (hse : ∀ s e p, Q s e p → s ≤ e)
    (hQ : ∀ s e p, Q s e p → ∃ pb, buf p = .ok pb ∧ ∃ f, decodeStrPage true d p pb = .ok f ∧ FragIs (vrows valid offs data s (e - s)) f) :
    s ≤ r ∧ ∃ fs, fragPages true (.ok d) buf ps = .ok fs ∧ FragsAre (vrows valid offs data s (r - s)) fs := by
  induction h with
  | nil s => exact ⟨Nat.le_refl _, [], rfl, by rw [Nat.sub_self]; exact ⟨rfl, rfl⟩⟩
  | @cons s e r p ps h rest ih =>
    obtain ⟨h1, fs, f1, f2, f3⟩ := ih
    obtain ⟨pb, g1, f, g2, g3, g4⟩ := hQ s e p h
    have hle := hse s e p h
    refine ⟨by omega, f :: fs, ?_, ?_⟩
    · unfold fragPages
      simp only [bind, Except.bind, g1, g2, f1]; rfl
    · rw [show r - s = (e - s) + (r - e) by omega, vrows_add, show s + (e - s) = e by omega]
      refine ⟨by rw [List.flatMap_cons, g3, f2, List.map_append], ?_⟩
      rw [txt_append, ByteArray.size_append, ← g4, ← f3]; simp [flens]

/-! ## O dicionário -/

theorem take_get {R : List (Option ByteArray)} {j : Nat} {v : ByteArray} (hj : j < R.length) (hr : R[j] = some v) :
    txt R = txt (R.take j) ++ (v ++ txt (R.drop (j + 1))) ∧ (txt (R.take (j + 1))).size = (txt (R.take j)).size + v.size := by
  constructor
  · conv => lhs; rw [← List.take_append_drop j R, List.drop_eq_getElem_cons hj, hr]
    rw [txt_append]; rfl
  · rw [List.take_succ_eq_append_getElem hj, txt_append, ByteArray.size_append, hr, txt_one]

/-- A linha `j` de um buffer montado. -/
theorem slice_of {R : List (Option ByteArray)} {o d : ByteArray} (ho : ∀ i ≤ R.length, offAt o i = (txt (R.take i)).size) (hz : (txt R).size ≤ d.size)
    (hd : ∀ k < (txt R).size, gb d k = gb (txt R) k) {j : Nat} {v : ByteArray} (hj : j < R.length) (hr : R[j] = some v) : slice o d j = v := by
  obtain ⟨e1, e2⟩ := take_get hj hr
  have z := congrArg ByteArray.size e1
  simp only [ByteArray.size_append] at z
  unfold slice
  rw [ho j (by omega), ho (j + 1) (by omega), e2]
  apply ext_gb
  · simp; omega
  · intro k
    rw [gb_extract']
    by_cases c : k < v.size
    · rw [ite_eq_left (by omega), hd _ (by omega), e1, gb_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, gb_append, ite_eq_left c]
    · rw [ite_eq_right (by omega), gb_ge (by omega)]

theorem zeros_utf8 : (ByteArray.replicate 8 0).IsValidUTF8 := by
  refine ByteArray.validateUTF8_eq_true_iff.1 ?_
  decide +kernel

theorem somes_map (vs : List ByteArray) : somes (vs.map some) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons, somes_some, ih]

/-- A página do dicionário de textos volta com os mesmos textos. -/
theorem decodeDict_str {o : WriteOpts} {d : E.DictOut} {vs : List ByteArray} (hv : d.vals = encVs vs) (hn : d.n = vs.length) (hc : vs.length * 8 + 64 < USize.size)
    (hs : (encVs vs).size ≤ 2 ^ 30) (hu : ∀ v ∈ vs, v.IsValidUTF8) (pre suf : ByteArray) (hbs : (pre ++ (headPage o d).bytes ++ suf).size < USize.size)
    (h60 : (pre ++ (headPage o d).bytes ++ suf).size < 2 ^ 60) :
    ∃ D, decodeDict .utf8 (pre ++ (headPage o d).bytes ++ suf) o.codec.id
      { body := pre.size + (headPage o d).header.size, csize := (headPage o d).body.size, usize := d.vals.size, n := d.n, enc := 0 } = .ok D ∧
      D.n = vs.length ∧ Ents D.offs D.vals D.n (joined vs).size ∧ ∀ j (h : j < vs.length), slice D.offs D.vals j = vs[j] := by
  have hU := usize_big
  have e1 : pre ++ (headPage o d).bytes ++ suf = (pre ++ (headPage o d).header) ++ compressBody o.codec d.vals ++ suf := by
    simp only [WPage.bytes, ByteArray.append_assoc]; rfl
  rw [e1] at hbs h60 ⊢
  obtain ⟨b, p, d1, d2, d3, d4, d5⟩ := decompress_body o.codec (T := d.vals) _ _ hbs (by rw [hv]; omega)
  rw [ByteArray.size_append] at d1
  have hb : (headPage o d).body = compressBody o.codec d.vals := rfl
  have hz := size_encVs vs
  rw [hv] at d4 d5
  have hT := plainStrTotal_eq (b := b) (stop := p + d.vals.size) d2 (by rw [hv]; omega) vs p 0 ⟨d4, d5⟩ (by rw [hv]; omega) (by omega)
    (fun v h => by have := size_mem_joined h; omega)
  obtain ⟨of, da, r1, r2⟩ := plainStrs_read (b := b) (pv := .empty) (all := true) (n := vs.length) (T := (joined vs).size + 8) d2 (by omega) (by omega) (.inl rfl) (vs.map some) [] p
    _ _ (by simp) (.start _ _) (by unfold txt; simp [somes_map]) (by rw [somes_map]; exact ⟨d4, d5⟩) (by rw [somes_map]; exact hu) (by simp)
  have ht : txt (vs.map some) = joined vs := by unfold txt; rw [somes_map]
  rw [List.nil_append] at r2
  have hf := r2.data
  rw [ht] at hf
  have hds := hf.size
  have gw := fun j => gb_wr64 da (joined vs).size j 0 (by omega) (by omega)
  have zw : (wr64 da (joined vs).size 0).size = (joined vs).size + 8 := by rw [size_wr64]; exact hds
  have hw : wr64 da (joined vs).size 0 = joined (vs ++ [ByteArray.replicate 8 0]) := by
    have e8 : (ByteArray.replicate 8 0).size = 8 := Buf.size_replicate _ _
    rw [joined_append]
    apply ext_gb
    · simp only [joined, ByteArray.size_append, e8, zw]; rfl
    · intro k
      rw [gw, gb_append]
      by_cases c : k < (joined vs).size
      · rw [ite_eq_right (by omega), ite_eq_left c, hf.gb c]
      · rw [ite_eq_right (show ¬ k < (joined vs).size from c)]
        have : gb (joined [ByteArray.replicate 8 0]) (k - (joined vs).size) = 0 := by
          simp only [joined, ByteArray.append_empty]; exact gb_replicate ..
        rw [this]
        split
        · simp
        · exact gb_ge (by omega)
  have hgw : ∀ k < (txt (vs.map some)).size, gb (wr64 da (joined vs).size 0) k = gb (txt (vs.map some)) k := by
    intro k hk
    rw [ht] at hk ⊢
    rw [gw, ite_eq_right (by omega), hf.gb hk]
  have hu8 : checkUtf8 (wr64 da (joined vs).size 0) false = .ok () := by
    rw [hw, checkUtf8_eq (by
      intro v h
      rcases List.mem_append.1 h with h | h
      · exact hu v h
      · rw [List.mem_singleton.1 h]; exact zeros_utf8)]
  obtain ⟨hv8, hc8⟩ := checkedUtf8_eq hu8
  have fin : ∀ (x : ByteArray × ByteArray × Bool) (k : Nat), x = (of, da, false) → k = vs.length →
      Except.bind (checkedUtf8 (wr64 x.2.1 (joined vs).size 0) false) (fun v =>
        (.ok { vals := wr64 x.2.1 (joined vs).size 0, offs := x.1, n := k, facts := .of _ _ _ v.down } : Except String Dict)) =
      .ok { vals := wr64 da (joined vs).size 0, offs := of, n := vs.length, facts := .of _ _ _ hv8 } := by
    rintro _ _ rfl rfl
    dsimp only
    rw [hc8]; rfl
  refine ⟨{ vals := wr64 da (joined vs).size 0, offs := of, n := vs.length, facts := .of _ _ _ hv8 }, ?_, rfl, ?_, fun j hj => ?_⟩
  · unfold decodeDict
    rw [Nat.zero_add] at hT
    have hT' : plainStrTotal b (p + d.vals.size).toUInt64 p.toUInt64 0 vs.length = .ok (joined vs).size := hT
    have r1' : plainStrs b .empty true p.toUSize 0 vs.length.toUSize 0 (ByteArray.replicate (4 * (vs.length + 1)) 0)
      (ByteArray.replicate ((joined vs).size + 8) 0) false vs.length = (of, da, false) := by
        have := r1; rw [List.length_map] at this; exact this
    have hcr : checkStrRange b p (p + d.vals.size) = .ok () := checkStrRange_eq (by omega) (by rw [hv]; exact d4) (by omega) d2
    simp only [hb, d1, hn]
    simp only [bind, Except.bind, pure, Except.pure, checkStrCount_eq (show vs.length < 2 ^ 31 by omega) (by omega), hcr, hT',
      checkStrTotal_eq (show (joined vs).size < 2 ^ 31 by omega), r1', Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and, beq_self_eq_true]
    refine fin (plainStrs b .empty true p.toUSize 0 d.n.toUSize 0 (ByteArray.replicate (4 * (d.n + 1)) 0)
      (ByteArray.replicate ((joined vs).size + 8) 0) false d.n) _ ?_ hn
    rw [hn]; exact r1'
  · dsimp only
    have hof := r2.offs
    rw [List.length_map] at hof
    refine ⟨⟨r2.size, by rw [hof 0 (by omega)]; rfl, fun i j h1 h2 => ?_, by rw [hof _ (Nat.le_refl _), List.take_of_length_le (by simp), ht]⟩,
      by rw [zw]; omega, by rw [zw]; omega, by omega, by omega, by omega⟩
    rw [hof i (by omega), hof j h2]
    have := size_txt_take ((vs.map some).take j) i
    rwa [List.take_take, Nat.min_eq_left h1] at this
  · exact slice_of r2.offs (by rw [ht, zw]; omega) hgw (by simpa using hj) (by simp)

end Tabulean.Parquet
