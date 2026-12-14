import Tabulean.Proof.ParquetStrChunk

/-! # Textos: a coluna inteira e os metadados

`str_groups`: os fragmentos de todos os row groups, juntos, têm as linhas da coluna. `str_limits`: os metadados de um chunk de
texto cabem no formato. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Row groups -/

theorem fragPages_shift {d : Except String (Option Dict)} {bs : ByteArray} {cd B : Nat} : ∀ (ps : List Page),
    fragPages true d (pageBuf true bs cd) (ps.map (Page.shift B)) = fragPages true d (pageBuf true bs cd) ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons]
    unfold fragPages
    rw [fragPages_shift ps]
    rfl

theorem groupFrags_scan {bs : ByteArray} {nm : String} {rg : RG} {cm : ColMeta} {a : Nat} {ch : Chunk} {fs : List Frag}
    (h1 : rg.2.find? (·.name == nm) = some cm) (h2 : scanChunk bs cm a rg.1 = .ok ch)
    (h3 : fragPages true (dictOf .utf8 bs ch) (pageBuf true bs ch.codec) ch.pages.toList = .ok fs) : groupFrags bs nm true rg = .ok fs := by
  have hs := scanChunk_shift bs cm a rg.1
  unfold groupFrags chunkOf
  rw [h1]
  dsimp only
  cases h0 : scanChunk bs cm 0 rg.1 with
  | error e => rw [h0, h2] at hs; cases hs
  | ok ch0 =>
    rw [h0, h2] at hs
    obtain rfl := Except.ok.inj hs.1
    have : (Chunk.shift a ch0).pages.toList = ch0.pages.toList.map (Page.shift a) := by simp [Chunk.shift]
    rw [this, fragPages_shift] at h3
    exact h3

/-- Os row groups gravados, lidos em ordem. -/
theorem str_groups {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {bs offs data : ByteArray}
    (hcols : cols.toList = l1 ++ c :: l2) (hne : ∀ x ∈ l1, x.name ≠ c.name) {pr n : Nat} (hpr : 0 < pr) (hp8 : pr % 8 = 0)
    (hS : ∀ (a b : Nat) (pre suf : ByteArray), a % 8 = 0 → a < b → b ≤ n → b ≤ a + pr → 0 < pre.size →
      bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf →
      ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
        ∃ fs, fragPages true (dictOf .utf8 bs ch) (pageBuf true bs ch.codec) ch.pages.toList = .ok fs ∧ FragsAre (vrows c.valid offs data a (b - a)) fs) :
    ∀ (f s : Nat) (pre suf : ByteArray), 0 < pre.size → s % 8 = 0 → s ≤ n → n - s < f * pr →
      let l := (boundsFrom pr n f s).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2)
      bs = pre ++ joined (l.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf →
      let rgs := groupSpec cols o.codec l pre.size
      rowsOf rgs = n - s ∧ (∀ rg ∈ rgs, groupFrags bs c.name true rg = .ok (gf bs c.name true rg)) ∧
        FragsAre (vrows c.valid offs data s (n - s)) (rgs.flatMap (gf bs c.name true)) := by
  intro f
  induction f with
  | zero => intro s pre suf _ _ _ h; omega
  | succ f ih =>
    intro s pre suf hp0 hs0 hsn h l hbs
    rw [Nat.succ_mul] at h
    by_cases hs : s < n
    · obtain ⟨e, he⟩ : ∃ e, e = min n (s + pr) := ⟨_, rfl⟩
      obtain ⟨rest, hrest⟩ : ∃ rest, rest = (boundsFrom pr n f (s + pr)).map fun x =>
        (x, cols.map fun c => encodeChunk o c x.1 x.2) := ⟨_, rfl⟩
      have hl : l = ((s, e), cols.map fun c => encodeChunk o c s e) :: rest := by
        simp [l, boundsFrom, hs, hrest, he]
      have hzip : (cols.zip (cols.map fun c => encodeChunk o c s e)).toList =
          (l1 ++ c :: l2).map fun c => (c, encodeChunk o c s e) := by
        rw [Array.toList_zip, Array.toList_map, zip_map_self, hcols]
      have hgz : chunksSize (cols.zip (cols.map fun c => encodeChunk o c s e)).toList =
          (joined (groupPieces o s e cols.toList)).size := by
        rw [← size_group, Array.toList_map, List.flatMap_map]; rfl
      have hfind := chunkSpec_find o s e c l2 l1 pre.size hne
      have hsplit : joined (groupPieces o s e cols.toList) = joined (groupPieces o s e l1) ++
          joined (encodeChunk o c s e).pieces.toList ++ joined (groupPieces o s e l2) := by
        rw [hcols]; simp [groupPieces, joined_append, ByteArray.append_assoc]
      have hbs' : bs = pre ++ joined (groupPieces o s e cols.toList) ++
          (joined (rest.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf) := by
        rw [hbs, hl]; simp [joined_append, ByteArray.append_assoc]
      obtain ⟨ch, k1, fs, k2, k3⟩ := hS s e (pre ++ joined (groupPieces o s e l1)) (joined (groupPieces o s e l2) ++
          (joined (rest.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf)) hs0 (by omega) (by omega) (by omega)
          (by rw [ByteArray.size_append]; omega) (by rw [hbs', hsplit]; simp [ByteArray.append_assoc])
      rw [ByteArray.size_append] at k1
      have hg := groupFrags_scan (rg := (e - s, (chunkSpec o.codec (cols.zip (cols.map fun c => encodeChunk o c s e)).toList pre.size).toArray))
        (nm := c.name) (by rw [List.find?_toArray, hzip]; exact hfind) k1 k2
      have hgo : rowsOf (groupSpec cols o.codec rest (pre ++ joined (groupPieces o s e cols.toList)).size) = n - e ∧
          (∀ rg ∈ groupSpec cols o.codec rest (pre ++ joined (groupPieces o s e cols.toList)).size, groupFrags bs c.name true rg = .ok (gf bs c.name true rg)) ∧
          FragsAre (vrows c.valid offs data e (n - e)) ((groupSpec cols o.codec rest (pre ++ joined (groupPieces o s e cols.toList)).size).flatMap (gf bs c.name true)) := by
        by_cases hle : s + pr ≤ n
        · have : e = s + pr := by omega
          subst this
          have := ih (s + pr) (pre ++ joined (groupPieces o s (s + pr) cols.toList)) suf (by rw [ByteArray.size_append]; omega) (by omega) hle (by omega)
          rw [← hrest] at this
          exact this (by rw [hbs']; simp [ByteArray.append_assoc])
        · have h0 : boundsFrom pr n f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < n by omega]
          have : e = n := by omega
          rw [hrest, h0, this, Nat.sub_self]
          exact ⟨rfl, fun _ h => by simp [groupSpec] at h, rfl, rfl⟩
      obtain ⟨g1, g2, g3, g4⟩ := hgo
      rw [hl]
      simp only [groupSpec]
      rw [hgz]
      rw [ByteArray.size_append] at g1 g2 g3 g4
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hrc : ∀ (x : RG) (r : List RG), rowsOf (x :: r) = x.1 + rowsOf r := fun x r => by simp [rowsOf]
        rw [hrc, g1]
        show e - s + (n - e) = n - s
        omega
      · intro rg hrg
        rcases List.mem_cons.1 hrg with rfl | hrg
        · rw [gf_eq hg]; exact hg
        · exact g2 rg hrg
      · rw [List.flatMap_cons, List.flatMap_append, g3, gf_eq hg, k3.1, ← List.map_append, show n - s = (e - s) + (n - e) by omega, vrows_add,
          show s + (e - s) = e by omega]
      · rw [List.flatMap_cons, gf_eq hg, show n - s = (e - s) + (n - e) by omega, vrows_add, txt_append, ByteArray.size_append, show s + (e - s) = e by omega,
          ← k3.2, ← g4]
        simp [flens]
    · have : s = n := by omega
      subst this
      have : l = [] := by simp [l, boundsFrom]
      rw [this, Nat.sub_self]
      exact ⟨rfl, fun _ h => by simp [groupSpec] at h, rfl, rfl⟩

/-! ## Metadados -/

/-- Mínimo e máximo de um texto vêm de um trecho dado por offsets de 32 bits. -/
def MidMM (mm : Option (ByteArray × ByteArray)) : Prop := ∀ x ∈ mm, x.1.size < 2 ^ 32 ∧ x.2.size < 2 ^ 32

theorem statsStr_mid (offs data : ByteArray) (n : Nat) : MidMM (E.statsStr offs data n) := by
  have key : ∀ i j : USize, (data.extract (E.sOff offs i).toNat (E.sOff offs j).toNat).size < 2 ^ 32 := by
    intro i j
    have : (E.sOff offs j).toNat < 2 ^ 32 := by unfold E.sOff; rw [UInt32.toNat_toUSize]; exact UInt32.toNat_lt _
    simp; omega
  intro x hx
  unfold E.statsStr at hx
  split at hx
  · cases hx
  · simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact ⟨key _ _, key _ _⟩

/-- Como `encodeChunk_limitsK`, para textos. -/
theorem encodeChunk_strK {K : Nat → Nat → Prop} (h0 : K 0 0) (hadd : ∀ {a b c d}, K a b → K c d → K (a + c) (b + d))
    {o : WriteOpts} {c : RawCol} {offs data : ByteArray} (hd : o.dictionary = false) (hv : c.vals = .str offs data) (a b : Nat)
    (hK : ∀ x ∈ (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList, ∀ nn,
      let pg := dataPage o (x.2 - x.1) nn 0 (E.defLevels c.valid x.1 x.2 (E.countValid c.valid x.1 x.2)) (plainVals c x.1 x.2 (E.countValid c.valid x.1 x.2))
      K pg.2 (Pieces.size pg.1)) :
    K (encodeChunk o c a b).usize (encodeChunk o c a b).size ∧
      ∃ nulls mm, nulls ≤ b - a ∧ MidMM mm ∧ (encodeChunk o c a b).stats = statsW nulls mm := by
  have key : ∃ (st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat) (total : Nat),
      (K st.2.1 (Pieces.size st.1) ∧ MidMM st.2.2.1) ∧
      encodeChunk o c a b = { pieces := st.1, size := Pieces.size st.1, dictLen := none, numValues := b - a, usize := st.2.1
                              encodings := #[0, 3], stats := statsW (b - a - total) st.2.2.1 } := by
    unfold encodeChunk
    simp only [Id.run, hd, hv, Bool.not_false, ↓reduceIte, Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ⟨_, _, ?_, rfl⟩
    refine forIn'_inv (fun st : Pieces × Nat × Option (ByteArray × ByteArray) × Nat =>
      K st.2.1 (Pieces.size st.1) ∧ MidMM st.2.2.1) _ _ ?_ _ ⟨h0, by intro x hx; simp at hx⟩
    rintro i hi ⟨out, us, mm, ones⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hi' : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size := by simp at hi; exact hi
    have hcn : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
        E.countValid c.valid ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).1 ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).2 := by
      rw [getElem!_pos _ i (by simpa using hi')]; simp
    refine ⟨?_, ?_⟩
    · rw [pieces_append]
      refine hadd h1 ?_
      have := hK _ (Array.getElem_mem_toList hi')
      simp only [plainVals, hv] at this
      simp only [hcn]
      exact this _
    have hs := fun o v n => statsStr_mid o v n
    split
    · exact hs _ _ _
    · exact h2
    · rename_i l1 h1' l2 h2' _ hp
      split
      · rename_i e1 e2
        intro x hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨(hs _ _ _ _ e1).1, (hs _ _ _ _ e2).2⟩
      · exact h2
  obtain ⟨st, total, ⟨h1, h2⟩, e⟩ := key
  rw [e]
  exact ⟨h1, _, _, by omega, h2, rfl⟩

/-- Os metadados de um chunk de texto, com ou sem dicionário, cabem no formato. -/
theorem str_limits {o : WriteOpts} {c : RawCol} {n : Nat} {offs data : ByteArray} (hT : Texts c n offs data) (hpt : PageText o offs n) (hpg : o.pageRows ≤ 2 ^ 27)
    (hmd : o.maxDictBytes ≤ 2 ^ 28) : MetaFits o c n := by
  intro a b ha hab hb hg
  have hu := usize_le
  have hU := usize_big
  have hsm := hT.ok.small
  have hb3 := fun x hx => boundsFrom_P (P := fun s e => a ≤ s ∧ s % 8 = 0 ∧ e ≤ s + max 8 (o.pageRows / 8 * 8)) (I := fun s => a ≤ s ∧ s % 8 = 0) (b := b)
    (pr := max 8 (o.pageRows / 8 * 8)) (by omega) (fun s h => ⟨by omega, by omega⟩) (fun s e h1 h2 => ⟨h1.1, h1.2, by omega⟩)
    ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a ⟨Nat.le_refl _, ha⟩ x hx
  by_cases hdi : ∃ d, UsesDict o c offs data a b d
  · obtain ⟨sd, hd⟩ := hdi
    have hD := dictStr_spec hT.ok (fun bm h => (hT.valid bm h).2) (Nat.le_of_lt hab) hb (show o.maxDictBytes / 8 ≤ 2 ^ 26 by omega) hmd hd.2
    have hdn := hD.n
    have hdb := hD.bytes
    have hvals : (sdOut sd).vals = encVs (entsOf sd) := plainDictStr_eq hD.ok hD.zero hD.last (by omega)
    have hlen : (entsOf sd).length = sd.n := by simp [entsOf]
    have hjs : (joined (entsOf sd)).size = sd.data.size := by
      have := hD.ok.size_all sd.n 0 (by omega)
      rw [Nat.zero_add, hD.last, hD.zero] at this; exact this
    have hvz : (sdOut sd).vals.size ≤ 2 ^ 30 := by rw [hvals, size_encVs, hlen, hjs]; omega
    have hdn' : (sdOut sd).n = sd.n := rfl
    have hlA := length_somes c.valid offs data (b - a) a
    have hidx : ∀ j < cnt (vbit c.valid) a (b - a), (rd32 (sdOut sd).idx (4 * j)).toNat < (sdOut sd).n := fun j hj => by
      have := (hD.pick j (by omega)).1; rw [Nat.zero_add] at this; exact this
    have htot := cnt_le (vbit c.valid) a (b - a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := encodeChunk_sdict (K := fun u z => u ≤ 64 * z) (fun h1 h2 => by omega) hT ha (Nat.le_of_lt hab) hb hd
      (page_usize_le _ _ _ (by
        simp only [pieces_size, joined, ByteArray.append_empty]
        cases hc : o.codec with
        | uncompressed => simp only [compressBody]; omega
        | snappy => exact compress_ratio (by omega)))
      (fun x hx => by
        rw [pageBounds_eq] at hx
        obtain ⟨⟨x0, x1, x4⟩, x2, x3⟩ := hb3 x hx
        have hcv := countValid_eq hT.valid (Nat.le_of_lt x2) (show x.2 ≤ n by omega) x1 (by omega)
        have hkm := cnt_add (vbit c.valid) a (x.1 - a) (x.2 - x.1)
        rw [show a + (x.1 - a) = x.1 by omega] at hkm
        have hmono := cnt_mono (vbit c.valid) a (show x.1 - a + (x.2 - x.1) ≤ b - a by omega)
        have hmle := cnt_le (vbit c.valid) x.1 (x.2 - x.1)
        have hv := (dictVals_spec (d := sdOut sd) (k := cnt (vbit c.valid) a (x.1 - a)) (m := cnt (vbit c.valid) x.1 (x.2 - x.1))
          (tot := cnt (vbit c.valid) a (b - a)) (by omega) (by omega) (by omega) (by omega) (by omega) hidx).1
        have hls := levels_small hT.valid (by omega) (s := x.1) (e := x.2) ⟨x1, by omega⟩ x2 (by omega)
        dsimp only
        rw [hcv] at hls ⊢
        exact dataPage_usize64 _ _ _ hls hv)
    refine ⟨e5, encodeChunk_size .., ?_, by rw [e3]; omega, ?_, ?_⟩
    · rw [e2, encodeChunk_size, pieces_size, e1]
      simp only [Option.getD_some, pagesBytes, List.map_cons, joined, ByteArray.size_append]; omega
    · rw [e4]
      refine ⟨lt64 rfl, fun x hx => ?_⟩
      simp at hx
      rcases hx with rfl | rfl | rfl <;> exact lt64 rfl
    · rw [e6]
      exact wf_statsW (by omega) (fun x he => by have := statsStr_mid _ _ _ x he; omega)
  · rw [encodeChunk_snone hT ha (Nat.le_of_lt hab) hb hdi]
    obtain ⟨k1, nulls, mm, m1, m2, m3⟩ := encodeChunk_strK (K := fun u z => u ≤ 64 * z) (o := { o with dictionary := false }) (Nat.le_refl _)
      (fun h1 h2 => by omega) rfl hT.vals a b (by
        intro x hx nn
        rw [pageBounds_eq] at hx
        obtain ⟨⟨x0, x1, x4⟩, x2, x3⟩ := hb3 x hx
        obtain ⟨v1, v2⟩ := plainVals_str hT hpg hpt x1 x2 (by omega) x4
        exact dataPage_usize64 _ _ _ (levels_small hT.valid (by omega) (s := x.1) (e := x.2) ⟨x1, by omega⟩ x2 (by omega)) (by rw [v1]; exact v2))
    refine ⟨k1, chunkOK_plain rfl c a b (by omega) ?_⟩
    rw [m3]
    exact wf_statsW (by omega) (fun x he => by have := m2 x he; omega)

end Tabulean.Parquet
