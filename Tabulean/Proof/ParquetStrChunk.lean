import Tabulean.Proof.ParquetStrFrags

/-! # Textos: um chunk com dicionário

`encodeChunk_sdict`: o que o escritor grava quando o dicionário de textos cabe. `str_chunk`: as páginas de um chunk de texto,
com ou sem dicionário, são lidas como fragmentos cujas linhas, juntas, são as gravadas. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- Os textos de um dicionário, em ordem. -/
def entsOf (d : E.SDictOut) : List ByteArray := (List.range' 0 d.n).map (slice d.offs d.data)

/-- O dicionário de textos com os valores já em PLAIN, como nos outros tipos. -/
def sdOut (d : E.SDictOut) : E.DictOut := { vals := E.plainDictStr d.offs d.data d.n, n := d.n, idx := d.idx }

theorem somes_ents (offs data : ByteArray) (n : Nat) : somes (vrows none offs data 0 n) = (List.range' 0 n).map (slice offs data) := by
  unfold somes vrows
  rw [List.filterMap_map, ← List.filterMap_eq_map]
  congr 1

theorem OffsOK.size_all {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) : ∀ m a, a + m ≤ n →
    (joined ((List.range' a m).map (slice offs data))).size = offAt offs (a + m) - offAt offs a := by
  intro m
  induction m with
  | zero => intro a _; simp [joined]
  | succ m ih =>
    intro a ha
    have i1 := ih (a + 1) (by omega)
    have i2 := h.mono a (by omega)
    have i3 := h.le (a + 1 + m) (by omega) (a + 1) (by omega)
    rw [List.range'_succ, List.map_cons, show a + (m + 1) = a + 1 + m by omega]
    simp only [joined, ByteArray.size_append, h.size_slice (show a < n by omega), i1]; omega

theorem plainDictStr_eq {offs data : ByteArray} {n : Nat} (h : OffsOK offs data n) (hz : offAt offs 0 = 0) (hl : offAt offs n = data.size) (hu : 4 * n + data.size < USize.size) :
    E.plainDictStr offs data n = encVs ((List.range' 0 n).map (slice offs data)) := by
  have hn := h.small
  have hU := usize_big
  have hlast := h.last
  have hs := h.size_all n 0 (by omega)
  have := plainDictStr_go h (D := 4 * n + data.size) hu (n + 1) 0 (ByteArray.replicate (4 * n + data.size) 0) .empty (by omega) (by omega)
    ⟨Buf.size_replicate _ _, by simp, by simp⟩ (by
      rw [Nat.sub_zero, somes_ents, size_encVs, List.length_map, List.length_range', hs, Nat.zero_add]; simp; omega)
  rw [ByteArray.empty_append, Nat.sub_zero, somes_ents] at this
  exact this

/-! ## O chunk gravado -/

/-- O escritor usa o dicionário `d` no chunk `[a, b)`. -/
def UsesDict (o : WriteOpts) (c : RawCol) (offs data : ByteArray) (a b : Nat) (d : E.SDictOut) : Prop :=
  o.dictionary = true ∧ E.dictStr offs data c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / 8) o.maxDictBytes = some d

theorem encodeChunk_snone {o : WriteOpts} {c : RawCol} {n : Nat} {offs data : ByteArray} (hT : Texts c n offs data) {a b : Nat} (ha : a % 8 = 0)
    (hab : a ≤ b) (hb : b ≤ n) (hd : ¬ ∃ d, UsesDict o c offs data a b d) :
    encodeChunk o c a b = encodeChunk { o with dictionary := false } c a b := by
  have hsm := hT.ok.small
  cases hdi : o.dictionary with
  | false => obtain ⟨⟩ := o; simp only at hdi; subst hdi; rfl
  | true =>
    have hd : E.dictStr offs data c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / 8) o.maxDictBytes = none := by
      cases hx : E.dictStr offs data c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / 8) o.maxDictBytes with
      | none => rfl
      | some d => exact absurd ⟨d, hdi, hx⟩ hd
    have ht : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2).foldl (· + ·) 0 =
        cnt (vbit c.valid) a (b - a) := by
      rw [Array.foldl_map, ← Array.foldl_toList, pageBounds_eq, counts_sum hT.valid hb (by omega) (by omega) (by omega) _ a 0 ha hab (by
        have := Nat.lt_div_mul_add (a := b - a) (b := max 8 (o.pageRows / 8 * 8)) (by omega)
        rw [Nat.succ_mul]; exact this), Nat.zero_add]
    unfold encodeChunk
    simp only [Id.run, hdi, hT.vals, ht, hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    rfl

/-- Como `encodeChunk_dict`, para textos. -/
theorem encodeChunk_sdict {K : Nat → Nat → Prop} (hadd : ∀ {a b c d}, K a b → K c d → K (a + c) (b + d))
    {o : WriteOpts} {c : RawCol} {n : Nat} {offs data : ByteArray} (hT : Texts c n offs data) {a b : Nat} (ha : a % 8 = 0)
    (hab : a ≤ b) (hb : b ≤ n) {sd : E.SDictOut} (hd : UsesDict o c offs data a b sd)
    (hK0 : let pg := page o 2 (sdOut sd).vals.size #[compressBody o.codec (sdOut sd).vals] (7, .struct #[(1, .i32 (sdOut sd).n), (2, .i32 0)]); K pg.2 (Pieces.size pg.1))
    (hK : ∀ x ∈ (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList,
      let m := E.countValid c.valid x.1 x.2
      let pg := dataPage o (x.2 - x.1) (x.2 - x.1 - m) 8 (E.defLevels c.valid x.1 x.2 m) (dictVals (sdOut sd) (cnt (vbit c.valid) a (x.1 - a)) m)
      K pg.2 (Pieces.size pg.1)) :
    joined (encodeChunk o c a b).pieces.toList = pagesBytes (headPage o (sdOut sd) :: dictPages o c (sdOut sd) a b) ∧
      (encodeChunk o c a b).dictLen = some (headPage o (sdOut sd)).bytes.size ∧ (encodeChunk o c a b).numValues = b - a ∧
      (encodeChunk o c a b).encodings = #[0, 3, 8] ∧ K (encodeChunk o c a b).usize (encodeChunk o c a b).size ∧
      (encodeChunk o c a b).stats = statsW (b - a - cnt (vbit c.valid) a (b - a)) (E.statsStr sd.offs sd.data sd.n) := by
  obtain ⟨hdi, hd⟩ := hd
  have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
  have hfu : b - a < ((b - a) / max 8 (o.pageRows / 8 * 8) + 1) * max 8 (o.pageRows / 8 * 8) := by
    have := Nat.lt_div_mul_add (a := b - a) hpr
    rw [Nat.succ_mul]; exact this
  have hsm := hT.ok.small
  have ht : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2).foldl (· + ·) 0 =
      cnt (vbit c.valid) a (b - a) := by
    rw [Array.foldl_map, ← Array.foldl_toList, pageBounds_eq, counts_sum hT.valid hb (by omega) (by omega) (by omega) _ a 0 ha hab hfu, Nat.zero_add]
  have hget : ∀ i (hi : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size), (pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i] =
      (a + i * max 8 (o.pageRows / 8 * 8), min b (a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8))) ∧
      a + i * max 8 (o.pageRows / 8 * 8) < b := by
    intro i hi
    have e := pageBounds_eq (max 8 (o.pageRows / 8 * 8)) a b
    have hl : i < (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / max 8 (o.pageRows / 8 * 8) + 1) a).length := by
      rw [← e, Array.length_toList]; exact hi
    have := boundsFrom_get _ _ _ hl
    rw [← Array.getElem_toList]
    simp only [e]; exact this
  have hp8 : max 8 (o.pageRows / 8 * 8) % 8 = 0 := by omega
  have hz : ∀ n, [:n].size = n := by intro n; simp [Std.Legacy.Range.size]
  have hU := usize_big
  have key : ∃ st : Pieces × Nat × Nat,
      DictLoop K o c (sdOut sd) a b (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size st ∧
      encodeChunk o c a b = { pieces := st.1, size := Pieces.size st.1, dictLen := some (headPage o (sdOut sd)).bytes.size, numValues := b - a
                              usize := st.2.1, encodings := #[0, 3, 8]
                              stats := statsW (b - a - cnt (vbit c.valid) a (b - a)) (E.statsStr sd.offs sd.data sd.n) } := by
    have hh := headPage_bytes o (sdOut sd)
    unfold encodeChunk
    simp only [Id.run, hdi, hT.vals, ht, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      Std.Legacy.Range.forIn'_eq_forIn'_range', hz]
    refine ⟨_, ?_, by rw [← hh, ← pieces_size]; rfl⟩
    refine forIn'_index (DictLoop K o c (sdOut sd) a b) _ ?_ _ ?_
    · rintro i hi ⟨out, us, k⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      have hi' : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size := by simp at hi; exact hi
      obtain ⟨g1, g2⟩ := hget i hi'
      have hcn : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
          E.countValid c.valid ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).1 ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).2 := by
        rw [getElem!_pos _ i (by simpa using hi')]; simp
      have hmem := Array.getElem_mem_toList hi'
      have hk : k = cnt (vbit c.valid) a ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i].1 - a) := by
        rw [h3 hi', g1]; congr 1; omega
      simp only [hcn]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.take_add_one, List.map_append, Array.toList_append, joined_append, h1, dataPage_bytes, hk]
        simp only [pagesBytes, List.map_append, joined_append, ByteArray.append_assoc]
        congr 2
        rw [List.getElem?_eq_getElem (by simpa using hi')]
        simp [joined, dictPage, dictVals, sdOut]
      · rw [pieces_append, hk]
        exact hadd h2 (hK _ hmem)
      · intro hi2
        obtain ⟨_, g4⟩ := hget (i + 1) hi2
        rw [Nat.succ_mul] at g4 ⊢
        rw [h3 hi', g1]
        dsimp only
        rw [show min b (a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8)) =
          a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8) by omega]
        rw [countValid_eq hT.valid (by omega) (by omega) (by rw [Nat.add_mod, Nat.mul_mod, hp8, ha]; simp) (by omega), cnt_add]
        congr 2; omega
    · refine ⟨?_, ?_, fun _ => by simp [cnt]⟩
      · simp only [List.take_zero, List.map_nil, pagesBytes, joined, ByteArray.append_empty]
        rw [← hh]; simp [sdOut]
      · have := hK0
        simp only [Nat.zero_add, Array.empty_append]
        exact this
  obtain ⟨st, ⟨k1, k2, _⟩, k3⟩ := key
  rw [k3]
  refine ⟨?_, rfl, rfl, rfl, k2, rfl⟩
  rw [k1, List.take_of_length_le (by simp)]; rfl

/-! ## Leitura -/

theorem getElem_mid {α : Type} (A B C : List α) (j : Nat) (h : j < B.length) : (A ++ B ++ C)[A.length + j]'(by simp; omega) = B[j] := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  congr 1; omega

/-- O que se sabe do dicionário de um chunk e do que o leitor fez dele. -/
structure DictPair (c : RawCol) (offs data : ByteArray) (a b : Nat) (sd : E.SDictOut) (D : Dict) (Z : Nat) : Prop where
  n : sd.n ≤ 2 ^ 26
  pick : Picks sd.offs sd.data sd.n sd.idx 0 (somes (vrows c.valid offs data a (b - a)))
  dn : D.n = sd.n
  ents : Ents D.offs D.vals D.n Z
  same : ∀ j < sd.n, slice D.offs D.vals j = slice sd.offs sd.data j

/-- Uma página de índices gravada é lida como um fragmento com as suas linhas. -/
theorem dictStr_page {o : WriteOpts} {c : RawCol} {n a b : Nat} {offs data bs : ByteArray} (hT : Texts c n offs data) (hL : ReadLimits o n bs)
    (hb : b ≤ n) (hab : b - a < 2 ^ 32) {sd : E.SDictOut} {D : Dict} {Z : Nat} (hD : DictPair c offs data a b sd D Z) {s e : Nat} {p : Page}
    (h : Sits bs (max 8 (o.pageRows / 8 * 8)) a b (dictPage o c (sdOut sd) a) (fun s e pos =>
      dataRec o (e - s) (e - s - E.countValid c.valid s e) 8 (E.defLevels c.valid s e (E.countValid c.valid s e))
        (dictVals (sdOut sd) (cnt (vbit c.valid) a (s - a)) (E.countValid c.valid s e)) pos s) s e p) :
    ∃ pb, pageBuf true bs o.codec.id p = .ok pb ∧ ∃ f, decodeStrPage true (some D) p pb = .ok f ∧ FragIs (vrows c.valid offs data s (e - s)) f := by
  have hU := usize_big
  have hpg := hL.pageRows
  have hrows := hL.rows
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, pre, suf, hbs, rfl⟩ := h
  have hP : PageSmall s e := ⟨h2, by omega⟩
  have hcv := countValid_eq hT.valid (Nat.le_of_lt h3) (show e ≤ n by omega) h2 (by omega)
  have hkm := cnt_add (vbit c.valid) a (s - a) (e - s)
  rw [show a + (s - a) = s by omega] at hkm
  have hmono := cnt_mono (vbit c.valid) a (show s - a + (e - s) ≤ b - a by omega)
  have htot := cnt_le (vbit c.valid) a (b - a)
  have hmle := cnt_le (vbit c.valid) s (e - s)
  have hlA := length_somes c.valid offs data (b - a) a
  have hlS := length_somes c.valid offs data (e - s) s
  have hlP := length_somes c.valid offs data (s - a) a
  have hP2 := hP.2
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  obtain ⟨v1, v2, v3, v4⟩ := dictVals_spec (d := sdOut sd) (k := cnt (vbit c.valid) a (s - a)) (m := cnt (vbit c.valid) s (e - s))
    (tot := cnt (vbit c.valid) a (b - a)) d1 (by omega) (by omega) (by omega) (by omega) (fun j hj => by
      have := (d2 j (by omega)).1; rw [Nat.zero_add] at this; exact this)
  obtain ⟨b1, b2, b3⟩ := bitWidth_spec (n := (sdOut sd).n) d1
  obtain ⟨pb, k1, k2⟩ := strPage_of hT hL hP h3 (show e ≤ n by omega) (enc := 8) (by rw [hcv]; exact v1) pre suf hbs
  refine ⟨pb, k1, ?_⟩
  have hsplit : somes (vrows c.valid offs data a (b - a)) = somes (vrows c.valid offs data a (s - a)) ++ somes (vrows c.valid offs data s (e - s)) ++
      somes (vrows c.valid offs data e (b - e)) := by
    rw [show b - a = (s - a) + (e - s) + (b - e) by omega, vrows_add, vrows_add, somes_append, somes_append, show a + (s - a) = s by omega,
      show a + (s - a + (e - s)) = e by omega]
  have hX : ∀ j (h : j < (somes (vrows c.valid offs data s (e - s))).length),
      (rd32 sd.idx (4 * (cnt (vbit c.valid) a (s - a) + j))).toNat < sd.n ∧
      slice sd.offs sd.data (rd32 sd.idx (4 * (cnt (vbit c.valid) a (s - a) + j))).toNat = (somes (vrows c.valid offs data s (e - s)))[j] := by
    intro j hj
    have q := d2 (cnt (vbit c.valid) a (s - a) + j) (by omega)
    rw [Nat.zero_add] at q
    refine ⟨q.1, q.2.trans ?_⟩
    have := getElem_mid (somes (vrows c.valid offs data a (s - a))) (somes (vrows c.valid offs data s (e - s))) (somes (vrows c.valid offs data e (b - e))) j hj
    rw [← this]
    simp only [← hsplit, hlP]
  refine decodeStr_dict k2 rfl d4 (bw := E.bitWidth (sdOut sd).n) (by omega) (by rw [hcv]; exact v3) (by rw [hcv]; exact v2)
    (X := fun j => (rd32 sd.idx (4 * (cnt (vbit c.valid) a (s - a) + j))).toNat) (by rw [hcv, hlS]; exact v4) (fun j hj => ?_) (fun j hj => ?_)
  · exact Nat.lt_of_lt_of_le (hX j hj).1 b1
  · obtain ⟨q1, q2⟩ := hX j hj
    exact ⟨by rw [d3]; exact q1, (d5 _ q1).trans q2⟩

/-- **Um chunk de texto, com ou sem dicionário:** o leitor acha as páginas, e os fragmentos têm as linhas gravadas. -/
theorem str_chunk {o : WriteOpts} {c : RawCol} {n : Nat} {offs data bs : ByteArray} (hT : Texts c n offs data) (hL : ReadLimits o n bs)
    (hpt : PageText o offs n) {a b : Nat} (ha : a % 8 = 0) (hab : a < b) (hb : b ≤ n) (hg : b - a < 2 ^ 32) (pre suf : ByteArray) (hpre : 0 < pre.size)
    (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) :
    ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
      ∃ fs, fragPages true (dictOf .utf8 bs ch) (pageBuf true bs ch.codec) ch.pages.toList = .ok fs ∧ FragsAre (vrows c.valid offs data a (b - a)) fs := by
  have hU := usize_big
  have hpg := hL.pageRows
  have hrows := hL.rows
  have hmd := hL.dictBytes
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
    have hvz : (encVs (entsOf sd)).size ≤ 2 ^ 30 := by rw [size_encVs, hlen, hjs]; omega
    have hent : ∀ j (h : j < (entsOf sd).length), (entsOf sd)[j] = slice sd.offs sd.data j := by
      intro j hj; simp [entsOf]
    have hdu : ∀ v ∈ entsOf sd, v.IsValidUTF8 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      rw [hent j hj]
      exact hT.somes (by omega) _ (hD.from_ j (by omega))
    have hlA := length_somes c.valid offs data (b - a) a
    have hidx : ∀ j < cnt (vbit c.valid) a (b - a), (rd32 (sdOut sd).idx (4 * j)).toNat < (sdOut sd).n := fun j hj => by
      have := (hD.pick j (by omega)).1; rw [Nat.zero_add] at this; exact this
    obtain ⟨e1, e2, _, _, _, _⟩ := encodeChunk_sdict (K := fun _ _ => True) (fun _ _ => trivial) hT ha (Nat.le_of_lt hab) hb hd trivial (fun _ _ => trivial)
    have hdz : (sdOut sd).vals.size ≤ 2 ^ 30 := by rw [hvals]; exact hvz
    have hdn' : (sdOut sd).n = sd.n := rfl
    generalize hdo : sdOut sd = d at *
    have hz : (encodeChunk o c a b).size = (pagesBytes (headPage o d :: dictPages o c d a b)).size := by
      rw [encodeChunk_size, pieces_size, e1]
    have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
    have hps : dictPages o c d a b = (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a).map
        fun x => dictPage o c d a x.1 x.2 := by
      unfold dictPages; rw [pageBounds_eq]
    rw [e1] at hbs
    have hbz : (pagesBytes (headPage o d :: dictPages o c d a b)).size < 2 ^ 64 := by
      have := hL.file60; rw [hbs] at this; simp only [ByteArray.size_append] at this; omega
    have hbody : ∀ p ∈ headPage o d :: dictPages o c d a b, p.body.size < 2 ^ 64 := by
      intro p hp
      have := size_pagesBytes_mem hp
      simp only [WPage.bytes, ByteArray.size_append] at this; omega
    have htot := cnt_le (vbit c.valid) a (b - a)
    have hfit : ∀ p ∈ headPage o d :: dictPages o c d a b, p.Fits := by
      intro p hp
      have hp2 := hbody p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by show d.vals.size < _; omega, hp2, by show d.n < _; omega⟩
      · rw [hps] at hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        obtain ⟨⟨x0, x1⟩, x2, x3⟩ := boundsFrom_P (P := fun s e => a ≤ s ∧ PageSmall s e) (I := fun s => a ≤ s ∧ s % 8 = 0) hpr
          (fun s h => ⟨by omega, by omega⟩) (fun s e h1 h2 => ⟨h1.1, h1.2, by omega⟩) _ a ⟨Nat.le_refl _, ha⟩ x hx
        have hcv := countValid_eq hT.valid (Nat.le_of_lt x2) (show x.2 ≤ n by omega) x1.1 (by omega)
        have hkm := cnt_add (vbit c.valid) a (x.1 - a) (x.2 - x.1)
        rw [show a + (x.1 - a) = x.1 by omega] at hkm
        have hmono := cnt_mono (vbit c.valid) a (show x.1 - a + (x.2 - x.1) ≤ b - a by omega)
        have hmle := cnt_le (vbit c.valid) x.1 (x.2 - x.1)
        have hv := (dictVals_spec (d := d) (k := cnt (vbit c.valid) a (x.1 - a)) (m := cnt (vbit c.valid) x.1 (x.2 - x.1))
          (tot := cnt (vbit c.valid) a (b - a)) (by omega) (by omega) (by omega) (by omega) (by have := x1.2; omega) hidx).1
        have hls := levels_small hT.valid (by omega) x1 x2 (by omega)
        unfold dictPage at hp2 ⊢
        dsimp only at hp2 ⊢
        rw [hcv] at hp2 hls ⊢
        exact dataPageOf_fits (by omega) (by omega) (by omega) (by omega) hp2
    have hrw : ∀ s e, (dictPage o c d a s e).kind.rows = e - s := fun s e => dataPageOf_rows ..
    obtain ⟨b1, b2⟩ := pageBounds_spec hpr a b
    have hpr2 : pagesRows (dictPages o c d a b) = b - a := by
      rw [← b1]; simp [pagesRows, dictPages, Function.comp_def, hrw]
    have hlive : Live (headPage o d :: dictPages o c d a b) := by
      refine ⟨?_, live_of_pos _ fun p hp => ?_⟩
      · have : pagesRows (headPage o d :: dictPages o c d a b) = 0 + pagesRows (dictPages o c d a b) := by simp [pagesRows]; rfl
        omega
      · simp only [dictPages, List.mem_map] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        have := b2 x hx
        rw [hrw]; omega
    have hh0 : 0 < (headPage o d).bytes.size := by
      have : 0 < (headPage o d).header.size := encode_pos _
      simp only [WPage.bytes, ByteArray.size_append]; omega
    have hscan := scanChunk_pages pre suf _ (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) (physOf_ne c.t (by rw [hT.type]; decide)) hfit hlive (by
        have : pagesRows (headPage o d :: dictPages o c d a b) = 0 + pagesRows (dictPages o c d a b) := by simp [pagesRows]; rfl
        omega) hz (Or.inr ⟨by simp [chunkMeta, e2], hpre, by simp [chunkMeta, e2]; exact hh0⟩)
    obtain ⟨dp, hdp⟩ : ∃ dp : DictPage, dp = { body := pre.size + (headPage o d).header.size, csize := (headPage o d).body.size
                                               usize := d.vals.size, n := d.n, enc := 0 } := ⟨_, rfl⟩
    have hbs2 : bs = (pre ++ (headPage o d).bytes) ++ pagesBytes (dictPages o c d a b) ++ suf := by
      rw [hbs]; simp [pagesBytes, joined, ByteArray.append_assoc]
    have e : bs = pre ++ (headPage o d).bytes ++ (pagesBytes (dictPages o c d a b) ++ suf) := by
      rw [hbs2]; simp only [ByteArray.append_assoc]
    obtain ⟨D, q1, q2, q3, q4⟩ := decodeDict_str (o := o) hvals (by rw [hlen, hdn']) (by omega) hvz hdu pre (pagesBytes (dictPages o c d a b) ++ suf)
      (by rw [← e]; exact hL.file) (by rw [← e]; exact hL.file60)
    rw [← e, ← hdp] at q1
    obtain ⟨recs, k1, k2⟩ := recordAll_pages (bs := bs) hpr (by omega) (dictPage o c d a)
      (fun s e pos => dataRec o (e - s) (e - s - E.countValid c.valid s e) 8 (E.defLevels c.valid s e (E.countValid c.valid s e))
        (dictVals d (cnt (vbit c.valid) a (s - a)) (E.countValid c.valid s e)) pos s)
      (some dp) (fun s e pos ps => record_dataPage ..) hrw
      (a := a) (b := b) ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a (pre ++ (headPage o d).bytes) suf #[] (Nat.le_refl _) ha (Nat.le_of_lt hab) (by
        have := Nat.lt_div_mul_add (a := b - a) hpr
        rw [Nat.succ_mul]; exact this) (by rw [← hps]; exact hbs2)
    rw [← hps] at k1
    refine ⟨{ codec := o.codec.id, dict := some dp, pages := recs }, ?_, ?_⟩
    · rw [← hbs] at hscan
      have hr : recordAll (headPage o d :: dictPages o c d a b) pre.size a none #[] =
          recordAll (dictPages o c d a b) (pre ++ (headPage o d).bytes).size a (some dp) #[] := by
        rw [ByteArray.size_append, hdp]; rfl
      rw [hscan, hr, k1]
      simp [chunkMeta]
    · have hdict : dictOf .utf8 bs { codec := o.codec.id, dict := some dp, pages := recs } = .ok (some D) := by
        unfold dictOf; simp only [q1]; rfl
      rw [hdict]
      subst hdo
      refine (frags_pages k2 (fun s e p h => Nat.le_of_lt h.1.lt) fun s e p h => dictStr_page hT hL hb hg (D := D)
        ⟨by omega, hD.pick, by rw [q2, hlen], q3, fun j hj => by rw [q4 j (by omega), hent]⟩ h).2
  · rw [encodeChunk_snone hT ha (Nat.le_of_lt hab) hb hdi] at hbs ⊢
    have hL' : ReadLimits { o with dictionary := false } n bs := ⟨hL.pageRows, hL.dictBytes, hL.rows, hL.file, hL.file60⟩
    obtain ⟨recs, k1, k2⟩ := plain_chunk (o := { o with dictionary := false }) rfl (by rw [hT.type]; decide) hT.valid hL' ha (Nat.le_of_lt hab) hb (fun s e h => by
      obtain ⟨v1, v2⟩ := plainVals_str (o := o) hT (by omega) hpt h.align h.lt (by have := h.hi; omega) h.len
      rw [v1]; exact v2) pre suf hbs
    exact ⟨_, k1, (frags_pages k2 (fun s e p h => Nat.le_of_lt h.1.lt) fun s e p h => plainStr_page (o := { o with dictionary := false }) hT hL' hpt hb h none).2⟩

end Tabulean.Parquet
