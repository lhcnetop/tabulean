import Tabulean.Proof.ParquetDictRead

/-! # Ida e volta com as opções padrão

`read_write_default`: gravar um dataframe de colunas de largura fixa, com ou sem nulos, com ou sem dicionário e com ou sem
Snappy, e ler o resultado devolve as mesmas linhas. As opções padrão do escritor estão cobertas. O escritor decide chunk a
chunk se usa o dicionário, e as duas formas podem aparecer na mesma coluna. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-! ## Um chunk -/

theorem dataPageOf_rows (o : WriteOpts) (nr nn enc : Nat) (lv vals : ByteArray) : (dataPageOf o nr nn enc lv vals).kind.rows = nr := by
  unfold dataPageOf; cases h : o.pageV2 <;> simp [PageKind.rows]

theorem dataPageOf_fits {o : WriteOpts} {nr nn enc : Nat} {lv vals : ByteArray} (h1 : nr < 2 ^ 64) (h2 : nn < 2 ^ 64) (h3 : enc < 2 ^ 64)
    (h4 : 4 + lv.size + vals.size < 2 ^ 64) (h5 : (dataPageOf o nr nn enc lv vals).body.size < 2 ^ 64) : (dataPageOf o nr nn enc lv vals).Fits := by
  refine ⟨?_, h5, ?_⟩
  · unfold dataPageOf; dsimp only; split <;> omega
  · unfold dataPageOf at h5 ⊢
    cases h : o.pageV2
    · simp only [Bool.false_eq_true, ↓reduceIte, PageKind.Fits]; exact ⟨h1, h3⟩
    · simp only [h, ↓reduceIte, PageKind.Fits, joined, ByteArray.size_append] at h5 ⊢
      exact ⟨h1, h2, h3, by omega, by omega⟩

/-- A cadeia das páginas PLAIN, em passos. -/
theorem ChainP.steps {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray} {n w : Nat} {src : ByteArray} (hC : CodecOK o n P)
    (hF : Fixed c n w src) (hbu : bs.size < USize.size) {s r : Nat} {js : List Job} (h : ChainP P o c bs s js r) :
    r ≤ n → Steps c.t (Got (vbit c.valid) src n w) s js r := by
  induction h with
  | nil s => intro _; exact .nil s
  | @cons s e r j js pre suf hse hP hb hd hp ht h ih =>
    intro hr
    have her := h.chain.le
    subst hb
    exact .cons (fun st hG => decodeStep_page hC hF pre suf hse (by omega) hP hbu hd hp ht hG) (ih hr)

/-- Um chunk sem dicionário. -/
theorem plain_steps {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {n w : Nat} {src bs : ByteArray} (hd : o.dictionary = false)
    (hC : CodecOK o n P) (hF : Fixed c n w src) (hbu : bs.size < USize.size) {a b : Nat} (ha : a % 8 = 0) (hab : a ≤ b) (hb : b ≤ n)
    (pre suf : ByteArray) (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) (par : Bool) :
    ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
      Steps c.t (Got (vbit c.valid) src n w) a (ch.pages.toList.map (chunkJob c.t par bs ch)) b := by
  have hu := usize_le
  have hn := hF.small
  obtain ⟨recs, k1, k2⟩ := scanChunk_chainP (P := P) (I := fun s => s % 8 = 0) (fun s (hs : s % 8 = 0) => by show (s + _) % 8 = 0; omega)
    hC.page hd (chunkJob c.t par bs { codec := o.codec.id, dict := none, pages := #[] }) (fun p => ⟨rfl, rfl, chunkJob_buf ..⟩)
    (fun s e h1 h2 h3 => hC.usize hF s e h1 h2 (by omega)) ha hab hbu (by omega) pre suf hbs
  exact ⟨_, k1, k2.steps hC hF hbu hb⟩

/-- **Um chunk, com ou sem dicionário:** o leitor acha as páginas e elas levam o estado da linha `a` à linha `b`. -/
theorem chunk_steps {o : WriteOpts} {c : RawCol} {n w : Nat} {src bs : ByteArray} (hF : Fixed c n w src) (hL : ReadLimits o n bs)
    {a b : Nat} (ha : a % 8 = 0) (hab : a < b) (hb : b ≤ n) (hg : b - a < 2 ^ 32) (pre suf : ByteArray) (hpre : 0 < pre.size)
    (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) (par : Bool) :
    ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
      Steps c.t (Got (vbit c.valid) src n w) a (ch.pages.toList.map (chunkJob c.t par bs ch)) b := by
  have hU := usize_big
  have hu := usize_le
  have hpg := hL.pageRows
  have hrows := hL.rows
  by_cases hdi : o.dictionary = true ∧ w ≤ 8 ∧ ∃ d, E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) = some d
  · obtain ⟨hdi, hw8, d, hd⟩ := hdi
    have hw48 : w = 4 ∨ w = 8 := by
      have h1 := hF.width; have h2 := hF.pos; subst h1; cases h : c.t <;> simp [width, h] at h2 hw8 ⊢
    have hlim : o.maxDictBytes / w ≤ 2 ^ 26 := by
      have := hL.dictBytes
      rcases hw48 with rfl | rfl <;> omega
    have hD := dictFixed_spec hw48 (fun bm h => (hF.valid bm h).2) (Nat.le_of_lt hab) (by omega) hlim hd
    have hdw : d.n * w ≤ 2 ^ 26 * 8 := Nat.mul_le_mul (Nat.le_trans hD.n hlim) (by omega)
    have hdz := hD.vsize
    have hdn := hD.n
    obtain ⟨e1, e2, e3, _, _, _⟩ := encodeChunk_dict (K := fun _ _ => True) (fun _ _ => trivial) hF ha (Nat.le_of_lt hab) hb hdi hw8 hd trivial
      (fun _ _ => trivial)
    have hz : (encodeChunk o c a b).size = (pagesBytes (headPage o d :: dictPages o c d a b)).size := by
      rw [encodeChunk_size, pieces_size, e1]
    have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
    have hps : dictPages o c d a b = (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a).map
        fun x => dictPage o c d a x.1 x.2 := by
      unfold dictPages; rw [pageBounds_eq]
    rw [e1] at hbs
    have hbz : (pagesBytes (headPage o d :: dictPages o c d a b)).size < 2 ^ 64 := by
      have := hL.file; rw [hbs] at this; simp only [ByteArray.size_append] at this; omega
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
        have hcv := countValid_eq hF.valid (Nat.le_of_lt x2) (show x.2 ≤ n by omega) x1.1 (by omega)
        have hkm := cnt_add (vbit c.valid) a (x.1 - a) (x.2 - x.1)
        rw [show a + (x.1 - a) = x.1 by omega] at hkm
        have hmono := cnt_mono (vbit c.valid) a (show x.1 - a + (x.2 - x.1) ≤ b - a by omega)
        have hmle := cnt_le (vbit c.valid) x.1 (x.2 - x.1)
        have hv := (dictVals_spec (d := d) (k := cnt (vbit c.valid) a (x.1 - a)) (m := cnt (vbit c.valid) x.1 (x.2 - x.1))
          (tot := cnt (vbit c.valid) a (b - a)) (by omega) (by omega) (by omega) (by omega) (by have := x1.2; omega) hD.idx).1
        have hls := (sizes_small hF x1 x2 (by omega)).1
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
    have hscan := scanChunk_pages pre suf _ (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) (physOf_ne c.t (prim_ne_of_width (hF.width ▸ hw8))) hfit hlive (by
        have : pagesRows (headPage o d :: dictPages o c d a b) = 0 + pagesRows (dictPages o c d a b) := by simp [pagesRows]; rfl
        omega) hz (Or.inr ⟨by simp [chunkMeta, e2], hpre, by simp [chunkMeta, e2]; exact hh0⟩)
    obtain ⟨dp, hdp⟩ : ∃ dp : DictPage, dp = { body := pre.size + (headPage o d).header.size, csize := (headPage o d).body.size
                                               usize := d.vals.size, n := d.n, enc := 0 } := ⟨_, rfl⟩
    have hbs2 : bs = (pre ++ (headPage o d).bytes) ++ pagesBytes (dictPages o c d a b) ++ suf := by
      rw [hbs]; simp [pagesBytes, joined, ByteArray.append_assoc]
    have hdict : ∀ pg, (chunkJob c.t par bs { codec := o.codec.id, dict := some dp, pages := #[] } pg).1.get = .ok (some ⟨d.vals, .empty, d.n⟩) := by
      intro pg
      refine (spawnIf_get _ _).trans ?_
      have e : bs = pre ++ (headPage o d).bytes ++ (pagesBytes (dictPages o c d a b) ++ suf) := by
        rw [hbs2]; simp only [ByteArray.append_assoc]
      have := decodeDict_head (o := o) hF.width hF.pos hdz (by omega) pre (pagesBytes (dictPages o c d a b) ++ suf) (by rw [← e]; exact hL.file)
      rw [← e, ← hdp] at this
      simp only [this]; rfl
    obtain ⟨recs, k1, k2⟩ := recordAll_steps (t := c.t) (G := Got (vbit c.valid) src n w) (bs := bs) hpr (by omega) (dictPage o c d a)
      (fun s e pos => dataRec o (e - s) (e - s - E.countValid c.valid s e) 8 (E.defLevels c.valid s e (E.countValid c.valid s e))
        (dictVals d (cnt (vbit c.valid) a (s - a)) (E.countValid c.valid s e)) pos s)
      (chunkJob c.t par bs { codec := o.codec.id, dict := some dp, pages := #[] }) (some dp) (fun s e pos ps => record_dataPage ..) hrw
      (a := a) (b := b) (fun s e pre' suf' h1 h2 h3 h4 h5 h6 st hG =>
        decodeStep_dict hF hL hg hb hw8 hD pre' suf' h1 h2 h3 h4 h5 h6 (hdict _) rfl (chunkJob_buf ..) hG)
      ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a (pre ++ (headPage o d).bytes) suf #[] (Nat.le_refl _) ha (Nat.le_of_lt hab) (by
        have := Nat.lt_div_mul_add (a := b - a) hpr
        rw [Nat.succ_mul]; exact this) (by rw [← hps]; exact hbs2)
    rw [← hps] at k1
    refine ⟨{ codec := o.codec.id, dict := some dp, pages := recs }, ?_, k2⟩
    rw [← hbs] at hscan
    have hr : recordAll (headPage o d :: dictPages o c d a b) pre.size a none #[] =
        recordAll (dictPages o c d a b) (pre ++ (headPage o d).bytes).size a (some dp) #[] := by
      rw [ByteArray.size_append, hdp]; rfl
    rw [hscan, hr, k1]
    simp [chunkMeta]
  · have he := encodeChunk_none hF ha (Nat.le_of_lt hab) hb (fun h h8 => by
      cases hx : E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) with
      | none => rfl
      | some d => exact absurd ⟨h, h8, d, hx⟩ hdi)
    rw [he] at hbs ⊢
    by_cases hc : o.codec = .uncompressed
    · exact plain_steps (o := { o with dictionary := false }) rfl (codecOK_plain n hc (by dsimp only; omega)) hF hL.file ha (Nat.le_of_lt hab) hb pre suf hbs par
    · exact plain_steps (o := { o with dictionary := false }) rfl (codecOK_packed n hc hpg) hF hL.file ha (Nat.le_of_lt hab) hb pre suf hbs par

/-! ## A coluna -/

/-- O laço de `columnTask` sobre os row groups junta os passos dos chunks. `Q` diz, de cada chunk, o que o leitor tira dele. -/
theorem groups_steps {t : DType} {G : Nat → ColState → Prop} {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {bs : ByteArray}
    (hcols : cols.toList = l1 ++ c :: l2) (hne : ∀ x ∈ l1, x.name ≠ c.name) (mk : Chunk → Page → Job) {pr n : Nat} (hpr : 0 < pr) (hp8 : pr % 8 = 0)
    (hS : ∀ (a b : Nat) (pre suf : ByteArray), a % 8 = 0 → a < b → b ≤ n → b ≤ a + pr → 0 < pre.size →
      bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf →
      ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧ Steps t G a (ch.pages.toList.map (mk ch)) b)
    {F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat))}
    (hF : ∀ rows cms jobs row cm ch, cms.find? (·.name == c.name) = some cm → scanChunk bs cm row rows = .ok ch →
      F (rows, cms) (jobs, row) = .ok (.yield (jobs ++ ch.pages.map (mk ch), row + rows))) :
    ∀ (f s : Nat) (pre suf : ByteArray) (jobs : Array Job), 0 < pre.size → s % 8 = 0 → s ≤ n → n - s < f * pr →
      let l := (boundsFrom pr n f s).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2)
      bs = pre ++ joined (l.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf →
      Steps t G 0 jobs.toList s →
      ∃ jobs', forIn (groupSpec cols o.codec l pre.size) (jobs, s) F = .ok (jobs', n) ∧ Steps t G 0 jobs'.toList n := by
  intro f
  induction f with
  | zero => intro s pre suf jobs _ _ _ h; omega
  | succ f ih =>
    intro s pre suf jobs hp0 hs0 hsn h l hbs hch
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
      obtain ⟨ch, k1, k2⟩ := hS s e (pre ++ joined (groupPieces o s e l1)) (joined (groupPieces o s e l2) ++
          (joined (rest.flatMap fun x => groupPieces o x.1.1 x.1.2 cols.toList) ++ suf)) hs0 (by omega) (by omega) (by omega)
          (by rw [ByteArray.size_append]; omega) (by rw [hbs', hsplit]; simp [ByteArray.append_assoc])
      rw [ByteArray.size_append] at k1
      have hstep := hF (e - s) (chunkSpec o.codec (cols.zip (cols.map fun c => encodeChunk o c s e)).toList pre.size).toArray
        jobs s _ ch (by rw [List.find?_toArray, hzip]; exact hfind) k1
      rw [show s + (e - s) = e by omega] at hstep
      have hch' : Steps t G 0 (jobs ++ ch.pages.map (mk ch)).toList e := by
        rw [Array.toList_append, Array.toList_map]; exact hch.append k2
      have hgo : ∃ jobs', forIn (groupSpec cols o.codec rest (pre ++ joined (groupPieces o s e cols.toList)).size)
          (jobs ++ ch.pages.map (mk ch), e) F = .ok (jobs', n) ∧ Steps t G 0 jobs'.toList n := by
        by_cases hle : s + pr ≤ n
        · have : e = s + pr := by omega
          subst this
          have := ih (s + pr) (pre ++ joined (groupPieces o s (s + pr) cols.toList)) suf (jobs ++ ch.pages.map (mk ch))
            (by rw [ByteArray.size_append]; omega) (by omega) hle (by omega)
          rw [← hrest] at this
          exact this (by rw [hbs']; simp [ByteArray.append_assoc]) hch'
        · have h0 : boundsFrom pr n f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < n by omega]
          have : e = n := by omega
          rw [hrest, h0]
          exact ⟨jobs ++ ch.pages.map (mk ch), by rw [this]; rfl, by rw [← this]; exact hch'⟩
      obtain ⟨jobs', g1, g2⟩ := hgo
      refine ⟨jobs', ?_, g2⟩
      rw [hl]
      simp only [groupSpec]
      rw [List.forIn_cons, hstep, hgz]
      rw [ByteArray.size_append] at g1
      exact g1
    · have : s = n := by omega
      subst this
      have : l = [] := by simp [l, boundsFrom]
      rw [this]
      exact ⟨jobs, rfl, hch⟩

/-- **Uma coluna de largura fixa volta, com ou sem dicionário:** a tarefa devolve a validade, os valores das linhas válidas
e a contagem de nulos da coluna gravada. -/
theorem columnTask_steps {o : WriteOpts} {cols : Array RawCol} {n : Nat} {bs : ByteArray} (hL : ReadLimits o n bs) (hrg : o.rowGroupRows ≤ 2 ^ 31)
    (tail : ByteArray) (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf)
    (par : Bool) : ColsRead o cols n bs fm par := by
  intro c l1 l2 w src hcols h1 h2 hF
  have hun : (c.t == .utf8) = false := by
    have := hF.width; have := hF.pos; cases h : c.t <;> simp_all [width]
  have hbo : (c.t == .bool) = false := by
    have := hF.width; have := hF.pos; cases h : c.t <;> simp_all [width]
  have hpr : 0 < max 8 (o.rowGroupRows / 8 * 8) := by omega
  have hlay : layoutOf cols n o = (boundsFrom (max 8 (o.rowGroupRows / 8 * 8)) n
      ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2) := by
    unfold layoutOf groupsOf; rw [pageBounds_eq]
  unfold columnTask
  rw [checkColumn_leafOf hfm hcols h1 h2]
  simp only [List.forIn_toArray]
  have hL := fun F hF' => groups_steps (t := c.t) (G := Got (vbit c.valid) src n w) (o := o) (cols := cols) (c := c) (l1 := l1) (l2 := l2) (bs := bs)
    hcols h1 (chunkJob c.t par bs) (n := n) hpr (by omega) (fun a b pre suf g1 g2 g3 g4 g5 g6 => chunk_steps hF hL g1 g2 g3 (by omega) pre suf g5 g6 par)
    (F := F) hF' ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0 magic tail #[] (by rw [size_magic]; omega) rfl (by omega) (by
      have := Nat.lt_div_mul_add (a := n - 0) hpr
      rw [Nat.succ_mul]; exact this) (by
        rw [hbs, ← hlay]; congr 3
        unfold allPieces chunksOf layoutOf groupPieces
        simp [List.flatMap_map]) (.nil 0)
  simp only [← hlay, size_magic] at hL
  have hL' : ∀ F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat)), _ →
      ∃ a, forIn (groupSpec cols o.codec (layoutOf cols n o) 4) (#[], 0) F = .ok a ∧ Steps c.t (Got (vbit c.valid) src n w) 0 a.1.toList n :=
    fun F hF => let ⟨jobs, j1, j2⟩ := hL F hF; ⟨(jobs, n), j1, j2⟩
  refine bind_ok (Q := fun a => a = leafOf c) ⟨_, rfl, rfl⟩ ?_
  rintro _ rfl
  refine bind_ok (Q := fun a => Steps c.t (Got (vbit c.valid) src n w) 0 a.1.toList n) (hL' _ ?_) ?_
  · intro rows cms jobs row cm ch hf hs
    have ok_bind : ∀ {α β : Type} (x : α) (g : α → Except String β), (Except.ok x >>= g) = g x := fun _ _ => rfl
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [hf, hs, ok_bind, hr]
    rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl]
    exact congrArg (fun x => Except.ok (ForInStep.yield (x, row + rows))) (foldl_push_map ch.pages (chunkJob c.t par bs ch) jobs)
  · rintro ⟨jobs, row⟩ hch
    refine ⟨_, rfl, ?_⟩
    obtain ⟨st, f1, f2⟩ := hch.run _ (got_init hF.width _)
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [initState] at f1
    refine ⟨st, f2, ?_⟩
    have f1' : (forIn jobs.toList ({ vals := ByteArray.replicate (n * width c.t) 0, valid := ByteArray.replicate ((n + 7) / 8) 0, nulls := 0 } : ColState)
        fun j st => (do
          let d ← j.1.get
          let pb ← j.2.2.get
          let st ← decodeInto c.t true d j.2.1 pb j.2.1.row st
          pure (ForInStep.yield st) : Except String (ForInStep ColState))) = .ok st := f1
    rw [Array.forIn_toList] at f1'
    have hge : ¬ (n * width c.t ≥ USize.size) := by rw [hF.width]; have := hF.wide; omega
    simp only [hun, hbo, hr, Bool.false_eq_true, ↓reduceIte, f1', hge]
    split
    · apply mapList_get
      intro _
      simp only [bind, Except.bind]; rfl
    · simp only [bind, Except.bind]; rfl

/-! ## O rodapé -/

/-- Em qualquer codec, o tamanho descomprimido de uma página não passa de 64 vezes o gravado. -/
theorem dataPage_usize64 {o : WriteOpts} (nr nn enc : Nat) {lv vals : ByteArray} (h1 : lv.size ≤ 2 ^ 24 + 16) (h2 : vals.size ≤ 2 ^ 30) :
    (dataPage o nr nn enc lv vals).2 ≤ 64 * Pieces.size (dataPage o nr nn enc lv vals).1 := by
  by_cases hc : o.codec = .uncompressed
  · rw [dataPage_usize hc]; omega
  · exact dataPage_usize_packed hc _ _ _ h1 h2

/-- Os metadados de um chunk, com ou sem dicionário, cabem no formato. -/
theorem chunk_limits {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hF : Fixed c n w src) (hpg : o.pageRows ≤ 2 ^ 26)
    (hmd : o.maxDictBytes ≤ 2 ^ 28) (hrows : n * 8 + 64 < USize.size) {a b : Nat} (ha : a % 8 = 0) (hab : a < b) (hb : b ≤ n) (hg : b - a < 2 ^ 32) :
    (encodeChunk o c a b).usize ≤ 64 * (encodeChunk o c a b).size ∧ ChunkOK (encodeChunk o c a b) := by
  have hu := usize_le
  have hU := usize_big
  have hb3 := fun x hx => boundsFrom_P (P := fun s e => a ≤ s ∧ PageSmall s e) (I := fun s => a ≤ s ∧ s % 8 = 0) (b := b)
    (pr := max 8 (o.pageRows / 8 * 8)) (by omega) (fun s h => ⟨by omega, by omega⟩) (fun s e h1 h2 => ⟨h1.1, h1.2, by omega⟩)
    ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a ⟨Nat.le_refl _, ha⟩ x hx
  by_cases hdi : o.dictionary = true ∧ w ≤ 8 ∧ ∃ d, E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) = some d
  · obtain ⟨hdi, hw8, d, hd⟩ := hdi
    have hw48 : w = 4 ∨ w = 8 := by
      have h1 := hF.width; have h2 := hF.pos; subst h1; cases h : c.t <;> simp [width, h] at h2 hw8 ⊢
    have hlim : o.maxDictBytes / w ≤ 2 ^ 26 := by rcases hw48 with rfl | rfl <;> omega
    have hD := dictFixed_spec hw48 (fun bm h => (hF.valid bm h).2) (Nat.le_of_lt hab) (by omega) hlim hd
    have hdw : d.n * w ≤ 2 ^ 26 * 8 := Nat.mul_le_mul (Nat.le_trans hD.n hlim) (by omega)
    have hdz := hD.vsize
    have hdn := hD.n
    have htot := cnt_le (vbit c.valid) a (b - a)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := encodeChunk_dict (K := fun u z => u ≤ 64 * z) (fun h1 h2 => by omega) hF ha (Nat.le_of_lt hab) hb hdi hw8 hd
      (page_usize_le _ _ _ (by
        simp only [pieces_size, joined, ByteArray.append_empty]
        exact body_ratio _ (by omega)))
      (fun x hx => by
        rw [pageBounds_eq] at hx
        obtain ⟨⟨x0, x1⟩, x2, x3⟩ := hb3 x hx
        have hcv := countValid_eq hF.valid (Nat.le_of_lt x2) (show x.2 ≤ n by omega) x1.1 (by omega)
        have hkm := cnt_add (vbit c.valid) a (x.1 - a) (x.2 - x.1)
        rw [show a + (x.1 - a) = x.1 by omega] at hkm
        have hmono := cnt_mono (vbit c.valid) a (show x.1 - a + (x.2 - x.1) ≤ b - a by omega)
        have hmle := cnt_le (vbit c.valid) x.1 (x.2 - x.1)
        have hv := (dictVals_spec (d := d) (k := cnt (vbit c.valid) a (x.1 - a)) (m := cnt (vbit c.valid) x.1 (x.2 - x.1))
          (tot := cnt (vbit c.valid) a (b - a)) (by omega) (by omega) (by omega) (by omega) (by have := x1.2; omega) hD.idx).1
        have hls := (sizes_small hF x1 x2 (by omega)).1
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
      exact wf_statsW (by omega) (fun x he => by have := statsFixed_small _ _ _ x he; omega)
  · have he := encodeChunk_none hF ha (Nat.le_of_lt hab) hb (fun h h8 => by
      cases hx : E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) with
      | none => rfl
      | some d => exact absurd ⟨h, h8, d, hx⟩ hdi)
    rw [he]
    obtain ⟨k1, nulls, mm, m1, m2, m3⟩ := encodeChunk_limitsK (K := fun u z => u ≤ 64 * z) (o := { o with dictionary := false }) (Nat.le_refl _)
      (fun h1 h2 => by omega) rfl hF.vals a b (by
        intro x hx nn
        rw [pageBounds_eq] at hx
        obtain ⟨⟨x0, x1⟩, x2, x3⟩ := hb3 x hx
        obtain ⟨h1, h2⟩ := sizes_small hF x1 x2 (by omega)
        exact dataPage_usize64 _ _ _ h1 h2)
    refine ⟨k1, chunkOK_plain rfl c a b (by omega) ?_⟩
    rw [m3]
    exact wf_statsW (by omega) (fun x he => by have := m2 x he; omega)

/-! ## Ida e volta -/

/-- O que a ida e volta supõe, em qualquer combinação de opções: schema só com colunas de largura fixa (int32, int64, float32,
float64 e timestamp), com ou sem nulos, nomes diferentes, e tamanhos que cabem no formato e na memória. As opções padrão
cumprem os três primeiros limites (2¹⁷ linhas por página, 2²⁰ por row group e 2²⁰ bytes de dicionário). -/
structure WritableOpts {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  pageRows : o.pageRows ≤ 2 ^ 26
  rowGroupRows : o.rowGroupRows ≤ 2 ^ 31
  dictBytes : o.maxDictBytes ≤ 2 ^ 28
  names : σ.Distinct
  cols : ∀ p ∈ σ, 0 < width p.2
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  rows : df.nrows * 16 + 64 < USize.size
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o < USize.size
  total : fileSize df o < 2 ^ 58

theorem footerFits_of_opts {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (h : WritableOpts df o) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  have hrg := h.rowGroupRows
  have key : ∀ x ∈ (groupsOf df.nrows o).toList, ∀ c ∈ (rawCols df.cols #[]).toList,
      (encodeChunk o c x.1 x.2).usize ≤ 64 * (encodeChunk o c x.1 x.2).size ∧ ChunkOK (encodeChunk o c x.1 x.2) := by
    intro x hx c hc
    unfold groupsOf at hx
    rw [pageBounds_eq] at hx
    obtain ⟨⟨y1, y4⟩, y2, y3⟩ := boundsFrom_P (P := fun s e => s % 8 = 0 ∧ e - s < 2 ^ 32) (I := fun s => s % 8 = 0) (by omega) (fun s h => by omega)
      (fun s e h1 h2 => ⟨h1, by omega⟩) _ 0 rfl x hx
    rw [rawCols_eq, List.nil_append] at hc
    obtain ⟨w, src, hF⟩ := fixed_list _ h.cols (by have := h.rows; omega) c hc
    exact chunk_limits hF h.pageRows h.dictBytes (by have := h.rows; omega) y1 y2 y3 y4
  refine footerFits_of_chunks (fun x hx => ?_) (fun x hx c hc => (key x hx c hc).2) h.ncols h.nameSize h.footer h.file
  have hle := chunksSize_le df o x hx
  have ht := h.total
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hk : chunksUsize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList ≤
      64 * chunksSize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList := by
    unfold chunksUsize chunksSize
    rw [Array.toList_zip, Array.toList_map, zip_map_self]
    refine sum_le_mul _ _ _ _ fun z hz => ?_
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hz
    exact (key y hy c hcm).1
  dsimp only at hle ⊢; omega

/-- **Ida e volta em qualquer opção do escritor:** gravar um dataframe de colunas de largura fixa, com ou sem nulos, com ou sem
dicionário, com ou sem Snappy, em páginas V1 ou V2, e ler o resultado, com ou sem paralelismo, devolve as mesmas linhas, na
mesma ordem. -/
theorem read_write_opts {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WritableOpts df o) (parallel : Bool := true) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows :=
  read_write_cols df o parallel (fun tail bs _ hbs hz hfm =>
    columnTask_steps ⟨h.pageRows, h.dictBytes, h.rows, by rw [hz]; exact h.file, by have := h.total; omega⟩ h.rowGroupRows tail hbs hfm parallel)
    (footerFits_of_opts h) h.names h.cols (by have := h.rows; omega)

/-- **Ida e volta com as opções padrão** (dicionário e Snappy): só sobram hipóteses sobre os nomes, os tipos e os tamanhos. -/
theorem read_write_default {σ : Schema} (df : DataFrame σ) (names : σ.Distinct) (cols : ∀ p ∈ σ, 0 < width p.2)
    (ncols : σ.length + 1 < 2 ^ 64) (nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64) (rows : df.nrows * 16 + 64 < USize.size)
    (footer : footerSize df {} < 2 ^ 32) (file : fileSize df {} < USize.size) (total : fileSize df {} < 2 ^ 58) :
    ∃ bs df', writeBytes df = .ok bs ∧ readBytes σ bs = .ok df' ∧ df'.toRows = df.toRows :=
  read_write_opts df {} ⟨by decide, by decide, by decide, names, cols, ncols, nameSize, rows, footer, file, total⟩

end Tabulean.Parquet
