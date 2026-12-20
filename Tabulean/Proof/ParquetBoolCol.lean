import Tabulean.Proof.ParquetPages

/-! # Ida e volta de uma coluna de booleanos

`columnTask_bits`: a tarefa de leitura de uma coluna de booleanos gravada devolve a validade e os bits das linhas válidas. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-- Uma coluna de booleanos de `n` linhas, com ou sem bitmap. -/
structure Bits (c : RawCol) (n : Nat) (src : ByteArray) : Prop where
  type : c.t = .bool
  valid : ValidOK c.valid n
  vals : c.vals = .bits src
  size : src.size = (n + 7) / 8

theorem bits_vals {c : RawCol} {n : Nat} {src : ByteArray} (hF : Bits c n src) (s e k : Nat) :
    plainVals c s e k = E.compactBits src c.valid s e k := by
  unfold plainVals; rw [hF.vals]

theorem bits_small {c : RawCol} {n : Nat} {src : ByteArray} (hF : Bits c n src) (hn : n * 8 + 64 < USize.size) {s e : Nat} (hP : PageSmall s e)
    (hse : s < e) (hen : e ≤ n) : (plainVals c s e (E.countValid c.valid s e)).size = (cnt (vbit c.valid) s (e - s) + 7) / 8 ∧
      (plainVals c s e (E.countValid c.valid s e)).size ≤ 2 ^ 25 := by
  have hcv := countValid_eq hF.valid (Nat.le_of_lt hse) hen hP.1 (by omega)
  have hsz := hF.size
  have := (compactBits_page (valid := c.valid) (src := src) (a := s) (b := e) (fun bm h => (hF.valid bm h).2) (by omega)
    (Nat.le_of_lt hse) (by omega)).1
  have hc := cnt_le (vbit c.valid) s (e - s)
  have := hP.2
  rw [bits_vals hF, hcv]
  omega

/-- Uma página gravada leva o estado de `s` a `e`. -/
theorem decodeStep_bits {o : WriteOpts} {c : RawCol} {n a b : Nat} {src bs : ByteArray} (hF : Bits c n src) (hL : ReadLimits o n bs)
    (hf8 : bs.size * 8 < USize.size) (hb : b ≤ n) {s e : Nat} {p : Page}
    (h : Sits bs (max 8 (o.pageRows / 8 * 8)) a b (plainPage o c) (plainAt o c) s e p) {j : Job} {d : Option Dict} (hd : j.1.get = .ok d)
    (hj : j.2.1 = p) (hp : j.2.2.get = pageBuf true bs o.codec.id p) {st : ColState} (hG : GotB (vbit c.valid) src n s st) :
    ∃ st', decodeStep .bool j st = .ok (.yield st') ∧ GotB (vbit c.valid) src n e st' := by
  have hU := usize_big
  have hpg := hL.pageRows
  have hrows := hL.rows
  have hsz := hF.size
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, pre, suf, hbs, hpe⟩ := h
  have hP : PageSmall s e := ⟨h2, by omega⟩
  have hcv := countValid_eq hF.valid (Nat.le_of_lt h3) (show e ≤ n by omega) h2 (by omega)
  obtain ⟨v1, v2⟩ := bits_small hF (by omega) hP h3 (by omega)
  have hls := levels_small hF.valid (by omega) hP h3 (by omega)
  have v3 := (compactBits_page (valid := c.valid) (src := src) (a := s) (b := e) (fun bm h => (hF.valid bm h).2) (by omega)
    (Nat.le_of_lt h3) (by omega)).2
  change bs = pre ++ (dataPageOf o _ _ 0 _ (plainVals c s e _)).bytes ++ suf at hbs
  unfold plainAt at hpe
  dsimp only at hpe
  rw [← hcv, ← bits_vals hF] at v3
  obtain ⟨pb, e2, hloc, _⟩ := pageBuf_data o (e - s) (e - s - E.countValid c.valid s e) 0 pre suf s (by rw [← hbs]; exact hL.file)
    (show (E.defLevels c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 29 by omega)
    (show (plainVals c s e (E.countValid c.valid s e)).size ≤ 2 ^ 30 by omega)
  have hvb := pageBuf_vb o _ _ 0 pre suf s (by rw [← hbs]; exact hL.file) (by omega) (by omega) e2
  rw [← hbs, ← hpe, ← hp] at e2
  rw [← hbs] at hvb
  have hlv := fun (lb : ByteArray) (ls : Nat) (h : lb.size < USize.size) =>
    defLevels_page (b := lb) (p := ls) hF.valid h3 (show e ≤ n by omega) h2 (by omega) h
  dsimp only at hlv
  rw [← hcv] at hlv
  generalize plainVals c s e (E.countValid c.valid s e) = V at *
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hloc
  obtain ⟨pv, k1, k2⟩ := hlv pb.lb pb.ls x1 (by omega) x7
  rw [← x3] at k1
  obtain ⟨st', g1, g2⟩ := decodeInto_bits (p := vbit c.valid) (src := src) (pv := pv) h3 (show e ≤ n by omega) h2 (by omega) j.2.1 pb st d
    (by rw [hj, hpe]; rfl) (by rw [hj, hpe]; rfl) x2 (by omega) (by rw [← hcv]; exact k1) (by rw [← hcv]; exact k2) (by rw [x4, v1]) x6 (by
      intro i i1 i2 i3
      rw [← v3 i i1 i2 i3]
      have := cnt_mono (vbit c.valid) s (show i + 1 - s ≤ e - s by omega)
      rw [cnt_succ _ i1, i3, ite_eq_left rfl] at this
      refine bitAt_congr ?_ (by omega)
      rw [show (8 * pb.vs + cnt (vbit c.valid) s (i - s)) / 8 = pb.vs + cnt (vbit c.valid) s (i - s) / 8 by omega]
      exact x8 _ (by omega)) hG
  refine ⟨st', ?_, g2⟩
  have hrow : j.2.1.row = s := by rw [hj, hpe]; rfl
  unfold decodeStep
  rw [hd, e2, hrow]
  simp only [bind, Except.bind]
  rw [g1]; rfl

/-- Colunas de booleanos não usam dicionário. -/
theorem encodeChunk_bits {o : WriteOpts} {c : RawCol} {src : ByteArray} (hv : c.vals = .bits src) (a b : Nat) :
    encodeChunk o c a b = encodeChunk { o with dictionary := false } c a b := by
  unfold encodeChunk
  simp only [Id.run, hv, ite_self, Bool.not_false, ↓reduceIte]
  rfl

theorem chunk_bits {o : WriteOpts} {c : RawCol} {n : Nat} {src bs : ByteArray} (hF : Bits c n src) (hL : ReadLimits o n bs)
    (hf8 : bs.size * 8 < USize.size) {a b : Nat} (ha : a % 8 = 0) (hab : a < b) (hb : b ≤ n) (pre suf : ByteArray)
    (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) (par : Bool) :
    ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
      Steps .bool (GotB (vbit c.valid) src n) a (ch.pages.toList.map (chunkJob .bool par bs ch)) b := by
  have hpg := hL.pageRows
  have hrows := hL.rows
  rw [encodeChunk_bits hF.vals] at hbs ⊢
  have hL' : ReadLimits { o with dictionary := false } n bs := ⟨hL.pageRows, hL.dictBytes, hL.rows, hL.file, hL.file60⟩
  obtain ⟨recs, k1, k2⟩ := plain_chunk (o := { o with dictionary := false }) rfl (by rw [hF.type]; decide) hF.valid hL' ha (Nat.le_of_lt hab) hb (fun s e h => by
    have hl := h.len; have hh := h.hi
    have := (bits_small hF (by omega) (s := s) (e := e) ⟨h.align, by dsimp only at hl; omega⟩ h.lt (by omega)).2
    omega) pre suf hbs
  exact ⟨_, k1, k2.steps fun s e p h st hG => decodeStep_bits hF hL' hf8 hb h rfl rfl (chunkJob_buf ..) hG⟩

/-! ## A coluna -/

/-- **A tarefa de uma coluna que não é de texto:** se as páginas de cada chunk levam `G a` a `G b`, o estado final cumpre `G n`. -/
theorem columnTask_run {t : DType} (ht : t ≠ .utf8) (h128 : t.prim ≠ .int128) {G : Nat → ColState → Prop} {o : WriteOpts} {cols : Array RawCol} {c : RawCol}
    {l1 l2 : List RawCol} {n : Nat} {bs : ByteArray} (hct : c.t = t) (hnw : n * width t < USize.size) (hrg : o.rowGroupRows ≤ 2 ^ 31) (tail : ByteArray)
    (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf) (par : Bool)
    (hcols : cols.toList = l1 ++ c :: l2) (h1 : ∀ x ∈ l1, x.name ≠ c.name) (h2 : ∀ x ∈ l2, x.name ≠ c.name)
    (hS : ∀ (a b : Nat) (pre suf : ByteArray), a % 8 = 0 → a < b → b ≤ n → b - a < 2 ^ 32 → 0 < pre.size →
      bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf →
      ∃ ch, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok ch ∧
        Steps t G a (ch.pages.toList.map (chunkJob t par bs ch)) b) (h0 : G 0 (emptyState t true n)) :
    ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par c.name t = .ok tk ∧
      ∃ st, G n st ∧ tk.get = .ok (bufsOf st) := by
  have hun : (t == .utf8) = false := by cases t <;> first | rfl | exact absurd rfl ht
  have hpr : 0 < max 8 (o.rowGroupRows / 8 * 8) := by omega
  have hlay : layoutOf cols n o = (boundsFrom (max 8 (o.rowGroupRows / 8 * 8)) n
      ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0).map fun x => (x, cols.map fun c => encodeChunk o c x.1 x.2) := by
    unfold layoutOf groupsOf; rw [pageBounds_eq]
  have hck := checkColumn_leafOf hfm hcols h1 h2
  rw [hct] at hck
  unfold columnTask
  rw [hck]
  simp only [List.forIn_toArray]
  have hL := fun F hF' => groups_steps (t := t) (G := G) (o := o) (cols := cols) (c := c) (l1 := l1) (l2 := l2) (bs := bs)
    hcols h1 (chunkJob t par bs) (n := n) hpr (by omega) (fun a b pre suf g1 g2 g3 g4 g5 g6 => hS a b pre suf g1 g2 g3 (by omega) g5 g6)
    (F := F) hF' ((n - 0) / (max 8 (o.rowGroupRows / 8 * 8)) + 1) 0 magic tail #[] (by rw [size_magic]; omega) rfl (by omega) (by
      have := Nat.lt_div_mul_add (a := n - 0) hpr
      rw [Nat.succ_mul]; exact this) (by
        rw [hbs, ← hlay]; congr 3
        unfold allPieces chunksOf layoutOf groupPieces
        simp [List.flatMap_map]) (.nil 0)
  simp only [← hlay, size_magic] at hL
  have hL' : ∀ F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat)), _ →
      ∃ a, forIn (groupSpec cols o.codec (layoutOf cols n o) 4) (#[], 0) F = .ok a ∧ Steps t G 0 a.1.toList n :=
    fun F hF => let ⟨jobs, j1, j2⟩ := hL F hF; ⟨(jobs, n), j1, j2⟩
  refine bind_ok (Q := fun a => a = leafOf c) ⟨_, rfl, rfl⟩ ?_
  rintro _ rfl
  refine bind_ok (Q := fun a => Steps t G 0 a.1.toList n) (hL' _ ?_) ?_
  · intro rows cms jobs row cm ch hf hs
    have ok_bind : ∀ {α β : Type} (x : α) (g : α → Except String β), (Except.ok x >>= g) = g x := fun _ _ => rfl
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [hf, hs, ok_bind, hr]
    rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl]
    exact congrArg (fun x => Except.ok (ForInStep.yield (x, row + rows))) (foldl_push_map ch.pages (chunkJob t par bs ch) jobs)
  · rintro ⟨jobs, row⟩ hch
    refine ⟨_, rfl, ?_⟩
    obtain ⟨st, f1, f2⟩ := hch.run _ h0
    have hr : ((leafOf c).rep == 1) = true := rfl
    simp only [emptyState, ↓reduceIte] at f1
    refine ⟨st, f2, ?_⟩
    have f1' : (forIn jobs.toList ({ vals := ByteArray.replicate (if t == .bool then (n + 7) / 8 else n * width t) 0, valid := ByteArray.replicate ((n + 7) / 8) 0, nulls := 0 } : ColState)
        fun j st => (do
          let d ← j.1.get
          let pb ← j.2.2.get
          let st ← decodeInto t true d j.2.1 pb j.2.1.row st
          pure (ForInStep.yield st) : Except String (ForInStep ColState))) = .ok st := f1
    rw [Array.forIn_toList] at f1'
    have hge : ¬ (n * width t ≥ USize.size) := by omega
    simp only [hun, hr, Bool.false_eq_true, ↓reduceIte, f1', hge]
    split
    · apply mapList_get
      intro _
      simp only [bind, Except.bind]; rfl
    · simp only [bind, Except.bind]; rfl

theorem gotB_init (p : Nat → Bool) (src : ByteArray) (n : Nat) : GotB p src n 0 (emptyState .bool true n) where
  size := Buf.size_replicate ..
  vsize := Buf.size_replicate ..
  bits i := by simp only [emptyState, ↓reduceIte]; rw [bitAt_zero (gb_replicate ..)]; simp
  vals i h := absurd h (by omega)
  blank i _ := bitAt_zero (gb_replicate ..)
  nulls := rfl

theorem bits_rawOf {n : Nat} (nm : String) (c : Column .bool n) : Bits (rawOf nm c) n c.data.bytes where
  type := rfl
  valid := by
    intro bm hbm
    simp only [rawOf, Option.mem_def, Option.map_eq_some_iff] at hbm
    obtain ⟨v, _, rfl⟩ := hbm
    have : v.bytes.size = (n + 7) / 8 := v.size_eq.trans (Nat.mul_one _)
    exact ⟨by omega, v.lt_usize⟩
  vals := rfl
  size := c.data.size_eq.trans (Nat.mul_one _)

/-- Um estado completo com os bits das linhas válidas dá uma coluna com as mesmas linhas. -/
theorem mkColumn_bits {n : Nat} (nm : String) (c : Column .bool n) (hn : n * 8 < USize.size) {st : ColState}
    (h : GotB (vbit (rawOf nm c).valid) c.data.bytes n n st) :
    ∃ c', mkColumn .bool n (bufsOf st) = .ok c' ∧ ∀ i, c'.get i = c.get i := by
  obtain ⟨c', k1, k2⟩ := mkColumn_state (t := .bool) (by decide) (opt := true) hn (st := st)
    ⟨by simp only [VSize, ↓reduceIte]; exact h.size, fun i hi => h.blank i hi, fun _ => by simp only [VSize, ↓reduceIte]; exact h.vsize,
      fun _ i hi => by have := h.bits i; simpa [show ¬ i < n by omega] using this⟩ (fun h => by cases h)
  refine ⟨c', k1, fun i => ?_⟩
  have hv := vbit_rawOf nm c i
  have hb := h.bits i.val
  simp only [i.isLt, decide_true, Bool.true_and, hv] at hb
  have hall : st.nulls = 0 → c.validAt i = true := fun h0 => by
    have := cnt_all.1 (show cnt (vbit (rawOf nm c).valid) 0 n = n by have := h.nulls; have := cnt_le (vbit (rawOf nm c).valid) 0 n; omega) i.val i.isLt
    rwa [Nat.zero_add, hv] at this
  rw [k2, Column.get_eq_validAt, hb]
  by_cases hp : c.validAt i = true
  · simp only [hp, or_true, ↓reduceIte, loadAt]
    rw [h.vals i.val i.isLt (by rw [hv]; exact hp)]
    exact congrArg some (bitmap_get c.data i).symm
  · rw [ite_eq_right (by intro h'; exact hp (h'.elim hall id)), ite_eq_right hp]

end Tabulean.Parquet
