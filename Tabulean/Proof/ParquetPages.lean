import Tabulean.Proof.ParquetBool

/-! # As páginas de um chunk, para qualquer tipo

`plain_chunk`: o leitor acha, num chunk gravado sem dicionário, as páginas das linhas `[a, b)`, na ordem, cada uma nos bytes
em que foi gravada. O que cada página devolve fica para os teoremas de cada tipo. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-- Páginas seguidas, da linha `s` à linha `r`, cada uma com `Q` das suas linhas. -/
inductive Pages (Q : Nat → Nat → Page → Prop) : Nat → List Page → Nat → Prop where
  | nil (s : Nat) : Pages Q s [] s
  | cons {s e r : Nat} {p : Page} {ps : List Page} (h : Q s e p) (rest : Pages Q e ps r) : Pages Q s (p :: ps) r

theorem Pages.mono {Q R : Nat → Nat → Page → Prop} {s r : Nat} {ps : List Page} (h : Pages Q s ps r) (hQ : ∀ s e p, Q s e p → R s e p) :
    Pages R s ps r := by
  induction h with
  | nil s => exact .nil s
  | cons h _ ih => exact .cons (hQ _ _ _ h) ih

theorem Pages.steps {Q : Nat → Nat → Page → Prop} {t : DType} {G : Nat → ColState → Prop} {mk : Page → Job} {s r : Nat} {ps : List Page}
    (h : Pages Q s ps r) (hQ : ∀ s e p, Q s e p → ∀ st, G s st → ∃ st', decodeStep t (mk p) st = .ok (.yield st') ∧ G e st') :
    Steps t G s (ps.map mk) r := by
  induction h with
  | nil s => exact .nil s
  | cons h _ ih => exact .cons (hQ _ _ _ h) ih

/-- As linhas de uma página do chunk `[a, b)`. -/
structure PageAt (pr a b s e : Nat) : Prop where
  lo : a ≤ s
  align : s % 8 = 0
  lt : s < e
  hi : e ≤ b
  len : e ≤ s + pr

/-- O registro `p` é o de `W s e`, gravada em algum lugar de `bs`. -/
def Sits (bs : ByteArray) (pr a b : Nat) (W : Nat → Nat → WPage) (R : Nat → Nat → Nat → Page) (s e : Nat) (p : Page) : Prop :=
  PageAt pr a b s e ∧ ∃ pre suf, bs = pre ++ (W s e).bytes ++ suf ∧ p = R s e pre.size

/-- As páginas `W s e`, registradas em sequência. -/
theorem recordAll_pages {bs : ByteArray} {pr b : Nat} (hp0 : 0 < pr) (hp8 : pr % 8 = 0)
    (W : Nat → Nat → WPage) (R : Nat → Nat → Nat → Page) (dp : Option DictPage)
    (hrec : ∀ s e pos ps, (W s e).record pos s dp ps = (dp, ps.push (R s e pos))) (hrows : ∀ s e, (W s e).kind.rows = e - s) {a : Nat} :
    ∀ (f s : Nat) (pre suf : ByteArray) (acc : Array Page), a ≤ s → s % 8 = 0 → s ≤ b → b - s < f * pr →
      let ps := (boundsFrom pr b f s).map fun x => W x.1 x.2
      bs = pre ++ pagesBytes ps ++ suf →
      ∃ recs, recordAll ps pre.size s dp acc = (dp, acc ++ recs) ∧ Pages (Sits bs pr a b W R) s recs.toList b := by
  intro f
  induction f with
  | zero => intro s pre suf acc _ _ _ h; omega
  | succ f ih =>
    intro s pre suf acc has h8 hsb h ps hbs
    rw [Nat.succ_mul] at h
    by_cases hs : s < b
    · have hps : ps = W s (min b (s + pr)) :: (boundsFrom pr b f (s + pr)).map fun x => W x.1 x.2 := by simp [ps, boundsFrom, hs]
      have key : ∀ (rest : List WPage) (e : Nat), e = min b (s + pr) → ps = W s e :: rest →
          (∀ pre' acc', bs = pre' ++ pagesBytes rest ++ suf → ∃ recs, recordAll rest pre'.size e dp acc' = (dp, acc' ++ recs) ∧
            Pages (Sits bs pr a b W R) e recs.toList b) →
          ∃ recs, recordAll ps pre.size s dp acc = (dp, acc ++ recs) ∧ Pages (Sits bs pr a b W R) s recs.toList b := by
        intro rest e he hr hk
        obtain ⟨recs, k1, k2⟩ := hk (pre ++ (W s e).bytes) (acc.push (R s e pre.size)) (by
          rw [hbs, hr]; simp [pagesBytes, joined, ByteArray.append_assoc])
        refine ⟨#[R s e pre.size] ++ recs, ?_, ?_⟩
        · rw [hr]
          simp only [recordAll, hrec, hrows]
          rw [ByteArray.size_append] at k1
          rw [show s + (e - s) = e by omega, k1]
          simp
        · simp only [Array.toList_append, List.cons_append, List.nil_append]
          refine .cons ⟨⟨has, h8, by omega, by omega, by omega⟩, pre, pagesBytes rest ++ suf, ?_, rfl⟩ k2
          rw [hbs, hr]; simp [pagesBytes, joined, ByteArray.append_assoc]
      refine key _ _ rfl hps ?_
      by_cases hl : s + pr ≤ b
      · rw [show min b (s + pr) = s + pr by omega]
        intro pre' acc' hb'
        exact ih (s + pr) pre' suf acc' (by omega) (by omega) hl (by omega) hb'
      · have : boundsFrom pr b f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < b by omega]
        rw [this, show min b (s + pr) = b by omega]
        intro pre' acc' _
        exact ⟨#[], by simp [recordAll], .nil b⟩
    · have : s = b := by omega
      subst this
      have : ps = [] := by simp [ps, boundsFrom]
      rw [this]
      exact ⟨#[], by simp [recordAll], .nil s⟩

/-! ## Um chunk sem dicionário -/

/-- Os valores PLAIN das linhas `[s, e)`, com `k` válidas. -/
def plainVals (c : RawCol) (s e k : Nat) : ByteArray :=
  match c.vals with
  | .fixed w src => E.compactFixed w src c.valid s e k
  | .bits src => E.compactBits src c.valid s e k
  | .str offs data => E.plainStr offs data c.valid s e k

/-- O registro de uma página sem dicionário. -/
def plainAt (o : WriteOpts) (c : RawCol) (s e pos : Nat) : Page :=
  let k := E.countValid c.valid s e
  dataRec o (e - s) (e - s - k) 0 (E.defLevels c.valid s e k) (plainVals c s e k) pos s

/-- Os níveis de uma página são poucos, seja qual for o tipo da coluna. -/
theorem levels_small {valid : Option ByteArray} {n s e : Nat} (hv : ValidOK valid n) (hn : n * 8 < USize.size) (hP : PageSmall s e)
    (hse : s < e) (hen : e ≤ n) : (E.defLevels valid s e (E.countValid valid s e)).size ≤ 2 ^ 24 + 16 :=
  (sizes_small (c := { name := "", t := .int32, valid, vals := .fixed 4 (ByteArray.replicate (n * 4) 0) }) (n := n) (w := 4)
    ⟨rfl, by omega, hv, rfl, Buf.size_replicate .., hn, by omega⟩ hP hse hen).1

/-- As páginas de um chunk gravado sem dicionário. -/
theorem plain_chunk {o : WriteOpts} {c : RawCol} {n : Nat} {bs : ByteArray} (hd : o.dictionary = false) (ht : c.t.prim ≠ .int128) (hv : ValidOK c.valid n)
    (hL : ReadLimits o n bs) {a b : Nat} (ha : a % 8 = 0) (hab : a ≤ b) (hb : b ≤ n)
    (hV : ∀ s e, PageAt (max 8 (o.pageRows / 8 * 8)) a b s e → (plainVals c s e (E.countValid c.valid s e)).size ≤ 2 ^ 30)
    (pre suf : ByteArray) (hbs : bs = pre ++ joined (encodeChunk o c a b).pieces.toList ++ suf) :
    ∃ recs, scanChunk bs (chunkMeta o.codec c (encodeChunk o c a b) pre.size) a (b - a) = .ok { codec := o.codec.id, dict := none, pages := recs } ∧
      Pages (Sits bs (max 8 (o.pageRows / 8 * 8)) a b (plainPage o c) (plainAt o c)) a recs.toList b := by
  have hU := usize_big
  have hu := usize_le
  have hpg := hL.pageRows
  have hrows := hL.rows
  have hfile := hL.file
  have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
  have hpp : plainPages o c a b = (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a).map
      fun x => plainPage o c x.1 x.2 := by
    unfold plainPages; rw [pageBounds_eq]
  have hbs' := hbs
  rw [encodeChunk_bytes hd] at hbs'
  have hfit : ∀ p ∈ plainPages o c a b, p.Fits := by
    intro p hp
    have hp2 := size_pagesBytes_mem hp
    have : (pagesBytes (plainPages o c a b)).size ≤ bs.size := by rw [hbs']; simp only [ByteArray.size_append]; omega
    simp only [WPage.bytes, ByteArray.size_append] at hp2
    rw [hpp] at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨x0, x1, x4⟩, x2, x3⟩ := boundsFrom_P (P := fun s e => a ≤ s ∧ s % 8 = 0 ∧ e ≤ s + max 8 (o.pageRows / 8 * 8))
      (I := fun s => a ≤ s ∧ s % 8 = 0) hpr (fun s h => ⟨by omega, by omega⟩) (fun s e h1 h2 => ⟨h1.1, h1.2, h2⟩) _ a ⟨Nat.le_refl _, ha⟩ x hx
    have h1 := hV x.1 x.2 ⟨x0, x1, x2, x3, x4⟩
    have h2 := levels_small hv (by omega) (s := x.1) (e := x.2) ⟨x1, by omega⟩ x2 (by omega)
    exact dataPageOf_fits (by omega) (by omega) (by omega) (by change 4 + _ + (plainVals c x.1 x.2 _).size < _; omega) (by
      change (plainPage o c x.1 x.2).body.size < _; omega)
  have hscan := scanChunk_encodeChunk hd c a b hfit pre suf a
  dsimp only at hscan
  simp only [recordAll_ne (physOf_ne c.t ht)] at hscan
  rw [← hbs] at hscan
  obtain ⟨recs, k1, k2⟩ := recordAll_pages (bs := bs) hpr (by omega) (plainPage o c) (plainAt o c) none
    (fun s e pos ps => record_dataPage ..) (fun s e => plainPage_rows ..) (a := a) (b := b)
    ((b - a) / (max 8 (o.pageRows / 8 * 8)) + 1) a pre suf #[] (Nat.le_refl _) ha hab (by
      have := Nat.lt_div_mul_add (a := b - a) hpr
      rw [Nat.succ_mul]; exact this) (by rw [← hpp]; exact hbs')
  rw [← hpp] at k1
  refine ⟨recs, ?_, k2⟩
  rw [hscan, k1]; simp

/-! ## Onde estão os valores -/

theorem decompress_size (cd : Codec) {T A B b : ByteArray} {p e : Nat} (hs : (A ++ compressBody cd T ++ B).size < USize.size) (hT : T.size ≤ 2 ^ 31)
    (h : decompress cd.id (A ++ compressBody cd T ++ B) A.size (A.size + (compressBody cd T).size) T.size = .ok (b, p, e)) :
    b.size ≤ (A ++ compressBody cd T ++ B).size ∨ b.size ≤ T.size := by
  by_cases hcd : cd = .uncompressed
  · subst hcd
    change decompress 0 (A ++ T ++ B) A.size (A.size + T.size) T.size = _ at h
    change b.size ≤ (A ++ T ++ B).size ∨ _
    have g : ¬ A.size + T.size - A.size < T.size := by omega
    simp only [decompress, g, ↓reduceIte] at h
    cases h; exact .inl (Nat.le_refl _)
  · rw [decompress_packed hcd A B hT hs] at h
    cases h; exact .inr (Nat.le_refl _)

/-- O buffer dos valores de uma página não passa do arquivo ou da própria página descomprimida. -/
theorem pageBuf_vb (o : WriteOpts) (nr nn enc : Nat) {lv V : ByteArray} (pre suf : ByteArray) (row : Nat) {pb : PageBuf}
    (hbs : (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf).size < USize.size) (hL : lv.size ≤ 2 ^ 29) (hV : V.size ≤ 2 ^ 30)
    (h : pageBuf true (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf) o.codec.id (dataRec o nr nn enc lv V pre.size row) = .ok pb) :
    pb.vb.size ≤ (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf).size ∨ pb.vb.size ≤ 4 + lv.size + V.size := by
  cases hp : o.pageV2
  · obtain ⟨T, hT⟩ : ∃ T, T = le32 lv.size.toUInt32 ++ lv ++ V := ⟨_, rfl⟩
    have hTs : T.size = 4 + lv.size + V.size := by rw [hT]; simp
    have hb : (dataPageOf o nr nn enc lv V).body = compressBody o.codec T := by
      unfold dataPageOf
      cases hc : o.codec <;> simp [hp, joined, compressBody, hT, wr32_zeros, snappy_ne, zstd_ne]
    have hus : (dataPageOf o nr nn enc lv V).usize = T.size := by rw [hTs]; unfold dataPageOf; simp [hp]
    have e1 : pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf =
        (pre ++ (dataPageOf o nr nn enc lv V).header) ++ compressBody o.codec T ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs h ⊢
    unfold pageBuf at h
    simp only [dataRec, hp, hb, hus, Bool.false_eq_true, ↓reduceIte] at h
    rw [← ByteArray.size_append] at h
    cases hd : decompress o.codec.id ((pre ++ (dataPageOf o nr nn enc lv V).header) ++ compressBody o.codec T ++ suf)
        (pre ++ (dataPageOf o nr nn enc lv V).header).size ((pre ++ (dataPageOf o nr nn enc lv V).header).size + (compressBody o.codec T).size) T.size with
    | error e => rw [hd] at h; cases h
    | ok r =>
      obtain ⟨b, p, e⟩ := r
      have := decompress_size o.codec hbs (by omega) hd
      rw [hd] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · cases h; rw [← hTs]; exact this
  · have hb : (dataPageOf o nr nn enc lv V).body = lv ++ compressBody o.codec V := by
      unfold dataPageOf
      simp only [hp, ↓reduceIte, joined, ByteArray.append_empty]
    have hus : (dataPageOf o nr nn enc lv V).usize = lv.size + V.size := by unfold dataPageOf; simp [hp]
    have e1 : pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf =
        (pre ++ (dataPageOf o nr nn enc lv V).header ++ lv) ++ compressBody o.codec V ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs h ⊢
    have g1 : pre.size + (dataPageOf o nr nn enc lv V).header.size + (lv.size + (compressBody o.codec V).size) =
      (pre ++ (dataPageOf o nr nn enc lv V).header ++ lv).size + (compressBody o.codec V).size := by simp only [ByteArray.size_append]; omega
    have g2 : lv.size + V.size - lv.size - 0 = V.size := by omega
    have g3 : pre.size + (dataPageOf o nr nn enc lv V).header.size + 0 + lv.size = (pre ++ (dataPageOf o nr nn enc lv V).header ++ lv).size := by
      simp only [ByteArray.size_append]; omega
    unfold pageBuf at h
    simp only [dataRec, hp, hb, hus, ByteArray.size_append (a := lv), ↓reduceIte, g1, g2, g3] at h
    split at h
    · cases hd : decompress o.codec.id ((pre ++ (dataPageOf o nr nn enc lv V).header ++ lv) ++ compressBody o.codec V ++ suf)
        (pre ++ (dataPageOf o nr nn enc lv V).header ++ lv).size ((pre ++ (dataPageOf o nr nn enc lv V).header ++ lv).size + (compressBody o.codec V).size) V.size with
      | error e => rw [hd] at h; cases h
      | ok r =>
        obtain ⟨b, p, e⟩ := r
        have := decompress_size o.codec hbs (by omega) hd
        rw [hd] at h
        cases h
        dsimp only
        omega
    · cases h; exact .inl (Nat.le_refl _)

end Tabulean.Parquet
