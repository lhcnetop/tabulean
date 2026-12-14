import Tabulean.Proof.ParquetDictChunk

/-! # Ler as páginas de um chunk com dicionário

`decodeStep_dict`: uma página de índices, em qualquer codec do escritor, leva o estado da coluna da linha em que começa à linha
em que acaba. `Steps` junta as páginas em sequência; `ParquetDictRoundtrip` aplica isso ao chunk e ao arquivo. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

theorem ext_gb {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, gb a i = gb b i) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i h1 h2
  have := h i
  rwa [gb_lt h1, gb_lt h2] at this

/-! ## Onde estão os bytes de uma página -/

/-- Descomprimir o corpo gravado dá um buffer com o texto original `T` a partir de alguma posição. -/
theorem decompress_body (cd : Codec) {T : ByteArray} (A B : ByteArray) (hs : (A ++ compressBody cd T ++ B).size < USize.size)
    (hT : T.size ≤ 2 ^ 31) :
    ∃ b p, decompress cd.id (A ++ compressBody cd T ++ B) A.size (A.size + (compressBody cd T).size) T.size = .ok (b, p, p + T.size) ∧
      b.size < USize.size ∧ (b.size ≤ (A ++ compressBody cd T ++ B).size ∨ b.size ≤ 2 ^ 31) ∧ p + T.size ≤ b.size ∧
      ∀ i < T.size, gb b (p + i) = gb T i := by
  have hU := usize_big
  cases cd with
  | uncompressed =>
    simp only [compressBody] at hs ⊢
    refine ⟨_, A.size, ?_, hs, Or.inl (Nat.le_refl _), by simp only [ByteArray.size_append]; omega, fun i hi => ?_⟩
    · have g : ¬ A.size + T.size - A.size < T.size := by omega
      simp only [decompress, Codec.id, g, ↓reduceIte]
    · rw [gb_append, gb_append]; simp only [ByteArray.size_append]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
  | snappy =>
    simp only [compressBody] at hs ⊢
    exact ⟨T, 0, by rw [Nat.zero_add]; exact decompress_mid A B hT hs, by omega, Or.inr hT, by omega, fun i _ => by rw [Nat.zero_add]⟩

/-- O que o leitor registra de uma página de dados gravada em `pos`. -/
def dataRec (o : WriteOpts) (nr nn enc : Nat) (lv vals : ByteArray) (pos row : Nat) : Page :=
  let p := dataPageOf o nr nn enc lv vals
  { v2 := o.pageV2, body := pos + p.header.size, csize := p.body.size, usize := p.usize, nv := nr, enc
    dl := if o.pageV2 then lv.size else 0
    rl := 0, compressed := if o.pageV2 then o.codec != .uncompressed else true, row }

theorem record_dataPage (o : WriteOpts) (nr nn enc : Nat) (lv vals : ByteArray) (pos row : Nat) (d : Option DictPage) (ps : Array Page) :
    (dataPageOf o nr nn enc lv vals).record pos row d ps = (d, ps.push (dataRec o nr nn enc lv vals pos row)) := by
  unfold dataRec WPage.record dataPageOf
  cases h : o.pageV2 <;> rfl

/-- Uma página de dados, V1 ou V2, em qualquer codec do escritor: o leitor acha os níveis e os valores. -/
theorem pageBuf_data (o : WriteOpts) (nr nn enc : Nat) {lv V : ByteArray} (pre suf : ByteArray) (row : Nat)
    (hbs : (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf).size < USize.size) (hL : lv.size ≤ 2 ^ 29) (hV : V.size ≤ 2 ^ 30) :
    ∃ pb, pageBuf true (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf) o.codec.id (dataRec o nr nn enc lv V pre.size row) = .ok pb ∧
      Located pb lv V ∧ (pb.vb.size ≤ (pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf).size ∨ pb.vb.size ≤ 2 ^ 31) := by
  have hU := usize_big
  cases hp : o.pageV2
  · obtain ⟨T, hT⟩ : ∃ T, T = le32 lv.size.toUInt32 ++ lv ++ V := ⟨_, rfl⟩
    have hTs : T.size = 4 + lv.size + V.size := by rw [hT]; simp
    have hb : (dataPageOf o nr nn enc lv V).body = compressBody o.codec T := by
      unfold dataPageOf
      cases hc : o.codec <;> simp [hp, joined, compressBody, hT, wr32_zeros, snappy_ne]
    have hus : (dataPageOf o nr nn enc lv V).usize = T.size := by rw [hTs]; unfold dataPageOf; simp [hp]
    have e1 : pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf =
        (pre ++ (dataPageOf o nr nn enc lv V).header) ++ compressBody o.codec T ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs ⊢
    obtain ⟨b, p, d1, d2, d3, d4, d5⟩ := decompress_body o.codec (T := T) _ _ hbs (by omega)
    rw [ByteArray.size_append] at d1
    have hr : rd32 b p = lv.size.toUInt32 := by
      have h0 := rd32_append .empty (lv ++ V) lv.size.toUInt32 (by simp; omega)
      have : rd32 T 0 = lv.size.toUInt32 := by rw [hT, ByteArray.append_assoc]; simpa using h0
      rw [← this]
      exact rd32_congr fun k hk => by rw [d5 k (by omega), Nat.zero_add]
    have hl : lv.size.toUInt32.toNat = lv.size := by simp; omega
    have g : ¬ p + 4 + lv.size > p + T.size := by omega
    have gT : ∀ i, gb T i = if i < 4 + lv.size then gb (le32 lv.size.toUInt32 ++ lv) i else gb V (i - (4 + lv.size)) := by
      intro i; rw [hT, gb_append]; simp only [ByteArray.size_append, size_le32]
    refine ⟨{ lb := b, ls := p + 4, le := p + 4 + lv.size, vb := b, vs := p + 4 + lv.size, ve := p + T.size }, ?_, ?_, d3⟩
    · unfold pageBuf
      simp only [dataRec, hp, hb, hus, Bool.false_eq_true, ↓reduceIte]
      simp only [bind, Except.bind, pure, Except.pure, d1, hr, hl, g, ↓reduceIte]
    · refine ⟨d2, d2, rfl, by dsimp only; omega, by dsimp only; omega, d4, fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [show p + 4 + i = p + (4 + i) by omega, d5 _ (by omega), gT, ite_eq_left (by omega), gb_append]
        simp only [size_le32]
        rw [ite_eq_right (by omega)]; congr 1; omega
      · dsimp only
        rw [show p + 4 + lv.size + i = p + (4 + lv.size + i) by omega, d5 _ (by omega), gT, ite_eq_right (by omega)]; congr 1; omega
  · have hb : (dataPageOf o nr nn enc lv V).body = lv ++ compressBody o.codec V := by
      unfold dataPageOf
      simp only [hp, ↓reduceIte, joined, ByteArray.append_empty]
    have hus : (dataPageOf o nr nn enc lv V).usize = lv.size + V.size := by unfold dataPageOf; simp [hp]
    have e1 : pre ++ (dataPageOf o nr nn enc lv V).bytes ++ suf =
        (pre ++ (dataPageOf o nr nn enc lv V).header ++ lv) ++ compressBody o.codec V ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs ⊢
    obtain ⟨b, p, d1, d2, d3, d4, d5⟩ := decompress_body o.codec (T := V) _ _ hbs (by omega)
    generalize hH : (dataPageOf o nr nn enc lv V).header = H at *
    have hz : ((pre ++ H ++ lv) ++ compressBody o.codec V ++ suf).size = pre.size + H.size + lv.size + (compressBody o.codec V).size + suf.size := by
      simp only [ByteArray.size_append]
    have hlev : ∀ i < lv.size, gb ((pre ++ H ++ lv) ++ compressBody o.codec V ++ suf) (pre.size + H.size + i) = gb lv i := by
      intro i hi
      rw [gb_append, gb_append, gb_append]; simp only [ByteArray.size_append]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
    simp only [ByteArray.size_append (a := pre ++ H), ByteArray.size_append (a := pre)] at d1
    have g1 : pre.size + H.size + (lv.size + (compressBody o.codec V).size) = pre.size + H.size + lv.size + (compressBody o.codec V).size := by omega
    have g2 : lv.size + V.size - lv.size = V.size := by omega
    cases hc : o.codec with
    | snappy =>
      rw [hc] at d1 d3 hz hlev g1 hbs
      refine ⟨{ lb := (pre ++ H ++ lv) ++ compressBody .snappy V ++ suf, ls := pre.size + H.size, le := pre.size + H.size + lv.size
                vb := b, vs := p, ve := p + V.size }, ?_, ⟨hbs, d2, rfl, rfl, by dsimp only; omega, d4, hlev, d5⟩, d3⟩
      unfold pageBuf
      have hne : (Codec.snappy != Codec.uncompressed) = true := rfl
      simp only [dataRec, hp, hc, hb, hus, hH, hne, ByteArray.size_append, ↓reduceIte, Nat.add_zero, Nat.sub_zero, g1, g2]
      simp only [bind, Except.bind, pure, Except.pure, d1]
    | uncompressed =>
      rw [hc] at hz hlev g1 hbs
      refine ⟨{ lb := (pre ++ H ++ lv) ++ compressBody .uncompressed V ++ suf, ls := pre.size + H.size, le := pre.size + H.size + lv.size
                vb := (pre ++ H ++ lv) ++ compressBody .uncompressed V ++ suf, vs := pre.size + H.size + lv.size
                ve := pre.size + H.size + lv.size + V.size }, ?_, ?_, Or.inl (Nat.le_refl _)⟩
      · unfold pageBuf
        have hne : (Codec.uncompressed != Codec.uncompressed) = false := rfl
        simp only [dataRec, hp, hc, hb, hus, hH, hne, ByteArray.size_append, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, compressBody]
        rw [← Nat.add_assoc (pre.size + H.size)]; rfl
      · simp only [compressBody] at hz hlev hbs ⊢
        refine ⟨hbs, hbs, rfl, rfl, by dsimp only; omega, by dsimp only; omega, hlev, fun i hi => ?_⟩
        dsimp only
        rw [gb_append, gb_append]; simp only [ByteArray.size_append]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega

/-- A página do dicionário volta com os mesmos valores. -/
theorem decodeDict_head {o : WriteOpts} {t : DType} {d : E.DictOut} {w : Nat} (ht : width t = w) (hw : 0 < w) (hz : d.vals.size = d.n * w)
    (hs : d.vals.size ≤ 2 ^ 31) (pre suf : ByteArray) (hbs : (pre ++ (headPage o d).bytes ++ suf).size < USize.size) :
    decodeDict t (pre ++ (headPage o d).bytes ++ suf) o.codec.id
      { body := pre.size + (headPage o d).header.size, csize := (headPage o d).body.size, usize := d.vals.size, n := d.n, enc := 0 } =
      .ok { vals := d.vals, offs := .empty, n := d.n } := by
  have e1 : pre ++ (headPage o d).bytes ++ suf = (pre ++ (headPage o d).header) ++ compressBody o.codec d.vals ++ suf := by
    simp only [WPage.bytes, ByteArray.append_assoc]; rfl
  rw [e1] at hbs ⊢
  obtain ⟨b, p, d1, d2, d3, d4, d5⟩ := decompress_body o.codec (T := d.vals) _ _ hbs hs
  rw [ByteArray.size_append] at d1
  have hb : (headPage o d).body = compressBody o.codec d.vals := rfl
  have hx : b.extract p (p + d.n * w) = d.vals := by
    apply ext_gb
    · simp; omega
    · intro i
      by_cases c : i < d.vals.size
      · rw [gb_extract', ite_eq_left (by omega)]; exact d5 i c
      · rw [gb_ge (by simp; omega), gb_ge (by omega)]
  have hun : (t == .utf8) = false := by cases h : t <;> simp_all [width]
  have g : ¬ p + d.vals.size - p < d.n * w := by omega
  have hw0 : (w == 0) = false := by simp; omega
  unfold decodeDict
  simp only [hb, d1, hun, ht, hw0]
  simp only [bind, Except.bind, pure, Except.pure, g, hx, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and]

/-! ## Passos -/

/-- Percorrer as páginas `js` leva o estado da linha `s` (com `G s`) ao da linha `r`. -/
inductive Steps (t : DType) (G : Nat → ColState → Prop) : Nat → List Job → Nat → Prop where
  | nil (s : Nat) : Steps t G s [] s
  | cons {s e r : Nat} {j : Job} {js : List Job}
      (h : ∀ st, G s st → ∃ st', decodeStep t j st = .ok (.yield st') ∧ G e st') (rest : Steps t G e js r) : Steps t G s (j :: js) r

theorem Steps.append {t : DType} {G : Nat → ColState → Prop} {s m r : Nat} {js ks : List Job} (h : Steps t G s js m) (h' : Steps t G m ks r) :
    Steps t G s (js ++ ks) r := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem Steps.run {t : DType} {G : Nat → ColState → Prop} {s r : Nat} {js : List Job} (h : Steps t G s js r) :
    ∀ st, G s st → ∃ st', forIn js st (decodeStep t) = .ok st' ∧ G r st' := by
  induction h with
  | nil => intro st hG; exact ⟨st, rfl, hG⟩
  | cons h _ ih =>
    intro st hG
    obtain ⟨st1, i1, i2⟩ := h st hG
    obtain ⟨st2, j1, j2⟩ := ih st1 i2
    exact ⟨st2, by rw [List.forIn_cons, i1]; exact j1, j2⟩

/-! ## Uma página de índices -/

/-- O que a leitura de um chunk supõe das opções e dos tamanhos. -/
structure ReadLimits (o : WriteOpts) (n : Nat) (bs : ByteArray) : Prop where
  pageRows : o.pageRows ≤ 2 ^ 27
  dictBytes : o.maxDictBytes ≤ 2 ^ 28
  rows : n * 8 + 64 < USize.size
  file : bs.size < USize.size
  file60 : bs.size < 2 ^ 60

theorem bitWidth_spec {n : Nat} (h : n ≤ 2 ^ 26) : n ≤ 2 ^ E.bitWidth n ∧ 0 < E.bitWidth n ∧ E.bitWidth n ≤ 27 := by
  unfold E.bitWidth
  have h1 : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 (n - 1) + 1) ≤ 2 ^ max 1 (Nat.log2 (n - 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  by_cases h0 : n - 1 = 0
  · rw [h0, Nat.log2_zero]; omega
  · have := (Nat.log2_lt h0).2 (show n - 1 < 2 ^ 26 by omega)
    omega

/-- Os valores de uma página de índices: a largura e depois os índices a partir do `k`-ésimo. -/
theorem dictVals_spec {d : E.DictOut} {k m tot : Nat} (hn : d.n ≤ 2 ^ 26) (ht : tot < 2 ^ 32) (hu : 4 * tot + 64 < USize.size)
    (hk : k + m ≤ tot) (hm : m ≤ 2 ^ 27) (hi : ∀ j < tot, (rd32 d.idx (4 * j)).toNat < d.n) :
    (dictVals d k m).size ≤ 2 ^ 30 ∧ gb (dictVals d k m) 0 = (E.bitWidth d.n).toUInt8 ∧ 0 < (dictVals d k m).size ∧
      Runs (dictVals d k m) (E.bitWidth d.n) (fun j => (rd32 d.idx (4 * (k + j))).toNat) m 1 (dictVals d k m).size := by
  have hU := usize_big
  obtain ⟨b1, b2, b3⟩ := bitWidth_spec hn
  have hcap : ((k + m - k) / 8 + 2) * (E.bitWidth d.n + 10) ≤ (2 ^ 24 + 2) * 37 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨h1, h2⟩ := hybrid_spec (idx := d.idx) (s := k) (e := k + m) (bw := E.bitWidth d.n) (by omega) b2 (by omega) (by omega) (by omega)
    (fun j hj => Nat.lt_of_lt_of_le (hi j (by omega)) b1) (by omega)
  unfold dictVals
  generalize E.hybrid d.idx k (k + m) (E.bitWidth d.n) = H at *
  have hz : ((ByteArray.empty.push (E.bitWidth d.n).toUInt8) ++ H).size = 1 + H.size := by simp [ByteArray.size_append]
  refine ⟨by omega, ?_, by omega, ?_⟩
  · rw [gb_append, ite_eq_left (by simp), gb_lt (by simp)]; rfl
  · rw [Nat.add_sub_cancel_left] at h2
    have := h2.shift (b' := (ByteArray.empty.push (E.bitWidth d.n).toUInt8) ++ H) (d := 1) (fun x _ hx => by
      rw [gb_append, ite_eq_right (by simp)]; congr 1)
    rw [hz, Nat.add_comm 1]; rwa [Nat.zero_add] at this

/-- Uma página de índices leva o estado das linhas `[0, s)` ao das linhas `[0, e)`. -/
theorem decodeStep_dict {o : WriteOpts} {c : RawCol} {n w a b s e : Nat} {src bs : ByteArray} (hF : Fixed c n w src) (hL : ReadLimits o n bs)
    (hab : b - a < 2 ^ 32) (hb : b ≤ n) {d : E.DictOut} (hD : DictOK (vbit c.valid) w src (o.maxDictBytes / w) a b d)
    (pre suf : ByteArray) (has : a ≤ s) (h8 : s % 8 = 0) (hse : s < e) (hen : e ≤ b) (hpe : e ≤ s + max 8 (o.pageRows / 8 * 8))
    (hbs : bs = pre ++ (dictPage o c d a s e).bytes ++ suf) {j : Job} {offs : ByteArray} (hd : j.1.get = .ok (some ⟨d.vals, offs, d.n⟩))
    (hp : j.2.1 = dataRec o (e - s) (e - s - E.countValid c.valid s e) 8 (E.defLevels c.valid s e (E.countValid c.valid s e))
      (dictVals d (cnt (vbit c.valid) a (s - a)) (E.countValid c.valid s e)) pre.size s)
    (ht : j.2.2.get = pageBuf true bs o.codec.id j.2.1) {st : ColState} (hG : Got (vbit c.valid) src n w s st) :
    ∃ st', decodeStep c.t j st = .ok (.yield st') ∧ Got (vbit c.valid) src n w e st' := by
  have hU := usize_big
  have hn := hF.small
  have hpg := hL.pageRows
  have hw48 : w = 4 ∨ w = 8 := by
    have h1 := hF.width; have h2 := hF.pos; subst h1; cases h : c.t <;> simp [width, h] at h2 ⊢
  have hP : PageSmall s e := ⟨h8, by omega⟩
  have hcv := countValid_eq hF.valid (Nat.le_of_lt hse) (show e ≤ n by omega) h8 (by omega)
  have hlim : o.maxDictBytes / w ≤ 2 ^ 26 := by
    have := hL.dictBytes
    rcases hw48 with rfl | rfl <;> omega
  have hdn := hD.n
  have hkm := cnt_add (vbit c.valid) a (s - a) (e - s)
  rw [show a + (s - a) = s by omega] at hkm
  have hmono := cnt_mono (vbit c.valid) a (show s - a + (e - s) ≤ b - a by omega)
  have htot := cnt_le (vbit c.valid) a (b - a)
  have hmle := cnt_le (vbit c.valid) s (e - s)
  have hrows := hL.rows
  obtain ⟨v1, v2, v3, v4⟩ := dictVals_spec (d := d) (k := cnt (vbit c.valid) a (s - a)) (m := cnt (vbit c.valid) s (e - s))
    (tot := cnt (vbit c.valid) a (b - a)) (by omega) (by omega) (by omega) (by omega) (by have := hP.2; omega) hD.idx
  have hls := (sizes_small hF hP hse (by omega)).1
  have hlv := fun (lb : ByteArray) (ls : Nat) (h : lb.size < USize.size) =>
    defLevels_page (b := lb) (p := ls) hF.valid hse (show e ≤ n by omega) h8 hn h
  unfold dictPage at hbs
  dsimp only at hbs hlv
  rw [hcv] at hbs hp hls
  obtain ⟨pb, e2, hloc, hvb⟩ := pageBuf_data o (e - s) (e - s - cnt (vbit c.valid) s (e - s)) 8 pre suf s (by rw [← hbs]; exact hL.file)
    (show (E.defLevels c.valid s e (cnt (vbit c.valid) s (e - s))).size ≤ 2 ^ 29 by omega) v1
  rw [← hbs, ← hp, ← ht] at e2
  have f60 := hL.file60
  rw [← hbs] at hvb
  have hrow : j.2.1.row = s := by rw [hp]; rfl
  have henc : j.2.1.enc = 8 := by rw [hp]; rfl
  have hnv : j.2.1.nv = e - s := by rw [hp]; rfl
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hloc
  obtain ⟨pv, k1, k2⟩ := hlv pb.lb pb.ls x1 (by omega) x7
  rw [← x3] at k1
  obtain ⟨b1, b2, b3⟩ := bitWidth_spec (n := d.n) (by omega)
  have hdw : d.n * w ≤ 2 ^ 26 * 8 := Nat.mul_le_mul (by omega) (by omega)
  have hR := v4.shift (b' := pb.vb) (d := pb.vs) (fun x _ hx => by rw [Nat.add_comm]; exact x8 x hx)
  rw [Nat.add_comm 1, Nat.add_comm (dictVals _ _ _).size, ← x4] at hR
  obtain ⟨st', g1, g2⟩ := decodeInto_dict (t := c.t) (p := vbit c.valid) (src := src) (pv := pv) (n := n) (bw := E.bitWidth d.n)
    (X := fun j => (rd32 d.idx (4 * (cnt (vbit c.valid) a (s - a) + j))).toNat) hF.width hF.pos hse (by omega) h8 hrows (by have := hP.2; omega)
    j.2.1 pb st ⟨d.vals, offs, d.n⟩ henc hnv x2 (by omega) k1 k2 (by omega) (by have := x8 0 v3; rw [Nat.add_zero] at this; rw [this, v2]) x6 hR
    (fun j hj => by have := hD.idx (cnt (vbit c.valid) a (s - a) + j) (by omega); exact ⟨by omega, this⟩) (by dsimp only; omega) (by dsimp only; omega)
    (fun i h1 h2 h3 k hk => by
      have := hD.rows i (by omega) (by omega) h3 k hk
      have ha := cnt_add (vbit c.valid) a (s - a) (i - s)
      rw [show a + (s - a) = s by omega, show s - a + (i - s) = i - a by omega] at ha
      rw [ha] at this; exact this) hG
  refine ⟨st', ?_, g2⟩
  unfold decodeStep
  rw [hd, e2, hrow]
  simp only [bind, Except.bind]
  rw [g1]; rfl

/-- O que `columnTask` monta para cada página de um chunk. -/
def chunkJob (t : DType) (par : Bool) (bs : ByteArray) (ch : Chunk) (pg : Page) : Job :=
  (match ch.dict with
    | none => Task.pure (.ok none)
    | some dp => spawnIf par fun _ => (decodeDict t bs ch.codec dp).map some, pg,
   spawnIf (par && ch.codec != 0) fun _ => pageBuf true bs ch.codec pg)

theorem chunkJob_buf (t : DType) (par : Bool) (bs : ByteArray) (ch : Chunk) (pg : Page) :
    (chunkJob t par bs ch pg).2.2.get = pageBuf true bs ch.codec pg := spawnIf_get _ _

/-- As páginas `W s e` de um chunk, registradas em sequência, levam o estado de `s` a `b`. -/
theorem recordAll_steps {t : DType} {G : Nat → ColState → Prop} {bs : ByteArray} {pr b : Nat} (hp0 : 0 < pr) (hp8 : pr % 8 = 0)
    (W : Nat → Nat → WPage) (R : Nat → Nat → Nat → Page) (mk : Page → Job) (dp : Option DictPage)
    (hrec : ∀ s e pos ps, (W s e).record pos s dp ps = (dp, ps.push (R s e pos))) (hrows : ∀ s e, (W s e).kind.rows = e - s) 
    {a : Nat} (hstep : ∀ s e (pre suf : ByteArray), a ≤ s → s % 8 = 0 → s < e → e ≤ b → e ≤ s + pr → bs = pre ++ (W s e).bytes ++ suf →
      ∀ st, G s st → ∃ st', decodeStep t (mk (R s e pre.size)) st = .ok (.yield st') ∧ G e st') :
    ∀ (f s : Nat) (pre suf : ByteArray) (acc : Array Page), a ≤ s → s % 8 = 0 → s ≤ b → b - s < f * pr →
      let ps := (boundsFrom pr b f s).map fun x => W x.1 x.2
      bs = pre ++ pagesBytes ps ++ suf →
      ∃ recs, recordAll ps pre.size s dp acc = (dp, acc ++ recs) ∧ Steps t G s (recs.toList.map mk) b := by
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
            Steps t G e (recs.toList.map mk) b) →
          ∃ recs, recordAll ps pre.size s dp acc = (dp, acc ++ recs) ∧ Steps t G s (recs.toList.map mk) b := by
        intro rest e he hr hk
        obtain ⟨recs, k1, k2⟩ := hk (pre ++ (W s e).bytes) (acc.push (R s e pre.size)) (by
          rw [hbs, hr]; simp [pagesBytes, joined, ByteArray.append_assoc])
        refine ⟨#[R s e pre.size] ++ recs, ?_, ?_⟩
        · rw [hr]
          simp only [recordAll, hrec, hrows]
          rw [ByteArray.size_append] at k1
          rw [show s + (e - s) = e by omega, k1]
          simp
        · simp only [Array.toList_append, List.cons_append, List.nil_append, List.map_cons]
          refine .cons (hstep s e pre (pagesBytes rest ++ suf) has h8 (by omega) (by omega) (by omega) ?_) k2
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

end Tabulean.Parquet
