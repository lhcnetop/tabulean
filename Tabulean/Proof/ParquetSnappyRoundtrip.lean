import Tabulean.Proof.ParquetSnappy
import Tabulean.Proof.ZstdSafe
import Tabulean.Proof.ParquetNullsRoundtrip

/-! # Ida e volta com compressão

`read_write_codec`: gravar um dataframe de colunas de largura fixa, com ou sem nulos, em qualquer codec do escritor, e ler o
resultado devolve as mesmas linhas. Junta `decompress_compress` (o codec) a `read_write_of` (o arquivo). As opções
padrão, com dicionário, estão em `ParquetDictRoundtrip`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-- Com compressão, a página descomprimida precisa caber em 2 GiB; 2²⁷ linhas bastam. -/
def PageSmall (s e : Nat) : Prop := s % 8 = 0 ∧ e - s ≤ 2 ^ 27

theorem PageSmall.ok {s e : Nat} (h : PageSmall s e) : PageOK s e := ⟨h.1, by have := h.2; omega⟩

/-- Tamanhos dos níveis e dos valores de uma página pequena. -/
theorem sizes_small {c : RawCol} {n w s e : Nat} {src : ByteArray} (hF : Fixed c n w src) (hP : PageSmall s e) (hse : s < e)
    (hen : e ≤ n) : (E.defLevels c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 24 + 16 ∧
      (E.compactFixed w src c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 30 := by
  have hU := usize_big
  obtain ⟨h1, h2⟩ := hP
  have hn := hF.small
  have hw : w = 4 ∨ w = 8 := by
    have h3 := hF.width; have h4 := hF.pos
    cases h : c.t <;> simp [h, width] at h3 <;> omega
  constructor
  · have hd : ∀ k, (E.defLevels none s e k).size ≤ 2 ^ 24 + 16 := by
      intro k
      rw [defLevels_none]
      have := length_venc 10 ((e - s) * 2)
      simp only [← ByteArray.size_data, denseLevels, List.size_toArray, List.length_append, List.length_singleton]; omega
    generalize E.countValid c.valid s e = k
    cases hv : c.valid with
    | none => exact hd k
    | some bm =>
      by_cases hc : k = e - s
      · have : E.defLevels (some bm) s e k = E.defLevels none s e k := by
          simp only [E.defLevels, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [this]; exact hd k
      · have := (defLevels_some (bm := bm) h1 hse (by have := (hF.valid bm hv).1; omega) hc).1
        have := length_venc 10 ((e - s + 7) / 8 * 2 + 1)
        omega
  · rw [countValid_eq hF.valid (by omega) hen h1 (by omega)]
    rw [(compactFixed_page hw hF.valid hF.size (by omega) hen h1 hn).1]
    have hle : cnt (vbit c.valid) s (e - s) ≤ e - s := cnt_le ..
    have : cnt (vbit c.valid) s (e - s) * w ≤ (e - s) * 8 := Nat.mul_le_mul hle (by omega)
    omega

/-- O descompressor desfaz o corpo comprimido `compress t`, gravado entre `A` e `B`. -/
theorem decompress_mid {t : ByteArray} (A B : ByteArray) (ht : t.size ≤ 2 ^ 31)
    (hs : (A ++ Snappy.compress t ++ B).size < USize.size) :
    decompress 1 (A ++ Snappy.compress t ++ B) A.size (A.size + (Snappy.compress t).size) t.size = .ok (t, 0, t.size) := by
  have := Snappy.decompress_compress (s := t) (a := A.size) ht hs (by simp only [ByteArray.size_append]; omega) (by
    intro j hj
    rw [gb_append, gb_append]; simp only [ByteArray.size_append]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega) (x := some t.size) (by simp)
  unfold decompress
  simp only [this, Except.map]

/-- O mesmo com ZSTD: o leitor copia a página antes, então só importa o que `Zstd.compress` gravou. -/
theorem decompress_zstd_mid (t A B : ByteArray) :
    decompress 6 (A ++ Zstd.compress t ++ B) A.size (A.size + (Zstd.compress t).size) t.size = .ok (t, 0, t.size) := by
  have e : (A ++ Zstd.compress t ++ B).extract A.size (A.size + (Zstd.compress t).size) = Zstd.compress t := by
    refine Snappy.ext_gb (by simp only [ByteArray.size_extract, ByteArray.size_append]; omega) fun i => ?_
    rw [gb_extract', gb_append, gb_append]; simp only [ByteArray.size_append]
    split
    · rw [ite_eq_right (by omega)]; congr 1; omega
    · rw [gb_ge (by omega)]
  unfold decompress
  simp only [e, Zstd.decompress_compress, Except.map]

theorem snappy_ne : (Codec.snappy == Codec.uncompressed) = false := rfl

theorem zstd_ne : (Codec.zstd == Codec.uncompressed) = false := rfl

theorem packed_ne {cd : Codec} (h : cd ≠ .uncompressed) : (cd == .uncompressed) = false := by cases cd <;> first | rfl | exact absurd rfl h

/-- Com qualquer compressão, descomprimir o corpo gravado entre `A` e `B` dá o texto. -/
theorem decompress_packed {cd : Codec} (h : cd ≠ .uncompressed) {t : ByteArray} (A B : ByteArray) (ht : t.size ≤ 2 ^ 31)
    (hs : (A ++ compressBody cd t ++ B).size < USize.size) :
    decompress cd.id (A ++ compressBody cd t ++ B) A.size (A.size + (compressBody cd t).size) t.size = .ok (t, 0, t.size) := by
  cases cd with
  | uncompressed => exact absurd rfl h
  | snappy => exact decompress_mid A B ht hs
  | zstd => exact decompress_zstd_mid t A B

/-- Uma página gravada com compressão, V1 ou V2. -/
theorem pageBuf_packed {o : WriteOpts} {c : RawCol} {w : Nat} {src : ByteArray} (hc : o.codec ≠ .uncompressed)
    (hf : c.vals = .fixed w src) (s e : Nat) (pre suf : ByteArray)
    (hbs : (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size) (row : Nat)
    (hL : (E.defLevels c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 24 + 16)
    (hV : (E.compactFixed w src c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 30) :
    ∃ pb, pageBuf true (pre ++ (plainPage o c s e).bytes ++ suf) o.codec.id (plainRec o c s e pre.size row) = .ok pb ∧
      Located pb (E.defLevels c.valid s e (E.countValid c.valid s e)) (E.compactFixed w src c.valid s e (E.countValid c.valid s e)) := by
  have hU := usize_big
  obtain ⟨lv, hlv⟩ : ∃ lv, lv = E.defLevels c.valid s e (E.countValid c.valid s e) := ⟨_, rfl⟩
  obtain ⟨V, hvals⟩ : ∃ V, V = E.compactFixed w src c.valid s e (E.countValid c.valid s e) := ⟨_, rfl⟩
  rw [← hlv] at hL ⊢; rw [← hvals] at hV ⊢
  cases hp : o.pageV2
  · obtain ⟨T, hT⟩ : ∃ T, T = le32 lv.size.toUInt32 ++ lv ++ V := ⟨_, rfl⟩
    have hTs : T.size = 4 + lv.size + V.size := by rw [hT]; simp
    have hb : (plainPage o c s e).body = compressBody o.codec T := by
      unfold plainPage dataPageOf
      simp only [hp, hf, ← hlv, ← hvals, wr32_zeros, packed_ne hc, Bool.false_eq_true, ↓reduceIte, joined,
        ByteArray.append_empty, hT]
    have hus : (plainPage o c s e).usize = T.size := by
      rw [hTs]
      unfold plainPage dataPageOf
      simp only [hp, hf, ← hlv, ← hvals, Bool.false_eq_true, ↓reduceIte]
    have e1 : pre ++ (plainPage o c s e).bytes ++ suf = (pre ++ (plainPage o c s e).header) ++ compressBody o.codec T ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs ⊢
    have hD := decompress_packed hc (t := T) (pre ++ (plainPage o c s e).header) suf (by omega) hbs
    rw [ByteArray.size_append] at hD
    have hr : rd32 T 0 = lv.size.toUInt32 := by
      have := rd32_append .empty (lv ++ V) lv.size.toUInt32 (by simp; omega)
      rw [hT, ByteArray.append_assoc]
      simpa using this
    have hl : lv.size.toUInt32.toNat = lv.size := by simp; omega
    have g : ¬ 0 + 4 + lv.size > T.size := by omega
    refine ⟨{ lb := T, ls := 4, le := 4 + lv.size, vb := T, vs := 4 + lv.size, ve := T.size }, ?_, ?_⟩
    · unfold pageBuf
      simp only [plainRec, hp, hb, hus, Bool.false_eq_true, ↓reduceIte]
      simp only [bind, Except.bind, pure, Except.pure, hD, hr, hl, g, ↓reduceIte, Nat.zero_add]
    · refine ⟨by dsimp only; omega, by dsimp only; omega, rfl, hTs, by dsimp only; omega, by dsimp only; omega, fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [hT, gb_append, gb_append]; simp only [ByteArray.size_append, size_le32]
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
      · dsimp only
        rw [hT, gb_append]; simp only [ByteArray.size_append, size_le32]
        rw [ite_eq_right (by omega)]; congr 1; omega
  · have hb : (plainPage o c s e).body = lv ++ compressBody o.codec V := by
      unfold plainPage dataPageOf
      simp only [hp, hf, ← hlv, ← hvals, ↓reduceIte, joined, ByteArray.append_empty]
    have hus : (plainPage o c s e).usize = lv.size + V.size := by
      unfold plainPage dataPageOf
      simp only [hp, hf, ← hlv, ← hvals, ↓reduceIte]
    have e1 : pre ++ (plainPage o c s e).bytes ++ suf =
        (pre ++ (plainPage o c s e).header ++ lv) ++ compressBody o.codec V ++ suf := by
      simp only [WPage.bytes, hb, ByteArray.append_assoc]
    rw [e1] at hbs ⊢
    have hD := decompress_packed hc (t := V) (pre ++ (plainPage o c s e).header ++ lv) suf (by omega) hbs
    simp only [ByteArray.size_append] at hD
    generalize hBS : (pre ++ (plainPage o c s e).header ++ lv) ++ compressBody o.codec V ++ suf = bs at *
    have hz : bs.size = pre.size + (plainPage o c s e).header.size + lv.size + (compressBody o.codec V).size + suf.size := by
      rw [← hBS]; simp only [ByteArray.size_append]
    have g1 : pre.size + (plainPage o c s e).header.size + (lv.size + (compressBody o.codec V).size) =
      pre.size + (plainPage o c s e).header.size + lv.size + (compressBody o.codec V).size := by omega
    have g2 : lv.size + V.size - lv.size = V.size := by omega
    refine ⟨{ lb := bs, ls := pre.size + (plainPage o c s e).header.size, le := pre.size + (plainPage o c s e).header.size + lv.size
              vb := V, vs := 0, ve := V.size }, ?_, ?_⟩
    · have hne : (o.codec != .uncompressed) = true := by rw [bne, packed_ne hc]; rfl
      unfold pageBuf
      simp only [plainRec, hp, hb, hus, hne, ← hlv, ByteArray.size_append, ↓reduceIte, Nat.add_zero, Nat.sub_zero, g1, g2]
      simp only [bind, Except.bind, pure, Except.pure, hD]
    · refine ⟨hbs, by dsimp only; omega, rfl, (Nat.zero_add _).symm, by dsimp only; omega, by dsimp only; omega, fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only
        rw [← hBS, gb_append, gb_append, gb_append]; simp only [ByteArray.size_append]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
      · dsimp only; rw [Nat.zero_add]

/-- Uma página gravada com Snappy, V1 ou V2. -/
theorem pageBuf_snappy {o : WriteOpts} {c : RawCol} {w : Nat} {src : ByteArray} (hc : o.codec = .snappy)
    (hf : c.vals = .fixed w src) (s e : Nat) (pre suf : ByteArray)
    (hbs : (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size) (row : Nat)
    (hL : (E.defLevels c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 24 + 16)
    (hV : (E.compactFixed w src c.valid s e (E.countValid c.valid s e)).size ≤ 2 ^ 30) :
    ∃ pb, pageBuf true (pre ++ (plainPage o c s e).bytes ++ suf) o.codec.id (plainRec o c s e pre.size row) = .ok pb ∧
      Located pb (E.defLevels c.valid s e (E.countValid c.valid s e)) (E.compactFixed w src c.valid s e (E.countValid c.valid s e)) :=
  pageBuf_packed (by rw [hc]; decide) hf s e pre suf hbs row hL hV

/-- Gravação com compressão. -/
theorem codecOK_packed {o : WriteOpts} (n : Nat) (hc : o.codec ≠ .uncompressed) (hpg : o.pageRows ≤ 2 ^ 27) : CodecOK o n PageSmall where
  page s e h1 h2 := ⟨h1, by omega⟩
  aligned _ _ h := h.ok
  usize := by
    intro c w src hF s e hP hse hen _
    obtain ⟨h1, h2⟩ := sizes_small hF hP hse hen
    unfold plainPage dataPageOf
    simp only [hF.vals]
    split <;> omega
  read := by
    intro c w src hF s e pre suf row hP hse hen hbu
    obtain ⟨h1, h2⟩ := sizes_small hF hP hse hen
    exact pageBuf_packed hc hF.vals s e pre suf hbu row h1 h2

/-- Gravação com Snappy. -/
theorem codecOK_snappy {o : WriteOpts} (n : Nat) (hc : o.codec = .snappy) (hpg : o.pageRows ≤ 2 ^ 27) : CodecOK o n PageSmall :=
  codecOK_packed n (by rw [hc]; decide) hpg

/-! ## O tamanho descomprimido -/

/-- O Snappy não encolhe mais de 64 vezes. -/
theorem compress_ratio {t : ByteArray} (ht : t.size ≤ 2 ^ 31) : t.size ≤ 64 * (Snappy.compress t).size := by
  obtain ⟨e, e1, _, _, _, e5⟩ := Snappy.compress_spec ht
  omega

/-- Nenhum codec do escritor encolhe uma página mais de 64 vezes. -/
theorem body_ratio (cd : Codec) {t : ByteArray} (ht : t.size ≤ 2 ^ 31) : t.size ≤ 64 * (compressBody cd t).size := by
  cases cd with
  | uncompressed => simp only [compressBody]; omega
  | snappy => exact compress_ratio ht
  | zstd => exact Zstd.compress_ratio t

theorem page_usize_le (o : WriteOpts) (typ : Nat) {usize : Nat} {body : Pieces} (sub : Nat × W)
    (h : usize ≤ 64 * Pieces.size body) : (page o typ usize body sub).2 ≤ 64 * Pieces.size (page o typ usize body sub).1 := by
  unfold page
  dsimp only
  rw [pieces_append]
  simp only [pieces_size #[_], joined, ByteArray.append_empty]; omega

theorem dataPage_usize_packed {o : WriteOpts} (hc : o.codec ≠ .uncompressed) (nr nn enc : Nat) {lv vals : ByteArray}
    (h1 : lv.size ≤ 2 ^ 24 + 16) (h2 : vals.size ≤ 2 ^ 30) :
    (dataPage o nr nn enc lv vals).2 ≤ 64 * Pieces.size (dataPage o nr nn enc lv vals).1 := by
  have r1 := body_ratio o.codec (t := vals) (by omega)
  have r2 := body_ratio o.codec (t := wr32 (ByteArray.replicate 4 0) 0 lv.size.toUInt32 ++ lv ++ vals) (by
    simp only [ByteArray.size_append, size_wr32, Buf.size_replicate]; omega)
  simp only [ByteArray.size_append, size_wr32, Buf.size_replicate] at r2
  unfold dataPage
  split
  · refine page_usize_le _ _ _ ?_
    simp only [pieces_size, joined, ByteArray.append_empty, ByteArray.size_append]; omega
  · refine page_usize_le _ _ _ ?_
    simp only [packed_ne hc, Bool.false_eq_true, ↓reduceIte, pieces_size, joined, ByteArray.append_empty,
      ByteArray.size_append, size_wr32, Buf.size_replicate]; omega

theorem dataPage_usize_snappy {o : WriteOpts} (hc : o.codec = .snappy) (nr nn enc : Nat) {lv vals : ByteArray}
    (h1 : lv.size ≤ 2 ^ 24 + 16) (h2 : vals.size ≤ 2 ^ 30) :
    (dataPage o nr nn enc lv vals).2 ≤ 64 * Pieces.size (dataPage o nr nn enc lv vals).1 :=
  dataPage_usize_packed (by rw [hc]; decide) nr nn enc h1 h2

theorem encodeChunk_usize_packed {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hd : o.dictionary = false)
    (hc : o.codec ≠ .uncompressed) (hpg : o.pageRows ≤ 2 ^ 27) (hF : Fixed c n w src) {a b : Nat} (ha : a % 8 = 0) (hb : b ≤ n) :
    (encodeChunk o c a b).usize ≤ 64 * (encodeChunk o c a b).size := by
  refine (encodeChunk_limitsK (K := fun u z => u ≤ 64 * z) (Nat.le_refl _) (fun h1 h2 => by omega) hd hF.vals a b ?_).1
  intro x hx nn
  rw [pageBounds_eq] at hx
  obtain ⟨x1, x2, x3⟩ := boundsFrom_P (P := PageSmall) (I := fun s => s % 8 = 0) (by omega) (fun s h => by omega)
    (fun s e h1 h2 => ⟨h1, by omega⟩) _ a ha x hx
  obtain ⟨h1, h2⟩ := sizes_small hF x1 x2 (by omega)
  exact dataPage_usize_packed hc _ _ _ h1 h2

theorem encodeChunk_usize_snappy {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hd : o.dictionary = false)
    (hc : o.codec = .snappy) (hpg : o.pageRows ≤ 2 ^ 27) (hF : Fixed c n w src) {a b : Nat} (ha : a % 8 = 0) (hb : b ≤ n) :
    (encodeChunk o c a b).usize ≤ 64 * (encodeChunk o c a b).size :=
  encodeChunk_usize_packed hd (by rw [hc]; decide) hpg hF ha hb

theorem sum_le_mul {α : Type} (k : Nat) (f g : α → Nat) : ∀ (l : List α), (∀ x ∈ l, f x ≤ k * g x) → (l.map f).sum ≤ k * (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

theorem fixed_list {σ : Schema} {n : Nat} (cs : Cols σ n) (h : ∀ p ∈ σ, 0 < width p.2) (hn : n * 8 < USize.size) :
    ∀ c ∈ rawList cs, ∃ w src, Fixed c n w src := by
  induction cs with
  | nil => intro c hc; simp [rawList] at hc
  | @cons n σ nm t d rest ih =>
    intro c hc
    simp only [rawList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨_, _, fixed_rawOf nm d (h _ List.mem_cons_self) hn⟩
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hn c hc

/-! ## Ida e volta -/

/-- O que a ida e volta supõe, com ou sem compressão: opções sem dicionário, páginas de até 2²⁷ linhas (o padrão é 2¹⁷), schema
só com colunas de largura fixa (int32, int64, float32, float64 e timestamp), com ou sem nulos, nomes diferentes e
tamanhos que cabem no formato e na memória. O limite de 2⁵⁸ bytes garante que o tamanho descomprimido, até 64 vezes
maior, cabe nos 64 bits do rodapé. -/
structure WritableCodec {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  dictionary : o.dictionary = false
  pageRows : o.pageRows ≤ 2 ^ 27
  names : σ.Distinct
  cols : ∀ p ∈ σ, 0 < width p.2
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o < USize.size
  total : fileSize df o < 2 ^ 58

theorem footerFits_of_packed {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (hc : o.codec ≠ .uncompressed) (h : WritableCodec df o) :
    FooterFits (rawCols df.cols #[]) df.nrows o := by
  refine footerFits_of_usize h.dictionary (fun x hx => ?_) (fixed_vals _ h.cols) h.ncols h.nameSize h.footer h.file
  have hle := chunksSize_le df o x hx
  have ht := h.total
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  unfold groupsOf at hy
  rw [pageBounds_eq] at hy
  obtain ⟨y1, y2, y3⟩ := boundsFrom_P (P := fun s _ => s % 8 = 0) (I := fun s => s % 8 = 0) (by omega) (fun s h => by omega)
    (fun s e h1 h2 => h1) _ 0 rfl y hy
  have hk : chunksUsize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList ≤
      64 * chunksSize ((rawCols df.cols #[]).zip ((rawCols df.cols #[]).map fun c => encodeChunk o c y.1 y.2)).toList := by
    unfold chunksUsize chunksSize
    rw [Array.toList_zip, Array.toList_map, zip_map_self]
    refine sum_le_mul _ _ _ _ fun z hz => ?_
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hz
    rw [rawCols_eq, List.nil_append] at hcm
    obtain ⟨w, src, hF⟩ := fixed_list _ h.cols df.small c hcm
    exact encodeChunk_usize_packed h.dictionary hc h.pageRows hF y1 y3
  dsimp only at hle ⊢; omega

theorem footerFits_of_codec {σ : Schema} {df : DataFrame σ} {o : WriteOpts} (hc : o.codec = .snappy) (h : WritableCodec df o) :
    FooterFits (rawCols df.cols #[]) df.nrows o := footerFits_of_packed (by rw [hc]; decide) h

/-- **Ida e volta, com ou sem compressão:** gravar um dataframe de colunas de largura fixa, com ou sem nulos, em qualquer codec do
escritor, e ler o resultado, com ou sem paralelismo, devolve as mesmas linhas, na mesma ordem. -/
theorem read_write_codec {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WritableCodec df o) (parallel : Bool := true) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  by_cases hc : o.codec = .uncompressed
  · have := h.pageRows
    exact read_write_fixed df o ⟨h.dictionary, hc, by omega, h.names, h.cols, h.ncols, h.nameSize, h.footer, h.file⟩ parallel
  · exact read_write_of df o h.dictionary (codecOK_packed _ hc h.pageRows) (footerFits_of_packed hc h) h.names h.cols parallel

end Tabulean.Parquet
