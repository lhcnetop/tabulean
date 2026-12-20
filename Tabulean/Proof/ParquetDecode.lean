import Tabulean.Proof.ParquetLevels

/-! # Os valores de uma página voltam como foram gravados

`decodePage_plain`: colunas de largura fixa (int32, int64, float32, float64, timestamp), sem nulos,
PLAIN e sem compressão, em páginas V1 ou V2. É a etapa 2 de `docs/parquet-ida-e-volta.md`, página a
página; falta juntar as páginas na coluna. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.IO

/-- Copiar um trecho do meio do arquivo é copiar o trecho. -/
theorem copySlice_mid (A V B d : ByteArray) (o : Nat) (ex : Bool) :
    (A ++ V ++ B).copySlice A.size d o V.size ex = V.copySlice 0 d o V.size ex := by
  rw [ByteArray.copySlice_eq_append, ByteArray.copySlice_eq_append]
  have e1 : (A ++ V ++ B).extract A.size (A.size + V.size) = V := by
    have := ByteArray.extract_append_size_add (a := A) (b := V ++ B) (i := 0) (j := V.size)
    rw [Nat.add_zero] at this
    rw [ByteArray.append_assoc, this]
    simp [ByteArray.extract_append]
  have e2 : min V.size ((A ++ V ++ B).data.size - A.size) = V.size := by
    simp only [ByteArray.size_data, ByteArray.size_append]; omega
  have e3 : min V.size (V.data.size - 0) = V.size := by simp
  rw [e1, e2, e3]; simp

theorem length_venc (k : Nat) : ∀ v, (venc k v).length ≤ k := by
  induction k with
  | zero => intro v; simp [venc]
  | succ k ih => intro v; unfold venc; split <;> simp; exact ih _

theorem holds_mid (A B : ByteArray) (l : List UInt8) : Holds (A ++ ByteArray.mk l.toArray ++ B) A.size l := by
  intro i hi
  have hs : (ByteArray.mk l.toArray).size = l.length := by simp [← ByteArray.size_data]
  rw [gb_lt (by simp only [ByteArray.size_append]; omega), ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega)]
  simp [ByteArray.getElem_eq_getElem_data]

/-- PLAIN e dicionário passam por `asPlain` como vieram. -/
theorem fullWidth_0 {t : DType} {w : Nat} (ht : width t = w) (b : ByteArray) {n s e : Nat} (h : ¬ e - s < n * w) :
    fullWidth t 0 n b s e = .ok (0, b, s, e) := by
  subst ht
  unfold fullWidth
  rw [ite_eq_left (show 0 < encBig by decide)]
  cases t
  case decimal p q ok =>
    simp only [↓reduceIte]
    exact ite_eq_right fun h' => h h'.1
  all_goals rfl

theorem asPlain_0 {t : DType} {w : Nat} (ht : width t = w) (b : ByteArray) {pres s e : Nat} (h : ¬ e - s < pres * w) :
    asPlain t 0 pres b s e = .ok (0, b, s, e) := by
  subst ht
  cases t
  case decimal p q ok =>
    unfold asPlain
    exact fullWidth_0 rfl b h
  all_goals rfl
/-- A página PLAIN como o escritor a grava: decimal de 128 bits passa como veio (16 bytes big-endian),
os outros tipos como PLAIN comum. -/
theorem asPlain_page {t : DType} {w : Nat} (ht : width t = w) (b : ByteArray) {pres s e : Nat} (he : e - s = pres * w)
    (heb : e ≤ b.size) (hb : b.size < USize.size) :
    asPlain t (pageEnc (physOf t) 0) pres b s e = .ok (0, b, s, e) := by
  cases t
  case decimal128 p q ok =>
    simp only [width] at ht; subst ht
    have h7 : pageEnc (physOf (.decimal128 p q ok)) 0 = encBig := rfl
    rw [h7]
    unfold asPlain fullWidth
    simp [encBig, he, heb, hb]
  all_goals
    rw [pageEnc_ne (by simp [physOf, DType.prim])]
    exact asPlain_0 ht b (by omega)
theorem asPlain_8 (t : DType) (pres : Nat) (b : ByteArray) (s e : Nat) : asPlain t 8 pres b s e = .ok (8, b, s, e) := by cases t <;> rfl
theorem asPlain_bool (enc pres : Nat) (b : ByteArray) (s e : Nat) : asPlain .bool enc pres b s e = .ok (enc, b, s, e) := by
  unfold asPlain; split <;> first | rfl | simp_all

/-- Uma página PLAIN sem nulos, já localizada: níveis em `lb[ls, le)` e valores `V` em `vb[vs, ve)`. -/
theorem decodeInto_dense {t : DType} {w : Nat} (ht : width t = w) (hw : 0 < w) (A V B : ByteArray) (pg : Page)
    (row : Nat) (st : ColState) (d : Option Dict) (he : pg.enc = pageEnc (physOf t) 0) (hV : V.size = pg.nv * w)
    (hn : pg.nv * 2 < 128 ^ 10) (hu : (pg.nv + 7) / 8 + 8 < USize.size)
    (hbs : (A ++ ByteArray.mk (denseLevels pg.nv).toArray ++ V ++ B).size < USize.size) :
    let lv := ByteArray.mk (denseLevels pg.nv).toArray
    ∃ valid, decodeInto t true d pg
      { lb := A ++ lv ++ V ++ B, ls := A.size, le := A.size + lv.size, vb := A ++ lv ++ V ++ B, vs := A.size + lv.size,
        ve := A.size + lv.size + V.size } row st =
      .ok { vals := V.copySlice 0 st.vals (row * w) (pg.nv * w) false, valid, nulls := st.nulls } := by
  intro lv
  have hls : lv.size = (denseLevels pg.nv).length := by simp [lv, ← ByteArray.size_data]
  have hh : Holds (A ++ lv ++ V ++ B) A.size (denseLevels pg.nv) := by
    have := holds_mid A (V ++ B) (denseLevels pg.nv)
    rwa [← ByteArray.append_assoc] at this
  obtain ⟨bm, hd⟩ := defLevels_dense hn hu hh
  have hc := copySlice_mid (A ++ lv) V B st.vals (row * w) false
  rw [hV, ByteArray.size_append] at hc
  refine ⟨K.setRange st.valid row (row + pg.nv), ?_⟩
  unfold decodeInto
  have hve : ¬ A.size + lv.size + V.size - (A.size + lv.size) < pg.nv * w := by omega
  have hP := asPlain_page ht (A ++ lv ++ V ++ B) (pres := pg.nv) (s := A.size + lv.size) (e := A.size + lv.size + V.size)
    (by omega) (by simp only [ByteArray.size_append]; omega) hbs
  rw [← he] at hP
  cases t <;> simp [width] at ht <;> first
    | (exfalso; omega)
    | (subst ht
       rw [← hls] at hd
       simp only [↓reduceIte, hd]
       simp only [bind, Except.bind, pure, Except.pure, hP, hve, ↓reduceIte, width, beq_self_eq_true, Bool.not_true,
         Bool.false_eq_true, hc, Nat.sub_self, Nat.add_zero]
       rfl)

theorem wr32_zeros (v : UInt32) : wr32 (ByteArray.replicate 4 0) 0 v = le32 v := by
  have hz : (ByteArray.replicate 4 0).size = 4 := Buf.size_replicate _ _
  have hu : 4 < USize.size := by
    unfold USize.size; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [wr32_eq _ _ _ (by omega) (by omega), hz]
  simp

/-- O que `scanChunk` registra da página das linhas `[s, e)`, gravada em `pos`. -/
def plainRec (o : WriteOpts) (c : RawCol) (s e pos row : Nat) (ph : Nat := 0) : Page :=
  let p := plainPage o c s e
  { v2 := o.pageV2, body := pos + p.header.size, csize := p.body.size, usize := p.usize, nv := e - s, enc := pageEnc ph 0
    dl := if o.pageV2 then (E.defLevels c.valid s e (E.countValid c.valid s e)).size else 0
    rl := 0, compressed := if o.pageV2 then o.codec != .uncompressed else true, row }

theorem record_plainPage (o : WriteOpts) (c : RawCol) (s e pos row : Nat) (d : Option DictPage) (ps : Array Page) (ph : Nat := 0) :
    (plainPage o c s e).record pos row d ps ph = (d, ps.push (plainRec o c s e pos row ph)) := by
  unfold plainRec WPage.record plainPage dataPageOf
  cases h : o.pageV2 <;> rfl

/-- Onde estão os níveis e os valores de uma página gravada, V1 ou V2, sem compressão. -/
theorem pageBuf_plain {o : WriteOpts} {c : RawCol} {w : Nat} {src : ByteArray} (hc : o.codec = .uncompressed)
    (hf : c.vals = .fixed w src) (s e : Nat) (pre suf : ByteArray)
    (hbs : (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size) (row : Nat) (ph : Nat := 0) :
    let cv := E.countValid c.valid s e
    let lv := E.defLevels c.valid s e cv
    let V := E.compactFixed w src c.valid s e cv
    lv.size < 2 ^ 32 →
    let bs := pre ++ (plainPage o c s e).bytes ++ suf
    ∃ A B, bs = A ++ lv ++ V ++ B ∧ pageBuf true bs o.codec.id (plainRec o c s e pre.size row ph) =
      .ok { lb := bs, ls := A.size, le := A.size + lv.size, vb := bs, vs := A.size + lv.size, ve := A.size + lv.size + V.size } := by
  intro cv lv V hlz bs
  have hid : o.codec.id = 0 := by rw [hc]; rfl
  have hlv : E.defLevels c.valid s e (E.countValid c.valid s e) = lv := rfl
  have hvals : E.compactFixed w src c.valid s e (E.countValid c.valid s e) = V := rfl
  clear_value lv V
  cases hp : o.pageV2
  · have hb : (plainPage o c s e).body = le32 lv.size.toUInt32 ++ lv ++ V := by
      unfold plainPage dataPageOf
      simp only [hp, hc, hf, hlv, hvals, wr32_zeros, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, joined,
        ByteArray.append_empty]
    have hus : (plainPage o c s e).usize = 4 + lv.size + V.size := by
      unfold plainPage dataPageOf
      simp only [hp, hf, hlv, hvals, Bool.false_eq_true, ↓reduceIte]
    have e1 : bs = pre ++ (plainPage o c s e).header ++ le32 lv.size.toUInt32 ++ lv ++ V ++ suf := by
      simp only [bs, WPage.bytes, hb, ByteArray.append_assoc]
    have hr := rd32_append (pre ++ (plainPage o c s e).header) (lv ++ V ++ suf) lv.size.toUInt32 (by
      have : pre ++ (plainPage o c s e).header ++ le32 lv.size.toUInt32 ++ (lv ++ V ++ suf) = bs := by
        rw [e1]; simp only [ByteArray.append_assoc]
      rw [this]; exact hbs)
    rw [show pre ++ (plainPage o c s e).header ++ le32 lv.size.toUInt32 ++ (lv ++ V ++ suf) = bs by
      rw [e1]; simp only [ByteArray.append_assoc]] at hr
    refine ⟨pre ++ (plainPage o c s e).header ++ le32 lv.size.toUInt32, suf, e1, ?_⟩
    have hl : lv.size.toUInt32.toNat = lv.size := by simp; omega
    simp only [ByteArray.size_append, size_le32] at hr ⊢
    have g1 : ¬ pre.size + (plainPage o c s e).header.size + (4 + lv.size + V.size) -
        (pre.size + (plainPage o c s e).header.size) < 4 + lv.size + V.size := by omega
    have g2 : ¬ pre.size + (plainPage o c s e).header.size + 4 + lv.size >
        pre.size + (plainPage o c s e).header.size + (4 + lv.size + V.size) := by omega
    have g3 : pre.size + (plainPage o c s e).header.size + (4 + lv.size + V.size) =
        pre.size + (plainPage o c s e).header.size + 4 + lv.size + V.size := by omega
    unfold pageBuf
    simp only [plainRec, hp, hid, decompress, hb, hus, ByteArray.size_append, size_le32, g1, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Except.bind, pure, Except.pure, hr, hl, g2, ↓reduceIte]
    rw [g3]
  · have hb : (plainPage o c s e).body = lv ++ V := by
      unfold plainPage dataPageOf
      simp only [hp, hc, hf, hlv, hvals, ↓reduceIte, joined, compressBody, ByteArray.append_empty]
    have e1 : bs = pre ++ (plainPage o c s e).header ++ lv ++ V ++ suf := by
      simp only [bs, WPage.bytes, hb, ByteArray.append_assoc]
    refine ⟨pre ++ (plainPage o c s e).header, suf, e1, ?_⟩
    unfold pageBuf
    simp only [plainRec, hp, hc, hlv, hb, ByteArray.size_append, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      Nat.add_zero, Nat.add_assoc]
    rfl

/-- **Uma página de largura fixa, sem nulos, PLAIN e sem compressão, volta como foi gravada:** o leitor
copia para as linhas `[row, row + (e - s))` exatamente os bytes das linhas `[s, e)` da coluna original, e
não conta nenhum nulo. A página pode estar em qualquer posição do arquivo, e ser V1 ou V2. -/
theorem decodePage_plain {o : WriteOpts} {c : RawCol} {t : DType} {w : Nat} {src : ByteArray} (hc : o.codec = .uncompressed)
    (hv : c.valid = none) (hf : c.vals = .fixed w src) (ht : width t = w) (hw : 0 < w) {s e : Nat} (hse : s ≤ e)
    (hsrc : e * w ≤ src.size) (pre suf : ByteArray) (hbs : (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size)
    (hn : (e - s) * 2 < 128 ^ 10) (hu : (e - s + 7) / 8 + 8 < USize.size) (row : Nat) (st : ColState) (d : Option Dict) :
    let bs := pre ++ (plainPage o c s e).bytes ++ suf
    let pg := plainRec o c s e pre.size row (physOf t)
    ∃ pb valid, pageBuf true bs o.codec.id pg = .ok pb ∧
      decodeInto t true d pg pb row st =
        .ok { vals := (src.extract (s * w) (e * w)).copySlice 0 st.vals (row * w) ((e - s) * w) false, valid
              nulls := st.nulls } := by
  intro bs pg
  have hV : (src.extract (s * w) (e * w)).size = (e - s) * w := by
    have : s * w ≤ e * w := Nat.mul_le_mul_right _ hse
    rw [ByteArray.size_extract, Nat.sub_mul]; omega
  have hlv : E.defLevels c.valid s e (E.countValid c.valid s e) = ByteArray.mk (denseLevels (e - s)).toArray := by
    rw [hv]; exact defLevels_none ..
  have hlz : (ByteArray.mk (denseLevels (e - s)).toArray).size < 2 ^ 32 := by
    have := length_venc 10 ((e - s) * 2)
    simp only [← ByteArray.size_data, denseLevels, List.size_toArray, List.length_append, List.length_singleton]; omega
  have hvals : E.compactFixed w src c.valid s e (E.countValid c.valid s e) = src.extract (s * w) (e * w) := by
    rw [hv]; rfl
  obtain ⟨A, B, e1, e2⟩ := pageBuf_plain hc hf s e pre suf hbs row (physOf t) (by rw [hlv]; exact hlz)
  rw [hlv, hvals] at e1 e2
  obtain ⟨valid, hk⟩ := decodeInto_dense ht hw A (src.extract (s * w) (e * w)) B pg row st d rfl hV hn hu (by
    have : pg.nv = e - s := rfl
    rw [this, ← e1]; exact hbs)
  have hk' : decodeInto t true d pg
      { lb := A ++ ByteArray.mk (denseLevels (e - s)).toArray ++ src.extract (s * w) (e * w) ++ B, ls := A.size
        le := A.size + (ByteArray.mk (denseLevels (e - s)).toArray).size
        vb := A ++ ByteArray.mk (denseLevels (e - s)).toArray ++ src.extract (s * w) (e * w) ++ B
        vs := A.size + (ByteArray.mk (denseLevels (e - s)).toArray).size
        ve := A.size + (ByteArray.mk (denseLevels (e - s)).toArray).size + (src.extract (s * w) (e * w)).size } row st = _ := hk
  rw [← e1] at hk'
  exact ⟨_, valid, e2, hk'⟩

end Tabulean.Parquet
