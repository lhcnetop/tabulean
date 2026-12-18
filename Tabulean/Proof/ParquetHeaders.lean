import Tabulean.Proof.ParquetThrift
import Tabulean.IO.ParquetWrite

/-! # Ida e volta dos metadados que o escritor grava

`readStruct_encode` aplicado aos valores do escritor: cabeçalhos de página (`pageHeader_roundtrip`)
e rodapé (`fileMeta_roundtrip`). As hipóteses são só limites de tamanho, muito acima do que cabe em
memória; nomes de coluna, por exemplo, com menos de 2⁶⁴ bytes. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.Thrift.W

theorem zigzag_nat {n : Nat} (h : n < 2 ^ 64) : W.zigzag (n : Int) < 128 ^ 10 := by
  unfold W.zigzag
  have : (128 : Nat) ^ 10 = 2 ^ 70 := by decide
  rw [this]; simp; omega

theorem zigzag_i32 (c : UInt32) : W.zigzag (toI32 c) < 128 ^ 10 := by
  unfold W.zigzag toI32
  have := c.toNat_lt
  have e : (128 : Nat) ^ 10 = 2 ^ 70 := by decide
  rw [e]; split <;> split <;> omega

theorem size_ok {n : Nat} (h : n < 2 ^ 64) : n < 128 ^ 10 := by
  have e : (128 : Nat) ^ 10 = 2 ^ 70 := by decide
  omega

theorem lt64 {n : Nat} (h : Nat.ble (n + 1) (2 ^ 64) = true) : n < 2 ^ 64 := Nat.le_of_ble_eq_true h

/-- Listas: todos do mesmo tipo e todos cabem. -/
theorem wfs_of_forall (et : UInt8) (xs : List W) (h : ∀ x ∈ xs, x.ctype = et ∧ x.WF) : WFs et xs := by
  induction xs with
  | nil => simp only [WFs]
  | cons x xs ih =>
    simp only [WFs]
    exact ⟨(h x List.mem_cons_self).1, (h x List.mem_cons_self).2, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem wff_of_forall (fs : List (Nat × W)) (h : ∀ f ∈ fs, f.1 < 2 ^ 64 ∧ f.2.WF) : WFf fs := by
  induction fs with
  | nil => simp only [WFf]
  | cons f fs ih =>
    obtain ⟨id, v⟩ := f
    simp only [WFf]
    have := h (id, v) List.mem_cons_self
    exact ⟨zigzag_nat this.1, this.2, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem wf_struct (fs : Array (Nat × W)) (h : ∀ f ∈ fs.toList, f.1 < 2 ^ 64 ∧ f.2.WF) : (W.struct fs).WF := by
  simp only [WF]; exact wff_of_forall _ h

theorem wf_list (et : UInt8) (xs : Array W) (het : et < 16) (hs : xs.size < 2 ^ 64)
    (h : ∀ x ∈ xs.toList, x.ctype = et ∧ x.WF) : (W.list et xs).WF := by
  simp only [WF]; exact ⟨het, size_ok hs, wfs_of_forall _ _ h⟩

theorem wf_nat32 {n : Nat} (h : n < 2 ^ 64) : (W.i32 n).WF := by simp only [WF]; exact zigzag_nat h
theorem wf_nat64 {n : Nat} (h : n < 2 ^ 64) : (W.i64 n).WF := by simp only [WF]; exact zigzag_nat h
theorem wf_bin {b : ByteArray} (h : b.size < 2 ^ 64) : (W.bin b).WF := by simp only [WF]; exact size_ok h
theorem wf_bool (b : Bool) : (W.bool b).WF := by simp only [WF]
theorem wf_empty : W.empty.WF := wf_struct _ (by simp)

/-! ## Cabeçalhos de página -/

theorem wf_pageHeader {typ usize csize : Nat} {crc : Option UInt32} {sub : Nat × W} (h1 : typ < 2 ^ 64)
    (h2 : usize < 2 ^ 64) (h3 : csize < 2 ^ 64) (h4 : sub.1 < 2 ^ 64) (h5 : sub.2.WF) :
    (W.struct (pageHeader typ usize csize crc sub)).WF := by
  apply wf_struct
  intro f hf
  unfold pageHeader at hf
  cases crc with
  | none =>
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, wf_nat32 h1⟩
    · exact ⟨lt64 rfl, wf_nat32 h2⟩
    · exact ⟨lt64 rfl, wf_nat32 h3⟩
    · exact ⟨h4, h5⟩
  | some c =>
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, wf_nat32 h1⟩
    · exact ⟨lt64 rfl, wf_nat32 h2⟩
    · exact ⟨lt64 rfl, wf_nat32 h3⟩
    · exact ⟨lt64 rfl, by simp only [WF]; exact zigzag_i32 c⟩
    · exact ⟨h4, h5⟩

/-- Cabeçalho específico das páginas V1 (4 inteiros) e de dicionário (2). -/
theorem wf_dataHeaderV1 {nrows enc : Nat} (h1 : nrows < 2 ^ 64) (h2 : enc < 2 ^ 64) :
    (W.struct #[(1, .i32 nrows), (2, .i32 enc), (3, .i32 3), (4, .i32 3)]).WF := by
  apply wf_struct
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨lt64 rfl, wf_nat32 h1⟩
  · exact ⟨lt64 rfl, wf_nat32 h2⟩
  · exact ⟨lt64 rfl, wf_nat32 (n := 3) (by decide)⟩
  · exact ⟨lt64 rfl, wf_nat32 (n := 3) (by decide)⟩

theorem wf_dataHeaderV2 {nrows nnull enc lv : Nat} {c : Bool} (h1 : nrows < 2 ^ 64) (h2 : nnull < 2 ^ 64)
    (h3 : enc < 2 ^ 64) (h4 : lv < 2 ^ 64) :
    (W.struct #[(1, .i32 nrows), (2, .i32 nnull), (3, .i32 nrows), (4, .i32 enc), (5, .i32 lv), (6, .i32 0),
      (7, .bool c)]).WF := by
  apply wf_struct
  intro f hf
  simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lt64 rfl, wf_nat32 h1⟩
  · exact ⟨lt64 rfl, wf_nat32 h2⟩
  · exact ⟨lt64 rfl, wf_nat32 h1⟩
  · exact ⟨lt64 rfl, wf_nat32 h3⟩
  · exact ⟨lt64 rfl, wf_nat32 h4⟩
  · exact ⟨lt64 rfl, wf_nat32 (n := 0) (by decide)⟩
  · exact ⟨lt64 rfl, wf_bool c⟩

theorem wf_dictHeader {n : Nat} (h : n < 2 ^ 64) : (W.struct #[(1, .i32 n), (2, .i32 0)]).WF := by
  apply wf_struct
  intro f hf
  simp at hf
  rcases hf with rfl | rfl
  · exact ⟨lt64 rfl, wf_nat32 h⟩
  · exact ⟨lt64 rfl, wf_nat32 (n := 0) (by decide)⟩

/-- O cabeçalho de página que `page` grava é lido de volta igual, em qualquer posição do arquivo. -/
theorem pageHeader_roundtrip (pre suf : ByteArray) {typ usize csize : Nat} {crc : Option UInt32} {sub : Nat × W}
    (h1 : typ < 2 ^ 64) (h2 : usize < 2 ^ 64) (h3 : csize < 2 ^ 64) (h4 : sub.1 < 2 ^ 64) (h5 : sub.2.WF) :
    let w := W.struct (pageHeader typ usize csize crc sub)
    readStruct (pre ++ W.encode w ++ suf) pre.size = .ok (w.toVal, pre.size + (W.encode w).size) :=
  readStruct_encode pre suf _ (wf_pageHeader h1 h2 h3 h4 h5)

/-! ## Rodapé -/

theorem wf_schemaElem (c : RawCol) (h : c.name.toUTF8.size < 2 ^ 64) : (schemaElem c).WF := by
  have hn : (W.str c.name).WF := wf_bin h
  have hp : (W.i32 (physOf c.t)).WF := wf_nat32 (by rw [physOf]; cases c.t.prim <;> decide)
  have h1 : (W.i32 1).WF := wf_nat32 (n := 1) (by decide)
  have h0 : (W.i32 0).WF := wf_nat32 (n := 0) (by decide)
  have hs : (W.struct #[(1, .empty)]).WF := wf_struct _ (by intro f hf; simp at hf; subst hf; exact ⟨lt64 rfl, wf_empty⟩)
  have ht (j k : Nat) (hj : j < 2 ^ 64) (hk : k < 2 ^ 64) : (W.struct #[(j, .struct #[(1, .bool false), (2, .struct #[(k, .empty)])])]).WF := by
    refine wf_struct _ (by
      intro f hf; simp at hf; subst hf
      refine ⟨hj, wf_struct _ ?_⟩
      intro f hf; simp at hf
      rcases hf with rfl | rfl
      · exact ⟨lt64 rfl, wf_bool _⟩
      · exact ⟨lt64 rfl, wf_struct _ (by intro f hf; simp at hf; subst hf; exact ⟨hk, wf_empty⟩)⟩)
  unfold schemaElem
  apply wf_struct
  intro f hf
  cases hc : c.t <;> rw [hc] at hf hp <;> simp at hf
  case utf8 =>
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, h0⟩
    · exact ⟨lt64 rfl, hs⟩
  case timestamp | timestampMs | timestampNs | time =>
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, ht _ _ (by decide) (by decide)⟩
  case decimal p s ok =>
    have h5 : (W.i32 5).WF := wf_nat32 (n := 5) (by decide)
    have hP : (W.i32 p).WF := wf_nat32 (n := p) (by have := ok.2.1; omega)
    have hS : (W.i32 s).WF := wf_nat32 (n := s) (by have := ok.2.1; have := ok.2.2; omega)
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, h5⟩
    · exact ⟨lt64 rfl, hS⟩
    · exact ⟨lt64 rfl, hP⟩
    · exact ⟨lt64 rfl, wf_struct _ (by
        intro f hf; simp at hf; subst hf
        exact ⟨lt64 rfl, wf_struct _ (by
          intro f hf; simp at hf
          rcases hf with rfl | rfl
          · exact ⟨lt64 rfl, hS⟩
          · exact ⟨lt64 rfl, hP⟩)⟩)⟩
  case decimal128 p s ok =>
    have h5 : (W.i32 5).WF := wf_nat32 (n := 5) (by decide)
    have h7 : (W.i32 7).WF := wf_nat32 (n := 7) (by decide)
    have h16 : (W.i32 16).WF := wf_nat32 (n := 16) (by decide)
    have hP : (W.i32 p).WF := wf_nat32 (n := p) (by have := ok.2.1; omega)
    have hS : (W.i32 s).WF := wf_nat32 (n := s) (by have := ok.2.1; have := ok.2.2; omega)
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, h7⟩
    · exact ⟨lt64 rfl, h16⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, h5⟩
    · exact ⟨lt64 rfl, hS⟩
    · exact ⟨lt64 rfl, hP⟩
    · exact ⟨lt64 rfl, wf_struct _ (by
        intro f hf; simp at hf; subst hf
        exact ⟨lt64 rfl, wf_struct _ (by
          intro f hf; simp at hf
          rcases hf with rfl | rfl
          · exact ⟨lt64 rfl, hS⟩
          · exact ⟨lt64 rfl, hP⟩)⟩)⟩
  case date =>
    have h6 : (W.i32 6).WF := wf_nat32 (n := 6) (by decide)
    have hd : (W.struct #[(6, .empty)]).WF := wf_struct _ (by intro f hf; simp at hf; subst hf; exact ⟨lt64 rfl, wf_empty⟩)
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, h6⟩
    · exact ⟨lt64 rfl, hd⟩
  case int8 | int16 | uint8 | uint16 | uint32 | uint64 =>
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩
    · exact ⟨lt64 rfl, wf_nat32 (by decide)⟩
  all_goals
    rcases hf with rfl | rfl | rfl
    · exact ⟨lt64 rfl, hp⟩
    · exact ⟨lt64 rfl, h1⟩
    · exact ⟨lt64 rfl, hn⟩

theorem wf_statsW {nulls : Nat} {mm : Option (ByteArray × ByteArray)} (h : nulls < 2 ^ 64)
    (hm : ∀ x, mm = some x → x.1.size < 2 ^ 64 ∧ x.2.size < 2 ^ 64) : (statsW nulls mm).WF := by
  unfold statsW
  apply wf_struct
  intro f hf
  cases mm with
  | none => simp at hf; subst hf; exact ⟨lt64 rfl, wf_nat64 h⟩
  | some x =>
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨lt64 rfl, wf_nat64 h⟩
    · exact ⟨lt64 rfl, wf_bin (hm x rfl).2⟩
    · exact ⟨lt64 rfl, wf_bin (hm x rfl).1⟩

/-- Limites de tamanho de um column chunk já codificado, gravado em `off`. -/
structure ChunkFits (ch : ChunkOut) (off : Nat) : Prop where
  dataOff : off + ch.dictLen.getD 0 < 2 ^ 64
  numValues : ch.numValues < 2 ^ 64
  usize : ch.usize < 2 ^ 64
  size : ch.size < 2 ^ 64
  encs : ch.encodings.size < 2 ^ 64 ∧ ∀ e ∈ ch.encodings.toList, e < 2 ^ 64
  stats : ch.stats.WF

theorem wf_columnChunk {c : RawCol} {codec : Codec} {ch : ChunkOut} {off : Nat} (hn : c.name.toUTF8.size < 2 ^ 64)
    (h : ChunkFits ch off) : (columnChunk c codec ch off).WF := by
  have hoff : off < 2 ^ 64 := by have := h.dataOff; omega
  have hp : (W.i32 (physOf c.t)).WF := wf_nat32 (by rw [physOf]; cases c.t.prim <;> decide)
  have he : (W.list 5 (ch.encodings.map fun (e : Nat) => W.i32 (e : Int))).WF := by
    refine wf_list _ _ (by decide) (by simpa using h.encs.1) ?_
    intro x hx
    simp at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨rfl, wf_nat32 (h.encs.2 e (by simpa using he))⟩
  have hnm : (W.list 8 #[.str c.name]).WF := by
    refine wf_list _ _ (by decide) (lt64 rfl) ?_
    intro x hx; simp at hx; subst hx; exact ⟨rfl, wf_bin hn⟩
  have hc : (W.i32 codec.id).WF := wf_nat32 (by cases codec <;> decide)
  unfold columnChunk
  apply wf_struct
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨lt64 rfl, wf_nat64 hoff⟩
  · refine ⟨lt64 rfl, wf_struct _ ?_⟩
    intro f hf
    cases hd : ch.dictLen with
    | none =>
      have hdo := h.dataOff
      rw [hd] at hf hdo
      simp at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨lt64 rfl, hp⟩
      · exact ⟨lt64 rfl, he⟩
      · exact ⟨lt64 rfl, hnm⟩
      · exact ⟨lt64 rfl, hc⟩
      · exact ⟨lt64 rfl, wf_nat64 h.numValues⟩
      · exact ⟨lt64 rfl, wf_nat64 h.usize⟩
      · exact ⟨lt64 rfl, wf_nat64 h.size⟩
      · exact ⟨lt64 rfl, wf_nat64 hoff⟩
      · exact ⟨lt64 rfl, h.stats⟩
    | some d =>
      have hdo := h.dataOff
      rw [hd] at hf hdo
      simp at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨lt64 rfl, hp⟩
      · exact ⟨lt64 rfl, he⟩
      · exact ⟨lt64 rfl, hnm⟩
      · exact ⟨lt64 rfl, hc⟩
      · exact ⟨lt64 rfl, wf_nat64 h.numValues⟩
      · exact ⟨lt64 rfl, wf_nat64 h.usize⟩
      · exact ⟨lt64 rfl, wf_nat64 h.size⟩
      · exact ⟨lt64 rfl, wf_nat64 (n := off + d) hdo⟩
      · exact ⟨lt64 rfl, wf_nat64 hoff⟩
      · exact ⟨lt64 rfl, h.stats⟩

theorem wf_rowGroupW {ccs : Array W} {usize rows start size g : Nat} (hs : ccs.size < 2 ^ 64)
    (hc : ∀ x ∈ ccs.toList, x.ctype = 12 ∧ x.WF) (h1 : usize < 2 ^ 64) (h2 : rows < 2 ^ 64) (h3 : start < 2 ^ 64)
    (h4 : size < 2 ^ 64) (h5 : g < 2 ^ 64) : (rowGroupW ccs usize rows start size g).WF := by
  unfold rowGroupW
  apply wf_struct
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lt64 rfl, wf_list _ _ (by decide) hs hc⟩
  · exact ⟨lt64 rfl, wf_nat64 h1⟩
  · exact ⟨lt64 rfl, wf_nat64 h2⟩
  · exact ⟨lt64 rfl, wf_nat64 h3⟩
  · exact ⟨lt64 rfl, wf_nat64 h4⟩
  · exact ⟨lt64 rfl, wf_nat32 h5⟩

theorem wf_fileMeta {cols : Array RawCol} {n : Nat} {rgs : Array W} (hcols : cols.size + 1 < 2 ^ 64)
    (hnm : ∀ c ∈ cols.toList, c.name.toUTF8.size < 2 ^ 64) (hn : n < 2 ^ 64) (hr : rgs.size < 2 ^ 64)
    (hrg : ∀ x ∈ rgs.toList, x.ctype = 12 ∧ x.WF) : (W.struct (fileMetaFields cols n rgs)).WF := by
  have hroot : (W.struct #[(4, .str "schema"), (5, .i32 cols.size)]).WF := by
    refine wf_struct _ ?_
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨lt64 rfl, wf_bin (by decide +kernel)⟩
    · exact ⟨lt64 rfl, wf_nat32 (by omega)⟩
  unfold fileMetaFields
  apply wf_struct
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lt64 rfl, wf_nat32 (n := 2) (by decide)⟩
  · refine ⟨lt64 rfl, wf_list _ _ (by decide) (by simp; omega) ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | ⟨c, hc, rfl⟩
    · exact ⟨rfl, hroot⟩
    · exact ⟨rfl, wf_schemaElem c (hnm c (by simpa using hc))⟩
  · exact ⟨lt64 rfl, wf_nat64 hn⟩
  · exact ⟨lt64 rfl, wf_list _ _ (by decide) hr hrg⟩
  · exact ⟨lt64 rfl, wf_bin (by decide +kernel)⟩
  · refine ⟨lt64 rfl, wf_list _ _ (by decide) (by simp; omega) ?_⟩
    intro x hx
    simp at hx
    obtain ⟨_, rfl⟩ := hx
    exact ⟨rfl, wf_struct _ (by intro f hf; simp at hf; subst hf; exact ⟨lt64 rfl, wf_empty⟩)⟩

/-- O rodapé que `writeRaw` grava é lido de volta igual, em qualquer posição do arquivo. -/
theorem fileMeta_roundtrip (pre suf : ByteArray) {cols : Array RawCol} {n : Nat} {rgs : Array W}
    (hcols : cols.size + 1 < 2 ^ 64) (hnm : ∀ c ∈ cols.toList, c.name.toUTF8.size < 2 ^ 64) (hn : n < 2 ^ 64)
    (hr : rgs.size < 2 ^ 64) (hrg : ∀ x ∈ rgs.toList, x.ctype = 12 ∧ x.WF) :
    let w := W.struct (fileMetaFields cols n rgs)
    readStruct (pre ++ W.encode w ++ suf) pre.size = .ok (w.toVal, pre.size + (W.encode w).size) :=
  readStruct_encode pre suf _ (wf_fileMeta hcols hnm hn hr hrg)

end Tabulean.Parquet
