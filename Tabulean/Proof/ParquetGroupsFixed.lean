import Tabulean.Proof.ParquetColumnSeq
import Tabulean.Proof.ParquetNullsRoundtrip

/-! # A coluna inteira é a concatenação das colunas dos row groups: largura fixa e booleanos

`runChunks_split`: se a leitura num buffer só dá certo, a de cada row group também dá, com as mesmas linhas.
`runChunks_ok`: se cada row group pode ser lido, um buffer só para todos também pode. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- Linhas dos row groups `l`. -/
def rowsOf (l : List (Nat × Array ColMeta)) : Nat := (l.map (·.1)).sum

theorem rowsOf_append (a b : List (Nat × Array ColMeta)) : rowsOf (a ++ b) = rowsOf a + rowsOf b := by simp [rowsOf]
theorem rowsOf_cons (a : Nat × Array ColMeta) (b : List (Nat × Array ColMeta)) : rowsOf (a :: b) = a.1 + rowsOf b := by simp [rowsOf]

theorem chunkOf_rows {bs : ByteArray} {nm : String} {rg : Nat × Array ColMeta} {ch : Chunk} (h : chunkOf bs nm rg = .ok ch) :
    RowsFrom 0 ch.pages.toList rg.1 := by
  unfold chunkOf at h
  split at h
  · cases h
  · rename_i cm _
    have := scanChunk_shift bs cm 0 rg.1
    rw [h] at this; exact this.2

theorem emptyState_ready (t : DType) (opt : Bool) (n : Nat) : Ready t opt n 0 (emptyState t opt n) := by
  have blank : ∀ (t : DType) k, Blank t (ByteArray.replicate k 0) 0 := by
    intro t k; unfold Blank; split
    · intro i _; exact bitAt_zero (gb_replicate _ _)
    · intro i _; exact gb_replicate _ _
  refine ⟨?_, blank .., fun o => ?_, fun o => ?_⟩
  · unfold VSize emptyState
    dsimp only
    rw [Buf.size_replicate]
    by_cases h : t = .bool
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
  · subst o; simp only [VSize, emptyState, ↓reduceIte]; exact Buf.size_replicate ..
  · subst o; simp only [emptyState, ↓reduceIte]; exact blank ..

/-- O row group `ch`, de `rows` linhas, lido sozinho. -/
def groupRun (t : DType) (opt : Bool) (bs : ByteArray) (rows : Nat) (ch : Chunk) : Except String ColState :=
  runPages t opt (dictOf t bs ch) (pageBuf opt bs ch.codec) 0 ch.pages.toList (emptyState t opt rows)

theorem runChunks_one (t : DType) (opt : Bool) (bs : ByteArray) (rows : Nat) (ch : Chunk) :
    runChunks t opt bs [(0, ch)] (emptyState t opt rows) = groupRun t opt bs rows ch := by
  unfold runChunks groupRun
  cases runPages t opt (dictOf t bs ch) (pageBuf opt bs ch.codec) 0 ch.pages.toList (emptyState t opt rows) <;> rfl

/-- `s` (`rows` linhas) é o trecho de `S` a partir da linha `B`. -/
structure Piece (t : DType) (opt : Bool) (B rows : Nat) (S s : ColState) : Prop where
  ready : Ready t opt rows rows s
  vals : ∀ i < rows, RowEq t S.vals (B + i) s.vals i
  valid : opt = true → ∀ i < rows, bitAt S.valid (B + i) = bitAt s.valid i
  full : opt = true → s.nulls = 0 → ∀ i < rows, bitAt s.valid i = true
  nulls : s.nulls ≤ S.nulls
  req : opt = false → s.nulls = 0

theorem runChunks_split {t : DType} (ht : t ≠ .utf8) {opt : Bool} {bs : ByteArray} {nm : String} {n : Nat} (hn : n * 8 < USize.size) (hnw : n * width t < USize.size) :
    ∀ (l : List (Nat × Array ColMeta)) (B : Nat) (cs : List (Nat × Chunk)) (S S' : ColState), chunksFrom bs nm l B = .ok cs →
      Ready t opt n B S → B + rowsOf l ≤ n → runChunks t opt bs cs S = .ok S' →
      Ready t opt n (B + rowsOf l) S' ∧ S.nulls ≤ S'.nulls ∧ (opt = false → S'.nulls = S.nulls) ∧
      (∀ i < B, RowEq t S'.vals i S.vals i) ∧ (opt = true → ∀ i < B, bitAt S'.valid i = bitAt S.valid i) ∧
      ∀ l1 rg l2, l = l1 ++ rg :: l2 → ∃ ch s, chunkOf bs nm rg = .ok ch ∧ groupRun t opt bs rg.1 ch = .ok s ∧
        Piece t opt (B + rowsOf l1) rg.1 S' s := by
  intro l
  induction l with
  | nil =>
    intro B cs S S' h1 hR _ h2
    cases h1; cases h2
    exact ⟨hR, Nat.le_refl _, fun _ => rfl, fun _ _ => RowEq.refl .., fun _ _ _ => rfl, fun l1 rg l2 h => by simp at h⟩
  | cons rg l ih =>
    intro B cs S S' h1 hR hB h2
    rw [rowsOf_cons] at hB ⊢
    unfold chunksFrom at h1
    cases hc : chunkOf bs nm rg with
    | error e => rw [hc] at h1; cases h1
    | ok ch =>
    cases hl : chunksFrom bs nm l (B + rg.1) with
    | error e => rw [hc, hl] at h1; cases h1
    | ok cs' =>
    rw [hc, hl] at h1; cases h1
    unfold runChunks at h2
    cases hp : runPages t opt (dictOf t bs ch) (pageBuf opt bs ch.codec) B ch.pages.toList S with
    | error e => rw [hp] at h2; cases h2
    | ok S1 =>
    rw [hp] at h2
    obtain ⟨s, k, s1, s2⟩ := runPages_pair ht hn (show rg.1 * 8 < USize.size by omega) hnw
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show rg.1 ≤ n by omega)) hnw) (show B + rg.1 ≤ n by omega)
      (show 0 + rg.1 ≤ rg.1 by omega) (chunkOf_rows hc) (hR.pair (emptyState_ready t opt rg.1)) hp
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (B + rg.1) cs' S1 S' hl s2.readyS (by omega) h2
    have n1 := s2.nS
    have n2 : s.nulls = k := by have := s2.ns; simpa [emptyState] using this
    refine ⟨by rw [← Nat.add_assoc]; exact i1, by omega, fun o => by rw [i3 o, n1, s2.req o]; rfl,
      fun i hi => (i4 i (by omega)).trans (s2.vals.oldS i hi), fun o i hi => ?_, ?_⟩
    · rw [i5 o i (by omega)]
      have := (s2.valid o).oldS i hi
      simpa only [RowEq, ↓reduceIte] using this
    · intro l1 rg' l2 h
      cases l1 with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨ch, s, hc, s1, ?_, fun i hi => ?_, fun o i hi => ?_, fun o h0 i hi => ?_, by omega, fun o => by rw [n2, s2.req o]⟩
        · refine ⟨s2.vals.zs, ?_, fun o => (s2.valid o).zs, fun o => ?_⟩
          · have := s2.vals.blanks; rwa [Nat.zero_add] at this
          · have := (s2.valid o).blanks; rwa [Nat.zero_add] at this
        · have := (i4 (B + i) (by omega)).trans (s2.vals.new i hi)
          rw [Nat.zero_add] at this; exact this
        · have := (s2.valid o).new i hi
          rw [Nat.zero_add] at this
          simp only [RowEq, ↓reduceIte] at this
          show bitAt S'.valid (B + 0 + i) = _
          rw [Nat.add_zero, i5 o _ (by omega), this]
        · have := s2.full o (by omega) i hi
          rwa [Nat.zero_add] at this
      | cons x l1 =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ch', s', j1, j2, j3⟩ := i6 l1 rg' l2 rfl
        refine ⟨ch', s', j1, j2, ?_⟩
        rw [rowsOf_cons, ← Nat.add_assoc]; exact j3

theorem runChunks_ok {t : DType} (ht : t ≠ .utf8) {opt : Bool} {bs : ByteArray} {nm : String} {n : Nat} (hn : n * 8 < USize.size) (hnw : n * width t < USize.size) :
    ∀ (l : List (Nat × Array ColMeta)) (B : Nat) (S : ColState),
      (∀ rg ∈ l, ∃ ch s, chunkOf bs nm rg = .ok ch ∧ groupRun t opt bs rg.1 ch = .ok s) →
      Ready t opt n B S → B + rowsOf l ≤ n → ∃ cs S', chunksFrom bs nm l B = .ok cs ∧ runChunks t opt bs cs S = .ok S' := by
  intro l
  induction l with
  | nil => intro B S _ _ _; exact ⟨[], S, rfl, rfl⟩
  | cons rg l ih =>
    intro B S h hR hB
    rw [rowsOf_cons] at hB
    obtain ⟨ch, s, c1, c2⟩ := h rg (by simp)
    obtain ⟨S1, k, s1, s2⟩ := runPages_pair ht (show rg.1 * 8 < USize.size by omega) hn
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show rg.1 ≤ n by omega)) hnw) hnw (show 0 + rg.1 ≤ rg.1 by omega)
      (show B + rg.1 ≤ n by omega) (chunkOf_rows c1) ((emptyState_ready t opt rg.1).pair hR) c2
    have hR1 : Ready t opt n (B + rg.1) S1 :=
      ⟨s2.vals.zs, s2.vals.blanks, fun o => (s2.valid o).zs, fun o => (s2.valid o).blanks⟩
    obtain ⟨cs, S', e1, e2⟩ := ih (B + rg.1) S1 (fun x hx => h x (by simp [hx])) hR1 (by omega)
    refine ⟨(B, ch) :: cs, S', ?_, ?_⟩
    · unfold chunksFrom; rw [c1, e1]; rfl
    · unfold runChunks; rw [s1]; exact e2

/-! ## Dos bytes aos valores -/

theorem rd64_rowEq {a b : ByteArray} {i j : Nat} (h : ∀ k < 8, gb a (i * 8 + k) = gb b (j * 8 + k)) : rd64 a (i * 8) = rd64 b (j * 8) := by
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [rd64_bytes, rd64_bytes, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- Os buffers que a tarefa de uma coluna devolve. -/
def bufsOf (st : ColState) : ColBufs := { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid }

/-- O valor da linha `i` de um buffer de largura fixa ou de bits. -/
def loadAt (t : DType) (a : ByteArray) (i : Nat) : t.Val :=
  t.ofRaw (match t.layout with
    | .bit => bitAt a i
    | .w8 => (rd32 a (i * 4)).toUInt8
    | .w16 => (rd32 a (i * 4)).toUInt16
    | .w32 => rd32 a (i * 4)
    | .w64 => rd64 a (i * 8)
    | .str => ""
    | .w128 => ⟨be8 a (i * 16 + 15), (be8 a (i * 16 + 7)).toInt64⟩)

theorem loadAt_congr {t : DType} {a b : ByteArray} {i j : Nat} (h : RowEq t a i b j) : loadAt t a i = loadAt t b j := by
  cases t <;> simp only [RowEq, loadAt, ↓reduceIte, reduceCtorEq, width] at h ⊢ <;> first
    | exact h
    | rw [rd32_rowEq h]
    | rw [rd64_rowEq h]
    | rw [be8_congr h (o := 15) (by omega) (by omega), be8_congr h (o := 7) (by omega) (by omega)]
    | rfl

theorem mkStore_fixed {t : DType} (ht : t ≠ .utf8) {n : Nat} (hn : n * 8 < USize.size) {c : ColBufs} (hz : VSize t c.vals n) :
    ∃ d : t.Store n, mkStore t n c = .ok d ∧ ∀ i, t.load d i = loadAt t c.vals i.val := by
  unfold VSize at hz
  have hU := usize_big
  cases t <;> simp only [↓reduceIte, reduceCtorEq, width] at hz ht ⊢ <;> first
    | (exact absurd rfl ht)
    | (refine ⟨_, dite_eq_left hn, fun i => ?_⟩
       have := i.isLt
       simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, loadAt, Buf128.get_ofFn]
       rw [if_neg (by simp only [beq_iff_eq]; omega)])
    | (have hs : c.vals.size = (n + 7) / 8 * 1 ∧ c.vals.size < USize.size := ⟨by omega, by omega⟩
       exact ⟨⟨c.vals, hs.1, hs.2⟩, dite_eq_left hs, fun i => bitmap_get _ i⟩)
    | exact ⟨_, dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨hz, hn⟩), fun i => Buf.get_ofFn (α := UInt8) ..⟩
    | exact ⟨_, dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨hz, hn⟩), fun i => Buf.get_ofFn (α := UInt16) ..⟩
    | exact ⟨_, dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨hz, hn⟩), fun i =>
        congrArg UInt8.toInt8 (Buf.get_ofFn (α := UInt8) ..)⟩
    | exact ⟨_, dite_eq_left (show c.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨hz, hn⟩), fun i =>
        congrArg UInt16.toInt16 (Buf.get_ofFn (α := UInt16) ..)⟩
    | (have hs : c.vals.size = n * 4 ∧ c.vals.size < USize.size := ⟨hz, by omega⟩
       refine ⟨⟨c.vals, hs.1, hs.2⟩, dite_eq_left hs, fun i => ?_⟩
       simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, loadAt]; rw [buf32_rd])
    | (have hs : c.vals.size = n * 8 ∧ c.vals.size < USize.size := ⟨hz, by omega⟩
       refine ⟨⟨c.vals, hs.1, hs.2⟩, dite_eq_left hs, fun i => ?_⟩
       simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, loadAt]; rw [buf64_rd])
    | (have hs : c.vals.size = n * 16 ∧ n * 8 < USize.size := ⟨hz, hn⟩
       refine ⟨_, dite_eq_left hs, fun i => ?_⟩
       simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, loadAt, Buf128.get, half128_get])

/-- A coluna montada a partir de um estado completo. -/
theorem mkColumn_state {t : DType} (ht : t ≠ .utf8) {opt : Bool} {n : Nat} (hn : n * 8 < USize.size) {st : ColState} (hR : Ready t opt n n st)
    (hreq : opt = false → st.nulls = 0) : ∃ col : Column t n, mkColumn t n (bufsOf st) = .ok col ∧
      ∀ i, col.get i = if st.nulls = 0 ∨ bitAt st.valid i.val = true then some (loadAt t st.vals i.val) else none := by
  have hU := usize_big
  obtain ⟨d, d1, d2⟩ := mkStore_fixed ht hn (c := bufsOf st) hR.z
  by_cases h0 : st.nulls = 0
  · refine ⟨⟨d, none⟩, ?_, fun i => ?_⟩
    · unfold mkColumn; rw [d1]; simp only [bufsOf, h0, beq_self_eq_true, ↓reduceIte]; rfl
    · rw [Column.get_eq_validAt]; simp only [Column.validAt, ↓reduceIte, h0, true_or, d2]; rfl
  · have ho : opt = true := by cases opt <;> simp_all
    have hv := hR.vz ho
    simp only [VSize, ↓reduceIte] at hv
    have hs : st.valid.size = (n + 7) / 8 * 1 ∧ st.valid.size < USize.size := ⟨by omega, by omega⟩
    refine ⟨⟨d, some ⟨st.valid, hs.1, hs.2⟩⟩, ?_, fun i => ?_⟩
    · unfold mkColumn; rw [d1]
      simp only [bufsOf, show (st.nulls == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte]
      rw [dite_eq_left hs]; rfl
    · rw [Column.get_eq_validAt]; simp only [Column.validAt, h0, false_or, d2, bitmap_get]; rfl

/-- O trecho de um row group, linha a linha. -/
theorem Piece.get {t : DType} (ht : t ≠ .utf8) {opt : Bool} {n B rows : Nat} (hn : n * 8 < USize.size) (hB : B + rows ≤ n) {S s : ColState}
    (hS : Ready t opt n n S) (hreq : opt = false → S.nulls = 0) (h : Piece t opt B rows S s) {col : Column t n}
    (hc : mkColumn t n (bufsOf S) = .ok col) :
    ∃ col' : Column t rows, mkColumn t rows (bufsOf s) = .ok col' ∧
      ∀ (i : Nat) (hi : i < rows), col'.get ⟨i, hi⟩ = col.get ⟨B + i, by omega⟩ := by
  obtain ⟨c1, e1, e2⟩ := mkColumn_state ht hn hS hreq
  obtain rfl : c1 = col := by rw [e1] at hc; cases hc; rfl
  obtain ⟨c2, f1, f2⟩ := mkColumn_state ht (show rows * 8 < USize.size by omega) h.ready h.req
  refine ⟨c2, f1, fun i hi => ?_⟩
  rw [e2, f2]
  dsimp only
  rw [loadAt_congr (h.vals i hi)]
  have hiff : (s.nulls = 0 ∨ bitAt s.valid i = true) ↔ (S.nulls = 0 ∨ bitAt S.valid (B + i) = true) := by
    have := h.nulls
    by_cases o : opt = true
    · rw [h.valid o i hi]
      constructor
      · rintro (h0 | h0)
        · exact .inr (h.full o h0 i hi)
        · exact .inr h0
      · rintro (h0 | h0)
        · exact .inl (by omega)
        · exact .inr h0
    · have o : opt = false := by simpa using o
      simp [h.req o, hreq o]
  simp only [hiff]

end Tabulean.Parquet
