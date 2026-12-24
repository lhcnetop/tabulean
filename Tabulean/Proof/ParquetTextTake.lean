import Tabulean.Proof.ParquetTextWF
import Tabulean.Proof.ParquetTextConcat
import Tabulean.Api.TakeFrame

/-! # Textos de `takeIx`, `takeOpt`, `takeFn` e `takeArr`

Escolher linhas de colunas bem formadas (`TextWF`), como fazem `join`, `sort`, `filterE`, `dropNulls` e `unique`, dá colunas bem formadas. -/

namespace Tabulean.Parquet
open Tabulean.IO

/-- Trechos `[lo j, hi j)` de um buffer, copiados por `TextBuf.slices?`: basta o UTF-8 dos trechos das linhas não nulas. -/
theorem slices_wf {m : Nat} {d : ByteArray} {lo hi : Fin m → Nat} {h : m * 8 < USize.size} {T : Nat} {r : TextBuf m}
    (e : TextBuf.slices? d lo hi h T = some r) (v : Option (Bitmap m))
    (hu : ∀ j, (⟨.plain r, v⟩ : Column .utf8 m).validAt j = true → (d.extract (lo j) (hi j)).IsValidUTF8) : TextWF (⟨.plain r, v⟩ : Column .utf8 m) := by
  have hU := usize_big
  unfold TextBuf.slices? at e
  simp only at e
  split at e
  case isFalse => cases e
  rename_i hb
  cases e
  have hD := Slices.bytes_eq d lo hi T
  generalize Slices.bytes d lo hi T = D at *
  subst hD
  generalize hw : (fun j => d.extract (lo j) (hi j)) = w at *
  have hle : ∀ k, k ≤ m → (Slices.cat w k).size ≤ (Slices.cat w m).size := fun k hk => Slices.size_cat_le w k hk
  have hg := Slices.get_ends w (fun j => min (hi j) d.size - lo j) (fun j => by subst hw; exact ByteArray.size_extract.symm) h
  generalize Slices.ends (fun j => min (hi j) d.size - lo j) h = E at *
  have hoff : ∀ i ≤ m, offAt E.bytes i = (Slices.cat w i).size := by
    intro i hi
    have := congrArg UInt32.toNat (hg ⟨i, by omega⟩)
    rw [buf32_rd, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (hle i hi) (Nat.lt_trans hb (by decide)))] at this
    unfold offAt; rw [Nat.mul_comm]; exact this
  refine .plain ⟨fun i hi => ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · dsimp only; rw [hoff i (by omega), hoff (i + 1) (by omega), Slices.cat_succ w i hi, ByteArray.size_append]; omega
  · dsimp only; rw [hoff m (Nat.le_refl _)]; exact Nat.le_refl _
  · dsimp only; omega
  · dsimp only; rw [hoff m (Nat.le_refl _)]; exact hb
  · have hs : ∀ (d : ByteArray), (d.extract (E.get ⟨j.val, by omega⟩).toNat (E.get ⟨j.val + 1, by omega⟩).toNat) = d.extract (Slices.cat w j.val).size (Slices.cat w (j.val + 1)).size := by
      intro d
      rw [buf32_rd, buf32_rd]
      have a := hoff j.val (by omega)
      have b := hoff (j.val + 1) (by omega)
      unfold offAt at a b
      rw [Nat.mul_comm] at a b
      rw [a, b]
    refine Eq.mpr (congrArg ByteArray.IsValidUTF8 (hs _)) ?_
    rw [Slices.extract_cat]
    subst hw
    exact hu j hj

/-- **Uma coluna com dicionário é bem formada** se os textos que as linhas não nulas usam são UTF-8 válido. Posições fora de ordem ou fora dos
dados e códigos fora do dicionário não atrapalham: `text?` monta posições novas. -/
theorem TextWF.ofDict {n d : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) (u) (v : Option (Bitmap n))
    (h : UsedOK (.dict codes vals u) (⟨.dict codes vals u, v⟩ : Column .utf8 n).validAt) : TextWF (⟨.dict codes vals u, v⟩ : Column .utf8 n) := by
  refine ⟨fun b e => ?_, h⟩
  obtain ⟨hn, r, f, hs, rfl⟩ := StrBuf.dictText?_eq e
  refine (slices_wf hs v fun j hj => ?_).arrow r rfl
  unfold StrBuf.codeSpan
  split
  · rename_i hk; exact h j hj hk
  · rw [ByteArray.extract_eq_empty_iff.mpr (by simp)]; exact ByteArray.isValidUTF8_empty

/-- Escolher linhas de uma coluna bem formada. Onde `ok` é falso, a linha de saída tem de ser nula ou não importa. -/
theorem take_wf {n m : Nat} {c : Column .utf8 n} (hc : TextWF c) (idx : Fin m → Fin n) (ok : Fin m → Bool) (h : m * 8 < USize.size) (T : Nat)
    (v : Option (Bitmap m)) (hv : ∀ (d : StrBuf m) j, (⟨d, v⟩ : Column .utf8 m).validAt j = true → c.validAt (idx j) = true) :
    TextWF (⟨StrBuf.take c.data idx ok h T, v⟩ : Column .utf8 m) := by
  unfold StrBuf.take
  simp only
  split
  · exact textWF_build _ h v
  · rename_i b hb
    split
    · rename_i r e
      refine (slices_wf e v fun j hj => ?_).withFacts _
      by_cases k : ok j = true
      · rw [ite_eq_left k, ite_eq_left k]; exact (hc.arrow b hb).2.2.2.2 (idx j) (hv _ j hj)
      · rw [ite_eq_right k, ite_eq_right k, show b.data.extract 0 0 = .empty from ByteArray.size_eq_zero_iff.1 (by simp)]
        exact ByteArray.isValidUTF8_empty
    · exact textWF_build _ h v

theorem colWF_takeIx {t : DType} {n m : Nat} {c : Column t n} (hc : ColWF t n c) (ix : Array (Fin n)) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) :
    ColWF t m (c.takeIx ix hm h T) := by
  cases t <;> try exact trivial
  refine take_wf hc _ _ h T _ fun d j hj => ?_
  obtain ⟨cd, cv⟩ := c
  cases cv with
  | none => rfl
  | some b => simpa [Column.validAt, Bitmap.get_gather] using hj

theorem colWF_takeOpt {t : DType} {n m : Nat} {c : Column t n} (hc : ColWF t n c) (ix : Array Nat) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) :
    ColWF t m (c.takeOpt ix hm h T) := by
  by_cases ht : t = .utf8
  case neg => cases t <;> first | exact trivial | exact absurd rfl ht
  subst ht
  unfold Column.takeOpt
  split
  · refine take_wf hc _ _ h T _ fun d j hj => ?_
    simp only [Column.validAt, Bitmap.get_ofFn, Bool.and_eq_true] at hj
    exact hj.2
  · exact textWF_ofFn _ h

theorem colsWF_takeEach {n m : Nat} (ix : Array (Fin n)) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol ColWF cs → EachCol ColWF (cs.takeEach ix hm h T)
  | [], .nil, _ => by unfold Cols.takeEach; trivial
  | _ :: _, .cons _ c rest, hc => by
    rw [Cols.takeEach.eq_def]
    simp only
    split <;> exact ⟨colWF_takeIx hc.1 ix hm h _, colsWF_takeEach ix hm h T hc.2⟩

/-- **`takeIx` mantém as colunas bem formadas.** -/
theorem colsWF_takeIx {σ : Schema} {n m : Nat} {cs : Cols σ n} (hc : EachCol ColWF cs) (ix : Array (Fin n)) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) :
    EachCol ColWF (cs.takeIx ix hm h T) := by
  unfold Cols.takeIx
  split
  · rename_i hi
    subst hi
    split
    · exact hc
    · exact colsWF_takeEach ix hm h T hc
  · exact colsWF_takeEach ix hm h T hc

/-- **`takeOpt` mantém as colunas bem formadas.** -/
theorem colsWF_takeOpt {n m : Nat} (ix : Array Nat) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol ColWF cs → EachCol ColWF (cs.takeOpt ix hm h T)
  | [], .nil, _ => by unfold Cols.takeOpt; trivial
  | _ :: _, .cons _ c rest, hc => by
    rw [Cols.takeOpt.eq_def]
    simp only
    split <;> exact ⟨colWF_takeOpt hc.1 ix hm h _, colsWF_takeOpt ix hm h T hc.2⟩

/-- Linhas de uma coluna de texto, copiadas num laço só (`StrBuf.takeF`): basta o UTF-8 das escolhidas. -/
theorem lookBase_wf_of {n m : Nat} {c : Column .utf8 n} (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n)
    (hc : ∀ b, StrBuf.text? c.data = some b → ∀ j, c.validAt (idx j) = true → (b.data.extract (b.start (idx j)) (b.stop (idx j))).IsValidUTF8)
    (h : m * 8 < USize.size) (hs : ∀ s j, span s j = (s.start (idx j), s.stop (idx j))) : TextWF (c.lookBase span idx h) := by
  obtain ⟨d, v⟩ := c
  show TextWF (⟨StrBuf.takeF d span idx h, v.map (·.gather idx h)⟩ : Column .utf8 m)
  unfold StrBuf.takeF
  simp only
  split
  · exact textWF_build _ h _
  · rename_i b hb
    split
    · rename_i r e
      rw [TextBuf.slicesF?_eq] at e
      refine (slices_wf e _ fun j hj => ?_).withFacts _
      rw [hs]
      refine hc b hb j ?_
      cases v with
      | none => rfl
      | some b => simpa [Column.validAt, Bitmap.get_gather] using hj
    · exact textWF_build _ h _

/-- As linhas de uma coluna de texto bem formada, copiadas num laço só. -/
theorem lookBase_wf {n m : Nat} {c : Column .utf8 n} (hc : TextWF c) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n)
    (h : m * 8 < USize.size) (hs : ∀ s j, span s j = (s.start (idx j), s.stop (idx j))) : TextWF (c.lookBase span idx h) :=
  lookBase_wf_of span idx (fun b hb j hj => (hc.arrow b hb).2.2.2.2 (idx j) hj) h hs

/-- Uma coluna feita em blocos bem formados é bem formada. -/
theorem colWF_blocks {t : DType} {n : Nat} (h : n * 8 < USize.size) {f : (q len : Nat) → 8 * q + len ≤ n → Column t len} {T : Nat}
    {seq : Unit → Column t n} (hf : ∀ q len hq, ColWF t len (f q len hq)) (hs : ColWF t n (seq ())) : ColWF t n (Column.blocks f T seq) := by
  unfold Column.blocks
  split
  · exact hs
  · rw [Column.catT?_eq, lanes_get]
    cases hc : Column.cat? (List.ofFn (Column.piece f)) n with
    | none => exact hs
    | some c =>
      refine colWF_cat? h (fun p hp => ?_) hc
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hp
      exact hf ..

/-- O mesmo com os trechos de `Column.blocksAt`. -/
theorem colWF_blocksAt {t : DType} {n : Nat} (h : n * 8 < USize.size) {f : (q len : Nat) → 8 * q + len ≤ n → Column t len} {next : Nat → Nat} {T : Nat}
    {seq : Unit → Column t n} (hf : ∀ q len hq, ColWF t len (f q len hq)) (hs : ColWF t n (seq ())) : ColWF t n (Column.blocksAt f next T seq) := by
  unfold Column.blocksAt
  split
  · exact hs
  · simp only
    rw [Column.catT?_eq, Column.lanes_spans]
    cases hc : Column.cat? ((Column.spans n next 0).toArray.toList.map (Column.spanCol f)) n with
    | none => exact hs
    | some c =>
      refine colWF_cat? h (fun p hp => ?_) hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      exact hf ..

theorem colWF_takeFn {t : DType} {n m : Nat} {c : Column t n} (hc : ColWF t n c) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    ColWF t m (c.takeFn idx h T) := by
  cases t <;> try exact trivial
  show ColWF .utf8 m (c.takeText idx h T)
  unfold Column.takeText
  apply colWF_blocks h
  · intro q len hq; exact lookBase_wf hc _ _ _ fun _ _ => rfl
  · exact lookBase_wf hc _ _ _ fun _ _ => rfl

theorem colsWF_takeFn {n m : Nat} (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol ColWF cs → EachCol ColWF (cs.takeFn idx h T)
  | [], .nil, _ => by unfold Cols.takeFn; trivial
  | _ :: _, .cons _ c rest, hc => by
    rw [Cols.takeFn.eq_def]
    simp only
    split <;> exact ⟨colWF_takeFn hc.1 idx h _, colsWF_takeFn idx h T hc.2⟩

/-! ## Dataframes -/

section
variable {σ : Schema} {df : DataFrame σ}

theorem dfWF_takeFn (hd : DfWF df) {m : Nat} (idx : Fin m → Fin df.nrows) (h : m * 8 < USize.size) (T : Nat) : DfWF (df.takeFn idx h T) :=
  colsWF_takeFn idx h T hd

theorem dfWF_takeArr (hd : DfWF df) (a : Array (Fin df.nrows)) (h : a.size * 8 < USize.size) (T : Nat) : DfWF (df.takeArr a h T) :=
  colsWF_takeIx hd a rfl h T

theorem dfWF_takePicked (hd : DfWF df) (p : Fin df.nrows → Bool) (r : Option ((m : Nat) × Buf UInt32 m)) (T : Nat) : DfWF (df.takePicked p r T) := by
  unfold DataFrame.takePicked
  simp only
  repeat' split
  all_goals first | exact dfWF_takeFn hd .. | exact dfWF_takeArr hd .. | exact hd

theorem dfWF_filterSel (hd : DfWF df) (p : Fin df.nrows → Bool) (T : Nat) : DfWF (df.filterSel p T) := dfWF_takePicked hd ..

theorem dfWF_keepBits (hd : DfWF df) (m : Bitmap df.nrows) (T : Nat) : DfWF (df.keepBits m T) := dfWF_takePicked hd ..

end

end Tabulean.Parquet
