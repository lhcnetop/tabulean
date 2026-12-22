import Tabulean.Proof.ParquetAssemble

/-! # Textos: a coluna montada

`assembleStr_rows`: a coluna de texto montada tem as linhas dos fragmentos das páginas, em ordem, com qualquer número deles. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- As linhas de uma coluna. -/
def colRows {t : DType} {n : Nat} (c : Column t n) : List (Option t.Val) := List.ofFn c.get

def nvs (fs : List Frag) : Nat := (fs.map (·.nv)).sum

theorem asmFold_ok {n tot : Nat} {an : Bool} (hn : n * 8 < USize.size) (ht : tot < 2 ^ 31) : ∀ (fs : List Frag) (s : AsmSt) (L : List (Option String)),
    Asm n tot an s L → (∀ f ∈ fs, FragOK f) → s.2.1 + nvs fs ≤ n → s.2.2.2.2 + flens fs ≤ tot → (an = false → ∀ f ∈ fs, f.nulls = 0) →
    Asm n tot an (fs.foldl (asmStep an) s) (L ++ fs.flatMap fragRows) ∧ (fs.foldl (asmStep an) s).2.1 = s.2.1 + nvs fs := by
  intro fs
  induction fs with
  | nil => intro s L h _ _ _ _; simpa [nvs] using h
  | cons f fs ih =>
    intro s L h hf hr hb ha
    simp only [nvs, flens, List.map_cons, List.sum_cons] at hr hb ⊢
    have h1 := asmStep_ok hn ht h (hf f (by simp)) (by omega) (by omega) (fun a => ha a f (by simp))
    obtain ⟨i1, i2⟩ := ih _ _ h1 (fun x hx => hf x (by simp [hx])) (by simp only [asmStep, nvs]; omega) (by simp only [asmStep, flens]; omega)
      (fun a x hx => ha a x (by simp [hx]))
    refine ⟨?_, ?_⟩
    · rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]; exact i1
    · rw [List.foldl_cons, i2]; simp only [asmStep, nvs]; omega

def asmInit (n tot : Nat) (an : Bool) : AsmSt :=
  (if an then ByteArray.replicate ((n + 7) / 8) 0 else .empty, 0, ByteArray.replicate tot 0, ByteArray.replicate (4 * (n + 1)) 0, 0)

theorem asmInit_ok (n tot : Nat) (an : Bool) : Asm n tot an (asmInit n tot an) [] := by
  have z := offsTo_zeros n
  refine ⟨Nat.zero_le _, Nat.zero_le _, Buf.size_replicate .., z.size, z.zero, fun i hi => absurd hi (Nat.not_lt_zero _), fun a => ?_, rfl⟩
  subst a
  exact ⟨Buf.size_replicate .., fun i _ => bitAt_zero (gb_replicate _ _)⟩

theorem foldl_flens (fs : List Frag) : ∀ a, fs.foldl (fun a f => a + (rd32 f.offs (4 * f.nv)).toNat) a = a + flens fs := by
  induction fs with
  | nil => intro a; rfl
  | cons f fs ih => intro a; rw [List.foldl_cons, ih]; simp only [flens, flen, List.map_cons, List.sum_cons]; omega

/-- `asmStep` sem os bytes, que `joinData` copia à parte. -/
def asmRest (an : Bool) (s : ByteArray × Nat × ByteArray × Nat) (f : Frag) : ByteArray × Nat × ByteArray × Nat :=
  (if an then (if (f.nulls == 0) = true then setRange s.1 s.2.1 (s.2.1 + f.nv) else orBits f.valid 0 s.1 s.2.1 f.nv) else s.1,
    s.2.1 + f.nv, shiftOffs f.offs s.2.2.1 s.2.1.toUSize s.2.2.2.toUInt32 1 (f.nv + 1).toUSize (f.nv + 1), s.2.2.2 + flen f)

theorem foldl_asmStep (an : Bool) : ∀ (fs : List Frag) (v : ByteArray) (r : Nat) (d o : ByteArray) (b : Nat), fs.foldl (asmStep an) (v, r, d, o, b) =
    let q := fs.foldl (asmRest an) (v, r, o, b)
    (q.1, q.2.1, joinData fs b d, q.2.2.1, q.2.2.2) := by
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons f fs ih => intro v r d o b; exact ih ..

theorem assembleStr_big {n : Nat} {fs : List Frag} (h : flens fs ≥ 2 ^ 31) :
    assembleStr n fs = .error "coluna utf8 com mais de 2 GiB (offsets int32)" := by
  unfold assembleStr
  simp only [foldl_flens, Nat.zero_add, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [ite_eq_left h]

theorem assembleStr_eq (n : Nat) (fs : List Frag) (h : flens fs < 2 ^ 31) :
    let an := fs.any (·.nulls > 0)
    let s := fs.foldl (asmStep an) (asmInit n (flens fs) an)
    ∃ c, assembleStr n fs = .ok { vals := s.2.2.1, offs := s.2.2.2.1, valid := if an then some s.1 else none, facts := c } := by
  dsimp only
  unfold asmInit
  rw [foldl_asmStep]
  refine ⟨joinFacts fs (flens fs), ?_⟩
  unfold assembleStr
  simp only [shiftOffsF_eq _ _ _ _ _ (Nat.succ_pos _)]
  have ht : fs.foldl (fun a f => a + (rd32 f.offs (4 * f.nv)).toNat) 0 = flens fs := by rw [foldl_flens, Nat.zero_add]
  rw [ht]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [ite_eq_right (by omega)]
  cases (fs.any (·.nulls > 0))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := List.forIn_pure_yield_eq_foldl (m := Except String) (l := fs) (f := fun f s => asmRest false s f)
      (init := (ByteArray.empty, 0, ByteArray.replicate (4 * (n + 1)) 0, 0))
    change forIn fs _ (fun f s => Except.ok (ForInStep.yield (asmRest false s f))) = .ok _ at this
    exact congrArg (fun x : Except String (ByteArray × Nat × ByteArray × Nat) => x >>= fun v => Except.ok
      ({ vals := joinData fs 0 (ByteArray.replicate (flens fs) 0), offs := v.2.2.1, valid := none, facts := joinFacts fs (flens fs) } : ColBufs)) this
  · simp only [↓reduceIte]
    have := List.forIn_pure_yield_eq_foldl (m := Except String) (l := fs) (f := fun f s => asmRest true s f)
      (init := (ByteArray.replicate ((n + 7) / 8) 0, 0, ByteArray.replicate (4 * (n + 1)) 0, 0))
    change forIn fs _ (fun f s => Except.ok (ForInStep.yield (asmRest true s f))) = .ok _ at this
    exact congrArg (fun x : Except String (ByteArray × Nat × ByteArray × Nat) => x >>= fun v => Except.ok
      ({ vals := joinData fs 0 (ByteArray.replicate (flens fs) 0), offs := v.2.2.1, valid := some v.1, facts := joinFacts fs (flens fs) } : ColBufs)) this

/-- O `StrBuf` sobre os buffers montados. -/
def strBuf {n : Nat} (offs data : ByteArray) (facts : TextFacts data) (h : offs.size = (n + 1) * 4 ∧ offs.size < USize.size) : StrBuf n := .plain { offsets := ⟨offs, h.1, h.2⟩, data := data, facts }

theorem strBuf_load {n : Nat} {offs data : ByteArray} {facts : TextFacts data} (h : offs.size = (n + 1) * 4 ∧ offs.size < USize.size) (i : Fin n) :
    DType.utf8.load (strBuf offs data facts h) i = Utf8.decode data (offAt offs i.val) (offAt offs (i.val + 1)) := by
  simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, StrBuf.load, strBuf, TextBuf.load, TextBuf.start, TextBuf.stop, buf32_rd]
  simp only [offAt, Nat.mul_comm 4]

theorem mkColumn_str {n : Nat} {an : Bool} {valid data offs : ByteArray} {facts : TextFacts data} (ho : offs.size = (n + 1) * 4 ∧ offs.size < USize.size)
    (hv : an = true → valid.size = (n + 7) / 8 * 1 ∧ valid.size < USize.size) :
    ∃ col : Column .utf8 n, mkColumn .utf8 n { vals := data, offs := offs, valid := if an then some valid else none, facts } = .ok col ∧
      ∀ i, col.get i = strAt an valid data offs i.val := by
  have ms : ∀ v, mkStore .utf8 n { vals := data, offs := offs, valid := v, facts } = .ok (strBuf offs data (facts.orScan 8) ho) := fun v => dite_eq_left ho
  cases an with
  | false =>
    refine ⟨⟨strBuf offs data (facts.orScan 8) ho, none⟩, ?_, fun i => ?_⟩
    · unfold mkColumn; rw [ms]; rfl
    · rw [Column.get_eq_validAt]; simp only [Column.validAt, strAt, ↓reduceIte, true_or]; rw [strBuf_load]
  | true =>
    have hs := hv rfl
    refine ⟨⟨strBuf offs data (facts.orScan 8) ho, some ⟨valid, hs.1, hs.2⟩⟩, ?_, fun i => ?_⟩
    · unfold mkColumn; rw [ms]; simp only [↓reduceIte]; rw [dite_eq_left hs]; rfl
    · rw [Column.get_eq_validAt]; simp only [Column.validAt, strAt, Bool.true_eq_false, false_or, bitmap_get]; rw [strBuf_load]

/-- **A coluna de texto montada tem as linhas dos fragmentos, em ordem.** -/
theorem assembleStr_rows {n : Nat} (hn : n * 8 < USize.size) {fs : List Frag} (hf : ∀ f ∈ fs, FragOK f) (hs : nvs fs = n) (ht : flens fs < 2 ^ 31) :
    ∃ c, assembleStr n fs = .ok c ∧ ∃ col : Column .utf8 n, mkColumn .utf8 n c = .ok col ∧ colRows col = fs.flatMap fragRows := by
  have hU := usize_big
  obtain ⟨facts, e⟩ := assembleStr_eq n fs ht
  refine ⟨_, e, ?_⟩
  clear e; revert facts
  generalize han : fs.any (·.nulls > 0) = an
  obtain ⟨h, hr⟩ := asmFold_ok hn ht fs (asmInit n (flens fs) an) [] (asmInit_ok ..) hf (by simp only [asmInit]; omega) (by simp only [asmInit]; omega)
    (fun a f hx => by
      subst a
      have := List.any_eq_false.1 han f hx
      simpa using this)
  generalize fs.foldl (asmStep an) (asmInit n (flens fs) an) = s at *
  intro facts
  have hr : s.2.1 = n := by simp only [asmInit] at hr; omega
  obtain ⟨_, _, _, h4, _, _, h7, h8⟩ := h
  rw [hr] at h8
  obtain ⟨col, c1, c2⟩ := mkColumn_str (n := n) (an := an) (valid := s.1) (data := s.2.2.1) (offs := s.2.2.2.1) ⟨by omega, by omega⟩
    (fun a => by have := (h7 a).1; omega)
  refine ⟨col, c1, ?_⟩
  rw [← List.nil_append (fs.flatMap _), ← h8]
  unfold colRows
  rw [show col.get = fun i => strAt an s.1 s.2.2.1 s.2.2.2.1 i.val from funext c2]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

end Tabulean.Parquet
