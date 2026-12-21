import Tabulean.Proof.ParquetAll

/-! # Textos que a biblioteca cria

`read_write_all` pede, de cada coluna de texto, offsets em ordem, dentro dos dados, e UTF-8 válido. Aqui se prova que as colunas
criadas pela API são assim (`TextWF`). Para elas basta um limite de tamanho: `read_write_wf`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- Numa coluna com dicionário, os textos que as linhas `ok` usam são UTF-8 válido. -/
def UsedOK {n : Nat} (s : StrBuf n) (ok : Fin n → Bool) : Prop :=
  match s with
  | .dict (d := d) codes vals _ => ∀ i, ok i = true → ∀ h : (codes.get i).toNat < d,
      (vals.data.extract (vals.start ⟨_, h⟩) (vals.stop ⟨_, h⟩)).IsValidUTF8
  | _ => True

/-- Uma coluna de texto bem formada: offsets em ordem e dentro dos dados, menos de 2 GiB, UTF-8 válido nas linhas não nulas. Com dicionário,
isto vale para os buffers que `text?` monta, e os textos usados são válidos mesmo que ele não os monte. -/
structure TextWF {n : Nat} (c : Column .utf8 n) : Prop where
  arrow : ∀ b, StrBuf.text? c.data = some b → (∀ i < n, offAt b.offsets.bytes i ≤ offAt b.offsets.bytes (i + 1)) ∧
    offAt b.offsets.bytes n ≤ b.data.size ∧ b.data.size < USize.size ∧ offAt b.offsets.bytes n < 2 ^ 31 ∧
    ∀ i : Fin n, c.validAt i = true → (b.data.extract (b.start i) (b.stop i)).IsValidUTF8
  dict : UsedOK c.data c.validAt

/-- Para uma coluna no layout Arrow, basta olhar os buffers dela. -/
theorem TextWF.plain {n : Nat} {b : TextBuf n} {v : Option (Bitmap n)} (h : (∀ i < n, offAt b.offsets.bytes i ≤ offAt b.offsets.bytes (i + 1)) ∧
    offAt b.offsets.bytes n ≤ b.data.size ∧ b.data.size < USize.size ∧ offAt b.offsets.bytes n < 2 ^ 31 ∧
    ∀ i : Fin n, (⟨.plain b, v⟩ : Column .utf8 n).validAt i = true → (b.data.extract (b.start i) (b.stop i)).IsValidUTF8) :
    TextWF (⟨.plain b, v⟩ : Column .utf8 n) := ⟨fun _ e => by cases e; exact h, trivial⟩

/-- Saber mais dos bytes não muda nada. -/
theorem TextWF.withFacts {n : Nat} {b : TextBuf n} {v : Option (Bitmap n)} (h : TextWF (⟨.plain b, v⟩ : Column .utf8 n)) (f : TextFacts b.data) :
    TextWF (⟨.plain (b.withFacts f), v⟩ : Column .utf8 n) := .plain (h.arrow b rfl)

theorem TextWF.boxed {n : Nat} (a : Array String) (v : Option (Bitmap n)) : TextWF (⟨.boxed a, v⟩ : Column .utf8 n) := ⟨fun _ e => (by cases e), trivial⟩

/-- Os textos que `build` junta. -/
def utf8s {n : Nat} (f : Fin n → String) : List ByteArray := (List.ofFn f).map (·.toUTF8)

theorem w32_wr32 {a : ByteArray} {i : Nat} (v : UInt32) (h : 4 * i + 4 ≤ a.size) (hs : a.size < USize.size) : W32.write a i v = wr32 a (4 * i) v := by
  have e : (USize.ofNat (4 * i)).toNat = 4 * i := toNat_ofNat_lt (by omega)
  unfold W32.write IO.wr32
  simp only [Nat.mul_comm i 4]
  rw [dite_eq_left ⟨h, hs⟩, dite_eq_left ⟨by rw [e]; exact h, e⟩]

structure Arr (n T : Nat) (vs : List ByteArray) (k : Nat) (s : ByteArray × ByteArray × Nat) : Prop where
  data : Filled T s.1 (joined (vs.take k))
  size : s.2.1.size = 4 * (n + 1)
  offs : ∀ i ≤ n, offAt s.2.1 i = if i ≤ k then (joined (vs.take i)).size else 0
  pos : s.2.2 = (joined (vs.take k)).size

theorem joined_take_le (vs : List ByteArray) (i : Nat) : (joined (vs.take i)).size ≤ (joined vs).size := by
  conv => rhs; rw [← List.take_append_drop i vs, joined_append, ByteArray.size_append]
  omega

theorem arrow_fold {n : Nat} (f : Fin n → String) (hn : 4 * (n + 1) < USize.size) (hT : (joined (utf8s f)).size < 2 ^ 31) :
    ∀ (m k : Nat) (s : ByteArray × ByteArray × Nat), k + m = n → Arr n (joined (utf8s f)).size (utf8s f) k s →
    Arr n (joined (utf8s f)).size (utf8s f) n (((List.finRange n).drop k).foldl (fun (d, o, pos) i =>
      let b := (f i).toUTF8
      (b.copySlice 0 d pos b.size false, W32.write o (i.val + 1) (pos + b.size).toUInt32, pos + b.size)) s) := by
  have hl : (utf8s f).length = n := by simp [utf8s]
  intro m
  induction m with
  | zero => intro k s hk h; rw [List.drop_of_length_le (by simp; omega)]; have e : k = n := (by omega); subst e; exact h
  | succ m ih =>
    intro k s hk h
    have hkn : k < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hkn), List.foldl_cons]
    obtain ⟨d, o, pos⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    subst h4
    have hg : (utf8s f)[k]'(by omega) = (f ⟨k, hkn⟩).toUTF8 := by simp [utf8s]
    have hj : joined ((utf8s f).take (k + 1)) = joined ((utf8s f).take k) ++ (f ⟨k, hkn⟩).toUTF8 := by
      rw [List.take_succ_eq_append_getElem (by omega), joined_append, hg]; simp [joined]
    have hle := joined_take_le (utf8s f) (k + 1)
    have hjs := congrArg ByteArray.size hj
    rw [ByteArray.size_append] at hjs
    refine ih (k + 1) _ (by omega) ?_
    simp only [List.getElem_finRange, Fin.cast_mk]
    refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
    · dsimp only; rw [hj]; exact h1.copy _ (by omega)
    · exact (W32.size_write ..).trans h2
    · dsimp only
      rw [w32_wr32 _ (by omega) (by omega)]
      unfold offAt
      rw [rd32_wr32 _ _ _ _ (by omega) (by omega)]
      by_cases c : k + 1 = i
      · subst c; rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), hjs]
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (by omega : _ < 2 ^ 31) (by decide))
      · rw [ite_eq_right c]
        have := h3 i hi
        unfold offAt at this; rw [this]
        by_cases e : i ≤ k
        · rw [ite_eq_left e, ite_eq_left (by omega)]
        · rw [ite_eq_right e, ite_eq_right (by omega)]
    · exact hjs.symm

theorem total_fold {n : Nat} (f : Fin n → String) : (List.finRange n).foldl (fun a i => a + (f i).utf8ByteSize) 0 = (joined (utf8s f)).size := by
  have key : ∀ (L : List (Fin n)) (a : Nat), L.foldl (fun a i => a + (f i).utf8ByteSize) a = a + (joined (L.map fun i => (f i).toUTF8)).size := by
    intro L
    induction L with
    | nil => intro a; simp [joined]
    | cons x L ih => intro a; rw [List.foldl_cons, ih]; simp [joined, ByteArray.size_append]; omega
  rw [key, Nat.zero_add]; unfold utf8s; congr 2; apply List.ext_getElem (by simp); intro i _ _; simp

/-- O que `TextBuf.build?` devolve tem os textos em sequência, com os offsets certos. -/
theorem arrow_spec {n : Nat} {f : Fin n → String} (h : n * 8 < USize.size) {s : TextBuf n} (hs : TextBuf.build? n f = some s) :
    s.data = joined (utf8s f) ∧ (joined (utf8s f)).size < 2 ^ 31 ∧ ∀ i ≤ n, offAt s.offsets.bytes i = (joined ((utf8s f).take i)).size := by
  have hU := usize_big
  unfold TextBuf.build? at hs
  rw [total_fold] at hs
  dsimp only at hs
  by_cases c : (joined (utf8s f)).size ≥ 2 ^ 31
  · rw [ite_eq_left c] at hs; cases hs
  · rw [ite_eq_right c] at hs
    have hA := arrow_fold f (by omega) (by omega) n 0 (ByteArray.replicate (joined (utf8s f)).size 0, ByteArray.replicate ((n + 1) * 4) 0, 0) (by omega)
      ⟨⟨Buf.size_replicate .., by simp [joined], by simp [joined]⟩, (Buf.size_replicate ..).trans (Nat.mul_comm ..), fun i hi => by
        have z : offAt (ByteArray.replicate ((n + 1) * 4) 0) i = 0 := by unfold offAt; rw [rd32_bytes]; simp [gb_replicate]
        rw [z]; split
        · rw [show i = 0 by omega]; simp [joined]
        · rfl, by simp [joined]⟩
    rw [List.drop_zero] at hA
    generalize (List.finRange n).foldl _ _ = r at hA hs
    obtain ⟨d, o, pos⟩ := r
    dsimp only at hs
    split at hs
    · cases hs
      refine ⟨?_, by omega, fun i hi => ?_⟩
      · have hl : (utf8s f).take n = utf8s f := List.take_of_length_le (by simp [utf8s])
        have := hA.data; rw [hl] at this; exact this.done rfl
      · have := hA.offs i hi; rw [ite_eq_left hi] at this; exact this
    · cases hs

theorem extract_mid (A B C : ByteArray) : (A ++ B ++ C).extract A.size (A.size + B.size) = B := by
  have := ByteArray.extract_append_size_add (a := A) (b := B ++ C) (i := 0) (j := B.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

/-- **O que `build` cria é bem formado**, com qualquer bitmap de validade. -/
theorem textWF_build {n : Nat} (f : Fin n → String) (h : n * 8 < USize.size) (v : Option (Bitmap n)) :
    TextWF (⟨StrBuf.build n f h, v⟩ : Column .utf8 n) := by
  have hU := usize_big
  have bx : TextWF (⟨.boxed (Array.ofFn f), v⟩ : Column .utf8 n) := .boxed ..
  unfold StrBuf.build
  cases hs : TextBuf.build? n f with
  | none => exact bx
  | some s =>
    dsimp only
    split
    · obtain ⟨s1, s2, s3⟩ := arrow_spec h hs
      have hl : (utf8s f).length = n := by simp [utf8s]
      have hst : ∀ i : Fin n, s.start i = offAt s.offsets.bytes i.val ∧ s.stop i = offAt s.offsets.bytes (i.val + 1) := by
        intro i; simp only [TextBuf.start, TextBuf.stop, buf32_rd, offAt, Nat.mul_comm 4, and_self]
      have hstep : ∀ i (hi : i < n), joined ((utf8s f).take (i + 1)) = joined ((utf8s f).take i) ++ (f ⟨i, hi⟩).toUTF8 := fun i hi => by
        rw [List.take_succ_eq_append_getElem (by omega), joined_append]; simp [joined, utf8s]
      have hlast := s3 n (Nat.le_refl _)
      rw [List.take_of_length_le (by omega)] at hlast
      refine .plain ⟨fun i hi => ?_, ?_, ?_, ?_, fun i _ => ?_⟩
      · rw [s3 i (by omega), s3 (i + 1) (by omega), hstep i hi, ByteArray.size_append]; omega
      · rw [hlast, s1]; exact Nat.le_refl _
      · rw [s1]; omega
      · rw [hlast]; exact s2
      · show (s.data.extract (s.start i) (s.stop i)).IsValidUTF8
        have hi := i.isLt
        have e : s.data = joined ((utf8s f).take i.val) ++ (f i).toUTF8 ++ joined ((utf8s f).drop (i.val + 1)) := by
          rw [s1, ← hstep i.val hi, ← joined_append, List.take_append_drop]
        rw [(hst i).1, (hst i).2, s3 _ (by omega), s3 _ (by omega), hstep i.val hi, ByteArray.size_append, e, extract_mid]
        exact (f i).isValidUTF8
    · exact bx

theorem textWF_ofFn {n : Nat} (f : Fin n → Option String) (h : n * 8 < USize.size) : TextWF (Column.ofFn (t := .utf8) n f h) := textWF_build _ h _
theorem textWF_ofFnDense {n : Nat} (f : Fin n → String) (h : n * 8 < USize.size) : TextWF (Column.ofFnDense (t := .utf8) n f h) := textWF_build _ h _
theorem textWF_gather {n m : Nat} (c : Column .utf8 n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : TextWF (c.gather idx h) := textWF_build _ h _

/-! ## Um dataframe inteiro -/

/-- `TextWF` nas colunas de texto, nada nas outras. -/
def ColWF : (t : DType) → (n : Nat) → Column t n → Prop
  | .utf8, _, c => TextWF c
  | _, _, _ => True

theorem colWF_ofFn {t : DType} {n : Nat} (f : Fin n → Option t.Val) (h : n * 8 < USize.size) : ColWF t n (Column.ofFn n f h) := by
  cases t <;> first | exact trivial | exact textWF_ofFn f h

theorem colWF_ofFnDense {t : DType} {n : Nat} (f : Fin n → t.Val) (h : n * 8 < USize.size) : ColWF t n (Column.ofFnDense n f h) := by
  cases t <;> first | exact trivial | exact textWF_ofFnDense f h

theorem colWF_gather {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : ColWF t m (c.gather idx h) := by
  cases t <;> first | exact trivial | exact textWF_gather c idx h

/-- Bytes de texto de uma coluna, pelos offsets. -/
def textSize {n : Nat} (c : Column .utf8 n) : Nat :=
  match StrBuf.text? c.data with
  | some b => offAt b.offsets.bytes n
  | none => (joined ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8))).size

theorem sum_utf8 : ∀ L : List String, (joined (L.map (·.toUTF8))).size = (L.map (·.utf8ByteSize)).sum
  | [] => rfl
  | s :: L => by simp only [List.map_cons, joined, ByteArray.size_append, List.sum_cons, sum_utf8 L]; rfl

/-- Numa coluna criada pela API, é a soma dos tamanhos dos textos. -/
theorem textSize_build {n : Nat} (f : Fin n → String) (h : n * 8 < USize.size) (v : Option (Bitmap n)) :
    textSize (⟨StrBuf.build n f h, v⟩ : Column .utf8 n) = ((List.ofFn f).map (·.utf8ByteSize)).sum := by
  rw [← sum_utf8]
  have bx : textSize (⟨.boxed (Array.ofFn f), v⟩ : Column .utf8 n) = (joined ((List.ofFn f).map (·.toUTF8))).size := by
    show (joined ((List.ofFn (StrBuf.load (n := n) (.boxed (Array.ofFn f)))).map (·.toUTF8))).size = _
    congr 4; funext i; simp [StrBuf.load, Array.getD]
  unfold StrBuf.build
  cases hs : TextBuf.build? n f with
  | none => exact bx
  | some s =>
    dsimp only
    split
    · have hlast := (arrow_spec h hs).2.2 n (Nat.le_refl _)
      rw [List.take_of_length_le (by simp [utf8s])] at hlast
      exact hlast
    · exact bx

/-- Uma coluna bem formada com até 512 MiB de texto cumpre tudo o que a ida e volta pede. -/
theorem TextWF.ok {n : Nat} {c : Column .utf8 n} (h : TextWF c) (hn : n * 8 + 64 < USize.size) (hs : textSize c ≤ 2 ^ 29) (o : WriteOpts) : TextOK o c := by
  cases hb : StrBuf.text? c.data with
  | some b =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.arrow b hb
    have hs' : offAt b.offsets.bytes n ≤ 2 ^ 29 := by unfold textSize at hs; rw [hb] at hs; exact hs
    have hok : OffsOK b.offsets.bytes b.data n := ⟨b.offsets.size_eq.trans (Nat.mul_comm _ _), a1, a2, a3, a4, hn⟩
    refine ⟨h.arrow, fun e => (by rw [hb] at e; cases e), fun s e _ he _ => ?_⟩
    have hbu : (textBufs c.data).1 = b.offsets.bytes := by unfold textBufs; rw [hb]
    have := hok.le n (Nat.le_refl _) e he
    rw [hbu]; omega
  | none =>
    have hs' : (joined ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8))).size ≤ 2 ^ 29 := by unfold textSize at hs; rw [hb] at hs; exact hs
    refine ⟨h.arrow, fun _ => by omega, fun s e _ he _ => ?_⟩
    have hbu : (textBufs c.data).1 = (boxedToArrow (Array.ofFn (StrBuf.load c.data))).1 := by unfold textBufs; rw [hb]
    have ht : (Array.ofFn (StrBuf.load c.data)).toList = List.ofFn (StrBuf.load c.data) := by simp
    have := (boxed_spec (Array.ofFn (StrBuf.load c.data)) (by simpa using hn) (by rw [ht]; omega)).2.2 e (by simpa using he)
    have := joined_take_le ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8)) e
    rw [ht] at *
    rw [hbu]; omega

/-- Até 512 MiB de texto em cada coluna de texto. -/
def TextFits : (t : DType) → (n : Nat) → Column t n → Prop
  | .utf8, _, c => textSize c ≤ 2 ^ 29
  | _, _, _ => True

theorem EachCol.imp {P Q : (t : DType) → (n : Nat) → Column t n → Prop} {n : Nat} (f : ∀ t c, P t n c → Q t n c) : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol P cs → EachCol Q cs
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, h => ⟨f _ _ h.1, h.2.imp f⟩

theorem EachCol.and {P Q : (t : DType) → (n : Nat) → Column t n → Prop} {n : Nat} : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol P cs → EachCol Q cs → EachCol (fun t n c => P t n c ∧ Q t n c) cs
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ _ _, h, g => ⟨⟨h.1, g.1⟩, h.2.and g.2⟩

/-- **Ida e volta, para as colunas que a API cria:** `read_write_all` sem supor nada dos offsets nem do UTF-8. Das colunas de
texto só se pede o limite de tamanho. -/
theorem read_write_wf {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WriteLimits df o) (hw : EachCol ColWF df.cols) (ht : EachCol TextFits df.cols)
    (parallel : Bool := true) : ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows :=
  read_write_all df o h ((hw.and ht).imp fun t _ hc => by
    cases t <;> first | exact trivial | exact hc.1.ok h.rows hc.2 o) parallel

/-- Escolher linhas (`filter`, `sort`, `head`) dá colunas bem formadas, seja qual for a entrada. -/
theorem colsWF_gather {n m : Nat} (idx : Fin m → Fin n) (h : m * 8 < USize.size) : ∀ {σ : Schema} (cs : Cols σ n), EachCol ColWF (cs.gather idx h)
  | [], .nil => trivial
  | _ :: _, .cons _ c rest => ⟨colWF_gather c idx h, colsWF_gather idx h rest⟩

/-- Juntar uma coluna bem formada. -/
theorem colsWF_snoc {n : Nat} (nm : String) {t : DType} {c : Column t n} (hc : ColWF t n c) : ∀ {σ : Schema} (cs : Cols σ n), EachCol ColWF cs →
    EachCol ColWF (cs.snoc nm c)
  | [], .nil, _ => ⟨hc, trivial⟩
  | _ :: _, .cons _ _ rest, h => ⟨h.1, colsWF_snoc nm hc rest h.2⟩

/-! ## As operações de `DataFrame` -/

/-- As colunas de texto do dataframe são bem formadas. -/
abbrev DfWF {σ : Schema} (df : DataFrame σ) : Prop := EachCol ColWF df.cols

section
variable {σ : Schema} (df : DataFrame σ)

theorem dfWF_empty (n : Nat) (h : n * 8 < USize.size) : DfWF (DataFrame.empty n h) := trivial

theorem dfWF_take {m : Nat} (idx : Fin m → Fin df.nrows) (h : m * 8 < USize.size) : DfWF (df.take idx h) := colsWF_gather idx h df.cols

theorem dfWF_filter (p : Row σ → Bool) : DfWF (df.filter p) := colsWF_gather ..

theorem dfWF_filterMask (mask : Column .bool df.nrows) : DfWF (df.filterMask mask) := colsWF_gather ..

theorem dfWF_head (k : Nat) : DfWF (df.head k) := colsWF_gather ..

theorem dfWF_sortBy (nm : String) {t : DType} [HasCol σ nm t] (descending : Bool) : DfWF (df.sortBy nm descending) := colsWF_gather ..

theorem dfWF_withColumn {df : DataFrame σ} (h : DfWF df) (nm : String) {t : DType} {c : Column t df.nrows} (hc : ColWF t df.nrows c) :
    DfWF (df.withColumn nm c) := colsWF_snoc nm hc df.cols h

theorem dfWF_withArray {df : DataFrame σ} (h : DfWF df) (nm : String) (t : DType) (xs : Array (Option t.Val)) {df' : DataFrame (σ ++ [(nm, t)])}
    (hd : df.withArray nm t xs = .ok df') : DfWF df' := by
  unfold DataFrame.withArray at hd
  split at hd
  · rename_i e
    cases hd
    refine dfWF_withColumn h nm ?_
    have : ∀ (n : Nat) (e : xs.size = n) (hn : xs.size * 8 < USize.size), ColWF t n (e ▸ Column.ofArray t xs hn) := by
      intro n e hn; subst e; exact colWF_ofFn _ hn
    exact this _ e _
  · cases hd
end

end Tabulean.Parquet
