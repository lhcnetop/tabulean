import Tabulean.Proof.ParquetTextWF
import Tabulean.Api.Concat

/-! # Textos de `ofRows`, `vstack` e `concat`

As colunas de texto que essas funções criam de colunas bem formadas são bem formadas (`TextWF`). -/

namespace Tabulean.Parquet
open Tabulean.IO IO.K IO.Snappy

theorem read_rd {a : ByteArray} {i : Nat} (h : i * 4 + 4 ≤ a.size) (hs : a.size < USize.size) : W32.read a i = rd32 a (4 * i) := by
  have e : (USize.ofNat (4 * i)).toNat = 4 * i := toNat_ofNat_lt (by omega)
  unfold W32.read IO.rd32
  simp only [Nat.mul_comm i 4] at h ⊢
  rw [dite_eq_left ⟨h, hs⟩, dite_eq_left ⟨by rw [e]; exact h, e⟩]

/-- Os bytes da linha `i`. -/
def bytesAt {n : Nat} (s : StrBuf n) (i : Fin n) : ByteArray := s.data.extract (s.start i) (s.stop i)

/-- Offsets em ordem e dentro dos dados, quando a coluna está no layout Arrow. -/
def InOrder {n : Nat} (s : StrBuf n) : Prop := s.boxed = none → ∀ i < n, (W32.read s.offsets.bytes i).toNat ≤ (W32.read s.offsets.bytes (i + 1)).toNat

theorem extract_shift {a b : ByteArray} {s d len : Nat} (ha : s + len ≤ a.size) (hb : d + len ≤ b.size) (h : ∀ k < len, gb a (s + k) = gb b (d + k)) :
    a.extract s (s + len) = b.extract d (d + len) := by
  apply ext_gb
  · simp; omega
  · intro i
    rw [gb_extract', gb_extract']
    by_cases c : i < len
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h i c
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `Cat.StrOk`, com os bytes de cada linha e os offsets em ordem. -/
structure SlOk (m : Nat) (s : Cat.StrSt) (l : List ByteArray) : Prop where
  size : s.offs.size = (m + 1) * 4
  fits : s.data.size < 2 ^ 31
  len : l.length = s.pos
  le : s.pos ≤ m
  last : (W32.read s.offs s.pos).toNat = s.data.size
  vals : ∀ i (h : i < l.length), (W32.read s.offs i).toNat ≤ (W32.read s.offs (i + 1)).toNat ∧ (W32.read s.offs (i + 1)).toNat ≤ s.data.size ∧
    s.data.extract (W32.read s.offs i).toNat (W32.read s.offs (i + 1)).toNat = l[i]

theorem strStep_sl {m : Nat} (hm : (m + 1) * 4 < USize.size) (s : Cat.StrSt) (l : List ByteArray) (p : (n : Nat) × StrBuf n) (hp : InOrder p.2)
    (h : s.offs.size = 0 ∨ SlOk m s l) : (Cat.strStep m s p).offs.size = 0 ∨ SlOk m (Cat.strStep m s p) (l ++ List.ofFn (bytesAt p.2)) := by
  obtain ⟨offs, data, pos⟩ := s
  obtain ⟨n, p⟩ := p
  unfold Cat.strStep
  simp only
  split
  case isFalse => exact .inl rfl
  rename_i hc
  obtain ⟨h0, hb, hpos, hlh, hhs, hfit⟩ := hc
  rcases h with h | h
  · exact absurd h h0
  obtain ⟨hsz, _, hlen, hle, hlast, hvals⟩ := h
  replace hp := hp hb
  simp only at hsz hlen hle hlast hvals hp
  have hso : p.offsets.bytes.size = (n + 1) * 4 := p.offsets.size_eq
  have hsu := p.offsets.lt_usize
  have hnU : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have hpU : (USize.ofNat pos).toNat = pos := toNat_ofNat_lt (by omega)
  have key := Cat.offsGo_spec p.offsets.bytes (USize.ofNat n) (W32.read p.offsets.bytes 0) (W32.read p.offsets.bytes n)
    (data.size.toUInt32 - W32.read p.offsets.bytes 0) (USize.ofNat pos) m hsu hm (by omega) 0 offs hsz (by simp)
  simp only [hnU, hpU, USize.toNat_zero, Nat.add_zero] at key
  rcases key with key | ⟨k1, k2, k3⟩
  · exact .inl key
  right
  generalize Cat.offsGo p.offsets.bytes _ _ _ _ _ _ _ = R at k1 k2 k3 ⊢
  generalize hlo : W32.read p.offsets.bytes 0 = lo at *
  generalize hhi : W32.read p.offsets.bytes n = hi at *
  have hD : p.data.copySlice lo.toNat data data.size (hi.toNat - lo.toNat) false = data ++ p.data.extract lo.toNat hi.toNat := by
    rw [ByteArray.copySlice_eq_append, Nat.add_sub_cancel' hlh]
    have e1 : data.extract 0 data.size = data := ByteArray.extract_zero_size
    have e2 : ∀ k, data.extract (data.size + k) data.data.size = ByteArray.empty := fun k =>
      ByteArray.extract_eq_empty_iff.mpr (by simp only [ByteArray.size_data]; omega)
    rw [e1, e2, ByteArray.append_empty]
  have hds : (data ++ p.data.extract lo.toNat hi.toNat).size = data.size + (hi.toNat - lo.toNat) := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  have d2 : ∀ k, gb (data ++ p.data.extract lo.toNat hi.toNat) k = if k < data.size then gb data k else gb (p.data.extract lo.toNat hi.toNat) (k - data.size) :=
    fun k => gb_append ..
  rw [hD]
  generalize data ++ p.data.extract lo.toNat hi.toNat = D at *
  have hoff : ∀ j, j ≤ n → lo.toNat ≤ (W32.read p.offsets.bytes j).toNat ∧ (W32.read p.offsets.bytes j).toNat ≤ hi.toNat ∧
      (W32.read R (pos + j)).toNat = (W32.read p.offsets.bytes j).toNat - lo.toNat + data.size := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [show pos + 0 = pos from rfl, k3 pos (Nat.le_refl _), hlast, hlo]; omega
    · obtain ⟨a1, a2, a3⟩ := k2 j (by omega) hj
      refine ⟨a1, a2, ?_⟩
      rw [a3, UInt32.toNat_add, UInt32.toNat_sub, show data.size.toUInt32.toNat = data.size from
        UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le ‹data.size < 2 ^ 31› (by decide))]
      have := lo.toNat_lt; have := hi.toNat_lt
      omega
  refine ⟨k1, by rw [hds]; exact hfit, by simp [hlen], hpos, ?_, fun i hi' => ?_⟩
  · simp only
    rw [(hoff n (Nat.le_refl _)).2.2, hds, hhi]; omega
  · simp only [hds]
    rw [List.length_append] at hi'
    by_cases hil : i < l.length
    · obtain ⟨b0, b1, b2⟩ := hvals i hil
      rw [k3 i (by omega), k3 (i + 1) (by omega), List.getElem_append_left hil, ← b2]
      generalize (W32.read offs i).toNat = x at *
      generalize (W32.read offs (i + 1)).toNat = y at *
      refine ⟨b0, by omega, ?_⟩
      have := extract_shift (a := D) (b := data) (s := x) (d := x) (len := y - x) (by omega) (by omega) (fun k hk => by
        rw [d2, ite_eq_left (by omega)])
      rwa [Nat.add_sub_cancel' b0] at this
    · have hin : i - l.length < n := by simp at hi'; omega
      obtain ⟨c1, c2, c3⟩ := hoff (i - l.length) (by omega)
      obtain ⟨d1, d2', d3⟩ := hoff (i - l.length + 1) (by omega)
      have ho := hp (i - l.length) hin
      rw [show pos + (i - l.length) = i by omega] at c3
      rw [show pos + (i - l.length + 1) = i + 1 by omega] at d3
      rw [c3, d3, List.getElem_append_right (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      have hv : (List.ofFn (bytesAt p))[i - l.length]'(by simpa using hin) =
          p.data.extract (W32.read p.offsets.bytes (i - l.length)).toNat (W32.read p.offsets.bytes (i - l.length + 1)).toNat := by
        simp [bytesAt]; rfl
      rw [hv]
      generalize (W32.read p.offsets.bytes (i - l.length)).toNat = x at *
      generalize (W32.read p.offsets.bytes (i - l.length + 1)).toNat = y at *
      have := extract_shift (a := D) (b := p.data) (s := x - lo.toNat + data.size) (d := x) (len := y - x) (by omega) (by omega) (fun k hk => by
        rw [d2, ite_eq_right (by omega), gb_extract', ite_eq_left (by omega)]; congr 1; omega)
      rwa [Nat.add_sub_cancel' ho, show x - lo.toNat + data.size + (y - x) = y - lo.toNat + data.size by omega] at this

theorem strFold_sl {m : Nat} (hm : (m + 1) * 4 < USize.size) : ∀ (ps : Tabulean.Pieces StrBuf) (s : Cat.StrSt) (l : List ByteArray), (∀ p ∈ ps, InOrder p.2) →
    (s.offs.size = 0 ∨ SlOk m s l) → (ps.foldl (Cat.strStep m) s).offs.size = 0 ∨ SlOk m (ps.foldl (Cat.strStep m) s) (l ++ ps.flatMap fun p => List.ofFn (bytesAt p.2))
  | [], _, _, _, h => by simpa using h
  | p :: ps, s, l, hp, h => by
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact strFold_sl hm ps _ _ (fun x hx => hp x (by simp [hx])) (strStep_sl hm s l p (hp p (by simp)) h)

theorem inOrder_of {n : Nat} {c : Column .utf8 n} (h : TextWF c) : InOrder c.data := by
  intro hb i hi
  have hs : c.data.offsets.bytes.size = (n + 1) * 4 := c.data.offsets.size_eq
  have hu := c.data.offsets.lt_usize
  have := (h.arrow hb).1 i hi
  rw [read_rd (by omega) hu, read_rd (by omega) hu]; exact this

theorem slOk_wf {m : Nat} {s : Cat.StrSt} {l : List ByteArray} (hw : SlOk m s l)
    (hc : s.pos = m ∧ s.offs.size = (m + 1) * Word.width UInt32 ∧ s.offs.size < USize.size) (v : Option (Bitmap m))
    (hu : ∀ i : Fin m, (⟨⟨⟨s.offs, hc.2.1, hc.2.2⟩, s.data, none⟩, v⟩ : Column .utf8 m).validAt i = true → ∀ x, l[i.val]? = some x → x.IsValidUTF8) :
    TextWF (⟨⟨⟨s.offs, hc.2.1, hc.2.2⟩, s.data, none⟩, v⟩ : Column .utf8 m) := by
  have hU := usize_big
  obtain ⟨z1, z2, z3, -, z5, z6⟩ := hw
  have hl : l.length = m := z3.trans hc.1
  rw [hc.1] at z5
  have ho : ∀ i ≤ m, offAt s.offs i = (W32.read s.offs i).toNat := fun i hi => by rw [read_rd (by omega) (by omega)]; rfl
  refine ⟨fun _ => ⟨fun i hi => ?_, ?_, ?_, ?_, fun i hi => ?_⟩, fun a e => by cases e⟩
  · dsimp only; rw [ho i (by omega), ho (i + 1) (by omega)]; exact (z6 i (by omega)).1
  · dsimp only; rw [ho m (Nat.le_refl _), z5]; exact Nat.le_refl _
  · dsimp only; omega
  · dsimp only; rw [ho m (Nat.le_refl _), z5]; exact z2
  · refine Eq.mpr (congrArg ByteArray.IsValidUTF8 (z6 i.val (by omega)).2.2) ?_
    exact hu i hi _ (List.getElem?_eq_getElem _)

/-- Junta de blocos: offsets em ordem, e os bytes das linhas são os das peças. -/
theorem catStr_wf {ps : Tabulean.Pieces StrBuf} {m : Nat} (hm : (m + 1) * 4 < USize.size) (hp : ∀ p ∈ ps, InOrder p.2) {b : StrBuf m} (h : Cat.catStr? ps m = some b)
    (v : Option (Bitmap m)) (hu : ∀ i : Fin m, (⟨b, v⟩ : Column .utf8 m).validAt i = true →
      ∀ x, (ps.flatMap fun p => List.ofFn (bytesAt p.2))[i.val]? = some x → x.IsValidUTF8) : TextWF (⟨b, v⟩ : Column .utf8 m) := by
  have hU := usize_big
  unfold Cat.catStr? at h
  simp only at h
  generalize min (_ : Nat) _ = cap at h
  have hw := strFold_sl hm ps ⟨Raw.zeros32 (m + 1), ByteArray.emptyWithCapacity cap, 0⟩ [] hp
    (.inr ⟨Buf.size_replicate _ _, by simp [Cat.size_emptyCap], rfl, Nat.zero_le _, by
      have := Raw.rd32_zeros (m + 1) 0 hm
      rw [Raw.rd32_eq _ _ (by rw [Raw.zeros32, Buf.size_replicate]; exact hm)] at this
      simp only [USize.toNat_zero] at this
      simp only [this]; rfl, fun i hi => by simp at hi⟩)
  rw [List.nil_append] at hw
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  rcases hw with hw | hw
  · have := hc.2.1.symm.trans hw
    exact absurd this (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m) (by decide)))
  · exact slOk_wf hw hc v hu

/-- Numa junção, o que é válido veio de uma linha válida. -/
theorem pieces_utf8 {ps : Tabulean.Pieces (Column .utf8)} (hp : ∀ p ∈ ps, TextWF p.2) (hb : ∀ p ∈ ps, p.2.data.boxed = none) {i : Nat} {x : ByteArray}
    (hv : (ps.flatMap fun p => List.ofFn p.2.validAt)[i]? = some true) (hx : (ps.flatMap fun p => List.ofFn (bytesAt p.2.data))[i]? = some x) : x.IsValidUTF8 := by
  have hz := Cat.zipWith_flatMap Prod.mk (fun p : (n : Nat) × Column .utf8 n => List.ofFn p.2.validAt) (fun p => List.ofFn (bytesAt p.2.data)) ps (fun p => by simp)
  have h1 : (List.zipWith Prod.mk (ps.flatMap fun p => List.ofFn p.2.validAt) (ps.flatMap fun p => List.ofFn (bytesAt p.2.data)))[i]? = some (true, x) := by
    rw [List.getElem?_zipWith, hv, hx]
  rw [hz] at h1
  obtain ⟨p, p1, p2⟩ := List.mem_flatMap.1 (List.mem_of_getElem? h1)
  obtain ⟨j, j1, j2⟩ := List.getElem_of_mem p2
  simp only [List.getElem_zipWith, List.getElem_ofFn, Prod.mk.injEq] at j2
  rw [← j2.2]
  exact ((hp p p1).arrow (hb p p1)).2.2.2.2 _ j2.1

theorem strStep_boxed {m : Nat} {s : Cat.StrSt} {p : (n : Nat) × StrBuf n} (h : (Cat.strStep m s p).offs.size ≠ 0) : p.2.boxed = none ∧ s.offs.size ≠ 0 := by
  unfold Cat.strStep at h
  simp only at h
  split at h
  · rename_i hc; exact ⟨hc.2.1, hc.1⟩
  · exact absurd rfl h

theorem strFold_boxed {m : Nat} : ∀ (ps : Tabulean.Pieces StrBuf) (s : Cat.StrSt), (ps.foldl (Cat.strStep m) s).offs.size ≠ 0 → (∀ p ∈ ps, p.2.boxed = none) ∧ s.offs.size ≠ 0
  | [], _, h => ⟨by simp, h⟩
  | p :: ps, s, h => by
    obtain ⟨a, b⟩ := strFold_boxed ps _ h
    obtain ⟨c, d⟩ := strStep_boxed b
    exact ⟨fun x hx => by exact (List.mem_cons.1 hx).elim (fun e => e ▸ c) (a x), d⟩

theorem catStr_boxed {ps : Tabulean.Pieces StrBuf} {m : Nat} {b : StrBuf m} (h : Cat.catStr? ps m = some b) : ∀ p ∈ ps, p.2.boxed = none := by
  unfold Cat.catStr? at h
  simp only at h
  split at h
  · rename_i hc
    exact (strFold_boxed ps _ (hc.2.1 ▸ Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m) (by decide)))).1
  · cases h

theorem textWF_cat? {ps : Tabulean.Pieces (Column .utf8)} {m : Nat} (h : m * 8 < USize.size) (hp : ∀ p ∈ ps, TextWF p.2) {c : Column .utf8 m}
    (hc : Column.cat? ps m = some c) : TextWF c := by
  have hU := usize_big
  unfold Column.cat? at hc
  split at hc
  · cases hc
  rename_i data hd
  replace hd : Cat.catStr? (ps.map fun p => ⟨p.1, p.2.data⟩) m = some data := hd
  have hb : ∀ p ∈ ps, p.2.data.boxed = none := fun p hx => catStr_boxed hd ⟨p.1, p.2.data⟩ (List.mem_map.2 ⟨p, hx, rfl⟩)
  have ho : ∀ p ∈ (ps.map fun p => (⟨p.1, p.2.data⟩ : (n : Nat) × StrBuf n)), InOrder p.2 := by
    intro q hq
    obtain ⟨p, p1, rfl⟩ := List.mem_map.1 hq
    exact inOrder_of (hp p p1)
  have fin : ∀ v : Option (Bitmap m), (∀ i : Fin m, (⟨data, v⟩ : Column .utf8 m).validAt i = true →
      ∀ x, (ps.flatMap fun p => List.ofFn (bytesAt p.2.data))[i.val]? = some x → (ps.flatMap fun p => List.ofFn p.2.validAt)[i.val]? = some true) →
      TextWF (⟨data, v⟩ : Column .utf8 m) := fun v hv =>
    catStr_wf (by omega) ho hd v fun i hi x hx => by
      rw [List.flatMap_map] at hx
      exact pieces_utf8 hp hb (hv i hi x hx) hx
  split at hc
  · rename_i ha
    cases hc
    refine fin none fun i _ x hx => ?_
    have hlen : (ps.flatMap fun p => List.ofFn p.2.validAt).length = (ps.flatMap fun p => List.ofFn (bytesAt p.2.data)).length := by simp [List.length_flatMap]
    have hi := (List.getElem?_eq_some_iff.1 hx).1
    rw [← hlen] at hi
    rw [List.getElem?_eq_getElem hi]
    congr 1
    obtain ⟨p, p1, p2⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    obtain ⟨j, j2⟩ := List.mem_ofFn.1 p2
    rw [← j2]
    have := List.all_eq_true.1 ha p p1
    simp [Column.validAt, Option.isNone_iff_eq_none.1 this]
  · split at hc
    · cases hc
    rename_i v hv
    cases hc
    refine fin (some v) fun i hi x _ => ?_
    have hv := Cat.bitL_catBits? (fun p : (n : Nat) × Column .utf8 n => List.ofFn p.2.validAt) (fun p => by simp)
      (fun p => Column.bits_validBytes p.2) hv
    rw [← hv]
    simpa [Cat.bitL, Column.validAt] using hi

theorem colWF_cat? {t : DType} {ps : Tabulean.Pieces (Column t)} {m : Nat} (h : m * 8 < USize.size) (hp : ∀ p ∈ ps, ColWF t p.1 p.2) {c : Column t m}
    (hc : Column.cat? ps m = some c) : ColWF t m c := by
  cases t <;> first | exact trivial | exact textWF_cat? h hp hc

theorem colWF_cat {t : DType} {ps : Tabulean.Pieces (Column t)} {m : Nat} (h : m * 8 < USize.size) (hp : ∀ p ∈ ps, ColWF t p.1 p.2) : ColWF t m (Column.cat ps m h) := by
  unfold Column.cat
  split
  · rename_i c hc; exact colWF_cat? h hp hc
  · exact colWF_ofFn _ h

theorem colsWF_cat {m : Nat} (h : m * 8 < USize.size) (par : Bool) : ∀ {σ : Schema} {ps : Tabulean.Pieces (Cols σ)}, (∀ p ∈ ps, EachCol ColWF p.2) →
    EachCol ColWF (Cols.cat ps m h par)
  | [], _, _ => by unfold Cols.cat; trivial
  | (nm, t) :: σ, ps, hp => by
    have e : Cols.cat ps m h par = .cons nm (Column.cat (ps.map fun p => ⟨p.1, p.2.head⟩) m h) (Cols.cat (ps.map fun p => ⟨p.1, p.2.tail⟩) m h par) := by
      conv => lhs; rw [Cols.cat]
      split <;> rfl
    have split : ∀ {n : Nat} (cs : Cols ((nm, t) :: σ) n), EachCol ColWF cs → ColWF t n cs.head ∧ EachCol ColWF cs.tail := fun cs hc => by
      cases cs; exact hc
    rw [e]
    refine ⟨colWF_cat h fun q hq => ?_, colsWF_cat h par fun q hq => ?_⟩
    · obtain ⟨p, p1, rfl⟩ := List.mem_map.1 hq
      exact (split _ (hp p p1)).1
    · obtain ⟨p, p1, rfl⟩ := List.mem_map.1 hq
      exact (split _ (hp p p1)).2

/-! ## Dataframes -/

theorem colsWF_ofRowFn (n : Nat) (h : n * 8 < USize.size) : ∀ (σ : Schema) (f : Fin n → Row σ), EachCol ColWF (Cols.ofRowFn σ n f h)
  | [], _ => trivial
  | _ :: σ, _ => ⟨colWF_ofFn _ h, colsWF_ofRowFn n h σ _⟩

variable {σ : Schema}

theorem dfWF_ofRows (rs : List (Row σ)) : DfWF (DataFrame.ofRows σ rs) := colsWF_ofRowFn ..

theorem dfWF_vstack {a b : DataFrame σ} (ha : DfWF a) (hb : DfWF b) : DfWF (a.vstack b) :=
  colsWF_cat _ _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb

/-- **`concat` de dataframes bem formados é bem formado.** -/
theorem dfWF_concat {dfs : List (DataFrame σ)} (h : ∀ d ∈ dfs, DfWF d) : DfWF (DataFrame.concat dfs) := by
  unfold DataFrame.concat
  split
  · exact h _ (by simp)
  · refine colsWF_cat _ _ fun p hp => ?_
    obtain ⟨d, d1, rfl⟩ := List.mem_map.1 hp
    exact h d d1

end Tabulean.Parquet
