import Tabulean.Proof.ParquetTextConcat
import Tabulean.Proof.ParquetTextTake
import Tabulean.Api.StrCut
import Tabulean.Api.Horizontal
import Tabulean.Api.StrReplace
import Tabulean.Text.Normalize
import Tabulean.Api.TakeLook

/-! # Textos das expressões

`select`, `withColumns` e `filterE` calculam as expressões em blocos de linhas (`Column.blocks`), e as funções
de `.str` copiam ou escrevem bytes. As colunas de texto que saem daí são bem formadas (`TextWF`). -/

namespace Tabulean.Parquet
open Tabulean.IO

/-! ## Blocos de linhas -/

theorem offAt_slice {n : Nat} (o : Buf UInt32 (n + 1)) (lo len : Nat) (h : lo + len ≤ n) {i : Nat} (hi : i ≤ len) :
    offAt (o.slice lo (len + 1) (by omega)).bytes i = offAt o.bytes (lo + i) := by
  have := congrArg UInt32.toNat (Buf.get_slice o lo (len + 1) (by omega) ⟨i, by omega⟩)
  simp only [buf32_rd] at this
  simp only [offAt, Nat.mul_comm 4]; exact this

theorem view_wf {n : Nat} {c : Column .utf8 n} (hc : TextWF c) (lo len : Nat) (h : lo + len ≤ n) (v : Option (Bitmap len))
    (hv : ∀ (d : StrBuf len) (j : Fin len), (⟨d, v⟩ : Column .utf8 len).validAt j = true → c.validAt ⟨lo + j.val, by omega⟩ = true) :
    TextWF (⟨c.data.view lo len h, v⟩ : Column .utf8 len) := by
  refine ⟨fun hb => ?_, fun a e => ?_⟩
  · have hb : c.data.boxed = none := by simpa [StrBuf.view] using hb
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc.arrow hb
    have mono : ∀ k, lo + len + k ≤ n → offAt c.data.offsets.bytes (lo + len) ≤ offAt c.data.offsets.bytes (lo + len + k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih => intro hk; exact Nat.le_trans (ih (by omega)) (a1 _ (by omega))
    have hl := mono (n - (lo + len)) (by omega)
    rw [show lo + len + (n - (lo + len)) = n by omega] at hl
    refine ⟨fun i hi => ?_, ?_, a3, ?_, fun i hi => ?_⟩
    · show offAt (c.data.offsets.slice lo (len + 1) (by omega)).bytes _ ≤ offAt (c.data.offsets.slice lo (len + 1) (by omega)).bytes _
      rw [offAt_slice _ _ _ h (by omega), offAt_slice _ _ _ h (by omega)]; exact a1 _ (by omega)
    · show offAt (c.data.offsets.slice lo (len + 1) (by omega)).bytes _ ≤ c.data.data.size
      rw [offAt_slice _ _ _ h (Nat.le_refl _)]; omega
    · show offAt (c.data.offsets.slice lo (len + 1) (by omega)).bytes _ < _
      rw [offAt_slice _ _ _ h (Nat.le_refl _)]; omega
    · have := a5 ⟨lo + i.val, by omega⟩ (hv _ i hi)
      show (c.data.data.extract ((c.data.offsets.slice lo (len + 1) (by omega)).get _).toNat ((c.data.offsets.slice lo (len + 1) (by omega)).get _).toNat).IsValidUTF8
      rw [Buf.get_slice, Buf.get_slice]; exact this
  · have e : c.data.boxed.map (fun a => Array.ofFn (n := len) fun i => a.getD (lo + i.val) "") = some a := e
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.1 e
    simp

theorem colWF_slice {t : DType} {n : Nat} {c : Column t n} (hc : ColWF t n c) (q len : Nat) (h : 8 * q + len ≤ n) : ColWF t len (c.slice q len h) := by
  cases t <;> try exact trivial
  have hv : ∀ (d : StrBuf len) (j : Fin len), (⟨d, c.valid.map fun v => v.slice q len h⟩ : Column .utf8 len).validAt j = true →
      c.validAt ⟨8 * q + j.val, by omega⟩ = true := fun d j hj => by
    obtain ⟨cd, cv⟩ := c
    cases cv with
    | none => rfl
    | some b => simpa [Column.validAt, Bitmap.get_slice] using hj
  have hw := view_wf hc (8 * q) len h _ hv
  show TextWF (⟨StrBuf.sub c.data (8 * q) len h, _⟩ : Column .utf8 len)
  unfold StrBuf.sub
  cases e : Cat.catStr? [⟨len, c.data.view (8 * q) len h⟩] len with
  | none => exact hw
  | some b =>
    have hm : (len + 1) * 4 < USize.size := by
      have h1 : c.data.offsets.bytes.size = (n + 1) * 4 := c.data.offsets.size_eq
      have := c.data.offsets.lt_usize
      omega
    refine catStr_wf hm (fun p hp => ?_) e _ fun i hi x hx => ?_
    · rw [List.mem_singleton.1 hp]; exact inOrder_of hw
    · have hb := catStr_boxed e _ (List.mem_singleton.2 rfl)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
      rw [List.getElem?_eq_getElem (by simp)] at hx
      cases hx
      rw [List.getElem_ofFn]
      exact (hw.arrow hb).2.2.2.2 i hi

/-- O trecho de um operando, como coluna. -/
theorem colWF_winCol {t : DType} {n N : Nat} {c : Column t N} (hc : ColWF t N c) (q : Nat) (h : 8 * q + n ≤ N) : ColWF t n (Opd.winCol c q h) := by
  unfold Opd.winCol
  split
  · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact hc
  · exact colWF_slice hc ..

/-! ## `takeLook` -/

theorem takeF_wf {n m : Nat} {c : Column .utf8 n} (hc : TextWF c) (span : Fin m → Nat × Nat) (idx : Fin m → Fin n) (h : m * 8 < USize.size)
    (v : Option (Bitmap m)) (hv : ∀ (d : StrBuf m) j, (⟨d, v⟩ : Column .utf8 m).validAt j = true → c.validAt (idx j) = true)
    (hs : ∀ j, span j = (c.data.start (idx j), c.data.stop (idx j)) ∨ span j = (0, 0)) : TextWF (⟨StrBuf.takeF c.data span idx h, v⟩ : Column .utf8 m) := by
  unfold StrBuf.takeF
  simp only
  split
  · exact textWF_build _ h v
  · rename_i hb
    split
    · rename_i r e
      rw [StrBuf.slicesF?_eq] at e
      refine slices_wf e v fun j hj => ?_
      rcases hs j with k | k <;> rw [k]
      · exact (hc.arrow hb).2.2.2.2 (idx j) (hv _ j hj)
      · rw [show c.data.data.extract 0 0 = .empty from ByteArray.size_eq_zero_iff.1 (by simp)]
        exact ByteArray.isValidUTF8_empty
    · exact textWF_build _ h v

theorem colWF_lookPiece {t : DType} {n m : Nat} {c : Column t n} (hc : ColWF t n c) (b : Buf UInt32 m) (full : Bool) (hn : 0 < n) (o len : Nat) (hq : o + len ≤ m)
    (h : len * 8 < USize.size) : ColWF t len (c.lookPiece b full hn o len hq h) := by
  cases t <;> try exact trivial
  have hs : ∀ j : Fin len, (if hv : (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n then (c.data.start ⟨_, hv⟩, c.data.stop ⟨_, hv⟩) else (0, 0)) =
      (c.data.start (Column.orZero hn (b.get ⟨o + j.val, by omega⟩ - 1).toNat), c.data.stop (Column.orZero hn (b.get ⟨o + j.val, by omega⟩ - 1).toNat)) ∨
      (if hv : (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n then (c.data.start ⟨_, hv⟩, c.data.stop ⟨_, hv⟩) else (0, 0)) = (0, 0) := by
    intro j
    by_cases hv : (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n
    · left; simp [hv, Column.orZero]
    · right; simp [hv]
  unfold Column.lookPiece Column.lookFn
  simp only
  split
  · refine takeF_wf hc _ _ h _ (fun d j hj => ?_) hs
    obtain ⟨cd, cv⟩ := c
    cases cv with
    | none => rfl
    | some b => simpa [Column.validAt, Bitmap.get_gather] using hj
  · refine takeF_wf hc _ _ h _ (fun d j hj => ?_) hs
    simp only [Column.validAt, Bitmap.get_ofFn, Bool.and_eq_true] at hj
    exact hj.2

theorem colsWF_takeLook {m : Nat} (b : Buf UInt32 m) (full : Bool) (h : m * 8 < USize.size) (T : Nat) : ∀ {σ : Schema} {n : Nat} {cs : Cols σ n},
    EachCol ColWF cs → EachCol ColWF (cs.takeLook b full h T)
  | [], _, .nil, _ => trivial
  | _ :: _, _, .cons _ c rest, hc => by
    refine ⟨?_, colsWF_takeLook b full h T hc.2⟩
    show ColWF _ _ (c.takeLook b full h T)
    unfold Column.takeLook
    split
    · exact colWF_blocks h (fun _ _ _ => colWF_lookPiece hc.1 ..) (colWF_lookPiece hc.1 ..)
    · exact colWF_ofFn _ h

/-! ## Kernels -/

/-- O kernel dá colunas bem formadas a partir de colunas bem formadas. Vale para todos os da API. -/
def KernWF {t u : DType} {f : t.Val → Option u.Val} (K : Kern1 f) : Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (c : Column t n), ColWF t n c → ColWF u n (K.run h c)

/-- O mesmo, para dois operandos. -/
def Kern2WF {t u v : DType} {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) : Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n), ColWF v n (K.run h a b)

theorem colWF_other {t : DType} (h : t ≠ .utf8) {n : Nat} (c : Column t n) : ColWF t n c := by
  cases t <;> first | exact trivial | exact absurd rfl h

theorem kernWF_other {t u : DType} {f : t.Val → Option u.Val} (hu : u ≠ .utf8) (K : Kern1 f) : KernWF K := fun _ _ _ => colWF_other hu _
theorem kern2WF_other {t u v : DType} {f : t.Val → u.Val → Option v.Val} (hv : v ≠ .utf8) (K : Kern2 f) : Kern2WF K := fun _ _ _ => colWF_other hv _

theorem valid_of_bs {b : ByteArray} {p e : Nat} {l : List Char} (h : Utf8.bs b p e = Utf8.enc l) : (b.extract p e).IsValidUTF8 := by
  have hx : b.extract p e = l.utf8Encode := by
    rw [Utf8.utf8Encode_eq, ← h, ← Utf8.bs_extract]; apply ByteArray.ext; apply Array.toList_inj.mp; simp
  rw [hx]; exact ByteArray.isValidUTF8_utf8Encode

/-- `skip` para entre caracteres. -/
theorem skip_enc {b : ByteArray} {a : Bool} (ha : a = true → Utf8.asciiAll b = true) {p e : Nat} {he hs} (k : Nat) (hp : p ≤ e) {l : List Char}
    (hl : Utf8.bs b p e = Utf8.enc l) : p ≤ Utf8.skip b a p e he hs k ∧ Utf8.skip b a p e he hs k ≤ e ∧
      Utf8.bs b p (Utf8.skip b a p e he hs k) = Utf8.enc (l.take k) ∧ Utf8.bs b (Utf8.skip b a p e he hs k) e = Utf8.enc (l.drop k) := by
  obtain ⟨h1, h2, h3⟩ := Utf8.skip_spec ha (he := he) (hs := hs) k hp
  rw [hl, Utf8.advL_enc] at h3
  refine ⟨h1, h2, ?_, h3⟩
  have e1 := Utf8.bs_split b h1 h2
  have e2 := Utf8.enc_append (l.take k) (l.drop k)
  rw [List.take_append_drop, ← hl] at e2
  rw [h3] at e1
  exact List.append_cancel_right (e1.trans e2)

theorem textCol_wf {f : String → String} {fast : {n : Nat} → StrBuf n → n * 8 < USize.size → Option (StrBuf n)} {hf}
    (hw : ∀ {n : Nat} (c : Column .utf8 n) (h : n * 8 < USize.size) (r : StrBuf n), TextWF c → fast c.data h = some r → TextWF (⟨r, c.valid⟩ : Column .utf8 n)) :
    KernWF (Kern1.textCol f fast hf) := by
  intro n h c hc
  show TextWF (match fast (n := n) c.data h with | some r => _ | none => _)
  split
  · rename_i r e; exact hw c h r hc e
  · exact textWF_build _ h _

/-- `.str.slice`. -/
theorem kernWF_slice (offset : Int) (length : Option Nat) : KernWF (StrKern.slice offset length) := by
  refine textCol_wf fun {n} c h r _ e => ?_
  unfold StrKern.slice? at e
  split at e
  · cases e
  rename_i a m
  obtain ⟨hc, ha⟩ := StrBuf.mode_spec m
  split at e
  case isFalse => cases e
  rename_i k
  refine slices_wf e _ fun i _ => ?_
  have hi := StrKern.allOk_spec k i
  obtain ⟨h1, h2, _⟩ := StrBuf.rowOk_iff hi
  have h3 := c.data.stop_lt i
  have u : ∀ q, q ≤ c.data.stop i → (UInt32.ofNat q).toNat = q := fun q hq => UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hq h3)
  simp only [Buf.get_ofFn]
  generalize (StrKern.from? c.data a offset i h2) = f
  obtain ⟨l1, l2, _, l4⟩ := skip_enc ha (he := h2) (hs := h3) f.toNat h1 (StrBuf.enc_load hc hi).symm
  generalize Utf8.skip c.data.data a (c.data.start i) (c.data.stop i) h2 h3 f.toNat = lo at l1 l2 l4 ⊢
  rw [u lo l2]
  cases length with
  | none => simp only; rw [u _ (Nat.le_refl _)]; exact valid_of_bs l4
  | some m =>
    simp only
    obtain ⟨r1, r2, r3, _⟩ := skip_enc ha (he := h2) (hs := h3) ((f + m).toNat - f.toNat) l2 l4
    rw [u _ r2]; exact valid_of_bs r3

/-- Uma coluna escrita linha a linha, em que a linha `j` são os bytes dos caracteres `l j`. -/
theorem put_wf {m : Nat} {w : Fin m → ByteArray → ByteArray} {h : m * 8 < USize.size} {r : StrBuf m} (l : Fin m → List Char)
    (hw : ∀ j a, (w j a).data.toList = a.data.toList ++ Utf8.enc (l j)) (e : StrBuf.put? w h = some r) (v : Option (Bitmap m)) :
    TextWF (⟨r, v⟩ : Column .utf8 m) := by
  have hU := usize_big
  unfold StrBuf.put? at e
  obtain ⟨k1, k2⟩ := StrPut.run_spec (fun j => (l j).utf8Encode) w (fun j a => by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [hw, ByteArray.data_append, Array.toList_append, Utf8.utf8Encode_eq]; simp) h
  simp only at e
  split at e
  case isFalse => cases e
  rename_i hb
  cases e
  rw [k1] at hb
  generalize hg : (fun j => (l j).utf8Encode) = g at *
  have hle : ∀ k, k ≤ m → (Slices.cat g k).size ≤ (Slices.cat g m).size := fun k hk => Slices.size_cat_le g k hk
  have hoff : ∀ i ≤ m, (Word.read (α := UInt32) (StrPut.run w h).1.2 i).toNat = (Slices.cat g i).size := fun i hi => by
    rw [k2 i hi, UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (hle i hi) (Nat.lt_trans hb (by decide)))]
  have hoff' : ∀ i ≤ m, offAt (StrPut.run w h).1.2 i = (Slices.cat g i).size := fun i hi => by
    have := hoff i hi
    have e := buf32_rd (n := m + 1) ⟨(StrPut.run w h).1.2, (StrPut.run w h).2, by rw [(StrPut.run w h).2]; exact StrBuf.offs_small m h⟩ ⟨i, by omega⟩
    have e' : Word.read (α := UInt32) (StrPut.run w h).1.2 i = _ := e
    unfold offAt; rw [Nat.mul_comm 4, ← this, e']
  refine ⟨fun _ => ⟨fun i hi => ?_, ?_, ?_, ?_, fun j hj => ?_⟩, fun a e => by cases e⟩
  · dsimp only; rw [hoff' i (by omega), hoff' (i + 1) (by omega), Slices.cat_succ g i hi, ByteArray.size_append]; omega
  · dsimp only; rw [hoff' m (Nat.le_refl _), k1]; exact Nat.le_refl _
  · dsimp only; rw [k1]; omega
  · dsimp only; rw [hoff' m (Nat.le_refl _)]; exact hb
  · show ((StrPut.run w h).1.1.extract (Word.read (α := UInt32) (StrPut.run w h).1.2 j.val).toNat (Word.read (α := UInt32) (StrPut.run w h).1.2 (j.val + 1)).toNat).IsValidUTF8
    rw [hoff _ (by omega), hoff _ j.isLt, k1, Slices.extract_cat]
    subst hg
    exact ByteArray.isValidUTF8_utf8Encode

/-- Troca de caracteres, um a um: `.str.toLowercase` e `.str.toUppercase`. -/
theorem case_wf {g : Char → List Char} {asc : UInt8 → UInt8} {emit : ByteArray → Char → ByteArray} (H : Utf8.CaseOk g asc emit) {n : Nat} (c : Column .utf8 n)
    (h : n * 8 < USize.size) (r : StrBuf n) (hw : TextWF c) (e : StrKern.case? asc emit c.data h = some r) : TextWF (⟨r, c.valid⟩ : Column .utf8 n) := by
  unfold StrKern.case? at e
  split at e
  · cases e
  · rename_i m
    obtain ⟨hc, ha⟩ := StrBuf.mode_spec m
    split at e
    case isFalse => cases e
    rename_i hs
    split at e
    case isFalse => cases e
    rename_i k
    cases e
    have hb : c.data.boxed = none := by simpa [StrBuf.clean] using (Bool.and_eq_true_iff.1 hc).1
    obtain ⟨a1, a2, a3, a4, _⟩ := hw.arrow hb
    have hz : (StrKern.mapBytes asc c.data.data hs).size = c.data.data.size := by
      have := congrArg List.length (StrKern.mapBytes_eq asc c.data.data hs); simpa using this
    refine ⟨fun _ => ⟨a1, ?_, ?_, a4, fun i _ => ?_⟩, fun a e => by cases e⟩
    · dsimp only; rw [hz]; exact a2
    · dsimp only; rw [hz]; exact a3
    · have hx := StrBuf.enc_load hc (StrKern.allOk_spec k i)
      refine valid_of_bs (l := (c.data.load i).toList.flatMap g) ?_
      rw [Utf8.enc_flatMap_ascii H _ (fun x hx' => ?_), hx]
      · simp only [Utf8.bs, StrKern.mapBytes_eq, List.map_take, List.map_drop]; rfl
      · rw [hx] at hx'
        obtain ⟨j, hj, rfl⟩ := Utf8.mem_bs hx'
        exact Utf8.asciiAll_spec (ha rfl) j hj
  · rename_i m
    have hc := (StrBuf.mode_spec m).1
    split at e
    case isFalse => cases e
    rename_i hk
    refine put_wf (fun i => (c.data.load i).toList.flatMap g) (fun j a => ?_) e _
    have hj := StrKern.allOk_spec hk j
    obtain ⟨h1, h2, _⟩ := StrBuf.rowOk_iff hj
    have h3 := c.data.stop_lt j
    have big := USize.le_size
    rw [Utf8.toList_caseGo H, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), ← StrBuf.enc_load hc hj, Utf8.caseL_enc H]

/-- `.str.stripAccents`. -/
theorem kernWF_unaccent : KernWF StrKern.unaccentK := textCol_wf fun c h r hw e => case_wf StrKern.unaccent_ok c h r hw e

theorem squeeze_wf {asc : UInt8 → UInt8} {g : Char → Option Char} (H : Utf8.PlainOk asc g) {n : Nat} (c : Column .utf8 n)
    (h : n * 8 < USize.size) (r : StrBuf n) (e : StrKern.squeeze? asc g c.data h = some r) : TextWF (⟨r, c.valid⟩ : Column .utf8 n) := by
  unfold StrKern.squeeze? at e
  split at e
  case isFalse => cases e
  rename_i hm
  split at e
  case isFalse => cases e
  rename_i hk
  exact put_wf (fun i => collapseList ((c.data.load i).toList.filterMap g)) (fun j o => StrKern.squeeze_row H hm (StrKern.allOk_spec hk j) o _) e _

/-- `.str.collapseSpaces`. -/
theorem kernWF_collapse : KernWF StrKern.collapseK := textCol_wf fun c h r _ e => squeeze_wf StrKern.collapse_ok c h r e
/-- `.str.normalize`. -/
theorem kernWF_normalize : KernWF StrKern.normalizeK := textCol_wf fun c h r _ e => squeeze_wf StrKern.plain_ok c h r e

/-- `.str.toLowercase`. -/
theorem kernWF_lower : KernWF StrKern.toLowercase := textCol_wf fun c h r hw e => case_wf Utf8.lower_ok c h r hw e
/-- `.str.toUppercase`. -/
theorem kernWF_upper : KernWF StrKern.toUppercase := textCol_wf fun c h r hw e => case_wf Utf8.upper_ok c h r hw e

/-- `.str.stripChars`, `stripPrefix`, `stripSuffix`, `head` e `tail`. -/
theorem kernWF_cut {f : List Char → List Char} (C : Cut f) : KernWF C.kern := by
  refine textCol_wf fun {n} c h r _ e => ?_
  unfold Cut.col? at e
  split at e
  · cases e
  rename_i a m
  obtain ⟨hc, ha⟩ := StrBuf.mode_spec m
  split at e
  case isFalse => cases e
  rename_i k
  refine slices_wf e _ fun i _ => ?_
  have hi := StrKern.allOk_spec k i
  obtain ⟨h1, h2, _⟩ := StrBuf.rowOk_iff hi
  have h3 := c.data.stop_lt i
  obtain ⟨q1, q2, q3⟩ := C.ok c.data.data a (c.data.start i) (c.data.stop i) h2 h3 _ h1 ha (StrBuf.enc_load hc hi).symm
  have u : ∀ q, q ≤ c.data.stop i → (UInt32.ofNat q).toNat = q := fun q hq => UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hq h3)
  simp only [Buf.get_ofFn, u _ q1, u _ q2]
  exact valid_of_bs q3

/-- `.str.replace` e `.str.replaceAll`. -/
theorem kernWF_replace (pat rep : String) (b : Bool) (k : Nat) : KernWF (StrKern.replace pat rep b k) := by
  unfold StrKern.replace
  simp only
  split
  · rename_i hpb
    refine textCol_wf fun {n} c h r _ e => ?_
    unfold StrKern.replace? at e
    split at e
    case isFalse => cases e
    rename_i hc
    split at e
    case isFalse => cases e
    rename_i hk
    refine put_wf (fun i => repL pat.toList rep.toList (Utf8.lim b k) (c.data.load i).toList) (fun j a => ?_) e _
    have hj := StrKern.allOk_spec hk j
    obtain ⟨h1, h2, _⟩ := StrBuf.rowOk_iff hj
    have h3 := c.data.stop_lt j
    have hp := StrKern.toList_ne_nil hpb
    rw [← Utf8.repL_enc _ _ hp, StrBuf.enc_load hc hj, Utf8.enc_toList, Utf8.enc_toList]
    have hl : pat.toByteArray.data.toList.length = pat.toByteArray.size := by simp
    split
    · rename_i k2
      have big := USize.le_size
      have e1 : (USize.ofNat (c.data.stop j - pat.toByteArray.size + 1)).toNat = c.data.stop j - pat.toByteArray.size + 1 := toNat_ofNat_lt (by omega)
      have e2 : (USize.ofNat (c.data.start j)).toNat = c.data.start j := toNat_ofNat_lt (by omega)
      rw [Utf8.toList_repGo rfl h2 (by rw [e1]; omega) _ _ _ _ _ (Nat.le_refl _) (by rw [e2]; exact h1), e2, Utf8.bs_nil (Nat.le_refl _), List.append_nil]
    · rename_i k2
      rw [Utf8.toList_putBytes, repL_short _ _ _ _ (by rw [Utf8.length_bs h2, hl]; omega)]
  · exact fun h _ _ => textWF_build _ h _

/-- `clip`, que também vale para textos. -/
theorem kernWF_clip {t : DType} (lo hi : t.Val) {f : t.Val → Option t.Val} (e) : KernWF ((clipK t lo hi).congr (g := f) e) := by
  cases t <;> first | exact fun _ _ _ => trivial | exact fun h _ _ => textWF_build _ h _

def OpdWF {t : DType} {n : Nat} : Opd t n → Prop
  | .win (N := N) c _ _ => ColWF t N c
  | .lit _ => True

theorem colWF_toCol {t : DType} {n : Nat} {o : Opd t n} (h : n * 8 < USize.size) (hc : OpdWF o) : ColWF t n (o.toCol h) := by
  match o with
  | .win c q hq => exact colWF_winCol hc q hq
  | .lit none => cases t <;> first | exact trivial | exact textWF_build _ h _
  | .lit (some x) => exact colWF_ofFnDense _ h

/-- O kernel que recebe os nulos pode devolver um dos operandos: o resultado é bem formado se eles são. -/
def KernOptWF {t u v : DType} {f : Option t.Val → Option u.Val → Option v.Val} (K : KernOpt f) : Prop :=
  ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n), OpdWF a → OpdWF b → ColWF v n (K.run h a b)

theorem kernOptWF_pick {t : DType} (g : t.Val → t.Val → t.Val) : KernOptWF (KernOpt.pick g) := by
  cases t
  case utf8 =>
    intro n h a b ha hb
    unfold KernOpt.pick
    dsimp only
    split
    · split
      · exact textWF_build _ h _
      · exact textWF_build _ h _
    · split
      · exact textWF_build _ h _
      · exact textWF_build _ h _
    · split
      · exact textWF_build _ h _
      · exact textWF_build _ h _
    · exact colWF_ofFnDense _ h
    · exact colWF_toCol h ha
    · exact colWF_toCol h hb
  all_goals exact fun _ _ _ _ _ => trivial

/-- `minHorizontal` e `maxHorizontal`. -/
theorem kernOptWF_min (t : DType) : KernOptWF t.minOfK := by cases t <;> first | exact kernOptWF_pick _ | exact fun _ _ _ _ _ => trivial
theorem kernOptWF_max (t : DType) : KernOptWF t.maxOfK := by cases t <;> first | exact kernOptWF_pick _ | exact fun _ _ _ _ _ => trivial

/-! ## Expressões -/

/-- Os kernels da expressão dão textos bem formados. Vale para toda expressão escrita com a API (tática `text_wf`); só um
`mapK` ou `zipK` montado à mão, que produza texto, precisa de prova. -/
def ExprWF {σ : Schema} : {t : DType} → Expr σ t → Prop
  | _, .col _ | _, .lit _ => True
  | _, .map _ _ a | _, .isNull a => ExprWF a
  | _, .zip _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => ExprWF a ∧ ExprWF b
  | _, .mapK _ _ K a => KernWF K ∧ ExprWF a
  | _, .zipK _ _ K a b => Kern2WF K ∧ ExprWF a ∧ ExprWF b
  | _, .zipOpt _ _ K a b => KernOptWF K ∧ ExprWF a ∧ ExprWF b
  | _, .cond c a b => ExprWF c ∧ ExprWF a ∧ ExprWF b

/-- `ExprWF` para uma lista de expressões. -/
def ExprsWF {σ : Schema} : {τ : Schema} → Exprs σ τ → Prop
  | [], .nil => True
  | _ :: _, .cons _ e es => ExprWF e ∧ ExprsWF es

/-- Fecha `ExprWF e`, `ExprsWF es` e `WinsWF ws` para expressões escritas com a API. -/
syntax "text_wf" : tactic
macro_rules | `(tactic| text_wf) => `(tactic| repeat' first
  | exact True.intro
  | with_reducible exact kernWF_slice _ _
  | with_reducible exact kernWF_lower
  | with_reducible exact kernWF_upper
  | with_reducible exact kernWF_unaccent
  | with_reducible exact kernWF_collapse
  | with_reducible exact kernWF_normalize
  | with_reducible exact kernWF_cut _
  | with_reducible exact kernWF_replace _ _ _ _
  | exact kernWF_other (by decide) _
  | exact kern2WF_other (by decide) _
  | with_reducible exact kernWF_clip _ _ _
  | with_reducible exact kernOptWF_min _
  | with_reducible exact kernOptWF_max _
  | apply And.intro)

theorem colWF_pickCol {t : DType} {n : Nat} (h : n * 8 < USize.size) (m : Bitmap n) (a b : Column t n) : ColWF t n (pickCol h m a b) := by
  cases t <;> first | exact trivial | exact textWF_build _ h _

theorem opdWF_col {t : DType} {n : Nat} {c : Column t n} (h : ColWF t n c) : OpdWF (.col c) := h

theorem opdWF_evalO {σ : Schema} {v : Expr.View σ} (hv : ∀ {t : DType} (ix : Idx σ t), OpdWF (v.col ix)) {t : DType} (e : Expr σ t) :
    ExprWF e → OpdWF (e.evalO v) := by
  induction e with
  | col ix => intro _; unfold Expr.evalO; exact hv ix
  | lit _ => intro _; unfold Expr.evalO; trivial
  | map => intro _; unfold Expr.evalO; exact opdWF_col (colWF_ofFn _ _)
  | zip => intro _; unfold Expr.evalO; exact opdWF_col (colWF_ofFn _ _)
  | mapK _ f K a ih =>
    intro h
    have ih := ih h.2
    unfold Expr.evalO
    split
    · trivial
    · rename_i c q hq e; rw [e] at ih; exact opdWF_col (h.1 _ _ (colWF_winCol ih q hq))
  | zipK => intro h; unfold Expr.evalO; exact opdWF_col (h.1 ..)
  | zipOpt _ _ K a b iha ihb => intro h; unfold Expr.evalO; exact opdWF_col (h.1 _ _ _ (iha h.2.1) (ihb h.2.2))
  | cmp => intro _; unfold Expr.evalO; exact opdWF_col (colWF_other (by decide) _)
  | and => intro _; unfold Expr.evalO; exact opdWF_col (colWF_other (by decide) _)
  | or => intro _; unfold Expr.evalO; exact opdWF_col (colWF_other (by decide) _)
  | isNull => intro _; unfold Expr.evalO; exact opdWF_col (colWF_other (by decide) _)
  | fillNull a b iha _ =>
    intro h
    unfold Expr.evalO
    simp only
    split
    · exact opdWF_col (colWF_toCol v.small (iha h.1))
    · exact opdWF_col (colWF_pickCol ..)
  | cond => intro _; unfold Expr.evalO; exact opdWF_col (colWF_pickCol ..)

theorem colWF_getIdx {t : DType} {n : Nat} : ∀ {σ : Schema} {cs : Cols σ n} (ix : Idx σ t), EachCol ColWF cs → ColWF t n (cs.getIdx ix)
  | _ :: _, .cons _ _ _, .here, h => h.1
  | _ :: _, .cons _ _ _, .there ix, h => colWF_getIdx ix h.2

theorem colWF_evalAll {σ : Schema} {df : DataFrame σ} (hd : DfWF df) {t : DType} {e : Expr σ t} (h : ExprWF e) : ColWF t df.nrows (e.evalAll df) :=
  colWF_toCol df.small (opdWF_evalO (v := .all df) (fun ix => colWF_getIdx ix hd) e h)

theorem colWF_evalCol {σ : Schema} {df : DataFrame σ} (hd : DfWF df) {t : DType} {e : Expr σ t} (h : ExprWF e) : ColWF t df.nrows (e.evalCol df) := by
  unfold Expr.evalCol
  split
  · exact colWF_getIdx _ hd
  · exact colWF_evalAll hd h

/-- **Uma expressão calculada em blocos dá uma coluna bem formada.** -/
theorem colWF_evalColT {σ : Schema} {df : DataFrame σ} (hd : DfWF df) {t : DType} {e : Expr σ t} (h : ExprWF e) (T : Nat) :
    ColWF t df.nrows (e.evalColT df T) := by
  unfold Expr.evalColT
  split
  · exact colWF_getIdx _ hd
  · have hb := fun q len hq => colWF_toCol (Expr.View.block df q len hq).small (opdWF_evalO (v := .block df q len hq) (fun ix => colWF_getIdx ix hd) _ h)
    simp only
    split
    · exact colWF_blocks df.small hb (colWF_evalAll hd h)
    · exact colWF_blocksAt df.small hb (colWF_evalAll hd h)

theorem colsWF_evalColsT {σ : Schema} {df : DataFrame σ} (hd : DfWF df) (T : Nat) : ∀ {τ : Schema} {es : Exprs σ τ}, ExprsWF es →
    EachCol ColWF (es.evalColsT df T)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, h => ⟨colWF_evalColT hd h.1 T, colsWF_evalColsT hd T h.2⟩

end Tabulean.Parquet
