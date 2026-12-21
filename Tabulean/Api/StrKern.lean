import Tabulean.Api.Lower
import Tabulean.Api.Take
import Tabulean.Compute.TextFn
import Tabulean.Compute.TextCase

/-! # `.str` por coluna

Cada função de `.str` tem aqui a versão por coluna (`Kern1`), que lê os bytes da linha no buffer.
Há três casos, decididos uma vez por coluna (`TextBuf.mode`):
* buffer todo em ASCII: um byte é um caractere, e não é preciso procurar as bordas;
* UTF-8 válido: os caracteres são contados pelos bytes iniciais;
* o resto (bytes inválidos, ou textos fora do layout Arrow): valor a valor, com a função sobre `String`. -/

namespace Tabulean

namespace TextBuf
variable {n : Nat}

/-- `some true`: só ASCII; `some false`: UTF-8 válido; `none`: nenhum dos dois. -/
def mode (s : TextBuf n) : Option Bool :=
  match s.facts with
  | .ascii _ => some true
  | .utf8 _ => some false
  | .unknown => if Utf8.asciiAll s.data then some true else if Utf8.valid s.data then some false else none

theorem mode_spec {s : TextBuf n} {a : Bool} (h : s.mode = some a) :
    s.clean = true ∧ (a = true → Utf8.Ascii s.data) := by
  unfold mode at h
  unfold clean
  cases hf : s.facts with
  | ascii k => exact ⟨rfl, fun _ => k⟩
  | utf8 k => rw [hf] at h; cases h; exact ⟨rfl, fun h => by cases h⟩
  | unknown =>
    rw [hf] at h
    dsimp only at h ⊢
    split at h
    · rename_i k
      have k := Utf8.asciiAll_spec k
      exact ⟨Utf8.valid_of_utf8 k.valid, fun _ => k⟩
    · split at h
      · rename_i k; cases h; exact ⟨k, fun h => by cases h⟩
      · cases h

/-- **Os bytes da linha são os dos caracteres do texto.** -/
theorem enc_load {s : TextBuf n} (hc : s.clean = true) {i : Fin n} (h : s.rowOk i = true) :
    Utf8.enc (s.load i).toList = Utf8.bs s.data (s.start i) (s.stop i) := by
  rw [Utf8.enc_toList, toByteArray_load hc h, Utf8.bs_extract]

end TextBuf

/-! ## Resultado que não é texto: linha a linha -/

/-- Função `f` de um texto, dada por `row` nas linhas boas de um buffer bom. -/
@[inline] def Kern1.text {u : DType} (f : String → u.Val)
    (row : {n : Nat} → (s : TextBuf n) → Bool → (i : Fin n) → s.rowOk i = true → u.Val)
    (hrow : ∀ {n : Nat} (s : TextBuf n) (a : Bool) (i : Fin n) (h : s.rowOk i = true), s.clean = true →
      (a = true → Utf8.Ascii s.data) → row s a i h = f (s.load i)) :
    Kern1 (t := .utf8) (u := u) (fun x => some (f x)) where
  run {n} h c :=
    match StrBuf.text? c.data with
    | some s =>
      match s.mode with
      | some a => { data := u.build n (fun i => if k : s.rowOk i = true then row s a i k else f (s.load i)) h, valid := c.valid }
      | none => (Kern1.total (t := .utf8) (u := u) f).run h c
    | none => (Kern1.total (t := .utf8) (u := u) f).run h c
  ok {n} h c i := by
    split
    · rename_i s hs
      split
      · rename_i a e
        have m := TextBuf.mode_spec e
        rw [Column.get_eq_vget, Column.get_eq_vget]
        simp only [DType.load_build, u.canon_id]
        have : (if k : s.rowOk i = true then row s a i k else f (s.load i)) = f (DType.load .utf8 c.data i) := by
          rw [show DType.load .utf8 c.data i = s.load i from (StrBuf.load_text? hs i).symm]
          split
          · exact hrow _ _ _ _ m.1 m.2
          · rfl
        rw [this]
        cases vget c.valid i <;> rfl
      · exact Kern1.ok _ h c i
    · exact Kern1.ok _ h c i

namespace StrKern
open Utf8

def lenBytes : Kern1 (t := .utf8) (u := .int64) (fun x => some (Int64.ofNat (x : String).utf8ByteSize)) :=
  .text (u := .int64) (fun x => Int64.ofNat x.utf8ByteSize) (fun s _ i _ => Int64.ofNat (s.stop i - s.start i)) (by
    intro n s a i h hc _
    obtain ⟨_, h2, _⟩ := TextBuf.rowOk_iff h
    congr 1
    rw [← String.size_toByteArray, TextBuf.toByteArray_load hc h, ByteArray.size_extract]; omega)

def lenChars : Kern1 (t := .utf8) (u := .int64) (fun x => some (Int64.ofNat (x : String).length)) :=
  .text (u := .int64) (fun x => Int64.ofNat x.length)
    (fun s a i h => Int64.ofNat (count s.data a (s.start i) (s.stop i) (TextBuf.rowOk_iff h).2.1 (s.stop_lt i))) (by
    intro n s a i h hc ha
    rw [count_eq ha (TextBuf.rowOk_iff h).1, ← TextBuf.enc_load hc h, ← length_eq, String.length_toList])

/-- O texto começa com os bytes `pb`? -/
@[inline] def startsRow {n : Nat} (pb : ByteArray) (s : TextBuf n) (i : Fin n) (h : s.rowOk i = true) : Bool :=
  if k : s.start i + pb.size ≤ s.stop i then
    eqAt s.data pb (s.start i) (Nat.le_trans k (TextBuf.rowOk_iff h).2.1) (Nat.lt_of_le_of_lt k (s.stop_lt i))
  else false

def startsWith (p : String) : Kern1 (t := .utf8) (u := .bool) (fun x => some ((x : String).startsWith p)) :=
  let pb := p.toByteArray
  .text (u := .bool) (fun x => x.startsWith p) (fun s _ i h => startsRow pb s i h) (by
    intro n s a i h hc _
    obtain ⟨_, h2, _⟩ := TextBuf.rowOk_iff h
    have hl := length_bs (p := s.start i) h2
    rw [Bool.eq_iff_iff, String.startsWith_string_iff, ← enc_prefix, TextBuf.enc_load hc h, enc_toList]
    have hp : p.toByteArray.data.toList.length = p.toByteArray.size := by simp
    unfold startsRow
    split
    · rename_i k
      rw [eqAt_iff, List.prefix_iff_eq_take, hp, bs_take _ _ _ _ k]; exact eq_comm
    · rename_i k
      have k : ¬ s.start i + p.toByteArray.size ≤ s.stop i := k
      exact ⟨fun h => (by cases h), fun h => (by have := h.length_le; omega)⟩)

/-- O texto termina com os bytes `pb`? -/
@[inline] def endsRow {n : Nat} (pb : ByteArray) (s : TextBuf n) (i : Fin n) (h : s.rowOk i = true) : Bool :=
  if k : s.start i + pb.size ≤ s.stop i then
    have h2 := (TextBuf.rowOk_iff h).2.1
    have h3 := s.stop_lt i
    eqAt s.data pb (s.stop i - pb.size) (by omega) (by omega)
  else false

def endsWith (p : String) : Kern1 (t := .utf8) (u := .bool) (fun x => some ((x : String).endsWith p)) :=
  let pb := p.toByteArray
  .text (u := .bool) (fun x => x.endsWith p) (fun s _ i h => endsRow pb s i h) (by
    intro n s a i h hc _
    obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff h
    have hl := length_bs (p := s.start i) h2
    have hs : (s.load i).endsWith p = true ↔ p.toList <:+ (s.load i).toList := by
      have := String.Slice.endsWith_string_iff (pat := p) (s := (s.load i).toSlice)
      rwa [String.copy_toSlice] at this
    rw [Bool.eq_iff_iff, hs, ← enc_suffix, TextBuf.enc_load hc h, enc_toList]
    have hp : p.toByteArray.data.toList.length = p.toByteArray.size := by simp
    unfold endsRow
    split
    · rename_i k
      have k : s.start i + p.toByteArray.size ≤ s.stop i := k
      rw [eqAt_iff, List.suffix_iff_eq_drop, hp, hl, bs_drop, show s.stop i - p.toByteArray.size + p.toByteArray.size = s.stop i by omega,
        show s.start i + (s.stop i - s.start i - p.toByteArray.size) = s.stop i - p.toByteArray.size by omega]; exact eq_comm
    · rename_i k
      have k : ¬ s.start i + p.toByteArray.size ≤ s.stop i := k
      exact ⟨fun h => (by cases h), fun h => (by have := h.length_le; omega)⟩)

/-- Os bytes `pb`, com `0 < pb.size`, aparecem no texto? -/
@[inline] def containsRow {n : Nat} (pb : ByteArray) (f : UInt8) (hpb : 0 < pb.size) (s : TextBuf n) (i : Fin n) (h : s.rowOk i = true) : Bool :=
  if k : s.start i + pb.size ≤ s.stop i then
    have h2 := (TextBuf.rowOk_iff h).2.1
    have h3 := s.stop_lt i
    have big := USize.le_size
    have e : (USize.ofNat (s.stop i - pb.size + 1)).toNat = s.stop i - pb.size + 1 := toNat_ofNat_lt (by omega)
    findU s.data pb f hpb (USize.ofNat (s.start i)) (USize.ofNat (s.stop i - pb.size + 1)) (by rw [e]; omega) (by rw [e]; omega)
  else false

def contains (p : String) : Kern1 (t := .utf8) (u := .bool) (fun x => some ((x : String).contains p)) :=
  let pb := p.toByteArray
  if hpb : 0 < pb.size then
    let f := pb[0]
    .text (u := .bool) (fun x => x.contains p) (fun s _ i h => containsRow pb f hpb s i h) (by
      intro n s a i h hc _
      obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff h
      have hl := length_bs (p := s.start i) h2
      rw [Bool.eq_iff_iff, String.contains_string_iff, ← enc_infix, TextBuf.enc_load hc h, enc_toList]
      have hp : p.toByteArray.data.toList.length = p.toByteArray.size := by simp
      have big := USize.le_size
      have h3 := s.stop_lt i
      have hpb : 0 < p.toByteArray.size := hpb
      unfold containsRow
      split
      · rename_i k
        have k : s.start i + p.toByteArray.size ≤ s.stop i := k
        rw [findU_iff rfl, toNat_ofNat_lt (by omega), toNat_ofNat_lt (show s.stop i - p.toByteArray.size + 1 < _ by omega)]
        constructor
        · rintro ⟨j, j1, j2, j3⟩
          have j2 : j < s.stop i - p.toByteArray.size + 1 := j2
          have j3 : bs s.data j (j + p.toByteArray.size) = p.toByteArray.data.toList := j3
          refine ⟨bs s.data (s.start i) j, bs s.data (j + p.toByteArray.size) (s.stop i), ?_⟩
          rw [← j3, bs_split _ j1 (Nat.le_add_right _ _), bs_split _ (by omega) (by omega)]
        · rintro ⟨x, y, e⟩
          have hlen := congrArg List.length e
          rw [List.length_append, List.length_append, hp, hl] at hlen
          refine ⟨s.start i + x.length, by omega, show _ < s.stop i - p.toByteArray.size + 1 by omega, ?_⟩
          show bs _ _ (_ + p.toByteArray.size) = _
          rw [← bs_take _ _ _ _ (by omega : _ ≤ s.stop i), ← bs_drop, ← e, List.append_assoc, List.drop_left, ← hp, List.take_left]
      · rename_i k
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        have := h.length_le
        exact absurd (show s.start i + p.toByteArray.size ≤ s.stop i by omega) k)
  else .total (t := .utf8) (u := .bool) (fun x => (x : String).contains p)

end StrKern

/-! ## Resultado em texto: a coluna inteira -/

/-- Função `f` de um texto, dada por `fast`, que monta a coluna nova quando pode. -/
@[inline] def Kern1.textCol (f : String → String) (fast : {n : Nat} → TextBuf n → n * 8 < USize.size → Option (TextBuf n))
    (hf : ∀ {n : Nat} (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n), fast s h = some r → r.load i = f (s.load i)) :
    Kern1 (t := .utf8) (u := .utf8) (fun x => some (f x)) where
  run {n} h c :=
    match (StrBuf.text? c.data).bind (fast · h) with
    | some r => { data := .plain r, valid := c.valid }
    | none => (Kern1.total (t := .utf8) (u := .utf8) f).run h c
  ok {n} h c i := by
    split
    · rename_i r e
      obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.mp e
      rw [Column.get_eq_vget, Column.get_eq_vget]
      have : DType.load .utf8 (n := n) (.plain r) i = f (DType.load .utf8 c.data i) :=
        (hf s r h i e).trans (congrArg f (StrBuf.load_text? hs i))
      show (if vget c.valid i then some (DType.load .utf8 (n := n) (.plain r) i) else none) = _
      rw [this]
      cases vget c.valid i <;> rfl
    · exact Kern1.ok _ h c i

namespace StrExpr

/-- Os elementos das posições `[i, i + n)`, com `i = offset` ou, se `offset < 0`,
`i = tamanho + offset`. Posições que não existem são puladas; sem `length`, vai até o fim. -/
def sliceList {α : Type} (offset : Int) (length : Option Nat) (xs : List α) : List α :=
  let i := if offset < 0 then xs.length + offset else offset
  match length with
  | none => xs.drop i.toNat
  | some n => (xs.drop i.toNat).take ((i + n).toNat - i.toNat)

/-- O trecho `sliceList` de um texto, valor a valor. -/
def sliceStr (offset : Int) (length : Option Nat) (x : String) : String :=
  -- só conta os caracteres quando o começo é relativo ao fim
  let i := if offset < 0 then x.length + offset else offset
  match length with
  | none => (x.drop i.toNat).copy
  | some n => ((x.drop i.toNat).take ((i + n).toNat - i.toNat)).copy

theorem sliceStr_eq (offset : Int) (length : Option Nat) (x : String) :
    sliceStr offset length x = String.ofList (sliceList offset length x.toList) := by
  rw [← String.toList_inj, String.toList_ofList]
  unfold sliceStr sliceList
  rw [String.length_toList]
  cases length with
  | none => exact String.toList_copy_drop
  | some n => simp only [String.Slice.toList_copy_take, String.toList_copy_drop]

end StrExpr

namespace StrKern
open Utf8
variable {n : Nat}

/-- Todas as linhas são boas? -/
@[inline] def allOk (s : TextBuf n) : Bool := allFin n s.rowOk 0

theorem allOk_spec {s : TextBuf n} (h : allOk s = true) (i : Fin n) : s.rowOk i = true := allFin_spec _ _ 0 h i (Nat.zero_le _)

/-! ### `slice` -/

/-- O primeiro caractere do trecho, contado do começo do texto (pode ser negativo). -/
@[inline] def from? (s : TextBuf n) (a : Bool) (offset : Int) (i : Fin n) (h : s.stop i ≤ s.data.size) : Int :=
  if offset < 0 then (count s.data a (s.start i) (s.stop i) h (s.stop_lt i) : Nat) + offset else offset

/-- `slice` por coluna: acha o começo e o fim de cada trecho e copia os bytes. -/
def slice? (offset : Int) (length : Option Nat) (s : TextBuf n) (h : n * 8 < USize.size) : Option (TextBuf n) :=
  match s.mode with
  | none => none
  | some a =>
    if k : allOk s = true then
      have ok := fun i => (TextBuf.rowOk_iff (allOk_spec k i)).2.1
      have h4 : n * Word.width UInt32 < USize.size := by show n * 4 < _; omega
      let lo : Buf UInt32 n := Buf.ofFn n (fun i =>
        UInt32.ofNat (skip s.data a (s.start i) (s.stop i) (ok i) (s.stop_lt i) (from? s a offset i (ok i)).toNat)) h4
      let hi : Buf UInt32 n := Buf.ofFn n (fun i => match length with
        | none => UInt32.ofNat (s.stop i)
        | some m =>
          let f := from? s a offset i (ok i)
          UInt32.ofNat (skip s.data a (lo.get i).toNat (s.stop i) (ok i) (s.stop_lt i) ((f + m).toNat - f.toNat))) h4
      TextBuf.slices? s.data (fun i => (lo.get i).toNat) (fun i => (hi.get i).toNat) h 1
    else none

theorem load_slice? (offset : Int) (length : Option Nat) (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n)
    (e : slice? offset length s h = some r) : r.load i = StrExpr.sliceStr offset length (s.load i) := by
  unfold slice? at e
  split at e
  · cases e
  · rename_i a m
    obtain ⟨hc, ha⟩ := TextBuf.mode_spec m
    split at e
    · rename_i k
      have hi := allOk_spec k i
      obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff hi
      have h3 := s.stop_lt i
      have hx := TextBuf.enc_load hc hi
      rw [TextBuf.load_slices? e i, StrExpr.sliceStr_eq]
      apply decode_of_bs
      have hf : from? s a offset i h2 = if offset < 0 then ((s.load i).toList.length : Int) + offset else offset := by
        unfold from?
        rw [count_eq ha h1, ← hx, ← length_eq]
      simp only [Buf.get_ofFn, hf]
      unfold StrExpr.sliceList
      generalize (if offset < 0 then ((s.load i).toList.length : Int) + offset else offset) = f
      obtain ⟨l1, l2, l3⟩ := skip_spec ha (he := h2) (hs := h3) f.toNat h1
      rw [← hx, advL_enc] at l3
      generalize skip s.data a (s.start i) (s.stop i) h2 h3 f.toNat = lo at l1 l2 l3 ⊢
      have u : ∀ q, q ≤ s.stop i → (UInt32.ofNat q).toNat = q := fun q hq => UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hq h3)
      rw [u lo l2]
      cases length with
      | none => simp only; rw [u _ (Nat.le_refl _), l3]
      | some m =>
        simp only
        obtain ⟨r1, r2, r3⟩ := skip_spec ha (he := h2) (hs := h3) ((f + m).toNat - f.toNat) l2
        rw [l3, advL_enc] at r3
        generalize skip s.data a lo (s.stop i) h2 h3 ((f + m).toNat - f.toNat) = hi at r1 r2 r3 ⊢
        rw [u hi r2]
        have := bs_split s.data r1 r2
        have t := enc_append (((s.load i).toList.drop f.toNat).take ((f + m).toNat - f.toNat)) (((s.load i).toList.drop f.toNat).drop ((f + m).toNat - f.toNat))
        rw [List.take_append_drop] at t
        rw [r3, l3] at this
        exact List.append_cancel_right (this.trans t)
    · cases e

def slice (offset : Int) (length : Option Nat) :
    Kern1 (t := .utf8) (u := .utf8) (fun x => some (StrExpr.sliceStr offset length x)) :=
  .textCol _ (slice? offset length) (load_slice? offset length)

/-! ### `toLowercase` e `toUppercase` -/

section Case
variable {g : Char → List Char} {asc : UInt8 → UInt8} {emit : ByteArray → Char → ByteArray}

/-- Todos os bytes trocados por `asc`. -/
@[inline] def mapBytes (asc : UInt8 → UInt8) (d : ByteArray) (h : d.size < 2 ^ 32) : ByteArray :=
  (Buf.ofFn (α := UInt8) d.size (fun i => asc d[i]) (by have := USize.le_size; show d.size * 1 < _; omega)).bytes

theorem mapBytes_eq (asc : UInt8 → UInt8) (d : ByteArray) (h : d.size < 2 ^ 32) : (mapBytes asc d h).data.toList = d.data.toList.map asc := by
  have hs : (mapBytes asc d h).size = d.size := (Buf.size_eq _).trans (Nat.mul_one _)
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    have hi : i < d.size := by simpa using h2
    have := Buf.get_ofFn (α := UInt8) d.size (fun i => asc d[i]) (by have := USize.le_size; show d.size * 1 < _; omega) ⟨i, hi⟩
    have : W8.read (mapBytes asc d h) i = asc d[i] := this
    unfold W8.read at this
    rw [dite_eq_left (by omega)] at this
    rw [List.getElem_map]
    exact this

/-- Troca de caracteres por coluna. Toda em ASCII, as posições não mudam; em UTF-8, cada linha é reescrita. -/
@[inline] def case? (asc : UInt8 → UInt8) (emit : ByteArray → Char → ByteArray) (s : TextBuf n) (hn : n * 8 < USize.size) : Option (TextBuf n) :=
  match s.mode with
  | none => none
  | some true =>
    if h : s.data.size < 2 ^ 32 then
      if allOk s then some { offsets := s.offsets, data := mapBytes asc s.data h } else none
    else none
  | some false =>
    if hk : allOk s = true then
      TextBuf.put? (fun i a =>
        caseGo asc emit s.data (USize.ofNat (s.stop i)) (by
          have big := USize.le_size
          have h2 := (TextBuf.rowOk_iff (allOk_spec hk i)).2.1
          have h3 := s.stop_lt i
          rw [toNat_ofNat_lt (by omega)]; exact h2) (USize.ofNat (s.start i)) a) hn
    else none

theorem load_case? (H : CaseOk g asc emit) (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n) (e : case? asc emit s h = some r) :
    r.load i = String.ofList ((s.load i).toList.flatMap g) := by
  unfold case? at e
  split at e
  · cases e
  · rename_i m
    obtain ⟨hc, ha⟩ := TextBuf.mode_spec m
    split at e
    · split at e
      · rename_i hs k
        cases e
        have hx := TextBuf.enc_load hc (allOk_spec k i)
        refine decode_of_bs (l := (s.load i).toList.flatMap g) ?_
        rw [enc_flatMap_ascii H _ (fun x hx' => ?_), hx]
        · simp only [bs, mapBytes_eq, List.map_take, List.map_drop]; rfl
        · rw [hx] at hx'
          obtain ⟨j, hj, rfl⟩ := mem_bs hx'
          exact ha rfl j hj
      · cases e
    · cases e
  · rename_i m
    have hc := (TextBuf.mode_spec m).1
    split at e
    · rename_i hk
      refine TextBuf.load_put?_enc (fun i => (s.load i).toList.flatMap g) (fun j a => ?_) e i
      have hj := allOk_spec hk j
      obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff hj
      have h3 := s.stop_lt j
      have big := USize.le_size
      rw [toList_caseGo H, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), ← TextBuf.enc_load hc hj, caseL_enc H]
    · cases e

end Case

def lower? (s : TextBuf n) (h : n * 8 < USize.size) : Option (TextBuf n) := case? lowerByte putLower s h

theorem load_lower? (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n) (e : lower? s h = some r) :
    r.load i = (s.load i).map lowerChar := by
  rw [load_case? lower_ok s r h i e, ← String.toList_inj, String.toList_ofList, String.toList_map, List.map_eq_flatMap]

def upper? (s : TextBuf n) (h : n * 8 < USize.size) : Option (TextBuf n) := case? upperByte putUpper s h

/-- `.str.to_uppercase()` por coluna. -/
def toUppercase : Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList ((x : String).toList.flatMap upperChars))) :=
  .textCol (fun x => String.ofList (x.toList.flatMap upperChars)) upper? (fun s r h i e => load_case? upper_ok s r h i e)

def toLowercase : Kern1 (t := .utf8) (u := .utf8) (fun x => some ((x : String).map lowerChar)) :=
  .textCol _ lower? load_lower?

end StrKern
end Tabulean
