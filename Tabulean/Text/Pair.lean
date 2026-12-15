import Tabulean.Text.Levenshtein
import Tabulean.Api.StrKern

/-! # Funções de dois textos, por coluna

`Kern2.pair` calcula uma função de dois textos linha a linha, lendo os bytes nos buffers. Cada lado é uma coluna ou um texto
fixo (`TextSide`). Uma linha só é lida nos bytes quando começa e termina entre caracteres de um buffer válido; nas outras, e nos
buffers de 1 GiB ou mais, a função é chamada com as `String`. -/

namespace Tabulean
open Utf8 Text

/-- Um lado da função: os textos de `n` linhas, dentro de um buffer. -/
structure TextSide (n : Nat) where
  data : ByteArray
  asc : Bool
  start : Fin n → USize
  stop : Fin n → USize
  ok : Fin n → Bool
  load : Fin n → String
  row : ∀ i, ok i = true → RowAt data asc (start i) (stop i) ∧ Span data (start i) (stop i) (load i).toList

namespace TextSide
variable {n : Nat}

/-- O lado de uma coluna. -/
@[inline] def ofCol (s : StrBuf n) : Option (TextSide n) :=
  match e : s.mode with
  | none => none
  | some a =>
    if hs : s.data.size < 2 ^ 30 then
      some { data := s.data, asc := a, start := fun i => USize.ofNat (s.start i), stop := fun i => USize.ofNat (s.stop i), ok := s.rowOk, load := s.load
             row := fun i h => by
              obtain ⟨hc, ha⟩ := StrBuf.mode_spec e
              obtain ⟨h1, h2, h3, h4⟩ := StrBuf.rowOk_iff h
              have e1 : (USize.ofNat (s.start i)).toNat = s.start i := toNat_ofNat_lt (small _ (by omega))
              have e2 : (USize.ofNat (s.stop i)).toNat = s.stop i := toNat_ofNat_lt (small _ (by omega))
              exact ⟨⟨by omega, by omega, by rw [e2]; exact h4, hs, ha⟩, ⟨by omega, by omega, by rw [e1, e2]; exact StrBuf.enc_load hc h⟩⟩ }
    else none

theorem load_ofCol {s : StrBuf n} {t : TextSide n} (h : ofCol s = some t) (i : Fin n) : t.load i = s.load i := by
  unfold ofCol at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

/-- O lado de um texto fixo. -/
@[inline] def ofLit (n : Nat) (y : String) : Option (TextSide n) :=
  let d := y.toByteArray
  if hs : d.size < 2 ^ 30 then
    let e := USize.ofNat d.size
    let a := asciiAll d
    some { data := d, asc := a, start := fun _ => 0, stop := fun _ => e, ok := fun _ => true, load := fun _ => y
           row := fun _ _ => ⟨{ rowAt_string y hs with ascii := id }, span_string y hs⟩ }
  else none

theorem load_ofLit {y : String} {t : TextSide n} (h : ofLit n y = some t) (i : Fin n) : t.load i = y := by
  unfold ofLit at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

end TextSide

/-- O que uma função de dois textos lê de uma linha: `g` calculada nos bytes de `a[p, pe)` e `b[q, qe)`. -/
structure PairRow (β : Type) (g : List Char → List Char → β) where
  run : (a b : ByteArray) → (asc : Bool) → (p pe q qe : USize) → RowAt a asc p pe → RowAt b asc q qe → β
  ok : ∀ {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe),
    Span a p pe l → Span b q qe r → run a b asc p pe q qe ha hb = g l r

/-- A função em cada linha: pelos bytes, ou por `f` nas linhas ruins. -/
@[inline] def TextSide.each {β : Type} {n : Nat} {g : List Char → List Char → β} (K : PairRow β g) (f : String → String → β) (a b : TextSide n) (i : Fin n) : β :=
  if h : a.ok i = true ∧ b.ok i = true then
    have ra := (a.row i h.1).1
    have rb := (b.row i h.2).1
    K.run a.data b.data (a.asc && b.asc) (a.start i) (a.stop i) (b.start i) (b.stop i)
      { ra with ascii := fun k => ra.ascii (Bool.and_eq_true_iff.mp k).1 } { rb with ascii := fun k => rb.ascii (Bool.and_eq_true_iff.mp k).2 }
  else f (a.load i) (b.load i)

theorem TextSide.each_eq {β : Type} {n : Nat} {g : List Char → List Char → β} (K : PairRow β g) {f : String → String → β} (hf : ∀ x y, f x y = g x.toList y.toList)
    (a b : TextSide n) (i : Fin n) : a.each K f b i = f (a.load i) (b.load i) := by
  unfold each
  split
  · rename_i h; rw [hf]; exact K.ok _ _ (a.row i h.1).2 (b.row i h.2).2
  · rfl

/-- **Função de dois textos por coluna.** `f` é a mesma função sobre `String`. -/
@[inline] def Kern2.pair {v : DType} {g : List Char → List Char → v.Val} (K : PairRow v.Val g) (f : String → String → v.Val)
    (hf : ∀ x y, f x y = g x.toList y.toList) : Kern2 (t := .utf8) (u := .utf8) (v := v) (fun x y => some (f x y)) where
  run {n} h a b :=
    let slow (_ : Unit) := (Kern2.total (t := .utf8) (u := .utf8) (v := v) f).run h a b
    let go (va vb : Option (Bitmap n)) (x y : Option (TextSide n)) : Column v n := match x, y with
      | some x, some y => { data := v.build n (fun i => x.each K f y i) h, valid := andValid h va vb }
      | _, _ => slow ()
    match a, b with
    | .win a qa ha, .win b qb hb =>
      let a := Opd.winCol a qa ha
      let b := Opd.winCol b qb hb
      go a.valid b.valid (TextSide.ofCol a.data) (TextSide.ofCol b.data)
    | .win a qa ha, .lit (some y) =>
      let a := Opd.winCol a qa ha
      go a.valid none (TextSide.ofCol a.data) (TextSide.ofLit n y)
    | .lit (some x), .win b qb hb =>
      let b := Opd.winCol b qb hb
      go none b.valid (TextSide.ofLit n x) (TextSide.ofCol b.data)
    | _, _ => slow ()
  ok {n} h a b i := by
    have slow := (Kern2.total (t := .utf8) (u := .utf8) (v := v) f).ok h a b i
    have key : ∀ (x y : TextSide n) (va vb : Option (Bitmap n)),
        (⟨v.build n (fun i => x.each K f y i) h, andValid h va vb⟩ : Column v n).get i =
          if vget va i && vget vb i then some (f (x.load i) (y.load i)) else none := by
      intro x y va vb
      rw [Column.get_eq_vget]
      simp only [vget_andValid, DType.load_build, v.canon_id, TextSide.each_eq K hf]
    have col : ∀ (c : Column .utf8 n), c.get i = if vget c.valid i then some (StrBuf.load c.data i) else none := fun c => Column.get_eq_vget c i
    dsimp only
    split
    · rename_i _ a qa ha _ b qb hb
      split
      · rename_i x y ex ey
        rw [key, ← Opd.get_winCol a, ← Opd.get_winCol b, col, col, TextSide.load_ofCol ex, TextSide.load_ofCol ey]
        cases vget (Opd.winCol a qa ha).valid i <;> cases vget (Opd.winCol b qb hb).valid i <;> rfl
      · exact slow
    · rename_i _ a qa ha y
      split
      · rename_i x y ex ey
        rw [key, ← Opd.get_winCol a, col, TextSide.load_ofCol ex, TextSide.load_ofLit ey]
        cases vget (Opd.winCol a qa ha).valid i <;> rfl
      · exact slow
    · rename_i x _ b qb hb
      split
      · rename_i x y ex ey
        rw [key, ← Opd.get_winCol b, col, TextSide.load_ofLit ex, TextSide.load_ofCol ey]
        cases vget (Opd.winCol b qb hb).valid i <;> rfl
      · exact slow
    · exact slow

namespace Text

@[inline] def levRow : PairRow Int64 (fun l r => Int64.ofNat (lev l r)) where
  run a b asc p pe q qe ha hb := (distU a b asc p pe q qe ha hb).toInt64
  ok ha hb hl hr := by
    rw [← distU_ok ha hb hl hr]
    exact (UInt64.toInt64_ofNat' ..).symm ▸ by rw [UInt64.ofNat_toNat]

@[inline] def atMostRow (k : Nat) : PairRow Bool (fun l r => decide (lev l r ≤ k)) where
  run a b asc p pe q qe ha hb := atMostU k a b asc p pe q qe ha hb
  ok ha hb hl hr := atMostU_ok ha hb hl hr

/-- `levenshtein` por coluna. -/
def levenshteinK : Kern2 (t := .utf8) (u := .utf8) (v := .int64) (fun x y => some (Int64.ofNat (levenshtein x y))) :=
  .pair (v := .int64) levRow (fun x y => Int64.ofNat (levenshtein x y)) (fun x y => congrArg Int64.ofNat (levenshtein_spec x y))

/-- `levenshteinAtMost` por coluna. -/
def levenshteinAtMostK (k : Nat) : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some (levenshteinAtMost k x y)) :=
  .pair (v := .bool) (atMostRow k) (levenshteinAtMost k) (fun x y => levenshteinAtMost_spec k x y)

end Text
end Tabulean
