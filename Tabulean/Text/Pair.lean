import Tabulean.Text.Levenshtein
import Tabulean.Api.StrKern

/-! # Funções de dois textos, por coluna

`Kern2.pair` calcula uma função de dois textos linha a linha, lendo os bytes nos buffers. Cada lado é uma coluna ou um texto
fixo (`TextSide`). Uma linha só é lida nos bytes quando começa e termina entre caracteres de um buffer válido; nas outras, e nos
buffers de 1 GiB ou mais, a função é chamada com as `String`. -/

namespace Tabulean
open Utf8 Text

/-- Um lado da função: os textos de `n` linhas, de uma coluna ou um texto fixo.

Só tem dados, sem funções: assim o laço lê os `offsets` direto, sem chamada indireta nem alocação por linha. -/
structure TextSide (n : Nat) where
  /-- O lado é o texto fixo `txt`? -/
  lit : Bool
  txt : String
  /-- A coluna; não é lida se o lado é fixo. -/
  col : TextBuf n
  data : ByteArray
  asc : Bool
  len : USize
  small : data.size < 2 ^ 30
  ascii : asc = true → asciiAll data = true
  ofTxt : lit = true → data = txt.toByteArray ∧ len = USize.ofNat txt.toByteArray.size
  ofCol' : lit = false → data = col.data ∧ col.clean = true

namespace TextSide
variable {n : Nat}

@[inline] def start (t : TextSide n) (i : Fin n) : USize := if t.lit then 0 else (t.col.offsets.get ⟨i.val, by omega⟩).toUSize
@[inline] def stop (t : TextSide n) (i : Fin n) : USize := if t.lit then t.len else (t.col.offsets.get ⟨i.val + 1, by omega⟩).toUSize
@[inline] def load (t : TextSide n) (i : Fin n) : String := if t.lit then t.txt else t.col.load i

/-- A linha pode ser lida nos bytes? Num buffer todo ASCII qualquer posição está entre dois caracteres. -/
@[inline] def ok (t : TextSide n) (i : Fin n) : Bool :=
  t.lit || (decide (t.start i ≤ t.stop i) && decide ((t.stop i).toNat ≤ t.data.size) &&
    (t.asc || (edge t.data (t.start i).toNat && edge t.data (t.stop i).toNat)))

theorem edge_ascii {d : ByteArray} (h : asciiAll d = true) (p : Nat) : edge d p = true := by
  unfold edge
  split
  · rename_i hp; exact first_of_lt (asciiAll_spec h p hp)
  · rfl

theorem row (t : TextSide n) (i : Fin n) (h : t.ok i = true) :
    RowAt t.data t.asc (t.start i) (t.stop i) ∧ Span t.data (t.start i) (t.stop i) (t.load i).toList := by
  have hs := t.small
  cases hl : t.lit with
  | true =>
    obtain ⟨hd, he⟩ := t.ofTxt hl
    have hs' : t.txt.toByteArray.size < 2 ^ 30 := hd ▸ hs
    have r := rowAt_string t.txt hs'
    have s := span_string t.txt hs'
    simp only [start, stop, load, hl, ite_true, he]
    rw [← hd] at r s ⊢
    exact ⟨{ r with ascii := t.ascii }, s⟩
  | false =>
    obtain ⟨hd, hc⟩ := t.ofCol' hl
    have e1 : (t.start i).toNat = t.col.start i := by simp [start, hl, TextBuf.start]
    have e2 : (t.stop i).toNat = t.col.stop i := by simp [stop, hl, TextBuf.stop]
    simp only [ok, hl, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, USize.le_iff_toNat_le] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3 : edge t.data (t.start i).toNat = true ∧ edge t.data (t.stop i).toNat = true := by
      rcases h3 with h3 | h3
      · exact ⟨edge_ascii (t.ascii h3) _, edge_ascii (t.ascii h3) _⟩
      · exact h3
    have hr : t.col.rowOk i = true := by
      rw [hd] at h2 h3; rw [e1, e2] at h1 h3; rw [e2] at h2
      simp [TextBuf.rowOk, h1, h2, h3]
    refine ⟨⟨h1, h2, h3.2, hs, t.ascii⟩, ⟨h1, h2, ?_⟩⟩
    simp only [load, hl, Bool.false_eq_true, ite_false]
    rw [e1, e2, hd]; exact TextBuf.enc_load hc hr

/-- O lado de uma coluna. -/
@[inline] def ofCol (s : StrBuf n) : Option (TextSide n) :=
  match s.text? with
  | none => none
  | some s =>
  match e : s.mode with
  | none => none
  | some a =>
    if hs : s.data.size < 2 ^ 30 then
      some { lit := false, txt := "", col := s, data := s.data, asc := a, len := 0, small := hs, ascii := (TextBuf.mode_spec e).2
             ofTxt := fun h => by cases h
             ofCol' := fun _ => ⟨rfl, (TextBuf.mode_spec e).1⟩ }
    else none

theorem load_ofCol {s : StrBuf n} {t : TextSide n} (h : ofCol s = some t) (i : Fin n) : t.load i = s.load i := by
  unfold ofCol at h
  split at h
  · cases h
  · rename_i b hb
    rw [← StrBuf.load_text? hb]
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h

/-- O lado de um texto fixo; `s` é a coluna do outro lado, que só ocupa o lugar. -/
@[inline] def ofLit (s : StrBuf n) (y : String) : Option (TextSide n) :=
  match s.text? with
  | none => none
  | some s =>
  if hs : y.toByteArray.size < 2 ^ 30 then
    some { lit := true, txt := y, col := s, data := y.toByteArray, asc := asciiAll y.toByteArray, len := USize.ofNat y.toByteArray.size, small := hs
           ascii := id, ofTxt := fun _ => ⟨rfl, rfl⟩, ofCol' := fun h => by cases h }
  else none

theorem load_ofLit {s : StrBuf n} {y : String} {t : TextSide n} (h : ofLit s y = some t) (i : Fin n) : t.load i = y := by
  unfold ofLit at h
  split at h
  · cases h
  · split at h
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

/-- Uma função de dois textos para todas as linhas de um bloco. -/
structure ColFn (v : DType) (g : List Char → List Char → v.Val) where
  run : {n : Nat} → n * 8 < USize.size → TextSide n → TextSide n → v.Store n
  ok : ∀ {n : Nat} (h : n * 8 < USize.size) (x y : TextSide n) (i : Fin n), v.load (run h x y) i = g (x.load i).toList (y.load i).toList

/-- Linha a linha, sem rascunho. -/
@[inline] def PairRow.col {v : DType} {g : List Char → List Char → v.Val} (K : PairRow v.Val g) (f : String → String → v.Val)
    (hf : ∀ x y, f x y = g x.toList y.toList) : ColFn v g where
  run {n} h x y := v.build n (fun i => x.each K f y i) h
  ok h x y i := by rw [DType.load_build, v.canon_id, TextSide.each_eq K hf, hf]

/-! ## Um rascunho por bloco -/

/-- Uma função que usa um rascunho: `run` recebe um rascunho limpo e devolve outro limpo, com o resultado num lugar à parte, que
`out` lê. O mesmo buffer serve a todas as linhas do bloco. -/
structure PairScratch (v : DType) (g : List Char → List Char → v.Val) where
  Clean : ByteArray → Prop
  init : {t // Clean t}
  run : (a b : ByteArray) → (asc : Bool) → (p pe q qe : USize) → RowAt a asc p pe → RowAt b asc q qe → {t // Clean t} → {t // Clean t}
  out : {t // Clean t} → UInt64
  dec : UInt64 → v.Val
  enc : v.Val → UInt64
  dec_enc : ∀ x, dec (enc x) = x
  ok : ∀ {a b : ByteArray} {asc : Bool} {p pe q qe : USize} {l r : List Char} (ha : RowAt a asc p pe) (hb : RowAt b asc q qe) (t : {t // Clean t}),
    Span a p pe l → Span b q qe r → dec (out (run a b asc p pe q qe ha hb t)) = g l r

/-- Escreve em `o` o resultado das linhas a partir de `i`, passando o rascunho `s` de uma para a outra. -/
@[specialize] def scratchGo {S : Type} {n : Nat} (nU : USize) (hn : nU.toNat = n) (good : Fin n → Bool) (step : (i : Fin n) → good i = true → S → S)
    (out : S → UInt64) (slow : Fin n → UInt64) (i : USize) (s : S) (o : ByteArray) (ho : o.size = n * 8) (hs : o.size < USize.size) :
    {o : ByteArray // o.size = n * 8} :=
  if h : i < nU then
    have hi : i.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    have hw : i.toNat * 8 + 8 ≤ o.size ∧ o.size < USize.size := ⟨by omega, hs⟩
    if k : good ⟨i.toNat, hi⟩ = true then
      let s := step ⟨i.toNat, hi⟩ k s
      scratchGo nU hn good step out slow (i + 1) s (W64.uwrite o i (out s) hw) (by rw [W64.uwrite_eq, W64.size_write]; exact ho)
        (by rw [W64.uwrite_eq, W64.size_write]; exact hs)
    else
      scratchGo nU hn good step out slow (i + 1) s (W64.uwrite o i (slow ⟨i.toNat, hi⟩) hw) (by rw [W64.uwrite_eq, W64.size_write]; exact ho)
        (by rw [W64.uwrite_eq, W64.size_write]; exact hs)
  else ⟨o, ho⟩
termination_by nU.toNat - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i nU h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- **Se cada linha dá `w i` com qualquer rascunho, a coluna é `w`.** -/
theorem scratchGo_ok {S : Type} {n : Nat} (nU : USize) (hn : nU.toNat = n) (good : Fin n → Bool) (step : (i : Fin n) → good i = true → S → S)
    (out : S → UInt64) (slow : Fin n → UInt64) (P : Fin n → UInt64 → Prop) (h1 : ∀ i h s, P i (out (step i h s))) (h2 : ∀ i, good i = false → P i (slow i))
    (i : USize) (s : S) (o : ByteArray) (ho : o.size = n * 8) (hs : o.size < USize.size)
    (h : ∀ j : Fin n, j.val < i.toNat → P j (W64.read o j.val)) :
    ∀ j : Fin n, P j (W64.read (scratchGo nU hn good step out slow i s o ho hs).1 j.val) := by
  have put : ∀ (o : ByteArray) (_ : o.size = n * 8) (hs : o.size < USize.size) (i : USize) (hi : i.toNat < n) (x : UInt64) (hw),
      (∀ j : Fin n, j.val < i.toNat → P j (W64.read o j.val)) → P ⟨i.toNat, hi⟩ x → ∀ j : Fin n, j.val < i.toNat + 1 → P j (W64.read (W64.uwrite o i x hw) j.val) := by
    intro o ho hs i hi x hw h hx j hj
    rw [W64.uwrite_eq]
    by_cases e : i.toNat = j.val
    · have : j = ⟨i.toNat, hi⟩ := Fin.ext e.symm
      subst this
      rw [W64.read_write_self _ _ _ (by omega) hs]; exact hx
    · rw [W64.read_write_ne _ _ _ _ e]; exact h j (by omega)
  induction i, s, o, ho, hs using scratchGo.induct (nU := nU) (hn := hn) (good := good) (step := step) (out := out) (slow := slow) with
  | case1 i s o ho hs hl hi hw k s' ih =>
    unfold scratchGo
    rw [dite_eq_left hl, dite_eq_left k]
    refine ih ?_
    rw [usize_toNat_succ i nU hl]
    exact put o ho hs i hi _ hw h (h1 _ _ _)
  | case2 i s o ho hs hl hi hw k ih =>
    unfold scratchGo
    rw [dite_eq_left hl, dite_eq_right k]
    refine ih ?_
    rw [usize_toNat_succ i nU hl]
    exact put o ho hs i hi _ hw h (h2 _ (by simpa using k))
  | case3 i s o ho hs hl =>
    unfold scratchGo
    rw [dite_eq_right hl]
    intro j
    exact h j (by have := j.isLt; have := mt USize.lt_iff_toNat_lt.mpr hl; omega)

/-- As linhas de um bloco, com um rascunho só. `f` serve às linhas que não podem ser lidas nos bytes. -/
@[inline] def PairScratch.col {v : DType} {g : List Char → List Char → v.Val} (K : PairScratch v g) (f : String → String → v.Val)
    (hf : ∀ x y, f x y = g x.toList y.toList) : ColFn v g where
  run {n} h x y :=
    have hn : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
    let r := scratchGo (USize.ofNat n) hn (fun i => x.ok i && y.ok i)
      (fun i k t =>
        have k := Bool.and_eq_true_iff.mp k
        have ra := (x.row i k.1).1
        have rb := (y.row i k.2).1
        K.run x.data y.data (x.asc && y.asc) (x.start i) (x.stop i) (y.start i) (y.stop i)
          { ra with ascii := fun k => ra.ascii (Bool.and_eq_true_iff.mp k).1 } { rb with ascii := fun k => rb.ascii (Bool.and_eq_true_iff.mp k).2 } t)
      K.out (fun i => K.enc (f (x.load i) (y.load i))) 0 K.init (ByteArray.replicate (n * 8) 0) (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; exact h)
    v.build n (fun i => K.dec (W64.read r.1 i.val)) h
  ok {n} h x y i := by
    rw [DType.load_build, v.canon_id]
    refine scratchGo_ok _ _ _ _ _ _ (fun i w => K.dec w = g (x.load i).toList (y.load i).toList) ?_ ?_ _ _ _ _ _ (fun j hj => by simp at hj) i
    · intro i k t
      have k := Bool.and_eq_true_iff.mp k
      exact K.ok _ _ t (x.row i k.1).2 (y.row i k.2).2
    · intro i _
      rw [K.dec_enc, hf]

/-! ## Da coluna para a expressão -/

/-- Os dois lados, quando dá para ler os bytes, com a validade de cada um. -/
structure Sides (n : Nat) where
  x : TextSide n
  y : TextSide n
  va : Option (Bitmap n)
  vb : Option (Bitmap n)

def Sides.of {n : Nat} (a b : Opd .utf8 n) : Option (Sides n) :=
  match a, b with
  | .win a qa ha, .win b qb hb =>
    let a := Opd.winCol a qa ha
    let b := Opd.winCol b qb hb
    match TextSide.ofCol a.data, TextSide.ofCol b.data with
    | some x, some y => some ⟨x, y, a.valid, b.valid⟩
    | _, _ => none
  | .win a qa ha, .lit (some y) =>
    let a := Opd.winCol a qa ha
    match TextSide.ofCol a.data, TextSide.ofLit a.data y with
    | some x, some y => some ⟨x, y, a.valid, none⟩
    | _, _ => none
  | .lit (some x), .win b qb hb =>
    let b := Opd.winCol b qb hb
    match TextSide.ofLit b.data x, TextSide.ofCol b.data with
    | some x, some y => some ⟨x, y, none, b.valid⟩
    | _, _ => none
  | _, _ => none

theorem Sides.of_spec {n : Nat} {a b : Opd .utf8 n} {s : Sides n} (h : Sides.of a b = some s) (i : Fin n) :
    a.get i = (if vget s.va i then some (s.x.load i) else none) ∧ b.get i = (if vget s.vb i then some (s.y.load i) else none) := by
  have col : ∀ (c : Column .utf8 n), c.get i = if vget c.valid i then some (StrBuf.load c.data i) else none := fun c => Column.get_eq_vget c i
  unfold Sides.of at h
  split at h
  · rename_i _ a qa ha _ b qb hb
    simp only at h
    split at h
    · rename_i x y ex ey
      cases h
      rw [← Opd.get_winCol a, ← Opd.get_winCol b, col, col, TextSide.load_ofCol ex, TextSide.load_ofCol ey]; exact ⟨rfl, rfl⟩
    · cases h
  · rename_i _ a qa ha y
    simp only at h
    split at h
    · rename_i x y ex ey
      cases h
      rw [← Opd.get_winCol a, col, TextSide.load_ofCol ex, TextSide.load_ofLit ey]; exact ⟨rfl, rfl⟩
    · cases h
  · rename_i x _ b qb hb
    simp only at h
    split at h
    · rename_i x y ex ey
      cases h
      rw [← Opd.get_winCol b, col, TextSide.load_ofLit ex, TextSide.load_ofCol ey]; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- **Função de dois textos por coluna.** `f` é a mesma função sobre `String`. -/
def Kern2.pair {v : DType} {g : List Char → List Char → v.Val} (K : ColFn v g) (f : String → String → v.Val)
    (hf : ∀ x y, f x y = g x.toList y.toList) : Kern2 (t := .utf8) (u := .utf8) (v := v) (fun x y => some (f x y)) where
  run {n} h a b :=
    match Sides.of a b with
    | some s => { data := K.run h s.x s.y, valid := andValid h s.va s.vb }
    | none => (Kern2.total (t := .utf8) (u := .utf8) (v := v) f).run h a b
  ok {n} h a b i := by
    split
    · rename_i s e
      obtain ⟨e1, e2⟩ := Sides.of_spec e i
      rw [Column.get_eq_vget, e1, e2]
      simp only [vget_andValid, K.ok, ← hf]
      cases vget s.va i <;> cases vget s.vb i <;> rfl
    · exact (Kern2.total (t := .utf8) (u := .utf8) (v := v) f).ok h a b i

theorem vget_some {n : Nat} (b : Bitmap n) (i : Fin n) : vget (some b) i = b.get i := rfl

/-- **Função de dois textos por coluna, nula onde `test` falha.** -/
def Kern2.pairOpt {v : DType} {test : List Char → List Char → Bool} {g : List Char → List Char → v.Val} (T : ColFn .bool test) (K : ColFn v g)
    (F : String → String → Option v.Val) (hF : ∀ x y, F x y = if test x.toList y.toList = true then some (g x.toList y.toList) else none) :
    Kern2 (t := .utf8) (u := .utf8) (v := v) F where
  run {n} h a b :=
    match Sides.of a b with
    | some s =>
      let t : Bitmap n := T.run h s.x s.y
      { data := K.run h s.x s.y, valid := andValid h (some t) (andValid h s.va s.vb) }
    | none => (Kern2.slow (t := .utf8) (u := .utf8) (v := v) F).run h a b
  ok {n} h a b i := by
    dsimp only
    split
    · rename_i s e
      obtain ⟨e1, e2⟩ := Sides.of_spec e i
      have ht : Bitmap.get (T.run h s.x s.y) i = test (s.x.load i).toList (s.y.load i).toList := T.ok h s.x s.y i
      rw [Column.get_eq_vget, e1, e2]
      simp only [vget_andValid, K.ok, vget_some, ht]
      cases vget s.va i <;> cases vget s.vb i <;> simp [hF]
    · exact (Kern2.slow (t := .utf8) (u := .utf8) (v := v) F).ok h a b i

namespace Text

/-- A distância, com a tabela dos caracteres como rascunho. -/
@[inline] def levRow : PairScratch .int64 (fun l r => Int64.ofNat (lev l r)) where
  Clean := Clean
  init := ⟨tab0, tab0_clean⟩
  run := distU
  out := Tab.res
  dec := UInt64.toInt64
  enc := Int64.toUInt64
  dec_enc x := by simp
  ok ha hb t hl hr := by
    rw [← distU_ok ha hb hl hr t]
    exact (UInt64.toInt64_ofNat' ..).symm ▸ by rw [UInt64.ofNat_toNat]

@[inline] def closeRow (k : Nat) : PairRow Bool (fun l r => decide (lev l r ≤ k)) where
  run a b asc p pe q qe ha hb := closeU k a b asc p pe q qe ha hb
  ok ha hb hl hr := closeU_ok ha hb hl hr

@[inline] def atMostRow (k : Nat) : PairScratch .bool (fun l r => decide (lev l r ≤ k)) where
  Clean := Clean
  init := ⟨tab0, tab0_clean⟩
  run := atMostU k
  out := Tab.res
  dec := (· != 0)
  enc b := if b then 1 else 0
  dec_enc b := by cases b <;> rfl
  ok ha hb t hl hr := atMostU_ok ha hb hl hr t

/-- `levenshtein` por coluna. -/
def levenshteinK : Kern2 (t := .utf8) (u := .utf8) (v := .int64) (fun x y => some (Int64.ofNat (levenshtein x y))) :=
  have h := fun x y => congrArg Int64.ofNat (levenshtein_spec x y)
  .pair (v := .int64) (levRow.col _ h) _ h

/-- `levenshteinAtMost` por coluna. -/
def levenshteinAtMostK (k : Nat) : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some (levenshteinAtMost k x y)) :=
  .pair (v := .bool) (if k ≤ 3 then (closeRow k).col (v := .bool) _ (levenshteinAtMost_spec k) else (atMostRow k).col _ (levenshteinAtMost_spec k)) _
    (levenshteinAtMost_spec k)

end Text
end Tabulean
