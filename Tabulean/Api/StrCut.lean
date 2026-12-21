import Tabulean.Api.Str

/-! # `.str` que recorta as pontas: `strip_chars`, `strip_prefix`, `strip_suffix`, `head`, `tail`

Cada função é dada sobre a lista de caracteres (`stripList`, `headList`, …) e executada por um `Cut`,
que acha o começo e o fim do trecho nos bytes da linha. Os bytes do trecho são copiados por
`TextBuf.slices?`, como em `slice`. -/

namespace Tabulean

namespace Utf8

/-! ## Primeiro e último byte de um caractere -/

theorem char_of_lt {c : Char} {z : UInt8} {t : List UInt8} (h : String.utf8EncodeChar c = z :: t) (hz : z < 0x80) :
    c = Char.ofNat z.toNat ∧ t = [] := by
  have key : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] := by decide +kernel
  have hz : z.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hz
  have k := key ⟨z.toNat, hz⟩
  simp only [UInt8.ofNat_toNat] at k
  have p := enc_prefix (l := [Char.ofNat z.toNat]) (m := [c])
  rw [enc_cons, enc_cons, h, k] at p
  obtain ⟨_, e⟩ := p.mp ⟨t, by simp⟩
  have e := (List.cons.inj e).1
  refine ⟨e.symm, ?_⟩
  rw [← e, k] at h
  exact (List.cons.inj h).2.symm

theorem char_of_last_lt {c : Char} {z : UInt8} {t : List UInt8} (h : String.utf8EncodeChar c = t ++ [z]) (hz : z < 0x80) : t = [] := by
  obtain ⟨y, u, e, _, hu⟩ := char_bytes c
  cases t with
  | nil => rfl
  | cons a t =>
    rw [h] at e
    have := hu z ((List.cons.inj e).2 ▸ (by simp))
    rw [first_of_lt hz] at this; cases this

/-- Algum caractere de `cs` começa com o byte `b`? -/
def firstOf (cs : List Char) (b : UInt8) : Bool := cs.any fun c => (String.utf8EncodeChar c).head? == some b
/-- Algum caractere de `cs` termina com o byte `b`? -/
def lastOf (cs : List Char) (b : UInt8) : Bool := cs.any fun c => (String.utf8EncodeChar c).getLast? == some b

theorem firstOf_lt {cs : List Char} {c : Char} {z : UInt8} {t : List UInt8} (h : String.utf8EncodeChar c = z :: t) :
    (c ∈ cs → firstOf cs z = true) ∧ (z < 0x80 → firstOf cs z = true → c ∈ cs) := by
  constructor
  · intro hc; exact List.any_eq_true.mpr ⟨c, hc, by simp [h]⟩
  · intro hz ho
    obtain ⟨d, hd, e⟩ := List.any_eq_true.mp ho
    obtain ⟨y, u, e2, _, _⟩ := char_bytes d
    rw [e2] at e
    have e : y = z := by simpa using e
    subst e
    rw [(char_of_lt h hz).1, ← (char_of_lt e2 hz).1]; exact hd

theorem lastOf_lt {cs : List Char} {c : Char} {z : UInt8} {t : List UInt8} (h : String.utf8EncodeChar c = t ++ [z]) :
    (c ∈ cs → lastOf cs z = true) ∧ (z < 0x80 → lastOf cs z = true → c ∈ cs) := by
  constructor
  · intro hc; exact List.any_eq_true.mpr ⟨c, hc, by simp [h]⟩
  · intro hz ho
    obtain ⟨d, hd, e⟩ := List.any_eq_true.mp ho
    have e : (String.utf8EncodeChar d).getLast? = some z := by simpa using e
    obtain ⟨u, e2⟩ := List.getLast?_eq_some_iff.mp e
    have h1 := char_of_last_lt h hz
    have h2 := char_of_last_lt e2 hz
    subst h1; subst h2
    rw [(char_of_lt h hz).1, ← (char_of_lt e2 hz).1]; exact hd

/-! ## Tabela de 256 respostas -/

/-- As respostas de `f` para cada byte. -/
def table (f : UInt8 → Bool) : Buf UInt8 256 :=
  Buf.ofFn 256 (fun i => if f (UInt8.ofNat i.val) then 1 else 0) (by have := USize.le_size; show 256 * 1 < _; omega)

@[inline] def Table.at (t : Buf UInt8 256) (b : UInt8) : Bool := t.get ⟨b.toNat, b.toNat_lt⟩ != 0

theorem at_table (f : UInt8 → Bool) (b : UInt8) : Table.at (table f) b = f b := by
  unfold Table.at table
  rw [Buf.get_ofFn]
  simp only [UInt8.ofNat_toNat]
  cases f b <;> rfl

/-! ## Pular caracteres de um conjunto nas pontas -/

/-- Tamanho em bytes. -/
def lenL (l : List Char) : Nat := (enc l).length

/-- Começo do texto `[p, e)` sem os caracteres de `cs`. Um byte fora da tabela `t` encerra; um byte ASCII da
tabela é um caractere de `cs`; nos outros, decide pelo texto. -/
def front (cs : List Char) (t : Buf UInt8 256) (d : ByteArray) (p e : Nat) (he : e ≤ d.size) : Nat :=
  if h : p < e then
    let b := d[p]
    if Table.at t b then
      if b < 0x80 then front cs t d (p + 1) e he
      else p + lenL ((decode d p e).toList.takeWhile cs.contains)
    else p
  else p
termination_by e - p

/-- Fim do texto `[p, e)` sem os caracteres de `cs`. -/
def back (cs : List Char) (t : Buf UInt8 256) (d : ByteArray) (p e : Nat) (he : e ≤ d.size) : Nat :=
  if h : p < e then
    let b := d[e - 1]
    if Table.at t b then
      if b < 0x80 then back cs t d p (e - 1) (by omega)
      else e - lenL ((decode d p e).toList.reverse.takeWhile cs.contains).reverse
    else e
  else e
termination_by e - p

theorem front_eq {cs : List Char} {d : ByteArray} {p e : Nat} {he : e ≤ d.size} (l : List Char) (h : enc l = bs d p e) :
    front cs (table (firstOf cs)) d p e he = p + lenL (l.takeWhile cs.contains) := by
  induction l generalizing p with
  | nil =>
    have := congrArg List.length h
    rw [length_bs he] at this
    unfold front
    rw [dite_eq_right (by simp [enc] at this; omega)]; rfl
  | cons c l ih =>
    obtain ⟨z, t, hc, _, _⟩ := char_bytes c
    have h' := h
    rw [enc_cons, hc] at h
    have hp : p < e := by
      have := congrArg List.length h
      rw [length_bs he] at this; simp at this; omega
    rw [bs_cons hp he] at h
    obtain ⟨hz, ht⟩ := List.cons.inj h
    have F := firstOf_lt (cs := cs) hc
    unfold front
    rw [dite_eq_left hp]
    simp only [at_table, ← hz]
    split
    · rename_i k
      split
      · rename_i k2
        have m := F.2 k2 k
        have t0 := (char_of_lt hc k2).2
        subst t0
        rw [ih (by simpa using ht), List.takeWhile_cons, ite_eq_left (by simpa using m)]
        simp only [lenL, enc_cons, hc, List.length_append, List.length_singleton]; omega
      · rw [decode_of_bs h'.symm, String.toList_ofList]
    · rename_i k
      rw [List.takeWhile_cons, ite_eq_right (by simpa using mt F.1 k)]; rfl

theorem back_eq {cs : List Char} {d : ByteArray} {p e : Nat} {he : e ≤ d.size} (l : List Char) (h : enc l.reverse = bs d p e) :
    back cs (table (lastOf cs)) d p e he = e - lenL (l.takeWhile cs.contains).reverse := by
  induction l generalizing e with
  | nil =>
    have := congrArg List.length h
    rw [length_bs he] at this
    unfold back
    rw [dite_eq_right (by simp [enc] at this; omega)]; rfl
  | cons c l ih =>
    have h' := h
    have en : enc [c] = String.utf8EncodeChar c := by simp [enc]
    obtain ⟨z, t, hc⟩ : ∃ z t, String.utf8EncodeChar c = t ++ [z] := by
      obtain ⟨y, u, e, _, _⟩ := char_bytes c
      exact ⟨(y :: u).getLast (by simp), (y :: u).dropLast, by rw [e, List.dropLast_concat_getLast]⟩
    rw [List.reverse_cons, enc_append, en, hc, ← List.append_assoc] at h
    have hl := congrArg List.length h
    rw [length_bs he, List.length_append, List.length_singleton] at hl
    have hp : p < e := by omega
    rw [← bs_split d (show p ≤ e - 1 by omega) (show e - 1 ≤ e by omega), bs_cons (show e - 1 < e by omega) he,
      bs_nil (show e ≤ e - 1 + 1 by omega)] at h
    obtain ⟨ht, hz⟩ := List.append_inj' h rfl
    have hz := (List.cons.inj hz).1
    have F := lastOf_lt (cs := cs) hc
    unfold back
    rw [dite_eq_left hp]
    simp only [at_table, ← hz]
    split
    · rename_i k
      split
      · rename_i k2
        have m := F.2 k2 k
        have t0 := char_of_last_lt hc k2
        subst t0
        rw [ih (by simpa using ht), List.takeWhile_cons, ite_eq_left (by simpa using m)]
        simp only [lenL, List.reverse_cons, enc_append, en, hc, List.length_append, List.nil_append, List.length_singleton]; omega
      · rw [decode_of_bs h'.symm, String.toList_ofList, List.reverse_reverse]
    · rename_i k
      rw [List.takeWhile_cons, ite_eq_right (by simpa using mt F.1 k)]; rfl

/-! ## Começa com, termina com -/

/-- Os bytes `[p, e)` começam com `pb`? -/
@[inline] def startsAt (d pb : ByteArray) (p e : Nat) (he : e ≤ d.size) (hs : e < 2 ^ 32) : Bool :=
  if k : p + pb.size ≤ e then eqAt d pb p (by omega) (by omega) else false

/-- Os bytes `[p, e)` terminam com `pb`? -/
@[inline] def endsAt (d pb : ByteArray) (p e : Nat) (he : e ≤ d.size) (hs : e < 2 ^ 32) : Bool :=
  if k : p + pb.size ≤ e then eqAt d pb (e - pb.size) (by omega) (by omega) else false

theorem startsAt_iff {d pb : ByteArray} {p e : Nat} {he hs} : startsAt d pb p e he hs = true ↔
    p + pb.size ≤ e ∧ bs d p (p + pb.size) = pb.data.toList := by
  unfold startsAt
  split
  · rename_i k; rw [eqAt_iff]; exact ⟨fun h => ⟨k, h⟩, fun h => h.2⟩
  · rename_i k; exact ⟨fun h => (by cases h), fun h => absurd h.1 k⟩

theorem endsAt_iff {d pb : ByteArray} {p e : Nat} {he hs} : endsAt d pb p e he hs = true ↔
    p + pb.size ≤ e ∧ bs d (e - pb.size) e = pb.data.toList := by
  unfold endsAt
  split
  · rename_i k; rw [eqAt_iff, show e - pb.size + pb.size = e by omega]; exact ⟨fun h => ⟨k, h⟩, fun h => h.2⟩
  · rename_i k; exact ⟨fun h => (by cases h), fun h => absurd h.1 k⟩

/-- Se o resto `[q, e)` são os caracteres `m`, o começo `[p, q)` são os outros. -/
theorem bs_left {d : ByteArray} {p q e : Nat} (h1 : p ≤ q) (h2 : q ≤ e) {k m : List Char} (h : bs d p e = enc (k ++ m)) (hm : bs d q e = enc m) :
    bs d p q = enc k := by
  rw [← bs_split d h1 h2, hm, enc_append] at h
  exact List.append_cancel_right h

theorem bs_right {d : ByteArray} {p e : Nat} {k m : List Char} (h : bs d p e = enc (k ++ m)) : bs d (p + lenL k) e = enc m := by
  rw [← bs_drop, h, enc_append]; exact List.drop_left

end Utf8

/-! ## O recorte de uma coluna -/

open Utf8 in
/-- Como achar, nos bytes `[p, e)` de um texto, o trecho com os caracteres `f`: começa em `lo` e acaba em `hi`,
que pode usar o começo `q` já achado. `a` diz se o buffer é todo ASCII. -/
structure Cut (f : List Char → List Char) where
  lo : (d : ByteArray) → (a : Bool) → (p e : Nat) → e ≤ d.size → e < 2 ^ 32 → Nat
  hi : (d : ByteArray) → (a : Bool) → (p e : Nat) → e ≤ d.size → e < 2 ^ 32 → (q : Nat) → Nat
  ok : ∀ (d : ByteArray) (a : Bool) (p e : Nat) (he : e ≤ d.size) (hs : e < 2 ^ 32) (l : List Char), p ≤ e → (a = true → asciiAll d = true) →
    bs d p e = enc l → let q := lo d a p e he hs; q ≤ e ∧ hi d a p e he hs q ≤ e ∧ bs d q (hi d a p e he hs q) = enc (f l)

namespace Cut
open Utf8 StrKern
variable {f : List Char → List Char} {n : Nat}

@[inline] def col? (C : Cut f) (s : TextBuf n) (h : n * 8 < USize.size) : Option (TextBuf n) :=
  match s.mode with
  | none => none
  | some a =>
    if k : allOk s = true then
      have ok := fun i => (TextBuf.rowOk_iff (allOk_spec k i)).2.1
      have h4 : n * Word.width UInt32 < USize.size := by show n * 4 < _; omega
      let lo : Buf UInt32 n := Buf.ofFn n (fun i => UInt32.ofNat (C.lo s.data a (s.start i) (s.stop i) (ok i) (s.stop_lt i))) h4
      let hi : Buf UInt32 n := Buf.ofFn n (fun i =>
        UInt32.ofNat (C.hi s.data a (s.start i) (s.stop i) (ok i) (s.stop_lt i) (lo.get i).toNat)) h4
      TextBuf.slices? s.data (fun i => (lo.get i).toNat) (fun i => (hi.get i).toNat) h 1
    else none

theorem load_col? (C : Cut f) (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n) (e : C.col? s h = some r) :
    r.load i = String.ofList (f (s.load i).toList) := by
  unfold col? at e
  split at e
  · cases e
  · rename_i a m
    obtain ⟨hc, ha⟩ := TextBuf.mode_spec m
    split at e
    · rename_i k
      have hi := allOk_spec k i
      obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff hi
      have h3 := s.stop_lt i
      obtain ⟨q1, q2, q3⟩ := C.ok s.data a (s.start i) (s.stop i) h2 h3 _ h1 ha (TextBuf.enc_load hc hi).symm
      rw [TextBuf.load_slices? e i]
      apply decode_of_bs
      have u : ∀ q, q ≤ s.stop i → (UInt32.ofNat q).toNat = q := fun q hq => UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hq h3)
      simp only [Buf.get_ofFn, u _ q1, u _ q2]
      exact q3
    · cases e

/-- O recorte como versão por coluna. -/
@[inline] def kern (C : Cut f) : Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList (f (x : String).toList))) :=
  .textCol (fun x => String.ofList (f x.toList)) C.col? C.load_col?

end Cut

/-! ## As funções, na lista de caracteres -/

namespace StrExpr

/-- Tira do começo e do fim os caracteres de `cs`. -/
def stripList (cs : List Char) (ini fim : Bool) (l : List Char) : List Char :=
  let l := if ini then l.dropWhile cs.contains else l
  if fim then (l.reverse.dropWhile cs.contains).reverse else l

/-- Tira `p` do começo, uma vez, se estiver lá. -/
def stripPrefixList (p l : List Char) : List Char := if p <+: l then l.drop p.length else l
/-- Tira `p` do fim, uma vez, se estiver lá. -/
def stripSuffixList (p l : List Char) : List Char := if p <:+ l then l.take (l.length - p.length) else l
/-- Os `n` primeiros; com `n < 0`, todos menos os `-n` últimos. -/
def headList {α : Type} (n : Int) (l : List α) : List α := l.take (if n < 0 then l.length - n.natAbs else n.toNat)
/-- Os `n` últimos; com `n < 0`, todos menos os `-n` primeiros. -/
def tailList {α : Type} (n : Int) (l : List α) : List α := l.drop (if n < 0 then n.natAbs else l.length - n.toNat)

/-- Os espaços em branco do Unicode (`White_Space`), que o polars tira quando não se dizem os caracteres. -/
def spaces : List Char :=
  [9, 10, 11, 12, 13, 32, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A,
    0x2028, 0x2029, 0x202F, 0x205F, 0x3000].map Char.ofNat

end StrExpr

namespace StrKern
open Utf8 StrExpr

@[inline] def strip (cs : List Char) (ini fim : Bool) : Cut (stripList cs ini fim) :=
  let t1 := table (firstOf cs)
  let t2 := table (lastOf cs)
  { lo := fun d _ p e he _ => if ini then front cs t1 d p e he else p
    hi := fun d _ _ e he _ q => if fim then back cs t2 d q e he else e
    ok := by
      intro d a p e he hs l hp _ h
      simp only [t1, t2]
      have a1 : ∃ m, (if ini then l.dropWhile cs.contains else l) = m ∧
          (if ini then front cs (table (firstOf cs)) d p e he else p) ≤ e ∧
          bs d (if ini then front cs (table (firstOf cs)) d p e he else p) e = enc m := by
        refine ⟨_, rfl, ?_⟩
        cases ini
        · exact ⟨hp, h⟩
        · simp only [ite_true]
          rw [front_eq l h.symm]
          have e1 := List.takeWhile_append_dropWhile (p := cs.contains) (l := l)
          have hl := congrArg List.length h
          rw [length_bs he, ← e1, enc_append, List.length_append] at hl
          exact ⟨by unfold lenL; omega, bs_right (by rw [e1]; exact h)⟩
      obtain ⟨m, m1, m2, m3⟩ := a1
      unfold stripList
      rw [m1]
      generalize (if ini then front cs (table (firstOf cs)) d p e he else p) = q at m2 m3
      refine ⟨m2, ?_⟩
      cases fim
      · exact ⟨Nat.le_refl _, m3⟩
      · simp only [ite_true]
        rw [back_eq m.reverse (by rw [List.reverse_reverse]; exact m3.symm)]
        have e1 : (m.reverse.dropWhile cs.contains).reverse ++ (m.reverse.takeWhile cs.contains).reverse = m := by
          rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
        have hl := congrArg List.length m3
        rw [length_bs he, ← e1, enc_append, List.length_append] at hl
        refine ⟨Nat.sub_le _ _, ?_⟩
        rw [← e1] at m3
        refine bs_left (by unfold lenL; omega) (Nat.sub_le _ _) m3 ?_
        have := bs_right m3
        unfold lenL at this ⊢
        rwa [show q + (enc (m.reverse.dropWhile cs.contains).reverse).length =
          e - (enc (m.reverse.takeWhile cs.contains).reverse).length by omega] at this }

theorem size_enc (p : String) : (enc p.toList).length = p.toByteArray.size := by rw [enc_toList]; simp

@[inline] def stripPrefix (x : String) : Cut (stripPrefixList x.toList) :=
  let pb := x.toByteArray
  { lo := fun d _ p e he hs => if startsAt d pb p e he hs then p + pb.size else p
    hi := fun _ _ _ e _ _ _ => e
    ok := by
      intro d a p e he hs l hp _ h
      have key : startsAt d pb p e he hs = true ↔ x.toList <+: l := by
        rw [startsAt_iff, ← enc_prefix, ← h, enc_toList, List.prefix_iff_eq_take]
        have hl := length_bs (p := p) he
        have hx : x.toByteArray.data.toList.length = x.toByteArray.size := by simp
        rw [hx]
        constructor
        · rintro ⟨h1, h2⟩; rw [bs_take _ _ _ _ h1]; exact h2.symm
        · intro h1
          have h2 := congrArg List.length h1
          rw [hx, List.length_take, hl] at h2
          have h3 : p + x.toByteArray.size ≤ e := by omega
          rw [bs_take _ _ _ _ h3] at h1
          exact ⟨h3, h1.symm⟩
      unfold stripPrefixList
      simp only
      split
      · rename_i k
        rw [ite_eq_left (key.mp k)]
        obtain ⟨m, rfl⟩ := key.mp k
        rw [List.drop_left]
        have := bs_right h
        rw [lenL, size_enc] at this
        exact ⟨(startsAt_iff.mp k).1, Nat.le_refl _, this⟩
      · rename_i k
        rw [ite_eq_right (mt key.mpr k)]
        exact ⟨hp, Nat.le_refl _, h⟩ }

@[inline] def stripSuffix (x : String) : Cut (stripSuffixList x.toList) :=
  let pb := x.toByteArray
  { lo := fun _ _ p _ _ _ => p
    hi := fun d _ p e he hs _ => if endsAt d pb p e he hs then e - pb.size else e
    ok := by
      intro d a p e he hs l hp _ h
      have key : endsAt d pb p e he hs = true ↔ x.toList <:+ l := by
        rw [endsAt_iff, ← enc_suffix, ← h, enc_toList, List.suffix_iff_eq_drop]
        have hl := length_bs (p := p) he
        have hx : x.toByteArray.data.toList.length = x.toByteArray.size := by simp
        rw [hx, hl, bs_drop]
        constructor
        · rintro ⟨h1, h2⟩
          have h1 : p + x.toByteArray.size ≤ e := h1
          rw [show p + (e - p - x.toByteArray.size) = e - x.toByteArray.size by omega]; exact h2.symm
        · intro h1
          have h2 := congrArg List.length h1
          rw [hx, length_bs he] at h2
          have h3 : p + x.toByteArray.size ≤ e := by omega
          rw [show p + (e - p - x.toByteArray.size) = e - x.toByteArray.size by omega] at h1
          exact ⟨h3, h1.symm⟩
      unfold stripSuffixList
      simp only
      refine ⟨hp, ?_⟩
      split
      · rename_i k
        rw [ite_eq_left (key.mp k)]
        obtain ⟨m, rfl⟩ := key.mp k
        have k := endsAt_iff.mp k
        rw [List.length_append, Nat.add_sub_cancel, List.take_left]
        have k1 : p + pb.size ≤ e := k.1
        have k2 : p ≤ e - pb.size := by omega
        exact ⟨Nat.sub_le _ _, bs_left k2 (Nat.sub_le _ _) h (by rw [enc_toList]; exact k.2)⟩
      · rename_i k
        rw [ite_eq_right (mt key.mpr k)]
        exact ⟨Nat.le_refl _, h⟩ }

/-- `c` caracteres no texto. -/
theorem count_len {d : ByteArray} {a : Bool} (ha : a = true → asciiAll d = true) {p e : Nat} {he hs} (hp : p ≤ e) {l : List Char}
    (h : bs d p e = enc l) : count d a p e he hs = l.length := by rw [count_eq ha hp, h, ← length_eq]

@[inline] def head (n : Int) : Cut (headList n) where
  lo _ _ p _ _ _ := p
  hi d a p e he hs _ := skip d a p e he hs (if n < 0 then count d a p e he hs - n.natAbs else n.toNat)
  ok := by
    intro d a p e he hs l hp ha h
    simp only [count_len ha hp h]
    unfold headList
    generalize (if n < 0 then l.length - n.natAbs else n.toNat) = k
    obtain ⟨l1, l2, l3⟩ := skip_spec ha (he := he) (hs := hs) k hp
    rw [h, advL_enc] at l3
    exact ⟨hp, l2, bs_left l1 l2 (by rw [List.take_append_drop]; exact h) l3⟩

@[inline] def tail (n : Int) : Cut (tailList n) where
  lo d a p e he hs := skip d a p e he hs (if n < 0 then n.natAbs else count d a p e he hs - n.toNat)
  hi _ _ _ e _ _ _ := e
  ok := by
    intro d a p e he hs l hp ha h
    simp only [count_len ha hp h]
    unfold tailList
    generalize (if n < 0 then n.natAbs else l.length - n.toNat) = k
    obtain ⟨_, l2, l3⟩ := skip_spec ha (he := he) (hs := hs) k hp
    rw [h, advL_enc] at l3
    exact ⟨l2, Nat.le_refl _, l3⟩

end StrKern

/-! ## Em `Expr` -/

namespace StrExpr
variable {σ : Schema}

/-- Expressão de um recorte. -/
@[inline] def cut (s : StrExpr σ) (nome : String) (f : List Char → List Char) (C : Cut f) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) nome (fun x => some (String.ofList (f (x : String).toList))) C.kern s.e

theorem eval_cut (s : StrExpr σ) (nome : String) (f : List Char → List Char) (C : Cut f) (r : Row σ) :
    (s.cut nome f C).eval r = (s.e.eval r).map (fun x : String => String.ofList (f x.toList)) := by
  simp only [cut, Expr.eval]; cases s.e.eval r <;> rfl

/-- Os caracteres de um argumento de `strip_chars`: sem argumento, os espaços em branco. -/
def charsOf (chars : Option String) : List Char := (chars.map String.toList).getD spaces

/-- `.str.strip_chars(chars)`: tira do começo e do fim os caracteres de `chars`, em qualquer ordem. Sem
`chars`, tira os espaços em branco do Unicode. `(col "s").str.stripChars "xy"`. -/
def stripChars (s : StrExpr σ) (chars : Option String := none) : Expr σ .utf8 :=
  s.cut s!"str.strip_chars[{(chars.map String.quote).getD ""}]" _ (StrKern.strip (charsOf chars) true true)
/-- `.str.strip_chars_start(chars)`: só do começo. -/
def stripCharsStart (s : StrExpr σ) (chars : Option String := none) : Expr σ .utf8 :=
  s.cut s!"str.strip_chars_start[{(chars.map String.quote).getD ""}]" _ (StrKern.strip (charsOf chars) true false)
/-- `.str.strip_chars_end(chars)`: só do fim. -/
def stripCharsEnd (s : StrExpr σ) (chars : Option String := none) : Expr σ .utf8 :=
  s.cut s!"str.strip_chars_end[{(chars.map String.quote).getD ""}]" _ (StrKern.strip (charsOf chars) false true)
/-- `.str.strip_prefix(p)`: tira `p` do começo, uma vez, se o texto começa com ele. -/
def stripPrefix (s : StrExpr σ) (p : String) : Expr σ .utf8 := s.cut s!"str.strip_prefix[{p.quote}]" _ (StrKern.stripPrefix p)
/-- `.str.strip_suffix(p)`: tira `p` do fim, uma vez, se o texto termina com ele. -/
def stripSuffix (s : StrExpr σ) (p : String) : Expr σ .utf8 := s.cut s!"str.strip_suffix[{p.quote}]" _ (StrKern.stripSuffix p)
/-- `.str.head(n)`: os `n` primeiros caracteres; com `n < 0`, todos menos os `-n` últimos. -/
def head (s : StrExpr σ) (n : Int) : Expr σ .utf8 := s.cut s!"str.head[{n}]" _ (StrKern.head n)
/-- `.str.tail(n)`: os `n` últimos caracteres; com `n < 0`, todos menos os `-n` primeiros. -/
def tail (s : StrExpr σ) (n : Int) : Expr σ .utf8 := s.cut s!"str.tail[{n}]" _ (StrKern.tail n)

/-- **Especificação de `stripChars`**. -/
theorem eval_stripChars (s : StrExpr σ) (chars : Option String) (r : Row σ) : (s.stripChars chars).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (stripList (charsOf chars) true true x.toList)) := eval_cut ..
theorem eval_stripCharsStart (s : StrExpr σ) (chars : Option String) (r : Row σ) : (s.stripCharsStart chars).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (stripList (charsOf chars) true false x.toList)) := eval_cut ..
theorem eval_stripCharsEnd (s : StrExpr σ) (chars : Option String) (r : Row σ) : (s.stripCharsEnd chars).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (stripList (charsOf chars) false true x.toList)) := eval_cut ..
theorem eval_stripPrefix (s : StrExpr σ) (p : String) (r : Row σ) : (s.stripPrefix p).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (stripPrefixList p.toList x.toList)) := eval_cut ..
theorem eval_stripSuffix (s : StrExpr σ) (p : String) (r : Row σ) : (s.stripSuffix p).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (stripSuffixList p.toList x.toList)) := eval_cut ..
theorem eval_head (s : StrExpr σ) (n : Int) (r : Row σ) : (s.head n).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (headList n x.toList)) := eval_cut ..
theorem eval_tail (s : StrExpr σ) (n : Int) (r : Row σ) : (s.tail n).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (tailList n x.toList)) := eval_cut ..

/-- **O que `stripChars` tira**: o texto é um começo e um fim só com caracteres de `cs`, e no meio o resultado, que
não começa nem termina com caractere de `cs`. -/
theorem stripList_spec (cs l : List Char) : ∃ a b, l = a ++ stripList cs true true l ++ b ∧ (∀ c ∈ a, c ∈ cs) ∧ (∀ c ∈ b, c ∈ cs) ∧
    (∀ c ∈ (stripList cs true true l).head?, c ∉ cs) ∧ (∀ c ∈ (stripList cs true true l).getLast?, c ∉ cs) := by
  have m1 : ∀ (m : List Char), ∀ c ∈ m.takeWhile cs.contains, c ∈ cs := fun m c hc => by
    have := List.all_takeWhile (p := cs.contains) (l := m)
    simpa using List.all_eq_true.mp this c hc
  have m2 : ∀ (m : List Char), ∀ c ∈ (m.dropWhile cs.contains).head?, c ∉ cs := fun m c hc => by
    have := List.head?_dropWhile_not cs.contains m
    rw [Option.mem_def.mp hc] at this
    simpa using this
  have e1 := List.takeWhile_append_dropWhile (p := cs.contains) (l := l)
  have hd := m2 l
  have ha := m1 l
  unfold stripList
  simp only [ite_true]
  generalize l.dropWhile cs.contains = m at e1 hd
  have e2 : (m.reverse.dropWhile cs.contains).reverse ++ (m.reverse.takeWhile cs.contains).reverse = m := by
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  refine ⟨_, (m.reverse.takeWhile cs.contains).reverse, ?_, ha, fun c hc => m1 m.reverse c (List.mem_reverse.mp hc), ?_, ?_⟩
  · rw [List.append_assoc, e2, e1]
  · intro c hc
    refine hd c ?_
    rw [← e2, Option.mem_def, List.head?_append, Option.mem_def.mp hc]; rfl
  · intro c hc
    rw [List.getLast?_reverse] at hc
    exact m2 _ c hc

end StrExpr
end Tabulean
