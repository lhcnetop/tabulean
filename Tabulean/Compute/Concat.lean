import Tabulean.Column
import Tabulean.Proof.RawWords
import Tabulean.Proof.FloatKey

/-! # Junção de colunas por cópia de blocos

`Column.cat ps m` junta as colunas `ps` numa de `m` linhas, sem passar pelos valores:

* largura fixa: os buffers são copiados inteiros, um depois do outro;
* bits (`bool` e validade): um byte por vez, deslocado quando a peça anterior não termina num byte;
* `utf8`: os bytes usados de cada peça são copiados inteiros, e os offsets, somados a um deslocamento.

A especificação é `toL_cat`: a lista de valores é a concatenação das listas. O que o caminho rápido
não sabe tratar (offsets incoerentes, 2 GiB ou mais de texto, forma `boxed`) ele recusa, e `cat`
copia valor a valor (`slow`). Por isso o teorema não tem hipóteses sobre os dados. -/

namespace Tabulean

/-- Peças de tamanhos diferentes. -/
abbrev Pieces (P : Nat → Type) := List ((n : Nat) × P n)

namespace Cat

/-- Invariante de um laço sobre peças: o estado representa a lista das peças já vistas. -/
theorem foldl_inv {S P β : Type} (Inv : S → List β → Prop) (step : S → P → S) (val : P → List β)
    (h : ∀ s l p, Inv s l → Inv (step s p) (l ++ val p)) (ps : List P) :
    ∀ s l, Inv s l → Inv (ps.foldl step s) (l ++ ps.flatMap val) := by
  induction ps with
  | nil => intro s l hi; simpa using hi
  | cons p ps ih =>
    intro s l hi
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (h s l p hi)

theorem size_emptyCap (c : Nat) : (ByteArray.emptyWithCapacity c).size = 0 := rfl

/-! ## Largura fixa -/

/-- Leis de leitura num buffer concatenado. -/
class WordAppend (α : Type) [Word α] : Prop where
  left (a b : ByteArray) (i : Nat) : i * Word.width α + Word.width α ≤ a.size → (a ++ b).size < USize.size →
    (Word.read (a ++ b) i : α) = Word.read a i
  right (a b : ByteArray) (k i : Nat) : a.size = k * Word.width α → i * Word.width α + Word.width α ≤ b.size →
    (a ++ b).size < USize.size → (Word.read (a ++ b) (k + i) : α) = Word.read b i

theorem uget64_congr (a b : ByteArray) (i j : USize) (ha : i.toNat + 8 ≤ a.size) (hb : j.toNat + 8 ≤ b.size)
    (h : ∀ k (hk : k < 8), a[i.toNat + k]'(by omega) = b[j.toNat + k]'(by omega)) :
    a.ugetUInt64LE i ha = b.ugetUInt64LE j hb := by
  unfold ByteArray.ugetUInt64LE
  simp only [h _ (show 0 < 8 by decide), h _ (show 1 < 8 by decide), h _ (show 2 < 8 by decide),
    h _ (show 3 < 8 by decide), h _ (show 4 < 8 by decide), h _ (show 5 < 8 by decide),
    h _ (show 6 < 8 by decide), h _ (show 7 < 8 by decide)]

theorem uget16_congr (a b : ByteArray) (i j : USize) (ha : i.toNat + 2 ≤ a.size) (hb : j.toNat + 2 ≤ b.size)
    (h : ∀ k (hk : k < 2), a[i.toNat + k]'(by omega) = b[j.toNat + k]'(by omega)) :
    a.ugetUInt16LE i ha = b.ugetUInt16LE j hb := by
  unfold ByteArray.ugetUInt16LE
  simp only [h _ (show 0 < 2 by decide), h _ (show 1 < 2 by decide)]

theorem uget32_congr (a b : ByteArray) (i j : USize) (ha : i.toNat + 4 ≤ a.size) (hb : j.toNat + 4 ≤ b.size)
    (h : ∀ k (hk : k < 4), a[i.toNat + k]'(by omega) = b[j.toNat + k]'(by omega)) :
    a.ugetUInt32LE i ha = b.ugetUInt32LE j hb := by
  unfold ByteArray.ugetUInt32LE
  simp only [h _ (show 0 < 4 by decide), h _ (show 1 < 4 by decide), h _ (show 2 < 4 by decide),
    h _ (show 3 < 4 by decide)]

instance : WordAppend UInt64 where
  left a b i h hs := by
    show W64.read _ _ = W64.read _ _
    have h : i * 8 + 8 ≤ a.size := h
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W64.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget64_congr
    intro k hk
    have := toNat_ofNat_lt (show i * 8 < USize.size by omega)
    exact ByteArray.getElem_append_left (by omega)
  right a b k i ha h hs := by
    show W64.read _ _ = W64.read _ _
    have h : i * 8 + 8 ≤ b.size := h
    have ha : a.size = k * 8 := ha
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W64.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget64_congr
    intro j hj
    have h1 := toNat_ofNat_lt (show i * 8 < USize.size by omega)
    have h2 := toNat_ofNat_lt (show (k + i) * 8 < USize.size by omega)
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1; omega

instance : WordAppend UInt16 where
  left a b i h hs := by
    show W16.read _ _ = W16.read _ _
    have h : i * 2 + 2 ≤ a.size := h
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W16.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget16_congr
    intro k hk
    have := toNat_ofNat_lt (show i * 2 < USize.size by omega)
    exact ByteArray.getElem_append_left (by omega)
  right a b k i ha h hs := by
    show W16.read _ _ = W16.read _ _
    have h : i * 2 + 2 ≤ b.size := h
    have ha : a.size = k * 2 := ha
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W16.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget16_congr
    intro j hj
    have h1 := toNat_ofNat_lt (show i * 2 < USize.size by omega)
    have h2 := toNat_ofNat_lt (show (k + i) * 2 < USize.size by omega)
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1; omega

instance : WordAppend UInt32 where
  left a b i h hs := by
    show W32.read _ _ = W32.read _ _
    have h : i * 4 + 4 ≤ a.size := h
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W32.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget32_congr
    intro k hk
    have := toNat_ofNat_lt (show i * 4 < USize.size by omega)
    exact ByteArray.getElem_append_left (by omega)
  right a b k i ha h hs := by
    show W32.read _ _ = W32.read _ _
    have h : i * 4 + 4 ≤ b.size := h
    have ha : a.size = k * 4 := ha
    have e := ByteArray.size_append (a := a) (b := b)
    unfold W32.read
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    apply uget32_congr
    intro j hj
    have h1 := toNat_ofNat_lt (show i * 4 < USize.size by omega)
    have h2 := toNat_ofNat_lt (show (k + i) * 4 < USize.size by omega)
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1; omega

section Fixed
variable {α : Type} [Word α] [WordAppend α]

def bufL {n : Nat} (b : Buf α n) : List α := List.ofFn b.get

/-- Os buffers, um depois do outro. `none` só se `m` não for o total de palavras. -/
def cat? (ps : Pieces (Buf α)) (m : Nat) : Option (Buf α m) :=
  let bytes := ps.foldl (fun (a : ByteArray) p => a ++ p.2.bytes) (ByteArray.emptyWithCapacity (m * Word.width α))
  if h : bytes.size = m * Word.width α ∧ bytes.size < USize.size then some ⟨bytes, h.1, h.2⟩ else none

/-- Os bytes `a` guardam as palavras `l`. Só vale enquanto cabe na memória. -/
def Words (a : ByteArray) (l : List α) : Prop :=
  a.size = l.length * Word.width α ∧ (a.size < USize.size → ∀ i (h : i < l.length), Word.read a i = l[i])

theorem words_append {a : ByteArray} {l : List α} {n : Nat} (b : Buf α n) (h : Words a l) :
    Words (a ++ b.bytes) (l ++ bufL b) := by
  have hb := b.size_eq
  refine ⟨by simp [ByteArray.size_append, h.1, hb, bufL, Nat.add_mul], fun hs i hi => ?_⟩
  have hs' := hs; rw [ByteArray.size_append] at hs'
  by_cases hl : i < l.length
  · rw [List.getElem_append_left hl, ← h.2 (by omega) i hl]
    exact WordAppend.left _ _ _ (by rw [h.1, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl) hs
  · have hi' : i - l.length < n := by simp [bufL] at hi; omega
    rw [List.getElem_append_right (by omega)]
    have := WordAppend.right (α := α) a b.bytes l.length (i - l.length) h.1
      (by rw [hb, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi') hs
    rw [show l.length + (i - l.length) = i by omega] at this
    rw [this]; simp [bufL, Buf.get]

theorem bufL_cat? {ps : Pieces (Buf α)} {m : Nat} {b : Buf α m} (h : cat? ps m = some b) :
    bufL b = ps.flatMap (fun p => bufL p.2) := by
  have hw := foldl_inv (Words (α := α)) (fun (a : ByteArray) (p : (n : Nat) × Buf α n) => a ++ p.2.bytes) (fun p => bufL p.2)
    (fun s l p hi => words_append p.2 hi) ps (ByteArray.emptyWithCapacity (m * Word.width α)) []
    ⟨by simp [size_emptyCap], fun _ i hi => by simp at hi⟩
  rw [List.nil_append] at hw
  unfold cat? at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    have hl : (ps.flatMap (fun p => bufL p.2)).length = m :=
      Nat.eq_of_mul_eq_mul_right (Word.width_pos (α := α)) (hw.1.symm.trans hc.1)
    apply List.ext_getElem
    · rw [hl]; simp [bufL]
    · intro i h1 h2
      rw [← hw.2 hc.2 i h2]; simp [bufL, Buf.get]
  · cases h

end Fixed

/-! ## Bits (`bool` e validade) -/

/-- Bit `i` de um bitmap em bytes. -/
def bit (a : ByteArray) (i : Nat) : Bool := bit8 (W8.read a (i / 8)) (i % 8)

theorem bit8_eq (x : UInt8) (k : Nat) (h : k < 8) : bit8 x k = x.toBitVec.getLsbD k := by
  have : ∀ x : BitVec 8, ∀ k : Fin 8, bit8 ⟨x⟩ k.val = x.getLsbD k.val := by decide +kernel
  exact this x.toBitVec ⟨k, h⟩

/-- Os `r` bits baixos de `x` e, acima deles, os de `y`. -/
@[inline] def mixLo (x y : UInt8) (r : UInt8) : UInt8 := ((x <<< (8 - r)) >>> (8 - r)) ||| (y <<< r)
/-- Os `r` bits altos de `y` e, acima deles, os de `z`. -/
@[inline] def mixHi (y z : UInt8) (r : UInt8) : UInt8 := (y >>> (8 - r)) ||| (z <<< r)

theorem bit8_mixLo (x y : UInt8) (r k : Nat) (h0 : 0 < r) (hr : r < 8) (hk : k < 8) :
    bit8 (mixLo x y r.toUInt8) k = if k < r then bit8 x k else bit8 y (k - r) := by
  rw [bit8_eq _ _ hk, bit8_eq x _ hk, bit8_eq y _ (by omega)]
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mixLo]

theorem bit8_mixHi (y z : UInt8) (r k : Nat) (h0 : 0 < r) (hr : r < 8) (hk : k < 8) :
    bit8 (mixHi y z r.toUInt8) k = if k < r then bit8 y (k + 8 - r) else bit8 z (k - r) := by
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bit8_eq, mixHi]

/-- Acrescenta `f k, f (k+1), …` (`c` bytes). -/
@[specialize] def pushN (f : Nat → UInt8) : (c k : Nat) → ByteArray → ByteArray
  | 0, _, a => a
  | c + 1, k, a => pushN f c (k + 1) (a.push (f k))

theorem read_push (a : ByteArray) (v : UInt8) (j : Nat) :
    W8.read (a.push v) j = if j = a.size then v else W8.read a j := by
  unfold W8.read
  simp only [ByteArray.size_push]
  by_cases h : j < a.size
  · rw [dite_eq_left (by omega), dite_eq_left h, ite_eq_right (by omega)]
    simp [← ByteArray.append_toByteArray_singleton, ByteArray.getElem_append_left h]
  · by_cases h' : j = a.size
    · subst h'
      rw [dite_eq_left (by omega), ite_eq_left rfl]
      simp [← ByteArray.append_toByteArray_singleton, ByteArray.getElem_append_right]
    · rw [dite_eq_right (by omega), dite_eq_right h, ite_eq_right h']

theorem pushN_spec (f : Nat → UInt8) (c : Nat) : ∀ (k : Nat) (a : ByteArray), (pushN f c k a).size = a.size + c ∧
    ∀ j < a.size + c, W8.read (pushN f c k a) j = if j < a.size then W8.read a j else f (k + (j - a.size)) := by
  induction c with
  | zero => intro k a; exact ⟨rfl, fun j hj => by rw [ite_eq_left (by omega)]; rfl⟩
  | succ c ih =>
    intro k a
    have h := ih (k + 1) (a.push (f k))
    simp only [ByteArray.size_push] at h
    refine ⟨by rw [pushN, h.1]; omega, fun j hj => ?_⟩
    rw [pushN, h.2 j (by omega), read_push]
    by_cases h1 : j < a.size
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h1]
    · by_cases h2 : j = a.size
      · subst h2; simp
      · rw [ite_eq_right (by omega), ite_eq_right h1]; congr 1; omega

/-- Acrescenta os `n` bits de `b` a um bitmap de `len` bits. -/
def appendBits (a : ByteArray) (len : Nat) (b : ByteArray) (n : Nat) : ByteArray :=
  let r := len % 8
  if r = 0 then a ++ b
  else
    let q := len / 8
    let r8 := r.toUInt8
    pushN (fun k => mixHi (W8.read b k) (W8.read b (k + 1)) r8) ((len + n + 7) / 8 - (q + 1)) 0
      (W8.write a q (mixLo (W8.read a q) (W8.read b 0) r8))

/-- Os bytes `a` guardam os bits `l`. -/
def Bits (a : ByteArray) (l : List Bool) : Prop :=
  a.size = (l.length + 7) / 8 ∧ ∀ i (h : i < l.length), bit a i = l[i]

theorem read_append (a b : ByteArray) (j : Nat) :
    W8.read (a ++ b) j = if j < a.size then W8.read a j else W8.read b (j - a.size) := by
  unfold W8.read
  simp only [ByteArray.size_append]
  by_cases h : j < a.size
  · rw [dite_eq_left (by omega), ite_eq_left h, dite_eq_left h, ByteArray.getElem_append_left h]
  · rw [ite_eq_right h]
    by_cases h' : j < a.size + b.size
    · rw [dite_eq_left h', dite_eq_left (by omega), ByteArray.getElem_append_right (by omega)]
    · rw [dite_eq_right h', dite_eq_right (by omega)]

theorem bits_append {a b : ByteArray} {l : List Bool} {k : List Bool} (ha : Bits a l) (hb : Bits b k) :
    Bits (appendBits a l.length b k.length) (l ++ k) := by
  obtain ⟨sa, ga⟩ := ha
  obtain ⟨sb, gb⟩ := hb
  unfold appendBits
  by_cases hr : l.length % 8 = 0
  · simp only [hr, ite_true]
    refine ⟨by rw [ByteArray.size_append, sa, sb, List.length_append]; omega, fun i hi => ?_⟩
    rw [List.length_append] at hi
    rw [bit, read_append]
    by_cases h : i < l.length
    · rw [ite_eq_left (by omega), List.getElem_append_left h, ← ga i h, bit]
    · rw [ite_eq_right (by omega), List.getElem_append_right (by omega), ← gb (i - l.length) (by omega), bit,
        show i / 8 - a.size = (i - l.length) / 8 by omega, show i % 8 = (i - l.length) % 8 by omega]
  · simp only [hr, ite_false]
    have hw : (W8.write a (l.length / 8) (mixLo (W8.read a (l.length / 8)) (W8.read b 0) (l.length % 8).toUInt8)).size
        = a.size := ByteArray.size_set! ..
    have hp := pushN_spec (fun k => mixHi (W8.read b k) (W8.read b (k + 1)) (l.length % 8).toUInt8)
      ((l.length + k.length + 7) / 8 - (l.length / 8 + 1)) 0
      (W8.write a (l.length / 8) (mixLo (W8.read a (l.length / 8)) (W8.read b 0) (l.length % 8).toUInt8))
    rw [hw, sa] at hp
    refine ⟨by rw [hp.1, List.length_append]; omega, fun i hi => ?_⟩
    rw [List.length_append] at hi
    rw [bit, hp.2 _ (by omega)]
    by_cases h : i / 8 < l.length / 8
    · rw [ite_eq_left (by omega), W8.read_write_ne _ _ _ _ (by omega), List.getElem_append_left (by omega),
        ← ga i (by omega), bit]
    · by_cases h2 : i / 8 = l.length / 8
      · rw [ite_eq_left (by omega), h2]
        have : W8.read (W8.write a (l.length / 8) (mixLo (W8.read a (l.length / 8)) (W8.read b 0) (l.length % 8).toUInt8)) (l.length / 8)
            = mixLo (W8.read a (l.length / 8)) (W8.read b 0) (l.length % 8).toUInt8 := by
          unfold W8.read W8.write
          rw [dite_eq_left (by simp; omega)]
          exact ByteArray.getElem_set!_self a _ _ (by omega)
        rw [this, bit8_mixLo _ _ _ _ (by omega) (by omega) (by omega)]
        by_cases h3 : i < l.length
        · rw [ite_eq_left (by omega), List.getElem_append_left h3, ← ga i h3, bit, h2]
        · rw [ite_eq_right (by omega), List.getElem_append_right (by omega), ← gb (i - l.length) (by omega), bit]
          congr 2 <;> omega
      · rw [ite_eq_right (by omega), List.getElem_append_right (by omega), ← gb (i - l.length) (by omega), bit]
        rw [bit8_mixHi _ _ _ _ (by omega) (by omega) (by omega)]
        split <;> (congr 2 <;> omega)

def bitL {n : Nat} (b : Bitmap n) : List Bool := List.ofFn (Bitmap.get b)

theorem bits_bitL {n : Nat} (b : Bitmap n) : Bits b.bytes (bitL b) := by
  refine ⟨by rw [b.size_eq]; simp [bitL]; exact Nat.mul_one _, fun i h => ?_⟩
  simp [bitL, Bitmap.get, bit, Buf.get]; rfl

/-- Junta bitmaps em bytes; cada peça traz o número de bits. -/
def catBits? {P : Type} (ps : List P) (len : P → Nat) (src : P → ByteArray) (m : Nat) : Option (Bitmap m) :=
  let s := ps.foldl (fun (s : ByteArray × Nat) p => (appendBits s.1 s.2 (src p) (len p), s.2 + len p))
    (ByteArray.emptyWithCapacity ((m + 7) / 8), 0)
  if h : s.2 = m ∧ s.1.size = (m + 7) / 8 * Word.width UInt8 ∧ s.1.size < USize.size then some ⟨s.1, h.2.1, h.2.2⟩ else none

theorem bitL_catBits? {P : Type} {ps : List P} {len : P → Nat} {src : P → ByteArray} (val : P → List Bool)
    (hl : ∀ p, (val p).length = len p) (hv : ∀ p, Bits (src p) (val p)) {m : Nat} {b : Bitmap m}
    (h : catBits? ps len src m = some b) : bitL b = ps.flatMap val := by
  have hw := foldl_inv (fun (s : ByteArray × Nat) l => s.2 = l.length ∧ Bits s.1 l)
    (fun (s : ByteArray × Nat) p => (appendBits s.1 s.2 (src p) (len p), s.2 + len p)) val
    (fun s l p hi => ⟨by simp [hi.1, hl], by
      have := bits_append hi.2 (hv p); rw [hl, ← hi.1] at this; exact this⟩) ps
    (ByteArray.emptyWithCapacity ((m + 7) / 8), 0) [] ⟨rfl, by simp [size_emptyCap], fun i hi => by simp at hi⟩
  rw [List.nil_append] at hw
  unfold catBits? at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    have hm := hw.1.symm.trans hc.1
    apply List.ext_getElem
    · rw [hm]; simp [bitL]
    · intro i h1 h2
      rw [← hw.2.2 i h2]; simp [bitL, Bitmap.get, bit, Buf.get]; rfl
  · cases h

/-! ## Textos -/

open Utf8 in
/-- A decodificação com substituição só depende dos bytes do trecho, não de onde ele está. -/
theorem lossyGo_shift (b b' : ByteArray) (stop d : Nat) : ∀ (k i : Nat) (acc : String), stop - i ≤ k →
    (∀ j, i ≤ j → j < stop → byteAt b' (j + d) = byteAt b j) →
    lossyGo b' (stop + d) (i + d) acc = lossyGo b stop i acc := by
  intro k
  induction k with
  | zero =>
    intro i acc hk _
    rw [lossyGo, lossyGo.eq_def b, ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ k ih =>
    intro i acc hk h
    have hrec (c : Nat) (hc : 0 < c) (acc) : lossyGo b' (stop + d) (i + c + d) acc = lossyGo b stop (i + c) acc :=
      ih (i + c) acc (by omega) (fun j h1 h2 => h j (by omega) h2)
    rw [lossyGo, lossyGo.eq_def b]
    by_cases h0 : i < stop
    · simp only [Nat.add_right_comm i d, Nat.add_lt_add_iff_right, h0, ite_true, h i (Nat.le_refl _) h0,
        hrec 1 (by decide), hrec 2 (by decide), hrec 3 (by decide), hrec 4 (by decide)]
      by_cases h1 : i + 1 < stop
      · simp only [h (i + 1) (by omega) h1]
        by_cases h2 : i + 2 < stop
        · simp only [h (i + 2) (by omega) h2]
          by_cases h3 : i + 3 < stop
          · simp only [h (i + 3) (by omega) h3]
          · simp only [h3, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        · simp only [h2, show ¬ i + 3 < stop by omega, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      · simp only [h1, show ¬ i + 2 < stop by omega, show ¬ i + 3 < stop by omega, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ite_false]
    · rw [ite_eq_right (by omega), ite_eq_right h0]

open Utf8 in
theorem decode_shift {b b' : ByteArray} {s e d : Nat} (he : e ≤ b.size) (he' : e + d ≤ b'.size)
    (h : ∀ j, s ≤ j → j < e → byteAt b' (j + d) = byteAt b j) : decode b' (s + d) (e + d) = decode b s e := by
  have hx : b'.extract (s + d) (e + d) = b.extract s e := by
    apply ByteArray.ext_getElem
    · simp only [ByteArray.size_extract]; omega
    · intro i h1 h2
      simp only [ByteArray.size_extract] at h1 h2
      have := h (s + i) (by omega) (by omega)
      unfold byteAt at this
      rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
      simp only [ByteArray.getElem_extract, ← this]
      congr 1; omega
  unfold decode
  rw [hx, Nat.min_eq_left he, Nat.min_eq_left he', lossyGo_shift b b' e d _ s "" (Nat.le_refl _) h]

/-- Copia os offsets `1 … n` de uma peça para depois de `pos`, somando `delta`. Se algum sai de
`[lo, hi]`, devolve um buffer vazio (recusa). -/
def offsGo (src : ByteArray) (nU : USize) (lo hi delta : UInt32) (pos i : USize) (out : ByteArray) : ByteArray :=
  if _h : i < nU then
    let v := Raw.rd32 src (i + 1)
    if lo ≤ v && v ≤ hi then offsGo src nU lo hi delta pos (i + 1) (Raw.wr32 out (pos + (i + 1)) (v + delta))
    else .empty
  else out
termination_by nU.toNat - i.toNat
decreasing_by rw [usize_toNat_succ i nU _h]; have := USize.lt_iff_toNat_lt.mp _h; omega

theorem offsGo_spec (src : ByteArray) (nU : USize) (lo hi delta : UInt32) (pos : USize) (m : Nat)
    (hsrc : src.size < USize.size) (hm : (m + 1) * 4 < USize.size) (hp : pos.toNat + nU.toNat ≤ m) :
    ∀ (i : USize) (out : ByteArray), out.size = (m + 1) * 4 → i.toNat ≤ nU.toNat →
      let R := offsGo src nU lo hi delta pos i out
      R.size = 0 ∨ (R.size = (m + 1) * 4 ∧
        (∀ j, i.toNat < j → j ≤ nU.toNat → lo.toNat ≤ (W32.read src j).toNat ∧ (W32.read src j).toNat ≤ hi.toNat ∧
          W32.read R (pos.toNat + j) = W32.read src j + delta) ∧
        ∀ j, j ≤ pos.toNat + i.toNat → W32.read R j = W32.read out j) := by
  intro i out
  induction i, out using offsGo.induct (src := src) (nU := nU) (lo := lo) (hi := hi) (delta := delta) (pos := pos) with
  | case1 i out h v hv ih =>
    intro ho hi'
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hi1 := usize_toNat_succ i nU h
    have hpi : (pos + (i + 1)).toNat = pos.toNat + (i.toNat + 1) := by
      rw [usize_toNat_add_lt _ _ (by rw [hi1]; omega), hi1]
    have hos : out.size < USize.size := by omega
    have := ih (by simpa using ho) (by omega)
    rw [offsGo, dite_eq_left h]
    simp only [v] at hv
    simp only [hv, ite_true]
    rcases this with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · refine .inr ⟨h1, fun j hj hjn => ?_, fun j hj => ?_⟩
      · by_cases e : j = i.toNat + 1
        · subst e
          have hv' : v = W32.read src (i.toNat + 1) := by rw [← hi1]; exact Raw.rd32_eq _ _ hsrc
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hv
          change lo.toNat ≤ v.toNat ∧ v.toNat ≤ hi.toNat at hv
          rw [← hv']
          refine ⟨hv.1, hv.2, ?_⟩
          rw [h3 _ (by omega), Raw.wr32_eq _ _ _ hos, hpi]
          exact W32.read_write_self _ _ _ (by rw [ho]; exact Nat.mul_le_mul_right _ (by omega)) hos
        · exact h2 j (by omega) hjn
      · rw [h3 j (by omega), Raw.wr32_eq _ _ _ hos, hpi, W32.read_write_ne _ _ _ _ (by omega)]
  | case2 i out h v hv =>
    intro ho hi'
    rw [offsGo, dite_eq_left h]
    simp only [v] at hv
    simp only [hv]
    exact .inl rfl
  | case3 i out h =>
    intro ho hi'
    have : ¬ i.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    rw [offsGo, dite_eq_right h]
    exact .inr ⟨ho, fun j h1 h2 => by omega, fun _ _ => rfl⟩

structure StrSt where
  offs : ByteArray
  data : ByteArray
  pos : Nat

/-- Junta uma peça: os bytes usados num bloco só e os offsets deslocados. `offs` vazio = recusa. -/
def strStep (m : Nat) (s : StrSt) (p : (n : Nat) × TextBuf n) : StrSt :=
  let ⟨offs, data, pos⟩ := s
  let src := p.2.offsets.bytes
  let lo := W32.read src 0
  let hi := W32.read src p.1
  if offs.size ≠ 0 ∧ pos + p.1 ≤ m ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ p.2.data.size ∧
      data.size + (hi.toNat - lo.toNat) < 2 ^ 31 then
    let delta := data.size.toUInt32 - lo
    { offs := offsGo src (USize.ofNat p.1) lo hi delta (USize.ofNat pos) 0 offs
      data := p.2.data.copySlice lo.toNat data data.size (hi.toNat - lo.toNat) false
      pos := pos + p.1 }
  else ⟨.empty, data, pos⟩

def strL {n : Nat} (s : TextBuf n) : List String := List.ofFn s.load

structure StrOk (m : Nat) (s : StrSt) (l : List String) : Prop where
  size : s.offs.size = (m + 1) * 4
  fits : s.data.size < 2 ^ 31
  len : l.length = s.pos
  le : s.pos ≤ m
  last : (W32.read s.offs s.pos).toNat = s.data.size
  vals : ∀ i (h : i < l.length), (W32.read s.offs (i + 1)).toNat ≤ s.data.size ∧
    Utf8.decode s.data (W32.read s.offs i).toNat (W32.read s.offs (i + 1)).toNat = l[i]

theorem byteAt_append (a b : ByteArray) (j : Nat) :
    Utf8.byteAt (a ++ b) j = if j < a.size then Utf8.byteAt a j else Utf8.byteAt b (j - a.size) := read_append a b j

theorem byteAt_extract (b : ByteArray) {lo hi j : Nat} (h : j < hi - lo) (hs : hi ≤ b.size) :
    Utf8.byteAt (b.extract lo hi) j = Utf8.byteAt b (lo + j) := by
  unfold Utf8.byteAt
  rw [dite_eq_left (by simp only [ByteArray.size_extract]; omega), dite_eq_left (by omega), ByteArray.getElem_extract]

theorem strStep_ok {m : Nat} (hm : (m + 1) * 4 < USize.size) (s : StrSt) (l : List String)
    (p : (n : Nat) × TextBuf n) (h : s.offs.size = 0 ∨ StrOk m s l) :
    (strStep m s p).offs.size = 0 ∨ StrOk m (strStep m s p) (l ++ strL p.2) := by
  obtain ⟨offs, data, pos⟩ := s
  obtain ⟨n, p⟩ := p
  unfold strStep
  simp only
  split
  case isFalse => exact .inl rfl
  rename_i hc
  obtain ⟨h0, hpos, hlh, hhs, hfit⟩ := hc
  rcases h with h | h
  · exact absurd h h0
  obtain ⟨hsz, _, hlen, hle, hlast, hvals⟩ := h
  simp only at hsz hlen hle hlast hvals
  have hso : p.offsets.bytes.size = (n + 1) * 4 := p.offsets.size_eq
  have hsu := p.offsets.lt_usize
  have hnU : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have hpU : (USize.ofNat pos).toNat = pos := toNat_ofNat_lt (by omega)
  have key := offsGo_spec p.offsets.bytes (USize.ofNat n) (W32.read p.offsets.bytes 0) (W32.read p.offsets.bytes n)
    (data.size.toUInt32 - W32.read p.offsets.bytes 0) (USize.ofNat pos) m hsu hm (by omega) 0 offs hsz (by simp)
  simp only [hnU, hpU, USize.toNat_zero, Nat.add_zero] at key
  rcases key with key | ⟨k1, k2, k3⟩
  · exact .inl key
  right
  generalize offsGo p.offsets.bytes _ _ _ _ _ _ _ = R at k1 k2 k3 ⊢
  have hdata : p.data.copySlice (W32.read p.offsets.bytes 0).toNat data data.size
      ((W32.read p.offsets.bytes n).toNat - (W32.read p.offsets.bytes 0).toNat) false =
      data ++ p.data.extract (W32.read p.offsets.bytes 0).toNat (W32.read p.offsets.bytes n).toNat := by
    rw [ByteArray.copySlice_eq_append, Nat.add_sub_cancel' hlh]
    have e1 : data.extract 0 data.size = data := ByteArray.extract_zero_size
    have e2 : ∀ k, data.extract (data.size + k) data.data.size = ByteArray.empty := fun k =>
      ByteArray.extract_eq_empty_iff.mpr (by simp only [ByteArray.size_data]; omega)
    rw [e1, e2, ByteArray.append_empty]
  rw [hdata]
  generalize hlo : W32.read p.offsets.bytes 0 = lo at *
  generalize hhi : W32.read p.offsets.bytes n = hi at *
  have hds : (data ++ p.data.extract lo.toNat hi.toNat).size = data.size + (hi.toNat - lo.toNat) := by
    rw [ByteArray.size_append, ByteArray.size_extract]; omega
  -- o offset novo é o antigo mais o deslocamento
  have hoff : ∀ j, j ≤ n → lo.toNat ≤ (W32.read p.offsets.bytes j).toNat ∧
      (W32.read p.offsets.bytes j).toNat ≤ hi.toNat ∧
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
  refine ⟨k1, by rw [hds]; exact hfit, by simp [strL, hlen], hpos, ?_, fun i hi' => ?_⟩
  · simp only
    rw [(hoff n (Nat.le_refl _)).2.2, hds, hhi]; omega
  · simp only [hds]
    rw [List.length_append] at hi'
    by_cases hil : i < l.length
    · obtain ⟨b1, b2⟩ := hvals i hil
      rw [k3 i (by omega), k3 (i + 1) (by omega), List.getElem_append_left hil, ← b2]
      generalize (W32.read offs i).toNat = x at *
      generalize (W32.read offs (i + 1)).toNat = y at *
      refine ⟨by omega, ?_⟩
      exact decode_shift (s := x) (e := y) (d := 0) b1 (by rw [hds]; omega) (fun j _ hj => by
        have : j < data.size := Nat.lt_of_lt_of_le hj b1
        rw [Nat.add_zero, byteAt_append, ite_eq_left this])
    · have hin : i - l.length < n := by simp [strL] at hi'; omega
      obtain ⟨c1, c2, c3⟩ := hoff (i - l.length) (by omega)
      obtain ⟨d1, d2, d3⟩ := hoff (i - l.length + 1) (by omega)
      rw [show pos + (i - l.length) = i by omega] at c3
      rw [show pos + (i - l.length + 1) = i + 1 by omega] at d3
      rw [c3, d3, List.getElem_append_right (by omega)]
      refine ⟨by omega, ?_⟩
      have hv : (strL p)[i - l.length]'(by simpa [strL] using hin) =
          Utf8.decode p.data (W32.read p.offsets.bytes (i - l.length)).toNat
            (W32.read p.offsets.bytes (i - l.length + 1)).toNat := by
        simp [strL, TextBuf.load]; rfl
      rw [hv]
      generalize (W32.read p.offsets.bytes (i - l.length)).toNat = x at *
      generalize (W32.read p.offsets.bytes (i - l.length + 1)).toNat = y at *
      -- os dois trechos são o mesmo trecho de `extract lo hi`
      have e1 := decode_shift (b := p.data.extract lo.toNat hi.toNat) (b' := p.data) (s := x - lo.toNat) (e := y - lo.toNat)
        (d := lo.toNat) (by rw [ByteArray.size_extract]; omega) (by omega)
        (fun j _ hj => by rw [byteAt_extract _ (by omega) hhs, Nat.add_comm])
      have e2 := decode_shift (b := p.data.extract lo.toNat hi.toNat) (b' := data ++ p.data.extract lo.toNat hi.toNat)
        (s := x - lo.toNat) (e := y - lo.toNat) (d := data.size) (by rw [ByteArray.size_extract]; omega)
        (by rw [hds]; omega)
        (fun j _ hj => by rw [byteAt_append, ite_eq_right (by omega), Nat.add_sub_cancel])
      rw [e2, ← e1]; congr 1 <;> omega

/-- `foldl` que solta cada peça assim que a seguinte começa. O vetor não serve para nada no resultado: `Array.push` consome a peça, e por isso o
código compilado é dono da lista, em vez de só a ler. Sem isso, as peças ficam todas na memória até o fim da junção. -/
@[specialize] def foldFree {P S : Type} (f : S → P → S) (s : S) (ps : List P) : S := (ps.foldl (fun a p => (f a.1 p, (#[] : Array P).push p)) (s, #[])).1

theorem foldFree_eq {P S : Type} (f : S → P → S) (s : S) (ps : List P) : foldFree f s ps = ps.foldl f s := by
  have key : ∀ (ps : List P) (a : S × Array P), (ps.foldl (fun a p => (f a.1 p, (#[] : Array P).push p)) a).1 = ps.foldl f a.1 := by
    intro ps
    induction ps with
    | nil => intro a; rfl
    | cons p ps ih => intro a; exact ih _
  exact key ps _

/-- Bytes usados por uma peça (só para reservar a memória). -/
def strUsed (p : (n : Nat) × TextBuf n) : Nat :=
  (W32.read p.2.offsets.bytes p.1).toNat - (W32.read p.2.offsets.bytes 0).toNat

/-- A coluna juntada, se nenhuma peça foi recusada. -/
@[inline] def strDone (m : Nat) (s : StrSt) : Option (TextBuf m) :=
  if h : s.pos = m ∧ s.offs.size = (m + 1) * Word.width UInt32 ∧ s.offs.size < USize.size then
    some { offsets := ⟨s.offs, h.2.1, h.2.2⟩, data := s.data } else none

def catText? (ps : Pieces TextBuf) (m : Nat) : Option (TextBuf m) :=
  let total := ps.foldl (fun a p => a + strUsed p) 0
  strDone m (foldFree (strStep m) ⟨Raw.zeros32 (m + 1), ByteArray.emptyWithCapacity (min total (2 ^ 31)), 0⟩ ps)

theorem strL_catText? {ps : Pieces TextBuf} {m : Nat} (hm : (m + 1) * 4 < USize.size) {b : TextBuf m}
    (h : catText? ps m = some b) : strL b = ps.flatMap (fun p => strL p.2) := by
  unfold catText? at h
  simp only [foldFree_eq] at h
  unfold strDone at h
  generalize min (_ : Nat) _ = cap at h
  have hw := foldl_inv (fun s l => s.offs.size = 0 ∨ StrOk m s l) (strStep m) (fun p => strL p.2)
    (strStep_ok hm) ps ⟨Raw.zeros32 (m + 1), ByteArray.emptyWithCapacity cap, 0⟩ []
    (.inr ⟨Buf.size_replicate _ _, by simp [size_emptyCap], rfl, Nat.zero_le _, by
      have := Raw.rd32_zeros (m + 1) 0 hm
      rw [Raw.rd32_eq _ _ (by rw [Raw.zeros32, Buf.size_replicate]; exact hm)] at this
      simp only [USize.toNat_zero] at this
      simp only [this]; rfl, fun i hi => by simp at hi⟩)
  rw [List.nil_append] at hw
  split at h
  · rename_i hc
    cases h
    rcases hw with hw | hw
    · have := hc.2.1.symm.trans hw
      exact absurd this (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m) (by decide)))
    · have hl := hw.len.trans hc.1
      apply List.ext_getElem
      · rw [hl]; simp [strL]
      · intro i h1 h2
        rw [← (hw.vals i h2).2]; simp [strL, TextBuf.load]; rfl
  · cases h

/-! ### O que se sabe dos bytes da junção -/

/-- Os bytes usados por uma peça. -/
def used {n : Nat} (b : TextBuf n) : ByteArray := b.data.extract (W32.read b.offsets.bytes 0).toNat (W32.read b.offsets.bytes n).toNat

def usedAll : Pieces TextBuf → ByteArray
  | [] => .empty
  | p :: ps => used p.2 ++ usedAll ps

theorem strStep_data {m : Nat} {s : StrSt} {p : (n : Nat) × TextBuf n} (h : (strStep m s p).offs.size ≠ 0) :
    s.offs.size ≠ 0 ∧ (strStep m s p).data = s.data ++ used p.2 := by
  unfold strStep at h ⊢
  simp only at h ⊢
  split at h
  · rename_i hc
    refine ⟨hc.1, ?_⟩
    rw [ite_eq_left hc]
    dsimp only
    rw [ByteArray.copySlice_eq_append, Nat.add_sub_cancel' hc.2.2.1]
    have e1 : s.data.extract 0 s.data.size = s.data := ByteArray.extract_zero_size
    have e2 : ∀ k, s.data.extract (s.data.size + k) s.data.data.size = ByteArray.empty := fun k =>
      ByteArray.extract_eq_empty_iff.mpr (by simp only [ByteArray.size_data]; omega)
    rw [e1, e2, ByteArray.append_empty]; rfl
  · exact absurd rfl h

theorem strFold_data {m : Nat} : ∀ (ps : Pieces TextBuf) (s : StrSt), (ps.foldl (strStep m) s).offs.size ≠ 0 →
    s.offs.size ≠ 0 ∧ (ps.foldl (strStep m) s).data = s.data ++ usedAll ps
  | [], s, h => ⟨h, by simp [usedAll]⟩
  | p :: ps, s, h => by
    obtain ⟨a, b⟩ := strFold_data ps _ h
    obtain ⟨c, d⟩ := strStep_data a
    refine ⟨c, ?_⟩
    rw [List.foldl_cons, b, d, usedAll, ByteArray.append_assoc]

theorem catText_data {ps : Pieces TextBuf} {m : Nat} {b : TextBuf m} (h : catText? ps m = some b) : usedAll ps = b.data := by
  unfold catText? at h
  simp only [foldFree_eq] at h
  unfold strDone at h
  split at h
  · rename_i hc
    cases h
    have := (strFold_data ps _ (hc.2.1 ▸ Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m) (by decide)))).2
    refine Eq.symm (this.trans ?_)
    exact ByteArray.empty_append
  · cases h

def factsAll : (ps : Pieces TextBuf) → TextFacts (usedAll ps)
  | [] => .ascii .empty
  | p :: ps => (p.2.facts.extract ..).append (factsAll ps)

/-- `catText?`, com o que se sabe das peças. Os fatos vêm antes da junção: assim ela é a última a usar as peças e libera cada uma ao copiar. -/
def catF? (ps : Pieces TextBuf) (m : Nat) : Option (TextBuf m) :=
  let f := factsAll ps
  match h : catText? ps m with
  | some b => some (b.withFacts (f.cast (catText_data h)))
  | none => none

theorem catF?_eq {ps : Pieces TextBuf} {m : Nat} {r : TextBuf m} (h : catF? ps m = some r) : ∃ b f, catText? ps m = some b ∧ r = b.withFacts f := by
  unfold catF? at h
  split at h
  · rename_i b hb; cases h; exact ⟨b, _, hb, rfl⟩
  · cases h

theorem strL_catF? {ps : Pieces TextBuf} {m : Nat} (hm : (m + 1) * 4 < USize.size) {b : TextBuf m}
    (h : catF? ps m = some b) : strL b = ps.flatMap (fun p => strL p.2) := by
  obtain ⟨r, f, hr, rfl⟩ := catF?_eq h
  exact (strL_catText? hm hr : strL r = _)

/-- As peças no layout Arrow, se todas estiverem nele. -/
def texts? : Pieces StrBuf → Option (Pieces TextBuf)
  | [] => some []
  | p :: ps => match p.2.text?, texts? ps with
    | some b, some bs => some (⟨p.1, b⟩ :: bs)
    | _, _ => none

theorem strL_texts? : ∀ {ps : Pieces StrBuf} {bs : Pieces TextBuf}, texts? ps = some bs →
    bs.flatMap (fun p => strL p.2) = ps.flatMap (fun p => List.ofFn p.2.load)
  | [], _, h => by cases h; rfl
  | p :: ps, _, h => by
    unfold texts? at h
    split at h
    · rename_i b bs hb hs
      cases h
      rw [List.flatMap_cons, List.flatMap_cons, strL_texts? hs]
      congr 1
      exact congrArg List.ofFn (funext (StrBuf.load_text? hb))
    · cases h

def catStr? (ps : Pieces StrBuf) (m : Nat) : Option (StrBuf m) :=
  match texts? ps with
  | some bs => (catF? bs m).map .plain
  | none => none

theorem strL_catStr? {ps : Pieces StrBuf} {m : Nat} (hm : (m + 1) * 4 < USize.size) {b : StrBuf m}
    (h : catStr? ps m = some b) : List.ofFn b.load = ps.flatMap (fun p => List.ofFn p.2.load) := by
  unfold catStr? at h
  split at h
  · rename_i bs hs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← strL_texts? hs]
    exact strL_catF? hm hr
  · cases h

instance : WordAppend UInt8 where
  left a b i h _ := by
    show W8.read _ _ = W8.read _ _
    have h : i * 1 + 1 ≤ a.size := h
    rw [read_append, if_pos (by omega)]
  right a b k i ha _ _ := by
    show W8.read _ _ = W8.read _ _
    have ha : a.size = k * 1 := ha
    rw [read_append, if_neg (by omega)]; congr 1; omega

/-! ## Colunas -/

theorem zipWith_flatMap {P α β γ : Type} (g : α → β → γ) (f : P → List α) (h : P → List β) (ps : List P)
    (hl : ∀ p, (f p).length = (h p).length) :
    List.zipWith g (ps.flatMap f) (ps.flatMap h) = ps.flatMap (fun p => List.zipWith g (f p) (h p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons, List.flatMap_cons, List.zipWith_append (hl p), ih, List.flatMap_cons]

def loadL (t : DType) {n : Nat} (s : t.Store n) : List t.Val := List.ofFn (t.load s)

/-- Junta os valores, sem olhar a validade. -/
def storeL? : (l : Layout) → Pieces l.Store → (m : Nat) → Option (l.Store m)
  | .bit, ps, m => catBits? ps (fun p => p.1) (fun p => Buf.bytes (α := UInt8) p.2) m
  | .w8, ps, m => cat? (α := UInt8) ps m
  | .w16, ps, m => cat? (α := UInt16) ps m
  | .w32, ps, m => cat? (α := UInt32) ps m
  | .w64, ps, m => cat? (α := UInt64) ps m
  | .str, ps, m => catStr? ps m

def store? (t : DType) (ps : Pieces t.Store) (m : Nat) : Option (t.Store m) := storeL? t.layout ps m

theorem loadL_storeL? {l : Layout} {ps : Pieces l.Store} {m : Nat} (hm : m * 8 < USize.size) {s : l.Store m}
    (h : storeL? l ps m = some s) : List.ofFn (l.load s) = ps.flatMap (fun p => List.ofFn (l.load p.2)) := by
  cases l
  case bit =>
    exact bitL_catBits? (fun p : (n : Nat) × Bitmap n => bitL p.2) (fun p => by simp [bitL]) (fun p => bits_bitL p.2) h
  case str => exact strL_catStr? (by have := USize.le_size; omega) h
  all_goals exact bufL_cat? h

theorem loadL_store? {t : DType} {ps : Pieces t.Store} {m : Nat} (hm : m * 8 < USize.size) {s : t.Store m}
    (h : store? t ps m = some s) : loadL t s = ps.flatMap (fun p => loadL t p.2) := by
  have e : ∀ {n} (s : t.Store n), loadL t s = (List.ofFn (t.layout.load s)).map t.ofRaw := fun s => by
    rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun i => t.load_eq s i)
  simp only [e]
  rw [loadL_storeL? hm h, List.map_flatMap]

end Cat

namespace Column
variable {t : DType}

/-- Os valores da coluna, em lista (só para as especificações). -/
def toL {n : Nat} (c : Column t n) : List (Option t.Val) := List.ofFn c.get

@[simp] theorem length_toL {n : Nat} (c : Column t n) : c.toL.length = n := by simp [toL]

/-- Bitmap de validade em bytes; todo ligado quando a coluna não tem bitmap. -/
def validBytes {n : Nat} (c : Column t n) : ByteArray :=
  match c.valid with
  | none => ByteArray.replicate ((n + 7) / 8) 0xFF
  | some v => v.bytes

theorem bits_validBytes {n : Nat} (c : Column t n) : Cat.Bits c.validBytes (List.ofFn c.validAt) := by
  unfold validBytes
  split
  · rename_i h
    refine ⟨by rw [Buf.size_replicate]; simp, fun i hi => ?_⟩
    have hi' : i < n := by simpa using hi
    have : W8.read (ByteArray.replicate ((n + 7) / 8) 0xFF) (i / 8) = 0xFF := by
      unfold W8.read
      rw [dite_eq_left (by rw [Buf.size_replicate]; omega)]
      exact Raw.getElem_replicate _ _ _ _
    have h8 : ∀ k : Fin 8, bit8 0xFF k.val = true := by decide
    rw [Cat.bit, this, h8 ⟨i % 8, by omega⟩]
    simp [validAt, h]
  · rename_i v h
    have e : List.ofFn c.validAt = Cat.bitL v := by
      unfold Cat.bitL; congr 1; funext i; simp [validAt, h]
    rw [e]; exact Cat.bits_bitL v

theorem toL_eq {n : Nat} (c : Column t n) :
    c.toL = List.zipWith (fun d v => if v then some d else none) (Cat.loadL t c.data) (List.ofFn c.validAt) := by
  apply List.ext_getElem
  · simp [Cat.loadL]
  · intro i h1 h2; simp [toL, Cat.loadL, get_eq_validAt]

theorem toL_dense {n : Nat} (c : Column t n) (h : c.valid = none) : c.toL = (Cat.loadL t c.data).map some := by
  rw [Cat.loadL, List.map_ofFn, toL]; congr 1; funext i; simp [get, h]

/-- Junção por blocos; `none` quando alguma peça não serve (ver o topo do arquivo). O resultado só
tem bitmap de validade se alguma peça tiver. -/
def cat? (ps : Pieces (Column t)) (m : Nat) : Option (Column t m) :=
  match Cat.store? t (ps.map fun p => ⟨p.1, p.2.data⟩) m with
  | none => none
  | some data =>
    if ps.all (fun p => p.2.valid.isNone) then some { data, valid := none }
    else match Cat.catBits? ps (fun p => p.1) (fun p => p.2.validBytes) m with
      | none => none
      | some v => some { data, valid := some v }

theorem toL_cat? {ps : Pieces (Column t)} {m : Nat} (hm : m * 8 < USize.size) {c : Column t m}
    (h : cat? ps m = some c) : c.toL = ps.flatMap (fun p => p.2.toL) := by
  unfold cat? at h
  split at h
  · cases h
  rename_i data hd
  have hd := Cat.loadL_store? hm hd
  rw [List.flatMap_map] at hd
  split at h
  · rename_i ha
    cases h
    rw [toL_dense _ rfl, hd, List.map_flatMap]
    rw [List.all_eq_true] at ha
    simp only [List.flatMap]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact (toL_dense p.2 (Option.isNone_iff_eq_none.mp (ha p hp))).symm
  · split at h
    · cases h
    · rename_i v hv
      cases h
      have hv := Cat.bitL_catBits? (fun p : (n : Nat) × Column t n => List.ofFn p.2.validAt) (fun p => by simp)
        (fun p => bits_validBytes p.2) hv
      rw [toL_eq]
      show List.zipWith _ (Cat.loadL t data) (Cat.bitL v) = _
      rw [hd, hv, Cat.zipWith_flatMap _ _ _ _ (fun p => by simp [Cat.loadL])]
      simp only [toL_eq]

/-- Junção valor a valor, para as peças que `cat?` recusa. -/
def catSlow (ps : Pieces (Column t)) (m : Nat) (h : m * 8 < USize.size) : Column t m :=
  let vals : Array (Option t.Val) := ps.foldl (fun a p => a ++ Array.ofFn p.2.get) #[]
  .ofFn m (fun i => vals.getD i.val none) h

/-- As `m` primeiras linhas das colunas `ps`, uma depois da outra. -/
def cat (ps : Pieces (Column t)) (m : Nat) (h : m * 8 < USize.size) : Column t m :=
  match cat? ps m with
  | some c => c
  | none => catSlow ps m h

/-- **Especificação de `cat`**: a lista de valores é a concatenação das listas. -/
theorem toL_cat (ps : Pieces (Column t)) (m : Nat) (h : m * 8 < USize.size) (hm : m ≤ (ps.map (·.1)).sum) :
    (cat ps m h).toL = (ps.flatMap (fun p => p.2.toL)).take m := by
  have hlen : (ps.flatMap (fun p => p.2.toL)).length = (ps.map (·.1)).sum := by simp [List.length_flatMap]
  unfold cat
  split
  · rename_i c hc
    have e := toL_cat? h hc
    rw [← e, List.take_of_length_le (by simp)]
  · have hv := Cat.foldl_inv (fun (a : Array (Option t.Val)) l => a.toList = l) (fun a p => a ++ Array.ofFn p.2.get)
      (fun p : (n : Nat) × Column t n => p.2.toL) (fun a l p hi => by simp [hi, toL]) ps #[] [] rfl
    rw [List.nil_append] at hv
    unfold catSlow
    simp only
    generalize ps.foldl _ _ = vals at hv ⊢
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i h1 h2
      have hi : i < m := by simpa using h1
      have hc : t.canon = id := funext (DType.canon_id t)
      have hi2 : i < vals.size := by rw [← Array.length_toList, hv, hlen]; omega
      have hl : (Column.ofFn m (fun i => vals.getD i.val none) h).toL[i] = vals[i] := by
        simp [toL, hc, Array.getD, hi2]
      rw [hl, List.getElem_take]
      simp only [← hv, Array.getElem_toList]

end Column
end Tabulean
