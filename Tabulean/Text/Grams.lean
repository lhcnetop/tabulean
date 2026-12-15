import Tabulean.Text.TrigramSort
import Tabulean.Text.LevLoop

/-! # Contagem de trigramas num rascunho

Cada texto ganha uma tabela: 4096 cabeças e até 4096 entradas. A entrada `j` guarda o código do trigrama `j` e a entrada anterior com a
mesma cabeça (`slot`), contada de 1, com 0 para "nenhuma". Contar um código é seguir essa lista (`walk`), que quase sempre tem zero ou
um elemento. Cada trigrama é contado quando entra, e as somas ficam em cinco palavras no fim do rascunho; no fim da linha só as
cabeças usadas são zeradas (`wipe`).

Nas provas, `r` é a lista dos códigos já postos, do mais novo para o mais velho. -/

namespace Tabulean.Text
open Utf8

/-- A cabeça de um código. -/
@[inline] def slot (x : UInt64) : USize := ((x * 0x9E3779B97F4A7C15) >>> 52).toUSize

theorem slot_lt (x : UInt64) : (slot x).toNat < 4096 := by
  unfold slot
  generalize x * 0x9E3779B97F4A7C15 = y
  have e : (y >>> 52).toNat = y.toNat / 2 ^ 52 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have := y.toNat_lt
  rw [UInt64.toNat_toUSize, e]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- O rascunho: duas tabelas de `4096 + 2 · 4096` palavras e cinco para os contadores. -/
abbrev Pad := {t : ByteArray // t.size = 24581 * 8}

theorem usz (n : Nat) (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := toNat_ofNat_lt (small n h)

theorem Pad.ix (t : Pad) {i : USize} (h : i.toNat < 24581) : i.toNat * 8 + 8 ≤ t.1.size ∧ t.1.size < USize.size := by
  rw [t.2]; exact ⟨by omega, small _ (by decide)⟩

@[inline] def Pad.rd (t : Pad) (i : USize) (h : i.toNat < 24581) : UInt64 := W64.uread t.1 i (t.ix h)
@[inline] def Pad.wr (t : Pad) (i : USize) (h : i.toNat < 24581) (v : UInt64) : Pad :=
  ⟨W64.uwrite t.1 i v (t.ix h), by rw [W64.uwrite_eq, W64.size_write]; exact t.2⟩

/-- A palavra `i`, para as provas. -/
def Pad.at (t : Pad) (i : Nat) : UInt64 := W64.read t.1 i

theorem Pad.rd_eq (t : Pad) (i : USize) (h) : t.rd i h = t.at i.toNat := W64.uread_eq ..

theorem Pad.at_wr (t : Pad) (i : USize) (h) (v : UInt64) (j : Nat) : (t.wr i h v).at j = if i.toNat = j then v else t.at j := by
  unfold Pad.at wr
  simp only [W64.uwrite_eq]
  split
  · rename_i e; subst e; exact W64.read_write_self _ _ _ (by have := t.ix h; omega) (t.ix h).2
  · rename_i e; exact W64.read_write_ne _ _ _ _ e

/-! ## A tabela de um texto -/

/-- A última entrada com a cabeça `h`, contada de 1; 0 se não há. -/
def top (h : Nat) : List UInt64 → Nat
  | [] => 0
  | x :: r => if (slot x).toNat = h then r.length + 1 else top h r

theorem top_le (h : Nat) (r : List UInt64) : top h r ≤ r.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons x r ih => simp only [top, List.length_cons]; split <;> omega

/-- As entradas da tabela que começa em `b` são os códigos `r`. -/
def Ent (t : Pad) (b : Nat) : List UInt64 → Prop
  | [] => True
  | x :: r => t.at (b + 4096 + 2 * r.length) = x ∧ t.at (b + 4096 + 2 * r.length + 1) = UInt64.ofNat (top (slot x).toNat r) ∧ Ent t b r

theorem Ent.congr {t t' : Pad} {b : Nat} {r : List UInt64} (h : Ent t b r) (e : ∀ i, b + 4096 ≤ i → i < b + 4096 + 2 * r.length → t'.at i = t.at i) : Ent t' b r := by
  induction r with
  | nil => trivial
  | cons x r ih =>
    simp only [List.length_cons] at e
    exact ⟨by rw [e _ (by omega) (by omega)]; exact h.1, by rw [e _ (by omega) (by omega)]; exact h.2.1, ih h.2.2 fun i h1 h2 => e i h1 (by omega)⟩

/-- A tabela em `b` tem os códigos `r`. -/
structure Tbl (t : Pad) (b : Nat) (r : List UInt64) : Prop where
  len : r.length ≤ 4096
  head : ∀ h, h < 4096 → t.at (b + h) = UInt64.ofNat (top h r)
  ent : Ent t b r

/-- A posição da entrada `j`. -/
@[inline] def entry (b : USize) (j : UInt64) : USize := b + 4096 + j.toUSize * 2

theorem entry_toNat {b : USize} {j : UInt64} (hb : b.toNat ≤ 12288) (hj : j < 4096) : (entry b j).toNat = b.toNat + 4096 + 2 * j.toNat := by
  have hj : j.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp hj
  have hs := small (2 ^ 31) (by decide)
  have e1 : (4096 : USize).toNat = 4096 := usz _ (by decide)
  have e2 : (2 : USize).toNat = 2 := usz _ (by decide)
  have e3 : j.toUSize.toNat = j.toNat := by rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (small _ (by omega))
  have e4 : (j.toUSize * 2).toNat = 2 * j.toNat := by
    rw [USize.toNat_mul, e2, e3, Nat.mod_eq_of_lt (by show _ < USize.size; omega), Nat.mul_comm]
  unfold entry
  rw [usize_toNat_add_lt _ _ (by rw [usize_toNat_add_lt _ _ (by omega)]; omega), usize_toNat_add_lt _ _ (by omega), e1, e4]

theorem one_toNat : (1 : USize).toNat = 1 := usz _ (by decide)

theorem entry_succ {b : USize} {j : UInt64} (hb : b.toNat ≤ 12288) (hj : j < 4096) : (entry b j + 1).toNat = b.toNat + 4096 + 2 * j.toNat + 1 := by
  have e := entry_toNat hb hj
  have : j.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp hj
  have hs := small (2 ^ 31) (by decide)
  rw [usize_toNat_add_lt _ _ (by rw [one_toNat]; omega), one_toNat, e]

/-- `n` mais quantas vezes `x` está na lista que começa na entrada `e`. -/
def walk (t : Pad) (b : USize) (hb : b.toNat ≤ 12288) (x e n : UInt64) : UInt64 :=
  let j := e - 1
  if hj : j < 4096 then
    have : j.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp hj
    let n := if t.rd (entry b j) (by rw [entry_toNat hb hj]; omega) == x then n + 1 else n
    let p := t.rd (entry b j + 1) (by rw [entry_succ hb hj]; omega)
    if h : p < e then walk t b hb x p n else n
  else n
termination_by e.toNat
decreasing_by exact UInt64.lt_iff_toNat_lt.mp h

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' h

/-- **`walk` conta.** -/
theorem walk_ok (t : Pad) (b : USize) (hb : b.toNat ≤ 12288) (x n : UInt64) (r : List UInt64) (h : Ent t b.toNat r) (hl : r.length ≤ 4096) :
    walk t b hb x (UInt64.ofNat (top (slot x).toNat r)) n = n + UInt64.ofNat (r.count x) := by
  induction r generalizing n with
  | nil =>
    have : ¬ ((0 : UInt64) - 1 < 4096) := by decide
    unfold walk
    simp only [top, show UInt64.ofNat 0 = 0 from rfl, this, dite_false, List.count_nil, UInt64.add_zero]
  | cons y r ih =>
    simp only [List.length_cons] at hl
    obtain ⟨h1, h2, h3⟩ := h
    simp only [top]
    split
    · rename_i hy
      have hj : UInt64.ofNat (r.length + 1) - 1 = UInt64.ofNat r.length := by rw [UInt64.ofNat_add]; simp
      have hn : (UInt64.ofNat r.length).toNat = r.length := ofNat_toNat (by omega)
      have hlt : UInt64.ofNat r.length < 4096 := by rw [UInt64.lt_iff_toNat_lt, hn]; show _ < 4096; omega
      have hp := top_le (slot y).toNat r
      have hpl : UInt64.ofNat (top (slot y).toNat r) < UInt64.ofNat (r.length + 1) := by
        rw [UInt64.lt_iff_toNat_lt, ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega
      unfold walk
      simp only [hj, hlt, dite_true, Pad.rd_eq, entry_toNat hb hlt, entry_succ hb hlt, hn, h1, h2, hpl]
      rw [hy, ih _ h3 (by omega), List.count_cons]
      by_cases e : y = x
      · subst e; simp [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm]
      · simp [e]
    · rename_i hy
      have : y ≠ x := fun e => hy (by rw [e])
      rw [ih _ h3 (by omega), List.count_cons]; simp [this]

/-- `walk` a partir de 0, sem a chamada se a lista é vazia, o caso mais comum. -/
@[inline] def tally (t : Pad) (b : USize) (hb : b.toNat ≤ 12288) (x e : UInt64) : UInt64 := if e == 0 then 0 else walk t b hb x e 0

theorem tally_eq (t : Pad) (b : USize) (hb) (x e : UInt64) : tally t b hb x e = walk t b hb x e 0 := by
  unfold tally
  split
  · rename_i h
    have h := eq_of_beq h
    have : ¬ ((0 : UInt64) - 1 < 4096) := by decide
    subst h; unfold walk
    simp only [this, dite_false]
  · rfl

/-- Põe na tabela o código `x`, o de número `i`, cuja cabeça guardava `e`. -/
@[inline] def push (t : Pad) (b : USize) (hb : b.toNat ≤ 12288) (x i e : UInt64) (hi : i < 4096) : Pad :=
  have : i.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp hi
  have hs := slot_lt x
  have hz := small (2 ^ 31) (by decide)
  ((t.wr (entry b i) (by rw [entry_toNat hb hi]; omega) x).wr (entry b i + 1) (by rw [entry_succ hb hi]; omega) e).wr (b + slot x)
    (by rw [usize_toNat_add_lt _ _ (by omega)]; omega) (i + 1)

theorem head_toNat {b : USize} (hb : b.toNat ≤ 12288) (x : UInt64) : (b + slot x).toNat = b.toNat + (slot x).toNat := by
  have hs := slot_lt x
  have hz := small (2 ^ 31) (by decide)
  rw [usize_toNat_add_lt _ _ (by omega)]

theorem push_ok {t : Pad} {b : USize} {hb : b.toNat ≤ 12288} {x : UInt64} {r : List UInt64} (h : Tbl t b.toNat r) (hl : r.length < 4096) {hi} :
    Tbl (push t b hb x (UInt64.ofNat r.length) (UInt64.ofNat (top (slot x).toNat r)) hi) b.toNat (x :: r) ∧
    ∀ i, i < b.toNat ∨ b.toNat + 12288 ≤ i → (push t b hb x (UInt64.ofNat r.length) (UInt64.ofNat (top (slot x).toNat r)) hi).at i = t.at i := by
  have hs := slot_lt x
  have hn : (UInt64.ofNat r.length).toNat = r.length := ofNat_toNat (by omega)
  have key : ∀ i, (push t b hb x (UInt64.ofNat r.length) (UInt64.ofNat (top (slot x).toNat r)) hi).at i =
      if b.toNat + (slot x).toNat = i then UInt64.ofNat (r.length + 1) else
      if b.toNat + 4096 + 2 * r.length + 1 = i then UInt64.ofNat (top (slot x).toNat r) else
      if b.toNat + 4096 + 2 * r.length = i then x else t.at i := by
    intro i
    unfold push
    simp only [Pad.at_wr, entry_toNat hb hi, entry_succ hb hi, head_toNat hb, hn]
    rw [UInt64.ofNat_add]; rfl
  refine ⟨⟨by simp only [List.length_cons]; omega, fun k hk => ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · rw [key]
    simp only [top]
    by_cases e : (slot x).toNat = k
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e]; exact h.head k hk
  · rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [key, ite_eq_right (by omega), ite_eq_left rfl]
  · refine h.ent.congr fun i h1 h2 => ?_
    rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Zera as cabeças das entradas antes de `n`. -/
def wipe (t : Pad) (b : USize) (hb : b.toNat ≤ 12288) (n : UInt64) : Pad :=
  let j := n - 1
  if hj : j < 4096 ∧ j < n then
    have : j.toNat < 4096 := UInt64.lt_iff_toNat_lt.mp hj.1
    let x := t.rd (entry b j) (by rw [entry_toNat hb hj.1]; omega)
    wipe (t.wr (b + slot x) (by rw [head_toNat hb]; have := slot_lt x; omega) 0) b hb j
  else t
termination_by n.toNat
decreasing_by exact UInt64.lt_iff_toNat_lt.mp hj.2

theorem wipe_ok {t : Pad} {b : USize} {hb : b.toNat ≤ 12288} {r : List UInt64} (h : Ent t b.toNat r) (hl : r.length ≤ 4096)
    (h0 : ∀ k, k < 4096 → t.at (b.toNat + k) = 0 ∨ ∃ y ∈ r, (slot y).toNat = k) :
    (∀ k, k < 4096 → (wipe t b hb (UInt64.ofNat r.length)).at (b.toNat + k) = 0) ∧
    ∀ i, i < b.toNat ∨ b.toNat + 4096 ≤ i → (wipe t b hb (UInt64.ofNat r.length)).at i = t.at i := by
  induction r generalizing t with
  | nil =>
    have : ¬ ((0 : UInt64) - 1 < 4096 ∧ (0 : UInt64) - 1 < 0) := by decide
    unfold wipe
    simp only [List.length_nil, show UInt64.ofNat 0 = 0 from rfl, this, dite_false]
    exact ⟨fun k hk => by simpa using h0 k hk, fun _ _ => trivial⟩
  | cons x r ih =>
    simp only [List.length_cons] at hl
    have hs := slot_lt x
    have hj : UInt64.ofNat (r.length + 1) - 1 = UInt64.ofNat r.length := by rw [UInt64.ofNat_add]; simp
    have hn : (UInt64.ofNat r.length).toNat = r.length := ofNat_toNat (by omega)
    have hlt : UInt64.ofNat r.length < 4096 := by rw [UInt64.lt_iff_toNat_lt, hn]; show _ < 4096; omega
    have hlt2 : UInt64.ofNat r.length < UInt64.ofNat (r.length + 1) := by rw [UInt64.lt_iff_toNat_lt, hn, ofNat_toNat (by omega)]; omega
    unfold wipe
    simp only [List.length_cons, hj, hlt, hlt2, and_self, dite_true, Pad.rd_eq, entry_toNat hb hlt, hn, h.1]
    have key := ih (t := t.wr (b + slot x) (by rw [head_toNat hb]; omega) 0)
      (h.2.2.congr fun i h1 h2 => by rw [Pad.at_wr, head_toNat hb, ite_eq_right (by omega)]) (by omega) (fun k hk => by
        rw [Pad.at_wr, head_toNat hb]
        by_cases e : (slot x).toNat = k
        · exact .inl (by rw [ite_eq_left (by omega)])
        · rw [ite_eq_right (by omega)]
          rcases h0 k hk with q | ⟨y, hy, q⟩
          · exact .inl q
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact absurd q e
            · exact .inr ⟨y, hy, q⟩)
    refine ⟨key.1, fun i hi => ?_⟩
    rw [key.2 i hi, Pad.at_wr, head_toNat hb, ite_eq_right (by omega)]

theorem top_mem {k : Nat} {r : List UInt64} (h : ¬ ∃ y ∈ r, (slot y).toNat = k) : top k r = 0 := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    simp only [top]
    rw [ite_eq_right fun e => h ⟨x, List.mem_cons_self .., e⟩]
    exact ih fun ⟨y, hy, e⟩ => h ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-! ## As somas -/

/-- O que se soma quando entra um trigrama: no primeiro texto, dado quantas vezes ele já estava lá; no segundo, dado quantas vezes já
estava no segundo e quantas está no primeiro. -/
structure Acc where
  a : UInt64 → UInt64
  b : UInt64 → UInt64
  ab : UInt64 → UInt64 → UInt64

def Acc.sumA (f : UInt64 → UInt64) : List UInt64 → UInt64
  | [] => 0
  | x :: r => sumA f r + f (UInt64.ofNat (r.count x))

def Acc.sumAB (f : UInt64 → UInt64 → UInt64) (u : List UInt64) : List UInt64 → UInt64
  | [] => 0
  | x :: r => sumAB f u r + f (UInt64.ofNat (r.count x)) (UInt64.ofNat (u.count x))

/-- O estado do rascunho com os códigos `u` no primeiro texto e `v` no segundo. -/
structure State (A : Acc) (t : Pad) (u v : List UInt64) : Prop where
  ta : Tbl t 0 u
  tb : Tbl t 12288 v
  na : t.at 24576 = UInt64.ofNat u.length
  nb : t.at 24577 = UInt64.ofNat v.length
  sa : t.at 24578 = Acc.sumA A.a u
  sb : t.at 24579 = Acc.sumA A.b v
  sab : t.at 24580 = Acc.sumAB A.ab u v

theorem Tbl.frame {t t' : Pad} {b : Nat} {r : List UInt64} (h : Tbl t b r) (e : ∀ i, b ≤ i → i < b + 12288 → t'.at i = t.at i) : Tbl t' b r := by
  have := h.len
  exact ⟨h.len, fun k hk => by rw [e _ (by omega) (by omega)]; exact h.head k hk, h.ent.congr fun i h1 h2 => e i (by omega) (by omega)⟩

@[inline] def Pad.word (t : Pad) (k : USize) (h : k.toNat < 24581) : UInt64 := t.rd k h

theorem k0 : (24576 : USize).toNat = 24576 := usz _ (by decide)
theorem k1 : (24577 : USize).toNat = 24577 := usz _ (by decide)
theorem k2 : (24578 : USize).toNat = 24578 := usz _ (by decide)
theorem k3 : (24579 : USize).toNat = 24579 := usz _ (by decide)
theorem k4 : (24580 : USize).toNat = 24580 := usz _ (by decide)
theorem k4096 : (4096 : USize).toNat = 4096 := usz _ (by decide)
theorem kb : (12288 : USize).toNat = 12288 := usz _ (by decide)
theorem kz : (0 : USize).toNat = 0 := by simp

/-- Entra um trigrama do primeiro texto. -/
@[inline] def stepA (A : Acc) (t : Pad) (x : UInt64) : Pad :=
  let i := t.rd 24576 (by rw [k0]; decide)
  if hi : i < 4096 then
    let e := t.rd (0 + slot x) (by rw [head_toNat (by rw [kz]; decide), kz]; have := slot_lt x; omega)
    let c := tally t 0 (by rw [kz]; decide) x e
    let s := t.rd 24578 (by rw [k2]; decide)
    ((push t 0 (by rw [kz]; decide) x i e hi).wr 24576 (by rw [k0]; decide) (i + 1)).wr 24578 (by rw [k2]; decide) (s + A.a c)
  else t

/-- Entra um trigrama do segundo. -/
@[inline] def stepB (A : Acc) (t : Pad) (x : UInt64) : Pad :=
  let i := t.rd 24577 (by rw [k1]; decide)
  if hi : i < 4096 then
    let ea := t.rd (0 + slot x) (by rw [head_toNat (by rw [kz]; decide), kz]; have := slot_lt x; omega)
    let ca := tally t 0 (by rw [kz]; decide) x ea
    let e := t.rd (12288 + slot x) (by rw [head_toNat (by rw [kb]; decide), kb]; have := slot_lt x; omega)
    let c := tally t 12288 (by rw [kb]; decide) x e
    let s := t.rd 24579 (by rw [k3]; decide)
    let s' := t.rd 24580 (by rw [k4]; decide)
    (((push t 12288 (by rw [kb]; decide) x i e hi).wr 24577 (by rw [k1]; decide) (i + 1)).wr 24579 (by rw [k3]; decide) (s + A.b c)).wr 24580
      (by rw [k4]; decide) (s' + A.ab c ca)
  else t

theorem stepA_ok {A : Acc} {t : Pad} {u : List UInt64} (h : State A t u []) (x : UInt64) (hl : u.length < 4096) : State A (stepA A t x) (x :: u) [] := by
  have hn : (UInt64.ofNat u.length).toNat = u.length := ofNat_toNat (by omega)
  have hlt : UInt64.ofNat u.length < 4096 := by rw [UInt64.lt_iff_toNat_lt, hn]; show _ < 4096; omega
  have hb : (0 : USize).toNat ≤ 12288 := by rw [kz]; decide
  have hs := slot_lt x
  have hh := h.ta.head _ hs
  have hw := walk_ok t 0 hb x 0 u (by rw [kz]; exact h.ta.ent) h.ta.len
  have ta : Tbl t (0 : USize).toNat u := by rw [kz]; exact h.ta
  obtain ⟨p1, p2⟩ := push_ok (hb := hb) (x := x) ta hl (hi := hlt)
  rw [kz] at p1 p2
  have e : stepA A t x = ((push t 0 hb x (UInt64.ofNat u.length) (UInt64.ofNat (top (slot x).toNat u)) hlt).wr 24576 (by rw [k0]; decide) (UInt64.ofNat u.length + 1)).wr
      24578 (by rw [k2]; decide) (Acc.sumA A.a u + A.a (UInt64.ofNat (u.count x))) := by
    unfold stepA
    simp only [tally_eq, Pad.rd_eq, k0, k2, head_toNat hb, kz, h.na, hh, h.sa, hlt, dite_true, hw, UInt64.zero_add]
  rw [e]
  refine ⟨p1.frame fun i h1 h2 => ?_, h.tb.frame fun i h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Pad.at_wr, k0, k2]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left trivial, List.length_cons, UInt64.ofNat_add]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]; exact h.nb
  · rw [ite_eq_left trivial]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]; exact h.sb
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]; exact h.sab

theorem stepB_ok {A : Acc} {t : Pad} {u v : List UInt64} (h : State A t u v) (x : UInt64) (hl : v.length < 4096) : State A (stepB A t x) u (x :: v) := by
  have hn : (UInt64.ofNat v.length).toNat = v.length := ofNat_toNat (by omega)
  have hlt : UInt64.ofNat v.length < 4096 := by rw [UInt64.lt_iff_toNat_lt, hn]; show _ < 4096; omega
  have hb0 : (0 : USize).toNat ≤ 12288 := by rw [kz]; decide
  have hb : (12288 : USize).toNat ≤ 12288 := by rw [kb]; decide
  have hs := slot_lt x
  have hha := h.ta.head _ hs
  have hhb := h.tb.head _ hs
  have hwa := walk_ok t 0 hb0 x 0 u (by rw [kz]; exact h.ta.ent) h.ta.len
  have hwb := walk_ok t 12288 hb x 0 v (by rw [kb]; exact h.tb.ent) h.tb.len
  have tb : Tbl t (12288 : USize).toNat v := by rw [kb]; exact h.tb
  obtain ⟨p1, p2⟩ := push_ok (hb := hb) (x := x) tb hl (hi := hlt)
  rw [kb] at p1 p2
  have e : stepB A t x = (((push t 12288 hb x (UInt64.ofNat v.length) (UInt64.ofNat (top (slot x).toNat v)) hlt).wr 24577 (by rw [k1]; decide) (UInt64.ofNat v.length + 1)).wr
      24579 (by rw [k3]; decide) (Acc.sumA A.b v + A.b (UInt64.ofNat (v.count x)))).wr 24580 (by rw [k4]; decide)
        (Acc.sumAB A.ab u v + A.ab (UInt64.ofNat (v.count x)) (UInt64.ofNat (u.count x))) := by
    unfold stepB
    simp only [tally_eq, Pad.rd_eq, k1, k3, k4, head_toNat hb, head_toNat hb0, kz, kb, h.nb, hha, hhb, h.sb, h.sab, hlt, dite_true, hwa, hwb, UInt64.zero_add]
  rw [e]
  refine ⟨h.ta.frame fun i h1 h2 => ?_, p1.frame fun i h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Pad.at_wr, k1, k3, k4]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]; exact h.na
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial, List.length_cons, UInt64.ofNat_add]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), p2 _ (by omega)]; exact h.sa
  · rw [ite_eq_right (by omega), ite_eq_left trivial]; rfl
  · rw [ite_eq_left trivial]; rfl

theorem foldA_ok {A : Acc} (l : List UInt64) {t : Pad} {u : List UInt64} (h : State A t u []) (hl : u.length + l.length ≤ 4096) :
    State A (l.foldl (stepA A) t) (l.reverse ++ u) [] := by
  induction l generalizing t u with
  | nil => exact h
  | cons x l ih =>
    simp only [List.length_cons] at hl
    simpa using ih (stepA_ok h x (by omega)) (by simp only [List.length_cons]; omega)

theorem foldB_ok {A : Acc} (l : List UInt64) {t : Pad} {u v : List UInt64} (h : State A t u v) (hl : v.length + l.length ≤ 4096) :
    State A (l.foldl (stepB A) t) u (l.reverse ++ v) := by
  induction l generalizing t v with
  | nil => exact h
  | cons x l ih =>
    simp only [List.length_cons] at hl
    simpa using ih (stepB_ok h x (by omega)) (by simp only [List.length_cons]; omega)

/-! ## De uma linha para a outra -/

/-- As cabeças e os contadores estão em zero. As somas podem ter qualquer valor: `start` as zera. -/
structure Pad.Zero (t : Pad) : Prop where
  ha : ∀ k, k < 4096 → t.at k = 0
  hb : ∀ k, k < 4096 → t.at (12288 + k) = 0
  na : t.at 24576 = 0
  nb : t.at 24577 = 0

def pad0 : Pad := ⟨ByteArray.replicate (24581 * 8) 0, Buf.size_replicate _ _⟩

theorem at_pad0 (i : Nat) : pad0.at i = 0 := by
  unfold Pad.at W64.read
  split
  · rename_i h
    have z : ∀ (i : Nat) (hi : i < pad0.1.size), pad0.1[i] = 0 := by
      intro i hi
      show (ByteArray.replicate _ 0).data[i] = 0
      simp [ByteArray.replicate]
    simp only [ByteArray.ugetUInt64LE, z]
    rfl
  · rfl

theorem pad0_zero : pad0.Zero := ⟨fun _ _ => at_pad0 _, fun _ _ => at_pad0 _, at_pad0 _, at_pad0 _⟩

@[inline] def start (t : Pad) : Pad :=
  ((t.wr 24578 (by rw [k2]; decide) 0).wr 24579 (by rw [k3]; decide) 0).wr 24580 (by rw [k4]; decide) 0

theorem start_ok {t : Pad} (h : t.Zero) (A : Acc) : State A (start t) [] [] := by
  have key : ∀ i, (start t).at i = if 24578 ≤ i ∧ i ≤ 24580 then 0 else t.at i := by
    intro i
    unfold start
    simp only [Pad.at_wr, k2, k3, k4]
    by_cases e1 : 24580 = i
    · rw [ite_eq_left e1, ite_eq_left (by omega)]
    by_cases e2 : 24579 = i
    · rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left (by omega)]
    by_cases e3 : 24578 = i
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left e3, ite_eq_left (by omega)]
    · rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right (by omega)]
  refine ⟨⟨by simp, fun k hk => ?_, trivial⟩, ⟨by simp, fun k hk => ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [key]
  · rw [ite_eq_right (by omega), Nat.zero_add]; exact h.ha k hk
  · rw [ite_eq_right (by omega)]; exact h.hb k hk
  · exact h.na
  · exact h.nb
  all_goals rfl

/-- Deixa as cabeças e os contadores em zero; as somas ficam. -/
def finish (t : Pad) : Pad :=
  let n := t.rd 24576 (by rw [k0]; decide)
  let m := t.rd 24577 (by rw [k1]; decide)
  ((wipe (wipe t 0 (by rw [kz]; decide) n) 12288 (by rw [kb]; decide) m).wr 24576 (by rw [k0]; decide) 0).wr 24577 (by rw [k1]; decide) 0

theorem finish_ok {A : Acc} {t : Pad} {u v : List UInt64} (h : State A t u v) :
    (finish t).Zero ∧ (finish t).at 24578 = Acc.sumA A.a u ∧ (finish t).at 24579 = Acc.sumA A.b v ∧ (finish t).at 24580 = Acc.sumAB A.ab u v := by
  have free : ∀ {b : Nat} {r : List UInt64}, Tbl t b r → ∀ k, k < 4096 → t.at (b + k) = 0 ∨ ∃ y ∈ r, (slot y).toNat = k := by
    intro b r h k hk
    by_cases q : ∃ y ∈ r, (slot y).toNat = k
    · exact .inr q
    · exact .inl (by rw [h.head k hk, top_mem q]; rfl)
  have hb0 : (0 : USize).toNat ≤ 12288 := by rw [kz]; decide
  have hb : (12288 : USize).toNat ≤ 12288 := by rw [kb]; decide
  obtain ⟨a1, a2⟩ := wipe_ok (hb := hb0) (r := u) (by rw [kz]; exact h.ta.ent) h.ta.len (by rw [kz]; exact free h.ta)
  rw [kz] at a1 a2
  have tb := h.tb.frame (t' := wipe t 0 hb0 (UInt64.ofNat u.length)) fun i h1 h2 => a2 i (by omega)
  obtain ⟨b1, b2⟩ := wipe_ok (t := wipe t 0 hb0 (UInt64.ofNat u.length)) (hb := hb) (r := v) (by rw [kb]; exact tb.ent) h.tb.len
    (by rw [kb]; intro k hk; rw [a2 _ (by omega)]; exact free h.tb k hk)
  rw [kb] at b1 b2
  have key : ∀ i, (finish t).at i = if 24577 = i then 0 else if 24576 = i then 0 else
      (wipe (wipe t 0 hb0 (UInt64.ofNat u.length)) 12288 hb (UInt64.ofNat v.length)).at i := by
    intro i
    unfold finish
    simp only [Pad.at_wr, k0, k1, Pad.rd_eq, h.na, h.nb]
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals rw [key]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), b2 _ (by omega)]; simpa using a1 k hk
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact b1 k hk
  · rfl
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), b2 _ (by omega), a2 _ (by omega)]; exact h.sa
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), b2 _ (by omega), a2 _ (by omega)]; exact h.sb
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), b2 _ (by omega), a2 _ (by omega)]; exact h.sab

theorem float_bits (x : Float) : Float.ofBits x.toBits = x := DType.canon_id .float64 x

end Tabulean.Text
