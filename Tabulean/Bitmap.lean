import Tabulean.Buf

/-! Bitmap LSB-first, exatamente como o validity bitmap do Arrow:
o bit `i` é o bit `i % 8` do byte `i / 8`. -/

namespace Tabulean

namespace W8
@[inline] def read (a : ByteArray) (i : Nat) : UInt8 := if h : i < a.size then a[i] else 0
@[inline] def write (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray := a.set! i v

theorem read_write_self (a : ByteArray) (i : Nat) (v : UInt8)
    (h1 : (i + 1) * 1 ≤ a.size) (_ : a.size < USize.size) : read (write a i v) i = v := by
  unfold read write
  rw [dif_pos (by simp; omega)]
  exact ByteArray.getElem_set!_self a i v (by omega)

theorem read_write_ne (a : ByteArray) (i j : Nat) (v : UInt8) (hij : i ≠ j) :
    read (write a i v) j = read a j := by
  unfold read write
  by_cases hj : j < a.size
  · rw [dif_pos (by simp; omega), dif_pos hj]
    exact ByteArray.getElem_set!_ne a i j v hij _
  · rw [dif_neg (by simp; omega), dif_neg hj]

@[inline] def uread (a : ByteArray) (i : USize) (h : i.toNat * 1 + 1 ≤ a.size ∧ a.size < USize.size) : UInt8 :=
  a.uget i (by omega)
@[inline] def uwrite (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat * 1 + 1 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.uset i v (by omega)

theorem uread_eq (a : ByteArray) (i : USize) (h) : uread a i h = read a i.toNat := by
  unfold uread read; rw [dif_pos (by omega)]; cases a; rfl

theorem uwrite_eq (a : ByteArray) (i : USize) (v : UInt8) (h) : uwrite a i v h = write a i.toNat v := by
  unfold uwrite write; cases a with
  | mk bs =>
    simp only [ByteArray.uset, ByteArray.set!, Array.uset, Array.set!, Array.setIfInBounds]
    rw [dif_pos (by simp [ByteArray.size] at h; omega)]
end W8

instance : Word UInt8 where
  width := 1
  width_pos := by decide
  zero := 0
  read := W8.read
  write := W8.write
  size_write a i v := ByteArray.size_set! a i v
  read_write_self := W8.read_write_self
  read_write_ne := W8.read_write_ne
  uread := W8.uread
  uwrite := W8.uwrite
  uread_eq := W8.uread_eq
  uwrite_eq := W8.uwrite_eq

@[inline] def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  b0.toUInt8 ||| (b1.toUInt8 <<< 1) ||| (b2.toUInt8 <<< 2) ||| (b3.toUInt8 <<< 3) |||
  (b4.toUInt8 <<< 4) ||| (b5.toUInt8 <<< 5) ||| (b6.toUInt8 <<< 6) ||| (b7.toUInt8 <<< 7)

@[inline] def bit8 (x : UInt8) (r : Nat) : Bool := (x >>> r.toUInt8) &&& 1 != 0

set_option maxRecDepth 100000 in
theorem bit8_pack8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ r : Fin 8,
    bit8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7) r = [b0, b1, b2, b3, b4, b5, b6, b7][r.val]'(by simp) := by decide

abbrev Bitmap (n : Nat) := Buf UInt8 ((n + 7) / 8)

namespace Bitmap

@[inline] def get {n : Nat} (b : Bitmap n) (i : Fin n) : Bool :=
  bit8 (Buf.get b ⟨i.val / 8, by omega⟩) (i.val % 8)

@[inline] def ext {n : Nat} (f : Fin n → Bool) (j : Nat) : Bool := if h : j < n then f ⟨j, h⟩ else false

@[inline] def ofFn (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) : Bitmap n :=
  Buf.ofFn ((n + 7) / 8) (fun q =>
    let j := 8 * q.val
    pack8 (ext f j) (ext f (j+1)) (ext f (j+2)) (ext f (j+3))
          (ext f (j+4)) (ext f (j+5)) (ext f (j+6)) (ext f (j+7)))
    (by show (n + 7) / 8 * 1 < USize.size; omega)

theorem list8_get (g : Nat → Bool) (q r : Nat) (hr : r < 8) :
    [g q, g (q+1), g (q+2), g (q+3), g (q+4), g (q+5), g (q+6), g (q+7)][r]'(by simp; omega) = g (q + r) := by
  match r, hr with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
  | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

@[simp] theorem get_ofFn (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) (i : Fin n) :
    (ofFn n f h).get i = f i := by
  simp only [get, ofFn, Buf.get_ofFn]
  have := bit8_pack8 (ext f (8 * (i.val / 8))) (ext f (8 * (i.val / 8) + 1)) (ext f (8 * (i.val / 8) + 2))
    (ext f (8 * (i.val / 8) + 3)) (ext f (8 * (i.val / 8) + 4)) (ext f (8 * (i.val / 8) + 5))
    (ext f (8 * (i.val / 8) + 6)) (ext f (8 * (i.val / 8) + 7)) ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  simp only at this
  rw [this, list8_get (ext f) _ _ (Nat.mod_lt _ (by decide))]
  rw [Nat.div_add_mod]
  simp [ext, i.isLt]

@[inline] def gather {n m : Nat} (b : Bitmap n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : Bitmap m :=
  ofFn m (fun i => b.get (idx i)) h

@[simp] theorem get_gather {n m : Nat} (b : Bitmap n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    (b.gather idx h).get i = b.get (idx i) := by simp [gather]

/-- Quantidade de bits ligados (para contagem de nulos/linhas selecionadas). -/
def popcount {n : Nat} (b : Bitmap n) : Nat := Id.run do
  let mut c := 0
  for h : i in [0:n] do
    if b.get ⟨i, h.upper⟩ then c := c + 1
  return c

end Bitmap
end Tabulean
