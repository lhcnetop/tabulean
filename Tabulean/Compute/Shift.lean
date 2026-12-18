import Tabulean.Compute.VecOps

/-! # Um trecho de uma coluna deslocada, por cópia de bytes

`Column.shiftWin c up down q len h` são as linhas `8 * q … 8 * q + len - 1` da coluna `c` deslocada: a linha `p` recebe a linha
`p + down - up` de `c`, e nulo se ela não existir. Os valores de largura fixa são copiados de uma vez (`ByteArray.copySlice`), e os
bits, um byte por vez. `get_shiftWin` é a especificação, para todo tipo de coluna. -/

namespace Tabulean

namespace Buf
variable {α : Type} [Word α]

theorem copySlice_append (d a : ByteArray) (lo len : Nat) : d.copySlice lo a a.size len false = a ++ d.extract lo (lo + len) := by
  ext1
  simp only [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract]
  rw [show a.size = a.data.size from rfl, Array.extract_size, Array.extract_eq_empty_of_le (as := a.data) (i := _ + _) (by omega), Array.append_empty]

/-- `a` zeros, as `m` palavras de `b` a partir de `s`, e `z` zeros. -/
def padded {N : Nat} (b : Buf α N) (a s m z : Nat) (hs : s + m ≤ N) (h : (a + m + z) * Word.width α < USize.size) : Buf α (a + m + z) :=
  let w := Word.width α
  let o0 := ByteArray.emptyWithCapacity ((a + m + z) * w)
  let o1 := if a = 0 then o0 else o0 ++ ByteArray.replicate (a * w) 0
  let o2 := b.bytes.copySlice (s * w) o1 o1.size (m * w) false
  let o := if z = 0 then o2 else o2 ++ ByteArray.replicate (z * w) 0
  have e : o.size = (a + m + z) * w := by
    have hb : (s + m) * w ≤ b.bytes.size := by rw [b.size_eq]; exact Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul] at hb
    simp only [o, o2, o1, o0]
    rw [copySlice_append]
    by_cases ha : a = 0 <;> by_cases hz : z = 0 <;>
      simp only [ha, hz, ite_true, ite_false, ByteArray.size_append, ByteArray.size_extract, size_replicate, Cat.size_emptyCap, Nat.add_mul, Nat.zero_mul] <;> omega
  ⟨o, e, by rw [e]; exact h⟩

theorem get_padded [Cat.WordAppend α] {N : Nat} (b : Buf α N) (a s m z : Nat) (hs : s + m ≤ N) (h) (j : Nat) (hj : j < m) :
    (b.padded a s m z hs h).get ⟨a + j, by omega⟩ = b.get ⟨s + j, by omega⟩ := by
  have hw : ∀ k, k ≤ a + m + z → k * Word.width α < USize.size := fun k hk => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) h
  let za : Buf α a := ⟨ByteArray.replicate (a * Word.width α) 0, size_replicate _ _, by rw [size_replicate]; exact hw _ (by omega)⟩
  let zz : Buf α z := ⟨ByteArray.replicate (z * Word.width α) 0, size_replicate _ _, by rw [size_replicate]; exact hw _ (by omega)⟩
  have r0 : ∀ {k : Nat} (x : ByteArray), k = 0 → x ++ ByteArray.replicate (k * Word.width α) 0 = x := by
    intro k x hk; subst hk; rw [Nat.zero_mul]; exact ByteArray.append_empty
  have e : (b.padded a s m z hs h).bytes = ByteArray.emptyWithCapacity ((a + m + z) * Word.width α) ++ za.bytes ++ (b.slice s m hs).bytes ++ zz.bytes := by
    simp only [padded]
    rw [copySlice_append]
    show _ = _ ++ ByteArray.replicate _ 0 ++ b.bytes.extract _ _ ++ ByteArray.replicate _ 0
    rw [Nat.add_mul s m]
    by_cases ha : a = 0 <;> by_cases hz : z = 0 <;> simp only [ha, hz, ite_true, ite_false] <;> simp only [r0]
  have W : Cat.Words (α := α) (b.padded a s m z hs h).bytes ([] ++ Cat.bufL za ++ Cat.bufL (b.slice s m hs) ++ Cat.bufL zz) := by
    rw [e]
    refine Cat.words_append _ (Cat.words_append _ (Cat.words_append _ ⟨?_, fun _ i hi => absurd hi (by simp)⟩))
    show 0 = 0 * _; rw [Nat.zero_mul]
  have := W.2 (b.padded a s m z hs h).lt_usize (a + j) (by simp [Cat.bufL]; omega)
  show Word.read _ _ = _
  rw [this, ← get_slice b s m hs ⟨j, hj⟩]
  simp [Cat.bufL, hj]

/-- As palavras `lo … lo + len - 1` do buffer deslocado. Onde não há origem, zero. -/
def shiftWin {N : Nat} (b : Buf α N) (up down lo len : Nat) (h : len * Word.width α < USize.size) : Buf α len :=
  let a := min len (up - (lo + down))
  let s := min (lo + a + down - up) N
  let m := min (len - a) (N - s)
  have e : a + m + (len - a - m) = len := by omega
  let r := b.padded a s m (len - a - m) (by omega) (by rw [e]; exact h)
  ⟨r.bytes, by rw [r.size_eq, e], r.lt_usize⟩

theorem get_shiftWin [Cat.WordAppend α] {N : Nat} (b : Buf α N) (up down lo len : Nat) (h) (i : Fin len)
    (hi : up ≤ lo + i.val + down ∧ lo + i.val + down - up < N) : (b.shiftWin up down lo len h).get i = b.get ⟨lo + i.val + down - up, hi.2⟩ := by
  have hl := i.isLt
  have e := get_padded b (min len (up - (lo + down))) (min (lo + min len (up - (lo + down)) + down - up) N)
    (min (len - min len (up - (lo + down))) (N - min (lo + min len (up - (lo + down)) + down - up) N))
    (len - min len (up - (lo + down)) - min (len - min len (up - (lo + down))) (N - min (lo + min len (up - (lo + down)) + down - up) N))
    (by omega) (by rw [show _ + _ + _ = len by omega]; exact h) (i.val - min len (up - (lo + down))) (by omega)
  have e1 : min len (up - (lo + down)) + (i.val - min len (up - (lo + down))) = i.val := by omega
  have e2 : min (lo + min len (up - (lo + down)) + down - up) N + (i.val - min len (up - (lo + down))) = lo + i.val + down - up := by omega
  simp only [get, e1, e2] at e ⊢
  exact e

end Buf

namespace Bitmap

theorem bit8_shift (x y : UInt8) (r j : Nat) (hr : r < 8) (hj : j < 8) :
    bit8 ((x <<< r.toUInt8) ||| (y >>> (7 - r).toUInt8 >>> 1)) j = if r ≤ j then bit8 x (j - r) else bit8 y (8 + j - r) := by
  have h1 : ∀ k : Fin 256, ∀ r j : Fin 8, bit8 (UInt8.ofNat k.val <<< r.val.toUInt8) j.val = (decide (r.val ≤ j.val) && bit8 (UInt8.ofNat k.val) (j.val - r.val)) := by
    decide +kernel
  have h2 : ∀ k : Fin 256, ∀ r j : Fin 8, bit8 (UInt8.ofNat k.val >>> (7 - r.val).toUInt8 >>> 1) j.val = (decide (j.val < r.val) && bit8 (UInt8.ofNat k.val) (8 + j.val - r.val)) := by
    decide +kernel
  have h1 := h1 ⟨x.toNat, x.toNat_lt⟩ ⟨r, hr⟩ ⟨j, hj⟩
  have h2 := h2 ⟨y.toNat, y.toNat_lt⟩ ⟨r, hr⟩ ⟨j, hj⟩
  simp only [UInt8.ofNat_toNat] at h1 h2
  rw [bit8_or _ _ _ hj, h1, h2]
  by_cases h : r ≤ j
  · simp [h, show ¬ j < r by omega]
  · simp [h, show j < r by omega]

theorem bit8_low (x : UInt8) (m j : Nat) (hm : m < 8) (h0 : 0 < m) (hj : j < 8) : bit8 (x &&& ((0xFF : UInt8) >>> (8 - m).toUInt8)) j = (bit8 x j && decide (j < m)) := by
  have h : ∀ m j : Fin 8, 0 < m.val → bit8 ((0xFF : UInt8) >>> (8 - m.val).toUInt8) j.val = decide (j.val < m.val) := by decide +kernel
  rw [bit8_and _ _ _ hj, h ⟨m, hm⟩ ⟨j, hj⟩ h0]

theorem bit8_full (j : Nat) (hj : j < 8) : bit8 0xFF j = true := by
  have h : ∀ j : Fin 8, bit8 0xFF j.val = true := by decide
  exact h ⟨j, hj⟩

theorem bit8_zero (j : Nat) (hj : j < 8) : bit8 0 j = false := by
  have h : ∀ j : Fin 8, bit8 0 j.val = false := by decide
  exact h ⟨j, hj⟩

/-- O byte `i` (sem bitmap, tudo ligado), com zero nas linhas de `N` em diante. -/
@[inline] def byteAt {N : Nat} (v : Option (Bitmap N)) (i : Nat) : UInt8 :=
  if h : 8 * i < N then
    let x := match v with | none => 0xFF | some b => Buf.get b ⟨i, by omega⟩
    if 8 * i + 8 ≤ N then x else x &&& ((0xFF : UInt8) >>> (8 - (N - 8 * i)).toUInt8)
  else 0

theorem bit8_byteAt {N : Nat} (v : Option (Bitmap N)) (i j : Nat) (hj : j < 8) :
    bit8 (byteAt v i) j = if h : 8 * i + j < N then vget v ⟨8 * i + j, h⟩ else false := by
  unfold byteAt
  by_cases h : 8 * i < N
  · rw [dite_eq_left h]
    have key : ∀ hb : 8 * i + j < N, bit8 (match v with | none => 0xFF | some b => Buf.get b ⟨i, by omega⟩) j = vget v ⟨8 * i + j, hb⟩ := by
      intro hb
      cases v with
      | none => exact bit8_full j hj
      | some b =>
        show _ = bit8 (Buf.get b ⟨(8 * i + j) / 8, _⟩) ((8 * i + j) % 8)
        congr 1
        · show Buf.get b _ = Buf.get b _
          congr 1; apply Fin.ext; show i = (8 * i + j) / 8; omega
        · omega
    simp only
    by_cases h8 : 8 * i + 8 ≤ N
    · have hb : 8 * i + j < N := by omega
      rw [ite_eq_left h8, dite_eq_left hb]; exact key hb
    · rw [ite_eq_right h8, bit8_low _ _ _ (by omega) (by omega) hj]
      by_cases hb : 8 * i + j < N
      · rw [dite_eq_left hb, key hb, decide_eq_true (show j < N - 8 * i by omega), Bool.and_true]
      · rw [dite_eq_right hb, decide_eq_false (show ¬ j < N - 8 * i by omega), Bool.and_false]
  · rw [dite_eq_right h, dite_eq_right (by omega)]; exact bit8_zero j hj

/-- Um byte do bitmap deslocado de `8 * (add - sub) - r` bits: junta dois bytes vizinhos da origem. -/
@[inline] def shiftByte {N : Nat} (v : Option (Bitmap N)) (r sub add b : Nat) : UInt8 :=
  let p := b + add
  ((if sub ≤ p then byteAt v (p - sub) else 0) <<< r.toUInt8) ||| ((if sub < p then byteAt v (p - sub - 1) else 0) >>> (7 - r).toUInt8 >>> 1)

/-- A palavra `j`, com o índice já convertido. -/
@[inline] def rd {N : Nat} (b : Bitmap N) (kU : USize) (j : Nat) (e : kU.toNat = j) (h : 8 * j + 8 ≤ N) : UInt8 :=
  Word.uread b.bytes kU ⟨by rw [e]; exact Buf.idx_bound b.size_eq _ (show j < (N + 7) / 8 by omega), b.lt_usize⟩

theorem rd_eq {N : Nat} (b : Bitmap N) (kU : USize) (j : Nat) (e : kU.toNat = j) (h : 8 * j + 8 ≤ N) : rd b kU j e h = byteAt (some b) j := by
  unfold rd byteAt
  rw [dite_eq_left (by omega)]
  simp only [Word.uread_eq, e, h, ite_true]; rfl

theorem toNat_off (k : USize) (a s : Nat) (ha : a < USize.size) (hs : s < USize.size) (h1 : s ≤ k.toNat + a) (h2 : k.toNat + a - s < USize.size) :
    (k + (USize.ofNat a - USize.ofNat s)).toNat = k.toNat + a - s := by
  rw [USize.toNat_add, USize.toNat_sub, toNat_ofNat_lt ha, toNat_ofNat_lt hs]
  have e : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [e] at ha hs h2
  rcases System.Platform.numBits_eq with h | h <;> simp only [h] at ha hs h2 ⊢ <;> omega

/-- Os `m` bytes do bitmap deslocado. Nos do meio, com os dois vizinhos inteiros na origem, só há as duas leituras. -/
@[inline] def shiftBytes {N : Nat} (v : Option (Bitmap N)) (r sub add m : Nat) (h : m * 8 < USize.size) (ha : add < USize.size) (hs : sub + 1 < USize.size) : Buf UInt8 m :=
  let lo := min (sub + 1 - add) m
  let hi := min (N / 8 + sub - add) m
  have hl : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  have hh : (USize.ofNat hi).toNat = hi := toNat_ofNat_lt (by omega)
  let loU := USize.ofNat lo
  let hiU := USize.ofNat hi
  match v with
  | none => Buf.ofFnIx m (fun k _ => if loU ≤ k ∧ k < hiU then 0xFF else shiftByte (N := N) none r sub add k.toNat) (by show m * 1 < _; omega)
  | some b =>
    have hN : (N + 7) / 8 < USize.size := by have := b.size_eq ▸ b.lt_usize; have : (N + 7) / 8 * 1 < USize.size := this; omega
    let d := USize.ofNat add - USize.ofNat sub
    let d1 := USize.ofNat add - USize.ofNat (sub + 1)
    let r1 := r.toUInt8
    let r2 := (7 - r).toUInt8
    Buf.ofFnIx m (fun k hk =>
      if hc : loU ≤ k ∧ k < hiU then
        have h1 := hl ▸ USize.le_iff_toNat_le.mp hc.1
        have h2 := hh ▸ USize.lt_iff_toNat_lt.mp hc.2
        (rd b (k + d) (k.toNat + add - sub) (toNat_off k add sub ha (by omega) (by omega) (by omega)) (by omega) <<< r1) |||
          (rd b (k + d1) (k.toNat + add - (sub + 1)) (toNat_off k add (sub + 1) ha hs (by omega) (by omega)) (by omega) >>> r2 >>> 1)
      else shiftByte (some b) r sub add k.toNat) (by show m * 1 < _; omega)

theorem byteAt_none {N : Nat} (i : Nat) (h : 8 * i + 8 ≤ N) : byteAt (N := N) none i = 0xFF := by
  unfold byteAt; rw [dite_eq_left (by omega)]; simp only [h, ite_true]

theorem get_shiftBytes {N : Nat} (v : Option (Bitmap N)) (r sub add m : Nat) (h) (ha) (hs) (hr : r < 8) (i : Fin m) :
    Buf.get (shiftBytes v r sub add m h ha hs) i = shiftByte v r sub add i.val := by
  have hl : (USize.ofNat (min (sub + 1 - add) m)).toNat = min (sub + 1 - add) m := toNat_ofNat_lt (by omega)
  have hh : (USize.ofNat (min (N / 8 + sub - add) m)).toNat = min (N / 8 + sub - add) m := toNat_ofNat_lt (by omega)
  unfold shiftBytes
  cases v with
  | none =>
    simp only
    rw [Buf.ofFnIx_eq _ _ (fun i => shiftByte (N := N) none r sub add i.val) (fun k hk => ?_), Buf.get_ofFn]
    split
    · rename_i hc
      have h1 := hl ▸ USize.le_iff_toNat_le.mp hc.1
      have h2 := hh ▸ USize.lt_iff_toNat_lt.mp hc.2
      unfold shiftByte
      simp only
      rw [ite_eq_left (by omega), ite_eq_left (by omega), byteAt_none _ (by omega), byteAt_none _ (by omega)]
      have : ∀ r : Fin 8, (0xFF : UInt8) = ((0xFF : UInt8) <<< r.val.toUInt8) ||| ((0xFF : UInt8) >>> (7 - r.val).toUInt8 >>> 1) := by decide
      exact this ⟨r, hr⟩
    · rfl
  | some b =>
    simp only
    rw [Buf.ofFnIx_eq _ _ (fun i => shiftByte (some b) r sub add i.val) (fun k hk => ?_), Buf.get_ofFn]
    split
    · rename_i hc
      have h1 := hl ▸ USize.le_iff_toNat_le.mp hc.1
      have h2 := hh ▸ USize.lt_iff_toNat_lt.mp hc.2
      unfold shiftByte
      simp only [rd_eq]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_sub]
    · rfl

/-- Os bits `8 * q … 8 * q + len - 1` do bitmap deslocado. Onde não há origem, zero. -/
def shiftWin {N : Nat} (v : Option (Bitmap N)) (up down q len : Nat) (h : len * 8 < USize.size) : Bitmap len :=
  let r := (up + 7 * down) % 8
  let sub := up / 8
  let add := (down + r + 8 * sub - up) / 8
  if hb : q + add < USize.size ∧ sub + 1 < USize.size then shiftBytes v r sub (q + add) ((len + 7) / 8) (by omega) hb.1 hb.2
  else ofBytes len h fun b => shiftByte v r sub (q + add) b.val

theorem get_shiftWin {N : Nat} (v : Option (Bitmap N)) (up down q len : Nat) (h : len * 8 < USize.size) (i : Fin len) :
    (shiftWin v up down q len h).get i =
      if hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N then vget v ⟨8 * q + i.val + down - up, hi.2⟩ else false := by
  have e0 : (shiftWin v up down q len h).get i =
      bit8 (shiftByte v ((up + 7 * down) % 8) (up / 8) (q + (down + (up + 7 * down) % 8 + 8 * (up / 8) - up) / 8) (i.val / 8)) (i.val % 8) := by
    unfold shiftWin
    simp only
    split
    · rw [get_eq, get_shiftBytes _ _ _ _ _ _ _ _ (by omega)]; rfl
    · rw [get_ofBytes]; rfl
  rw [e0]
  unfold shiftByte
  simp only
  generalize hr : (up + 7 * down) % 8 = r
  generalize hs : up / 8 = s
  generalize ha : (down + r + 8 * s - up) / 8 = a
  have E : up + 8 * a = down + 8 * s + r := by omega
  have hj := mod8 i.val
  have hd := Nat.div_add_mod i.val 8
  have key : ∀ b j : Nat, j < 8 → 8 * b + j = i.val →
      bit8 (((if s ≤ b + (q + a) then byteAt v (b + (q + a) - s) else 0) <<< r.toUInt8) |||
        ((if s < b + (q + a) then byteAt v (b + (q + a) - s - 1) else 0) >>> (7 - r).toUInt8 >>> 1)) j =
      if hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N then vget v ⟨8 * q + i.val + down - up, hi.2⟩ else false := by
    intro b j hj hd
    rw [bit8_shift _ _ _ _ (by omega) hj]
    split
    · by_cases hp : s ≤ b + (q + a)
      · rw [ite_eq_left hp, bit8_byteAt _ _ _ (by omega)]
        have e : 8 * (b + (q + a) - s) + (j - r) = 8 * q + i.val + down - up := by omega
        simp only [e, show up ≤ 8 * q + i.val + down by omega, true_and]
      · rw [ite_eq_right hp, bit8_zero _ (by omega), dite_eq_right (by omega)]
    · by_cases hp : s < b + (q + a)
      · rw [ite_eq_left hp, bit8_byteAt _ _ _ (by omega)]
        have e : 8 * (b + (q + a) - s - 1) + (8 + j - r) = 8 * q + i.val + down - up := by omega
        simp only [e, show up ≤ 8 * q + i.val + down by omega, true_and]
      · rw [ite_eq_right hp, bit8_zero _ (by omega), dite_eq_right (by omega)]
  exact key _ _ hj hd

end Bitmap

/-- Os valores `8 * q … 8 * q + len - 1` do buffer deslocado. Onde não há origem, qualquer valor. -/
def Layout.shiftWin : (l : Layout) → {N : Nat} → l.Store N → (up down q len : Nat) → len * 8 < USize.size → l.Store len
  | .bit, _, s, up, down, q, len, h => Bitmap.shiftWin (some s) up down q len h
  | .w8, _, s, up, down, q, len, h => Buf.shiftWin s up down (8 * q) len (by show _ * 1 < _; omega)
  | .w16, _, s, up, down, q, len, h => Buf.shiftWin s up down (8 * q) len (by show _ * 2 < _; omega)
  | .w32, _, s, up, down, q, len, h => Buf.shiftWin s up down (8 * q) len (by show _ * 4 < _; omega)
  | .w64, _, s, up, down, q, len, h => Buf.shiftWin s up down (8 * q) len h
  | .str, N, s, up, down, q, len, h =>
    StrBuf.build len (fun i => if hi : 8 * q + i.val + down - up < N then s.load ⟨_, hi⟩ else "") h
  | .w128, _, s, up, down, q, len, h => ⟨Buf.shiftWin s.lo up down (8 * q) len h, Buf.shiftWin s.hi up down (8 * q) len h⟩

theorem Layout.load_shiftWin (l : Layout) {N : Nat} (s : l.Store N) (up down q len : Nat) (h) (i : Fin len)
    (hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N) :
    l.load (l.shiftWin s up down q len h) i = l.load s ⟨8 * q + i.val + down - up, hi.2⟩ := by
  cases l
  case bit => exact (Bitmap.get_shiftWin (some s) up down q len h i).trans (dite_eq_left hi)
  case str => simp only [load, shiftWin, StrBuf.load_build]; exact dite_eq_left hi.2
  case w8 => exact Buf.get_shiftWin s up down _ len (by show _ * 1 < _; omega) i hi
  case w16 => exact Buf.get_shiftWin s up down _ len (by show _ * 2 < _; omega) i hi
  case w32 => exact Buf.get_shiftWin s up down _ len (by show _ * 4 < _; omega) i hi
  case w64 => exact Buf.get_shiftWin s up down _ len h i hi
  case w128 =>
    simp only [load, shiftWin, Buf128.get]
    rw [Buf.get_shiftWin s.lo up down _ len h i hi, Buf.get_shiftWin s.hi up down _ len h i hi]

def DType.shiftWin (t : DType) {N : Nat} (s : t.Store N) (up down q len : Nat) (h : len * 8 < USize.size) : t.Store len :=
  t.layout.shiftWin s up down q len h

theorem DType.load_shiftWin (t : DType) {N : Nat} (s : t.Store N) (up down q len : Nat) (h) (i : Fin len)
    (hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N) :
    t.load (t.shiftWin s up down q len h) i = t.load s ⟨8 * q + i.val + down - up, hi.2⟩ := by
  rw [load_eq, load_eq, shiftWin, Layout.load_shiftWin _ _ _ _ _ _ _ _ hi]

/-- Os bits de validade da coluna deslocada. Só há bitmap se `v` é um ou se falta alguma origem. -/
def shiftValid {N : Nat} (v : Option (Bitmap N)) (up down q len : Nat) (h : len * 8 < USize.size) : Option (Bitmap len) :=
  if v.isNone ∧ up ≤ 8 * q + down ∧ 8 * q + len + down ≤ N + up then none else some (Bitmap.shiftWin v up down q len h)

theorem vget_shiftValid {N : Nat} (v : Option (Bitmap N)) (up down q len : Nat) (h) (i : Fin len) : vget (shiftValid v up down q len h) i =
    if hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N then vget v ⟨8 * q + i.val + down - up, hi.2⟩ else false := by
  have hl := i.isLt
  unfold shiftValid
  split
  · rename_i hc
    rw [dite_eq_left (by omega)]
    obtain ⟨hn, _⟩ := hc
    cases v with
    | none => rfl
    | some v => cases hn
  · exact Bitmap.get_shiftWin ..

/-- As linhas `8 * q … 8 * q + len - 1` da coluna deslocada: a linha `p` é a `p + down - up` de `c`. -/
def Column.shiftWin {t : DType} {N : Nat} (c : Column t N) (up down q len : Nat) (h : len * 8 < USize.size) : Column t len :=
  { data := t.shiftWin c.data up down q len h, valid := shiftValid c.valid up down q len h }

/-- **Especificação de `shiftWin`**. -/
theorem Column.get_shiftWin {t : DType} {N : Nat} (c : Column t N) (up down q len : Nat) (h) (i : Fin len) :
    (c.shiftWin up down q len h).get i =
      if hi : up ≤ 8 * q + i.val + down ∧ 8 * q + i.val + down - up < N then c.get ⟨8 * q + i.val + down - up, hi.2⟩ else none := by
  have hv : vget (c.shiftWin up down q len h).valid i = _ := vget_shiftValid c.valid up down q len h i
  rw [get_eq_vget, hv]
  split
  · rename_i hi
    rw [get_eq_vget, ← DType.load_shiftWin t c.data up down q len h i hi]; rfl
  · rfl

/-- A conta `K` de cada linha com a que está `up` linhas antes e `down` depois. Sem `down`, e se `K` souber (`Kern2.lag`), num laço
só, sem copiar a coluna deslocada. -/
def Kern2.shifted {t v : DType} {f : t.Val → t.Val → Option v.Val} (K : Kern2 f) {n : Nat} (c : Column t n) (up down : Nat) (h : n * 8 < USize.size) : Column v n :=
  match if down = 0 then K.lag h c.data c.data up else none with
  | some d => { data := d, valid := andValid h c.valid (shiftValid c.valid up down 0 n h) }
  | none => K.run h (.col c) (.col (c.shiftWin up down 0 n h))

/-- **Especificação de `shifted`**. -/
theorem Kern2.get_shifted {t v : DType} {f : t.Val → t.Val → Option v.Val} (K : Kern2 f) {n : Nat} (c : Column t n) (up down : Nat) (h) (i : Fin n) :
    (K.shifted c up down h).get i = match c.get i, (c.shiftWin up down 0 n h).get i with | some x, some y => f x y | _, _ => none := by
  unfold shifted
  split
  · rename_i d e
    split at e
    case isFalse => cases e
    rename_i hd
    subst hd
    rw [Column.get_shiftWin, Column.get_eq_vget, vget_andValid, vget_shiftValid, Column.get_eq_vget c i]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    by_cases hi : up ≤ i.val ∧ i.val - up < n
    · rw [dite_eq_left hi, dite_eq_left hi, Column.get_eq_vget c ⟨i.val - up, hi.2⟩]
      have := K.lagOk h _ _ _ _ e i hi.1
      cases vget c.valid i <;> cases vget c.valid ⟨i.val - up, hi.2⟩ <;> first | rfl | exact this.symm
    · rw [dite_eq_right hi, dite_eq_right hi, Bool.and_false]
      cases vget c.valid i <;> rfl
  · rw [K.ok, Opd.get_col, Opd.get_col]; cases c.get i <;> cases (c.shiftWin up down 0 n h).get i <;> rfl

end Tabulean
