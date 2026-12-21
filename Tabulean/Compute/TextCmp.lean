import Tabulean.Compute.VecOps

/-! # Comparação de textos pelos bytes

A ordem de `String` é a dos bytes UTF-8 (`String.compare_toByteArray_toByteArray`), então duas linhas de uma
coluna se comparam direto no buffer, sem criar as `String`. Isso só vale para UTF-8 válido: o buffer é
validado uma vez (`TextBuf.clean`) e cada linha confere que começa e termina entre caracteres (`rowOk`). Com
isso o trecho é UTF-8 válido e seu valor são os próprios bytes (`toByteArray_load`). A linha que falhar é
comparada como antes. -/

namespace Tabulean

/-! ## Dois trechos de bytes -/

namespace Utf8

/-- Compara `a[p, pe)` com `b[q, qe)`. -/
def cmpGo (a b : ByteArray) (p pe q qe : Nat) (ha : pe ≤ a.size) (hb : qe ≤ b.size) : Ordering :=
  if h : p < pe then
    if h' : q < qe then
      if a[p]'(by omega) < b[q]'(by omega) then .lt
      else if b[q]'(by omega) < a[p]'(by omega) then .gt
      else cmpGo a b (p + 1) pe (q + 1) qe ha hb
    else .gt
  else if q < qe then .lt else .eq
termination_by pe - p

theorem cmpGo_eq (a b : ByteArray) (p pe q qe : Nat) (ha : pe ≤ a.size) (hb : qe ≤ b.size) :
    cmpGo a b p pe q qe ha hb = compare (a.extract p pe) (b.extract q qe) := by
  have sz : ∀ (c : ByteArray) (i j : Nat), j ≤ c.size → (c.extract i j).size = j - i := by
    intro c i j h; rw [ByteArray.size_extract]; omega
  have nil : ∀ c : ByteArray, c.extract 0 0 = .empty := by
    intro c; apply ByteArray.ext_getElem <;> simp
  have ends : ∀ x y : ByteArray, min x.size y.size = 0 → compare x y = compare x.size y.size := by
    intro x y h
    rw [ByteArray.compare_eq_compare_extract_min_then, h, nil, nil, Std.compare_self]; rfl
  induction p, q using cmpGo.induct (a := a) (b := b) (pe := pe) (qe := qe) (ha := ha) (hb := hb) with
  | case1 p q h h' hlt =>
    rw [cmpGo, dite_eq_left h, dite_eq_left h', ite_eq_left hlt, ByteArray.compare_extract_extract_of_lt h ha h' hb,
      Std.compare_eq_lt.mpr hlt]; rfl
  | case2 p q h h' hlt hgt =>
    rw [cmpGo, dite_eq_left h, dite_eq_left h', ite_eq_right hlt, ite_eq_left hgt, ByteArray.compare_extract_extract_of_lt h ha h' hb,
      Std.compare_eq_gt.mpr hgt]; rfl
  | case3 p q h h' hlt hgt ih =>
    rw [cmpGo, dite_eq_left h, dite_eq_left h', ite_eq_right hlt, ite_eq_right hgt, ih, ByteArray.compare_extract_extract_of_lt h ha h' hb]
    have : a[p]'(by omega) = b[q]'(by omega) := UInt8.le_antisymm (UInt8.not_lt.mp hgt) (UInt8.not_lt.mp hlt)
    rw [this, Std.compare_self]; rfl
  | case4 p q h h' =>
    rw [cmpGo, dite_eq_left h, dite_eq_right h', ends _ _ (by rw [sz _ _ _ ha, sz _ _ _ hb]; omega), sz _ _ _ ha, sz _ _ _ hb]
    exact (Nat.compare_eq_gt.mpr (by omega)).symm
  | case5 p q h h' =>
    rw [cmpGo, dite_eq_right h, ite_eq_left h', ends _ _ (by rw [sz _ _ _ ha, sz _ _ _ hb]; omega), sz _ _ _ ha, sz _ _ _ hb]
    exact (Nat.compare_eq_lt.mpr (by omega)).symm
  | case6 p q h h' =>
    rw [cmpGo, dite_eq_right h, ite_eq_right h', ends _ _ (by rw [sz _ _ _ ha, sz _ _ _ hb]; omega), sz _ _ _ ha, sz _ _ _ hb]
    exact (Nat.compare_eq_eq.mpr (by omega)).symm

/-! ### O mesmo laço, 8 bytes por vez enquanto são iguais -/

theorem cmpGo_skip (a b : ByteArray) (p pe q qe : Nat) (ha hb) (k : Nat) (h1 : p + k ≤ pe) (h2 : q + k ≤ qe)
    (h : ∀ j (hj : j < k), a[p + j]'(by omega) = b[q + j]'(by omega)) :
    cmpGo a b p pe q qe ha hb = cmpGo a b (p + k) pe (q + k) qe ha hb := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    have e : a[p]'(by omega) = b[q]'(by omega) := h 0 (by omega)
    have := ih (p + 1) (q + 1) (by omega) (by omega) (fun j hj => by
      have := h (j + 1) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this)
    rw [cmpGo, dite_eq_left (by omega), dite_eq_left (by omega), e, ite_eq_right (UInt8.lt_irrefl _), ite_eq_right (UInt8.lt_irrefl _), this]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]

/-- Byte `k` de 8 bytes juntados. -/
theorem byte_of_join (x : Fin 8 → UInt8) (k : Fin 8) :
    (((x 0).toUInt64 ||| (x 1).toUInt64 <<< 8 ||| (x 2).toUInt64 <<< 16 ||| (x 3).toUInt64 <<< 24 ||| (x 4).toUInt64 <<< 32 |||
      (x 5).toUInt64 <<< 40 ||| (x 6).toUInt64 <<< 48 ||| (x 7).toUInt64 <<< 56) >>> (8 * UInt64.ofNat k.val)).toUInt8 = x k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have big : ∀ (y : UInt8) (m : Nat), 8 ≤ m → y.toBitVec.getLsbD m = false := fun y m h => BitVec.getLsbD_of_ge _ _ h
  obtain ⟨k, hk⟩ := k
  have key : ∀ m, m = 8 * k + i → (((x 0).toUInt64 ||| (x 1).toUInt64 <<< 8 ||| (x 2).toUInt64 <<< 16 ||| (x 3).toUInt64 <<< 24 |||
      (x 4).toUInt64 <<< 32 ||| (x 5).toUInt64 <<< 40 ||| (x 6).toUInt64 <<< 48 ||| (x 7).toUInt64 <<< 56).toBitVec.getLsbD m) =
      (x ⟨k, hk⟩).toBitVec.getLsbD i := by
    intro m hm
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.shiftLeft_eq']
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      subst hm
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [big]
  have hs : ((8 * UInt64.ofNat k).toBitVec % 64#64).toNat = 8 * k := by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and]
  exact key _ (by rw [← hs]; rfl)

/-- Palavras iguais, bytes iguais. -/
theorem bytes_of_word {a b : ByteArray} {p q : USize} (ha : p.toNat + 8 ≤ a.size) (hb : q.toNat + 8 ≤ b.size)
    (h : a.ugetUInt64LE p ha = b.ugetUInt64LE q hb) (j : Nat) (hj : j < 8) : a[p.toNat + j]'(by omega) = b[q.toNat + j]'(by omega) := by
  have e1 := byte_of_join (fun k => a[p.toNat + k.val]'(by omega)) ⟨j, hj⟩
  have e2 := byte_of_join (fun k => b[q.toNat + k.val]'(by omega)) ⟨j, hj⟩
  rw [← e1, ← e2]
  exact congrArg (fun w : UInt64 => (w >>> (8 * UInt64.ofNat j)).toUInt8) h

/-- `cmpGo` com índices `USize`. -/
def cmpU (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) : Ordering :=
  if h : p < pe then
    if h' : q < qe then
      have hp := USize.lt_iff_toNat_lt.mp h
      have hq := USize.lt_iff_toNat_lt.mp h'
      let x := a.uget p (by omega)
      let y := b.uget q (by omega)
      if x < y then .lt else if y < x then .gt else cmpU a b (p + 1) pe (q + 1) qe ha hb
    else .gt
  else if q < qe then .lt else .eq
termination_by pe.toNat - p.toNat
decreasing_by rw [usize_toNat_succ p pe h]; omega

theorem cmpU_eq (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) :
    cmpU a b p pe q qe ha hb = cmpGo a b p.toNat pe.toNat q.toNat qe.toNat ha hb := by
  induction p, q using cmpU.induct (a := a) (b := b) (pe := pe) (qe := qe) (ha := ha) (hb := hb) with
  | case1 p q h h' hp hq x y hlt =>
    rw [cmpU, cmpGo, dite_eq_left h, dite_eq_left h', dite_eq_left hp, dite_eq_left hq]
    exact (ite_eq_left hlt).trans (ite_eq_left hlt).symm
  | case2 p q h h' hp hq x y hlt hgt =>
    rw [cmpU, cmpGo, dite_eq_left h, dite_eq_left h', dite_eq_left hp, dite_eq_left hq]
    exact ((ite_eq_right hlt).trans (ite_eq_left hgt)).trans ((ite_eq_right hlt).trans (ite_eq_left hgt)).symm
  | case3 p q h h' hp hq x y hlt hgt ih =>
    rw [cmpU, cmpGo, dite_eq_left h, dite_eq_left h', dite_eq_left hp, dite_eq_left hq]
    refine ((ite_eq_right hlt).trans (ite_eq_right hgt)).trans (Eq.trans ?_ ((ite_eq_right hlt).trans (ite_eq_right hgt)).symm)
    rw [ih]; simp only [usize_toNat_succ p pe h, usize_toNat_succ q qe h']
  | case4 p q h h' =>
    rw [cmpU, cmpGo, dite_eq_left h, dite_eq_right h', dite_eq_left (USize.lt_iff_toNat_lt.mp h), dite_eq_right (fun k => h' (USize.lt_iff_toNat_lt.mpr k))]
  | case5 p q h h' =>
    rw [cmpU, cmpGo, dite_eq_right h, ite_eq_left h', dite_eq_right (fun k => h (USize.lt_iff_toNat_lt.mpr k)), ite_eq_left (USize.lt_iff_toNat_lt.mp h')]
  | case6 p q h h' =>
    rw [cmpU, cmpGo, dite_eq_right h, ite_eq_right h', dite_eq_right (fun k => h (USize.lt_iff_toNat_lt.mpr k)),
      ite_eq_right (fun k => h' (USize.lt_iff_toNat_lt.mpr k))]

/-- Pula 8 bytes por vez enquanto forem iguais; depois, byte a byte. -/
def cmpW (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) : Nat → Ordering
  | 0 => cmpU a b p pe q qe ha hb
  | k + 1 =>
    if h : p.toNat + 8 ≤ pe.toNat ∧ q.toNat + 8 ≤ qe.toNat then
      if a.ugetUInt64LE p (by omega) == b.ugetUInt64LE q (by omega) then cmpW a b (p + 8) pe (q + 8) qe ha hb k
      else cmpU a b p pe q qe ha hb
    else cmpU a b p pe q qe ha hb

theorem cmpW_eq (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (k : Nat) :
    cmpW a b p pe q qe ha hb k = cmpGo a b p.toNat pe.toNat q.toNat qe.toNat ha hb := by
  induction k generalizing p q with
  | zero => exact cmpU_eq ..
  | succ k ih =>
    unfold cmpW
    split
    · rename_i h
      split
      · rename_i hw
        have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
        have hp : (p + 8).toNat = p.toNat + 8 := by
          have := pe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
        have hq : (q + 8).toNat = q.toNat + 8 := by
          have := qe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
        rw [ih, cmpGo_skip a b p.toNat pe.toNat q.toNat qe.toNat ha hb 8 h.1 h.2 (bytes_of_word (by omega) (by omega) (beq_iff_eq.mp hw))]
        simp only [hp, hq]
      · exact cmpU_eq ..
    · exact cmpU_eq ..

/-- **`a[p, pe)` contra `b[q, qe)`**, com posições menores que `2^32`. -/
@[inline] def cmpFast (a b : ByteArray) (p pe q qe : Nat) (ha : pe ≤ a.size) (hb : qe ≤ b.size) (h1 : p < 2 ^ 32) (h2 : pe < 2 ^ 32)
    (h3 : q < 2 ^ 32) (h4 : qe < 2 ^ 32) : Ordering :=
  have big := USize.le_size
  cmpW a b (USize.ofNat p) (USize.ofNat pe) (USize.ofNat q) (USize.ofNat qe) (by rw [toNat_ofNat_lt (by omega)]; exact ha)
    (by rw [toNat_ofNat_lt (by omega)]; exact hb) (pe - p)

theorem cmpFast_eq (a b : ByteArray) (p pe q qe : Nat) (ha hb h1 h2 h3 h4) :
    cmpFast a b p pe q qe ha hb h1 h2 h3 h4 = compare (a.extract p pe) (b.extract q qe) := by
  have big := USize.le_size
  unfold cmpFast
  rw [cmpW_eq, ← cmpGo_eq a b p pe q qe ha hb]
  simp only [toNat_ofNat_lt (show p < USize.size by omega), toNat_ofNat_lt (show pe < USize.size by omega),
    toNat_ofNat_lt (show q < USize.size by omega), toNat_ofNat_lt (show qe < USize.size by omega)]

/-! ### Buffer todo em ASCII: é UTF-8 válido -/

theorem ascii_valid (l : List UInt8) (h : ∀ x ∈ l, x < 0x80) : l.toByteArray.IsValidUTF8 := by
  induction l with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons x l ih =>
    have hx : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] := by decide +kernel
    have hx := hx ⟨x.toNat, by have := UInt8.lt_iff_toNat_lt.mp (h x (by simp)); simpa using this⟩
    have h1 : [x].toByteArray.IsValidUTF8 := by
      have := Char.isValidUTF8_toByteArray_utf8EncodeChar (c := Char.ofNat x.toNat)
      rwa [hx, show UInt8.ofNat x.toNat = x from UInt8.ofNat_toNat] at this
    have := h1.append (ih fun y hy => h y (by simp [hy]))
    rwa [← List.toByteArray_append] at this

/-- Os bits altos dos 8 bytes são zero: cada byte é menor que 128. -/
theorem byte_lt_of_mask (w : UInt64) (h : w &&& 0x8080808080808080 = 0) (i : Nat) (hi : i < 8) :
    (w >>> (8 * UInt64.ofNat i)).toUInt8 < 0x80 := by
  have top : ∀ k : Fin 256, (UInt8.ofNat k.val).toBitVec.getLsbD 7 = false → UInt8.ofNat k.val < 0x80 := by decide +kernel
  have top := top ⟨_, (w >>> (8 * UInt64.ofNat i)).toUInt8.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at top
  apply top
  have hs : ((8 * UInt64.ofNat i).toBitVec % 64#64).toNat = 8 * i := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have hb := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (8 * i + 7)) h
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and] at hb
  have hm : (0x8080808080808080 : UInt64).toBitVec.getLsbD (8 * i + 7) = true := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [hm, Bool.and_true] at hb
  have e : ((8 * UInt64.ofNat i).toBitVec % 64).toNat = 8 * i := hs
  rw [e, hb]
  simp

/-- Todos os bytes a partir de `p` são menores que 128? De 8 em 8, e o resto um a um. -/
def asciiGo (b : ByteArray) (p e : USize) (h : e.toNat ≤ b.size) : Nat → Bool
  | 0 => p == e
  | k + 1 =>
    if h1 : p.toNat + 8 ≤ e.toNat then
      if b.ugetUInt64LE p (by omega) &&& 0x8080808080808080 == 0 then asciiGo b (p + 8) e h k else false
    else if h2 : p < e then
      if b.uget p (by have := USize.lt_iff_toNat_lt.mp h2; omega) < 0x80 then asciiGo b (p + 1) e h k else false
    else true

theorem asciiGo_spec (b : ByteArray) (p e : USize) (h : e.toNat ≤ b.size) (k : Nat) (hk : asciiGo b p e h k = true) (j : Nat)
    (h1 : p.toNat ≤ j) (h2 : j < e.toNat) : b[j]'(by omega) < 0x80 := by
  induction k generalizing p with
  | zero => have : p = e := beq_iff_eq.mp hk; subst this; omega
  | succ k ih =>
    unfold asciiGo at hk
    split at hk
    · rename_i h8
      split at hk
      · rename_i hw
        have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
        have hp : (p + 8).toNat = p.toNat + 8 := by
          have := e.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
        by_cases hj : p.toNat + 8 ≤ j
        · exact ih (p + 8) hk (by omega)
        · obtain ⟨i, rfl⟩ : ∃ i, j = p.toNat + i := ⟨j - p.toNat, by omega⟩
          have hi : i < 8 := by omega
          have e1 := byte_of_join (fun k => b[p.toNat + k.val]'(by omega)) ⟨i, hi⟩
          have hw := beq_iff_eq.mp hw
          rw [← e1]
          exact byte_lt_of_mask _ hw i hi
      · cases hk
    · split at hk
      · rename_i h8 hlt
        split at hk
        · rename_i hb
          by_cases hj : p.toNat = j
          · subst hj; exact hb
          · exact ih (p + 1) hk (by rw [usize_toNat_succ p e hlt]; omega)
        · cases hk
      · rename_i h8 hlt; exact absurd (USize.lt_iff_toNat_lt.mpr (by omega)) hlt

/-! ### Textos com acentos: validação de 8 em 8 bytes

A palavra começa numa borda de caractere. Se só tem caracteres de um ou dois bytes (português, grego,
cirílico), contas com os bits dos 8 bytes decidem tudo de uma vez. O resto é conferido caractere a
caractere, e só até um limite: num texto em chinês, por exemplo, `validateUTF8` é mais rápida. -/

/-- Os 8 bytes são caracteres de um ou dois bytes, sem continuação solta. O último pode ser a metade de um. -/
@[inline] def wordOk (w : UInt64) : Bool :=
  let h := w &&& 0x8080808080808080
  let l := h &&& (w <<< 1)
  ((h ^^^ l ^^^ (l <<< 8)) ||| (l &&& ((w <<< 2) ||| ~~~((w <<< 3) ||| (w <<< 4) ||| (w <<< 5) ||| (w <<< 6))))) == 0

/-- O último dos 8 bytes não começa um caractere de dois. -/
@[inline] def wordCut (w : UInt64) : Bool := (w &&& (w <<< 1)) >>> 63 == 0

/-- Começa um caractere de dois ou mais bytes? -/
def lead (x : UInt8) : Bool := x.toBitVec.getLsbD 7 && x.toBitVec.getLsbD 6

/-- O byte antes do `i` começa um caractere? Antes do primeiro não há nenhum. -/
def prevLead (f : Nat → UInt8) : Nat → Bool
  | 0 => false
  | j + 1 => lead (f j)

/-- Um byte de uma palavra aceita, dado o anterior. -/
def ByteOk (prev : Bool) (x : UInt8) : Prop :=
  (x.toBitVec.getLsbD 7 && !x.toBitVec.getLsbD 6) = prev ∧
  (lead x = true → x.toBitVec.getLsbD 5 = false ∧
    (x.toBitVec.getLsbD 4 || x.toBitVec.getLsbD 3 || x.toBitVec.getLsbD 2 || x.toBitVec.getLsbD 1) = true)

theorem byte_bit (w : UInt64) (i r : Nat) (hi : i < 8) (hr : r < 8) :
    (w >>> (8 * UInt64.ofNat i)).toUInt8.toBitVec.getLsbD r = w.toBitVec.getLsbD (8 * i + r) := by
  have hs : ((8 * UInt64.ofNat i).toBitVec % 64#64).toNat = 8 * i := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have e : ((8 * UInt64.ofNat i).toBitVec % 64).toNat = 8 * i := hs
  rw [e]; simp [hr]

theorem shl_bit (w : UInt64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    (w <<< UInt64.ofNat s).toBitVec.getLsbD i = (decide (s ≤ i) && w.toBitVec.getLsbD (i - s)) := by
  have e : ((UInt64.ofNat s).toBitVec % 64#64).toNat = s := by
    rw [BitVec.toNat_umod]; show (UInt64.ofNat s).toNat % 64 = s
    rw [UInt64.toNat_ofNat_of_lt' (by show s < 2 ^ 64; omega)]; omega
  have e : ((UInt64.ofNat s).toBitVec % 64).toNat = s := e
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, e]
  by_cases h : s ≤ i
  · simp [h, hi, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem wordOk_byte {w : UInt64} (h : wordOk w = true) (i : Nat) (hi : i < 8) :
    ByteOk (prevLead (fun j => (w >>> (8 * UInt64.ofNat j)).toUInt8) i) (w >>> (8 * UInt64.ofNat i)).toUInt8 := by
  have hb := congrArg (fun v : UInt64 => v.toBitVec.getLsbD (8 * i + 7)) (beq_iff_eq.mp h)
  have hm : ∀ j, j < 8 → (0x8080808080808080 : UInt64).toBitVec.getLsbD (8 * j + 7) = true := by decide
  have s1 := fun i => shl_bit w 1 i (by omega)
  have s2 := fun i => shl_bit w 2 i (by omega)
  have s3 := fun i => shl_bit w 3 i (by omega)
  have s4 := fun i => shl_bit w 4 i (by omega)
  have s5 := fun i => shl_bit w 5 i (by omega)
  have s6 := fun i => shl_bit w 6 i (by omega)
  have s8 := fun (v : UInt64) i => shl_bit v 8 i (by omega)
  simp only [show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, show UInt64.ofNat 4 = 4 from rfl,
    show UInt64.ofNat 5 = 5 from rfl, show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 8 = 8 from rfl] at s1 s2 s3 s4 s5 s6 s8
  have z : (0 : UInt64).toBitVec.getLsbD (8 * i + 7) = false := by simp
  rw [z] at hb
  have hlt : 8 * i + 7 < 64 := by omega
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_not, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_xor, BitVec.getLsbD_not, s1 _ hlt, s2 _ hlt, s3 _ hlt, s4 _ hlt, s5 _ hlt, s6 _ hlt, s8 _ _ hlt, hm i hi, hlt] at hb
  unfold ByteOk
  match i, hi with
  | 0, _ =>
    simp only [prevLead, lead, byte_bit w 0 _ (by omega) (show 7 < 8 by omega), byte_bit w 0 _ (by omega) (show 6 < 8 by omega), byte_bit w 0 _ (by omega) (show 5 < 8 by omega),
      byte_bit w 0 _ (by omega) (show 4 < 8 by omega), byte_bit w 0 _ (by omega) (show 3 < 8 by omega), byte_bit w 0 _ (by omega) (show 2 < 8 by omega), byte_bit w 0 _ (by omega) (show 1 < 8 by omega)]
    simp only [Nat.mul_zero, Nat.zero_add, show decide (8 ≤ 7) = false from rfl, Bool.false_and] at hb ⊢
    revert hb
    generalize w.toBitVec.getLsbD 7 = a7, w.toBitVec.getLsbD 6 = a6, w.toBitVec.getLsbD 5 = a5, w.toBitVec.getLsbD 4 = a4, w.toBitVec.getLsbD 3 = a3, w.toBitVec.getLsbD 2 = a2, w.toBitVec.getLsbD 1 = a1
    revert a7 a6 a5 a4 a3 a2 a1; decide
  | j + 1, hj =>
    have e : 8 * (j + 1) + 7 - 8 = 8 * j + 7 := by omega
    have hl : 8 * j + 7 < 64 := by omega
    have t : ∀ s, s ≤ 7 → 8 * (j + 1) + 7 - s = 8 * (j + 1) + (7 - s) := by omega
    have t' : 8 * j + 7 - 1 = 8 * j + 6 := by omega
    have d : ∀ s, s ≤ 8 → decide (s ≤ 8 * (j + 1) + 7) = true := by intro s _; exact decide_eq_true (by omega)
    have d' : decide (1 ≤ 8 * j + 7) = true := decide_eq_true (by omega)
    simp only [prevLead, lead, byte_bit w (j+1) _ hj (show 7 < 8 by omega), byte_bit w (j+1) _ hj (show 6 < 8 by omega), byte_bit w (j+1) _ hj (show 5 < 8 by omega),
      byte_bit w (j+1) _ hj (show 4 < 8 by omega), byte_bit w (j+1) _ hj (show 3 < 8 by omega), byte_bit w (j+1) _ hj (show 2 < 8 by omega), byte_bit w (j+1) _ hj (show 1 < 8 by omega),
      byte_bit w j _ (by omega) (show 7 < 8 by omega), byte_bit w j _ (by omega) (show 6 < 8 by omega)]
    rw [e] at hb
    simp only [s1 _ hl, hm j (by omega), t', d', d 1 (by omega), d 2 (by omega), d 3 (by omega), d 4 (by omega), d 5 (by omega), d 6 (by omega), d 8 (by omega),
      t 1 (by omega), t 2 (by omega), t 3 (by omega), t 4 (by omega), t 5 (by omega), t 6 (by omega)] at hb
    revert hb
    generalize w.toBitVec.getLsbD (8 * (j+1) + 7) = a7, w.toBitVec.getLsbD (8 * (j+1) + 6) = a6, w.toBitVec.getLsbD (8 * (j+1) + 5) = a5, w.toBitVec.getLsbD (8 * (j+1) + 4) = a4,
      w.toBitVec.getLsbD (8 * (j+1) + 3) = a3, w.toBitVec.getLsbD (8 * (j+1) + 2) = a2, w.toBitVec.getLsbD (8 * (j+1) + 1) = a1,
      w.toBitVec.getLsbD (8 * j + 7) = c7, w.toBitVec.getLsbD (8 * j + 6) = c6
    revert a7 a6 a5 a4 a3 a2 a1 c7 c6; decide

theorem wordCut_eq (w : UInt64) : wordCut w = !lead (w >>> (8 * UInt64.ofNat 7)).toUInt8 := by
  have s1 := shl_bit w 1 63 (by omega) (by omega)
  have e : ((63 : UInt64).toBitVec % 64).toNat = 63 := rfl
  have b0 : ∀ i, ((w &&& (w <<< 1)) >>> 63).toBitVec.getLsbD i = (decide (i = 0) && lead (w >>> (8 * UInt64.ofNat 7)).toUInt8) := by
    intro i
    simp only [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, e, UInt64.toBitVec_and, BitVec.getLsbD_and]
    by_cases hi : i = 0
    · subst hi
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, Nat.add_zero, s1]
      simp only [lead, byte_bit w 7 7 (by omega) (by omega), byte_bit w 7 6 (by omega) (by omega)]
      simp
    · rw [BitVec.getLsbD_of_ge w.toBitVec _ (by omega)]; simp [hi]
  rw [Bool.eq_iff_iff, wordCut, beq_iff_eq]
  constructor
  · intro h
    have := b0 0
    rw [h] at this
    simpa using this.symm
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [b0 i, (Bool.not_eq_true' _).mp h]; simp

/-- Um caractere de dois bytes. -/
theorem two_valid {x y : UInt8} (hx : lead x = true) (h5 : x.toBitVec.getLsbD 5 = false)
    (h1 : (x.toBitVec.getLsbD 4 || x.toBitVec.getLsbD 3 || x.toBitVec.getLsbD 2 || x.toBitVec.getLsbD 1) = true)
    (hy : (y.toBitVec.getLsbD 7 && !y.toBitVec.getLsbD 6) = true) : [x, y].toByteArray.IsValidUTF8 := by
  have kx : ∀ k : Fin 256, lead (UInt8.ofNat k.val) = true → (UInt8.ofNat k.val).toBitVec.getLsbD 5 = false →
      ((UInt8.ofNat k.val).toBitVec.getLsbD 4 || (UInt8.ofNat k.val).toBitVec.getLsbD 3 || (UInt8.ofNat k.val).toBitVec.getLsbD 2 || (UInt8.ofNat k.val).toBitVec.getLsbD 1) = true →
      194 ≤ k.val ∧ k.val < 224 := by decide +kernel
  have ky : ∀ k : Fin 256, ((UInt8.ofNat k.val).toBitVec.getLsbD 7 && !(UInt8.ofNat k.val).toBitVec.getLsbD 6) = true → 128 ≤ k.val ∧ k.val < 192 := by decide +kernel
  have kx := kx ⟨x.toNat, x.toNat_lt⟩
  have ky := ky ⟨y.toNat, y.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at kx ky
  have kx := kx hx h5 h1
  have ky := ky hy
  have enc : ∀ (a : Fin 30) (b : Fin 64), String.utf8EncodeChar (Char.ofNat ((a.val + 2) * 64 + b.val)) = [UInt8.ofNat (a.val + 194), UInt8.ofNat (b.val + 128)] := by
    decide +kernel
  have enc := enc ⟨x.toNat - 194, by omega⟩ ⟨y.toNat - 128, by omega⟩
  have := Char.isValidUTF8_toByteArray_utf8EncodeChar (c := Char.ofNat ((x.toNat - 194 + 2) * 64 + (y.toNat - 128)))
  rw [enc] at this
  simpa only [show x.toNat - 194 + 194 = x.toNat by omega, show y.toNat - 128 + 128 = y.toNat by omega, UInt8.ofNat_toNat] using this

theorem extract_cut (b : ByteArray) {p q r : Nat} (h1 : p ≤ q) (h2 : q ≤ r) : b.extract p r = b.extract p q ++ b.extract q r := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left h1, Nat.max_eq_right h2]

theorem extract_one (b : ByteArray) {p : Nat} (h : p < b.size) : b.extract p (p + 1) = [b[p]].toByteArray := by
  apply ByteArray.ext_getElem
  · simp; omega
  · intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this; simp [ByteArray.getElem_extract]

theorem valid_word {b : ByteArray} {p : Nat} (f : Nat → UInt8) (hp : p + 8 ≤ b.size) (hf : ∀ i (h : i < 8), b[p + i]'(by omega) = f i)
    (hok : ∀ i, i < 8 → ByteOk (prevLead f i) (f i)) (j : Nat) (hj : j ≤ 8)
    (hl : ∀ i, i + 1 = j → lead (f i) = false) : (b.extract p (p + j)).IsValidUTF8 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j, hj with
    | 0, _ => rw [Nat.add_zero, ByteArray.extract_eq_empty_iff.mpr (by omega)]; exact ByteArray.isValidUTF8_empty
    | j + 1, hj =>
      have o := hok j (by omega)
      have l0 := hl j rfl
      have e1 := extract_one b (p := p + j) (by omega)
      rw [hf j (by omega)] at e1
      by_cases h7 : (f j).toBitVec.getLsbD 7 = true
      · -- continuação: o anterior começa o caractere
        have c : ((f j).toBitVec.getLsbD 7 && !(f j).toBitVec.getLsbD 6) = true := by
          unfold lead at l0; rw [h7] at l0 ⊢; simpa using l0
        match j, o with
        | 0, o => have o1 := o.1; rw [c] at o1; cases o1
        | i + 1, o =>
          have li : lead (f i) = true := (show _ = lead (f i) from o.1).symm.trans c
          have oi := hok i (by omega)
          have prev : ∀ k, k + 1 = i → lead (f k) = false := by
            intro k hk; subst hk
            have := oi.1
            unfold lead at li
            have li := Bool.and_eq_true_iff.mp li
            rw [li.1, li.2] at this; exact this.symm
          have e2 := extract_one b (p := p + i) (by omega)
          rw [hf i (by omega)] at e2
          rw [extract_cut b (q := p + i) (by omega) (by omega)]
          refine (ih i (by omega) (by omega) prev).append ?_
          rw [show p + (i + 1 + 1) = p + (i + 1) + 1 by omega, extract_cut b (q := p + (i + 1)) (by omega) (by omega), e1,
            show p + (i + 1) = p + i + 1 by omega, e2, ← List.toByteArray_append]
          exact two_valid li (oi.2 li).1 (oi.2 li).2 c
      · have h7 : (f j).toBitVec.getLsbD 7 = false := by simpa using h7
        have prev : ∀ k, k + 1 = j → lead (f k) = false := by
          intro k hk; subst hk
          have := o.1; rw [h7] at this; exact this.symm
        rw [extract_cut b (q := p + j) (by omega) (by omega)]
        refine (ih j (by omega) (by omega) prev).append ?_
        rw [← Nat.add_assoc, e1]
        have top : ∀ k : Fin 256, (UInt8.ofNat k.val).toBitVec.getLsbD 7 = false → UInt8.ofNat k.val < 0x80 := by decide +kernel
        have top := top ⟨(f j).toNat, (f j).toNat_lt⟩
        rw [UInt8.ofNat_toNat] at top
        exact ascii_valid _ (by simpa using top h7)

theorem valid_load {b : ByteArray} {p : Nat} {w : UInt64} (hp : p + 8 ≤ b.size)
    (hf : ∀ i (h : i < 8), b[p + i]'(by omega) = (w >>> (8 * UInt64.ofNat i)).toUInt8) (hw : wordOk w = true) :
    if wordCut w then (b.extract p (p + 8)).IsValidUTF8 else (b.extract p (p + 7)).IsValidUTF8 := by
  have key := valid_word (fun i => (w >>> (8 * UInt64.ofNat i)).toUInt8) hp hf (wordOk_byte hw)
  rw [wordCut_eq]
  split
  · rename_i hc
    refine key 8 (by omega) (fun i hi => ?_)
    obtain rfl : i = 7 := by omega
    exact (Bool.not_eq_true' _).mp hc
  · rename_i hc
    refine key 7 (by omega) (fun i hi => ?_)
    obtain rfl : i = 6 := by omega
    have hc : lead (w >>> (8 * UInt64.ofNat 7)).toUInt8 = true := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hc
    have o := (wordOk_byte hw 7 (by omega)).1
    have o : _ = lead (w >>> (8 * UInt64.ofNat 6)).toUInt8 := o
    show lead (w >>> (8 * UInt64.ofNat 6)).toUInt8 = false
    rw [← o, (Bool.and_eq_true_iff.mp hc).2]; simp

/-- Valida a partir de `p`, uma borda de caractere. `m` limita os caracteres conferidos um a um: quem passa dele recebe `false`. -/
def scanGo (b : ByteArray) (p e : USize) (h : e.toNat = b.size) (m : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h1 : p.toNat + 8 ≤ e.toNat then
      let w := b.ugetUInt64LE p (by omega)
      if wordOk w then (if wordCut w then scanGo b (p + 8) e h m k else scanGo b (p + 7) e h m k)
      else if m == 0 then false
      else match b.utf8DecodeChar? p.toNat with
        | some c => scanGo b (p + c.utf8Size.toUSize) e h (m - 1) k
        | none => false
    else if p < e then
      match b.utf8DecodeChar? p.toNat with
        | some c => scanGo b (p + c.utf8Size.toUSize) e h m k
        | none => false
    else true

theorem valid_char {b : ByteArray} {p : Nat} {c : Char} (h : b.utf8DecodeChar? p = some c) : (b.extract p (p + c.utf8Size)).IsValidUTF8 := by
  have hs : (b.utf8DecodeChar? p).isSome := by rw [h]; rfl
  have e : b.utf8DecodeChar p hs = c := by unfold ByteArray.utf8DecodeChar; simp [h]
  have := ByteArray.utf8EncodeChar_utf8DecodeChar (b := b) (i := p) (h := hs)
  rw [e] at this
  rw [← this]; exact Char.isValidUTF8_toByteArray_utf8EncodeChar

theorem scanGo_ok (b : ByteArray) (e : USize) (h : e.toNat = b.size) (k m : Nat) (p : USize) (hp : p.toNat ≤ e.toNat) (hk : scanGo b p e h m k = true) :
    (b.extract p.toNat b.size).IsValidUTF8 := by
  induction k generalizing p m with
  | zero => cases hk
  | succ k ih =>
    have hlt := e.toNat_lt_size
    have one : ∀ m, (match b.utf8DecodeChar? p.toNat with
        | some c => scanGo b (p + c.utf8Size.toUSize) e h m k
        | none => false) = true → (b.extract p.toNat b.size).IsValidUTF8 := by
      intro m hk
      split at hk
      · rename_i c hc
        have le := ByteArray.le_size_of_utf8DecodeChar?_eq_some hc
        have ec : c.utf8Size.toUSize.toNat = c.utf8Size := toNat_ofNat_lt (by omega)
        have ep : (p + c.utf8Size.toUSize).toNat = p.toNat + c.utf8Size := by rw [usize_toNat_add_lt _ _ (by rw [ec]; omega), ec]
        have r := ih m _ (by rw [ep]; omega) hk
        rw [ep] at r
        rw [extract_cut b (Nat.le_add_right _ _) le]
        exact (valid_char hc).append r
      · cases hk
    unfold scanGo at hk
    split at hk
    · rename_i h8
      dsimp only at hk
      split at hk
      · rename_i hw
        have key := valid_load (b := b) (p := p.toNat) (by omega)
          (fun i hi => (byte_of_join (fun k => b[p.toNat + k.val]'(by omega)) ⟨i, hi⟩).symm) hw
        split at hk
        · rename_i hc
          have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
          have ep : (p + 8).toNat = p.toNat + 8 := by rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
          have r := ih m _ (by rw [ep]; omega) hk
          rw [ep] at r
          rw [extract_cut b (q := p.toNat + 8) (by omega) (by omega)]
          exact ((ite_eq_left hc).mp key).append r
        · rename_i hc
          have e7 : (7 : USize).toNat = 7 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
          have ep : (p + 7).toNat = p.toNat + 7 := by rw [usize_toNat_add_lt _ _ (by rw [e7]; omega), e7]
          have r := ih m _ (by rw [ep]; omega) hk
          rw [ep] at r
          rw [extract_cut b (q := p.toNat + 7) (by omega) (by omega)]
          exact ((ite_eq_right hc).mp key).append r
      · split at hk
        · cases hk
        · exact one _ hk
    · split at hk
      · exact one _ hk
      · rename_i h2
        have : ¬ p.toNat < e.toNat := fun k => h2 (USize.lt_iff_toNat_lt.mpr k)
        rw [ByteArray.extract_eq_empty_iff.mpr (by omega)]; exact ByteArray.isValidUTF8_empty

/-- `validateUTF8`, mais rápida em textos com acentos. -/
def validate (b : ByteArray) : Bool :=
  (if h : b.size < 4294967296 then
    have big := USize.le_size
    scanGo b 0 (USize.ofNat b.size) (toNat_ofNat_lt (by omega)) (b.size / 128 + 8) (b.size + 1)
  else false) || b.validateUTF8

theorem validate_eq (b : ByteArray) : validate b = b.validateUTF8 := by
  unfold validate
  split
  · rename_i h
    have big := USize.le_size
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    refine ⟨fun k => k.elim (fun k => ByteArray.validateUTF8_eq_true_iff.mpr ?_) id, .inr⟩
    have := scanGo_ok b _ _ _ _ 0 (Nat.zero_le _) k
    simpa using this
  · rfl

/-- UTF-8 válido? Quase sempre o texto é ASCII, e isso se decide 8 bytes por vez. -/
def valid (b : ByteArray) : Bool :=
  if h : b.size < 4294967296 then
    have big := USize.le_size
    asciiGo b 0 (USize.ofNat b.size) (by rw [toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (b.size / 8 + 9) || validate b
  else b.validateUTF8

theorem valid_iff (b : ByteArray) (h : valid b = true) : b.IsValidUTF8 := by
  unfold valid at h
  split at h
  · rename_i hs
    have big := USize.le_size
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have := asciiGo_spec _ _ _ _ _ h
      have e := toNat_ofNat_lt (n := b.size) (by omega)
      have hl := ascii_valid b.data.toList (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact this j (by simp) (by rw [e]; simpa using hj))
      have e2 : b.data.toList.toByteArray = b := by apply ByteArray.ext; simp
      rwa [e2] at hl
    · rw [validate_eq] at h; exact ByteArray.validateUTF8_eq_true_iff.mp h
  · exact ByteArray.validateUTF8_eq_true_iff.mp h

/-- A posição `p` está entre dois caracteres (ou no fim)? -/
@[inline] def edge (b : ByteArray) (p : Nat) : Bool :=
  if h : p < b.size then decide (b[p].IsUTF8FirstByte) else true

/-- Num buffer válido, o trecho entre duas bordas é válido. -/
theorem extract_valid {b : ByteArray} (hv : b.IsValidUTF8) {p q : Nat} (h : p ≤ q) (hq : q ≤ b.size)
    (e1 : edge b p = true) (e2 : edge b q = true) : (b.extract p q).IsValidUTF8 := by
  let s : String := ⟨b, hv⟩
  have key : ∀ r, r ≤ b.size → edge b r = true → String.Pos.Raw.IsValid s ⟨r⟩ := by
    intro r hr he
    rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
    unfold edge at he
    split at he
    · rename_i hlt
      exact .inr ⟨hlt, of_decide_eq_true he⟩
    · exact .inl (String.Pos.Raw.ext (show r = b.size by omega))
  exact (String.Pos.Raw.isValidUTF8_extract_iff (s := s) ⟨p⟩ ⟨q⟩ h hq).mpr (.inr ⟨key p (by omega) e1, key q hq e2⟩)

end Utf8

/-! ## Linhas de uma coluna de texto -/

namespace TextBuf
variable {n m : Nat}

/-- Bytes UTF-8 válidos: as linhas podem ser comparadas pelos bytes. -/
def clean (s : TextBuf n) : Bool := Utf8.valid s.data

/-- O trecho da linha `i` existe e começa e termina entre caracteres. -/
@[inline] def rowOk (s : TextBuf n) (i : Fin n) : Bool :=
  decide (s.start i ≤ s.stop i) && decide (s.stop i ≤ s.data.size) && Utf8.edge s.data (s.start i) && Utf8.edge s.data (s.stop i)

theorem rowOk_iff {s : TextBuf n} {i : Fin n} (h : s.rowOk i = true) :
    s.start i ≤ s.stop i ∧ s.stop i ≤ s.data.size ∧ Utf8.edge s.data (s.start i) = true ∧ Utf8.edge s.data (s.stop i) = true := by
  simpa [rowOk, and_assoc] using h

/-- **O valor de uma linha boa são os bytes dela.** -/
theorem toByteArray_load {s : TextBuf n} (hc : s.clean = true) {i : Fin n} (h : s.rowOk i = true) :
    (s.load i).toByteArray = s.data.extract (s.start i) (s.stop i) := by
  obtain ⟨h1, h2, h3, h4⟩ := rowOk_iff h
  have hv := Utf8.extract_valid (Utf8.valid_iff _ hc) h1 h2 h3 h4
  unfold load Utf8.decode String.fromUTF8?
  rw [dite_eq_left hv]
  rfl

theorem start_lt (s : TextBuf n) (i : Fin n) : s.start i < 2 ^ 32 := UInt32.toNat_lt _
theorem stop_lt (s : TextBuf n) (i : Fin n) : s.stop i < 2 ^ 32 := UInt32.toNat_lt _

/-- Compara a linha `i` de `a` com a `j` de `b`. -/
@[inline] def cmpRow (a : TextBuf n) (b : TextBuf m) (i : Fin n) (j : Fin m) : Ordering :=
  if h : a.rowOk i = true ∧ b.rowOk j = true then
    Utf8.cmpFast a.data b.data (a.start i) (a.stop i) (b.start j) (b.stop j) (rowOk_iff h.1).2.1 (rowOk_iff h.2).2.1
      (a.start_lt i) (a.stop_lt i) (b.start_lt j) (b.stop_lt j)
  else compare (a.load i) (b.load j)

theorem cmpRow_eq {a : TextBuf n} {b : TextBuf m} (ha : a.clean = true) (hb : b.clean = true) (i : Fin n) (j : Fin m) :
    a.cmpRow b i j = compare (a.load i) (b.load j) := by
  unfold cmpRow
  split
  · rename_i h
    rw [Utf8.cmpFast_eq, ← toByteArray_load ha h.1, ← toByteArray_load hb h.2]; rfl
  · rfl

/-- Compara a linha `i` com o texto `y`, dado em bytes. -/
@[inline] def cmpLit (a : TextBuf n) (y : String) (yb : ByteArray) (i : Fin n) : Ordering :=
  if h : a.rowOk i = true ∧ yb.size < 4294967296 then
    Utf8.cmpFast a.data yb (a.start i) (a.stop i) 0 yb.size (rowOk_iff h.1).2.1 (Nat.le_refl _) (a.start_lt i) (a.stop_lt i)
      (by decide) h.2
  else compare (a.load i) y

theorem cmpLit_eq {a : TextBuf n} (ha : a.clean = true) (y : String) (i : Fin n) :
    a.cmpLit y y.toByteArray i = compare (a.load i) y := by
  unfold cmpLit
  split
  · rename_i h
    rw [Utf8.cmpFast_eq, ← toByteArray_load ha h.1, ByteArray.extract_zero_size]; rfl
  · rfl

end TextBuf

/-- O texto no layout Arrow com bytes válidos, pronto para os laços sobre bytes. -/
@[inline] def StrBuf.cleanText? {n : Nat} (s : StrBuf n) : Option {b : TextBuf n // b.clean = true ∧ ∀ i, b.load i = s.load i} :=
  match h : s.text? with
  | some b => if hc : b.clean = true then some ⟨b, hc, fun i => StrBuf.load_text? h i⟩ else none
  | none => none

/-! ## O núcleo -/

/-- Comparação de textos por coluna: `g x y = f (compare x y)`. -/
@[inline] def textKern (f : Ordering → Bool) (g : String → String → Bool) (hg : ∀ x y, g x y = f (compare x y)) :
    Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some (g x y)) where
  run {n} h a b :=
    let aVoltas := fun (_ : Unit) => (Kern2.total (t := .utf8) (u := .utf8) (v := .bool) g).run h a b
    match a, b with
    | .win a qa ha, .win b qb hb =>
      let a := Opd.winCol a qa ha
      let b := Opd.winCol b qb hb
      match StrBuf.text? a.data, StrBuf.text? b.data with
      | some sa, some sb =>
        if sa.clean && sb.clean then
          { data := Bitmap.ofFnB n (fun i => f (sa.cmpRow sb i i)) h, valid := andValid h a.valid b.valid }
        else aVoltas ()
      | _, _ => aVoltas ()
    | .win a qa ha, .lit (some y) =>
      let a := Opd.winCol a qa ha
      match StrBuf.text? a.data with
      | some sa =>
        if sa.clean then
          let yb := String.toByteArray y
          { data := Bitmap.ofFnB n (fun i => f (sa.cmpLit y yb i)) h, valid := a.valid }
        else aVoltas ()
      | none => aVoltas ()
    | .lit (some x), .win b qb hb =>
      let b := Opd.winCol b qb hb
      match StrBuf.text? b.data with
      | some sb =>
        if sb.clean then
          let xb := String.toByteArray x
          { data := Bitmap.ofFnB n (fun i => f (sb.cmpLit x xb i).swap) h, valid := b.valid }
        else aVoltas ()
      | none => aVoltas ()
    | _, _ => aVoltas ()
  ok {n} h a b i := by
    simp only
    have key : ∀ (v : Option (Bitmap n)) (p : Fin n → Bool), (⟨Bitmap.ofFnB n p h, v⟩ : Column .bool n).get i =
        if vget v i then some (p i) else none := by
      intro v p
      rw [get_bool]; simp only [Bitmap.ofFnB_eq, Bitmap.get_ofFn]
    split
    · rename_i Na a qa ha Nb b qb hb
      split
      · rename_i sa sb ea eb
        split
        · rename_i hc
          have hc := Bool.and_eq_true_iff.mp hc
          rw [key, TextBuf.cmpRow_eq hc.1 hc.2, ← hg, vget_andValid, StrBuf.load_text? ea, StrBuf.load_text? eb]
          rw [← Opd.get_winCol a, ← Opd.get_winCol b, Column.get_eq_vget (Opd.winCol a qa ha), Column.get_eq_vget (Opd.winCol b qb hb)]
          cases vget (Opd.winCol a qa ha).valid i <;> cases vget (Opd.winCol b qb hb).valid i <;> rfl
        · exact Kern2.ok _ h _ _ i
      · exact Kern2.ok _ h _ _ i
    · rename_i Na a qa ha y
      split
      · rename_i sa ea
        split
        · rename_i hc
          rw [key, TextBuf.cmpLit_eq hc, ← hg, StrBuf.load_text? ea]
          rw [← Opd.get_winCol a, Column.get_eq_vget (Opd.winCol a qa ha)]
          cases vget (Opd.winCol a qa ha).valid i <;> rfl
        · exact Kern2.ok _ h _ _ i
      · exact Kern2.ok _ h _ _ i
    · rename_i x Nb b qb hb
      split
      · rename_i sb eb
        split
        · rename_i hc
          rw [key, TextBuf.cmpLit_eq hc, ← Std.OrientedOrd.eq_swap, ← hg, StrBuf.load_text? eb]
          rw [← Opd.get_winCol b, Column.get_eq_vget (Opd.winCol b qb hb)]
          cases vget (Opd.winCol b qb hb).valid i <;> rfl
        · exact Kern2.ok _ h _ _ i
      · exact Kern2.ok _ h _ _ i
    · exact Kern2.ok _ h _ _ i

/-- `<` de textos. -/
def textLtK : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some (decide ((x : String) < y))) :=
  textKern (· == .lt) (fun x y => decide (x < y)) (fun x y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, Std.compare_eq_lt])

/-- `==` de textos. -/
def textEqK : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some ((x : String) == y)) :=
  textKern (· == .eq) (fun x y => x == y) (fun x y => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Std.compare_eq_iff_eq])

end Tabulean
