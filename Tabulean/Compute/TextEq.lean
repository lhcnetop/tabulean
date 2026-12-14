import Tabulean.Compute.TextCmp

/-! # Coluna de texto igual a um literal

`textEqLitK` é o `==` de textos com um caminho direto para `coluna == literal`: compara o comprimento e os bytes de
cada linha com os do literal, sem validar o UTF-8 nem copiar o bloco. Não é preciso validar porque um trecho
inválido é decodificado com U+FFFD no lugar dos bytes ruins (`lossyGo_exact`): se o literal não tem esse caractere,
a linha só pode ser igual a ele com os mesmos bytes (`load_beq`). Os outros casos seguem por `textEqK`. -/

namespace Tabulean
namespace Utf8

/-- Bytes iguais dão palavras iguais. -/
theorem word_of_bytes {a b : ByteArray} {p q : USize} (ha : p.toNat + 8 ≤ a.size) (hb : q.toNat + 8 ≤ b.size)
    (h : ∀ j (hj : j < 8), a[p.toNat + j]'(by omega) = b[q.toNat + j]'(by omega)) : a.ugetUInt64LE p ha = b.ugetUInt64LE q hb := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [ByteArray.ugetUInt64LE, Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7]

/-- `a[p, pe) = b[q, qe)`? De 8 em 8 bytes; para na primeira palavra diferente. -/
def eqW (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) : Nat → Bool
  | 0 => cmpU a b p pe q qe ha hb == .eq
  | k + 1 =>
    if h : p.toNat + 8 ≤ pe.toNat ∧ q.toNat + 8 ≤ qe.toNat then
      a.ugetUInt64LE p (by omega) == b.ugetUInt64LE q (by omega) && eqW a b (p + 8) pe (q + 8) qe ha hb k
    else cmpU a b p pe q qe ha hb == .eq

theorem eqW_eq (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (k : Nat) :
    eqW a b p pe q qe ha hb k = (cmpGo a b p.toNat pe.toNat q.toNat qe.toNat ha hb == .eq) := by
  induction k generalizing p q with
  | zero => unfold eqW; rw [cmpU_eq]
  | succ k ih =>
    unfold eqW
    split
    · rename_i h
      have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
      have hp : (p + 8).toNat = p.toNat + 8 := by
        have := pe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
      have hq : (q + 8).toNat = q.toNat + 8 := by
        have := qe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
      by_cases hw : a.ugetUInt64LE p (by omega) = b.ugetUInt64LE q (by omega)
      · rw [ih, cmpGo_skip a b p.toNat pe.toNat q.toNat qe.toNat ha hb 8 h.1 h.2 (bytes_of_word (by omega) (by omega) hw)]
        simp only [hp, hq, beq_iff_eq.mpr hw, Bool.true_and]
      · rw [beq_eq_false_iff_ne.mpr hw, Bool.false_and]
        refine (beq_eq_false_iff_ne.mpr fun e => hw ?_).symm
        rw [cmpGo_eq] at e
        have e : a.extract p.toNat pe.toNat = b.extract q.toNat qe.toNat := Std.LawfulEqCmp.eq_of_compare e
        refine word_of_bytes _ _ fun j hj => ?_
        have h1 : j < (a.extract p.toNat pe.toNat).size := by rw [ByteArray.size_extract]; omega
        have h2 : j < (b.extract q.toNat qe.toNat).size := by rw [ByteArray.size_extract]; omega
        have : (a.extract p.toNat pe.toNat)[j] = (b.extract q.toNat qe.toNat)[j] := by congr 1
        simpa only [ByteArray.getElem_extract] using this
    · rw [cmpU_eq]

/-- O byte `j` da palavra lida em `p`. -/
theorem byte_of_word {a : ByteArray} {p : USize} (h : p.toNat + 8 ≤ a.size) (j : Nat) (hj : j < 8) :
    (a.ugetUInt64LE p h >>> (8 * UInt64.ofNat j)).toUInt8 = a[p.toNat + j]'(by omega) :=
  byte_of_join (fun k => a[p.toNat + k.val]'(by omega)) ⟨j, hj⟩

theorem bit_of_word {a : ByteArray} {p : USize} (h : p.toNat + 8 ≤ a.size) (j r : Nat) (hj : j < 8) (hr : r < 8) :
    (a.ugetUInt64LE p h).toBitVec.getLsbD (8 * j + r) = (a[p.toNat + j]'(by omega)).toBitVec.getLsbD r := by
  rw [← byte_of_word h j hj]
  have hs : ((8 * UInt64.ofNat j).toBitVec % 64#64).toNat = 8 * j := by
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  simp only [hr, decide_true, Bool.true_and]
  congr 1
  exact congrArg (· + r) hs.symm

/-- Se os `k` primeiros bytes são iguais, as palavras só diferem nos outros, que o deslocamento joga fora. -/
theorem shift_xor {a b : ByteArray} {p q : USize} (ha : p.toNat + 8 ≤ a.size) (hb : q.toNat + 8 ≤ b.size) (k : Nat) (hk : 0 < k) (hk8 : k ≤ 8)
    (h : ∀ j (hj : j < k), a[p.toNat + j]'(by omega) = b[q.toNat + j]'(by omega)) :
    (a.ugetUInt64LE p ha ^^^ b.ugetUInt64LE q hb) <<< UInt64.ofNat (64 - 8 * k) = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hs : ((UInt64.ofNat (64 - 8 * k)).toBitVec % 64#64).toNat = 64 - 8 * k := by
    match k, hk, hk8 with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => rfl
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hs' : ((UInt64.ofNat (64 - 8 * k)).toBitVec % 64).toNat = 64 - 8 * k := hs
  rw [hs']
  by_cases hlt : t < 64 - 8 * k
  · simp [hlt]
  · have e : t - (64 - 8 * k) = 8 * ((t - (64 - 8 * k)) / 8) + (t - (64 - 8 * k)) % 8 := by omega
    rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, e, bit_of_word ha _ _ (by omega) (by omega), bit_of_word hb _ _ (by omega) (by omega),
      h _ (by omega)]
    simp

/-! ### Decodificação sem substituição: os bytes são os do texto -/

theorem isCont_bounds (x : UInt8) (h : isCont x = true) : 128 ≤ x.toNat ∧ x.toNat < 192 := by
  have k : ∀ k : Fin 256, isCont (UInt8.ofNat k.val) = true → 128 ≤ (UInt8.ofNat k.val).toNat ∧ (UInt8.ofNat k.val).toNat < 192 := by
    decide +kernel
  simpa using k ⟨x.toNat, x.toNat_lt⟩ (by simpa using h)

theorem or_shift (a b k : Nat) (h : b < 2 ^ k) : (a <<< k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem toNat_ofNat_char {v : Nat} (h : v.isValidChar) : (Char.ofNat v).val.toNat = v := by
  unfold Char.ofNat; rw [dite_eq_left h]; rfl

theorem and_mask (c : UInt8) (k : Nat) (m : UInt8) (hm : m.toNat = 2 ^ k - 1) : (c &&& m).toNat = c.toNat % 2 ^ k := by
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem byte_eq {c : UInt8} {v : Nat} (h : v = c.toNat) : UInt8.ofNat v = c := by rw [h]; exact UInt8.ofNat_toNat

theorem enc1 {c0 : UInt8} (h : c0 < 0x80) : String.utf8EncodeChar (Char.ofNat c0.toNat) = [c0] := by
  have h := UInt8.lt_iff_toNat_lt.mp h
  have h : c0.toNat < 128 := h
  have e := toNat_ofNat_char (v := c0.toNat) (by unfold Nat.isValidChar; omega)
  unfold String.utf8EncodeChar
  simp only [e]
  rw [ite_eq_left (by omega), byte_eq rfl]

theorem enc2 {c0 c1 : UInt8} (h0 : 0xC2 ≤ c0) (h0' : c0 ≤ 0xDF) (h1 : isCont c1 = true) :
    String.utf8EncodeChar (Char.ofNat (((c0 &&& 0x1F).toNat <<< 6) ||| (c1 &&& 0x3F).toNat)) = [c0, c1] := by
  have a : 194 ≤ c0.toNat := UInt8.le_iff_toNat_le.mp h0
  have b : c0.toNat ≤ 223 := UInt8.le_iff_toNat_le.mp h0'
  obtain ⟨c, d⟩ := isCont_bounds c1 h1
  rw [and_mask c0 5 _ rfl, and_mask c1 6 _ rfl, or_shift _ _ 6 (by omega)]
  have e := toNat_ofNat_char (v := c0.toNat % 2 ^ 5 * 2 ^ 6 + c1.toNat % 2 ^ 6) (by unfold Nat.isValidChar; omega)
  unfold String.utf8EncodeChar
  simp only [e]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  · exact byte_eq (by omega)
  · congr 1; exact byte_eq (by omega)

theorem enc3 {c0 c1 c2 : UInt8} (h0 : 0xE0 ≤ c0) (h0' : c0 ≤ 0xEF) (h1 : isCont c1 = true) (h2 : isCont c2 = true)
    (hv : (((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat) ≥ 0x800 ∧
      ((((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat) < 0xD800 ∨
        (((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat) > 0xDFFF)) :
    String.utf8EncodeChar (Char.ofNat (((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat)) = [c0, c1, c2] := by
  have a : 224 ≤ c0.toNat := UInt8.le_iff_toNat_le.mp h0
  have b : c0.toNat ≤ 239 := UInt8.le_iff_toNat_le.mp h0'
  obtain ⟨c, d⟩ := isCont_bounds c1 h1
  obtain ⟨c', d'⟩ := isCont_bounds c2 h2
  rw [and_mask c0 4 _ rfl, and_mask c1 6 _ rfl, and_mask c2 6 _ rfl, Nat.or_assoc, or_shift (c1.toNat % 2 ^ 6) _ 6 (by omega),
    or_shift _ _ 12 (by omega)] at hv ⊢
  have e := toNat_ofNat_char (v := c0.toNat % 2 ^ 4 * 2 ^ 12 + (c1.toNat % 2 ^ 6 * 2 ^ 6 + c2.toNat % 2 ^ 6)) (by unfold Nat.isValidChar; omega)
  unfold String.utf8EncodeChar
  simp only [e]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  · exact byte_eq (by omega)
  · congr 1
    · exact byte_eq (by omega)
    · congr 1; exact byte_eq (by omega)

theorem enc4 {c0 c1 c2 c3 : UInt8} (h0 : 0xF0 ≤ c0) (h0' : c0 ≤ 0xF4) (h1 : isCont c1 = true) (h2 : isCont c2 = true) (h3 : isCont c3 = true)
    (hv : (((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) ||| ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat) ≥ 0x10000 ∧
      (((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) ||| ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat) ≤ 0x10FFFF) :
    String.utf8EncodeChar (Char.ofNat (((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) ||| ((c2 &&& 0x3F).toNat <<< 6) |||
      (c3 &&& 0x3F).toNat)) = [c0, c1, c2, c3] := by
  have a : 240 ≤ c0.toNat := UInt8.le_iff_toNat_le.mp h0
  have b : c0.toNat ≤ 244 := UInt8.le_iff_toNat_le.mp h0'
  obtain ⟨c, d⟩ := isCont_bounds c1 h1
  obtain ⟨c', d'⟩ := isCont_bounds c2 h2
  obtain ⟨c'', d''⟩ := isCont_bounds c3 h3
  rw [and_mask c0 3 _ rfl, and_mask c1 6 _ rfl, and_mask c2 6 _ rfl, and_mask c3 6 _ rfl, Nat.or_assoc, Nat.or_assoc,
    or_shift (c2.toNat % 2 ^ 6) _ 6 (by omega), or_shift (c1.toNat % 2 ^ 6) _ 12 (by omega), or_shift _ _ 18 (by omega)] at hv ⊢
  have e := toNat_ofNat_char (v := c0.toNat % 2 ^ 3 * 2 ^ 18 + (c1.toNat % 2 ^ 6 * 2 ^ 12 + (c2.toNat % 2 ^ 6 * 2 ^ 6 + c3.toNat % 2 ^ 6)))
    (by unfold Nat.isValidChar; omega)
  unfold String.utf8EncodeChar
  simp only [e]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  · exact byte_eq (by omega)
  · congr 1
    · exact byte_eq (by omega)
    · congr 1
      · exact byte_eq (by omega)
      · congr 1; exact byte_eq (by omega)

/-- O caractere que substitui bytes inválidos. -/
def fffd : Char := '�'

/-- Se a decodificação não pôs nenhum U+FFFD, os bytes são os do texto. -/
theorem lossyGo_exact (b : ByteArray) (stop i : Nat) (acc : String) (hs : stop ≤ b.size) :
    fffd ∈ (lossyGo b stop i acc).toList ∨
      (lossyGo b stop i acc).toList.flatMap String.utf8EncodeChar = acc.toList.flatMap String.utf8EncodeChar ++ (b.extract i stop).data.toList := by
  induction hm : stop - i using Nat.strongRecOn generalizing i acc with
  | ind m ih =>
    rw [lossyGo]
    split
    · rename_i hi
      -- um passo que consome os bytes `cs` do caractere `c`
      have step : ∀ (k : Nat) (c : Char) (cs : List UInt8), 0 < k → i + k ≤ stop → cs.length = k →
          (∀ j (h : j < cs.length), cs[j] = byteAt b (i + j)) → String.utf8EncodeChar c = cs →
          fffd ∈ (lossyGo b stop (i + k) (acc.push c)).toList ∨
            (lossyGo b stop (i + k) (acc.push c)).toList.flatMap String.utf8EncodeChar =
              acc.toList.flatMap String.utf8EncodeChar ++ (b.extract i stop).data.toList := by
        intro k c cs hk hle hl hc he
        refine (ih (stop - (i + k)) (by omega) (i + k) (acc.push c) rfl).imp_right fun h => ?_
        rw [h, String.toList_push, List.flatMap_append, List.append_assoc]
        congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, he]
        apply List.ext_getElem
        · simp [hl]; omega
        · intro j h1 h2
          rw [List.getElem_append]
          split
          · rename_i hj
            rw [hc j hj]
            have : i + j < b.size := by omega
            simp [byteAt, this]; rfl
          · rename_i hj
            simp only [hl] at hj ⊢
            simp
            congr 1; omega
      have bad : fffd ∈ (lossyGo b stop (i + 1) (acc.push '�')).toList := by
        have mono : ∀ (m i : Nat) (acc : String), stop - i = m → fffd ∈ acc.toList → fffd ∈ (lossyGo b stop i acc).toList := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro i acc hm h
            have g : ∀ (k : Nat) (c : Char), 0 < k → i < stop → fffd ∈ (lossyGo b stop (i + k) (acc.push c)).toList := fun k c hk hi =>
              ih (stop - (i + k)) (by omega) (i + k) _ rfl (by rw [String.toList_push]; exact List.mem_append_left _ h)
            rw [lossyGo]
            split
            · rename_i hi
              simp only
              repeat' split
              all_goals exact g _ _ (by omega) hi
            · exact h
        exact mono _ _ _ rfl (by rw [String.toList_push]; simp [fffd])
      simp only
      split
      · rename_i h0
        refine step 1 _ [byteAt b i] (by omega) (by omega) rfl ?_ (enc1 h0)
        intro j hj; have : j = 0 := by simpa using hj
        subst this; rfl
      · split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          refine step 2 _ [byteAt b i, byteAt b (i + 1)] (by omega) (by omega) rfl ?_ (enc2 h.1.1.1 h.1.1.2 h.2)
          intro j hj
          match j, hj with
          | 0, _ | 1, _ => rfl
        · split
          · rename_i h
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            refine step 3 _ [byteAt b i, byteAt b (i + 1), byteAt b (i + 2)] (by omega) (by omega) rfl ?_
              (enc3 h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.2 h.1.2 h.2)
            intro j hj
            match j, hj with
            | 0, _ | 1, _ | 2, _ => rfl
          · split
            · rename_i h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              refine step 4 _ [byteAt b i, byteAt b (i + 1), byteAt b (i + 2), byteAt b (i + 3)] (by omega) (by omega) rfl ?_
                (enc4 h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2)
              intro j hj
              match j, hj with
              | 0, _ | 1, _ | 2, _ | 3, _ => rfl
            · exact .inl bad
    · right
      have : (b.extract i stop).data.toList = [] := by
        rw [List.eq_nil_iff_length_eq_zero]; simp; omega
      rw [this, List.append_nil]

end Utf8

namespace StrBuf
variable {n : Nat}

/-- **Comparar com um literal sem U+FFFD é comparar os bytes**, com texto válido ou não. -/
theorem load_beq {s : StrBuf n} (hb : s.boxed = none) {y : String} (hy : Utf8.fffd ∉ y.toList) {i : Fin n} (h : s.stop i ≤ s.data.size) :
    (s.load i == y) = decide (s.data.extract (s.start i) (s.stop i) = y.toByteArray) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have e : s.load i = Utf8.decode s.data (s.start i) (s.stop i) := by unfold load; rw [hb]; rfl
  rw [e]
  unfold Utf8.decode String.fromUTF8?
  by_cases hv : (s.data.extract (s.start i) (s.stop i)).IsValidUTF8
  · rw [dite_eq_left hv]
    exact ⟨fun h => h ▸ rfl, fun h => String.toByteArray_inj.mp h⟩
  · rw [dite_eq_right hv]
    simp only [Nat.min_eq_left h]
    constructor
    · intro h'
      rcases Utf8.lossyGo_exact s.data (s.stop i) (s.start i) "" h with h1 | h1
      · rw [h'] at h1; exact absurd h1 hy
      · rw [h'] at h1
        rw [← String.utf8Encode_toList]
        apply ByteArray.ext
        apply Array.toList_inj.mp
        exact h1.symm
    · intro h'; exact absurd (h' ▸ y.isValidUTF8) hv

/-- O que `textEqLitK` confere uma vez por bloco. `yb` são os bytes do literal com pelo menos 8 de folga, `w` a primeira
palavra deles, e `sh` quanto deslocar para jogar fora os bytes de `w` que passam do fim do literal. -/
structure LitOk (s : StrBuf n) (y : String) (yb : ByteArray) (yn sz sz8 : USize) (w sh : UInt64) : Prop where
  boxed : s.boxed = none
  lit : Utf8.fffd ∉ y.toList
  bytes : yb.extract 0 yn.toNat = y.toByteArray
  pos : 0 < yn.toNat
  room : yn.toNat + 8 ≤ yb.size
  sz : sz.toNat = s.data.size
  sz8 : sz8.toNat + 8 = s.data.size
  w : w = yb.ugetUInt64LE 0 (by rw [show (0 : USize).toNat = 0 by simp]; omega)
  sh : sh = UInt64.ofNat (64 - 8 * min yn.toNat 8)

/-- A linha `i` é o texto `y`? O comprimento e a primeira palavra entram numa conta só, sem desvio; quase toda linha
diferente para nela. O resto dos bytes só é lido nas que passam. -/
@[inline] def eqLit {s : StrBuf n} {y : String} {yb : ByteArray} {yn sz sz8 : USize} {w sh : UInt64} (H : LitOk s y yb yn sz sz8 w sh)
    (i : Fin n) : Bool :=
  let p := (s.offsets.get ⟨i.val, by omega⟩).toUSize
  let e := (s.offsets.get ⟨i.val + 1, by omega⟩).toUSize
  if h : p ≤ sz8 ∧ p ≤ e ∧ e ≤ sz then
    let v := s.data.ugetUInt64LE p (by have := USize.le_iff_toNat_le.mp h.1; have := H.sz8; omega)
    if ((e - p) ^^^ yn).toUInt64 ||| ((v ^^^ w) <<< sh) == 0 then
      Utf8.eqW s.data yb p e 0 yn (H.sz ▸ USize.le_iff_toNat_le.mp h.2.2) (by have := H.room; omega) yb.size
    else false
  else s.load i == y

theorem eqLit_eq {s : StrBuf n} {y : String} {yb : ByteArray} {yn sz sz8 : USize} {w sh : UInt64} (H : LitOk s y yb yn sz sz8 w sh)
    (i : Fin n) : eqLit H i = (s.load i == y) := by
  unfold eqLit
  simp only
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 := USize.le_iff_toNat_le.mp h1
    have h3 := USize.le_iff_toNat_le.mp h3
    have ep : ((s.offsets.get ⟨i.val, by omega⟩).toUSize).toNat = s.start i := by simp [start]
    have ee : ((s.offsets.get ⟨i.val + 1, by omega⟩).toUSize).toNat = s.stop i := by simp [stop]
    have es := USize.toNat_sub_of_le _ _ h2
    have h2 := USize.le_iff_toNat_le.mp h2
    have z0 : (0 : USize).toNat = 0 := by simp
    have hz := H.sz
    have hz8 := H.sz8
    have hyb := H.room
    have hsz : (yb.extract 0 yn.toNat).size = yn.toNat := by rw [ByteArray.size_extract]; omega
    rw [load_beq H.boxed H.lit (by rw [← ee, ← hz]; exact h3)]
    split
    · rw [Utf8.eqW_eq, Utf8.cmpGo_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      simp only [ep, ee, z0, H.bytes]
      exact ⟨fun e => Std.LawfulEqCmp.eq_of_compare e, fun e => by rw [e]; exact Std.compare_self⟩
    · rename_i hne
      symm
      rw [decide_eq_false_iff_not, ← H.bytes]
      intro e
      apply hne
      have hlen := congrArg ByteArray.size e
      rw [hsz, ByteArray.size_extract] at hlen
      have e1 : (s.offsets.get ⟨i.val + 1, by omega⟩).toUSize - (s.offsets.get ⟨i.val, by omega⟩).toUSize = yn :=
        USize.toNat_inj.mp (by rw [es]; omega)
      have hb : ∀ j (hj : j < min yn.toNat 8), s.data[((s.offsets.get ⟨i.val, by omega⟩).toUSize).toNat + j]'(by omega) =
          yb[(0 : USize).toNat + j]'(by omega) := by
        intro j hj
        have h1 : j < (s.data.extract (s.start i) (s.stop i)).size := by rw [ByteArray.size_extract]; omega
        have h2 : j < (yb.extract 0 yn.toNat).size := by omega
        have : (s.data.extract (s.start i) (s.stop i))[j] = (yb.extract 0 yn.toNat)[j] := by congr 1
        simpa only [ByteArray.getElem_extract, ep, z0] using this
      have hp := H.pos
      have h8 : ((s.offsets.get ⟨i.val, by omega⟩).toUSize).toNat + 8 ≤ s.data.size := by omega
      have hx : ∀ w' sh' : UInt64, w' = yb.ugetUInt64LE 0 (by rw [z0]; omega) → sh' = UInt64.ofNat (64 - 8 * min yn.toNat 8) →
          (s.data.ugetUInt64LE (s.offsets.get ⟨i.val, by omega⟩).toUSize h8 ^^^ w') <<< sh' = 0 := by
        intro w' sh' e1 e2
        rw [e1, e2]
        exact Utf8.shift_xor _ _ (min yn.toNat 8) (by omega) (by omega) hb
      rw [e1, hx w sh H.w H.sh]
      simp
  · rfl

/-- `LitOk`, testado. -/
def litOk? (s : StrBuf n) (y : String) (yb : ByteArray) (yn sz sz8 : USize) (w sh : UInt64) : Decidable (LitOk s y yb yn sz sz8 w sh) :=
  if h : yn.toNat + 8 ≤ yb.size then
    decidable_of_iff (s.boxed.isNone = true ∧ Utf8.fffd ∉ y.toList ∧ yb.extract 0 yn.toNat = y.toByteArray ∧ 0 < yn.toNat ∧ sz.toNat = s.data.size ∧
        sz8.toNat + 8 = s.data.size ∧ w = yb.ugetUInt64LE 0 (by rw [show (0 : USize).toNat = 0 by simp]; omega) ∧ sh = UInt64.ofNat (64 - 8 * min yn.toNat 8))
      ⟨fun ⟨a, b, c, d, e, f, g, i⟩ => ⟨Option.isNone_iff_eq_none.mp a, b, c, d, h, e, f, g, i⟩,
        fun ⟨a, b, c, d, _, e, f, g, i⟩ => ⟨Option.isNone_iff_eq_none.mpr a, b, c, d, e, f, g, i⟩⟩
  else isFalse fun H => h H.room

end StrBuf

/-- A coluna `c` contra o texto `y`. `none` se não vale a pena (`StrBuf.LitOk`). -/
def litCol {n : Nat} (h : n * 8 < USize.size) (c : Column .utf8 n) (y : String) : Option (Column .bool n) :=
  let s : StrBuf n := c.data
  let yb := String.toByteArray y ++ ByteArray.replicate 8 0
  let yn := USize.ofNat (String.toByteArray y).size
  let sz := USize.ofNat s.data.size
  let sz8 := USize.ofNat (s.data.size - 8)
  let w := Raw.rd64 yb 0
  let sh := UInt64.ofNat (64 - 8 * min yn.toNat 8)
  match StrBuf.litOk? s y yb yn sz sz8 w sh with
  | isTrue H => some { data := Bitmap.ofFnB n (fun i => StrBuf.eqLit H i) h, valid := c.valid }
  | isFalse _ => none

theorem get_litCol {n : Nat} (h : n * 8 < USize.size) (c : Column .utf8 n) (y : String) {o : Column .bool n} (e : litCol h c y = some o)
    (i : Fin n) : o.get i = (c.get i).map fun x => ((x : String) == y) := by
  unfold litCol at e
  simp only at e
  split at e
  · cases e
    rw [get_bool, Column.get_eq_vget]
    simp only [Bitmap.ofFnB_eq, Bitmap.get_ofFn, StrBuf.eqLit_eq]
    cases vget c.valid i <;> rfl
  · cases e

/-- Trecho de uma coluna de texto, com os bytes do original. -/
def viewCol {n N : Nat} (a : Column .utf8 N) (q : Nat) (ha : 8 * q + n ≤ N) : Column .utf8 n :=
  if e : q = 0 ∧ n = N then e.2 ▸ a else { data := StrBuf.view a.data (8 * q) n ha, valid := a.valid.map fun v => v.slice q n ha }

theorem get_viewCol {n N : Nat} (a : Column .utf8 N) (q : Nat) (ha : 8 * q + n ≤ N) (i : Fin n) :
    (viewCol a q ha).get i = (Opd.win a q ha).get i := by
  unfold viewCol
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    exact (Opd.get_col a i).symm
  · obtain ⟨d, v⟩ := a
    cases v with
    | none => exact congrArg some (StrBuf.load_view d (8 * q) n ha i)
    | some v =>
      show (if (v.slice q n ha).get i then some (StrBuf.load _ i) else none) = if v.get _ then some (StrBuf.load d _) else none
      rw [Bitmap.get_slice, StrBuf.load_view]

/-- `==` de textos, direto nos bytes quando um lado é literal. -/
def textEqLitK : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (fun x y => some ((x : String) == y)) where
  run {n} h a b := match a, b with
    | .win a q ha, .lit (some y) => (litCol h (viewCol a q ha) y).getD (textEqK.run h (.win a q ha) (.lit (some y)))
    | .lit (some x), .win b q hb => (litCol h (viewCol b q hb) x).getD (textEqK.run h (.lit (some x)) (.win b q hb))
    | a, b => textEqK.run h a b
  ok {n} h a b i := by
    split
    · rename_i N a q ha y
      cases e : litCol h (viewCol a q ha) y with
      | none => exact textEqK.ok h _ _ i
      | some c =>
        rw [Option.getD_some, get_litCol h _ y e, get_viewCol]
        simp only [Opd.get]
        cases a.get _ <;> rfl
    · rename_i x N b q hb
      cases e : litCol h (viewCol b q hb) x with
      | none => exact textEqK.ok h _ _ i
      | some c =>
        rw [Option.getD_some, get_litCol h _ x e, get_viewCol]
        simp only [Opd.get]
        cases b.get _ with
        | none => rfl
        | some z => show some ((z : String) == x) = some ((x : String) == z); rw [Bool.beq_comm]
    · exact textEqK.ok h _ _ i

end Tabulean
