import Tabulean.Compute.TextCmp

/-! # Funções de texto pelos bytes

As funções de `.str` leem os bytes UTF-8 da linha no buffer, sem criar a `String`. Valem as condições
de `TextCmp`: buffer validado uma vez (`TextBuf.clean`) e linha entre bordas de caractere (`rowOk`).

A ponte entre bytes e caracteres é `enc l`, os bytes dos caracteres `l`. Cada caractere tem um só byte
inicial (`IsUTF8FirstByte`), o primeiro. Daí saem a contagem (`length_eq`), a posição do caractere `k`
(`advL_enc`) e o fato de que um trecho que começa num byte inicial começa num caractere (`enc_split`). -/

namespace Tabulean
namespace Utf8

/-- Os bytes dos caracteres `l`. -/
def enc (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar

@[simp] theorem enc_nil : enc [] = [] := rfl
theorem enc_cons (c : Char) (l : List Char) : enc (c :: l) = String.utf8EncodeChar c ++ enc l := by simp [enc]
theorem enc_append (l m : List Char) : enc (l ++ m) = enc l ++ enc m := by simp [enc]

theorem enc_toList (x : String) : enc x.toList = x.toByteArray.data.toList := by
  rw [← String.utf8Encode_toList, List.utf8Encode_eq_toByteArray]; simp [enc]

theorem utf8Encode_eq (l : List Char) : l.utf8Encode = (enc l).toByteArray := List.utf8Encode_eq_toByteArray

/-- É o byte inicial de um caractere? -/
@[inline] def first (x : UInt8) : Bool := decide x.IsUTF8FirstByte

/-- Um caractere é um byte inicial seguido de bytes que não são. -/
theorem char_bytes (c : Char) : ∃ z t, String.utf8EncodeChar c = z :: t ∧ first z = true ∧ ∀ y ∈ t, first y = false := by
  have key := fun i hi => UInt8.isUTF8FirstByte_getElem_utf8EncodeChar (c := c) (i := i) (hi := hi)
  cases h : String.utf8EncodeChar c with
  | nil => exact absurd h String.utf8EncodeChar_ne_nil
  | cons z t =>
    simp only [h] at key
    refine ⟨z, t, rfl, decide_eq_true ((key 0 (by simp)).mpr rfl), fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    refine decide_eq_false fun k => ?_
    have := (key (i + 1) (by simp; omega)).mp (by simpa using k)
    omega

/-- **O número de caracteres é o de bytes iniciais.** -/
theorem length_eq (l : List Char) : l.length = (enc l).countP first := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, h, hz, ht⟩ := char_bytes c
    have : t.countP first = 0 := List.countP_eq_zero.mpr fun y hy => by simp [ht y hy]
    rw [enc_cons, h, List.countP_append, List.countP_cons_of_pos hz, this, ← ih, List.length_cons]; omega

/-- O que sobra ao pular `k` caracteres. -/
def advL : List UInt8 → Nat → List UInt8
  | [], _ => []
  | z :: t, k => if first z then (match k with | 0 => z :: t | k + 1 => advL t k) else advL t k

theorem advL_skip (t r : List UInt8) (k : Nat) (h : ∀ y ∈ t, first y = false) : advL (t ++ r) k = advL r k := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (by simp)
    show (if first y then _ else advL (t ++ r) k) = _
    rw [hy]; exact ih fun y hy => h y (by simp [hy])

/-- **Pular `k` caracteres nos bytes é tirar `k` caracteres do texto.** -/
theorem advL_enc (l : List Char) (k : Nat) : advL (enc l) k = enc (l.drop k) := by
  induction l generalizing k with
  | nil => simp [advL]
  | cons c l ih =>
    obtain ⟨z, t, h, hz, ht⟩ := char_bytes c
    rw [enc_cons, h]
    show (if first z then _ else _) = _
    rw [hz]
    cases k with
    | zero => simp [enc_cons, h]
    | succ k =>
      show advL (t ++ enc l) k = _
      rw [advL_skip _ _ _ ht, ih, List.drop_succ_cons]

theorem enc_prefix {l m : List Char} : enc l <+: enc m ↔ l <+: m := by
  constructor
  · rintro ⟨b, h⟩
    refine List.isPrefix_of_utf8Encode_append_eq_utf8Encode b.toByteArray ?_
    rw [utf8Encode_eq, utf8Encode_eq, ← h, List.toByteArray_append]
  · rintro ⟨t, rfl⟩; exact ⟨enc t, (enc_append _ _).symm⟩

theorem enc_inj {l m : List Char} (h : enc l = enc m) : l = m :=
  (enc_prefix.mp (h ▸ List.prefix_refl _)).eq_of_length_le (enc_prefix.mp (h ▸ List.prefix_refl _)).length_le

/-- **Um resto que começa num byte inicial começa num caractere.** -/
theorem enc_split (x : List Char) (b r : List UInt8) (h : enc x = b ++ r) (hr : ∀ z t, r = z :: t → first z = true) :
    ∃ y, y <:+ x ∧ enc y = r := by
  induction x generalizing b with
  | nil =>
    have := List.append_eq_nil_iff.mp h.symm
    exact ⟨[], List.suffix_refl _, this.2.symm⟩
  | cons c x ih =>
    cases b with
    | nil => exact ⟨c :: x, List.suffix_refl _, h⟩
    | cons b0 b =>
      obtain ⟨z, t, hc, hz, ht⟩ := char_bytes c
      rw [enc_cons, hc] at h
      have h : t ++ enc x = b ++ r := (List.cons.inj h).2
      rcases List.append_eq_append_iff.mp h with ⟨a, rfl, h2⟩ | ⟨a, rfl, h2⟩
      · obtain ⟨y, hy, e⟩ := ih a h2
        exact ⟨y, hy.trans (List.suffix_cons _ _), e⟩
      · cases a with
        | nil => exact ⟨x, List.suffix_cons _ _, h2.symm⟩
        | cons a0 a => exact absurd (hr a0 _ h2) (by rw [ht a0 (by simp)]; simp)

theorem enc_head (p : List Char) (s : List UInt8) (hp : p ≠ []) : ∀ z t, enc p ++ s = z :: t → first z = true := by
  intro z t h
  cases p with
  | nil => exact absurd rfl hp
  | cons c p =>
    obtain ⟨z', t', hc, hz, _⟩ := char_bytes c
    rw [enc_cons, hc] at h
    cases h; exact hz

theorem enc_suffix {l m : List Char} : enc l <:+ enc m ↔ l <:+ m := by
  constructor
  · rintro ⟨b, h⟩
    by_cases hl : l = []
    · subst hl; exact List.nil_suffix
    · obtain ⟨y, hy, e⟩ := enc_split m b (enc l) h.symm (by simpa using enc_head l [] hl)
      rw [← enc_inj e]; exact hy
  · rintro ⟨t, rfl⟩; exact ⟨enc t, (enc_append _ _).symm⟩

theorem enc_infix {l m : List Char} : enc l <:+: enc m ↔ l <:+: m := by
  constructor
  · rintro ⟨b, s, h⟩
    by_cases hl : l = []
    · subst hl; exact List.nil_infix
    · obtain ⟨y, hy, e⟩ := enc_split m b (enc l ++ s) (by rw [← h, List.append_assoc]) (enc_head l s hl)
      exact (enc_prefix.mp ⟨s, e.symm⟩).isInfix.trans hy.isInfix
  · rintro ⟨s, t, rfl⟩; exact ⟨enc s, enc t, by simp only [enc_append]⟩

/-! ## Trechos do buffer -/

/-- Os bytes `b[p, e)`. -/
def bs (b : ByteArray) (p e : Nat) : List UInt8 := (b.data.toList.take e).drop p

theorem bs_extract (b : ByteArray) (p e : Nat) : (b.extract p e).data.toList = bs b p e := by
  simp [bs, List.drop_take, List.extract_eq_take_drop]

theorem extract_eq_iff {b c : ByteArray} {p e q f : Nat} : b.extract p e = c.extract q f ↔ bs b p e = bs c q f := by
  rw [← bs_extract, ← bs_extract]
  exact ⟨fun h => by rw [h], fun h => ByteArray.ext (Array.toList_inj.mp h)⟩

theorem length_bs {b : ByteArray} {p e : Nat} (he : e ≤ b.size) : (bs b p e).length = e - p := by
  have : b.data.toList.length = b.size := by simp
  rw [bs, List.length_drop, List.length_take]; omega

theorem bs_cons {b : ByteArray} {p e : Nat} (h : p < e) (he : e ≤ b.size) : bs b p e = b[p]'(by omega) :: bs b (p + 1) e := by
  have : b.data.toList.length = b.size := by simp
  unfold bs
  rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega)]
  simp; rfl

theorem bs_nil {b : ByteArray} {p e : Nat} (h : e ≤ p) : bs b p e = [] := by
  unfold bs; rw [List.drop_eq_nil_iff, List.length_take]; omega

theorem bs_drop (b : ByteArray) (p e k : Nat) : (bs b p e).drop k = bs b (p + k) e := by simp [bs]

theorem bs_take (b : ByteArray) (p e k : Nat) (h : p + k ≤ e) : (bs b p e).take k = bs b p (p + k) := by
  simp only [bs, List.take_drop, List.take_take]; rw [Nat.min_eq_left h]

theorem bs_split (b : ByteArray) {p q e : Nat} (h1 : p ≤ q) (h2 : q ≤ e) : bs b p q ++ bs b q e = bs b p e := by
  have := List.take_append_drop (q - p) (bs b p e)
  rwa [bs_take _ _ _ _ (by omega), bs_drop, show p + (q - p) = q by omega] at this


/-! ## Laços -/

/-- Quantos bytes iniciais há em `b[p, e)`, mais `a`. -/
def countU (b : ByteArray) (p e : USize) (he : e.toNat ≤ b.size) (a : UInt64) : UInt64 :=
  if h : p < e then
    countU b (p + 1) e he (if first (b.uget p (by have := USize.lt_iff_toNat_lt.mp h; omega)) then a + 1 else a)
  else a
termination_by e.toNat - p.toNat
decreasing_by rw [usize_toNat_succ p e h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem countU_eq (b : ByteArray) (p e : USize) (he : e.toNat ≤ b.size) (a : UInt64) :
    countU b p e he a = a + UInt64.ofNat ((bs b p.toNat e.toNat).countP first) := by
  induction p, a using countU.induct (b := b) (e := e) (he := he) with
  | case1 p a h ih =>
    have hp := USize.lt_iff_toNat_lt.mp h
    simp only [dite_eq_ite] at ih
    rw [countU, dite_eq_left h, ih, bs_cons hp he, List.countP_cons, usize_toNat_succ p e h]
    show _ = a + UInt64.ofNat (_ + if first (b.uget p (by omega)) then 1 else 0)
    split
    · rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
    · rfl
  | case2 p a h =>
    have hp := mt USize.lt_iff_toNat_lt.mpr h
    rw [countU, dite_eq_right h, bs_nil (by omega)]; simp

/-- A posição depois de pular `k` caracteres a partir de `p`, no máximo `e`. -/
def advU (b : ByteArray) (p e : USize) (he : e.toNat ≤ b.size) (k : Nat) : USize :=
  if h : p < e then
    if first (b.uget p (by have := USize.lt_iff_toNat_lt.mp h; omega)) then
      match k with
      | 0 => p
      | k + 1 => advU b (p + 1) e he k
    else advU b (p + 1) e he k
  else e
termination_by e.toNat - p.toNat
decreasing_by all_goals rw [usize_toNat_succ p e h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem advU_spec (b : ByteArray) (p e : USize) (he : e.toNat ≤ b.size) (k : Nat) (hp : p.toNat ≤ e.toNat) :
    p.toNat ≤ (advU b p e he k).toNat ∧ (advU b p e he k).toNat ≤ e.toNat ∧
      bs b (advU b p e he k).toNat e.toNat = advL (bs b p.toNat e.toNat) k := by
  induction hd : e.toNat - p.toNat generalizing p k with
  | zero =>
    have h : ¬ p < e := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [advU.eq_def, dite_eq_right h, bs_nil (Nat.le_refl _), bs_nil (by omega)]
    exact ⟨hp, Nat.le_refl _, rfl⟩
  | succ d ih =>
    have h : p < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have hs := usize_toNat_succ p e h
    have hc := bs_cons (b := b) (p := p.toNat) (e := e.toNat) (by omega) he
    rw [advU.eq_def, dite_eq_left h]
    by_cases hf : first (b.uget p (by omega)) = true
    · rw [ite_eq_left hf]
      cases k with
      | zero =>
        refine ⟨Nat.le_refl _, hp, ?_⟩
        rw [hc]; exact (ite_eq_left hf).symm
      | succ k =>
        obtain ⟨h1, h2, h3⟩ := ih (p + 1) k (by omega) (by omega)
        refine ⟨Nat.le_trans (by omega) h1, h2, h3.trans ?_⟩
        rw [hc, hs]; exact (ite_eq_left hf).symm
    · rw [ite_eq_right hf]
      obtain ⟨h1, h2, h3⟩ := ih (p + 1) k (by omega) (by omega)
      refine ⟨by omega, h2, h3.trans ?_⟩
      rw [hc, hs]; exact (ite_eq_right hf).symm

/-- `b[p, p + pb.size)` é `pb`? -/
@[inline] def eqAt (b pb : ByteArray) (p : Nat) (h : p + pb.size ≤ b.size) (hs : p + pb.size < 2 ^ 32) : Bool :=
  Utf8.cmpFast b pb p (p + pb.size) 0 pb.size h (Nat.le_refl _) (by omega) hs (by decide) (by omega) == .eq

theorem eqAt_iff {b pb : ByteArray} {p : Nat} {h hs} : eqAt b pb p h hs = true ↔ bs b p (p + pb.size) = pb.data.toList := by
  unfold eqAt
  rw [beq_iff_eq, cmpFast_eq, Std.compare_eq_iff_eq, extract_eq_iff, ← bs_extract pb, ByteArray.extract_zero_size]

/-- `pb`, cujo primeiro byte é `f`, aparece em `b` numa posição de `p` até antes de `e`? -/
def findU (b pb : ByteArray) (f : UInt8) (hpb : 0 < pb.size) (p e : USize) (he : e.toNat + pb.size ≤ b.size + 1)
    (hs : e.toNat + pb.size ≤ 2 ^ 32) : Bool :=
  if h : p < e then
    have hp := USize.lt_iff_toNat_lt.mp h
    if b.uget p (by omega) == f && eqAt b pb p.toNat (by omega) (by omega) then true
    else findU b pb f hpb (p + 1) e he hs
  else false
termination_by e.toNat - p.toNat
decreasing_by rw [usize_toNat_succ p e h]; omega

theorem findU_iff {b pb : ByteArray} {f : UInt8} {hpb : 0 < pb.size} (hf : pb[0] = f) {p e : USize} {he hs} :
    findU b pb f hpb p e he hs = true ↔ ∃ j, p.toNat ≤ j ∧ j < e.toNat ∧ bs b j (j + pb.size) = pb.data.toList := by
  induction hd : e.toNat - p.toNat generalizing p with
  | zero =>
    have h : ¬ p < e := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [findU, dite_eq_right h]
    exact ⟨fun h => (by cases h), fun ⟨j, h1, h2, _⟩ => by omega⟩
  | succ d ih =>
    have h : p < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have hp := USize.lt_iff_toNat_lt.mp h
    have hs' := usize_toNat_succ p e h
    have test : (b.uget p (by omega) == f && eqAt b pb p.toNat (by omega) (by omega)) = true ↔
        bs b p.toNat (p.toNat + pb.size) = pb.data.toList := by
      rw [Bool.and_eq_true, eqAt_iff]
      refine ⟨And.right, fun k => ⟨?_, k⟩⟩
      have hpl := bs_cons (b := pb) hpb (Nat.le_refl _)
      rw [← bs_extract, ByteArray.extract_zero_size] at hpl
      rw [bs_cons (by omega) (by omega), hpl] at k
      rw [beq_iff_eq, ← hf]; exact (List.cons.inj k).1
    rw [findU, dite_eq_left h]
    simp only
    split
    · rename_i k
      exact ⟨fun _ => ⟨p.toNat, Nat.le_refl _, hp, test.mp k⟩, fun _ => rfl⟩
    · rename_i k
      rw [ih (by omega), hs']
      constructor
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩
        refine ⟨j, ?_, h2, h3⟩
        by_cases e : p.toNat = j
        · subst e; exact absurd (test.mpr h3) k
        · omega

/-! ## Texto todo em ASCII: um byte por caractere -/

/-- Todos os bytes são menores que 128? -/
def asciiAll (b : ByteArray) : Bool :=
  if h : b.size < 4294967296 then
    have big := USize.le_size
    asciiGo b 0 (USize.ofNat b.size) (by rw [toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (b.size / 8 + 9)
  else false

theorem asciiAll_spec {b : ByteArray} (h : asciiAll b = true) (j : Nat) (hj : j < b.size) : b[j] < 0x80 := by
  unfold asciiAll at h
  split at h
  · have big := USize.le_size
    exact asciiGo_spec _ _ _ _ _ h j (by simp) (by rw [toNat_ofNat_lt (by omega)]; exact hj)
  · cases h

theorem valid_of_ascii {b : ByteArray} (h : asciiAll b = true) : valid b = true := by
  unfold asciiAll at h
  unfold valid
  split at h
  · rename_i hs; rw [dite_eq_left hs]; exact Bool.or_eq_true_iff.mpr (.inl h)
  · cases h

theorem mem_bs {b : ByteArray} {p e : Nat} {x : UInt8} (h : x ∈ bs b p e) : ∃ j, ∃ hj : j < b.size, b[j] = x := by
  have h : x ∈ b.data.toList := List.mem_of_mem_take (List.mem_of_mem_drop h)
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  exact ⟨j, by simpa using hj, by rw [← e]; simp; rfl⟩

theorem first_of_lt {x : UInt8} (h : x < 0x80) : first x = true := by
  have key : ∀ k : Fin 256, UInt8.ofNat k.val < 0x80 → first (UInt8.ofNat k.val) = true := by decide +kernel
  have := key ⟨x.toNat, x.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at this; exact this h

theorem first_bs {b : ByteArray} (h : asciiAll b = true) {p e : Nat} {x : UInt8} (hx : x ∈ bs b p e) : first x = true := by
  obtain ⟨j, hj, rfl⟩ := mem_bs hx
  exact first_of_lt (asciiAll_spec h j hj)

theorem advL_ascii (l : List UInt8) (k : Nat) (h : ∀ x ∈ l, first x = true) : advL l k = l.drop k := by
  induction l generalizing k with
  | nil => simp [advL]
  | cons z t ih =>
    show (if first z then _ else _) = _
    rw [h z (by simp)]
    cases k with
    | zero => rfl
    | succ k => exact ih k fun x hx => h x (by simp [hx])

/-! ## Contar e pular, com `a` = "o buffer é ASCII" -/

/-- Número de caracteres de `b[p, e)`. -/
@[inline] def count (b : ByteArray) (a : Bool) (p e : Nat) (he : e ≤ b.size) (hs : e < 2 ^ 32) : Nat :=
  if a then e - p else
    have big := USize.le_size
    (countU b (USize.ofNat p) (USize.ofNat e) (by rw [toNat_ofNat_lt (by omega)]; exact he) 0).toNat

theorem count_eq {b : ByteArray} {a : Bool} (ha : a = true → asciiAll b = true) {p e : Nat} {he hs} (hp : p ≤ e) :
    count b a p e he hs = (bs b p e).countP first := by
  have big := USize.le_size
  have hl := length_bs (p := p) he
  unfold count
  split
  · rename_i h
    rw [List.countP_eq_length.mpr fun x hx => first_bs (ha h) hx, hl]
  · simp only
    rw [countU_eq, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), UInt64.zero_add, UInt64.toNat_ofNat_of_lt']
    have := List.countP_le_length (p := first) (l := bs b p e)
    show _ < 2 ^ 64; omega

/-- Posição depois de pular `k` caracteres de `b[p, e)`. -/
@[inline] def skip (b : ByteArray) (a : Bool) (p e : Nat) (he : e ≤ b.size) (hs : e < 2 ^ 32) (k : Nat) : Nat :=
  if a then min (p + k) e else
    have big := USize.le_size
    (advU b (USize.ofNat p) (USize.ofNat e) (by rw [toNat_ofNat_lt (by omega)]; exact he) k).toNat

theorem skip_spec {b : ByteArray} {a : Bool} (ha : a = true → asciiAll b = true) {p e : Nat} {he hs} (k : Nat) (hp : p ≤ e) :
    p ≤ skip b a p e he hs k ∧ skip b a p e he hs k ≤ e ∧ bs b (skip b a p e he hs k) e = advL (bs b p e) k := by
  have big := USize.le_size
  unfold skip
  split
  · rename_i h
    refine ⟨by omega, by omega, ?_⟩
    rw [advL_ascii _ _ fun x hx => first_bs (ha h) hx, bs_drop]
    by_cases hk : p + k ≤ e
    · rw [Nat.min_eq_left hk]
    · rw [bs_nil (by omega), bs_nil (by omega)]
  · have := advU_spec b (USize.ofNat p) (USize.ofNat e) (by rw [toNat_ofNat_lt (by omega)]; exact he) k
      (by rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; exact hp)
    simpa only [toNat_ofNat_lt (show p < USize.size by omega), toNat_ofNat_lt (show e < USize.size by omega)] using this

/-! ## Do trecho para a `String` -/

/-- Um trecho com os bytes de `l` decodifica para `l`. -/
theorem decode_of_bs {b : ByteArray} {p e : Nat} {l : List Char} (h : bs b p e = enc l) : decode b p e = String.ofList l := by
  have hx : b.extract p e = l.utf8Encode := by
    rw [utf8Encode_eq, ← h, ← bs_extract]; apply ByteArray.ext; apply Array.toList_inj.mp; simp
  unfold decode String.fromUTF8?
  rw [dite_eq_left (hx ▸ ByteArray.isValidUTF8_utf8Encode)]
  exact String.toByteArray_inj.mp (hx.trans String.toByteArray_ofList.symm)

/-! ## Minúsculas em ASCII -/

/-- Minúscula de um byte ASCII. -/
@[inline] def lowerByte (x : UInt8) : UInt8 := if x - 65 < 26 then x + 32 else x

theorem char_of_byte {c : Char} (h : ∀ x ∈ String.utf8EncodeChar c, x < 0x80) : ∃ k : Fin 128, c = Char.ofNat k.val := by
  have key : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] := by decide +kernel
  obtain ⟨z, t, hc, _, _⟩ := char_bytes c
  have hz : z < 0x80 := h z (by simp [hc])
  have hz : z.toNat < 128 := UInt8.lt_iff_toNat_lt.mp hz
  have := enc_prefix (l := [Char.ofNat z.toNat]) (m := [c])
  rw [enc_cons, enc_cons, hc, key ⟨z.toNat, hz⟩, UInt8.ofNat_toNat] at this
  have := this.mp ⟨t, by simp⟩
  obtain ⟨_, e⟩ := this
  exact ⟨⟨z.toNat, hz⟩, (List.cons.inj e).1.symm⟩

end Utf8
end Tabulean
