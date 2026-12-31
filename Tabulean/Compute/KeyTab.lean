import Tabulean.Compute.ChainSide
import Tabulean.Compute.Cells
import Tabulean.Compute.GroupBy

/-! # Join por posição, para chaves de faixa pequena

Quando os códigos da direita cabem numa faixa pequena, a posição da chave na tabela é `código - menor`: sem hash, sem cadeia e sem comparar
chaves. A subtração é a de 64 bits, que dá a volta: ela é injetiva, então negativos e extremos não precisam de cuidado.

* `bitsDe`: um bit por valor da faixa, ligado se a direita tem o valor. Responde se há par (`temBit_eq`).
* `linhasDe`: um `u32` por valor: `0` se a direita não o tem, `r + 1` se só a linha `r` o tem, `DUP` se mais de uma (`linhaEm_spec`).

As duas são dobras por célula (`Cells.fold`), e as provas saem de `Cells.get_fold`. `faixa?` procura a faixa, e `range_spec` prova que
toda chave válida está nela. -/

namespace Tabulean
open Raw

/-- Validade sem `Column` (um objeto a menos nos laços). -/
@[inline] def validOf {n : Nat} (v : Option (Bitmap n)) (i : Fin n) : Bool :=
  match v with
  | none => true
  | some b => b.get i

namespace KeyTab
variable {nl nr : Nat}

theorem any_filter {α : Type} (p : α → Bool) (l : List α) : l.any p = !(l.filter p).isEmpty := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.any_cons, List.filter_cons]; cases p r <;> simp [ih]

/-! ## A faixa -/

/-- O menor e o maior código das linhas válidas, na ordem dos inteiros com sinal, com o bit do sinal trocado. -/
def range {n : Nat} (b : Buf UInt64 n) (v : Option (Bitmap n)) (T : Nat) : UInt64 × UInt64 :=
  let bloco (f : (hi : USize) → hi.toNat ≤ n → USize → UInt64 × UInt64) (q : Fin T) : UInt64 × UInt64 :=
    let hi := USize.ofNat (cut n T (q.val + 1))
    if hhi : hi.toNat ≤ n then f hi hhi (USize.ofNat (cut n T q.val)) else (0xFFFFFFFFFFFFFFFF, 0)
  let junta (a r : UInt64 × UInt64) : UInt64 × UInt64 := (if r.1 < a.1 then r.1 else a.1, if a.2 < r.2 then r.2 else a.2)
  match v with
  | none => parCombine T (bloco fun hi hhi lo => Hash.keyRange (fun i => b.get i + 0x8000000000000000) (fun _ => true) lo hi hhi 0xFFFFFFFFFFFFFFFF 0)
      junta (0xFFFFFFFFFFFFFFFF, 0) T
  | some v => parCombine T (bloco fun hi hhi lo => Hash.keyRange (fun i => b.get i + 0x8000000000000000) v.get lo hi hhi 0xFFFFFFFFFFFFFFFF 0)
      junta (0xFFFFFFFFFFFFFFFF, 0) T

theorem cut_find {n T : Nat} (hT : 0 < T) (i : Nat) (hi : i < n) : ∃ q, q < T ∧ cut n T q ≤ i ∧ i < cut n T (q + 1) := by
  have key : ∀ t, i < cut n T t → ∃ q, q < t ∧ cut n T q ≤ i ∧ i < cut n T (q + 1) := by
    intro t
    induction t with
    | zero => intro h; simp [cut] at h
    | succ t ih =>
      intro h
      by_cases ht : i < cut n T t
      · obtain ⟨q, h1, h2⟩ := ih ht; exact ⟨q, by omega, h2⟩
      · exact ⟨t, by omega, by omega, h⟩
  exact key T (by rw [cut, Nat.mul_div_cancel_left _ hT]; exact hi)

theorem cut_le {n T t : Nat} (h : t ≤ T) : cut n T t ≤ n := by
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · subst h0; simp [cut]
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right n h)

theorem junta_le {a r : UInt64 × UInt64} {k : UInt64} (h : (a.1 ≤ k ∧ k ≤ a.2) ∨ (r.1 ≤ k ∧ k ≤ r.2)) :
    (if r.1 < a.1 then r.1 else a.1) ≤ k ∧ k ≤ (if a.2 < r.2 then r.2 else a.2) := by
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at h ⊢
  constructor <;> split <;> omega

/-- **`range` cobre os códigos de todas as linhas válidas.** -/
theorem range_spec {n : Nat} (b : Buf UInt64 n) (v : Option (Bitmap n)) {T : Nat} (hT : 0 < T) (i : Fin n) (hv : validOf v i = true) :
    (range b v T).1 ≤ b.get i + 0x8000000000000000 ∧ b.get i + 0x8000000000000000 ≤ (range b v T).2 := by
  have hn : n < USize.size := by have := b.size_eq; have := b.lt_usize; have : Word.width UInt64 = 8 := rfl; simp only [this] at *; omega
  obtain ⟨q, q1, q2, q3⟩ := cut_find hT i.val i.isLt
  have c1 : cut n T (q + 1) ≤ n := cut_le q1
  have u1 : (USize.ofNat (cut n T q)).toNat = cut n T q := toNat_ofNat_lt (by omega)
  have u2 : (USize.ofNat (cut n T (q + 1))).toNat = cut n T (q + 1) := toNat_ofNat_lt (by omega)
  let key : Fin n → UInt64 := fun i => b.get i + 0x8000000000000000
  let P : UInt64 × UInt64 → Prop := fun a => a.1 ≤ key i ∧ key i ≤ a.2
  have go : ∀ valid : Fin n → Bool, valid i = true →
      P (parCombine T (fun q : Fin T =>
        if hhi : (USize.ofNat (cut n T (q.val + 1))).toNat ≤ n then
          Hash.keyRange key valid (USize.ofNat (cut n T q.val)) (USize.ofNat (cut n T (q.val + 1))) hhi 0xFFFFFFFFFFFFFFFF 0
        else (0xFFFFFFFFFFFFFFFF, 0)) (fun a r => (if r.1 < a.1 then r.1 else a.1, if a.2 < r.2 then r.2 else a.2)) (0xFFFFFFFFFFFFFFFF, 0) T) := by
    intro valid hv
    rw [parCombine_eq]
    refine foldR_all _ (fun a t => t.val = q → P a) (fun a t ht => ?_) (fun a t t' h ht => ?_) _ ⟨q, q1⟩ rfl
    · subst ht
      have := (Hash.keyRange_spec key valid _ (by rw [u2]; exact c1) _ (USize.ofNat (cut n T t.val)) 0xFFFFFFFFFFFFFFFF 0 rfl).2.2 i.val i.isLt
        (by omega) (by omega) hv
      simp only [u2, c1, dite_true]
      exact junta_le (.inr this)
    · exact junta_le (.inl (h ht))
  cases v with
  | none => exact go _ rfl
  | some v => exact go _ hv

/-- A posição na faixa não depende do deslocamento do sinal. -/
theorem sub_flip (x m : UInt64) : x - (m + 0x8000000000000000) = (x + 0x8000000000000000) - m := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.reduceToNat]
  have := x.toNat_lt; have := m.toNat_lt
  omega

/-- O código de uma linha válida fica a no máximo `maior - menor` do menor. -/
theorem range_sub_le {n : Nat} (b : Buf UInt64 n) (v : Option (Bitmap n)) {T : Nat} (hT : 0 < T) (i : Fin n) (hv : validOf v i = true) :
    (range b v T).1 ≤ (range b v T).2 ∧ (b.get i - ((range b v T).1 + 0x8000000000000000)).toNat ≤ ((range b v T).2 - (range b v T).1).toNat := by
  obtain ⟨h1, h2⟩ := range_spec b v hT i hv
  rw [sub_flip]
  generalize b.get i + 0x8000000000000000 = k at h1 h2 ⊢
  have h3 := UInt64.le_trans h1 h2
  refine ⟨h3, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_sub_of_le _ _ h3]
  have := UInt64.le_iff_toNat_le.mp h2
  omega

/-- Uma faixa em que está todo código válido: `lo`, e até `R` depois dele. -/
structure Faixa (v : Option (Bitmap nr)) (code : Buf UInt64 nr) where
  lo : UInt64
  R : Nat
  cheia : 0 < R
  small : R * 8 < USize.size
  ok : ∀ r, validOf v r = true → (code.get r - lo).toNat < R

/-- Olha 1024 linhas espalhadas: a faixa delas já passa de `lim`? Evita ler tudo quando as chaves são espalhadas. -/
def larga (v : Option (Bitmap nr)) (code : Buf UInt64 nr) (lim : UInt64) : Bool :=
  let step := nr / 1024
  let (mn, mx) := foldR (n := 1024) (fun (a : UInt64 × UInt64) j =>
    if h : j.val * step < nr then
      if validOf v ⟨_, h⟩ then
        let x := code.get ⟨_, h⟩ + 0x8000000000000000
        (if x < a.1 then x else a.1, if a.2 < x then x else a.2)
      else a
    else a) 0 1024 (0xFFFFFFFFFFFFFFFF, 0)
  mn < mx && lim ≤ mx - mn

/-- A faixa dos códigos válidos, se tiver no máximo `lim` valores. -/
def faixa? (v : Option (Bitmap nr)) (code : Buf UInt64 nr) (lim T : Nat) : Option (Faixa v code) :=
  if h : lim < 2 ^ 32 ∧ lim * 8 < USize.size then
    let T := if nr < 65536 then 1 else T
    if 65536 ≤ nr && larga v code (UInt64.ofNat lim) then none else
    let r := range code v (max 1 T)
    -- sem linha válida, a faixa é vazia
    let d := if r.1 ≤ r.2 then r.2 - r.1 else 0
    if hd : d.toNat < lim then
      some { lo := r.1 + 0x8000000000000000, R := d.toNat + 1, cheia := Nat.succ_pos _, small := by omega
             ok := fun i hi => by
              have ⟨h1, h2⟩ := range_sub_le code v (T := max 1 T) (by omega) i hi
              simp only [d, r, h1, ite_true]
              omega }
    else none
  else none

namespace Faixa
variable {v : Option (Bitmap nr)} {code : Buf UInt64 nr}

/-- A posição de um código, se está na faixa. -/
@[inline] def pos (F : Faixa v code) (k : UInt64) : UInt64 := k - F.lo

/-- Dois códigos na mesma posição são iguais. -/
theorem pos_inj (F : Faixa v code) (a b : UInt64) : F.pos a = F.pos b ↔ a = b := UInt64.sub_left_inj _

theorem pos_lt (F : Faixa v code) (r : Fin nr) (h : validOf v r = true) : (F.pos (code.get r)).toNat < F.R := F.ok r h

/-- A posição da linha direita `r`; a das inválidas é `0`. -/
@[inline] def posR (F : Faixa v code) (r : Fin nr) : UInt64 := if validOf v r then F.pos (code.get r) else 0

theorem posR_lt (F : Faixa v code) (r : Fin nr) : (F.posR r).toNat < F.R := by
  unfold posR
  split
  · rename_i h; exact F.ok r h
  · exact F.cheia

theorem toNat_R (F : Faixa v code) : (UInt64.ofNat F.R).toNat = F.R :=
  UInt64.toNat_ofNat_of_lt' (by have := F.small; have := USize.size_le; show _ < 2 ^ 64; omega)

end Faixa

/-! ## Um bit por valor -/

/-- O bit `o % 64`. -/
@[inline] def bitDe (o : UInt64) : UInt64 := 1 <<< (o &&& 63)

/-- O bit `o % 64` de `x`. -/
@[inline] def leBit (x o : UInt64) : Bool := (x >>> (o &&& 63)) &&& 1 == 1

theorem and63 (o : UInt64) : (o &&& 63).toNat = o.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem leBit_eq (x o : UInt64) : leBit x o = x.toNat.testBit (o.toNat % 64) := by
  unfold leBit
  have h : ((x >>> (o &&& 63)) &&& 1).toNat = (x.toNat >>> (o.toNat % 64)) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, and63, Nat.mod_mod]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]
  rfl

theorem leBit_or (x y o : UInt64) : leBit (x ||| y) o = (leBit x o || leBit y o) := by
  rw [leBit_eq, leBit_eq, leBit_eq, UInt64.toNat_or, Nat.testBit_or]

theorem leBit_zero (o : UInt64) : leBit 0 o = false := by rw [leBit_eq]; exact Nat.zero_testBit _

theorem leBit_bitDe (p o : UInt64) : leBit (bitDe p) o = decide (p.toNat % 64 = o.toNat % 64) := by
  have h64 : p.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have e : (bitDe p).toNat = 2 ^ (p.toNat % 64) := by
    unfold bitDe
    rw [UInt64.toNat_shiftLeft, and63, Nat.mod_mod, Nat.shiftLeft_eq]
    show 1 * _ % _ = _
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h64)
  rw [leBit_eq, e, Nat.testBit_two_pow]

/-- Palavras de 64 bits para a faixa. -/
@[inline] def palavras (R : Nat) : Nat := R / 64 + 1

/-- Tabelas que se podem encher ao mesmo tempo sem gastar, somadas, mais que um byte por linha da direita. -/
@[inline] def tarefas (nr bytes T : Nat) : Nat := if nr < 65536 then 1 else min T (nr / bytes)

theorem celula_lt {R : Nat} (hR : R * 8 < USize.size) {o : UInt64} (h : o.toNat < R) :
    (o >>> 6).toUSize.toNat = o.toNat / 64 ∧ (o >>> 6).toUSize.toNat < palavras R := by
  have e : (o >>> 6).toNat = o.toNat / 64 := by
    rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 6
  have : (o >>> 6).toUSize.toNat = o.toNat / 64 := by
    rw [UInt64.toNat_toUSize, e]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  unfold palavras
  exact ⟨this, by omega⟩

section Bits
variable {v : Option (Bitmap nr)} {code : Buf UInt64 nr}

/-- Os valores da direita, um bit por valor da faixa. -/
@[inline] def bitsDe (F : Faixa v code) (hr : nr < USize.size) (T : Nat) : Buf UInt64 (palavras F.R) :=
  Cells.fold (fun r => (F.posR r >>> 6).toUSize) (fun r => (celula_lt F.small (F.posR_lt r)).2) (· ||| ·) 0
    (fun r => if validOf v r then bitDe (F.pos (code.get r)) else 0)
    (by have := F.small; have := USize.le_size; unfold palavras; show (F.R / 64 + 1) * 8 < _; omega) hr (tarefas nr (palavras F.R * 8) T)

/-- O bit da chave `k` está ligado? Fora da faixa, não. -/
@[inline] def temBit (F : Faixa v code) (b : Buf UInt64 (palavras F.R)) (RU : UInt64) (hRU : RU.toNat = F.R) (k : UInt64) : Bool :=
  let o := F.pos k
  if h : o < RU then
    have hc := (celula_lt F.small (o := o) (by have := UInt64.lt_iff_toNat_lt.mp h; omega)).2
    leBit (Word.uread b.bytes (o >>> 6).toUSize ⟨Buf.idx_bound b.size_eq _ hc, b.lt_usize⟩) o
  else false

theorem foldl_or (f : Fin nr → UInt64) (o : UInt64) (l : List (Fin nr)) (a : UInt64) :
    leBit (l.foldl (fun a r => a ||| f r) a) o = (leBit a o || l.any fun r => leBit (f r) o) := by
  induction l generalizing a with
  | nil => simp
  | cons r l ih => rw [List.foldl_cons, ih, leBit_or, List.any_cons, Bool.or_assoc]

/-- **O bit diz se alguma linha válida da direita tem a chave.** -/
theorem temBit_eq (F : Faixa v code) (hr : nr < USize.size) (T : Nat) (RU : UInt64) (hRU : RU.toNat = F.R) (k : UInt64) :
    temBit F (bitsDe F hr T) RU hRU k = (List.finRange nr).any fun r => validOf v r && code.get r == k := by
  unfold temBit
  simp only
  split
  · rename_i h
    have h := UInt64.lt_iff_toNat_lt.mp h
    rw [hRU] at h
    obtain ⟨e, hc⟩ := celula_lt F.small h
    rw [Word.uread_eq]
    show leBit ((bitsDe F hr T).get ⟨_, hc⟩) _ = _
    unfold bitsDe
    rw [Cells.get_fold _ _ _ _ _ _ _ _ (fun a b c => UInt64.or_assoc a b c) (fun a => UInt64.zero_or) (fun a => UInt64.or_zero), foldl_or, leBit_zero,
      Bool.false_or, List.any_filter]
    congr 1; funext r
    cases hv : validOf v r with
    | false => simp [leBit_zero]
    | true =>
      have hp : F.posR r = F.pos (code.get r) := by unfold Faixa.posR; rw [hv]; rfl
      simp only [ite_true, Bool.true_and, leBit_bitDe]
      rw [hp, (celula_lt F.small (F.pos_lt r hv)).1, e, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_iff, ← F.pos_inj,
        ← UInt64.toNat_inj]
      show (F.pos (code.get r)).toNat / 64 = _ ∧ _ ↔ _
      omega
  · rename_i h
    refine (List.any_eq_false.mpr fun r _ hr => h ?_).symm
    rw [Bool.and_eq_true, beq_iff_eq] at hr
    have := F.ok r hr.1
    rw [UInt64.lt_iff_toNat_lt, hRU]
    rw [← hr.2]; exact this

end Bits

/-! ## Uma linha por valor -/

/-- Junta dois códigos de `Chain.rowsOf`: `0` é nenhuma linha, e duas linhas são `DUP`. -/
@[inline] def junta (a b : UInt32) : UInt32 := if a == 0 then b else if b == 0 then a else Chain.DUP

theorem junta_assoc (a b c : UInt32) : junta (junta a b) c = junta a (junta b c) := by
  have h : (Chain.DUP == 0) = false := rfl
  unfold junta
  cases ha : a == 0 <;> cases hb : b == 0 <;> cases hc : c == 0 <;> simp [ha, hb, hc, h]

theorem zero_junta (a : UInt32) : junta 0 a = a := rfl
theorem junta_zero (a : UInt32) : junta a 0 = a := by
  unfold junta; cases h : a == 0 with
  | false => rfl
  | true => exact (eq_of_beq h).symm

/-- Os códigos de uma lista de linhas, juntados: nenhuma, uma, ou `DUP`. -/
theorem foldl_junta (hr32 : nr < 2 ^ 32 - 1) (l : List (Fin nr)) (h : l.foldl (fun a r => junta a (UInt32.ofNat r.val + 1)) 0 ≠ Chain.DUP) :
    l = Chain.rowsOf nr (l.foldl (fun a r => junta a (UInt32.ofNat r.val + 1)) 0) := by
  have dup : ∀ l : List (Fin nr), l.foldl (fun a r => junta a (UInt32.ofNat r.val + 1)) Chain.DUP = Chain.DUP := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.foldl_cons, show junta Chain.DUP (UInt32.ofNat r.val + 1) = Chain.DUP from ?_, ih]
      unfold junta
      rw [beq_eq_false_iff_ne.mpr (Chain.code_eq hr32 r).1]; rfl
  cases l with
  | nil => exact (Chain.rowsOf_zero hr32).symm
  | cons r l =>
    rw [List.foldl_cons, zero_junta] at h ⊢
    cases l with
    | nil => exact (Chain.code_eq hr32 r).2.2.symm
    | cons q l =>
      refine absurd ?_ h
      rw [List.foldl_cons, show junta (UInt32.ofNat r.val + 1) (UInt32.ofNat q.val + 1) = Chain.DUP from ?_, dup]
      unfold junta
      rw [beq_eq_false_iff_ne.mpr (Chain.code_eq hr32 r).1, beq_eq_false_iff_ne.mpr (Chain.code_eq hr32 q).1]; rfl

section Linhas
variable {v : Option (Bitmap nr)} {code : Buf UInt64 nr}

theorem celula32 {R : Nat} (hR : R * 8 < USize.size) {o : UInt64} (h : o.toNat < R) : o.toUSize.toNat = o.toNat := by
  rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)

/-- A linha da direita de cada valor da faixa. -/
@[inline] def linhasDe (F : Faixa v code) (hr : nr < USize.size) (T : Nat) : Buf UInt32 F.R :=
  Cells.fold (fun r => (F.posR r).toUSize) (fun r => by rw [celula32 F.small (F.posR_lt r)]; exact F.posR_lt r) junta 0
    (fun r => if validOf v r then UInt32.ofNat r.val + 1 else 0)
    (by have := F.small; show F.R * 4 < _; omega) hr (tarefas nr (F.R * 4) T)

/-- A linha da chave `k`: `0` se não há, `DUP` se há mais de uma. -/
@[inline] def linhaEm (F : Faixa v code) (b : Buf UInt32 F.R) (RU : UInt64) (hRU : RU.toNat = F.R) (k : UInt64) : UInt32 :=
  let o := F.pos k
  if h : o < RU then
    have hc : o.toUSize.toNat < F.R := by
      have h := UInt64.lt_iff_toNat_lt.mp h
      rw [hRU] at h
      rw [celula32 F.small h]; exact h
    Word.uread b.bytes o.toUSize ⟨Buf.idx_bound b.size_eq _ hc, b.lt_usize⟩
  else 0

theorem foldl_valid (p : Fin nr → Bool) (f : Fin nr → UInt32) (l : List (Fin nr)) (a : UInt32) :
    l.foldl (fun a r => junta a (if p r then f r else 0)) a = (l.filter p).foldl (fun a r => junta a (f r)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldl_cons, List.filter_cons, ih]
    cases p r with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ite_false, junta_zero]

/-- **A tabela guarda a única linha válida com a chave**, se não há duas. -/
theorem linhaEm_spec (F : Faixa v code) (hr : nr < USize.size) (hr32 : nr < 2 ^ 32 - 1) (T : Nat) (RU : UInt64) (hRU : RU.toNat = F.R)
    (k : UInt64) (hd : linhaEm F (linhasDe F hr T) RU hRU k ≠ Chain.DUP) :
    ((List.finRange nr).filter fun r => validOf v r && code.get r == k) = Chain.rowsOf nr (linhaEm F (linhasDe F hr T) RU hRU k) := by
  unfold linhaEm at hd ⊢
  simp only at hd ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hd
    have h := UInt64.lt_iff_toNat_lt.mp h
    rw [hRU] at h
    have e := celula32 F.small h
    have hc : (F.pos k).toUSize.toNat < F.R := by rw [e]; exact h
    have g : (linhasDe F hr T).get ⟨_, hc⟩ = ((List.finRange nr).filter fun r => validOf v r && code.get r == k).foldl
        (fun a r => junta a (UInt32.ofNat r.val + 1)) 0 := by
      unfold linhasDe
      rw [Cells.get_fold _ _ _ _ _ _ _ _ junta_assoc zero_junta junta_zero, foldl_valid, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro r _
      cases hv : validOf v r with
      | false => rfl
      | true =>
        have hp : F.posR r = F.pos (code.get r) := by unfold Faixa.posR; rw [hv]; rfl
        rw [Bool.true_and, Bool.true_and, hp, celula32 F.small (F.pos_lt r hv), Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← F.pos_inj, ← UInt64.toNat_inj]
        show _ = (F.pos k).toUSize.toNat ↔ _
        rw [e]
    rw [Word.uread_eq] at hd ⊢
    rw [show Word.read (linhasDe F hr T).bytes (F.pos k).toUSize.toNat = _ from g] at hd ⊢
    exact foldl_junta hr32 _ hd
  · rename_i h
    rw [Chain.rowsOf_zero hr32]
    refine List.filter_eq_nil_iff.mpr fun r _ hr => h ?_
    rw [Bool.and_eq_true, beq_iff_eq] at hr
    have := F.ok r hr.1
    rw [UInt64.lt_iff_toNat_lt, hRU, ← hr.2]; exact this

/-- `Chain.look?` pela tabela: a amostra de 1024 linhas também desiste cedo num join de muitos para muitos. -/
@[inline] def look? (F : Faixa v code) (validL : Fin nl → Bool) (key : Fin nl → UInt64) (hr : nr < USize.size) (hl : nl * 8 < USize.size) (T : Nat) :
    Option (Buf UInt32 nl) :=
  let b := linhasDe F hr T
  let RU := UInt64.ofNat F.R
  have hRU : RU.toNat = F.R := F.toNat_R
  let um := fun i => if validL i then linhaEm F b RU hRU (key i) else 0
  let step := nl / 1024
  if Chain.allGo (nl := 1024) (fun i => if h : i.val * step < nl then um ⟨i.val * step, h⟩ != Chain.DUP else true) 0 1024 then
    let c := Buf.ofFnT nl um (by show nl * 4 < _; omega) T
    if Chain.allT (fun i => c.get i != Chain.DUP) T then some c else none
  else none

/-- **Os códigos são os pares da definição.** -/
theorem look?_spec (F : Faixa v code) (validL : Fin nl → Bool) (key : Fin nl → UInt64) (hr : nr < USize.size) (hr32 : nr < 2 ^ 32 - 1)
    (hl : nl * 8 < USize.size) (T : Nat) {c : Buf UInt32 nl} (h : look? F validL key hr hl T = some c) (i : Fin nl) :
    Chain.matchesOf validL key (validOf v) (fun k r => code.get r == k) i = Chain.rowsOf nr (c.get i) := by
  unfold look? at h
  simp only at h
  split at h
  · split at h
    · rename_i hd
      cases h
      have hi := bne_iff_ne.mp ((Chain.allT_iff _ _).mp hd i)
      unfold Chain.matchesOf
      rw [Buf.get_ofFnT] at hi ⊢
      cases hv : validL i with
      | false => exact (Chain.rowsOf_zero hr32).symm
      | true =>
        simp only [hv, ite_true] at hi ⊢
        exact linhaEm_spec F hr hr32 T _ _ _ hi
    · cases h
  · cases h

end Linhas

/-! ## Quando vale a pena

Os limites vêm da medição (`Tests/JoinBench.lean`). -/

/-- A maior faixa para `bitsDe`: 64 bits por linha da direita, menos que a tabela encadeada, ou dois bytes por linha da esquerda até 8 MB. -/
def limBits (nl nr : Nat) : Nat := min (max (64 * nr) (min (16 * nl) (2 ^ 26))) (2 ^ 32 - 1)

/-- A maior faixa para `linhasDe`: 16 bytes por linha da direita, ou 4 por linha da esquerda até 8 MB. -/
def limLinhas (nl nr : Nat) : Nat := max (4 * nr) (min nl (2 ^ 21))

/-- A faixa, se `linhasDe` compensa. Com bem mais linhas que valores há chaves repetidas, e a tabela seria inútil;
a folga é para as linhas nulas. -/
def densa (nl : Nat) {v : Option (Bitmap nr)} {code : Buf UInt64 nr} (o : Option (Faixa v code)) : Option (Faixa v code) :=
  o.filter fun F => decide (4 * nr ≤ 5 * F.R) && decide (F.R ≤ limLinhas nl nr)

/-- Alguma chave se repete nas primeiras 16 mil linhas da direita? É um palpite, para não montar a tabela à toa: se as chaves de uma direita sorteada
se repetem na faixa, elas já se repetem ali. -/
def repete {v : Option (Bitmap nr)} {code : Buf UInt64 nr} (F : Faixa v code) : Bool :=
  (foldR (n := 16384) (fun (a : ByteArray × Bool) j =>
    if h : j.val < nr then
      if validOf v ⟨_, h⟩ then
        let o := F.pos (code.get ⟨_, h⟩)
        let w := (o >>> 6).toUSize
        let x := rd64 a.1 w
        (wr64 a.1 w (x ||| bitDe o), a.2 || leBit x o)
      else a
    else a) 0 (min nr 16384) (zeros64 (palavras F.R), false)).2

/-- Uma condição que toda chave da direita cumpre, para descartar antes da cadeia as linhas sem par. -/
inductive Peneira (v : Option (Bitmap nr)) (code : Buf UInt64 nr) where
  | nada
  | bits (F : Faixa v code) (b : Buf UInt64 (palavras F.R)) (RU : UInt64) (hRU : RU.toNat = F.R)

@[inline] def Peneira.passa {v : Option (Bitmap nr)} {code : Buf UInt64 nr} : Peneira v code → UInt64 → Bool
  | .nada, _ => true
  | .bits F b RU hRU, k => temBit F b RU hRU k

/-- Os bits da faixa, se há faixa, a esquerda é bem maior e poucas linhas dela têm par. -/
def peneira {v : Option (Bitmap nr)} {code : Buf UInt64 nr} (o : Option (Faixa v code)) (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl)
    (hr : nr < USize.size) (T : Nat) : Peneira v code :=
  match o with
  | some F =>
    if 65536 ≤ nl && decide (2 * nr ≤ nl) then
      let b := bitsDe F hr T
      let RU := UInt64.ofNat F.R
      if Chain.poucas fun i => validOf vl i && temBit F b RU F.toNat_R (cl.get i) then .bits F b RU F.toNat_R else .nada
    else .nada
  | none => .nada

/-- **A peneira não tira linha com par.** -/
theorem matchesOf_peneira {v : Option (Bitmap nr)} {code : Buf UInt64 nr} (o : Option (Faixa v code)) (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl)
    (hr : nr < USize.size) (T : Nat) (i : Fin nl) :
    Chain.matchesOf (fun i => validOf vl i && (peneira o vl cl hr T).passa (cl.get i)) (fun i => cl.get i) (validOf v) (fun k r => code.get r == k) i =
      Chain.matchesOf (validOf vl) (fun i => cl.get i) (validOf v) (fun k r => code.get r == k) i := by
  refine Chain.matchesOf_and (validOf vl) (fun i => (peneira o vl cl hr T).passa (cl.get i)) _ _ _ (fun i r _ h1 h2 => ?_) i
  have hb : ∀ F : Faixa v code, temBit F (bitsDe F hr T) (UInt64.ofNat F.R) F.toNat_R (cl.get i) = true := fun F => by
    rw [temBit_eq]
    exact List.any_eq_true.mpr ⟨r, List.mem_finRange r, by rw [h1, h2]; rfl⟩
  unfold peneira
  split
  · split
    · simp only
      split
      · exact hb _
      · rfl
    · rfl
  · rfl

end KeyTab
end Tabulean
