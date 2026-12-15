import Tabulean.Text.Lev

/-! # Uma coluna da tabela por vez, 64 linhas numa palavra

É o algoritmo de Myers. Vizinhos na tabela `levGrid` diferem em no máximo 1; então 64 linhas de uma coluna cabem em duas palavras:
`pv` tem os bits em que a distância sobe 1 para a linha seguinte, e `mv` os em que desce 1 (`Col`). `stepH` e `stepV` passam uma
coluna à seguinte com umas quinze instruções. A soma em `stepX` faz o vai-um andar pela palavra do mesmo jeito que a igualdade da
diagonal anda pela tabela (`bit_stepX`).

O bloco começa numa linha `r` qualquer. `hp` e `hm` dizem se a distância sobe ou desce na linha `r` ao passar para a coluna
seguinte; assim um texto com mais de 64 caracteres é calculado em blocos, um embaixo do outro. -/

namespace Tabulean.Text

/-- Bit `i` de uma palavra. -/
def bit (w : UInt64) (i : Nat) : Bool := w.toBitVec.getLsbD i

theorem bit_and (a b : UInt64) (i : Nat) : bit (a &&& b) i = (bit a i && bit b i) := by simp [bit]
theorem bit_or (a b : UInt64) (i : Nat) : bit (a ||| b) i = (bit a i || bit b i) := by simp [bit]
theorem bit_xor (a b : UInt64) (i : Nat) : bit (a ^^^ b) i = (bit a i ^^ bit b i) := by simp [bit]
theorem bit_not (a : UInt64) (i : Nat) (h : i < 64) : bit (~~~a) i = !bit a i := by simp [bit, h]
theorem bit_zero (i : Nat) : bit 0 i = false := by simp [bit]
theorem bit_ones (i : Nat) (h : i < 64) : bit 0xFFFFFFFFFFFFFFFF i = true := by
  have : ∀ i : Fin 64, bit 0xFFFFFFFFFFFFFFFF i.val = true := by decide
  exact this ⟨i, h⟩
theorem bit_one (i : Nat) : bit 1 i = decide (i = 0) := by
  simp only [bit, UInt64.toBitVec_one, BitVec.getLsbD_one]; simp
theorem bit_shl1 (a : UInt64) (i : Nat) (h : i < 64) : bit (a <<< 1) i = (decide (0 < i) && bit a (i - 1)) := by
  simp only [bit, UInt64.toBitVec_shiftLeft]
  rw [show (1 : UInt64).toBitVec % 64 = 1#64 from rfl, BitVec.shiftLeft_eq', show (1#64).toNat = 1 from rfl, BitVec.getLsbD_shiftLeft]
  cases i <;> simp [h]

/-- O vai-um da soma que entra no bit `i`. -/
def carryAt (a b : UInt64) (i : Nat) : Bool := BitVec.carry i a.toBitVec b.toBitVec false

theorem bit_add (a b : UInt64) (i : Nat) (h : i < 64) : bit (a + b) i = (bit a i ^^ (bit b i ^^ carryAt a b i)) := by
  simp only [bit, carryAt, UInt64.toBitVec_add, BitVec.getLsbD_add h]

theorem carryAt_zero (a b : UInt64) : carryAt a b 0 = false := by simp [carryAt, BitVec.carry_zero]
theorem carryAt_succ (a b : UInt64) (i : Nat) : carryAt a b (i + 1) = Bool.atLeastTwo (bit a i) (bit b i) (carryAt a b i) := by
  simp only [carryAt, bit, BitVec.carry_succ]

/-- Os bits em que a distância não sobe na diagonal, por igualdade (`eq`) ou porque a vizinha de cima já desceu. -/
@[inline] def stepX (eq pv : UInt64) : UInt64 := (((eq &&& pv) + pv) ^^^ pv) ||| eq

theorem bit_stepX_aux (eq pv : UInt64) (i : Nat) (h : i < 64) : bit (stepX eq pv) i = (bit eq i || carryAt (eq &&& pv) pv i) := by
  unfold stepX
  rw [bit_or, bit_xor, bit_add _ _ _ h, bit_and]
  cases bit eq i <;> cases bit pv i <;> cases carryAt (eq &&& pv) pv i <;> rfl

theorem bit_stepX_zero (eq pv : UInt64) : bit (stepX eq pv) 0 = bit eq 0 := by
  rw [bit_stepX_aux _ _ _ (by decide), carryAt_zero, Bool.or_false]

/-- **O vai-um anda como a diagonal.** -/
theorem bit_stepX (eq pv : UInt64) (i : Nat) (h : i + 1 < 64) :
    bit (stepX eq pv) (i + 1) = (bit eq (i + 1) || (bit pv i && bit (stepX eq pv) i)) := by
  rw [bit_stepX_aux _ _ _ h, bit_stepX_aux _ _ _ (by omega), carryAt_succ, bit_and]
  cases bit eq i <;> cases bit pv i <;> cases carryAt (eq &&& pv) pv i <;> rfl

/-- Onde a distância sobe ao passar para a coluna seguinte, antes de deslocar; `x` é `stepX (eq ||| hm) pv`. -/
@[inline] def stepPh (pv mv x : UInt64) : UInt64 := mv ||| ~~~(x ||| pv)
/-- Onde ela desce. -/
@[inline] def stepMh (pv x : UInt64) : UInt64 := pv &&& x
/-- O `pv` da coluna seguinte; `xv` é `eq ||| mv`, e `ph` e `mh` já estão deslocados. -/
@[inline] def stepPv (xv ph mh : UInt64) : UInt64 := mh ||| ~~~(xv ||| ph)
/-- O `mv` da coluna seguinte. -/
@[inline] def stepMv (xv ph : UInt64) : UInt64 := ph &&& xv

section
variable (M : Nat → Nat → Bool)

/-- As linhas `r … r + 64` da coluna `j`, pelas diferenças. -/
def Col (r j : Nat) (pv mv : UInt64) : Prop := ∀ i, i < 64 →
  bit pv i = decide (levGrid M (r + i + 1) j = levGrid M (r + i) j + 1) ∧
  bit mv i = decide (levGrid M (r + i + 1) j + 1 = levGrid M (r + i) j)

/-- A linha `i`, ao passar da coluna `j` para a seguinte: `p` se a distância sobe, `m` se desce. -/
def Hor (i j : Nat) (p m : Bool) : Prop :=
  p = decide (levGrid M i (j + 1) = levGrid M i j + 1) ∧ m = decide (levGrid M i (j + 1) + 1 = levGrid M i j)

/-- `eq` diz que elementos das 64 linhas são iguais ao da coluna `j`. -/
def EqAt (r j : Nat) (eq : UInt64) : Prop := ∀ i, i < 64 → bit eq i = M (r + i) j

/-- A primeira coluna. -/
theorem col_zero (r : Nat) : Col M r 0 0xFFFFFFFFFFFFFFFF 0 := by
  intro i hi
  rw [bit_ones i hi, bit_zero]
  simp only [levGrid_col0]
  exact ⟨by simp, by simp; omega⟩

/-- A linha 0 sobe sempre. -/
theorem hor_zero (j : Nat) : Hor M 0 j true false := by
  constructor <;> simp only [levGrid_zero]
  · simp
  · simp; omega

/-- O passo em um bit. `x`, a diagonal não sobe. -/
private theorem one {a b c d : Nat} {m p q s t : Bool} (hd : d = a + if m = true ∨ b + 1 = a ∨ c + 1 = a then 0 else 1)
    (hp : p = decide (b = a + 1)) (hq : q = decide (b + 1 = a)) (hs : s = decide (c = a + 1)) (ht : t = decide (c + 1 = a))
    (h1 : b ≤ a + 1 ∧ a ≤ b + 1) (h2 : c ≤ a + 1 ∧ a ≤ c + 1) :
    (q || !((m || t) || p)) = decide (d = b + 1) ∧ (p && (m || t)) = decide (d + 1 = b) ∧
    (t || !((m || q) || s)) = decide (d = c + 1) ∧ (s && (m || q)) = decide (d + 1 = c) := by
  subst hp hq hs ht
  have hb : b = a + 1 ∨ b = a ∨ b + 1 = a := by omega
  have hc : c = a + 1 ∨ c = a ∨ c + 1 = a := by omega
  cases m <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;> subst hd <;>
    simp only [hb, hc, Bool.false_eq_true, false_or, true_or, or_true, ite_true] <;>
    (refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Bool.eq_iff_iff]; simp <;> (try split) <;> omega))

variable {M}

/-- **Um bloco de 64 linhas passa à coluna seguinte.** -/
theorem step_ok {r j : Nat} {pv mv eq hp hm : UInt64} (hc : Col M r j pv mv) (he : EqAt M r j eq)
    (hh : Hor M r j (bit hp 0) (bit hm 0)) (hp0 : ∀ i, 0 < i → bit hp i = false) (hm0 : ∀ i, 0 < i → bit hm i = false) :
    let x := stepX (eq ||| hm) pv
    let ph := stepPh pv mv x
    let mh := stepMh pv x
    (∀ i, i < 64 → Hor M (r + i + 1) j (bit ph i) (bit mh i)) ∧
      Col M r (j + 1) (stepPv (eq ||| mv) (ph <<< 1 ||| hp) (mh <<< 1 ||| hm)) (stepMv (eq ||| mv) (ph <<< 1 ||| hp)) := by
  intro x ph mh
  -- `x` no bit `i` é "iguais, ou a vizinha de cima desceu"
  have hx : ∀ i, i < 64 → ∀ s t, Hor M (r + i) j s t → bit x i = (bit eq i || t) →
      Hor M (r + i + 1) j (bit ph i) (bit mh i) ∧
      ((t || !((bit eq i || bit mv i) || s)) = decide (levGrid M (r + i + 1) (j + 1) = levGrid M (r + i) (j + 1) + 1) ∧
        (s && (bit eq i || bit mv i)) = decide (levGrid M (r + i + 1) (j + 1) + 1 = levGrid M (r + i) (j + 1))) := by
    intro i hi s t hst e
    have b := levGrid_bounds M (r + i) j
    obtain ⟨o1, o2, o3, o4⟩ := one (levGrid_diag M (r + i) j) (hc i hi).1 (hc i hi).2 hst.1 hst.2 b.1 b.2
    rw [← he i hi] at o1 o2 o3 o4
    refine ⟨⟨?_, ?_⟩, o3, o4⟩
    · simp only [ph, stepPh, bit_or, bit_not _ _ hi, e]; exact o1
    · simp only [mh, stepMh, bit_and, e]; exact o2
  have key : ∀ i, i < 64 → ∃ s t, Hor M (r + i) j s t ∧ bit x i = (bit eq i || t) ∧
      bit (ph <<< 1 ||| hp) i = s ∧ bit (mh <<< 1 ||| hm) i = t := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨_, _, hh, ?_, ?_, ?_⟩
      · simp only [x]; rw [bit_stepX_zero, bit_or]
      · rw [bit_or, bit_shl1 _ _ hi]; simp
      · rw [bit_or, bit_shl1 _ _ hi]; simp
    | succ i ih =>
      intro hi
      obtain ⟨s, t, h1, h2, _, _⟩ := ih (by omega)
      obtain ⟨n1, _⟩ := hx i (by omega) s t h1 h2
      refine ⟨_, _, n1, ?_, ?_, ?_⟩
      · simp only [x]; rw [bit_stepX _ _ _ hi, bit_or, hm0 _ (by omega), Bool.or_false]
        simp only [mh, stepMh, bit_and, x]
      · rw [bit_or, bit_shl1 _ _ hi, hp0 _ (by omega)]; simp
      · rw [bit_or, bit_shl1 _ _ hi, hm0 _ (by omega)]; simp
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨s, t, h1, h2, _, _⟩ := key i hi
    exact (hx i hi s t h1 h2).1
  · obtain ⟨s, t, h1, h2, h3, h4⟩ := key i hi
    have := (hx i hi s t h1 h2).2
    simp only [stepPv, stepMv, bit_or, bit_and, bit_not _ _ hi] at h3 h4 ⊢
    rw [h3, h4]; exact this

end

end Tabulean.Text
