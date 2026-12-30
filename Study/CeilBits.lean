import Tabulean.Proof.FloatNeg
import Tabulean.Proof.FloatKey

/-! # `ceil`, `floor` e `truncate` de `float64` nos bits, com especificação (protótipo)

No Lean, `Float.ceil` é `opaque`: nenhum teorema diz o que ela devolve. Aqui a função é nossa, feita com inteiros, e o teorema diz o
significado: o menor inteiro que não é menor que o valor.

Todo `float64` finito é um múltiplo inteiro de `2^-1074`. `fix b` é esse inteiro, então "o valor é o inteiro `z`" é
`fix b = z * 2^1074`, sem racionais. `fix_unpack` liga `fix` ao modelo do Lean. -/

set_option exponentiation.threshold 2000
namespace Tabulean.CeilBits

/-! ## O significado -/

/-- `2^1074`, a unidade. Fechada, para que nenhuma tática calcule o número. -/
@[irreducible] def U : Nat := 2 ^ 1074
theorem U_eq : U = 2 ^ 1074 := by unfold U; rfl
theorem U_mul {a b : Nat} (h : a + b = 1074) : 2 ^ a * 2 ^ b = U := by rw [U_eq, ← Nat.pow_add, h]
theorem U_pos : 0 < U := by rw [U_eq]; exact Nat.two_pow_pos _

/-- `|x| * 2^1074`, a partir dos 63 bits de baixo. -/
def mag (n : Nat) : Nat := if n / 2 ^ 52 = 0 then n % 2 ^ 52 else (2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1)

/-- `x * 2^1074`. -/
def fix (b : UInt64) : Int := if b.toNat < 2 ^ 63 then (mag b.toNat : Int) else -(mag (b.toNat - 2 ^ 63) : Int)

/-- Nem infinito nem `NaN`. -/
def Fin64 (b : UInt64) : Prop := b.toNat % 2 ^ 63 / 2 ^ 52 < 2047

/-! ## As funções -/

/-- Os bits depois da vírgula, para expoentes de 1023 a 1074. -/
@[inline] def frac (b e : UInt64) : UInt64 := b &&& ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023))

@[inline] def expo (b : UInt64) : UInt64 := (b >>> 52) &&& 0x7FF

@[inline] def ceilB (b : UInt64) : UInt64 :=
  let e := expo b
  if 1075 ≤ e then b
  else if e < 1023 then (if 0x8000000000000000 ≤ b then 0x8000000000000000 else if b = 0 then 0 else 0x3FF0000000000000)
  else
    let r := frac b e
    if r = 0 then b
    else if 0x8000000000000000 ≤ b then b - r
    else b - r + ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023)) + 1

@[inline] def floorB (b : UInt64) : UInt64 := ceilB (b ^^^ 0x8000000000000000) ^^^ 0x8000000000000000

/-- Na direção do zero. -/
@[inline] def truncB (b : UInt64) : UInt64 := if 0x8000000000000000 ≤ b then ceilB b else floorB b

/-! ## Aritmética -/

theorem mag_big {n : Nat} (h : 1075 ≤ n / 2 ^ 52) : ∃ z, mag n = z * U := by
  refine ⟨(2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1075), ?_⟩
  rw [mag, ite_eq_right (by omega), Nat.mul_assoc, U_eq, ← Nat.pow_add, show n / 2 ^ 52 - 1075 + 1074 = n / 2 ^ 52 - 1 by omega]

theorem mag_small {n : Nat} (h : n / 2 ^ 52 < 1023) : mag n < U := by
  have hf : n % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  unfold mag
  rw [U_eq]
  split
  · exact Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide))
  · calc (2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1) < 2 ^ 53 * 2 ^ (n / 2 ^ 52 - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ (53 + (n / 2 ^ 52 - 1)) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by decide) (by omega)

/-- Expoente `E` de 1023 a 1074: o valor é `q + r / 2^k`, com `k = 1075 - E` bits depois da vírgula. -/
theorem mag_mid {n : Nat} (h1 : 1023 ≤ n / 2 ^ 52) (h2 : n / 2 ^ 52 < 1075) :
    ∃ q, mag n = q * U + n % 2 ^ (1075 - n / 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1) ∧
      mag (n - n % 2 ^ (1075 - n / 2 ^ 52)) = q * U ∧
      mag (n - n % 2 ^ (1075 - n / 2 ^ 52) + 2 ^ (1075 - n / 2 ^ 52)) = (q + 1) * U := by
  generalize hE : n / 2 ^ 52 = E at *
  generalize hF : n % 2 ^ 52 = F
  have hFl : F < 2 ^ 52 := hF ▸ Nat.mod_lt _ (by decide)
  have hn : n = E * 2 ^ 52 + F := by have := Nat.div_add_mod n (2 ^ 52); omega
  obtain ⟨k, hk⟩ : ∃ k, k = 1075 - E := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 52 - k := ⟨_, rfl⟩
  rw [← hk]
  have hp : 2 ^ 52 = 2 ^ j * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hP : U = 2 ^ k * 2 ^ (E - 1) := (U_mul (by omega)).symm
  have hkp : 0 < 2 ^ k := Nat.two_pow_pos _
  have hr : n % 2 ^ k = F % 2 ^ k := by rw [hn, hp, ← Nat.mul_assoc, Nat.mul_comm (E * 2 ^ j), Nat.mul_add_mod]
  have hq := Nat.div_add_mod F (2 ^ k)
  have hrl : F % 2 ^ k < 2 ^ k := Nat.mod_lt _ hkp
  have hql : F / 2 ^ k < 2 ^ j := by
    rw [Nat.div_lt_iff_lt_mul hkp, ← hp]; exact hFl
  rw [hr]
  have ha : F - F % 2 ^ k = F / 2 ^ k * 2 ^ k := by rw [Nat.mul_comm] at hq; omega
  refine ⟨2 ^ j + F / 2 ^ k, ?_, ?_, ?_⟩
  · rw [mag, hE, hF, ite_eq_right (by omega), hP, ← Nat.mul_assoc, ← Nat.add_mul]
    congr 1; rw [Nat.add_mul, ← hp]; rw [Nat.mul_comm] at hq; omega
  · have e : n - F % 2 ^ k = E * 2 ^ 52 + F / 2 ^ k * 2 ^ k := by omega
    have hl : F / 2 ^ k * 2 ^ k < 2 ^ 52 := by omega
    have d1 : (n - F % 2 ^ k) / 2 ^ 52 = E := by omega
    have d2 : (n - F % 2 ^ k) % 2 ^ 52 = F / 2 ^ k * 2 ^ k := by omega
    rw [mag, d1, d2, ite_eq_right (by omega), hP, ← Nat.mul_assoc]
    congr 1; rw [Nat.add_mul, ← hp]
  · have hs : F / 2 ^ k * 2 ^ k + 2 ^ k ≤ 2 ^ 52 := by
      rw [← Nat.succ_mul, hp]; exact Nat.mul_le_mul_right _ hql
    rcases Nat.lt_or_ge (F / 2 ^ k * 2 ^ k + 2 ^ k) (2 ^ 52) with hl | hl
    · have d1 : (n - F % 2 ^ k + 2 ^ k) / 2 ^ 52 = E := by omega
      have d2 : (n - F % 2 ^ k + 2 ^ k) % 2 ^ 52 = F / 2 ^ k * 2 ^ k + 2 ^ k := by omega
      rw [mag, d1, d2, ite_eq_right (by omega), hP, ← Nat.mul_assoc]
      congr 1; rw [Nat.add_mul, Nat.add_mul, ← hp]; omega
    · have d1 : (n - F % 2 ^ k + 2 ^ k) / 2 ^ 52 = E + 1 := by omega
      have d2 : (n - F % 2 ^ k + 2 ^ k) % 2 ^ 52 = 0 := by omega
      have hq2 : 2 ^ j + F / 2 ^ k + 1 = 2 * 2 ^ j := by
        have : (F / 2 ^ k + 1) * 2 ^ k = 2 ^ j * 2 ^ k := by rw [Nat.add_mul, ← hp]; omega
        have := Nat.eq_of_mul_eq_mul_right hkp this
        omega
      rw [mag, d1, d2, ite_eq_right (by omega), hP, hq2, Nat.add_zero, hp, ← Nat.mul_assoc,
        show E + 1 - 1 = E - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (E - 1)) 2, ← Nat.mul_assoc]
      congr 1; rw [Nat.mul_right_comm, Nat.mul_comm 2, Nat.mul_comm _ 2, Nat.mul_assoc 2, Nat.mul_comm (2 ^ j)]

/-! ## Dos bits para a aritmética -/

theorem toNat_expo (b : UInt64) : (expo b).toNat = b.toNat % 2 ^ 63 / 2 ^ 52 := by
  have hb := b.toNat_lt
  unfold expo
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (0x7FF : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (52 : UInt64).toNat % 64 = 52 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_mask {e : UInt64} (h1 : 1023 ≤ e.toNat) (h2 : e.toNat < 1075) :
    ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023)).toNat = 2 ^ (1075 - e.toNat) - 1 := by
  have hs : (e - 1023).toNat = e.toNat - 1023 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by exact h1))]; rfl
  rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    show (0x000FFFFFFFFFFFFF : UInt64).toNat = 2 ^ 52 - 1 from rfl]
  have hp : 2 ^ 52 = 2 ^ (1075 - e.toNat) * 2 ^ (e.toNat - 1023) := by
    rw [← Nat.pow_add, show 1075 - e.toNat + (e.toNat - 1023) = 52 by omega]
  have hd := Nat.two_pow_pos (e.toNat - 1023)
  have hk : 0 < 2 ^ (1075 - e.toNat) := Nat.two_pow_pos _
  rw [hp]
  generalize 2 ^ (1075 - e.toNat) = a at *; generalize 2 ^ (e.toNat - 1023) = d at *
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Nat.div_eq_of_lt_le] <;> rw [Nat.add_sub_cancel]
  · rw [Nat.add_mul]; omega
  · have : 0 < (a + 1) * d := Nat.mul_pos hk hd; omega

theorem toNat_frac {b e : UInt64} (h1 : 1023 ≤ e.toNat) (h2 : e.toNat < 1075) : (frac b e).toNat = b.toNat % 2 ^ (1075 - e.toNat) := by
  rw [frac, UInt64.toNat_and, toNat_mask h1 h2, Nat.and_two_pow_sub_one_eq_mod]

theorem mod_sub (n x m c : Nat) (h : n = m * c + x) : x % m = n % m := by rw [h, Nat.mul_add_mod]

/-- `z` é o menor inteiro que não é menor que `x`, tudo em unidades de `2^-1074`. -/
def IsCeil (z x : Int) : Prop := (z - 1) * (U : Int) < x ∧ x ≤ z * U

/-- **Especificação de `ceilB`**: para todo valor finito, o resultado é um inteiro `z`, o menor que não é menor que o valor. -/
theorem ceilB_spec (b : UInt64) (hf : Fin64 b) : ∃ z : Int, fix (ceilB b) = z * U ∧ IsCeil z (fix b) := by
  have hb := b.toNat_lt
  have he := toNat_expo b
  have hP0 := U_pos
  unfold ceilB IsCeil
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, show (1075 : UInt64).toNat = 1075 from rfl,
    show (1023 : UInt64).toNat = 1023 from rfl, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  by_cases h1 : 1075 ≤ (expo b).toNat
  · rw [ite_eq_left h1]
    unfold fix
    split
    · obtain ⟨z, hz⟩ := mag_big (n := b.toNat) (by omega)
      generalize U = P at *
      exact ⟨z, by rw [hz]; exact Int.natCast_mul .., by rw [hz, Int.natCast_mul, Int.sub_mul]; omega, by rw [hz, Int.natCast_mul]; exact Int.le_refl _⟩
    · obtain ⟨z, hz⟩ := mag_big (n := b.toNat - 2 ^ 63) (by omega)
      generalize U = P at *
      exact ⟨-z, by rw [hz, Int.neg_mul]; congr 1, by rw [hz, Int.natCast_mul, Int.sub_mul, Int.neg_mul]; omega,
        by rw [hz, Int.natCast_mul, Int.neg_mul]; exact Int.le_refl _⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (expo b).toNat < 1023
    · rw [ite_eq_left h2]
      by_cases hs : 2 ^ 63 ≤ b.toNat
      · rw [ite_eq_left hs]
        have hm := mag_small (n := b.toNat - 2 ^ 63) (by omega)
        refine ⟨0, by rw [Int.zero_mul]; decide, ?_⟩
        rw [fix, ite_eq_right (by omega)]
        generalize U = P at *
        omega
      · rw [ite_eq_right hs]
        have hm := mag_small (n := b.toNat) (by omega)
        have hx : fix b = (mag b.toNat : Int) := ite_eq_left (by omega)
        split
        · rename_i h0; subst h0
          refine ⟨0, by rw [Int.zero_mul]; decide, ?_⟩
          rw [show fix 0 = 0 from by decide]
          generalize U = P at *
          omega
        · rename_i h0
          have hpos : 0 < mag b.toNat := by
            have hn : b.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
            unfold mag; split
            · omega
            · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
          refine ⟨1, ?_, ?_⟩
          · have : fix 0x3FF0000000000000 = ((2 ^ 52 * 2 ^ 1022 : Nat) : Int) := rfl
            rw [this, U_mul (by decide), Int.one_mul]
          · rw [hx]
            generalize U = P at *
            omega
    · rw [ite_eq_right h2]
      have hr := toNat_frac (b := b) (e := expo b) (by omega) (by omega)
      have hmk := toNat_mask (e := expo b) (by omega) (by omega)
      have hkp : 0 < 2 ^ (1075 - (expo b).toNat) := Nat.two_pow_pos _
      have hrl := Nat.mod_lt b.toNat hkp
      have hrb := Nat.mod_le b.toNat (2 ^ (1075 - (expo b).toNat))
      have hsub : (b - frac b (expo b)).toNat = b.toNat - b.toNat % 2 ^ (1075 - (expo b).toNat) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hr]
      have hk52 : 2 ^ (1075 - (expo b).toNat) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
      have hz0 : (frac b (expo b) = 0) ↔ b.toNat % 2 ^ (1075 - (expo b).toNat) = 0 := by
        rw [← hr]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp h⟩
      simp only [hz0]
      by_cases hs : 2 ^ 63 ≤ b.toNat
      · -- negativo: cortar a fração
        have hE : (b.toNat - 2 ^ 63) / 2 ^ 52 = (expo b).toNat := by omega
        obtain ⟨q, a1, a2, -⟩ := mag_mid (n := b.toNat - 2 ^ 63) (by omega) (by omega)
        rw [hE] at a1 a2
        have hmm : (b.toNat - 2 ^ 63) % 2 ^ (1075 - (expo b).toNat) = b.toNat % 2 ^ (1075 - (expo b).toNat) := by
          have h63 : 2 ^ (1075 - (expo b).toNat) * 2 ^ (63 - (1075 - (expo b).toNat)) = 2 ^ 63 := by
            rw [← Nat.pow_add, show 1075 - (expo b).toNat + (63 - (1075 - (expo b).toNat)) = 63 by omega]
          exact mod_sub _ _ _ (2 ^ (63 - (1075 - (expo b).toNat))) (by omega)
        rw [hmm] at a1 a2
        have hx : fix b = -(mag (b.toNat - 2 ^ 63) : Int) := ite_eq_right (by omega)
        have hlt : b.toNat % 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) < U := by
          calc _ < 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) := Nat.mul_lt_mul_of_pos_right hrl (Nat.two_pow_pos _)
            _ = U := U_mul (by omega)
        have hres : fix (if b.toNat % 2 ^ (1075 - (expo b).toNat) = 0 then b else if 2 ^ 63 ≤ b.toNat then b - frac b (expo b) else
            b - frac b (expo b) + ((0x000FFFFFFFFFFFFF : UInt64) >>> (expo b - 1023)) + 1) = -((q * U : Nat) : Int) := by
          rw [ite_eq_left hs]
          split
          · rename_i h0; rw [hx, a1, h0, Nat.zero_mul, Nat.add_zero]
          · rw [fix, hsub, ite_eq_right (by omega),
              Nat.sub_right_comm, a2]
        refine ⟨-q, by rw [hres, Int.natCast_mul, Int.neg_mul], ?_⟩
        rw [hx, a1]
        generalize b.toNat % 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) = R at *
        generalize U = P at *
        rw [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.neg_mul]
        omega
      · -- positivo: o próximo inteiro, se há fração
        have hE : b.toNat / 2 ^ 52 = (expo b).toNat := by omega
        obtain ⟨q, a1, -, a3⟩ := mag_mid (n := b.toNat) (by omega) (by omega)
        rw [hE] at a1 a3
        have hx : fix b = (mag b.toNat : Int) := ite_eq_left (by omega)
        have hlt : b.toNat % 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) < U := by
          calc _ < 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) := Nat.mul_lt_mul_of_pos_right hrl (Nat.two_pow_pos _)
            _ = U := U_mul (by omega)
        rw [hx, a1]
        split
        · rename_i h0
          rw [hx, a1, h0, Nat.zero_mul, Nat.add_zero]
          generalize U = P at *
          exact ⟨q, Int.natCast_mul .., by rw [Int.natCast_mul, Int.sub_mul]; omega, by rw [Int.natCast_mul]; exact Int.le_refl _⟩
        · rename_i h0
          have hpos : 0 < b.toNat % 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
          have ht : (b - frac b (expo b) + ((0x000FFFFFFFFFFFFF : UInt64) >>> (expo b - 1023)) + 1).toNat =
              b.toNat - b.toNat % 2 ^ (1075 - (expo b).toNat) + 2 ^ (1075 - (expo b).toNat) := by
            rw [UInt64.toNat_add, UInt64.toNat_add, hsub, hmk, show (1 : UInt64).toNat = 1 from rfl]; omega
          refine ⟨q + 1, ?_, ?_⟩
          · rw [fix, ht, ite_eq_left (by omega), a3, Int.natCast_mul]; rfl
          · generalize b.toNat % 2 ^ (1075 - (expo b).toNat) * 2 ^ ((expo b).toNat - 1) = R at *
            generalize U = P at *
            rw [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.add_mul]
            omega

/-- O que não é finito fica como está. -/
theorem ceilB_nonfin (b : UInt64) (h : ¬ Fin64 b) : ceilB b = b := by
  have := toNat_expo b
  unfold Fin64 at h
  unfold ceilB
  exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (by show 1075 ≤ _; omega))

/-! ## `floor` -/

theorem toNat_flip (b : UInt64) : (b ^^^ 0x8000000000000000).toNat = if b.toNat < 2 ^ 63 then b.toNat + 2 ^ 63 else b.toNat - 2 ^ 63 := by
  have hb := b.toNat_lt
  have e : (b ^^^ 0x8000000000000000).toNat = b.toNat ^^^ 2 ^ 63 := UInt64.toNat_xor ..
  have h1 : (b.toNat ^^^ 2 ^ 63) / 2 ^ 63 = b.toNat / 2 ^ 63 ^^^ 1 := Nat.xor_div_two_pow
  have h2 : (b.toNat ^^^ 2 ^ 63) % 2 ^ 63 = b.toNat % 2 ^ 63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  rw [e]
  generalize b.toNat ^^^ 2 ^ 63 = y at *
  split
  · rw [show b.toNat / 2 ^ 63 = 0 by omega, show 0 ^^^ 1 = 1 from rfl] at h1; omega
  · rw [show b.toNat / 2 ^ 63 = 1 by omega, show 1 ^^^ 1 = 0 from rfl] at h1; omega

theorem fix_flip (b : UInt64) : fix (b ^^^ 0x8000000000000000) = -fix b := by
  have hb := b.toNat_lt
  unfold fix
  rw [toNat_flip]
  by_cases h : b.toNat < 2 ^ 63
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), Nat.add_sub_cancel]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), Int.neg_neg]

/-- **Especificação de `floorB`**: o maior inteiro que não é maior que o valor. -/
theorem floorB_spec (b : UInt64) (hf : Fin64 b) :
    ∃ z : Int, fix (floorB b) = z * U ∧ z * (U : Int) ≤ fix b ∧ fix b < (z + 1) * (U : Int) := by
  have hb := b.toNat_lt
  obtain ⟨z, h1, h2, h3⟩ := ceilB_spec (b ^^^ 0x8000000000000000) (by unfold Fin64 at *; rw [toNat_flip]; split <;> omega)
  rw [fix_flip] at h2 h3
  refine ⟨-z, by rw [floorB, fix_flip, h1, Int.neg_mul], ?_, ?_⟩
  · rw [Int.neg_mul]; omega
  · rw [Int.add_mul, Int.neg_mul]; rw [Int.sub_mul] at h2; omega

/-! ## `fix` é o valor do modelo do Lean -/

open Float.Model Float.Model.UnpackedFloat FloatBits FloatKey

def withSign (s : Sign) (n : Nat) : Int := match s with | .positive => n | .negative => -(n : Int)

/-- O `m * 2^e` com sinal que o modelo do Lean dá a um valor finito, vezes `2^1074`, é `fix b`. -/
theorem fix_unpack (b : UInt64) {s : Sign} {m : Nat} {e : Int} {hm} (h : (Float.ofBits b).toModel.unpack = .finite s m e hm) :
    ∃ k : Nat, (k : Int) = e + 1074 ∧ fix b = withSign s (m * 2 ^ k) := by
  have hb := b.toNat_lt
  rw [FloatNeg.unpack_ofBits_all] at h
  have hE := exp64 b
  have hM := mant64 b
  have hs : (unpackSign (spec := Format.binary64) b.toBitVec) = if b.toNat < 2 ^ 63 then 0#1 else 1#1 := by
    apply BitVec.eq_of_toNat_eq
    show (b.toBitVec.extractLsb' 63 1).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    show b.toNat / 2 ^ 63 % 2 ^ 1 = _
    split
    · show _ = 0; omega
    · show _ = 1; omega
  have hsg : Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec) = if b.toNat < 2 ^ 63 then .positive else .negative := by
    rw [hs]; split <;> rfl
  have hbias : ((Format.binary64.exponentBias : Nat) : Int) + Format.binary64.mantissaBitsWithoutImplicit = 1075 := by decide
  have key : ∀ (M k : Nat), mag (b.toNat % 2 ^ 63) = M * 2 ^ k → fix b = withSign (Sign.ofBitVec (unpackSign (spec := Format.binary64) b.toBitVec)) (M * 2 ^ k) := by
    intro M k hk
    rw [hsg]
    unfold fix
    by_cases hl : b.toNat < 2 ^ 63
    · rw [Nat.mod_eq_of_lt hl] at hk
      rw [ite_eq_left hl, ite_eq_left hl, hk]; rfl
    · rw [show b.toNat % 2 ^ 63 = b.toNat - 2 ^ 63 by omega] at hk
      rw [ite_eq_right hl, ite_eq_right hl, hk]; rfl
  have hE' : b.toNat % 2 ^ 63 / 2 ^ 52 = b.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  have hM' : b.toNat % 2 ^ 63 % 2 ^ 52 = b.toNat % 2 ^ 52 := by omega
  unfold UnpackedFloat.unpack at h
  simp only at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i hz
      split at h
      · cases h
      · cases h
        refine ⟨0, ?_, ?_⟩
        · rw [hz, hbias]; rfl
        · refine key _ _ ?_
          rw [mag, hE', hM', ← hE, hz, hM]; exact (Nat.mul_one _).symm
    · rename_i hz
      cases h
      have hpos : (unpackExponent (spec := Format.binary64) b.toBitVec).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq e)
      refine ⟨(unpackExponent (spec := Format.binary64) b.toBitVec).toNat - 1, ?_, ?_⟩
      · rw [hbias]; omega
      · refine key _ _ ?_
        rw [mag, hE', hM', ← hE, ite_eq_right hpos, ← hM]
        congr 1
        show _ = (1#1 ++ unpackMantissa (spec := Format.binary64) b.toBitVec).toNat
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]; rfl

end Tabulean.CeilBits

#print axioms Tabulean.CeilBits.ceilB_spec
#print axioms Tabulean.CeilBits.floorB_spec
#print axioms Tabulean.CeilBits.fix_unpack
