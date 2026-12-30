import Tabulean.Compute.CeilBits
import Tabulean.Compute.BitTest
import Tabulean.Proof.FloatNeg

/-! # `ceil`, `floor` e `truncate` de `float64`: o significado

**Para auditar, bastam** `value` (o número exato que um `Float` finito representa, tirado do modelo de `Float` do Lean) e os teoremas
da última seção: `ceilF_spec`, `floorF_spec`, `truncF_spec`, `ceilF_nonfinite` e irmãos, `ceilF_sign` e irmãos.

A prova trabalha com inteiros. Todo `float64` finito é um múltiplo inteiro de `2^-1074`; `fix b` é esse inteiro. -/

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

/-! ## Finito e sinal -/

/-- O resultado de um valor finito é finito e tem o mesmo bit de sinal. -/
theorem ceilB_sign (b : UInt64) (hf : Fin64 b) : Fin64 (ceilB b) ∧ (ceilB b).toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
  have hb := b.toNat_lt
  have he := toNat_expo b
  unfold Fin64 at *
  unfold ceilB
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, show (1075 : UInt64).toNat = 1075 from rfl,
    show (1023 : UInt64).toNat = 1023 from rfl, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  split
  · exact ⟨hf, rfl⟩
  · split
    · split
      · rw [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]; omega
      · split
        · rw [show (0 : UInt64).toNat = 0 from rfl]; omega
        · rw [show (0x3FF0000000000000 : UInt64).toNat = 1023 * 2 ^ 52 from rfl]; omega
    · have hr := toNat_frac (b := b) (e := expo b) (by omega) (by omega)
      have hmk := toNat_mask (e := expo b) (by omega) (by omega)
      have hkp : 0 < 2 ^ (1075 - (expo b).toNat) := Nat.two_pow_pos _
      have hrl := Nat.mod_lt b.toNat hkp
      have hrb := Nat.mod_le b.toNat (2 ^ (1075 - (expo b).toNat))
      have hk52 : 2 ^ (1075 - (expo b).toNat) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsub : (b - frac b (expo b)).toNat = b.toNat - b.toNat % 2 ^ (1075 - (expo b).toNat) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hr]
      -- o corte não passa de um múltiplo de `2^52`
      have hcut : b.toNat % 2 ^ (1075 - (expo b).toNat) ≤ b.toNat % 2 ^ 52 := by
        have hd : 2 ^ (1075 - (expo b).toNat) ∣ 2 ^ 52 := Nat.pow_dvd_pow _ (by omega)
        rw [← Nat.mod_mod_of_dvd b.toNat hd]; exact Nat.mod_le ..
      split
      · exact ⟨hf, rfl⟩
      · split
        · rw [hsub]; omega
        · rw [UInt64.toNat_add, UInt64.toNat_add, hsub, hmk, show (1 : UInt64).toNat = 1 from rfl]; omega

theorem fin64_flip {b : UInt64} : Fin64 (b ^^^ 0x8000000000000000) ↔ Fin64 b := by
  have hb := b.toNat_lt
  unfold Fin64; rw [toNat_flip]; split <;> omega

theorem flip_flip (b : UInt64) : b ^^^ 0x8000000000000000 ^^^ 0x8000000000000000 = b := by
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

theorem floorB_sign (b : UInt64) (hf : Fin64 b) : Fin64 (floorB b) ∧ (floorB b).toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
  have h := ceilB_sign (b ^^^ 0x8000000000000000) (fin64_flip.mpr hf)
  refine ⟨fin64_flip.mpr h.1, ?_⟩
  have h2 := h.2
  have hb := b.toNat_lt
  have hc := (ceilB (b ^^^ 0x8000000000000000)).toNat_lt
  rw [toNat_flip] at h2
  rw [floorB, toNat_flip]
  split <;> split at h2 <;> omega

theorem floorB_nonfin (b : UInt64) (h : ¬ Fin64 b) : floorB b = b := by
  rw [floorB, ceilB_nonfin _ (mt fin64_flip.mp h), flip_flip]

theorem truncB_sign (b : UInt64) (hf : Fin64 b) : Fin64 (truncB b) ∧ (truncB b).toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
  unfold truncB; split
  · exact ceilB_sign b hf
  · exact floorB_sign b hf

theorem truncB_nonfin (b : UInt64) (h : ¬ Fin64 b) : truncB b = b := by
  unfold truncB; split
  · exact ceilB_nonfin b h
  · exact floorB_nonfin b h

/-! ## As versões sem desvio são as mesmas funções -/

theorem sel_eq (c : Bool) (a b : UInt64) : sel c a b = if c then a else b := by
  cases c
  · show b ^^^ ((a ^^^ b) &&& 0) = b
    rw [UInt64.and_zero, UInt64.xor_zero]
  · show b ^^^ ((a ^^^ b) &&& (-1)) = a
    rw [UInt64.and_neg_one, UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

theorem keep_eq (p q : Bool) (x : UInt64) : keep p q x = if p && q then x else 0 := by
  cases p <;> cases q
  · exact UInt64.and_zero
  · exact UInt64.and_zero
  · exact UInt64.and_zero
  · exact UInt64.and_neg_one

/-- Apagar os bits de `m` é subtraí-los. -/
theorem and_not (b m : UInt64) : b &&& ~~~m = b - (b &&& m) := by
  have h : (b &&& m) + (b &&& ~~~m) = b := by
    apply UInt64.toBitVec_inj.mp
    show (b.toBitVec &&& m.toBitVec) + (b.toBitVec &&& ~~~m.toBitVec) = b.toBitVec
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases b.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl
    · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]; cases b.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl
  generalize b &&& m = x at *
  generalize b &&& ~~~m = y at *
  rw [← h, UInt64.add_comm, UInt64.add_sub_cancel]

theorem sub_ne_self (b r : UInt64) : b - r ≠ b ↔ r ≠ 0 := by
  constructor
  · rintro h rfl; exact h (UInt64.sub_zero b)
  · intro h k; apply h
    have k := congrArg UInt64.toBitVec k
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_sub] at k
    show r.toBitVec = 0#64
    bv_omega

theorem flip_add (b : UInt64) : b ^^^ 0x8000000000000000 = b + 0x8000000000000000 := by
  have hb := b.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [toNat_flip, UInt64.toNat_add, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  split <;> omega

theorem flip_neg (b : UInt64) : 0x8000000000000000 ≤ b ^^^ 0x8000000000000000 ↔ ¬ 0x8000000000000000 ≤ b := by
  have hb := b.toNat_lt
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_flip, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
  split <;> omega

theorem expo_flip (b : UInt64) : expo (b ^^^ 0x8000000000000000) = expo b := by
  have hb := b.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [toNat_expo, toNat_expo, toNat_flip]; split <;> omega

theorem frac_flip {b e : UInt64} (h1 : 1023 ≤ e.toNat) (h2 : e.toNat < 1075) : frac (b ^^^ 0x8000000000000000) e = frac b e := by
  apply UInt64.toNat_inj.mp
  rw [toNat_frac h1 h2, toNat_frac h1 h2, toNat_flip]
  have h63 : 2 ^ 63 = 2 ^ (1075 - e.toNat) * 2 ^ (63 - (1075 - e.toNat)) := by
    rw [← Nat.pow_add, show 1075 - e.toNat + (63 - (1075 - e.toNat)) = 63 by omega]
  have hb := b.toNat_lt
  split
  · rw [h63, Nat.add_mul_mod_self_left]
  · exact mod_sub _ _ _ (2 ^ (63 - (1075 - e.toNat))) (by rw [← h63]; omega)

/-- O valor cortado, abaixo de 1: o zero do mesmo sinal. -/
theorem cut_small (b : UInt64) : b &&& ~~~(0x7FFFFFFFFFFFFFFF : UInt64) = if 0x8000000000000000 ≤ b then 0x8000000000000000 else 0 := by
  have hb := b.toNat_lt
  have hm := Float64Key.toNat_mag b
  have e : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  rw [and_not]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hm]
  split
  · rename_i h; have h := UInt64.le_iff_toNat_le.mp h; omega
  · rename_i h; have h := mt UInt64.le_iff_toNat_le.mpr h
    rw [show (0 : UInt64).toNat = 0 from rfl]; omega

theorem ceilW_eq (b : UInt64) : ceilW b = ceilB b := by
  unfold ceilW ceilB cut step
  simp only [sel_eq, keep_eq, decide_eq_true_eq, Bool.and_eq_true, ← UInt64.not_le]
  split
  · rfl
  · split
    · rw [cut_small]
      by_cases hs : 0x8000000000000000 ≤ b
      · simp only [hs, ite_true, not_true, and_false, ite_false]; rfl
      · simp only [hs, ite_false, not_false_eq_true, and_true]
        by_cases h0 : b = 0
        · subst h0; rfl
        · rw [ite_eq_left (Ne.symm h0), ite_eq_right h0]; rfl
    · rw [and_not]
      show b - frac b (expo b) + _ = _
      rw [show (b &&& (0x000FFFFFFFFFFFFF : UInt64) >>> (expo b - 1023)) = frac b (expo b) from rfl]
      simp only [sub_ne_self]
      by_cases hr : frac b (expo b) = 0
      · simp only [hr, ne_eq, not_true, false_and, ite_false, ite_true, UInt64.sub_zero, UInt64.add_zero]
      · by_cases hs : 0x8000000000000000 ≤ b
        · simp only [hr, hs, ne_eq, not_true, and_false, ite_false, ite_true, UInt64.add_zero]
        · simp only [hr, hs, ne_eq, not_false_eq_true, and_true, ite_false, ite_true, UInt64.add_assoc]

theorem floorW_eq (b : UInt64) : floorW b = floorB b := by
  unfold floorB ceilB floorW cut step
  simp only [sel_eq, keep_eq, decide_eq_true_eq, Bool.and_eq_true, expo_flip, flip_neg]
  have he := toNat_expo b
  split
  · exact (flip_flip b).symm
  · rename_i h1
    split
    · rw [cut_small]
      by_cases hs : 0x8000000000000000 ≤ b
      · simp only [hs, ite_true, not_true, ite_false, and_true]
        by_cases h0 : b = 0x8000000000000000
        · subst h0; rfl
        · have : b ^^^ 0x8000000000000000 ≠ 0 := fun k => h0 (by rw [← flip_flip b, k]; rfl)
          rw [ite_eq_left (Ne.symm h0), ite_eq_right this]; rfl
      · simp only [hs, ite_false, not_false_eq_true, and_false, ite_true]; rfl
    · rename_i h2
      have h1 := mt UInt64.le_iff_toNat_le.mpr h1
      have h2 := mt UInt64.lt_iff_toNat_lt.mpr h2
      rw [show (1075 : UInt64).toNat = 1075 from rfl] at h1
      rw [show (1023 : UInt64).toNat = 1023 from rfl] at h2
      rw [frac_flip (by omega) (by omega), and_not,
        show (b &&& (0x000FFFFFFFFFFFFF : UInt64) >>> (expo b - 1023)) = frac b (expo b) from rfl]
      simp only [sub_ne_self]
      by_cases hr : frac b (expo b) = 0
      · simp only [hr, ne_eq, not_true, false_and, ite_false, ite_true, UInt64.sub_zero, UInt64.add_zero, flip_flip]
      · generalize (0x000FFFFFFFFFFFFF : UInt64) >>> (expo b - 1023) = m
        generalize frac b (expo b) = r at *
        by_cases hs : 0x8000000000000000 ≤ b
        · simp only [hr, hs, ne_eq, not_false_eq_true, not_true, and_true, ite_false, ite_true, flip_add]
          apply UInt64.toBitVec_inj.mp
          simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
          bv_omega
        · simp only [hr, hs, ne_eq, not_false_eq_true, and_false, ite_false, ite_true, flip_add]
          apply UInt64.toBitVec_inj.mp
          simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat]
          bv_omega

theorem truncW_eq (b : UInt64) : truncW b = truncB b := by
  unfold truncB
  split
  · rename_i hs
    rw [← ceilW_eq]
    unfold truncW ceilW
    simp only [keep_eq, ← UInt64.not_le, hs, not_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, UInt64.add_zero]
  · rename_i hs
    rw [← floorW_eq]
    unfold truncW floorW
    simp only [keep_eq, hs, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, UInt64.add_zero]

/-! ## Dos bits para `Float` -/

theorem fin64_iff (b : UInt64) : Fin64 b ↔ (Float.ofBits b).isFinite = true := by
  rw [← finB_eq, finB, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, Float64Key.toNat_mag,
    show (0x7FF0000000000000 : UInt64).toNat = 2047 * 2 ^ 52 from rfl]
  unfold Fin64; omega

theorem fin64_toBits (x : Float) : Fin64 x.toBits ↔ x.isFinite = true := by rw [fin64_iff, Float.ofBits_toBits]

theorem not_nan {b : UInt64} (h : Fin64 b) : ¬ isNan64 b := by unfold Fin64 at h; unfold isNan64; omega

theorem toBits_ofBits {b : UInt64} (h : Fin64 b) : (Float.ofBits b).toBits = b := by
  classical
  rw [bits_ofBits64 b, ite_eq_right (not_nan h)]

/-- Uma conta nos bits que não mexe no que não é finito dá o mesmo valor, venha o `NaN` com os bits que vier. -/
theorem ofBits_lift (w : UInt64 → UInt64) (hw : ∀ b, ¬ Fin64 b → w b = b) (b : UInt64) :
    Float.ofBits (w b) = Float.ofBits (w (Float.ofBits b).toBits) := by
  by_cases h : Fin64 b
  · rw [toBits_ofBits h]
  · rw [hw b h, hw _ (fun k => h (by rw [fin64_toBits] at k; exact (fin64_iff b).mpr k)), Float.ofBits_toBits]

theorem ofBits_ceilW (b : UInt64) : Float.ofBits (ceilW b) = ceilF (Float.ofBits b) := by
  rw [ceilW_eq]; exact ofBits_lift _ ceilB_nonfin b
theorem ofBits_floorW (b : UInt64) : Float.ofBits (floorW b) = floorF (Float.ofBits b) := by
  rw [floorW_eq]; exact ofBits_lift _ floorB_nonfin b
theorem ofBits_truncW (b : UInt64) : Float.ofBits (truncW b) = truncF (Float.ofBits b) := by
  rw [truncW_eq]; exact ofBits_lift _ truncB_nonfin b

/-! ## O valor exato -/

/-- **O número exato que um `Float` finito representa**: `± m * 2^e`, com o sinal, a mantissa e o expoente do modelo do Lean. Os dois
zeros valem 0. Infinitos e `NaN` não têm valor; aqui dão 0, e os teoremas pedem `isFinite`. -/
def value (x : Float) : Rat :=
  match x.toModel.unpack with
  | .finite .positive m e _ => (m : Rat) * 2 ^ e
  | .finite .negative m e _ => -((m : Rat) * 2 ^ e)
  | _ => 0

theorem two_pow_rat (k : Nat) : (2 : Rat) ^ (k : Int) = ((2 ^ k : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem U_rat : (U : Rat) = 2 ^ (1074 : Int) := by rw [U_eq]; exact (two_pow_rat 1074).symm

theorem U_rat_pos : (0 : Rat) < (U : Rat) := Rat.natCast_pos.mpr U_pos

theorem scale (m k : Nat) (e : Int) (h : (k : Int) = e + 1074) : (m : Rat) * 2 ^ e * (U : Rat) = ((m * 2 ^ k : Nat) : Rat) := by
  rw [U_rat, Rat.mul_assoc, ← Rat.zpow_add (by decide), ← h, Rat.zpow_natCast, Rat.natCast_mul, Rat.natCast_pow]; rfl

/-- `value` é `fix` em unidades de `2^-1074`. -/
theorem value_fix (x : Float) (hf : x.isFinite = true) : value x * (U : Rat) = (fix x.toBits : Rat) := by
  have hf' : x.toModel.unpack.isFinite = true := hf
  unfold value
  split
  · rename_i m e hm h
    obtain ⟨k, hk, hx⟩ := fix_unpack x.toBits (by rw [Float.ofBits_toBits]; exact h)
    rw [scale m k e hk, hx]; rfl
  · rename_i m e hm h
    obtain ⟨k, hk, hx⟩ := fix_unpack x.toBits (by rw [Float.ofBits_toBits]; exact h)
    rw [Rat.neg_mul, scale m k e hk, hx]; rfl
  · rename_i h1 h2
    rw [Rat.zero_mul]
    cases h : x.toModel.unpack with
    | infinity s => rw [h] at hf'; cases hf'
    | notANumber => rw [h] at hf'; cases hf'
    | finite s m e hm => cases s; exact absurd h (h2 m e hm); exact absurd h (h1 m e hm)
    | zero s =>
      rcases (zero_iff64 x).mp ⟨s, h⟩ with e | e <;> rw [e]
      · rw [show fix 0 = 0 from by decide]; rfl
      · rw [show fix 0x8000000000000000 = 0 from by decide]; rfl

theorem value_le (x : Float) (hf : x.isFinite = true) (w : Int) : value x ≤ w ↔ fix x.toBits ≤ w * (U : Int) := by
  rw [← Rat.intCast_le_intCast, ← value_fix x hf, Rat.intCast_mul]
  exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt U_rat_pos), fun h => Rat.le_of_mul_le_mul_right h U_rat_pos⟩

theorem le_value (x : Float) (hf : x.isFinite = true) (w : Int) : w ≤ value x ↔ w * (U : Int) ≤ fix x.toBits := by
  rw [← Rat.intCast_le_intCast, ← value_fix x hf, Rat.intCast_mul]
  exact ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt U_rat_pos), fun h => Rat.le_of_mul_le_mul_right h U_rat_pos⟩

theorem value_int (x : Float) (hf : x.isFinite = true) (z : Int) (h : fix x.toBits = z * (U : Int)) : value x = z :=
  Rat.le_antisymm ((value_le x hf z).mpr (by rw [h]; exact Int.le_refl _)) ((le_value x hf z).mpr (by rw [h]; exact Int.le_refl _))

theorem U_int_pos : (0 : Int) < (U : Int) := Int.natCast_pos.mpr U_pos

/-! ## O significado -/

/-- **`ceil`**: de um valor finito, o resultado é um número inteiro finito, o **menor inteiro que não é menor** que o valor. -/
theorem ceilF_spec (x : Float) (hf : x.isFinite = true) :
    (ceilF x).isFinite = true ∧ ∃ z : Int, value (ceilF x) = z ∧ value x ≤ z ∧ ∀ w : Int, value x ≤ w → z ≤ w := by
  have hx := (fin64_toBits x).mpr hf
  have hs := (ceilB_sign _ hx).1
  have hc : (ceilF x).isFinite = true := (fin64_iff _).mp hs
  obtain ⟨z, h1, h2, h3⟩ := ceilB_spec _ hx
  refine ⟨hc, z, value_int _ hc z (by rw [ceilF, toBits_ofBits hs]; exact h1), (value_le x hf z).mpr h3, fun w hw => ?_⟩
  have := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le h2 ((value_le x hf w).mp hw)) (Int.le_of_lt U_int_pos)
  omega

/-- **`floor`**: de um valor finito, o resultado é um número inteiro finito, o **maior inteiro que não é maior** que o valor. -/
theorem floorF_spec (x : Float) (hf : x.isFinite = true) :
    (floorF x).isFinite = true ∧ ∃ z : Int, value (floorF x) = z ∧ z ≤ value x ∧ ∀ w : Int, w ≤ value x → w ≤ z := by
  have hx := (fin64_toBits x).mpr hf
  have hs := (floorB_sign _ hx).1
  have hc : (floorF x).isFinite = true := (fin64_iff _).mp hs
  obtain ⟨z, h1, h2, h3⟩ := floorB_spec _ hx
  refine ⟨hc, z, value_int _ hc z (by rw [floorF, toBits_ofBits hs]; exact h1), (le_value x hf z).mpr h2, fun w hw => ?_⟩
  have := Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt ((le_value x hf w).mp hw) h3) (Int.le_of_lt U_int_pos)
  omega

theorem fix_neg {b : UInt64} (h : 0x8000000000000000 ≤ b) : fix b ≤ 0 := by
  have h := UInt64.le_iff_toNat_le.mp h
  rw [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl] at h
  rw [fix, ite_eq_right (by omega)]; omega

theorem fix_nonneg {b : UInt64} (h : ¬ 0x8000000000000000 ≤ b) : 0 ≤ fix b := by
  have h := mt UInt64.le_iff_toNat_le.mpr h
  rw [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl] at h
  rw [fix, ite_eq_left (by omega)]; omega

/-- **`truncate`**: de um valor finito, o resultado é um número inteiro finito, o **mais próximo do valor na direção do zero**: nos
valores não negativos, o maior inteiro que não é maior; nos não positivos, o menor que não é menor. -/
theorem truncF_spec (x : Float) (hf : x.isFinite = true) :
    (truncF x).isFinite = true ∧ ∃ z : Int, value (truncF x) = z ∧
      (0 ≤ value x → z ≤ value x ∧ ∀ w : Int, w ≤ value x → w ≤ z) ∧
      (value x ≤ 0 → value x ≤ z ∧ ∀ w : Int, value x ≤ w → z ≤ w) := by
  by_cases h : 0x8000000000000000 ≤ x.toBits
  · have e : truncF x = ceilF x := by rw [truncF, truncB, ite_eq_left h]; rfl
    obtain ⟨hc, z, h1, h2, h3⟩ := ceilF_spec x hf
    have hv : value x ≤ ((0 : Int) : Rat) := (value_le x hf 0).mpr (by rw [Int.zero_mul]; exact fix_neg h)
    rw [e]
    refine ⟨hc, z, h1, fun h0 => ?_, fun _ => ⟨h2, h3⟩⟩
    have hx : value x = ((0 : Int) : Rat) := Rat.le_antisymm hv h0
    rw [hx] at h2 h3 ⊢
    have hz : z = 0 := Int.le_antisymm (h3 0 Rat.le_refl) (Rat.intCast_le_intCast.mp h2)
    subst hz
    exact ⟨Rat.le_refl, fun w hw => Rat.intCast_le_intCast.mp hw⟩
  · have e : truncF x = floorF x := by rw [truncF, truncB, ite_eq_right h]; rfl
    obtain ⟨hc, z, h1, h2, h3⟩ := floorF_spec x hf
    have hv : ((0 : Int) : Rat) ≤ value x := (le_value x hf 0).mpr (by rw [Int.zero_mul]; exact fix_nonneg h)
    rw [e]
    refine ⟨hc, z, h1, fun _ => ⟨h2, h3⟩, fun h0 => ?_⟩
    have hx : value x = ((0 : Int) : Rat) := Rat.le_antisymm h0 hv
    rw [hx] at h2 h3 ⊢
    have hz : z = 0 := Int.le_antisymm (Rat.intCast_le_intCast.mp h2) (h3 0 Rat.le_refl)
    subst hz
    exact ⟨Rat.le_refl, fun w hw => Rat.intCast_le_intCast.mp hw⟩

/-- **Infinitos e `NaN` ficam como estão.** -/
theorem ceilF_nonfinite (x : Float) (h : x.isFinite = false) : ceilF x = x := by
  rw [ceilF, ceilB_nonfin _ (fun k => by rw [(fin64_toBits x).mp k] at h; cases h), Float.ofBits_toBits]
theorem floorF_nonfinite (x : Float) (h : x.isFinite = false) : floorF x = x := by
  rw [floorF, floorB_nonfin _ (fun k => by rw [(fin64_toBits x).mp k] at h; cases h), Float.ofBits_toBits]
theorem truncF_nonfinite (x : Float) (h : x.isFinite = false) : truncF x = x := by
  rw [truncF, truncB_nonfin _ (fun k => by rw [(fin64_toBits x).mp k] at h; cases h), Float.ofBits_toBits]

theorem sign_lift (w : UInt64 → UInt64) (hn : ∀ b, ¬ Fin64 b → w b = b)
    (hs : ∀ b, Fin64 b → Fin64 (w b) ∧ (w b).toNat / 2 ^ 63 = b.toNat / 2 ^ 63) (x : Float) :
    (Float.ofBits (w x.toBits)).toBits >>> 63 = x.toBits >>> 63 := by
  by_cases h : Fin64 x.toBits
  · rw [toBits_ofBits (hs _ h).1]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    exact (hs _ h).2
  · rw [hn _ h, Float.ofBits_toBits]

/-- **O bit de sinal do resultado é o da entrada**, para todo valor. Assim `-0.0` dá `-0.0`, `0.0` dá `0.0` e `ceil(-0.5)` dá `-0.0`. -/
theorem ceilF_sign (x : Float) : (ceilF x).toBits >>> 63 = x.toBits >>> 63 := sign_lift _ ceilB_nonfin ceilB_sign x
theorem floorF_sign (x : Float) : (floorF x).toBits >>> 63 = x.toBits >>> 63 := sign_lift _ floorB_nonfin floorB_sign x
theorem truncF_sign (x : Float) : (truncF x).toBits >>> 63 = x.toBits >>> 63 := sign_lift _ truncB_nonfin truncB_sign x

end Tabulean.CeilBits
