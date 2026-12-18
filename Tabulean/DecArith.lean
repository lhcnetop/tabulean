import Tabulean.Decimal

/-! # Contas entre decimais, sobre `Int`

Um decimal de escala `s` é um inteiro `n` que vale `n · 10⁻ˢ`. As contas daqui recebem e devolvem esses inteiros, e só olham a
largura no fim: um resultado com mais de 38 dígitos é `none`. São elas que `+`, `-`, `*`, `sum` e `cast` usam, para `decimal` e para
`decimal128`, e os teoremas dizem o valor exato do resultado:

* `add_spec`, `sub_spec`, `sum_spec`: soma e diferença exatas, na maior das duas escalas;
* `mul_spec`: o produto exato `a · b` (escala `sa + sb`) levado à maior das duas escalas pelo inteiro mais próximo, e no meio de dois,
  pelo par (`roundDiv_spec`), como no polars. Sem casas a cortar (`min sa sb = 0`), o produto é exato (`mul_exact`);
* `rescale_spec`: mudar a escala multiplica por `10ᵏ`, sem perda, ou arredonda como o `*`. -/

namespace Tabulean.DecArith

/-- `10³⁸`: um decimal de 38 dígitos fica estritamente entre `-10³⁸` e `10³⁸`. -/
def lim : Int := 100000000000000000000000000000000000000

theorem lim_eq : lim = 10 ^ 38 := by decide

/-- O inteiro, se tem no máximo 38 dígitos. -/
@[inline] def fit (n : Int) : Option Int := if -lim < n ∧ n < lim then some n else none

theorem fit_eq_some {n r : Int} : fit n = some r ↔ r = n ∧ -lim < n ∧ n < lim := by
  unfold fit
  split
  · rename_i h; simp only [Option.some.injEq]; exact ⟨fun e => ⟨e.symm, h⟩, fun e => e.1.symm⟩
  · rename_i h; simp only [reduceCtorEq, false_iff]; exact fun e => h e.2

theorem fit_eq_none {n : Int} : fit n = none ↔ ¬ (-lim < n ∧ n < lim) := by
  unfold fit; split <;> simp_all

/-! ### Arredondar uma divisão: metade para o par -/

/-- `n / m` pelo inteiro mais próximo, e no meio de dois, pelo par. Para `m > 0`. -/
def roundDiv (n m : Int) : Int :=
  let q := n / m
  let r := n % m
  if 2 * r < m then q else if m < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1

/-- **`roundDiv` arredonda para o mais próximo, e o empate vai para o par.** O resto `n - q·m` tem no máximo metade de `m`, e se
tem exatamente metade, `q` é par. -/
theorem roundDiv_spec (n m : Int) (hm : 0 < m) :
    -m ≤ 2 * (n - roundDiv n m * m) ∧ 2 * (n - roundDiv n m * m) ≤ m ∧
    ((2 * (n - roundDiv n m * m) = m ∨ 2 * (n - roundDiv n m * m) = -m) → roundDiv n m % 2 = 0) := by
  unfold roundDiv
  simp only
  have e := Int.emod_add_ediv_mul n m
  have r0 := Int.emod_nonneg n (show m ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos n hm
  generalize n / m = q at e ⊢
  generalize n % m = r at e r0 r1 ⊢
  split <;> (try split) <;> (try split) <;> (try simp only [Int.add_mul, Int.one_mul]) <;> omega

/-- Se `m` divide `n`, não há o que arredondar. -/
theorem roundDiv_of_dvd {n m : Int} (hm : 0 < m) (h : m ∣ n) : roundDiv n m = n / m := by
  unfold roundDiv
  simp only [Int.emod_eq_zero_of_dvd h]
  rw [if_pos (by omega)]

theorem roundDiv_one (n : Int) : roundDiv n 1 = n := by
  rw [roundDiv_of_dvd (by decide) (Int.one_dvd n), Int.ediv_one]

/-! ### Soma, diferença e produto -/

/-- `a · 10⁻ˢᵃ + b · 10⁻ˢᵇ`, na escala `max sa sb`. -/
@[inline] def add (a : Int) (sa : Nat) (b : Int) (sb : Nat) : Option Int :=
  fit (a * 10 ^ (max sa sb - sa) + b * 10 ^ (max sa sb - sb))

/-- `a · 10⁻ˢᵃ - b · 10⁻ˢᵇ`, na escala `max sa sb`. -/
@[inline] def sub (a : Int) (sa : Nat) (b : Int) (sb : Nat) : Option Int :=
  fit (a * 10 ^ (max sa sb - sa) - b * 10 ^ (max sa sb - sb))

/-- `a · 10⁻ˢᵃ · b · 10⁻ˢᵇ`, levado à escala `max sa sb` (metade para o par). -/
@[inline] def mul (a : Int) (sa : Nat) (b : Int) (sb : Nat) : Option Int :=
  fit (roundDiv (a * b) (10 ^ min sa sb))

/-- A soma de valores de mesma escala. -/
def sum (xs : List Int) : Option Int := fit xs.sum

theorem pow_sub_mul {s k : Nat} (h : k ≤ s) : (10 : Int) ^ (s - k) * 10 ^ k = 10 ^ s := by
  rw [← Int.pow_add, Nat.sub_add_cancel h]

/-- **A soma é exata**: `r · 10⁻ˢ = a · 10⁻ˢᵃ + b · 10⁻ˢᵇ`, com `s = max sa sb` (multiplicado por `10ˢᵃ⁺ˢᵇ`), e só falta quando o
resultado passa de 38 dígitos. -/
theorem add_spec {a b r : Int} {sa sb : Nat} (h : add a sa b sb = some r) :
    r * 10 ^ sa * 10 ^ sb = (a * 10 ^ sb + b * 10 ^ sa) * 10 ^ max sa sb ∧ -lim < r ∧ r < lim := by
  unfold add at h
  obtain ⟨rfl, h1, h2⟩ := fit_eq_some.mp h
  refine ⟨?_, h1, h2⟩
  have ea := pow_sub_mul (Nat.le_max_left sa sb)
  have eb := pow_sub_mul (Nat.le_max_right sa sb)
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  congr 1
  · rw [← ea]; ac_rfl
  · rw [← eb]; ac_rfl

theorem add_eq_none {a b : Int} {sa sb : Nat} :
    add a sa b sb = none ↔ ¬ (-lim < a * 10 ^ (max sa sb - sa) + b * 10 ^ (max sa sb - sb) ∧
      a * 10 ^ (max sa sb - sa) + b * 10 ^ (max sa sb - sb) < lim) := fit_eq_none

/-- **A diferença é exata**, como a soma. -/
theorem sub_spec {a b r : Int} {sa sb : Nat} (h : sub a sa b sb = some r) :
    r * 10 ^ sa * 10 ^ sb = (a * 10 ^ sb - b * 10 ^ sa) * 10 ^ max sa sb ∧ -lim < r ∧ r < lim := by
  have e : sub a sa b sb = add a sa (-b) sb := by unfold sub add; rw [Int.sub_eq_add_neg, Int.neg_mul]
  rw [e] at h
  obtain ⟨h1, h2⟩ := add_spec h
  refine ⟨?_, h2⟩
  rw [h1, Int.sub_eq_add_neg, Int.neg_mul]

/-- **O produto é o exato arredondado**: `r` é o inteiro mais próximo de `a · b / 10^(min sa sb)` (o produto exato, de escala
`sa + sb`, na escala `max sa sb`), e no meio de dois, o par. Falta só quando o resultado passa de 38 dígitos. -/
theorem mul_spec {a b r : Int} {sa sb : Nat} (h : mul a sa b sb = some r) :
    r = roundDiv (a * b) (10 ^ min sa sb) ∧ -lim < r ∧ r < lim := by
  unfold mul at h
  obtain ⟨e, h1, h2⟩ := fit_eq_some.mp h
  subst e
  exact ⟨rfl, h1, h2⟩

/-- **Sem casas a cortar, o produto é exato**: se uma das escalas é zero, `r = a · b`, de escala `sa + sb = max sa sb`. -/
theorem mul_exact {a b r : Int} {sa sb : Nat} (h0 : min sa sb = 0) (h : mul a sa b sb = some r) : r = a * b := by
  obtain ⟨e, _⟩ := mul_spec h
  rw [e, h0, Int.pow_zero, roundDiv_one]

/-- **A soma de uma lista é exata**, e falta só quando passa de 38 dígitos. -/
theorem sum_spec {xs : List Int} {r : Int} (h : sum xs = some r) : r = xs.sum ∧ -lim < r ∧ r < lim := by
  obtain ⟨e, h1, h2⟩ := fit_eq_some.mp h
  subst e
  exact ⟨rfl, h1, h2⟩

/-! ### Mudar a escala -/

/-- `n · 10⁻ˢ¹` na escala `s₂`: sem perda se `s₁ ≤ s₂`; senão pelo mais próximo, e no meio, pelo par. -/
@[inline] def rescale (n : Int) (s₁ s₂ : Nat) : Int :=
  if s₁ ≤ s₂ then n * 10 ^ (s₂ - s₁) else roundDiv n (10 ^ (s₁ - s₂))

/-- **Mudar para uma escala maior é exato**: `r · 10⁻ˢ² = n · 10⁻ˢ¹`. -/
theorem rescale_up {n : Int} {s₁ s₂ : Nat} (h : s₁ ≤ s₂) : rescale n s₁ s₂ * 10 ^ s₁ = n * 10 ^ s₂ := by
  unfold rescale; rw [if_pos h, Int.mul_assoc, pow_sub_mul h]

/-- Para uma escala menor, é o arredondamento de `roundDiv_spec`. -/
theorem rescale_down {n : Int} {s₁ s₂ : Nat} (h : s₂ < s₁) : rescale n s₁ s₂ = roundDiv n (10 ^ (s₁ - s₂)) := by
  unfold rescale; rw [if_neg (by omega)]

/-- As unidades inteiras, cortando as casas decimais na direção do zero, como o `cast` do polars para inteiros. -/
@[inline] def trunc (n : Int) (s : Nat) : Int := n.tdiv (10 ^ s)

end Tabulean.DecArith
