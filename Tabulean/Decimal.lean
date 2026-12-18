import Tabulean.Int128

/-! # Números decimais exatos

Um `Decimal p s` é um inteiro de 64 bits que conta unidades de `10⁻ˢ`: em `Decimal 10 2`, `12.34` é `1234`. `p` é o número total de dígitos
(até 18) e `s` quantos deles ficam depois da vírgula. Um tipo que não existe, como `Decimal 30 2` ou `Decimal 2 3`, não compila. -/

namespace Tabulean

/-- As precisões e escalas que cabem em 64 bits. -/
abbrev Decimal.Ok (p s : Nat) : Prop := 0 < p ∧ p ≤ 18 ∧ s ≤ p

instance Decimal.okDecidable (p s : Nat) : Decidable (Decimal.Ok p s) := inferInstanceAs (Decidable (_ ∧ _))

structure Decimal (p s : Nat) (ok : Decimal.Ok p s := by decide) where
  /-- O valor em unidades de `10⁻ˢ`. Um `Decimal` feito por `Decimal.of` ou `Decimal.ofUnits?` tem no máximo `p` dígitos (`Decimal.Fits`). -/
  units : Int64
  deriving Inhabited

namespace Decimal
variable {p s : Nat} {ok : Ok p s}

instance : BEq (Decimal p s ok) := ⟨fun a b => a.units == b.units⟩
instance : LawfulBEq (Decimal p s ok) where
  rfl {a} := beq_self_eq_true a.units
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg _ (eq_of_beq (α := Int64) h)
instance : DecidableEq (Decimal p s ok) := fun a b =>
  if h : a.units = b.units then isTrue (by cases a; cases b; exact congrArg _ h) else isFalse fun e => h (congrArg units e)
instance : Hashable (Decimal p s ok) := ⟨fun a => hash a.units⟩
instance : Repr (Decimal p s ok) := ⟨fun a _ => "⟨" ++ repr a.units ++ "⟩"⟩
instance : LE (Decimal p s ok) := ⟨fun a b => a.units ≤ b.units⟩
instance : LT (Decimal p s ok) := ⟨fun a b => a.units < b.units⟩
instance (a b : Decimal p s ok) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.units ≤ b.units))
instance (a b : Decimal p s ok) : Decidable (a < b) := inferInstanceAs (Decidable (a.units < b.units))

/-- Tem no máximo `p` dígitos? -/
def Fits (x : Decimal p s ok) : Prop := -10 ^ p < x.units.toInt ∧ x.units.toInt < 10 ^ p

instance (x : Decimal p s ok) : Decidable x.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-- O decimal de `n` unidades de `10⁻ˢ`; `none` se tem mais de `p` dígitos. -/
def ofUnits? (p s : Nat) (n : Int) (ok : Ok p s := by decide) : Option (Decimal p s ok) :=
  if -10 ^ p < n ∧ n < 10 ^ p then some ⟨Int64.ofInt n⟩ else none

theorem pow_le (ok : Ok p s) : (10 : Int) ^ p ≤ 10 ^ 18 := by
  have : (10 : Nat) ^ p ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) ok.2.1
  exact_mod_cast this

/-- **`ofUnits?` é exato**: devolve o decimal com essas unidades, e só falha se não cabe em `p` dígitos. -/
theorem ofUnits?_eq_some {n : Int} {x : Decimal p s ok} : ofUnits? p s n ok = some x ↔ x.units.toInt = n ∧ x.Fits := by
  have h18 := pow_le ok
  unfold ofUnits? Fits
  constructor
  · intro h
    split at h
    · rename_i hn
      cases h
      have e : (Int64.ofInt n).toInt = n := Int64.toInt_ofInt_of_le (by omega) (by omega)
      simp only [e]; exact ⟨trivial, hn⟩
    · cases h
  · rintro ⟨e, h⟩
    rw [e] at h
    rw [ite_eq_left h, ← e, Int64.ofInt_toInt]

/-- Um número escrito em base 10, sem arredondar: `num · 10⁻ᵉˣᵖ`. É o tipo do argumento de `Decimal.of`, e aceita `5`, `12.34` e `-0.5`. -/
structure Exact where
  num : Int
  exp : Nat

instance (n : Nat) : OfNat Exact n := ⟨⟨n, 0⟩⟩
instance : OfScientific Exact := ⟨fun m neg e => if neg then ⟨m, e⟩ else ⟨m * 10 ^ e, 0⟩⟩
instance : Neg Exact := ⟨fun x => ⟨-x.num, x.exp⟩⟩

/-- O número em unidades de `10⁻ˢ`; `none` se tem dígitos depois disso. -/
def Exact.units? (x : Exact) (s : Nat) : Option Int :=
  if x.exp ≤ s then some (x.num * 10 ^ (s - x.exp))
  else if x.num % 10 ^ (x.exp - s) = 0 then some (x.num / 10 ^ (x.exp - s)) else none

/-- **`units?` não arredonda**: `n · 10⁻ˢ = num · 10⁻ᵉˣᵖ`. -/
theorem Exact.units?_spec {x : Exact} {s : Nat} {n : Int} (h : x.units? s = some n) : n * 10 ^ x.exp = x.num * 10 ^ s := by
  unfold Exact.units? at h
  split at h
  · rename_i le
    cases h
    rw [Int.mul_assoc, ← Int.pow_add, Nat.sub_add_cancel le]
  · rename_i le
    split at h
    · rename_i hm
      cases h
      have e : x.exp = (x.exp - s) + s := by omega
      rw [e, Int.pow_add, ← Int.mul_assoc, Nat.add_sub_cancel, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)]
    · cases h

/-- O número como `Decimal p s`; `none` se não cabe exatamente. -/
def Exact.to? (x : Exact) (p s : Nat) (ok : Ok p s := by decide) : Option (Decimal p s ok) := (x.units? s).bind (ofUnits? p s · ok)

/-- Um decimal, para literais: `lit (Decimal.of 10 2 12.34)`. Um número que não cabe exatamente (`Decimal.of 10 2 0.005`) é erro de
**compilação**. O `done` é para quando o tipo esperado já trouxe `ok`, como em `col "p" >. lit (Decimal.of 10 2 1)`. -/
def of (p s : Nat) (x : Exact) (ok : Ok p s := by first | done | decide) (fits : (x.to? p s ok).isSome := by decide) : Decimal p s ok := (x.to? p s ok).get fits

/-- **`of` é exato**: o valor é o número escrito, e tem no máximo `p` dígitos. -/
theorem of_spec (x : Exact) (fits : (x.to? p s ok).isSome) :
    (of p s x ok fits).units.toInt * 10 ^ x.exp = x.num * 10 ^ s ∧ (of p s x ok fits).Fits := by
  have h : x.to? p s ok = some (of p s x ok fits) := (Option.some_get fits).symm
  unfold Exact.to? at h
  cases hu : x.units? s with
  | none => rw [hu] at h; cases h
  | some n =>
    rw [hu] at h
    obtain ⟨e, f⟩ := ofUnits?_eq_some.1 h
    rw [e]; exact ⟨Exact.units?_spec hu, f⟩

/-- Sempre com os `s` dígitos depois do ponto: `12.30`. -/
def toDigits (x : Decimal p s ok) : String :=
  let n := x.units.toInt.natAbs
  let sign := if x.units.toInt < 0 then "-" else ""
  let frac := toString (n % 10 ^ s)
  sign ++ toString (n / 10 ^ s) ++ (if s = 0 then "" else "." ++ "".pushn '0' (s - frac.length) ++ frac)

instance : ToString (Decimal p s ok) := ⟨toDigits⟩

end Decimal

/-! ## Até 38 dígitos, em 128 bits

`Decimal128 p s` é o mesmo número exato, com `p` de 19 a 38, num `I128` (até 18 dígitos o tipo é `Decimal`). É o tipo do resultado das contas entre decimais (`+`, `-`, `*` e `sum`
dão `Decimal128 38 s`, como no polars). As contas estão em `DecArith`, sobre `Int`: o valor não depende de onde os números estão
guardados. -/

/-- As precisões e escalas que cabem em 128 bits. -/
abbrev Decimal128.Ok (p s : Nat) : Prop := 18 < p ∧ p ≤ 38 ∧ s ≤ p

instance Decimal128.okDecidable (p s : Nat) : Decidable (Decimal128.Ok p s) := inferInstanceAs (Decidable (_ ∧ _))

structure Decimal128 (p s : Nat) (ok : Decimal128.Ok p s := by decide) where
  /-- O valor em unidades de `10⁻ˢ`. Um `Decimal128` feito pelas contas tem no máximo `p` dígitos (`Decimal128.Fits`). -/
  units : I128
  deriving Inhabited

namespace Decimal128
variable {p s : Nat} {ok : Ok p s}

instance : BEq (Decimal128 p s ok) := ⟨fun a b => a.units == b.units⟩
instance : LawfulBEq (Decimal128 p s ok) where
  rfl {a} := beq_self_eq_true a.units
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg _ (eq_of_beq (α := I128) h)
instance : DecidableEq (Decimal128 p s ok) := fun a b =>
  if h : a.units = b.units then isTrue (by cases a; cases b; exact congrArg _ h) else isFalse fun e => h (congrArg units e)
instance : Hashable (Decimal128 p s ok) := ⟨fun a => hash a.units⟩
instance : Repr (Decimal128 p s ok) := ⟨fun a _ => "⟨" ++ repr a.units.toInt ++ "⟩"⟩
instance : LE (Decimal128 p s ok) := ⟨fun a b => a.units ≤ b.units⟩
instance : LT (Decimal128 p s ok) := ⟨fun a b => a.units < b.units⟩
instance (a b : Decimal128 p s ok) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.units ≤ b.units))
instance (a b : Decimal128 p s ok) : Decidable (a < b) := inferInstanceAs (Decidable (a.units < b.units))

/-- O valor em unidades de `10⁻ˢ`. -/
@[inline] def toInt (x : Decimal128 p s ok) : Int := x.units.toInt

/-- Tem no máximo `p` dígitos? -/
def Fits (x : Decimal128 p s ok) : Prop := -10 ^ p < x.toInt ∧ x.toInt < 10 ^ p

instance (x : Decimal128 p s ok) : Decidable x.Fits := inferInstanceAs (Decidable (_ ∧ _))

theorem pow_le (ok : Ok p s) : (10 : Int) ^ p ≤ 10 ^ 38 := by
  have : (10 : Nat) ^ p ≤ 10 ^ 38 := Nat.pow_le_pow_right (by decide) ok.2.1
  exact_mod_cast this

/-- O decimal de `n` unidades de `10⁻ˢ`; `none` se tem mais de `p` dígitos. -/
@[inline] def ofUnits? (p s : Nat) (n : Int) (ok : Ok p s := by decide) : Option (Decimal128 p s ok) :=
  if -10 ^ p < n ∧ n < 10 ^ p then some ⟨I128.ofInt n⟩ else none

/-- **`ofUnits?` é exato**: devolve o decimal com essas unidades, e só falha se não cabe em `p` dígitos. -/
theorem ofUnits?_eq_some {n : Int} {x : Decimal128 p s ok} : ofUnits? p s n ok = some x ↔ x.toInt = n ∧ x.Fits := by
  have h38 := pow_le ok
  unfold ofUnits? Fits toInt
  constructor
  · intro h
    split at h
    · rename_i hn
      cases h
      have e : (I128.ofInt n).toInt = n := I128.toInt_ofInt (by omega) (by omega)
      simp only [e]; exact ⟨trivial, hn⟩
    · cases h
  · rintro ⟨e, h⟩
    rw [e] at h
    rw [if_pos h, ← e, I128.ofInt_toInt]

theorem ofUnits?_eq_none {n : Int} : ofUnits? p s n ok = none ↔ ¬ (-10 ^ p < n ∧ n < 10 ^ p) := by
  unfold ofUnits?; split <;> simp_all

/-- Sempre com os `s` dígitos depois do ponto: `12.30`. -/
def toDigits (x : Decimal128 p s ok) : String :=
  let n := x.toInt.natAbs
  let sign := if x.toInt < 0 then "-" else ""
  let frac := toString (n % 10 ^ s)
  sign ++ toString (n / 10 ^ s) ++ (if s = 0 then "" else "." ++ "".pushn '0' (s - frac.length) ++ frac)

instance : ToString (Decimal128 p s ok) := ⟨toDigits⟩

theorem lt_iff (a b : Decimal128 p s ok) : a < b ↔ a.toInt < b.toInt := Iff.rfl
theorem le_iff (a b : Decimal128 p s ok) : a ≤ b ↔ a.toInt ≤ b.toInt := Iff.rfl
theorem eq_iff (a b : Decimal128 p s ok) : a = b ↔ a.toInt = b.toInt := by
  constructor
  · intro h; rw [h]
  · intro h; cases a; cases b; exact congrArg _ (I128.toInt_inj h)

end Decimal128
end Tabulean
