import Tabulean.Proof.FloatKey

/-! # A ordem de `Float` na API: a do polars

`floatLt`/`floatLe` são o `<`/`≤` de IEEE, com `NaN` igual a si mesmo e maior que todos os outros
valores; `-0.0` e `0.0` são iguais. É uma ordem total a menos da igualdade da API (`floatEq`).

A prova vem do modelo lógico de `Float` do Lean: a forma desempacotada vira uma tripla de inteiros
(`tkey`) comparada em ordem lexicográfica (`floatLt_iff`). -/

namespace Tabulean

/-- `a < b`, com `NaN` maior que tudo. -/
@[inline] def DType.floatLt (a b : Float) : Bool := a == a && !(b ≤ a : Bool)
/-- `a ≤ b`, com `NaN` maior que tudo e `NaN ≤ NaN`. -/
@[inline] def DType.floatLe (a b : Float) : Bool := !(b == b) || (a ≤ b : Bool)
/-- `a < b`, com `NaN` menor que tudo: a ordem do `max`, que só dá `NaN` se não houver outro valor. -/
@[inline] def DType.floatLtMax (a b : Float) : Bool := b == b && !(b ≤ a : Bool)
@[inline] def DType.float32Lt (a b : Float32) : Bool := a == a && !(b ≤ a : Bool)
@[inline] def DType.float32Le (a b : Float32) : Bool := !(b == b) || (a ≤ b : Bool)

namespace FloatLt
open Float.Model Float.Model.UnpackedFloat

/-- Classe, expoente e mantissa com sinal. -/
def key : UnpackedFloat → Int × Int × Int
  | .notANumber => (0, 0, 0)
  | .infinity .negative => (-2, 0, 0)
  | .infinity .positive => (2, 0, 0)
  | .zero _ => (0, 0, 0)
  | .finite .negative m e _ => (-1, -e, -m)
  | .finite .positive m e _ => (1, e, m)

def lex (a b : Int × Int × Int) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

instance (a b : Int × Int × Int) : Decidable (lex a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem cmp_lt (a b : UnpackedFloat) :
    a.compare b = some .lt ↔ a.isNaN = false ∧ b.isNaN = false ∧ lex (key a) (key b) := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    first
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]; done)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]; decide)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex, Ordering.then_eq_lt, Ordering.swap_eq_lt,
        Ordering.swap_eq_gt, Ordering.then_eq_gt, Int.compare_eq_lt, Int.compare_eq_gt, Nat.compare_eq_lt,
        Nat.compare_eq_gt] <;> omega)

theorem cmp_gt (a b : UnpackedFloat) :
    a.compare b = some .gt ↔ a.isNaN = false ∧ b.isNaN = false ∧ lex (key b) (key a) := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    first
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]; done)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex]; decide)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, lex, Ordering.then_eq_lt, Ordering.swap_eq_lt,
        Ordering.swap_eq_gt, Ordering.then_eq_gt, Int.compare_eq_lt, Int.compare_eq_gt, Nat.compare_eq_lt,
        Nat.compare_eq_gt] <;> omega)

theorem cmp_none (a b : UnpackedFloat) : a.compare b = none ↔ a.isNaN = true ∨ b.isNaN = true := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    simp [UnpackedFloat.compare, UnpackedFloat.isNaN]

/-- Chave de ordem da API: `NaN` acima de `+∞`. -/
def tkey (a : UnpackedFloat) : Int × Int × Int := if a.isNaN then (3, 0, 0) else key a

theorem key_lt_three (a : UnpackedFloat) : (key a).1 < 3 := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;> simp [key]

/-- As quatro comparações do modelo, pela chave. -/
theorem tkey_spec (a b : UnpackedFloat) :
    ((a.beq a && !(b.le a)) = true ↔ lex (tkey a) (tkey b)) ∧
    ((!(b.beq b) || a.le b) = true ↔ ¬ lex (tkey b) (tkey a)) ∧
    (((a.isNaN && b.isNaN) || a.beq b) = true ↔ ¬ lex (tkey a) (tkey b) ∧ ¬ lex (tkey b) (tkey a)) := by
  have hs : ∀ x : UnpackedFloat, x.beq x = !x.isNaN := by
    intro x
    have := (FloatKey.compare_eq_iff x x)
    cases x <;> simp_all [UnpackedFloat.beq, UnpackedFloat.isNaN]
  have key3a := key_lt_three a
  have key3b := key_lt_three b
  have hl := cmp_lt a b; have hg := cmp_gt a b; have hn := cmp_none a b
  have hl' := cmp_lt b a; have hg' := cmp_gt b a; have hn' := cmp_none b a
  rw [hs, hs]
  unfold tkey
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [ha, hb, true_and, and_true, false_and, Bool.true_eq_false, Bool.false_eq_true, or_false, or_true,
      iff_true, iff_false, ite_true, ite_false] at hl hg hn hl' hg' hn' ⊢
  · have e : a.le b = true ↔ ¬ lex (key b) (key a) := by
      unfold UnpackedFloat.le; rcases h : a.compare b with _ | _ | _ | _ <;> simp_all
    have e' : b.le a = true ↔ ¬ lex (key a) (key b) := by
      unfold UnpackedFloat.le; rcases h : b.compare a with _ | _ | _ | _ <;> simp_all
    have e2 : a.beq b = true ↔ ¬ lex (key a) (key b) ∧ ¬ lex (key b) (key a) := by
      unfold UnpackedFloat.beq; rcases h : a.compare b with _ | _ | _ | _ <;> simp_all
    refine ⟨?_, ?_, ?_⟩
    · cases h : b.le a <;> simp_all
    · simpa using e
    · simpa using e2
  · simp [UnpackedFloat.le, UnpackedFloat.beq, hn, hn', lex]; omega
  · simp [UnpackedFloat.le, UnpackedFloat.beq, hn, hn', lex]; omega
  · simp [UnpackedFloat.le, UnpackedFloat.beq, hn, hn', lex]

theorem lex_asymm {a b : Int × Int × Int} (h : lex a b) : ¬ lex b a := by unfold lex at *; omega
theorem not_lex_trans {a b c : Int × Int × Int} (h1 : ¬ lex a b) (h2 : ¬ lex b c) : ¬ lex a c := by
  unfold lex at *; omega

end FloatLt

namespace DType
open FloatLt Float.Model

theorem floatLt_iff (a b : Float) : floatLt a b = true ↔ lex (tkey a.toModel.unpack) (tkey b.toModel.unpack) := by
  rw [← (tkey_spec _ _).1]
  have : decide (b ≤ a) = b.toModel.unpack.le a.toModel.unpack := by
    cases h : b.toModel.unpack.le a.toModel.unpack
    · exact decide_eq_false fun k => Bool.false_ne_true (h.symm.trans k)
    · exact decide_eq_true h
  unfold floatLt; rw [this]; rfl

theorem floatLe_eq (a b : Float) : floatLe a b = !floatLt b a := by
  unfold floatLe floatLt; cases (b == b) <;> simp

theorem floatEq_iff (a b : Float) : floatEq a b = true ↔ ¬ lex (tkey a.toModel.unpack) (tkey b.toModel.unpack) ∧ ¬ lex (tkey b.toModel.unpack) (tkey a.toModel.unpack) :=
  (tkey_spec _ _).2.2

theorem floatLt_asymm {a b : Float} (h : floatLt a b = true) : floatLt b a = false := by
  rw [← Bool.not_eq_true, floatLt_iff]; exact lex_asymm ((floatLt_iff _ _).mp h)

theorem floatLt_trans_false {a b c : Float} (h1 : floatLt a b = false) (h2 : floatLt b c = false) : floatLt a c = false := by
  rw [← Bool.not_eq_true, floatLt_iff] at *; exact not_lex_trans h1 h2

theorem floatEq_eq (a b : Float) : floatEq a b = (!floatLt a b && !floatLt b a) := by
  rw [Bool.eq_iff_iff, floatEq_iff, ← floatLt_iff, ← floatLt_iff]; simp

theorem float_beq_self (a : Float) : (a == a) = !a.isNaN := by
  show a.toModel.unpack.beq a.toModel.unpack = !a.toModel.unpack.isNaN
  have := FloatKey.compare_eq_iff a.toModel.unpack a.toModel.unpack
  cases h : a.toModel.unpack <;> simp_all [UnpackedFloat.beq, UnpackedFloat.isNaN]

theorem floatLt_nan {a b : Float} (h : floatLt a b = true) : a.isNaN = false := by
  unfold floatLt at h; rw [float_beq_self] at h; simp at h; exact h.1

theorem floatLtMax_nan {a b : Float} (h : floatLtMax a b = true) : b.isNaN = false := by
  unfold floatLtMax at h; rw [float_beq_self] at h; simp at h; exact h.1

theorem not_le_nan {a b : Float} (h : a.isNaN = true ∨ b.isNaN = true) : decide (a ≤ b) = false := by
  have := cmp_none a.toModel.unpack b.toModel.unpack
  refine decide_eq_false fun k => ?_
  have k : a.toModel.unpack.le b.toModel.unpack = true := k
  unfold UnpackedFloat.le at k
  rw [this.mpr h] at k; cases k

theorem floatLtMax_eq (a b : Float) : floatLtMax a b = (!b.isNaN && (a.isNaN || floatLt a b)) := by
  unfold floatLtMax floatLt
  rw [float_beq_self, float_beq_self]
  cases ha : a.isNaN
  · simp
  · simp [not_le_nan (.inr ha)]

theorem floatLt_nan_right {a b : Float} (ha : a.isNaN = false) (hb : b.isNaN = true) : floatLt a b = true := by
  unfold floatLt; rw [float_beq_self, ha, not_le_nan (.inl hb)]; rfl

theorem floatLtMax_asymm {a b : Float} (h : floatLtMax a b = true) : floatLtMax b a = false := by
  rw [floatLtMax_eq] at *
  have := @floatLt_asymm a b
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp_all

theorem floatLtMax_trans_false {a b c : Float} (h1 : floatLtMax a b = false) (h2 : floatLtMax b c = false) :
    floatLtMax a c = false := by
  rw [floatLtMax_eq] at *
  have := @floatLt_trans_false a b c
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> cases hc : c.isNaN <;> simp_all

/-- Todo `NaN` é o mesmo `Float`. -/
theorem float_nan_eq {a b : Float} (ha : a.isNaN = true) (hb : b.isNaN = true) : a = b := by
  have hn : ∀ x : Float, x.isNaN = true → x.toModel.unpack = .notANumber := by
    intro x h
    have h : x.toModel.unpack.isNaN = true := h
    cases e : x.toModel.unpack <;> simp [e, UnpackedFloat.isNaN] at h ⊢
  have := (FloatKey.unpack_inj64 a b).mp ((hn a ha).trans (hn b hb).symm)
  rw [← Float.ofBits_toBits a, this, Float.ofBits_toBits]

/-- Passar pelos bits não muda um valor que não é `NaN`. -/
theorem toBits_ofBits {x : UInt64} (h : (Float.ofBits x).isNaN = false) : (Float.ofBits x).toBits = x := by
  classical
  have e := FloatKey.bits_ofBits64 x
  split at e
  · have : Float.ofBits x = Float.ofBits 0x7FF8000000000000 := by rw [← e, Float.ofBits_toBits]
    rw [this] at h
    exact absurd h (by decide +kernel)
  · exact e

theorem float32Lt_iff (a b : Float32) : float32Lt a b = true ↔ lex (tkey a.toModel.unpack) (tkey b.toModel.unpack) := by
  rw [← (tkey_spec _ _).1]
  have : decide (b ≤ a) = b.toModel.unpack.le a.toModel.unpack := by
    cases h : b.toModel.unpack.le a.toModel.unpack
    · exact decide_eq_false fun k => Bool.false_ne_true (h.symm.trans k)
    · exact decide_eq_true h
  unfold float32Lt; rw [this]; rfl

theorem float32Le_eq (a b : Float32) : float32Le a b = !float32Lt b a := by
  unfold float32Le float32Lt; cases (b == b) <;> simp

theorem float32Eq_iff (a b : Float32) : float32Eq a b = true ↔ ¬ lex (tkey a.toModel.unpack) (tkey b.toModel.unpack) ∧ ¬ lex (tkey b.toModel.unpack) (tkey a.toModel.unpack) :=
  (tkey_spec _ _).2.2

theorem float32Lt_asymm {a b : Float32} (h : float32Lt a b = true) : float32Lt b a = false := by
  rw [← Bool.not_eq_true, float32Lt_iff]; exact lex_asymm ((float32Lt_iff _ _).mp h)

theorem float32Lt_trans_false {a b c : Float32} (h1 : float32Lt a b = false) (h2 : float32Lt b c = false) : float32Lt a c = false := by
  rw [← Bool.not_eq_true, float32Lt_iff] at *; exact not_lex_trans h1 h2

theorem float32_beq_self (a : Float32) : (a == a) = !a.isNaN := by
  show a.toModel.unpack.beq a.toModel.unpack = !a.toModel.unpack.isNaN
  have := FloatKey.compare_eq_iff a.toModel.unpack a.toModel.unpack
  cases h : a.toModel.unpack <;> simp_all [UnpackedFloat.beq, UnpackedFloat.isNaN]

theorem float32Lt_nan {a b : Float32} (h : float32Lt a b = true) : a.isNaN = false := by
  unfold float32Lt at h; rw [float32_beq_self] at h; simp at h; exact h.1

theorem float32Lt_nan_right {a b : Float32} (ha : a.isNaN = false) (hb : b.isNaN = true) : float32Lt a b = true := by
  have hle : decide (b ≤ a) = false := by
    refine decide_eq_false fun k => ?_
    have k : b.toModel.unpack.le a.toModel.unpack = true := k
    unfold UnpackedFloat.le at k
    rw [(cmp_none b.toModel.unpack a.toModel.unpack).mpr (.inl hb)] at k; cases k
  unfold float32Lt; rw [float32_beq_self, ha, hle]; rfl

theorem float32Eq_eq (a b : Float32) : float32Eq a b = (!float32Lt a b && !float32Lt b a) := by
  rw [Bool.eq_iff_iff, float32Eq_iff, ← float32Lt_iff, ← float32Lt_iff]; simp

end DType
end Tabulean
