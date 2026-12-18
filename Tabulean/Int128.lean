/-! # Inteiros de 128 bits

O Lean não tem um inteiro de 128 bits; `I128` são duas palavras de 64 bits, `hi · 2⁶⁴ + lo` (as colunas os guardam em `Buf128`). O valor é `I128.toInt`, e a ordem e a igualdade são as dos inteiros (`I128.blt_iff`, `I128.toInt_inj`). -/

namespace Tabulean

/-- Inteiro com sinal de 128 bits: `hi · 2⁶⁴ + lo`. -/
structure I128 where
  lo : UInt64
  hi : Int64
  deriving DecidableEq, Inhabited, Repr

namespace I128

/-- O número que o par representa. -/
def toInt (x : I128) : Int := x.hi.toInt * 18446744073709551616 + x.lo.toNat

/-- `n` módulo `2¹²⁸`; exato quando `-2¹²⁷ ≤ n < 2¹²⁷` (`toInt_ofInt`). -/
def ofInt (n : Int) : I128 := ⟨UInt64.ofInt n, Int64.ofInt (n / 18446744073709551616)⟩

@[inline] def ofInt64 (x : Int64) : I128 := ⟨x.toUInt64, if x < 0 then -1 else 0⟩

theorem lo_lt (x : I128) : (x.lo.toNat : Int) < 18446744073709551616 := by
  have := x.lo.toNat_lt_size; simp [UInt64.size] at this; omega

theorem hi_bounds (x : I128) : -9223372036854775808 ≤ x.hi.toInt ∧ x.hi.toInt < 9223372036854775808 := by
  have a := Int64.le_toInt x.hi; have b := Int64.toInt_lt x.hi
  simp at a b; omega

theorem bounds (x : I128) : -170141183460469231731687303715884105728 ≤ x.toInt ∧ x.toInt < 170141183460469231731687303715884105728 := by
  have := x.lo_lt; have := x.hi_bounds; unfold toInt; omega

theorem toNat_ofInt64 (n : Int) : ((UInt64.ofInt n).toNat : Int) = n % 18446744073709551616 := by
  unfold UInt64.ofInt; rw [UInt64.toNat_ofNat']; simp; omega

/-- **`ofInt` é exato** no intervalo de 128 bits. -/
theorem toInt_ofInt {n : Int} (h1 : -170141183460469231731687303715884105728 ≤ n) (h2 : n < 170141183460469231731687303715884105728) :
    (ofInt n).toInt = n := by
  unfold ofInt toInt
  simp only
  rw [Int64.toInt_ofInt_of_le (by simp; omega) (by simp; omega), toNat_ofInt64]
  omega

theorem toInt_inj {a b : I128} (h : a.toInt = b.toInt) : a = b := by
  have := a.lo_lt; have := b.lo_lt; have := a.hi_bounds; have := b.hi_bounds
  unfold toInt at h
  have e1 : a.hi.toInt = b.hi.toInt := by omega
  have e2 : a.lo.toNat = b.lo.toNat := by omega
  cases a; cases b
  simp only at e1 e2
  rw [Int64.toInt_inj.mp e1, UInt64.toNat_inj.mp e2]

theorem toInt_eq_iff {a b : I128} : a = b ↔ a.toInt = b.toInt := ⟨fun h => h ▸ rfl, toInt_inj⟩

@[simp] theorem ofInt_toInt (x : I128) : ofInt x.toInt = x := toInt_inj (toInt_ofInt x.bounds.1 x.bounds.2)

theorem toInt_ofInt64 (x : Int64) : (ofInt64 x).toInt = x.toInt := by
  have c : x.toInt = if 2 * x.toBitVec.toNat < 2 ^ 64 then (x.toBitVec.toNat : Int) else x.toBitVec.toNat - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond _
  have e : x.toUInt64.toNat = x.toBitVec.toNat := (Int64.toNat_toBitVec x).symm
  have lt := x.toBitVec.isLt
  have hlt : x < 0 ↔ x.toInt < 0 := Int64.lt_iff_toInt_lt
  unfold ofInt64 toInt
  split <;> rename_i hx <;> simp only [e] <;> simp at c ⊢ <;> split at c <;> simp_all <;> omega

/-- `a < b`, por palavras. -/
@[inline] def blt (a b : I128) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)

theorem blt_iff {a b : I128} : blt a b = true ↔ a.toInt < b.toInt := by
  have := a.lo_lt; have := b.lo_lt; have := a.hi_bounds; have := b.hi_bounds
  unfold blt toInt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt,
    ← Int64.toInt_inj]
  constructor
  · rintro (h | ⟨h1, h2⟩) <;> omega
  · intro h
    by_cases e : a.hi.toInt = b.hi.toInt
    · right; exact ⟨e, by omega⟩
    · left; omega

instance : LT I128 := ⟨fun a b => a.toInt < b.toInt⟩
instance : LE I128 := ⟨fun a b => a.toInt ≤ b.toInt⟩
instance (a b : I128) : Decidable (a < b) := decidable_of_iff _ blt_iff
instance (a b : I128) : Decidable (a ≤ b) := decidable_of_iff (blt b a = false) (by
  show _ ↔ a.toInt ≤ b.toInt
  rw [← Bool.not_eq_true, blt_iff]; omega)
instance : Hashable I128 := ⟨fun x => mixHash (hash x.lo) (hash x.hi)⟩
instance : BEq I128 := ⟨fun a b => a.lo == b.lo && a.hi == b.hi⟩
instance : LawfulBEq I128 where
  rfl {a} := by show (a.lo == a.lo && a.hi == a.hi) = true; simp
  eq_of_beq {a b} h := by
    have h : (a.lo == b.lo && a.hi == b.hi) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases a; cases b; simp_all

/-! ### Um texto que identifica o valor

Oito caracteres de 16 bits cada (`0x10000 + k`, fora dos substitutos do UTF-16). Serve onde uma chave tem de ser um `UInt64` ou um
`String` (`Prim.enc`): valores diferentes dão textos diferentes (`encode_inj`). -/

theorem chunk_valid (k : Nat) : (0x10000 + k % 65536).isValidChar := Or.inr ⟨by omega, by omega⟩

/-- `k mod 2¹⁶` como um caractere. -/
@[inline] def chunk (k : Nat) : Char := Char.ofNatAux (0x10000 + k % 65536) (chunk_valid k)

theorem chunk_toNat (k : Nat) : (chunk k).toNat = 0x10000 + k % 65536 := by
  simp [chunk, Char.ofNatAux, Char.toNat, UInt32.toNat_ofNatLT]; omega

theorem chunk_inj {a b : Nat} (h : chunk a = chunk b) : a % 65536 = b % 65536 := by
  have := congrArg Char.toNat h; rw [chunk_toNat, chunk_toNat] at this; omega

/-- Os 16 bits `k` de cada palavra, do menos para o mais significativo. -/
@[inline] def chunks (w : Nat) : List Char := [chunk w, chunk (w / 65536), chunk (w / 65536 / 65536), chunk (w / 65536 / 65536 / 65536)]

def encode (x : I128) : String := String.ofList (chunks x.lo.toNat ++ chunks x.hi.toUInt64.toNat)

theorem chunks_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) (h : chunks a = chunks b) : a = b := by
  simp only [chunks, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have := chunk_inj h0; have := chunk_inj h1; have := chunk_inj h2; have := chunk_inj h3
  omega

theorem encode_inj {a b : I128} (h : a.encode = b.encode) : a = b := by
  have h := String.ofList_injective h
  have e := List.append_inj h (by simp [chunks])
  have l := chunks_inj a.lo.toNat_lt_size b.lo.toNat_lt_size e.1
  have u := chunks_inj a.hi.toUInt64.toNat_lt_size b.hi.toUInt64.toNat_lt_size e.2
  have u' : a.hi = b.hi := by simpa using congrArg UInt64.toInt64 (UInt64.toNat_inj.mp u)
  have l' : a.lo = b.lo := UInt64.toNat_inj.mp l
  cases a; cases b
  simp only at l' u'
  rw [l', u']

theorem encode_eq_iff {a b : I128} : a.encode = b.encode ↔ a = b := ⟨encode_inj, fun h => h ▸ rfl⟩

end I128

end Tabulean
