import Tabulean.Api.AggCore

/-! # Inteiros de 8 e 16 bits e sem sinal: o que a soma e as contas dão

A soma dos de 8 e 16 bits é em `int64` e, até 2⁴⁶ linhas, é a soma exata dos valores. `+`, `-` e `*` ficam no próprio tipo e dão a volta: o resultado é o
inteiro exato, reduzido ao intervalo do tipo. -/

namespace Tabulean

/-- A soma em `int64` de valores pequenos não dá a volta. -/
theorem sumI64_exact (vs : List (Option Int64)) (h : ∀ x, some x ∈ vs → x.toInt.natAbs ≤ 2 ^ 16) (hl : vs.length ≤ 2 ^ 46) :
    (sumI64 vs).toInt = ((nonNull (t := .int64) vs).map Int64.toInt).sum ∧ (sumI64 vs).toInt.natAbs ≤ vs.length * 2 ^ 16 := by
  induction vs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons o vs ih =>
    simp only [List.length_cons] at hl ⊢
    obtain ⟨e, b⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    cases o with
    | none => exact ⟨e, Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some x =>
      have hx := h x List.mem_cons_self
      have s : (sumI64 (some x :: vs)).toInt = x.toInt + (sumI64 vs).toInt := by
        show (x + sumI64 vs).toInt = _
        rw [Int64.toInt_add]
        have b' : (sumI64 vs).toInt.natAbs ≤ 2 ^ 46 * 2 ^ 16 := Nat.le_trans b (Nat.mul_le_mul_right _ (by omega))
        simp only [Nat.reducePow, Nat.reduceMul] at hx b'
        exact Int.bmod_eq_of_le (by omega) (by omega)
      refine ⟨?_, by rw [s]; omega⟩
      rw [s, e]; rfl

section
variable {σ : Schema}

/-- **`sum` de `int8` é exata**: a soma dos valores não nulos do grupo, em `int64`. -/
theorem sum_int8 (e : Expr σ .int8) (rows : List (Row σ × Nat)) (h : rows.length ≤ 2 ^ 46) :
    ∃ s : Int64, e.sum.eval rows = some s ∧ s.toInt = ((nonNull (rows.map fun r => e.eval r.1)).map fun x : Int8 => x.toInt).sum := by
  have k : ∀ x : Int8, x.toInt64.toInt = x.toInt ∧ (x.toInt).natAbs ≤ 2 ^ 16 := fun x => by
    have := And.intro x.le_toInt x.toInt_lt
    exact ⟨Int8.toInt_toInt64 x, by omega⟩
  let g : Option Int8 → Option Int64 := fun o => o.map fun x => x.toInt64
  have q : ((rows.map fun r => (e.eval r.1, r.2)).map fun r => g r.1) = (rows.map fun r => e.eval r.1).map g := by
    rw [List.map_map, List.map_map]; rfl
  refine ⟨sumI64 ((rows.map fun r => e.eval r.1).map g), ?_, ?_⟩
  · show some (sumI64 _) = _
    rw [← q]; rfl
  · rw [(sumI64_exact _ (fun x hx => ?_) (by simpa using h)).1]
    · generalize (rows.map fun r => e.eval r.1) = l
      induction l with
      | nil => rfl
      | cons a l ih => cases a with
        | none => exact ih
        | some x => show x.toInt64.toInt + _ = x.toInt + _; rw [(k x).1]; exact congrArg _ ih
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 hx
      cases a with
      | none => cases ha
      | some y => cases ha; rw [(k y).1]; exact (k y).2

/-- **`sum` de `int16` é exata**: a soma dos valores não nulos do grupo, em `int64`. -/
theorem sum_int16 (e : Expr σ .int16) (rows : List (Row σ × Nat)) (h : rows.length ≤ 2 ^ 46) :
    ∃ s : Int64, e.sum.eval rows = some s ∧ s.toInt = ((nonNull (rows.map fun r => e.eval r.1)).map fun x : Int16 => x.toInt).sum := by
  have k : ∀ x : Int16, x.toInt64.toInt = x.toInt ∧ (x.toInt).natAbs ≤ 2 ^ 16 := fun x => by
    have := And.intro x.le_toInt x.toInt_lt
    exact ⟨Int16.toInt_toInt64 x, by omega⟩
  let g : Option Int16 → Option Int64 := fun o => o.map fun x => x.toInt64
  have q : ((rows.map fun r => (e.eval r.1, r.2)).map fun r => g r.1) = (rows.map fun r => e.eval r.1).map g := by
    rw [List.map_map, List.map_map]; rfl
  refine ⟨sumI64 ((rows.map fun r => e.eval r.1).map g), ?_, ?_⟩
  · show some (sumI64 _) = _
    rw [← q]; rfl
  · rw [(sumI64_exact _ (fun x hx => ?_) (by simpa using h)).1]
    · generalize (rows.map fun r => e.eval r.1) = l
      induction l with
      | nil => rfl
      | cons a l ih => cases a with
        | none => exact ih
        | some x => show x.toInt64.toInt + _ = x.toInt + _; rw [(k x).1]; exact congrArg _ ih
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 hx
      cases a with
      | none => cases ha
      | some y => cases ha; rw [(k y).1]; exact (k y).2

/-- **`sum` de `uint8` é exata**: a soma dos valores não nulos do grupo, em `int64`. -/
theorem sum_uint8 (e : Expr σ .uint8) (rows : List (Row σ × Nat)) (h : rows.length ≤ 2 ^ 46) :
    ∃ s : Int64, e.sum.eval rows = some s ∧ s.toInt = ((nonNull (rows.map fun r => e.eval r.1)).map fun x : UInt8 => (x.toNat : Int)).sum := by
  have k : ∀ x : UInt8, x.toUInt64.toInt64.toInt = (x.toNat : Int) ∧ ((x.toNat : Int)).natAbs ≤ 2 ^ 16 := fun x => by
    have := x.toNat_lt
    exact ⟨toInt_ofU8 x, by omega⟩
  let g : Option UInt8 → Option Int64 := fun o => o.map fun x => x.toUInt64.toInt64
  have q : ((rows.map fun r => (e.eval r.1, r.2)).map fun r => g r.1) = (rows.map fun r => e.eval r.1).map g := by
    rw [List.map_map, List.map_map]; rfl
  refine ⟨sumI64 ((rows.map fun r => e.eval r.1).map g), ?_, ?_⟩
  · show some (sumI64 _) = _
    rw [← q]; rfl
  · rw [(sumI64_exact _ (fun x hx => ?_) (by simpa using h)).1]
    · generalize (rows.map fun r => e.eval r.1) = l
      induction l with
      | nil => rfl
      | cons a l ih => cases a with
        | none => exact ih
        | some x => show x.toUInt64.toInt64.toInt + _ = (x.toNat : Int) + _; rw [(k x).1]; exact congrArg _ ih
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 hx
      cases a with
      | none => cases ha
      | some y => cases ha; rw [(k y).1]; exact (k y).2

/-- **`sum` de `uint16` é exata**: a soma dos valores não nulos do grupo, em `int64`. -/
theorem sum_uint16 (e : Expr σ .uint16) (rows : List (Row σ × Nat)) (h : rows.length ≤ 2 ^ 46) :
    ∃ s : Int64, e.sum.eval rows = some s ∧ s.toInt = ((nonNull (rows.map fun r => e.eval r.1)).map fun x : UInt16 => (x.toNat : Int)).sum := by
  have k : ∀ x : UInt16, x.toUInt64.toInt64.toInt = (x.toNat : Int) ∧ ((x.toNat : Int)).natAbs ≤ 2 ^ 16 := fun x => by
    have := x.toNat_lt
    exact ⟨toInt_ofU16 x, by omega⟩
  let g : Option UInt16 → Option Int64 := fun o => o.map fun x => x.toUInt64.toInt64
  have q : ((rows.map fun r => (e.eval r.1, r.2)).map fun r => g r.1) = (rows.map fun r => e.eval r.1).map g := by
    rw [List.map_map, List.map_map]; rfl
  refine ⟨sumI64 ((rows.map fun r => e.eval r.1).map g), ?_, ?_⟩
  · show some (sumI64 _) = _
    rw [← q]; rfl
  · rw [(sumI64_exact _ (fun x hx => ?_) (by simpa using h)).1]
    · generalize (rows.map fun r => e.eval r.1) = l
      induction l with
      | nil => rfl
      | cons a l ih => cases a with
        | none => exact ih
        | some x => show x.toUInt64.toInt64.toInt + _ = (x.toNat : Int) + _; rw [(k x).1]; exact congrArg _ ih
    · obtain ⟨a, _, ha⟩ := List.mem_map.1 hx
      cases a with
      | none => cases ha
      | some y => cases ha; rw [(k y).1]; exact (k y).2

end

/-! ## Estouro: as contas dão a volta -/

namespace Expr
variable {σ : Schema}

theorem add_int8 (a b : Expr σ .int8) (r : Row σ) (x y : Int8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : Int8) ∧ (x + y : Int8).toInt = (x.toInt + y.toInt).bmod (2 ^ 8) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int8.toInt_add x y⟩

theorem sub_int8 (a b : Expr σ .int8) (r : Row σ) (x y : Int8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : Int8) ∧ (x - y : Int8).toInt = (x.toInt - y.toInt).bmod (2 ^ 8) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int8.toInt_sub x y⟩

theorem mul_int8 (a b : Expr σ .int8) (r : Row σ) (x y : Int8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : Int8) ∧ (x * y : Int8).toInt = (x.toInt * y.toInt).bmod (2 ^ 8) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int8.toInt_mul x y⟩

theorem add_int16 (a b : Expr σ .int16) (r : Row σ) (x y : Int16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : Int16) ∧ (x + y : Int16).toInt = (x.toInt + y.toInt).bmod (2 ^ 16) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int16.toInt_add x y⟩

theorem sub_int16 (a b : Expr σ .int16) (r : Row σ) (x y : Int16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : Int16) ∧ (x - y : Int16).toInt = (x.toInt - y.toInt).bmod (2 ^ 16) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int16.toInt_sub x y⟩

theorem mul_int16 (a b : Expr σ .int16) (r : Row σ) (x y : Int16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : Int16) ∧ (x * y : Int16).toInt = (x.toInt * y.toInt).bmod (2 ^ 16) :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, Int16.toInt_mul x y⟩

theorem add_uint8 (a b : Expr σ .uint8) (r : Row σ) (x y : UInt8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : UInt8) ∧ (x + y : UInt8).toNat = (x.toNat + y.toNat) % 2 ^ 8 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt8.toNat_add x y⟩

theorem sub_uint8 (a b : Expr σ .uint8) (r : Row σ) (x y : UInt8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : UInt8) ∧ (x - y : UInt8).toNat = (2 ^ 8 - y.toNat + x.toNat) % 2 ^ 8 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt8.toNat_sub x y⟩

theorem mul_uint8 (a b : Expr σ .uint8) (r : Row σ) (x y : UInt8) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : UInt8) ∧ (x * y : UInt8).toNat = (x.toNat * y.toNat) % 2 ^ 8 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt8.toNat_mul x y⟩

theorem add_uint16 (a b : Expr σ .uint16) (r : Row σ) (x y : UInt16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : UInt16) ∧ (x + y : UInt16).toNat = (x.toNat + y.toNat) % 2 ^ 16 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt16.toNat_add x y⟩

theorem sub_uint16 (a b : Expr σ .uint16) (r : Row σ) (x y : UInt16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : UInt16) ∧ (x - y : UInt16).toNat = (2 ^ 16 - y.toNat + x.toNat) % 2 ^ 16 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt16.toNat_sub x y⟩

theorem mul_uint16 (a b : Expr σ .uint16) (r : Row σ) (x y : UInt16) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : UInt16) ∧ (x * y : UInt16).toNat = (x.toNat * y.toNat) % 2 ^ 16 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt16.toNat_mul x y⟩

theorem add_uint32 (a b : Expr σ .uint32) (r : Row σ) (x y : UInt32) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : UInt32) ∧ (x + y : UInt32).toNat = (x.toNat + y.toNat) % 2 ^ 32 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt32.toNat_add x y⟩

theorem sub_uint32 (a b : Expr σ .uint32) (r : Row σ) (x y : UInt32) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : UInt32) ∧ (x - y : UInt32).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt32.toNat_sub x y⟩

theorem mul_uint32 (a b : Expr σ .uint32) (r : Row σ) (x y : UInt32) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : UInt32) ∧ (x * y : UInt32).toNat = (x.toNat * y.toNat) % 2 ^ 32 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt32.toNat_mul x y⟩

theorem add_uint64 (a b : Expr σ .uint64) (r : Row σ) (x y : UInt64) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a + b).eval r = some (x + y : UInt64) ∧ (x + y : UInt64).toNat = (x.toNat + y.toNat) % 2 ^ 64 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt64.toNat_add x y⟩

theorem sub_uint64 (a b : Expr σ .uint64) (r : Row σ) (x y : UInt64) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a - b).eval r = some (x - y : UInt64) ∧ (x - y : UInt64).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt64.toNat_sub x y⟩

theorem mul_uint64 (a b : Expr σ .uint64) (r : Row σ) (x y : UInt64) (ha : a.eval r = some x) (hb : b.eval r = some y) :
    (a * b).eval r = some (x * y : UInt64) ∧ (x * y : UInt64).toNat = (x.toNat * y.toNat) % 2 ^ 64 :=
  ⟨by show lift2 _ (a.eval r) (b.eval r) = _; rw [ha, hb]; rfl, UInt64.toNat_mul x y⟩

/-! `uint32` e `uint64` somam no próprio tipo: a soma exata, reduzida a `[0, 2³²)` ou `[0, 2⁶⁴)`. -/

theorem _root_.Tabulean.toNat_sumU32 (vs : List (Option UInt32)) :
    (sumU32 vs).toNat = ((nonNull (t := .uint32) vs).map UInt32.toNat).sum % 2 ^ 32 := by
  induction vs with
  | nil => rfl
  | cons o vs ih =>
    cases o with
    | none => exact ih
    | some x =>
      show (x + sumU32 vs).toNat = (x.toNat + ((nonNull (t := .uint32) vs).map UInt32.toNat).sum) % 2 ^ 32
      rw [UInt32.toNat_add, ih]; omega

/-- **`sum` de `uint32`**: a soma dos valores não nulos do grupo, módulo 2^32. -/
theorem sum_uint32 (e : Expr σ .uint32) (rows : List (Row σ × Nat)) :
    ∃ s : UInt32, e.sum.eval rows = some s ∧ s.toNat = ((nonNull (rows.map fun r => e.eval r.1)).map UInt32.toNat).sum % 2 ^ 32 := by
  refine ⟨sumU32 (rows.map fun r => e.eval r.1), ?_, toNat_sumU32 _⟩
  show some (sumU32 ((rows.map fun r => (e.eval r.1, r.2)).map (·.1))) = _
  rw [List.map_map]; rfl

theorem _root_.Tabulean.toNat_sumU64 (vs : List (Option UInt64)) :
    (sumU64 vs).toNat = ((nonNull (t := .uint64) vs).map UInt64.toNat).sum % 2 ^ 64 := by
  induction vs with
  | nil => rfl
  | cons o vs ih =>
    cases o with
    | none => exact ih
    | some x =>
      show (x + sumU64 vs).toNat = (x.toNat + ((nonNull (t := .uint64) vs).map UInt64.toNat).sum) % 2 ^ 64
      rw [UInt64.toNat_add, ih]; omega

/-- **`sum` de `uint64`**: a soma dos valores não nulos do grupo, módulo 2^64. -/
theorem sum_uint64 (e : Expr σ .uint64) (rows : List (Row σ × Nat)) :
    ∃ s : UInt64, e.sum.eval rows = some s ∧ s.toNat = ((nonNull (rows.map fun r => e.eval r.1)).map UInt64.toNat).sum % 2 ^ 64 := by
  refine ⟨sumU64 (rows.map fun r => e.eval r.1), ?_, toNat_sumU64 _⟩
  show some (sumU64 ((rows.map fun r => (e.eval r.1, r.2)).map (·.1))) = _
  rw [List.map_map]; rfl


/-! De `uint64` para os tipos com sinal: o valor, onde ele cabe, e nulo no resto. -/

theorem cast_uint64_int8 (x : UInt64) :
    (CastT.cast (t := .uint64) (u := .int8) x).map Int8.toInt = if x.toNat < 2 ^ 7 then some (x.toNat : Int) else none := by
  have hx := x.toNat_lt
  have e : x.toInt64.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]; show (if 2 * x.toNat < 2 ^ 64 then _ else _) = _
    split <;> split <;> first | rfl | omega
  show (if x.toInt64 < 0 || 127 < x.toInt64 then none else some x.toInt64.toInt8).map Int8.toInt = _
  have z : (0 : Int64).toInt = 0 := by decide
  have m : (127 : Int64).toInt = 127 := by decide
  simp only [Int64.lt_iff_toInt_lt, z, m, Bool.or_eq_true, decide_eq_true_eq, e]
  by_cases h : x.toNat < 2 ^ 7
  · rw [if_neg (by split <;> omega), if_pos h]
    simp only [Option.map_some, Int64.toInt_toInt8, e]; rw [if_pos (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [if_pos (by split <;> omega), if_neg h]; rfl

theorem cast_uint64_int16 (x : UInt64) :
    (CastT.cast (t := .uint64) (u := .int16) x).map Int16.toInt = if x.toNat < 2 ^ 15 then some (x.toNat : Int) else none := by
  have hx := x.toNat_lt
  have e : x.toInt64.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]; show (if 2 * x.toNat < 2 ^ 64 then _ else _) = _
    split <;> split <;> first | rfl | omega
  show (if x.toInt64 < 0 || 32767 < x.toInt64 then none else some x.toInt64.toInt16).map Int16.toInt = _
  have z : (0 : Int64).toInt = 0 := by decide
  have m : (32767 : Int64).toInt = 32767 := by decide
  simp only [Int64.lt_iff_toInt_lt, z, m, Bool.or_eq_true, decide_eq_true_eq, e]
  by_cases h : x.toNat < 2 ^ 15
  · rw [if_neg (by split <;> omega), if_pos h]
    simp only [Option.map_some, Int64.toInt_toInt16, e]; rw [if_pos (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [if_pos (by split <;> omega), if_neg h]; rfl

theorem cast_uint64_int32 (x : UInt64) :
    (CastT.cast (t := .uint64) (u := .int32) x).map Int32.toInt = if x.toNat < 2 ^ 31 then some (x.toNat : Int) else none := by
  have hx := x.toNat_lt
  have e : x.toInt64.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]; show (if 2 * x.toNat < 2 ^ 64 then _ else _) = _
    split <;> split <;> first | rfl | omega
  show (if x.toInt64 < 0 || 2147483647 < x.toInt64 then none else some x.toInt64.toInt32).map Int32.toInt = _
  have z : (0 : Int64).toInt = 0 := by decide
  have m : (2147483647 : Int64).toInt = 2147483647 := by decide
  simp only [Int64.lt_iff_toInt_lt, z, m, Bool.or_eq_true, decide_eq_true_eq, e]
  by_cases h : x.toNat < 2 ^ 31
  · rw [if_neg (by split <;> omega), if_pos h]
    simp only [Option.map_some, Int64.toInt_toInt32, e]; rw [if_pos (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [if_pos (by split <;> omega), if_neg h]; rfl

theorem cast_uint64_int64 (x : UInt64) :
    (CastT.cast (t := .uint64) (u := .int64) x).map Int64.toInt = if x.toNat < 2 ^ 63 then some (x.toNat : Int) else none := by
  have hx := x.toNat_lt
  have e : x.toInt64.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]; show (if 2 * x.toNat < 2 ^ 64 then _ else _) = _
    split <;> split <;> first | rfl | omega
  show (if x.toInt64 < 0 || 9223372036854775807 < x.toInt64 then none else some x.toInt64).map Int64.toInt = _
  have z : (0 : Int64).toInt = 0 := by decide
  have m : (9223372036854775807 : Int64).toInt = 9223372036854775807 := by decide
  simp only [Int64.lt_iff_toInt_lt, z, m, Bool.or_eq_true, decide_eq_true_eq, e]
  by_cases h : x.toNat < 2 ^ 63
  · rw [if_neg (by split <;> omega), if_pos h]
    simp only [Option.map_some, e]; rw [if_pos h]
  · rw [if_pos (by split <;> omega), if_neg h]; rfl

end Expr
end Tabulean
