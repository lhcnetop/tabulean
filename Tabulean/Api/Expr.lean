import Tabulean.Api.Core
import Tabulean.Proof.Float32Key
import Tabulean.Proof.Float64Key
import Tabulean.Compute.TextEq
import Tabulean.Compute.IntFloat
import Tabulean.Compute.Blocks
import Tabulean.Compute.IsIn
import Tabulean.Compute.Round
import Tabulean.Compute.TwoCols
import Tabulean.Compute.FloorDiv
import Tabulean.Compute.DivConst
import Tabulean.Compute.TextEqCols
import Tabulean.Compute.Horizontal

/-! # Expressões tipadas (modelo polars)

`Expr σ t` é uma expressão sobre linhas de schema `σ` que produz valores de tipo `t`
(possivelmente nulos). É uma **árvore** com **denotação** `Expr.eval : Expr σ t → Row σ → Option t.Val`.

Semântica de nulos (a do polars):
* aritmética, comparação e funções elemento a elemento propagam nulo;
* `&&&`/`|||` usam lógica de Kleene (`null &&& false = false`, `null ||| true = true`);
* `filter` mantém só as linhas em que o predicado é `some true` (nulo conta como falso);
* `when c then a otherwise b` escolhe `b` quando `c` é nulo.

Avaliação por coluna: `Expr.evalCol e df : Column t n` calcula um nó de cada vez, da folha para a
raiz, com um laço especializado por operação (`Compute/VecOps.lean`). `map` e `zip` aceitam qualquer
função Lean e por isso aplicam a função valor a valor; `mapK`, `zipK` e `cmp` levam a versão por
coluna. `Expr.evalFn e df : Fin n → Option t.Val` lê uma linha das colunas, sem montar a linha.
`Expr.evalColT e df T` faz o mesmo em blocos de linhas, com `T` tarefas (`Compute/Blocks.lean`); é o
que `select`, `withColumns` e `filterE` usam. Especificações: `get_evalCol : (e.evalCol df).get i = e.evalM (df.row i)` e
`evalFn_eq : e.evalFn df i = e.eval (df.row i)`; `get_evalColT` diz que os valores são os de `evalCol`. -/

namespace Tabulean

/-! ## Classes por tipo (sem `match` exaustivo sobre `DType`) -/

/-- Tipos numéricos. -/
class NumT (t : DType) where
  add : t.Val → t.Val → t.Val
  sub : t.Val → t.Val → t.Val
  mul : t.Val → t.Val → t.Val
  neg : t.Val → t.Val
  zero : t.Val
  ofNat : Nat → t.Val
  toFloat : t.Val → Float
  /-- As mesmas operações por coluna; sem elas, valem valor a valor. -/
  addK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (add x y)) := .slow _
  subK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (sub x y)) := .slow _
  mulK : Kern2 (t := t) (u := t) (v := t) (fun x y => some (mul x y)) := .slow _
  divK : Kern2 (t := t) (u := t) (v := .float64) (fun x y => some (toFloat x / toFloat y)) := .slow _
  negK : Kern1 (t := t) (u := t) (fun x => some (neg x)) := .slow _

instance : NumT .int32 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int32.ofNat n
  toFloat x := Float.ofInt x.toInt
  addK := (Kern2.total (t := .int32) (u := .int32) (v := .int32) (· + ·)).tagged .add32
  subK := (Kern2.total (t := .int32) (u := .int32) (v := .int32) (· - ·)).tagged .sub32
  mulK := (Kern2.total (t := .int32) (u := .int32) (v := .int32) (· * ·)).tagged .mul32
  divK := (Kern2.total (t := .int32) (u := .int32) (v := .float64) (fun x y => f64OfI64 x.toInt64 / f64OfI64 y.toInt64)).congr
    (fun x y => by rw [f64OfI32_eq, f64OfI32_eq])
  negK := .total (t := .int32) (u := .int32) (fun x => -x)

theorem f64OfI8_eq (x : Int8) : f64OfI64 x.toInt64 = Float.ofInt x.toInt := by rw [f64OfI64_eq, Int8.toInt_toInt64]
theorem f64OfI16_eq (x : Int16) : f64OfI64 x.toInt64 = Float.ofInt x.toInt := by rw [f64OfI64_eq, Int16.toInt_toInt64]

theorem toNat_ofIntU8 (n : Int) : ((UInt8.ofInt n).toNat : Int) = n % 2 ^ 8 := by
  unfold UInt8.ofInt; rw [UInt8.toNat_ofNat']; omega
theorem toNat_ofIntU16 (n : Int) : ((UInt16.ofInt n).toNat : Int) = n % 2 ^ 16 := by
  unfold UInt16.ofInt; rw [UInt16.toNat_ofNat']; omega
theorem toNat_ofIntU32 (n : Int) : ((UInt32.ofInt n).toNat : Int) = n % 2 ^ 32 := by
  unfold UInt32.ofInt; rw [UInt32.toNat_ofNat']; omega
theorem toNat_ofIntU64 (n : Int) : ((UInt64.ofInt n).toNat : Int) = n % 2 ^ 64 := by
  unfold UInt64.ofInt; rw [UInt64.toNat_ofNat']; omega

/-- Um `UInt64` que cabe em `Int64` é o mesmo número lá. -/
theorem toInt_toInt64_of_lt (x : UInt64) (h : x.toNat < 2 ^ 63) : x.toInt64.toInt = x.toNat := by
  show x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * x.toNat < 2 ^ 64; omega)]; rfl

theorem toInt_ofU8 (x : UInt8) : x.toUInt64.toInt64.toInt = x.toNat := by
  have := x.toNat_lt; rw [toInt_toInt64_of_lt _ (by rw [UInt8.toNat_toUInt64]; omega), UInt8.toNat_toUInt64]
theorem toInt_ofU16 (x : UInt16) : x.toUInt64.toInt64.toInt = x.toNat := by
  have := x.toNat_lt; rw [toInt_toInt64_of_lt _ (by rw [UInt16.toNat_toUInt64]; omega), UInt16.toNat_toUInt64]
theorem toInt_ofU32 (x : UInt32) : x.toUInt64.toInt64.toInt = x.toNat := by
  have := x.toNat_lt; rw [toInt_toInt64_of_lt _ (by rw [UInt32.toNat_toUInt64]; omega), UInt32.toNat_toUInt64]
theorem f64OfU8_eq (x : UInt8) : f64OfI64 x.toUInt64.toInt64 = Float.ofInt x.toNat := by rw [f64OfI64_eq, toInt_ofU8]
theorem f64OfU16_eq (x : UInt16) : f64OfI64 x.toUInt64.toInt64 = Float.ofInt x.toNat := by rw [f64OfI64_eq, toInt_ofU16]
theorem f64OfU32_eq (x : UInt32) : f64OfI64 x.toUInt64.toInt64 = Float.ofInt x.toNat := by rw [f64OfI64_eq, toInt_ofU32]
instance : NumT .int8 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int8.ofNat n
  toFloat x := Float.ofInt x.toInt
  addK := .total (t := .int8) (u := .int8) (v := .int8) (· + ·)
  subK := .total (t := .int8) (u := .int8) (v := .int8) (· - ·)
  mulK := .total (t := .int8) (u := .int8) (v := .int8) (· * ·)
  divK := (Kern2.total (t := .int8) (u := .int8) (v := .float64) (fun x y => f64OfI64 x.toInt64 / f64OfI64 y.toInt64)).congr
    (fun x y => by rw [f64OfI8_eq, f64OfI8_eq])
  negK := .total (t := .int8) (u := .int8) (fun x => -x)

instance : NumT .int16 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int16.ofNat n
  toFloat x := Float.ofInt x.toInt
  addK := .total (t := .int16) (u := .int16) (v := .int16) (· + ·)
  subK := .total (t := .int16) (u := .int16) (v := .int16) (· - ·)
  mulK := .total (t := .int16) (u := .int16) (v := .int16) (· * ·)
  divK := (Kern2.total (t := .int16) (u := .int16) (v := .float64) (fun x y => f64OfI64 x.toInt64 / f64OfI64 y.toInt64)).congr
    (fun x y => by rw [f64OfI16_eq, f64OfI16_eq])
  negK := .total (t := .int16) (u := .int16) (fun x => -x)

instance : NumT .uint8 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt8.ofNat n
  toFloat x := Float.ofInt x.toNat
  addK := .total (t := .uint8) (u := .uint8) (v := .uint8) (· + ·)
  subK := .total (t := .uint8) (u := .uint8) (v := .uint8) (· - ·)
  mulK := .total (t := .uint8) (u := .uint8) (v := .uint8) (· * ·)
  divK := (Kern2.total (t := .uint8) (u := .uint8) (v := .float64) (fun x y => f64OfI64 x.toUInt64.toInt64 / f64OfI64 y.toUInt64.toInt64)).congr
    (fun x y => by rw [f64OfU8_eq, f64OfU8_eq])
  negK := .total (t := .uint8) (u := .uint8) (fun x => -x)

instance : NumT .uint16 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt16.ofNat n
  toFloat x := Float.ofInt x.toNat
  addK := .total (t := .uint16) (u := .uint16) (v := .uint16) (· + ·)
  subK := .total (t := .uint16) (u := .uint16) (v := .uint16) (· - ·)
  mulK := .total (t := .uint16) (u := .uint16) (v := .uint16) (· * ·)
  divK := (Kern2.total (t := .uint16) (u := .uint16) (v := .float64) (fun x y => f64OfI64 x.toUInt64.toInt64 / f64OfI64 y.toUInt64.toInt64)).congr
    (fun x y => by rw [f64OfU16_eq, f64OfU16_eq])
  negK := .total (t := .uint16) (u := .uint16) (fun x => -x)

instance : NumT .uint32 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt32.ofNat n
  toFloat x := Float.ofInt x.toNat
  addK := .total (t := .uint32) (u := .uint32) (v := .uint32) (· + ·)
  subK := .total (t := .uint32) (u := .uint32) (v := .uint32) (· - ·)
  mulK := .total (t := .uint32) (u := .uint32) (v := .uint32) (· * ·)
  divK := (Kern2.total (t := .uint32) (u := .uint32) (v := .float64) (fun x y => f64OfI64 x.toUInt64.toInt64 / f64OfI64 y.toUInt64.toInt64)).congr
    (fun x y => by rw [f64OfU32_eq, f64OfU32_eq])
  negK := .total (t := .uint32) (u := .uint32) (fun x => -x)

instance : NumT .uint64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := UInt64.ofNat n
  toFloat x := Float.ofInt x.toNat
  addK := .total (t := .uint64) (u := .uint64) (v := .uint64) (· + ·)
  subK := .total (t := .uint64) (u := .uint64) (v := .uint64) (· - ·)
  mulK := .total (t := .uint64) (u := .uint64) (v := .uint64) (· * ·)
  divK := (Kern2.total (t := .uint64) (u := .uint64) (v := .float64) (fun x y => f64OfU64 x / f64OfU64 y)).congr
    (fun x y => by rw [f64OfU64_eq, f64OfU64_eq])
  negK := .total (t := .uint64) (u := .uint64) (fun x => -x)

instance : NumT .int64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Int64.ofNat n
  toFloat x := Float.ofInt x.toInt
  addK := (Kern2.total (t := .int64) (u := .int64) (v := .int64) (· + ·)).tagged .add64
  subK := (Kern2.total (t := .int64) (u := .int64) (v := .int64) (· - ·)).tagged .sub64
  mulK := (Kern2.total (t := .int64) (u := .int64) (v := .int64) (· * ·)).tagged .mul64
  divK := (Kern2.total (t := .int64) (u := .int64) (v := .float64) (fun x y => f64OfI64 x / f64OfI64 y)).congr
    (fun x y => by rw [f64OfI64_eq, f64OfI64_eq])
  negK := .total (t := .int64) (u := .int64) (fun x => -x)

instance : NumT .float64 where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg x := -x
  zero := 0
  ofNat n := Float.ofNat n
  toFloat x := x
  addK := .total (t := .float64) (u := .float64) (v := .float64) (· + ·)
  subK := .total (t := .float64) (u := .float64) (v := .float64) (· - ·)
  mulK := .total (t := .float64) (u := .float64) (v := .float64) (· * ·)
  divK := .total (t := .float64) (u := .float64) (v := .float64) (fun x y => x / y)
  negK := .total (t := .float64) (u := .float64) (fun x => -x)

/-- Troca, na condição e no resultado, a conta do tipo pela de `Int`. -/
theorem guard_eq {α : Type} [BEq α] [OfNat α 0] (y : α) (toInt : α → Int) (h0 : (y == 0) = true ↔ toInt y = 0) {a b : α}
    (h : toInt y ≠ 0 → a = b) : (if y == 0 then none else some a) = if toInt y = 0 then none else some b := by
  by_cases e : toInt y = 0
  · rw [if_pos (h0.mpr e), if_pos e]
  · rw [if_neg (fun h => e (h0.mp h)), if_neg e, h e]

/-- Tipos inteiros: as duas divisões inteiras e os dois restos. Divisor zero ↦ nulo. `div` e `mod` truncam na direção do zero, como `/` e `%`
de `Int64`; `floorDiv` e `floorMod` arredondam para baixo, como no Python e no polars. `ofInt` dá a volta no que não cabe no tipo: só
`minValue` por `-1` nas divisões. -/
class IntT (t : DType) where
  div : t.Val → t.Val → Option t.Val
  mod : t.Val → t.Val → Option t.Val
  /-- As mesmas operações por coluna; sem elas, valem valor a valor. -/
  divK : Kern2 (t := t) (u := t) (v := t) div := .slow _
  modK : Kern2 (t := t) (u := t) (v := t) mod := .slow _
  floorDiv : t.Val → t.Val → Option t.Val
  floorMod : t.Val → t.Val → Option t.Val
  floorDivK : Kern2 (t := t) (u := t) (v := t) floorDiv := .slow _
  floorModK : Kern2 (t := t) (u := t) (v := t) floorMod := .slow _
  toInt : t.Val → Int
  ofInt : Int → t.Val
  div_eq : ∀ x y, div x y = if toInt y = 0 then none else some (ofInt ((toInt x).tdiv (toInt y)))
  mod_eq : ∀ x y, mod x y = if toInt y = 0 then none else some (ofInt ((toInt x).tmod (toInt y)))
  floorDiv_eq : ∀ x y, floorDiv x y = if toInt y = 0 then none else some (ofInt ((toInt x).fdiv (toInt y)))
  floorMod_eq : ∀ x y, floorMod x y = if toInt y = 0 then none else some (ofInt ((toInt x).fmod (toInt y)))

instance : IntT .int32 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := tdivK32
  modK := tmodK32
  floorDiv x y := if y == 0 then none else some (floorDivI32 x y)
  floorMod x y := if y == 0 then none else some (floorModI32 x y)
  toInt := Int32.toInt
  ofInt := Int32.ofInt
  floorDivK := floorDivK32
  floorModK := floorModK32
  div_eq x y := guard_eq y Int32.toInt (by simp [← Int32.toInt_inj]) fun _ => by
    rw [Int32.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int32.ofInt_toInt, Int32.ofInt_toInt]
  mod_eq x y := guard_eq y Int32.toInt (by simp [← Int32.toInt_inj]) fun _ => by rw [← Int32.toInt_mod, Int32.ofInt_toInt]
  floorDiv_eq x y := guard_eq y Int32.toInt (by simp [← Int32.toInt_inj]) (floorDivI32_eq x y)
  floorMod_eq x y := guard_eq y Int32.toInt (by simp [← Int32.toInt_inj]) fun _ => floorModI32_eq x y

instance : IntT .int64 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := tdivK64
  modK := tmodK64
  floorDiv x y := if y == 0 then none else some (floorDivI64 x y)
  floorMod x y := if y == 0 then none else some (floorModI64 x y)
  toInt := Int64.toInt
  ofInt := Int64.ofInt
  floorDivK := floorDivK64
  floorModK := floorModK64
  div_eq x y := guard_eq y Int64.toInt (by simp [← Int64.toInt_inj]) fun _ => by
    rw [Int64.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int64.ofInt_toInt, Int64.ofInt_toInt]
  mod_eq x y := guard_eq y Int64.toInt (by simp [← Int64.toInt_inj]) fun _ => by rw [← Int64.toInt_mod, Int64.ofInt_toInt]
  floorDiv_eq x y := guard_eq y Int64.toInt (by simp [← Int64.toInt_inj]) (floorDivI64_eq x y)
  floorMod_eq x y := guard_eq y Int64.toInt (by simp [← Int64.toInt_inj]) fun _ => floorModI64_eq x y

theorem UInt8.ofInt_natCast_div (x y : UInt8) : UInt8.ofInt ((x.toNat / y.toNat : Nat) : Int) = x / y := by
  apply UInt8.toNat_inj.mp; have := x.toNat_lt; have := Nat.div_le_self x.toNat y.toNat
  have := toNat_ofIntU8 ((x.toNat / y.toNat : Nat) : Int)
  rw [UInt8.toNat_div]
  generalize x.toNat / y.toNat = q at *; omega
theorem UInt8.ofInt_natCast_mod (x y : UInt8) : UInt8.ofInt ((x.toNat % y.toNat : Nat) : Int) = x % y := by
  apply UInt8.toNat_inj.mp; have := x.toNat_lt; have := Nat.mod_le x.toNat y.toNat
  have := toNat_ofIntU8 ((x.toNat % y.toNat : Nat) : Int)
  rw [UInt8.toNat_mod]
  generalize x.toNat % y.toNat = q at *; omega

theorem UInt16.ofInt_natCast_div (x y : UInt16) : UInt16.ofInt ((x.toNat / y.toNat : Nat) : Int) = x / y := by
  apply UInt16.toNat_inj.mp; have := x.toNat_lt; have := Nat.div_le_self x.toNat y.toNat
  have := toNat_ofIntU16 ((x.toNat / y.toNat : Nat) : Int)
  rw [UInt16.toNat_div]
  generalize x.toNat / y.toNat = q at *; omega
theorem UInt32.ofInt_natCast_div (x y : UInt32) : UInt32.ofInt ((x.toNat / y.toNat : Nat) : Int) = x / y := by
  apply UInt32.toNat_inj.mp; have := x.toNat_lt; have := Nat.div_le_self x.toNat y.toNat
  have := toNat_ofIntU32 ((x.toNat / y.toNat : Nat) : Int)
  rw [UInt32.toNat_div]
  generalize x.toNat / y.toNat = q at *; omega
theorem UInt64.ofInt_natCast_div (x y : UInt64) : UInt64.ofInt ((x.toNat / y.toNat : Nat) : Int) = x / y := by
  apply UInt64.toNat_inj.mp; have := x.toNat_lt; have := Nat.div_le_self x.toNat y.toNat
  have := toNat_ofIntU64 ((x.toNat / y.toNat : Nat) : Int)
  rw [UInt64.toNat_div]
  generalize x.toNat / y.toNat = q at *; omega
theorem UInt16.ofInt_natCast_mod (x y : UInt16) : UInt16.ofInt ((x.toNat % y.toNat : Nat) : Int) = x % y := by
  apply UInt16.toNat_inj.mp; have := x.toNat_lt; have := Nat.mod_le x.toNat y.toNat
  have := toNat_ofIntU16 ((x.toNat % y.toNat : Nat) : Int)
  rw [UInt16.toNat_mod]
  generalize x.toNat % y.toNat = q at *; omega
theorem UInt32.ofInt_natCast_mod (x y : UInt32) : UInt32.ofInt ((x.toNat % y.toNat : Nat) : Int) = x % y := by
  apply UInt32.toNat_inj.mp; have := x.toNat_lt; have := Nat.mod_le x.toNat y.toNat
  have := toNat_ofIntU32 ((x.toNat % y.toNat : Nat) : Int)
  rw [UInt32.toNat_mod]
  generalize x.toNat % y.toNat = q at *; omega
theorem UInt64.ofInt_natCast_mod (x y : UInt64) : UInt64.ofInt ((x.toNat % y.toNat : Nat) : Int) = x % y := by
  apply UInt64.toNat_inj.mp; have := x.toNat_lt; have := Nat.mod_le x.toNat y.toNat
  have := toNat_ofIntU64 ((x.toNat % y.toNat : Nat) : Int)
  rw [UInt64.toNat_mod]
  generalize x.toNat % y.toNat = q at *; omega

instance : IntT .int8 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .int8) (u := .int8) (v := .int8) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .int8) (u := .int8) (v := .int8) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (floorDivI64 x.toInt64 y.toInt64).toInt8
  floorMod x y := if y == 0 then none else some (floorModI64 x.toInt64 y.toInt64).toInt8
  floorDivK := Kern2.guardR (t := .int8) (u := .int8) (v := .int8) (· == 0) fun x y => (floorDivI64 x.toInt64 y.toInt64).toInt8
  floorModK := Kern2.guardR (t := .int8) (u := .int8) (v := .int8) (· == 0) fun x y => (floorModI64 x.toInt64 y.toInt64).toInt8
  toInt := Int8.toInt
  ofInt := Int8.ofInt
  div_eq x y := guard_eq y Int8.toInt (by simp [← Int8.toInt_inj]) fun _ => by
    rw [Int8.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int8.ofInt_toInt, Int8.ofInt_toInt]
  mod_eq x y := guard_eq y Int8.toInt (by simp [← Int8.toInt_inj]) fun _ => by rw [← Int8.toInt_mod, Int8.ofInt_toInt]
  floorDiv_eq x y := guard_eq y Int8.toInt (by simp [← Int8.toInt_inj]) fun h => by
    rw [floorDivI64_eq _ _ (by rw [Int8.toInt_toInt64]; exact h), Int64.toInt8_ofInt, Int8.toInt_toInt64, Int8.toInt_toInt64]
  floorMod_eq x y := guard_eq y Int8.toInt (by simp [← Int8.toInt_inj]) fun _ => by
    rw [floorModI64_eq, Int64.toInt8_ofInt, Int8.toInt_toInt64, Int8.toInt_toInt64]

instance : IntT .int16 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .int16) (u := .int16) (v := .int16) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .int16) (u := .int16) (v := .int16) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (floorDivI64 x.toInt64 y.toInt64).toInt16
  floorMod x y := if y == 0 then none else some (floorModI64 x.toInt64 y.toInt64).toInt16
  floorDivK := Kern2.guardR (t := .int16) (u := .int16) (v := .int16) (· == 0) fun x y => (floorDivI64 x.toInt64 y.toInt64).toInt16
  floorModK := Kern2.guardR (t := .int16) (u := .int16) (v := .int16) (· == 0) fun x y => (floorModI64 x.toInt64 y.toInt64).toInt16
  toInt := Int16.toInt
  ofInt := Int16.ofInt
  div_eq x y := guard_eq y Int16.toInt (by simp [← Int16.toInt_inj]) fun _ => by
    rw [Int16.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int16.ofInt_toInt, Int16.ofInt_toInt]
  mod_eq x y := guard_eq y Int16.toInt (by simp [← Int16.toInt_inj]) fun _ => by rw [← Int16.toInt_mod, Int16.ofInt_toInt]
  floorDiv_eq x y := guard_eq y Int16.toInt (by simp [← Int16.toInt_inj]) fun h => by
    rw [floorDivI64_eq _ _ (by rw [Int16.toInt_toInt64]; exact h), Int64.toInt16_ofInt, Int16.toInt_toInt64, Int16.toInt_toInt64]
  floorMod_eq x y := guard_eq y Int16.toInt (by simp [← Int16.toInt_inj]) fun _ => by
    rw [floorModI64_eq, Int64.toInt16_ofInt, Int16.toInt_toInt64, Int16.toInt_toInt64]

/-- Sem sinal, as duas divisões são a mesma, e os dois restos também. -/
instance : IntT .uint8 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .uint8) (u := .uint8) (v := .uint8) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .uint8) (u := .uint8) (v := .uint8) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  floorDivK := Kern2.guardR (t := .uint8) (u := .uint8) (v := .uint8) (· == 0) (· / ·)
  floorModK := Kern2.guardR (t := .uint8) (u := .uint8) (v := .uint8) (· == 0) (· % ·)
  toInt x := x.toNat
  ofInt := UInt8.ofInt
  div_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt8.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tdiv]; exact (UInt8.ofInt_natCast_div x y).symm
  mod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt8.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tmod]; exact (UInt8.ofInt_natCast_mod x y).symm
  floorDiv_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt8.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fdiv]; exact (UInt8.ofInt_natCast_div x y).symm
  floorMod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt8.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fmod]; exact (UInt8.ofInt_natCast_mod x y).symm

/-- Sem sinal, as duas divisões são a mesma, e os dois restos também. -/
instance : IntT .uint16 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .uint16) (u := .uint16) (v := .uint16) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .uint16) (u := .uint16) (v := .uint16) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  floorDivK := Kern2.guardR (t := .uint16) (u := .uint16) (v := .uint16) (· == 0) (· / ·)
  floorModK := Kern2.guardR (t := .uint16) (u := .uint16) (v := .uint16) (· == 0) (· % ·)
  toInt x := x.toNat
  ofInt := UInt16.ofInt
  div_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt16.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tdiv]; exact (UInt16.ofInt_natCast_div x y).symm
  mod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt16.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tmod]; exact (UInt16.ofInt_natCast_mod x y).symm
  floorDiv_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt16.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fdiv]; exact (UInt16.ofInt_natCast_div x y).symm
  floorMod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt16.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fmod]; exact (UInt16.ofInt_natCast_mod x y).symm
instance : IntT .uint32 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .uint32) (u := .uint32) (v := .uint32) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .uint32) (u := .uint32) (v := .uint32) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  floorDivK := Kern2.guardR (t := .uint32) (u := .uint32) (v := .uint32) (· == 0) (· / ·)
  floorModK := Kern2.guardR (t := .uint32) (u := .uint32) (v := .uint32) (· == 0) (· % ·)
  toInt x := x.toNat
  ofInt := UInt32.ofInt
  div_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt32.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tdiv]; exact (UInt32.ofInt_natCast_div x y).symm
  mod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt32.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tmod]; exact (UInt32.ofInt_natCast_mod x y).symm
  floorDiv_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt32.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fdiv]; exact (UInt32.ofInt_natCast_div x y).symm
  floorMod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt32.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fmod]; exact (UInt32.ofInt_natCast_mod x y).symm
instance : IntT .uint64 where
  div x y := if y == 0 then none else some (x / y)
  mod x y := if y == 0 then none else some (x % y)
  divK := Kern2.guardR (t := .uint64) (u := .uint64) (v := .uint64) (· == 0) (· / ·)
  modK := Kern2.guardR (t := .uint64) (u := .uint64) (v := .uint64) (· == 0) (· % ·)
  floorDiv x y := if y == 0 then none else some (x / y)
  floorMod x y := if y == 0 then none else some (x % y)
  floorDivK := Kern2.guardR (t := .uint64) (u := .uint64) (v := .uint64) (· == 0) (· / ·)
  floorModK := Kern2.guardR (t := .uint64) (u := .uint64) (v := .uint64) (· == 0) (· % ·)
  toInt x := x.toNat
  ofInt := UInt64.ofInt
  div_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt64.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tdiv]; exact (UInt64.ofInt_natCast_div x y).symm
  mod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt64.toNat_inj]) fun _ => by
    rw [← Int.ofNat_tmod]; exact (UInt64.ofInt_natCast_mod x y).symm
  floorDiv_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt64.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fdiv]; exact (UInt64.ofInt_natCast_div x y).symm
  floorMod_eq x y := guard_eq y (fun x => (x.toNat : Int)) (by simp [← UInt64.toNat_inj]) fun _ => by
    rw [← Int.ofNat_fmod]; exact (UInt64.ofInt_natCast_mod x y).symm

/-- `a < b` na ordem do tipo. Em floats é a do polars: `NaN` é igual a si mesmo e maior que todos os
outros valores; `-0.0` e `0.0` são iguais. Em textos, a dos códigos Unicode, que é a dos bytes. -/
def DType.ordLt : (t : DType) → t.Val → t.Val → Bool
  | .bool, a, b => !a && b
  | .int32, a, b => decide (a < b)
  | .int8, a, b => decide (a < b)
  | .int16, a, b => decide (a < b)
  | .uint8, a, b => decide (a < b)
  | .uint16, a, b => decide (a < b)
  | .uint32, a, b => decide (a < b)
  | .uint64, a, b => decide (a < b)
  | .int64, a, b => decide (a < b)
  | .float64, a, b => DType.floatLt a b
  | .float32, a, b => DType.float32Lt a b
  | .utf8, a, b => decide ((a : String) < b)
  | .timestamp, a, b => decide (a < b)
  | .date, a, b => decide (a < b)
  | .timestampMs, a, b => decide (a < b)
  | .timestampNs, a, b => decide (a < b)
  | .time, a, b => decide (a < b)
  | .decimal _ _ _, a, b => decide (a < b)
  | .decimal128 _ _ _, a, b => decide (a < b)

/-- É `NaN`? (só floats) -/
def DType.ordNaN : (t : DType) → t.Val → Bool
  | .float64, x => Float.isNaN x
  | .float32, x => Float32.isNaN x
  | _, _ => false

namespace DType

/-- `ordLt` entre dois valores vistos como estão no buffer. -/
def _root_.Tabulean.Prim.lt : (p : Prim) → p.layout.Raw → p.layout.Raw → Bool
  | .bool, a, b => !a && b
  | .int32, a, b => decide (a.toInt32 < b.toInt32)
  | .int8, a, b => decide (a.toInt8 < b.toInt8)
  | .int16, a, b => decide (a.toInt16 < b.toInt16)
  | .uint8, a, b => decide ((a : UInt8) < b)
  | .uint16, a, b => decide ((a : UInt16) < b)
  | .uint32, a, b => decide ((a : UInt32) < b)
  | .uint64, a, b => decide ((a : UInt64) < b)
  | .int64, a, b => decide (a.toInt64 < b.toInt64)
  | .float64, a, b => DType.floatLt (Float.ofBits a) (Float.ofBits b)
  | .float32, a, b => DType.float32Lt (Float32.ofBits a) (Float32.ofBits b)
  | .utf8, a, b => decide ((a : String) < b)
  | .int128, a, b => decide ((a : I128) < b)

theorem ordLt_ofRaw (t : DType) (x y : t.layout.Raw) : t.ordLt (t.ofRaw x) (t.ofRaw y) = t.prim.lt x y := by cases t <;> rfl

theorem ordLt_eq_prim (t : DType) (a b : t.Val) : t.ordLt a b = t.prim.lt (t.toRaw a) (t.toRaw b) := by
  rw [← t.ordLt_ofRaw, t.ofRaw_toRaw', t.ofRaw_toRaw']

theorem _root_.Tabulean.Prim.lt_asymm : (p : Prim) → {a b : p.layout.Raw} → p.lt a b = true → p.lt b a = false
  | .bool, a, b, h => by revert a b; decide
  | .int32, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at *; omega
  | .int8, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, Int8.lt_iff_toInt_lt] at *; omega
  | .int16, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, Int16.lt_iff_toInt_lt] at *; omega
  | .uint8, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt] at *; omega
  | .uint16, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, UInt16.lt_iff_toNat_lt] at *; omega
  | .uint32, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt] at *; omega
  | .uint64, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at *; omega
  | .int64, _, _, h => by simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt] at *; omega
  | .float64, _, _, h => floatLt_asymm h
  | .float32, _, _, h => float32Lt_asymm h
  | .utf8, _, _, h => by
    simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not] at *; exact Std.not_lt.mpr (Std.le_of_lt h)
  | .int128, a, b, h => by
    simp only [Prim.lt, decide_eq_true_eq, decide_eq_false_iff_not] at *
    exact fun h' => Int.lt_irrefl _ (Int.lt_trans (show a.toInt < b.toInt from h) h')

theorem _root_.Tabulean.Prim.lt_trans_false : (p : Prim) → {a b c : p.layout.Raw} → p.lt a b = false → p.lt b c = false → p.lt a c = false
  | .bool, a, b, c, h1, h2 => by revert a b c; decide
  | .int32, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at *; omega
  | .int8, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, Int8.lt_iff_toInt_lt] at *; omega
  | .int16, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, Int16.lt_iff_toInt_lt] at *; omega
  | .uint8, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt] at *; omega
  | .uint16, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, UInt16.lt_iff_toNat_lt] at *; omega
  | .uint32, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt] at *; omega
  | .uint64, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at *; omega
  | .int64, _, _, _, h1, h2 => by simp only [Prim.lt, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt] at *; omega
  | .float64, _, _, _, h1, h2 => floatLt_trans_false h1 h2
  | .float32, _, _, _, h1, h2 => float32Lt_trans_false h1 h2
  | .utf8, _, _, _, h1, h2 => by
    simp only [Prim.lt, decide_eq_false_iff_not] at *
    exact Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp h2) (Std.not_lt.mp h1))
  | .int128, a, b, c, h1, h2 => by
    simp only [Prim.lt, decide_eq_false_iff_not] at *
    have h1' : ¬ a.toInt < b.toInt := h1
    have h2' : ¬ b.toInt < c.toInt := h2
    show ¬ a.toInt < c.toInt
    omega

theorem _root_.Tabulean.Prim.beq_eq_lt : (p : Prim) → (a b : p.layout.Raw) → p.beq a b = (!p.lt a b && !p.lt b a)
  | .bool, a, b => by revert a b; decide
  | .int32, a, b => by
    rw [show Prim.beq .int32 a b = decide (a.toInt32 = b.toInt32) from (beq_map UInt32.toInt32 Int32.toUInt32 (fun _ => rfl) a b).symm, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int32.lt_iff_toInt_lt, ← Int32.toInt_inj]
    omega
  | .int8, a, b => by
    rw [show Prim.beq .int8 a b = decide (a.toInt8 = b.toInt8) from (beq_map UInt8.toInt8 Int8.toUInt8 (fun _ => rfl) a b).symm, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int8.lt_iff_toInt_lt, ← Int8.toInt_inj]
    omega
  | .int16, a, b => by
    rw [show Prim.beq .int16 a b = decide (a.toInt16 = b.toInt16) from (beq_map UInt16.toInt16 Int16.toUInt16 (fun _ => rfl) a b).symm, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int16.lt_iff_toInt_lt, ← Int16.toInt_inj]
    omega
  | .uint8, a, b => by
    rw [show Prim.beq .uint8 a b = decide ((a : UInt8) = b) from rfl, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]
    omega
  | .uint16, a, b => by
    rw [show Prim.beq .uint16 a b = decide ((a : UInt16) = b) from rfl, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt16.lt_iff_toNat_lt, ← UInt16.toNat_inj]
    omega
  | .uint32, a, b => by
    rw [show Prim.beq .uint32 a b = decide ((a : UInt32) = b) from rfl, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
    omega
  | .uint64, a, b => by
    rw [show Prim.beq .uint64 a b = decide ((a : UInt64) = b) from rfl, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
    omega
  | .int64, a, b => by
    rw [show Prim.beq .int64 a b = decide (a.toInt64 = b.toInt64) from (beq_map UInt64.toInt64 Int64.toUInt64 (fun _ => rfl) a b).symm, Bool.eq_iff_iff]
    simp only [Prim.lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj]
    omega
  | .float64, _, _ => floatEq_eq _ _
  | .float32, _, _ => float32Eq_eq _ _
  | .utf8, a, b => by
    show ((a : String) == b) = _
    rw [Bool.eq_iff_iff]
    simp only [Prim.lt, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro rfl; exact ⟨Std.lt_irrefl, Std.lt_irrefl⟩
    · intro h; exact Std.le_antisymm (Std.not_lt.mp h.2) (Std.not_lt.mp h.1)
  | .int128, a, b => by
    show ((a : I128) == b) = _
    rw [Bool.eq_iff_iff]
    simp only [Prim.lt, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, I128.toInt_eq_iff]
    show _ ↔ ¬ a.toInt < b.toInt ∧ ¬ b.toInt < a.toInt
    omega

theorem ordLt_asymm (t : DType) {a b : t.Val} (h : t.ordLt a b = true) : t.ordLt b a = false := by
  rw [ordLt_eq_prim] at *; exact t.prim.lt_asymm h

/-- Transitividade de `≤`, na forma `¬ a < b → ¬ b < c → ¬ a < c`. -/
theorem ordLt_trans_false (t : DType) {a b c : t.Val} (h1 : t.ordLt a b = false) (h2 : t.ordLt b c = false) : t.ordLt a c = false := by
  rw [ordLt_eq_prim] at *; exact t.prim.lt_trans_false h1 h2

theorem beq_eq_ordLt (t : DType) (a b : t.Val) : (a == b) = (!t.ordLt a b && !t.ordLt b a) := by
  rw [t.beq_eq_prim, ordLt_eq_prim, ordLt_eq_prim, t.prim.beq_eq_lt]

end DType

/-- Tipos ordenados: `<` e `≤` em execução. Há **uma só ordem por tipo**, a de `DType.ordLt`, que é total a
menos da igualdade da API. Vale em `<`, `<=`, `>`, `>=`, `isBetween` e `sort`. `min` e `max` só dão
`NaN` quando não há outro valor (`isNaN`). -/
class OrdT (t : DType) where
  lt : t.Val → t.Val → Bool
  le : t.Val → t.Val → Bool
  isNaN : t.Val → Bool := fun _ => false
  lt_eq : ∀ a b, lt a b = t.ordLt a b := by intros; rfl
  le_eq : ∀ a b, le a b = !t.ordLt b a
  isNaN_eq : ∀ a, isNaN a = t.ordNaN a := by intros; rfl

theorem OrdT.asymm {t : DType} [OrdT t] {a b : t.Val} (h : lt a b = true) : lt b a = false := by
  rw [lt_eq] at *; exact t.ordLt_asymm h

theorem OrdT.trans_false {t : DType} [OrdT t] {a b c : t.Val} (h1 : lt a b = false) (h2 : lt b c = false) :
    lt a c = false := by
  rw [lt_eq] at *; exact t.ordLt_trans_false h1 h2

instance : OrdT .bool where
  lt a b := !a && b
  le a b := !a || b
  le_eq := by decide

instance : OrdT .int32 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int32.not_lt]

instance : OrdT .int8 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int8.not_lt]

instance : OrdT .int16 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int16.not_lt]

instance : OrdT .uint8 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, UInt8.not_lt]

instance : OrdT .uint16 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, UInt16.not_lt]

instance : OrdT .uint32 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, UInt32.not_lt]

instance : OrdT .uint64 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, UInt64.not_lt]

instance : OrdT .int64 where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by simp only [DType.ordLt]; rw [← decide_not, decide_eq_decide, Int64.not_lt]

instance : OrdT .float64 where
  lt := DType.floatLt
  le := DType.floatLe
  isNaN x := Float.isNaN x
  le_eq := DType.floatLe_eq

instance : OrdT .float32 where
  lt := DType.float32Lt
  le := DType.float32Le
  isNaN x := Float32.isNaN x
  le_eq := DType.float32Le_eq

instance : OrdT .utf8 where
  lt a b := decide ((a : String) < b)
  le a b := !(decide ((b : String) < a))
  le_eq _ _ := rfl

instance : OrdT .timestamp where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.micros b.micros

instance : OrdT .date where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int32) a.days b.days

instance : OrdT .timestampMs where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.ticks b.ticks

instance : OrdT .timestampNs where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.ticks b.ticks

instance : OrdT .time where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.nanos b.nanos

instance {p s ok} : OrdT (.decimal p s ok) where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := OrdT.le_eq (t := .int64) a.units b.units

instance {p s ok} : OrdT (.decimal128 p s ok) where
  lt a b := a < b
  le a b := a ≤ b
  le_eq a b := by
    simp only [DType.ordLt]
    rw [← decide_not, decide_eq_decide]
    show a.units.toInt ≤ b.units.toInt ↔ ¬ b.units.toInt < a.units.toInt
    omega

/-- `2^63` e `-2^63`. São constantes com nome porque um literal dentro do laço é recalculado a cada linha. -/
@[noinline] def two63 : Float := 9.2233720368547758e18
@[noinline] def negTwo63 : Float := -9.2233720368547758e18

/-- Conversão de tipo (não estrita, como `cast(strict=False)` do polars: falha ↦ nulo). -/
class CastT (t u : DType) where
  cast : t.Val → Option u.Val
  /-- A mesma conversão por coluna. -/
  castK : Kern1 cast := .slow cast

instance (priority := low) CastT.refl {t : DType} : CastT t t := ⟨some, ⟨fun _ c => c, fun _ c i => by cases c.get i <;> rfl, none⟩⟩
instance : CastT .int32 .int64 where
  cast x := some (x.toInt64)
  castK := .total (t := .int32) (u := .int64) (fun x => x.toInt64)
instance : CastT .int64 .int32 where
  cast x := if x.toInt < -2147483648 || x.toInt > 2147483647 then none else some x.toInt32
  castK := .partial (t := .int64) (u := .int32) (fun x => x.toInt < -2147483648 || x.toInt > 2147483647) (fun x => x.toInt32)
instance : CastT .int32 .float64 where
  cast x := some (Float.ofInt x.toInt)
  castK := (Kern1.total (t := .int32) (u := .float64) (fun x => f64OfI64 x.toInt64)).congr (fun x => by rw [f64OfI32_eq])
instance : CastT .int64 .float64 where
  cast x := some (Float.ofInt x.toInt)
  castK := (Kern1.total (t := .int64) (u := .float64) (fun x => f64OfI64 x)).congr (fun x => by rw [f64OfI64_eq])
instance : CastT .float64 .int64 where
  cast x := if x.isNaN || x.isInf || x ≥ 9.2233720368547758e18 || x < -9.2233720368547758e18 then none
    else some x.toInt64
  castK := .partial (t := .float64) (u := .int64)
    (fun x => x.isNaN || x.isInf || x ≥ two63 || x < negTwo63) (fun x => x.toInt64)
instance : CastT .bool .int64 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .int64) (fun b => if b then 1 else 0)
instance : CastT .bool .int32 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .int32) (fun b => if b then 1 else 0)
instance : CastT .int64 .bool where
  cast x := some (x != 0)
  castK := .total (t := .int64) (u := .bool) (fun x => x != 0)
instance : CastT .int32 .bool where
  cast x := some (x != 0)
  castK := .total (t := .int32) (u := .bool) (fun x => x != 0)

/-! Entre inteiros: `w` alarga para `Int64`, sem perda, e `g` estreita. O que não cabe dá nulo. -/

@[inline] def CastT.fits {t u : DType} (w : t.Val → Int64) (g : Int64 → u.Val) : CastT t u where
  cast x := some (g (w x))
  castK := .total (fun x => g (w x))
@[inline] def CastT.checks {t u : DType} (w : t.Val → Int64) (g : Int64 → u.Val) (lo hi : Int64) : CastT t u where
  cast x := if w x < lo || hi < w x then none else some (g (w x))
  castK := .partial (fun x => w x < lo || hi < w x) (fun x => g (w x))
/-- De `float64`: corta a fração, e o que fica tem de caber em `[lo, hi]`. -/
@[inline] def CastT.ofF64 {u : DType} (g : Int64 → u.Val) (lo hi : Float) : CastT .float64 u where
  cast (x : Float) := if lo < x && x < hi then some (g x.toInt64) else none
  castK := (Kern1.partial (t := .float64) (u := u) (fun x => !(lo < x && x < hi)) (fun x => g x.toInt64)).congr fun x => by
    cases (decide (lo < x) && decide (x < hi)) <;> rfl

instance : CastT .int8 .int16 := .fits (fun x : Int8 => x.toInt64) (fun x => x.toInt16)
instance : CastT .int8 .uint8 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .int8 .uint16 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance : CastT .int8 .int32 := .fits (fun x : Int8 => x.toInt64) (fun x => x.toInt32)
instance : CastT .int8 .int64 := .fits (fun x : Int8 => x.toInt64) id
instance : CastT .int16 .int8 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toInt8) (-128) 127
instance : CastT .int16 .uint8 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .int16 .uint16 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance : CastT .int16 .int32 := .fits (fun x : Int16 => x.toInt64) (fun x => x.toInt32)
instance : CastT .int16 .int64 := .fits (fun x : Int16 => x.toInt64) id
instance : CastT .uint8 .int8 := .checks (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance : CastT .uint8 .int16 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt16)
instance : CastT .uint8 .uint16 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt16)
instance : CastT .uint8 .int32 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toInt32)
instance : CastT .uint8 .int64 := .fits (fun x : UInt8 => x.toUInt64.toInt64) id
instance : CastT .uint16 .int8 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance : CastT .uint16 .int16 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt16) (-32768) 32767
instance : CastT .uint16 .uint8 := .checks (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .uint16 .int32 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toInt32)
instance : CastT .uint16 .int64 := .fits (fun x : UInt16 => x.toUInt64.toInt64) id
instance : CastT .int32 .int8 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toInt8) (-128) 127
instance : CastT .int32 .int16 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toInt16) (-32768) 32767
instance : CastT .int32 .uint8 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .int32 .uint16 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance : CastT .int64 .int8 := .checks id (fun x => x.toInt8) (-128) 127
instance : CastT .int64 .int16 := .checks id (fun x => x.toInt16) (-32768) 32767
instance : CastT .int64 .uint8 := .checks id (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .int64 .uint16 := .checks id (fun x => x.toUInt64.toUInt16) (0) 65535
/-! `uint64` passa por `Int64` como se tivesse sinal: de `2⁶³` em diante fica negativo, fora dos limites de todos os outros tipos. -/
instance : CastT .int8 .uint32 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance : CastT .int8 .uint64 := .checks (fun x : Int8 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance : CastT .int16 .uint32 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance : CastT .int16 .uint64 := .checks (fun x : Int16 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance : CastT .int32 .uint32 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance : CastT .int32 .uint64 := .checks (fun x : Int32 => x.toInt64) (fun x => x.toUInt64) (0) 9223372036854775807
instance : CastT .int64 .uint32 := .checks (fun x : Int64 => x) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance : CastT .int64 .uint64 := .checks (fun x : Int64 => x) (fun x => x.toUInt64) (0) 9223372036854775807
instance : CastT .uint8 .uint32 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt32)
instance : CastT .uint8 .uint64 := .fits (fun x : UInt8 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance : CastT .uint16 .uint32 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt32)
instance : CastT .uint16 .uint64 := .fits (fun x : UInt16 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance : CastT .uint32 .int8 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt8) (-128) 127
instance : CastT .uint32 .int16 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt16) (-32768) 32767
instance : CastT .uint32 .int32 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toInt32) (-2147483648) 2147483647
instance : CastT .uint32 .int64 := .fits (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x)
instance : CastT .uint32 .uint8 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .uint32 .uint16 := .checks (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance : CastT .uint32 .uint64 := .fits (fun x : UInt32 => x.toUInt64.toInt64) (fun x => x.toUInt64)
instance : CastT .uint64 .int8 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt8) (0) 127
instance : CastT .uint64 .int16 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt16) (0) 32767
instance : CastT .uint64 .int32 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toInt32) (0) 2147483647
instance : CastT .uint64 .int64 := .checks (fun x : UInt64 => x.toInt64) (fun x => x) (0) 9223372036854775807
instance : CastT .uint64 .uint8 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt8) (0) 255
instance : CastT .uint64 .uint16 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt16) (0) 65535
instance : CastT .uint64 .uint32 := .checks (fun x : UInt64 => x.toInt64) (fun x => x.toUInt64.toUInt32) (0) 4294967295
instance : CastT .int8 .float64 where
  cast x := some (Float.ofInt x.toInt)
  castK := (Kern1.total (t := .int8) (u := .float64) (fun x => f64OfI64 x.toInt64)).congr (fun x => by rw [f64OfI8_eq])
instance : CastT .float64 .int8 := .ofF64 (fun x => x.toInt8) (-129) 128
instance : CastT .int8 .bool where
  cast x := some (x != 0)
  castK := .total (t := .int8) (u := .bool) (fun x => x != 0)
instance : CastT .bool .int8 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .int8) (fun b => if b then 1 else 0)
instance : CastT .int16 .float64 where
  cast x := some (Float.ofInt x.toInt)
  castK := (Kern1.total (t := .int16) (u := .float64) (fun x => f64OfI64 x.toInt64)).congr (fun x => by rw [f64OfI16_eq])
instance : CastT .float64 .int16 := .ofF64 (fun x => x.toInt16) (-32769) 32768
instance : CastT .int16 .bool where
  cast x := some (x != 0)
  castK := .total (t := .int16) (u := .bool) (fun x => x != 0)
instance : CastT .bool .int16 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .int16) (fun b => if b then 1 else 0)
instance : CastT .uint8 .float64 where
  cast x := some (Float.ofInt x.toNat)
  castK := (Kern1.total (t := .uint8) (u := .float64) (fun x => f64OfI64 x.toUInt64.toInt64)).congr (fun x => by rw [f64OfU8_eq])
instance : CastT .float64 .uint8 := .ofF64 (fun x => x.toUInt64.toUInt8) (-1) 256
instance : CastT .uint8 .bool where
  cast x := some (x != 0)
  castK := .total (t := .uint8) (u := .bool) (fun x => x != 0)
instance : CastT .bool .uint8 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .uint8) (fun b => if b then 1 else 0)
instance : CastT .uint16 .float64 where
  cast x := some (Float.ofInt x.toNat)
  castK := (Kern1.total (t := .uint16) (u := .float64) (fun x => f64OfI64 x.toUInt64.toInt64)).congr (fun x => by rw [f64OfU16_eq])
instance : CastT .uint32 .float64 where
  cast x := some (Float.ofInt x.toNat)
  castK := (Kern1.total (t := .uint32) (u := .float64) (fun x => f64OfI64 x.toUInt64.toInt64)).congr (fun x => by rw [f64OfU32_eq])
instance : CastT .uint64 .float64 where
  cast x := some (Float.ofInt x.toNat)
  castK := (Kern1.total (t := .uint64) (u := .float64) (fun x => f64OfU64 x)).congr (fun x => by rw [f64OfU64_eq])
instance : CastT .float64 .uint16 := .ofF64 (fun x => x.toUInt64.toUInt16) (-1) 65536
instance : CastT .float64 .uint32 := .ofF64 (fun x => x.toUInt64.toUInt32) (-1) 4294967296
instance : CastT .uint16 .bool where
  cast x := some (x != 0)
  castK := .total (t := .uint16) (u := .bool) (fun x => x != 0)
instance : CastT .uint32 .bool where
  cast x := some (x != 0)
  castK := .total (t := .uint32) (u := .bool) (fun x => x != 0)
instance : CastT .float64 .uint64 where
  cast (x : Float) := if -1 < x && x < 18446744073709551616 then some x.toUInt64 else none
  castK := (Kern1.partial (t := .float64) (u := .uint64) (fun x => !(-1 < x && x < 18446744073709551616)) (fun x => x.toUInt64)).congr fun x => by
    cases (decide ((-1 : Float) < x) && decide (x < 18446744073709551616)) <;> rfl
instance : CastT .uint64 .bool where
  cast x := some (x != 0)
  castK := .total (t := .uint64) (u := .bool) (fun x => x != 0)
instance : CastT .bool .uint16 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .uint16) (fun b => if b then 1 else 0)
instance : CastT .bool .uint32 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .uint32) (fun b => if b then 1 else 0)
instance : CastT .bool .uint64 where
  cast b := some (if b then 1 else 0)
  castK := .total (t := .bool) (u := .uint64) (fun b => if b then 1 else 0)

/-- Tipo Lean ↦ `DType`, para `lit`. -/
class LitT (α : Type) (t : outParam DType) where
  toVal : α → t.Val

instance : LitT Bool .bool := ⟨id⟩
instance : LitT Int32 .int32 := ⟨id⟩
instance : LitT Int8 .int8 := ⟨id⟩
instance : LitT Int16 .int16 := ⟨id⟩
instance : LitT UInt8 .uint8 := ⟨id⟩
instance : LitT UInt16 .uint16 := ⟨id⟩
instance : LitT UInt32 .uint32 := ⟨id⟩
instance : LitT UInt64 .uint64 := ⟨id⟩
instance : LitT Int64 .int64 := ⟨id⟩
instance : LitT Float .float64 := ⟨id⟩
instance : LitT String .utf8 := ⟨id⟩
instance : LitT Float32 .float32 := ⟨id⟩
instance : LitT Timestamp .timestamp := ⟨id⟩
instance : LitT Date .date := ⟨id⟩
instance : LitT TimestampMs .timestampMs := ⟨id⟩
instance : LitT TimestampNs .timestampNs := ⟨id⟩
instance : LitT Time .time := ⟨id⟩
instance {p s ok} : LitT (Decimal p s ok) (.decimal p s ok) := ⟨id⟩
instance {p s ok} : LitT (Decimal128 p s ok) (.decimal128 p s ok) := ⟨id⟩

/-- Tipos com valor absoluto. -/
class AbsT (t : DType) where
  abs : t.Val → t.Val
  /-- A mesma função por coluna. -/
  absK : Kern1 (t := t) (u := t) (fun x => some (abs x)) := .total abs

instance : AbsT .int32 where
  abs (x : Int32) := if x < 0 then -x else x
  absK := .total (t := .int32) (u := .int32) (fun x => if x < 0 then -x else x)
instance : AbsT .int64 where
  abs (x : Int64) := if x < 0 then -x else x
  absK := .total (t := .int64) (u := .int64) (fun x => if x < 0 then -x else x)
instance : AbsT .float64 where
  abs (x : Float) := x.abs
  absK := .bits64 Float64Key.absB Float.abs Float64Key.ofBits_absB
instance : AbsT .int8 where
  abs (x : Int8) := if x < 0 then -x else x
  absK := .total (t := .int8) (u := .int8) (fun x => if x < 0 then -x else x)
instance : AbsT .int16 where
  abs (x : Int16) := if x < 0 then -x else x
  absK := .total (t := .int16) (u := .int16) (fun x => if x < 0 then -x else x)
instance : AbsT .uint8 where
  abs x := x
  absK := ⟨fun _ c => c, fun _ c i => by cases c.get i <;> rfl, none⟩
instance : AbsT .uint16 where
  abs x := x
  absK := ⟨fun _ c => c, fun _ c i => by cases c.get i <;> rfl, none⟩
instance : AbsT .uint32 where
  abs x := x
  absK := ⟨fun _ c => c, fun _ c i => by cases c.get i <;> rfl, none⟩
instance : AbsT .uint64 where
  abs x := x
  absK := ⟨fun _ c => c, fun _ c i => by cases c.get i <;> rfl, none⟩
/-- Para um tipo genérico, com as classes que `abs` pedia antes. -/
instance (priority := low) {t : DType} [NumT t] [OrdT t] : AbsT t where
  abs x := if OrdT.lt x NumT.zero then NumT.neg x else x

/-- `x` entre `lo` e `hi`, na ordem do tipo. -/
@[inline] def DType.clip (t : DType) (lo hi x : t.Val) : t.Val :=
  if t.ordLt x lo && !t.ordNaN lo then lo else if t.ordLt hi x && !t.ordNaN x then hi else x

/-- `clip` por coluna, com um laço por tipo numérico. -/
def clipK : (t : DType) → (lo hi : t.Val) → Kern1 (t := t) (u := t) (fun x => some (t.clip lo hi x))
  | .int32, lo, hi => (Kern1.total (t := .int32) (u := .int32) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .int8, lo, hi => (Kern1.total (t := .int8) (u := .int8) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .int16, lo, hi => (Kern1.total (t := .int16) (u := .int16) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .uint8, lo, hi => (Kern1.total (t := .uint8) (u := .uint8) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .uint16, lo, hi => (Kern1.total (t := .uint16) (u := .uint16) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .uint32, lo, hi => (Kern1.total (t := .uint32) (u := .uint32) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .uint64, lo, hi => (Kern1.total (t := .uint64) (u := .uint64) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .int64, lo, hi => (Kern1.total (t := .int64) (u := .int64) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .float64, lo, hi =>
    let l := lo.toBits; let h := hi.toBits
    let kl := Float64Key.loKey lo; let kh := Float64Key.okey 0xFFFFFFFFFFFFFFFF h
    .bits64 (Float64Key.clipB l h kl kh) (DType.clip .float64 lo hi) (Float64Key.ofBits_clipB lo hi)
  | .float32, lo, hi =>
    let l := lo.toBits; let h := hi.toBits
    let kl := Float32Key.loKey lo; let kh := Float32Key.okey 0xFFFFFFFF h
    .bits32 (Float32Key.clipB l h kl kh) (DType.clip .float32 lo hi) (Float32Key.ofBits_clipB lo hi)
  | .timestamp, lo, hi => (Kern1.total (t := .timestamp) (u := .timestamp) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .date, lo, hi => (Kern1.total (t := .date) (u := .date) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .timestampMs, lo, hi => (Kern1.total (t := .timestampMs) (u := .timestampMs) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .timestampNs, lo, hi => (Kern1.total (t := .timestampNs) (u := .timestampNs) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .time, lo, hi => (Kern1.total (t := .time) (u := .time) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .decimal p s ok, lo, hi => (Kern1.total (t := .decimal p s ok) (u := .decimal p s ok) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .decimal128 p s ok, lo, hi => (Kern1.total (t := .decimal128 p s ok) (u := .decimal128 p s ok) fun x => if x < lo then lo else if hi < x then hi else x).congr fun x => by
      simp [DType.clip, DType.ordLt, DType.ordNaN]
  | .bool, lo, hi => .total (DType.clip .bool lo hi)
  | .utf8, lo, hi => .total (DType.clip .utf8 lo hi)

/-! ## A árvore -/

/-- As comparações que o otimizador sabe ler. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- O resultado da comparação, na ordem do tipo (`DType.ordLt`). -/
def CmpOp.run (op : CmpOp) (t : DType) (a b : t.Val) : Bool :=
  match op with
  | .eq => a == b
  | .ne => !(a == b)
  | .lt => t.ordLt a b
  | .le => !t.ordLt b a
  | .gt => t.ordLt b a
  | .ge => !t.ordLt a b

/-- `<` por coluna, com um laço por tipo. -/
def DType.ltK : (t : DType) → Kern2 (t := t) (u := t) (v := .bool) (fun a b => some (t.ordLt a b))
  | .bool => .test (t := .bool) (u := .bool) fun a b => !a && b
  | .int32 => .test (t := .int32) (u := .int32) fun a b => decide (a < b)
  | .int8 => .test (t := .int8) (u := .int8) fun a b => decide (a < b)
  | .int16 => .test (t := .int16) (u := .int16) fun a b => decide (a < b)
  | .uint8 => .test (t := .uint8) (u := .uint8) fun a b => decide (a < b)
  | .uint16 => .test (t := .uint16) (u := .uint16) fun a b => decide (a < b)
  | .uint32 => .test (t := .uint32) (u := .uint32) fun a b => decide (a < b)
  | .uint64 => .test (t := .uint64) (u := .uint64) fun a b => decide (a < b)
  | .int64 => .test (t := .int64) (u := .int64) fun a b => decide (a < b)
  | .float64 => .test (t := .float64) (u := .float64) fun a b => DType.floatLt a b
  | .float32 => .test (t := .float32) (u := .float32) fun a b => DType.float32Lt a b
  | .utf8 => textLtK
  | .timestamp => .test (t := .timestamp) (u := .timestamp) fun a b => decide (a < b)
  | .date => .test (t := .date) (u := .date) fun a b => decide (a < b)
  | .timestampMs => .test (t := .timestampMs) (u := .timestampMs) fun a b => decide (a < b)
  | .timestampNs => .test (t := .timestampNs) (u := .timestampNs) fun a b => decide (a < b)
  | .time => .test (t := .time) (u := .time) fun a b => decide (a < b)
  | .decimal p s ok => .test (t := .decimal p s ok) (u := .decimal p s ok) fun a b => decide (a < b)
  | .decimal128 p s ok => .test (t := .decimal128 p s ok) (u := .decimal128 p s ok) fun a b => decide (a < b)

/-- `==` por coluna, com um laço por tipo. -/
def DType.eqK : (t : DType) → Kern2 (t := t) (u := t) (v := .bool) (fun a b => some (a == b))
  | .bool => .test (t := .bool) (u := .bool) fun a b => a == b
  | .int32 => .test (t := .int32) (u := .int32) fun a b => a == b
  | .int8 => .test (t := .int8) (u := .int8) fun a b => a == b
  | .int16 => .test (t := .int16) (u := .int16) fun a b => a == b
  | .uint8 => .test (t := .uint8) (u := .uint8) fun a b => a == b
  | .uint16 => .test (t := .uint16) (u := .uint16) fun a b => a == b
  | .uint32 => .test (t := .uint32) (u := .uint32) fun a b => a == b
  | .uint64 => .test (t := .uint64) (u := .uint64) fun a b => a == b
  | .int64 => .test (t := .int64) (u := .int64) fun a b => a == b
  | .float64 => .test (t := .float64) (u := .float64) fun a b => DType.floatEq a b
  | .float32 => .test (t := .float32) (u := .float32) fun a b => DType.float32Eq a b
  | .utf8 => textEqColsK
  | .timestamp => .test (t := .timestamp) (u := .timestamp) fun a b => a == b
  | .date => .test (t := .date) (u := .date) fun a b => a == b
  | .timestampMs => .test (t := .timestampMs) (u := .timestampMs) fun a b => a == b
  | .timestampNs => .test (t := .timestampNs) (u := .timestampNs) fun a b => a == b
  | .time => .test (t := .time) (u := .time) fun a b => a == b
  | .decimal p s ok => .test (t := .decimal p s ok) (u := .decimal p s ok) fun a b => a == b
  | .decimal128 p s ok => .test (t := .decimal128 p s ok) (u := .decimal128 p s ok) fun a b => a == b

/-- A comparação por coluna. As outras quatro saem de `<` e `==` trocando os lados e negando. -/
def CmpOp.kern (op : CmpOp) (t : DType) : Kern2 (t := t) (u := t) (v := .bool) (fun a b => some (op.run t a b)) :=
  match op with
  | .eq => t.eqK
  | .ne => t.eqK.not
  | .lt => t.ltK
  | .le => Kern2.not (p := fun a b => t.ordLt b a) t.ltK.flip
  | .gt => t.ltK.flip
  | .ge => t.ltK.not

/-- Expressão tipada sobre linhas de schema `σ`. -/
inductive Expr (σ : Schema) : DType → Type where
  /-- Coluna (por posição; o nome vem do schema). -/
  | col {t : DType} (ix : Idx σ t) : Expr σ t
  /-- Literal (possivelmente nulo). -/
  | lit {t : DType} (v : Option t.Val) : Expr σ t
  /-- Função elemento a elemento; nulo ↦ nulo; `f` pode produzir nulo. -/
  | map {t u : DType} (name : String) (f : t.Val → Option u.Val) (a : Expr σ t) : Expr σ u
  /-- Função binária elemento a elemento; nulo se algum lado for nulo. -/
  | zip {t u v : DType} (name : String) (f : t.Val → u.Val → Option v.Val) (a : Expr σ t) (b : Expr σ u) : Expr σ v
  /-- `map` com a versão por coluna de `f`. -/
  | mapK {t u : DType} (name : String) (f : t.Val → Option u.Val) (K : Kern1 f) (a : Expr σ t) : Expr σ u
  /-- `zip` com a versão por coluna de `f`. -/
  | zipK {t u v : DType} (name : String) (f : t.Val → u.Val → Option v.Val) (K : Kern2 f) (a : Expr σ t) (b : Expr σ u) :
      Expr σ v
  /-- Função binária que também recebe os nulos: um nulo não apaga o resultado, a não ser que `f` queira. -/
  | zipOpt {t u v : DType} (name : String) (f : Option t.Val → Option u.Val → Option v.Val) (K : KernOpt f) (a : Expr σ t) (b : Expr σ u) :
      Expr σ v
  /-- Comparação; nulo se algum lado for nulo. `f` é quem executa, e `hf` diz que é `op`: é o que
  deixa a leitura de Parquet decidir que blocos pular. -/
  | cmp {t : DType} (name : String) (op : CmpOp) (f : t.Val → t.Val → Option Bool)
      (hf : ∀ x y, f x y = some (op.run t x y))
      (a b : Expr σ t) : Expr σ .bool
  /-- E de Kleene. -/
  | and (a b : Expr σ .bool) : Expr σ .bool
  /-- OU de Kleene. -/
  | or (a b : Expr σ .bool) : Expr σ .bool
  | isNull {t : DType} (a : Expr σ t) : Expr σ .bool
  /-- `fill_null`/`coalesce`: `a` se não nulo, senão `b`. -/
  | fillNull {t : DType} (a b : Expr σ t) : Expr σ t
  /-- `when c then a otherwise b` (nulo em `c` ↦ `b`). -/
  | cond {t : DType} (c : Expr σ .bool) (a b : Expr σ t) : Expr σ t

namespace Expr
variable {σ : Schema} {t : DType}

/-- E de Kleene. -/
def kand : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- OU de Kleene. -/
def kor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Aplicação binária com propagação de nulos. -/
@[inline] def lift2 {α β γ : Type} (f : α → β → Option γ) : Option α → Option β → Option γ
  | some x, some y => f x y
  | _, _ => none

/-- **Denotação** de uma expressão sobre uma linha. -/
def eval : {t : DType} → Expr σ t → Row σ → Option t.Val
  | _, .col ix, r => r.getIdx ix
  | _, .lit v, _ => v
  | _, .map _ f a, r => (a.eval r).bind f
  | _, .zip _ f a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .mapK _ f _ a, r => (a.eval r).bind f
  | _, .zipK _ f _ a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .zipOpt _ f _ a b, r => f (a.eval r) (b.eval r)
  | _, .cmp _ _ f _ a b, r => lift2 f (a.eval r) (b.eval r)
  | _, .and a b, r => kand (a.eval r) (b.eval r)
  | _, .or a b, r => kor (a.eval r) (b.eval r)
  | _, .isNull a, r => some (a.eval r).isNone
  | _, .fillNull a b, r => match a.eval r with
    | some x => some x
    | none => b.eval r
  | _, .cond c a b, r => if c.eval r = some true then a.eval r else b.eval r

/-- Predicado booleano associado (nulo ↦ falso), usado por `filter`. -/
def holds (e : Expr σ .bool) (r : Row σ) : Bool := e.eval r == some true

/-- Valor como fica *depois de materializado* numa coluna: colunas passam intactas (sem cópia);
os demais nós passam por `DType.canon` (identidade em runtime). -/
def evalM : {t : DType} → Expr σ t → Row σ → Option t.Val
  | _, .col ix, r => r.getIdx ix
  | t, e, r => (e.eval r).map t.canon

/-- Uma linha da expressão, lida das colunas sem montar a linha. Serve para ler poucas linhas; para
todas, `evalCol` é mais rápido. -/
def evalFn {t : DType} (e : Expr σ t) (df : DataFrame σ) : Fin df.nrows → Option t.Val :=
  match e with
  | .col ix => (df.cols.getIdx ix).get
  | .lit v => fun _ => v
  | .map _ f a => let fa := a.evalFn df; fun i => (fa i).bind f
  | .zip _ f a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => lift2 f (fa i) (fb i)
  | .mapK _ f _ a => let fa := a.evalFn df; fun i => (fa i).bind f
  | .zipK _ f _ a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => lift2 f (fa i) (fb i)
  | .zipOpt _ f _ a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => f (fa i) (fb i)
  | .cmp _ _ f _ a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => lift2 f (fa i) (fb i)
  | .and a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => kand (fa i) (fb i)
  | .or a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => kor (fa i) (fb i)
  | .isNull a => let fa := a.evalFn df; fun i => some (fa i).isNone
  | .fillNull a b => let fa := a.evalFn df; let fb := b.evalFn df; fun i => match fa i with
    | some x => some x
    | none => fb i
  | .cond c a b => let fc := c.evalFn df; let fa := a.evalFn df; let fb := b.evalFn df
      fun i => if fc i = some true then fa i else fb i

/-- **Especificação da avaliação vetorizada**: coincide com a denotação linha a linha. -/
@[simp] theorem evalFn_eq {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
    e.evalFn df i = e.eval (df.row i) := by
  induction e with
  | col ix => simp [evalFn, eval, DataFrame.row]
  | lit v => rfl
  | map _ f a ih => simp [evalFn, eval, ih]
  | zip _ f a b iha ihb => simp [evalFn, eval, iha, ihb]
  | mapK _ f _ a ih => simp [evalFn, eval, ih]
  | zipK _ f _ a b iha ihb => simp [evalFn, eval, iha, ihb]
  | zipOpt _ f _ a b iha ihb => simp [evalFn, eval, iha, ihb]
  | cmp _ _ f _ a b iha ihb => simp [evalFn, eval, iha, ihb]
  | and a b iha ihb => simp [evalFn, eval, iha, ihb]
  | or a b iha ihb => simp [evalFn, eval, iha, ihb]
  | isNull a ih => simp [evalFn, eval, ih]
  | fillNull a b iha ihb => simp [evalFn, eval, iha, ihb]
  | cond c a b ihc iha ihb => simp [evalFn, eval, ihc, iha, ihb]

/-- As colunas vistas pela expressão: as do frame, ou um bloco de linhas delas. -/
structure View (σ : Schema) where
  n : Nat
  small : n * 8 < USize.size
  col : {t : DType} → Idx σ t → Opd t n

def View.all (df : DataFrame σ) : View σ := ⟨df.nrows, df.small, fun ix => .col (df.cols.getIdx ix)⟩

/-- As linhas `8 * q … 8 * q + len - 1`, sem copiar as colunas. -/
def View.block (df : DataFrame σ) (q len : Nat) (h : 8 * q + len ≤ df.nrows) : View σ :=
  ⟨len, by have := df.small; omega, fun ix => .win (df.cols.getIdx ix) q h⟩

/-- Avaliação por coluna, um nó de cada vez. Um literal fica literal (`Opd.lit`). -/
def evalO : {t : DType} → Expr σ t → (v : View σ) → Opd t v.n
  | _, .col ix, v => v.col ix
  | _, .lit x, _ => .lit x
  | _, .map _ f a, v => .col ((Kern1.slow f).run v.small ((a.evalO v).toCol v.small))
  | _, .zip _ f a b, v => .col ((Kern2.slow f).run v.small (a.evalO v) (b.evalO v))
  | _, .mapK _ f K a, v => match a.evalO v with
    | .lit x => .lit (x.bind f)
    | .win c q h => .col (K.run v.small (Opd.winCol c q h))
  | _, .zipK _ _ K a b, v => .col (K.run v.small (a.evalO v) (b.evalO v))
  | _, .zipOpt _ _ K a b, v => .col (K.run v.small (a.evalO v) (b.evalO v))
  | _, .cmp (t := t) _ op _ _ a b, v => .col ((op.kern t).run v.small (a.evalO v) (b.evalO v))
  | _, .and a b, v => .col (kandCol v.small ((a.evalO v).toCol v.small) ((b.evalO v).toCol v.small))
  | _, .or a b, v => .col (korCol v.small ((a.evalO v).toCol v.small) ((b.evalO v).toCol v.small))
  | _, .isNull a, v => .col (isNullCol v.small ((a.evalO v).toCol v.small))
  | _, .fillNull a b, v =>
    let c := (a.evalO v).toCol v.small
    match c.valid with
    | none => .col c
    | some m => .col (pickCol v.small m c ((b.evalO v).toCol v.small))
  | _, .cond c a b, v =>
    .col (pickCol v.small (trueBits v.small ((c.evalO v).toCol v.small)) ((a.evalO v).toCol v.small)
      ((b.evalO v).toCol v.small))

theorem get_evalO {t : DType} (e : Expr σ t) (v : View σ) (i : Fin v.n) (r : Row σ)
    (hr : ∀ {t : DType} (ix : Idx σ t), (v.col ix).get i = r.getIdx ix) : (e.evalO v).get i = e.eval r := by
  induction e with
  | col ix => exact hr ix
  | lit v => rfl
  | map _ f a ih => refine (Opd.get_col _ i).trans ?_; show ((Kern1.slow f).run _ _).get i = _; rw [Kern1.ok, Opd.get_toCol, ih]; rfl
  | zip _ f a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show ((Kern2.slow f).run _ _ _).get i = _
    rw [Kern2.ok, iha, ihb]; simp only [eval]; cases a.eval r <;> cases b.eval r <;> rfl
  | mapK _ f K a ih =>
    simp only [evalO, eval, ← ih]
    cases a.evalO v with
    | lit v => rfl
    | win c q h => rw [Opd.get_col, K.ok, Opd.get_winCol]
  | zipK _ f K a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show (K.run _ _ _).get i = _
    rw [K.ok, iha, ihb]; simp only [eval]; cases a.eval r <;> cases b.eval r <;> rfl
  | zipOpt _ f K a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show (K.run _ _ _).get i = _
    rw [K.ok, iha, ihb]; simp only [eval]
  | @cmp t _ op f hf a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show ((op.kern t).run _ _ _).get i = _
    rw [Kern2.ok, iha, ihb]; simp only [eval]
    cases a.eval r <;> cases b.eval r <;> first | rfl | exact (hf _ _).symm
  | and a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show (kandCol _ _ _).get i = _
    rw [get_kandCol, Opd.get_toCol, Opd.get_toCol, iha, ihb]; simp only [eval]
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl
  | or a b iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show (korCol _ _ _).get i = _
    rw [get_korCol, Opd.get_toCol, Opd.get_toCol, iha, ihb]; simp only [eval]
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> rfl
  | isNull a ih => refine (Opd.get_col _ i).trans ?_; show (isNullCol _ _).get i = _; rw [get_isNullCol, Opd.get_toCol, ih]; rfl
  | fillNull a b iha ihb =>
    have ha : ((a.evalO v).toCol v.small).get i = a.eval r := by rw [Opd.get_toCol, iha]
    have hb : ((b.evalO v).toCol v.small).get i = b.eval r := by rw [Opd.get_toCol, ihb]
    simp only [evalO, eval, ← ha, ← hb]
    generalize (a.evalO v).toCol v.small = c
    split
    · rename_i h; rw [Opd.get_col, Column.get_eq_vget, h]; rfl
    · rename_i b h
      refine (Opd.get_col _ i).trans ?_; show (pickCol _ _ _ _).get i = _
      rw [get_pickCol, Column.get_eq_vget c, h]; simp only [vget]
      by_cases hv : b.get i = true
      · simp only [hv, if_true]
      · simp only [hv, if_false, Bool.false_eq_true]
  | cond c a b ihc iha ihb =>
    refine (Opd.get_col _ i).trans ?_; show (pickCol _ _ _ _).get i = _
    rw [get_pickCol, get_trueBits, Opd.get_toCol, Opd.get_toCol, Opd.get_toCol, ihc, iha, ihb]; simp only [eval]
    generalize c.eval r = x
    rcases x with _ | _ | _ <;> rfl

def evalV {t : DType} (e : Expr σ t) (v : View σ) : Column t v.n := (e.evalO v).toCol v.small

theorem get_evalV {t : DType} (e : Expr σ t) (v : View σ) (i : Fin v.n) (r : Row σ)
    (hr : ∀ {t : DType} (ix : Idx σ t), (v.col ix).get i = r.getIdx ix) : (e.evalV v).get i = e.eval r := by
  rw [evalV, Opd.get_toCol, get_evalO e v i r hr]

/-- Todas as linhas de uma vez. -/
def evalAll {t : DType} (e : Expr σ t) (df : DataFrame σ) : Column t df.nrows := e.evalV (.all df)

theorem get_evalAll {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
    (e.evalAll df).get i = e.eval (df.row i) :=
  get_evalV e (.all df) i (df.row i) (fun {_} ix => (Opd.get_col _ _).trans (Cols.row_getIdx df.cols ix i).symm)

/-- As linhas `8 * q … 8 * q + len - 1`. -/
def evalBlock {t : DType} (e : Expr σ t) (df : DataFrame σ) (q len : Nat) (h : 8 * q + len ≤ df.nrows) :
    Column t len := e.evalV (.block df q len h)

theorem get_evalBlock {t : DType} (e : Expr σ t) (df : DataFrame σ) (q len : Nat) (h : 8 * q + len ≤ df.nrows)
    (j : Fin len) : (e.evalBlock df q len h).get j = e.eval (df.row ⟨8 * q + j.val, by omega⟩) :=
  get_evalV e (.block df q len h) j (df.row ⟨8 * q + j.val, by omega⟩)
    (fun {_} ix => (Cols.row_getIdx df.cols ix _).symm)

/-- A expressão como coluna. Colunas passam sem cópia. -/
def evalCol {t : DType} (e : Expr σ t) (df : DataFrame σ) : Column t df.nrows :=
  match e with
  | .col ix => df.cols.getIdx ix
  | e => e.evalAll df

/-- **Especificação de `evalCol`**. -/
@[simp] theorem get_evalCol {t : DType} (e : Expr σ t) (df : DataFrame σ) (i : Fin df.nrows) :
    (e.evalCol df).get i = e.evalM (df.row i) := by
  have h : (e.evalAll df).get i = (e.eval (df.row i)).map t.canon := by
    rw [get_evalAll, show t.canon = id from funext t.canon_id, Option.map_id]; rfl
  cases e <;> first | exact h | simp [evalCol, evalM, DataFrame.row]

theorem evalM_eq_map_canon {t : DType} (e : Expr σ t) (r : Row σ) (h : ∀ x : t.Val, t.canon x = x) :
    e.evalM r = e.eval r := by
  have hc : t.canon = fun x => x := funext h
  cases e <;> simp [evalM, eval, hc]

/-- Os bytes de texto das linhas anteriores à linha `i`, se `t` é texto. -/
def _root_.Tabulean.Column.textBytes : {t : DType} → {n : Nat} → Column t n → Nat → Nat
  | .utf8, n, c, i => (StrBuf.offsets c.data).get ⟨min i n, by omega⟩ |>.toNat
  | _, _, _, _ => 0

/-- Os bytes de texto que a expressão lê nas linhas anteriores à linha `i`. -/
def textBytes : {t : DType} → Expr σ t → DataFrame σ → Nat → Nat
  | _, .col ix, df, i => (df.cols.getIdx ix).textBytes i
  | _, .lit _, _, _ => 0
  | _, .map _ _ a, df, i | _, .mapK _ _ _ a, df, i | _, .isNull a, df, i => a.textBytes df i
  | _, .zip _ _ a b, df, i | _, .zipK _ _ _ a b, df, i | _, .zipOpt _ _ _ a b, df, i | _, .cmp _ _ _ _ a b, df, i | _, .and a b, df, i | _, .or a b, df, i
  | _, .fillNull a b, df, i => a.textBytes df i + b.textBytes df i
  | _, .cond c a b, df, i => c.textBytes df i + a.textBytes df i + b.textBytes df i

/-- Alguma função da expressão ganha com blocos grandes, de `len` linhas (`Kern2.wide`)? -/
def wide : {t : DType} → Expr σ t → DataFrame σ → (len : Nat) → Bool
  | _, .zipK _ _ K (.col ix) (.lit _), df, len => K.wide (df.cols.getIdx ix) len
  | _, .zipK _ _ _ a b, df, len => a.wide df len || b.wide df len
  | _, .col _, _, _ | _, .lit _, _, _ => false
  | _, .map _ _ a, df, len | _, .mapK _ _ _ a, df, len | _, .isNull a, df, len => a.wide df len
  | _, .zip _ _ a b, df, len | _, .zipOpt _ _ _ a b, df, len | _, .cmp _ _ _ _ a b, df, len | _, .and a b, df, len | _, .or a b, df, len
  | _, .fillNull a b, df, len => a.wide df len || b.wide df len
  | _, .cond c a b, df, len => c.wide df len || a.wide df len || b.wide df len

/-- `evalCol` por blocos de linhas, em `T` tarefas. Quando a expressão lê mais de 128 KiB de texto, os blocos são cortados pela
quantidade de bytes, de 64 KiB a 1 MiB cada um (`Column.blocksAt`): poucas linhas longas também são divididas, e uma parte da tabela
com textos maiores não fica toda com a mesma tarefa. Se a expressão ganha com blocos grandes (`wide`), é um bloco por tarefa, de até
16 MiB. -/
def evalColT {t : DType} (e : Expr σ t) (df : DataFrame σ) (T : Nat) : Column t df.nrows :=
  match e with
  | .col ix => df.cols.getIdx ix
  | e =>
    let w := e.textBytes df
    let total := w df.nrows
    if total ≤ 131072 then Column.blocks (e.evalBlock df) T fun _ => e.evalAll df
    else
      let goal := if 1 < T && e.wide df (min 65536 (df.nrows / T)) then min 16777216 (max 65536 (total / T + 1)) else min 1048576 (max 65536 (total / (4 * T)))
      Column.blocksAt (e.evalBlock df) (fun q => Column.seek w (w (8 * q) + goal) 14 (q + 1) (q + 8192)) T fun _ => e.evalAll df

/-- **Especificação de `evalColT`**: o número de tarefas não muda os valores. -/
@[simp] theorem get_evalColT {t : DType} (e : Expr σ t) (df : DataFrame σ) (T : Nat) (i : Fin df.nrows) :
    (e.evalColT df T).get i = (e.evalCol df).get i := by
  have hb : ∀ q len h (j : Fin len), (e.evalBlock df q len h).get j = (e.evalAll df).get ⟨8 * q + j.val, by omega⟩ :=
    fun q len h j => by rw [get_evalBlock, get_evalAll]
  have h1 := Column.get_blocks df.small (e.evalBlock df) T (fun _ => e.evalAll df) hb i
  have h2 := fun next => Column.get_blocksAt df.small (e.evalBlock df) next T (fun _ => e.evalAll df) hb i
  cases e <;> first
    | rfl
    | (simp only [evalColT, evalCol]
       split
       · exact h1
       · exact h2 _)

/-! ## Transporte entre schemas (para o otimizador) -/

/-- Reescreve as colunas de `e : Expr ρ t` em colunas de `σ`, se todas tiverem imagem por `f`. -/
def lower {ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : {t : DType} → Expr ρ t → Option (Expr σ t)
  | _, .col ix => (f ix).map .col
  | _, .lit v => some (.lit v)
  | _, .map nm g a => (lower f a).map (.map nm g)
  | _, .zip nm g a b => do let a' ← lower f a; let b' ← lower f b; pure (.zip nm g a' b')
  | _, .mapK nm g K a => (lower f a).map (.mapK nm g K)
  | _, .zipK nm g K a b => do let a' ← lower f a; let b' ← lower f b; pure (.zipK nm g K a' b')
  | _, .zipOpt nm g K a b => do let a' ← lower f a; let b' ← lower f b; pure (.zipOpt nm g K a' b')
  | _, .cmp nm op g h a b => do let a' ← lower f a; let b' ← lower f b; pure (.cmp nm op g h a' b')
  | _, .and a b => do let a' ← lower f a; let b' ← lower f b; pure (.and a' b')
  | _, .or a b => do let a' ← lower f a; let b' ← lower f b; pure (.or a' b')
  | _, .isNull a => (lower f a).map .isNull
  | _, .fillNull a b => do let a' ← lower f a; let b' ← lower f b; pure (.fillNull a' b')
  | _, .cond c a b => do let c' ← lower f c; let a' ← lower f a; let b' ← lower f b; pure (.cond c' a' b')

/-- Correção de `lower`: se `f` só mapeia colunas que `g` preserva, a expressão baixada
avaliada em `r` é a original avaliada em `g r`. -/
theorem eval_lower {ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (g : Row σ → Row ρ)
    (hf : ∀ {t : DType} (ix : Idx ρ t) (jx : Idx σ t), f ix = some jx → ∀ r, (g r).getIdx ix = r.getIdx jx)
    {t : DType} (e : Expr ρ t) (e' : Expr σ t) (he : e.lower f = some e') (r : Row σ) :
    e'.eval r = e.eval (g r) := by
  induction e with
  | col ix =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨jx, hj, rfl⟩ := he
    simp [eval, hf ix jx hj]
  | lit v => cases he; rfl
  | map _ g' a ih =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨a', ha, rfl⟩ := he
    simp [eval, ih a' ha]
  | zip _ g' a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | mapK _ g' _ a ih =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨a', ha, rfl⟩ := he
    simp [eval, ih a' ha]
  | zipK _ g' _ a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | zipOpt _ g' _ a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | cmp _ _ g' _ a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | and a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | or a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | isNull a ih =>
    simp only [lower, Option.map_eq_some_iff] at he
    obtain ⟨a', ha, rfl⟩ := he
    simp [eval, ih a' ha]
  | fillNull a b iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨a', ha, b', hb, rfl⟩ := he
    simp [eval, iha a' ha, ihb b' hb]
  | cond c a b ihc iha ihb =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := he
    simp [eval, ihc c' hc, iha a' ha, ihb b' hb]

/-! ## Construtores no estilo polars -/

end Expr

/-- Os limites que entram no intervalo de `isBetween` (`closed` no polars). -/
inductive ClosedInterval where
  | both | left | right | none
  deriving DecidableEq, Repr

namespace Expr
variable {σ : Schema} {t : DType}

/-- Literal a partir de um valor Lean (`lit (2.5 : Float)`, `lit true`). -/
def litOf {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := .lit (some (LitT.toVal x))

/-- Literal nulo. -/
def null : Expr σ t := .lit none

def not (a : Expr σ .bool) : Expr σ .bool := .mapK "not" (fun b => some (!b)) .not a
def isNotNull (a : Expr σ t) : Expr σ .bool := not a.isNull
def cast (a : Expr σ t) (u : DType) [CastT t u] : Expr σ u := .mapK s!"cast[{repr u}]" CastT.cast CastT.castK a

end Expr

/-- O tipo em que se somam valores de `t`: `int64` para os inteiros de 8 e 16 bits, e o próprio `t` nos outros. Vale para `sum`,
`cum_sum` e `rolling_sum`, e as médias e quantis partem dos mesmos valores. -/
class SumT (t : DType) (u : outParam DType) where
  /-- A expressão no tipo da soma, sem perda. -/
  wide {σ : Schema} (e : Expr σ t) : Expr σ u

instance (priority := low) SumT.refl {t : DType} : SumT t t := ⟨fun e => e⟩
instance : SumT .int8 .int64 := ⟨fun e => e.cast .int64⟩
instance : SumT .int16 .int64 := ⟨fun e => e.cast .int64⟩
instance : SumT .uint8 .int64 := ⟨fun e => e.cast .int64⟩
instance : SumT .uint16 .int64 := ⟨fun e => e.cast .int64⟩

namespace Expr
variable {σ : Schema} {t u : DType}

def eq (a b : Expr σ t) : Expr σ .bool := .cmp "==" .eq (fun x y => some (x == y)) (fun _ _ => rfl) a b
def ne (a b : Expr σ t) : Expr σ .bool := .cmp "!=" .ne (fun x y => some (x != y)) (fun _ _ => rfl) a b
def lt [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp "<" .lt (fun x y => some (OrdT.lt x y)) (fun x y => congrArg some (OrdT.lt_eq x y)) a b
def le [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp "<=" .le (fun x y => some (OrdT.le x y)) (fun x y => congrArg some (OrdT.le_eq x y)) a b
def gt [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp ">" .gt (fun x y => some (OrdT.lt y x)) (fun x y => congrArg some (OrdT.lt_eq y x)) a b
def ge [OrdT t] (a b : Expr σ t) : Expr σ .bool := .cmp ">=" .ge (fun x y => some (OrdT.le y x)) (fun x y => congrArg some (OrdT.le_eq y x)) a b
/-- `lo ≤ a ≤ hi`. `closed` diz que limites entram: `.both`, `.left`, `.right` ou `.none`. -/
def isBetween [OrdT t] (a lo hi : Expr σ t) (closed : ClosedInterval := .both) : Expr σ .bool :=
  match closed with
  | .both => .and (ge a lo) (le a hi)
  | .left => .and (ge a lo) (lt a hi)
  | .right => .and (gt a lo) (le a hi)
  | .none => .and (gt a lo) (lt a hi)
/-- **Especificação de `isBetween`** sem nulos, na ordem do tipo (`DType.ordLt`). -/
theorem eval_isBetween [OrdT t] (a lo hi : Expr σ t) (closed : ClosedInterval) (r : Row σ) {x l h : t.Val}
    (ea : a.eval r = some x) (el : lo.eval r = some l) (eh : hi.eval r = some h) :
    (a.isBetween lo hi closed).eval r = some (match closed with
      | .both => !t.ordLt x l && !t.ordLt h x
      | .left => !t.ordLt x l && t.ordLt x h
      | .right => t.ordLt l x && !t.ordLt h x
      | .none => t.ordLt l x && t.ordLt x h) := by
  have key : ∀ p q : Bool, kand (some p) (some q) = some (p && q) := by decide
  cases closed <;> simp only [isBetween, ge, gt, le, lt, eval, ea, el, eh, OrdT.lt_eq, OrdT.le_eq] <;> exact key _ _

/-- Pertinência a uma lista de valores (`is_in`). -/
def isIn (a : Expr σ t) (vs : List t.Val) : Expr σ .bool := .mapK "is_in" (fun x => some (vs.contains x)) ((isInK t vs).tagged (.isIn vs)) a

/-- Divisão verdadeira (sempre `float64`, como `/` no polars). -/
def truediv [NumT t] (a b : Expr σ t) : Expr σ .float64 :=
  .zipK "/" (fun x y => some (NumT.toFloat x / NumT.toFloat y)) NumT.divK a b
/-- Divisão inteira que trunca na direção do zero, como `/` de `Int64` e `Int.tdiv`: `-7` por `2` dá `-3`. Divisor zero dá nulo, e `minValue`
por `-1` dá `minValue`. O resto dela é `%`. Para arredondar para baixo, como `//` no Python e no polars, use `floorDiv`. -/
def tdiv [IntT t] (a b : Expr σ t) : Expr σ t := .zipK "tdiv" IntT.div IntT.divK a b
@[deprecated "use `tdiv` for the same result, or `floorDiv` to round down like `//` in Python and polars" (since := "2026-12-15")]
def floordiv [IntT t] (a b : Expr σ t) : Expr σ t := a.tdiv b
/-- Divisão inteira que arredonda para baixo, como `//` no Python e no polars: `-7` por `2` dá `-4`. Divisor zero dá nulo, e `minValue` por `-1`
dá `minValue`, porque o quociente não cabe no tipo. -/
def floorDiv [IntT t] (a b : Expr σ t) : Expr σ t := .zipK "floor_div" IntT.floorDiv IntT.floorDivK a b
/-- O resto de `floorDiv`, com o sinal do divisor, como `%` no Python e no polars: `-7` por `2` dá `1`. Divisor zero dá nulo. -/
def floorMod [IntT t] (a b : Expr σ t) : Expr σ t := .zipK "floor_mod" IntT.floorMod IntT.floorModK a b
/-- `abs()`: valor absoluto. Em floats, `-0.0` vira `0.0`. -/
def abs [AbsT t] (a : Expr σ t) : Expr σ t := .mapK "abs" (fun x => some (AbsT.abs x)) AbsT.absK a
/-- `clip(lo, hi)`. Como no polars, um valor `NaN` fica como está e um limite `NaN` não limita. Se `hi < lo`, um valor menor que
`lo` vira `lo`. -/
def clip [OrdT t] (a : Expr σ t) (lo hi : t.Val) : Expr σ t :=
  .mapK "clip" (fun x => some (if OrdT.lt x lo && !OrdT.isNaN lo then lo else if OrdT.lt hi x && !OrdT.isNaN x then hi else x))
    ((clipK t lo hi).congr fun x => by simp only [DType.clip, OrdT.lt_eq, OrdT.isNaN_eq]) a
/-- Função de `Float` por coluna. -/
@[inline] def floatK (f : Float → Float) : Kern1 (t := .float64) (u := .float64) (fun x => some (f x)) :=
  .total (t := .float64) (u := .float64) f
def isNanK : Kern1 (t := .float64) (u := .bool) (fun x => some (Float.isNaN x)) :=
  (Kern1.total (t := .float64) (u := .bool) (fun x => Float.isNaN x)).tagged .isNaN
def sqrt (a : Expr σ .float64) : Expr σ .float64 := .mapK (t := .float64) (u := .float64) "sqrt" (fun x => some (Float.sqrt x)) (floatK Float.sqrt) a
def log (a : Expr σ .float64) : Expr σ .float64 := .mapK (t := .float64) (u := .float64) "log" (fun x => some (Float.log x)) (floatK Float.log) a
def exp (a : Expr σ .float64) : Expr σ .float64 := .mapK (t := .float64) (u := .float64) "exp" (fun x => some (Float.exp x)) (floatK Float.exp) a
/-- `round(decimals, mode)`: `decimals` casas decimais. No meio de dois valores, o par (0.5 ↦ 0, 2.5 ↦ 2), como no polars;
`(mode := .halfAwayFromZero)` vai para longe do zero. -/
def round (a : Expr σ .float64) (decimals : Nat := 0) (mode : RoundMode := .halfToEven) : Expr σ .float64 :=
  .mapK (t := .float64) (u := .float64) "round" (fun x => some (mode.round decimals x)) (mode.roundK decimals) a
/-- **Especificação de `round`**: cada valor é arredondado por `RoundMode.round`. -/
theorem eval_round (a : Expr σ .float64) (decimals : Nat) (mode : RoundMode) (r : Row σ) :
    (a.round decimals mode).eval r = (a.eval r).map (β := Float) (mode.round decimals) := by
  simp only [round, eval]; cases a.eval r <;> rfl
def floor (a : Expr σ .float64) : Expr σ .float64 := .mapK (t := .float64) (u := .float64) "floor" (fun x => some (Float.floor x)) (floatK Float.floor) a
def isNan (a : Expr σ .float64) : Expr σ .bool := .mapK (t := .float64) (u := .bool) "is_nan" (fun x => some (Float.isNaN x)) isNanK a

instance [NumT t] : Add (Expr σ t) := ⟨.zipK "+" (fun x y => some (NumT.add x y)) NumT.addK⟩
instance [NumT t] : Sub (Expr σ t) := ⟨.zipK "-" (fun x y => some (NumT.sub x y)) NumT.subK⟩
instance [NumT t] : Mul (Expr σ t) := ⟨.zipK "*" (fun x y => some (NumT.mul x y)) NumT.mulK⟩
instance [NumT t] : Neg (Expr σ t) := ⟨.mapK "neg" (fun x => some (NumT.neg x)) NumT.negK⟩
/-- `a % b` é o resto de `tdiv`, com o sinal do dividendo, como `%` de `Int64` e `Int.tmod`: `-7 % 2` dá `-1`. Divisor zero dá nulo. Para o
resto com o sinal do divisor, como no Python e no polars, use `floorMod`. -/
instance [IntT t] : Mod (Expr σ t) := ⟨.zipK "%" IntT.mod IntT.modK⟩
instance : Div (Expr σ .float64) := ⟨truediv⟩

/-- Uma conta que só dá valor onde os dois lados têm valor e o divisor não é zero. -/
def intOp [IntT t] (f : Int → Int → Int) : Option t.Val → Option t.Val → Option t.Val
  | some x, some y => if IntT.toInt y = 0 then none else some (IntT.ofInt (f (IntT.toInt x) (IntT.toInt y)))
  | _, _ => none
/-- **Especificação de `tdiv`**: `Int.tdiv` nos inteiros. -/
theorem eval_tdiv [IntT t] (a b : Expr σ t) (r : Row σ) : (a.tdiv b).eval r = intOp Int.tdiv (a.eval r) (b.eval r) := by
  simp only [tdiv, eval]; cases a.eval r <;> cases b.eval r <;> first | rfl | exact IntT.div_eq ..
/-- **Especificação de `%`**: `Int.tmod` nos inteiros. -/
theorem eval_mod [IntT t] (a b : Expr σ t) (r : Row σ) : (a % b).eval r = intOp Int.tmod (a.eval r) (b.eval r) := by
  simp only [HMod.hMod, Mod.mod, eval]; cases a.eval r <;> cases b.eval r <;> first | rfl | exact IntT.mod_eq ..
/-- **Especificação de `floorDiv`**: `Int.fdiv` nos inteiros. O quociente cabe no tipo, menos o de `minValue` por `-1`
(`toInt_floorDivI64`, `floorDivI64_minValue`). -/
theorem eval_floorDiv [IntT t] (a b : Expr σ t) (r : Row σ) : (a.floorDiv b).eval r = intOp Int.fdiv (a.eval r) (b.eval r) := by
  simp only [floorDiv, eval]; cases a.eval r <;> cases b.eval r <;> first | rfl | exact IntT.floorDiv_eq ..
/-- **Especificação de `floorMod`**: `Int.fmod` nos inteiros, que sempre cabe no tipo (`toInt_floorModI64`). -/
theorem eval_floorMod [IntT t] (a b : Expr σ t) (r : Row σ) : (a.floorMod b).eval r = intOp Int.fmod (a.eval r) (b.eval r) := by
  simp only [floorMod, eval]; cases a.eval r <;> cases b.eval r <;> first | rfl | exact IntT.floorMod_eq ..

instance {n : Nat} [NumT t] : OfNat (Expr σ t) n := ⟨.lit (some (NumT.ofNat n))⟩
instance : OfScientific (Expr σ .float64) := ⟨fun m s e => .lit (some (OfScientific.ofScientific m s e))⟩
instance : AndOp (Expr σ .bool) := ⟨.and⟩
instance : OrOp (Expr σ .bool) := ⟨.or⟩
instance : Complement (Expr σ .bool) := ⟨not⟩

/-! Literais Lean misturados com expressões (`col "x" * 2.0`, `1 + col "n"`), para quando o
elaborador já fixou o tipo do literal (`Float`, `Nat`) antes de ver a expressão. -/
instance {α : Type} [NumT t] [LitT α t] : HAdd (Expr σ t) α (Expr σ t) := ⟨fun a x => a + litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HSub (Expr σ t) α (Expr σ t) := ⟨fun a x => a - litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HMul (Expr σ t) α (Expr σ t) := ⟨fun a x => a * litOf x⟩
instance {α : Type} [NumT t] [LitT α t] : HAdd α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x + a⟩
instance {α : Type} [NumT t] [LitT α t] : HSub α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x - a⟩
instance {α : Type} [NumT t] [LitT α t] : HMul α (Expr σ t) (Expr σ t) := ⟨fun x a => litOf x * a⟩
instance : HDiv (Expr σ .float64) Float (Expr σ .float64) := ⟨fun a x => a / litOf x⟩
instance : HDiv Float (Expr σ .float64) (Expr σ .float64) := ⟨fun x a => litOf x / a⟩
instance [NumT t] : HAdd (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a + .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HSub (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a - .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HMul (Expr σ t) Nat (Expr σ t) := ⟨fun a n => a * .lit (some (NumT.ofNat n))⟩
instance [NumT t] : HAdd Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) + a⟩
instance [NumT t] : HSub Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) - a⟩
instance [NumT t] : HMul Nat (Expr σ t) (Expr σ t) := ⟨fun n a => .lit (some (NumT.ofNat n)) * a⟩

/-! ## Impressão (estilo polars) -/

def toStr : {t : DType} → Expr σ t → String
  | _, .col ix => s!"col(\"{ix.name}\")"
  | _, .lit (some v) => toString v
  | _, .lit none => "null"
  | _, .map nm _ a => s!"{a.toStr}.{nm}()"
  | _, .zip nm _ a b => s!"[{a.toStr} {nm} {b.toStr}]"
  | _, .mapK nm _ _ a => s!"{a.toStr}.{nm}()"
  | _, .zipK nm _ _ a b => s!"[{a.toStr} {nm} {b.toStr}]"
  | _, .zipOpt nm _ _ a b => s!"{nm}({a.toStr}, {b.toStr})"
  | _, .cmp nm _ _ _ a b => s!"[{a.toStr} {nm} {b.toStr}]"
  | _, .and a b => s!"[{a.toStr} & {b.toStr}]"
  | _, .or a b => s!"[{a.toStr} | {b.toStr}]"
  | _, .isNull a => s!"{a.toStr}.is_null()"
  | _, .fillNull a b => s!"{a.toStr}.fill_null({b.toStr})"
  | _, .cond c a b => s!"when({c.toStr}).then({a.toStr}).otherwise({b.toStr})"

instance : ToString (Expr σ t) := ⟨toStr⟩

/-- Colunas usadas (índices), para projeção/pushdown. -/
def columns : {t : DType} → Expr σ t → List String
  | _, .col ix => [ix.name]
  | _, .lit _ => []
  | _, .map _ _ a | _, .mapK _ _ _ a | _, .isNull a => a.columns
  | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => a.columns ++ b.columns
  | _, .cond c a b => c.columns ++ a.columns ++ b.columns

end Expr

/-- Coluna por nome: `col "fare"`. Nome checado em compilação, tipo inferido do schema. -/
@[inline] def col {σ : Schema} (nm : String) {t : DType} [h : HasIdx σ nm t] : Expr σ t := .col h.idx

/-- Literal: `lit (2.5 : Float)`, `lit true`, `lit (3 : Int64)`. -/
@[inline] def lit {σ : Schema} {α : Type} {t : DType} [LitT α t] (x : α) : Expr σ t := Expr.litOf x

/-! ## Listas de expressões nomeadas (saídas de `select`, `with_columns`, `agg`) -/

/-- Expressões nomeadas; o schema de saída `τ` é calculado no tipo. -/
inductive Exprs (σ : Schema) : Schema → Type where
  | nil : Exprs σ []
  | cons (nm : String) {t : DType} {τ : Schema} (e : Expr σ t) (rest : Exprs σ τ) : Exprs σ ((nm, t) :: τ)

namespace Exprs
variable {σ τ : Schema}

/-- Denotação: a linha de saída (com a materialização de `evalM`). -/
def evalRow : {τ : Schema} → Exprs σ τ → Row σ → Row τ
  | [], .nil, _ => ()
  | _ :: _, .cons _ e rest, r => (e.evalM r, rest.evalRow r)

/-- Colunas de saída (vetorizado). -/
def evalCols : {τ : Schema} → Exprs σ τ → (df : DataFrame σ) → Cols τ df.nrows
  | [], .nil, _ => .nil
  | _ :: _, .cons nm e rest, df => .cons nm (e.evalCol df) (rest.evalCols df)

@[simp] theorem row_evalCols (es : Exprs σ τ) (df : DataFrame σ) (i : Fin df.nrows) :
    (es.evalCols df).row i = es.evalRow (df.row i) := by
  induction es with
  | nil => rfl
  | cons nm e rest ih => simp only [evalCols, Cols.row, Expr.get_evalCol, ih]; rfl

/-- `evalCols` com até `T` tarefas por expressão (`Expr.evalColT`). -/
def evalColsT : {τ : Schema} → Exprs σ τ → (df : DataFrame σ) → (T : Nat) → Cols τ df.nrows
  | [], .nil, _, _ => .nil
  | _ :: _, .cons nm e rest, df, T => .cons nm (e.evalColT df T) (rest.evalColsT df T)

@[simp] theorem row_evalColsT (es : Exprs σ τ) (df : DataFrame σ) (T : Nat) (i : Fin df.nrows) :
    (es.evalColsT df T).row i = es.evalRow (df.row i) := by
  induction es with
  | nil => rfl
  | cons nm e rest ih => simp only [evalColsT, Cols.row, Expr.get_evalColT, Expr.get_evalCol, ih]; rfl

def names : {τ : Schema} → Exprs σ τ → List String
  | [], .nil => []
  | _ :: _, .cons nm _ rest => nm :: rest.names

end Exprs

end Tabulean
