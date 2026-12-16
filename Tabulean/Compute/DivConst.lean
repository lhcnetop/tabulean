import Tabulean.Compute.TwoCols
import Tabulean.Compute.FloorDiv

/-! # Divisão por um literal, com multiplicação

A divisão inteira é a conta mais cara da CPU. Quando o divisor `y` é o mesmo em todas as linhas, `|x| / |y|` é
`(|x| * m) >>> k`, com `m` e `k` calculados uma vez (`magic`). Vale para `|x| ≤ 2 ^ 31`: todo `int32`, e as colunas `int64` só com valores
desse tamanho; nas outras fica a divisão comum. A prova não depende de como `m` e `k` foram escolhidos: `magic` confere a condição que ela
pede e, se ela falhar, o kernel volta a ser o de antes.

As contas não têm desvio: com sinais misturados, a CPU erra a previsão em metade das linhas, e isso custa mais do que a divisão. -/

namespace Tabulean

theorem mul_shift_eq_div {x d m k : Nat} (hd : 0 < d) (hk : 31 ≤ k) (hx : x ≤ 2 ^ 31) (h1 : 2 ^ k ≤ d * m)
    (h2 : d * m < 2 ^ k + 2 ^ (k - 31)) : x * m / 2 ^ k = x / d := by
  have he : 2 ^ k = 2 ^ 31 * 2 ^ (k - 31) := by rw [← Nat.pow_add]; congr 1; omega
  have e0 : 0 < 2 ^ (k - 31) := Nat.pow_pos (by omega)
  generalize 2 ^ (k - 31) = e at *
  generalize 2 ^ k = K at *
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc x / d * K ≤ x / d * (d * m) := Nat.mul_le_mul_left _ h1
      _ = x / d * d * m := (Nat.mul_assoc ..).symm
      _ ≤ x * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
  · have hq : x + 1 ≤ (x / d + 1) * d := by
      have := Nat.div_add_mod x d
      have := Nat.mod_lt x hd
      rw [Nat.add_mul, Nat.mul_comm (x / d) d]; omega
    have a1 : x * (d * m) ≤ x * (K + (e - 1)) := Nat.mul_le_mul_left _ (by omega)
    have a2 : x * (e - 1) ≤ 2 ^ 31 * (e - 1) := Nat.mul_le_mul_right _ hx
    have a3 : 2 ^ 31 * (e - 1) < K := by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have a4 : (x + 1) * K ≤ (x / d + 1) * d * K := Nat.mul_le_mul_right _ hq
    refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    calc d * (x * m) = x * (d * m) := Nat.mul_left_comm ..
      _ ≤ x * K + x * (e - 1) := by rw [← Nat.mul_add]; exact a1
      _ < (x + 1) * K := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ (x / d + 1) * d * K := a4
      _ = d * ((x / d + 1) * K) := by rw [Nat.mul_comm (x / d + 1) d, Nat.mul_assoc]

/-- O bit de sinal, como `0` ou `1`. É feito com deslocamento porque o `0` de `x < 0`, por ser `Int64`, seria lido da memória a cada linha. -/
@[inline] def sgn (x : Int64) : UInt64 := x.toUInt64 >>> 63

/-- `-u` se `s = 1`, e `u` se `s = 0`, sem desvio. -/
@[inline] def negS (s u : UInt64) : UInt64 := (u ^^^ (0 - s)) + s

/-- `|x|`, que cabe em `UInt64` mesmo em `minValue`. -/
@[inline] def absU (x : Int64) : UInt64 := negS (sgn x) x.toUInt64

theorem toInt_cond (x : Int64) : x.toInt = if 2 * x.toUInt64.toNat < 2 ^ 64 then (x.toUInt64.toNat : Int) else (x.toUInt64.toNat : Int) - 2 ^ 64 :=
  BitVec.toInt_eq_toNat_cond x.toBitVec

theorem sgn_eq (x : Int64) : sgn x = (decide (x < 0)).toUInt64 := by
  have e := toInt_cond x
  have h3 := x.toUInt64.toNat_lt
  apply UInt64.toNat_inj.mp
  have : (sgn x).toNat = x.toUInt64.toNat / 2 ^ 63 := by
    unfold sgn; rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [this]
  by_cases h : x < 0 <;> simp only [h, decide_true, decide_false] <;> rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
  · show _ = 1; split at e <;> omega
  · show _ = 0; split at e <;> omega

theorem negS_eq (b : Bool) (u : UInt64) : negS b.toUInt64 u = if b then 0 - u else u := by
  cases b
  · show (u ^^^ (0 - 0)) + 0 = u
    simp
  · show (u ^^^ (0 - 1)) + 1 = 0 - u
    apply UInt64.toBitVec_inj.mp
    show (u.toBitVec ^^^ (0#64 - 1#64)) + 1#64 = 0#64 - u.toBitVec
    rw [show (0#64 - 1#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.zero_sub, BitVec.neg_eq_not_add]

theorem toNat_absU (x : Int64) : (absU x).toNat = x.toInt.natAbs := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have e := toInt_cond x
  have h3 := x.toUInt64.toNat_lt
  unfold absU
  rw [sgn_eq, negS_eq]
  by_cases h : x < 0 <;> simp only [h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;>
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
  · rw [UInt64.toNat_sub]; simp only [UInt64.toNat_zero]; split at e <;> omega
  · split at e <;> omega

/-- `m` e `k` que servem para dividir por `y`. -/
structure Magic (y : Int64) where
  m : UInt64
  k : UInt64
  pos : 0 < y.toInt.natAbs
  hk : 31 ≤ k.toNat ∧ k.toNat < 64
  hm : m.toNat < 2 ^ 33
  h1 : 2 ^ k.toNat ≤ y.toInt.natAbs * m.toNat
  h2 : y.toInt.natAbs * m.toNat < 2 ^ k.toNat + 2 ^ (k.toNat - 31)

/-- Procura `m` e `k` para `y`; só devolve os que passam nas condições. -/
def magic (y : Int64) : Option (Magic y) :=
  let d := y.toInt.natAbs
  if hd : 0 < d ∧ d ≤ 2 ^ 31 then
    let k := 31 + (if 2 ^ d.log2 = d then d.log2 else d.log2 + 1)
    let m := (2 ^ k + d - 1) / d
    let ku := UInt64.ofNat k
    let mu := UInt64.ofNat m
    if h : (31 ≤ ku.toNat ∧ ku.toNat < 64) ∧ mu.toNat < 2 ^ 33 ∧ 2 ^ ku.toNat ≤ d * mu.toNat ∧ d * mu.toNat < 2 ^ ku.toNat + 2 ^ (ku.toNat - 31) then
      some ⟨mu, ku, hd.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    else none
  else none

/-- `x / y` para `|x| ≤ 2 ^ 31`, com `ns = sgn y`. -/
@[inline] def mulDiv (m k ns : UInt64) (x : Int64) : Int64 := (negS (sgn x ^^^ ns) ((absU x * m) >>> k)).toInt64

theorem tdiv_natAbs (a b : Int) :
    a.tdiv b = if (decide (a < 0)) != (decide (b < 0)) then -((a.natAbs / b.natAbs : Nat) : Int) else ((a.natAbs / b.natAbs : Nat) : Int) := by
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb <;>
    generalize a.natAbs = p at * <;> generalize b.natAbs = q at * <;> subst ha <;> subst hb
  all_goals
    simp only [Int.tdiv_neg, Int.neg_tdiv, Int.neg_neg, ← Int.ofNat_tdiv]
    by_cases h1 : p = 0 <;> by_cases h2 : q = 0 <;> simp_all <;> omega

theorem mulDiv_eq {y : Int64} (M : Magic y) (x : Int64) (hx : x.toInt.natAbs ≤ 2 ^ 31) :
    mulDiv M.m M.k (sgn y) x = x / y := by
  have hq : x / y = Int64.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int64.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int64.ofInt_toInt, Int64.ofInt_toInt]
  have hn : ((absU x * M.m) >>> M.k).toNat = x.toInt.natAbs / y.toInt.natAbs := by
    have hlt : x.toInt.natAbs * M.m.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) (by have := M.hm; omega)
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, toNat_absU, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt M.hk.2, Nat.shiftRight_eq_div_pow]
    exact mul_shift_eq_div M.pos M.hk.1 hx M.h1 M.h2
  have ho : ∀ u : UInt64, Int64.ofInt (u.toNat : Int) = u.toInt64 := fun u => by
    apply Int64.toBitVec_inj.mp
    show BitVec.ofInt 64 (u.toNat : Int) = u.toBitVec
    rw [BitVec.ofInt_natCast]; exact BitVec.eq_of_toNat_eq (by simp)
  rw [hq, tdiv_natAbs, ← hn]
  unfold mulDiv
  rw [sgn_eq, sgn_eq, show ∀ a b : Bool, a.toUInt64 ^^^ b.toUInt64 = (a != b).toUInt64 from fun a b => by cases a <;> cases b <;> rfl, negS_eq]
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · rw [Int64.ofInt_neg, ho, ← Int64.zero_sub]; rfl
  · exact (ho _).symm

theorem mod_eq_sub_div (x y : Int64) : x % y = x - x / y * y := by
  have hq : x / y = Int64.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int64.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int64.ofInt_toInt, Int64.ofInt_toInt]
  have hr : x % y = Int64.ofInt (x.toInt.tmod y.toInt) := by rw [← Int64.toInt_mod, Int64.ofInt_toInt]
  rw [hr, hq, Int.tmod_def, Int64.ofInt_sub, Int64.ofInt_mul, Int64.ofInt_toInt, Int64.ofInt_toInt, Int64.mul_comm y]

/-- A linha está fora do alcance da multiplicação? -/
@[inline] def foraC (x : Int64) : Bool := 0x100000000 < x.toUInt64 + 0x80000000

theorem mulDiv_of_foraC {y : Int64} (M : Magic y) (x : Int64) (h : foraC x = false) : mulDiv M.m M.k (sgn y) x = x / y :=
  mulDiv_eq M x (by
    have e := toInt_cond x
    have h3 := x.toUInt64.toNat_lt
    have h := Nat.not_lt.mp fun h' => of_decide_eq_false h (UInt64.lt_iff_toNat_lt.mpr h')
    rw [UInt64.toNat_add] at h
    have h : (x.toUInt64.toNat + 2 ^ 31) % 2 ^ 64 ≤ 2 ^ 32 := h
    split at e <;> omega)

/-! ## `int32` -/

theorem natAbs_toInt32 (x : Int32) : x.toInt64.toInt.natAbs ≤ 2 ^ 31 := by
  have h1 := x.minValue_le_toInt
  have h2 := x.toInt_le
  rw [Int32.toInt_toInt64]
  have e1 : Int32.minValue.toInt = -2 ^ 31 := rfl
  have e2 : Int32.maxValue.toInt = 2 ^ 31 - 1 := rfl
  omega

/-- `x / y` de `int32`: a conta toda em 64 bits, sem desvio. -/
@[inline] def divC32 (m k ns : UInt64) (x : Int32) : Int32 := (mulDiv m k ns x.toInt64).toInt32

theorem divC32_eq {y : Int32} (M : Magic y.toInt64) (x : Int32) : divC32 M.m M.k (sgn y.toInt64) x = x / y := by
  have h64 : x.toInt64 / y.toInt64 = Int64.ofInt (x.toInt.tdiv y.toInt) := by
    rw [← Int32.toInt_toInt64 x, ← Int32.toInt_toInt64 y, Int64.ofInt_tdiv x.toInt64.minValue_le_toInt x.toInt64.toInt_le
      y.toInt64.minValue_le_toInt y.toInt64.toInt_le, Int64.ofInt_toInt, Int64.ofInt_toInt]
  have h32 : x / y = Int32.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int32.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int32.ofInt_toInt, Int32.ofInt_toInt]
  unfold divC32
  rw [mulDiv_eq M _ (natAbs_toInt32 x), h64, Int64.toInt32_ofInt, h32]

theorem mod_eq_sub_div32 (x y : Int32) : x % y = x - x / y * y := by
  have hq : x / y = Int32.ofInt (x.toInt.tdiv y.toInt) := by
    rw [Int32.ofInt_tdiv x.minValue_le_toInt x.toInt_le y.minValue_le_toInt y.toInt_le, Int32.ofInt_toInt, Int32.ofInt_toInt]
  have hr : x % y = Int32.ofInt (x.toInt.tmod y.toInt) := by rw [← Int32.toInt_mod, Int32.ofInt_toInt]
  rw [hr, hq, Int.tmod_def, Int32.ofInt_sub, Int32.ofInt_mul, Int32.ofInt_toInt, Int32.ofInt_toInt, Int32.mul_comm y]

/-! ## Arredondar para baixo, a partir do quociente -/

/-- `1` se falta arredondar para baixo, com `r` o resto: `floorAdj` só com `UInt64`. -/
@[inline] def adjU (r sx ns : UInt64) : UInt64 := (r != 0).toUInt64 &&& (sx ^^^ ns)

theorem adjU_eq (r x y : Int64) : adjU r.toUInt64 (sgn x) (sgn y) = (floorAdj (r != 0) (x < 0) (y < 0)).toUInt64 := by
  have : (r.toUInt64 != 0) = (r != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    exact not_congr ⟨fun h => (congrArg UInt64.toInt64 h : r = 0), fun h => congrArg Int64.toUInt64 h⟩
  unfold adjU floorAdj
  rw [this, sgn_eq, sgn_eq]
  cases (r != 0) <;> cases decide (x < 0) <;> cases decide (y < 0) <;> rfl

/-- `floorDivI64` e `floorModI64` com o quociente `q = x / y` já feito; `ns = sgn y`. -/
@[inline] def floorDivQ64 (y : Int64) (ns : UInt64) (q x : Int64) : Int64 := q - (adjU (x - q * y).toUInt64 (sgn x) ns).toInt64
@[inline] def floorModQ64 (y : Int64) (ns : UInt64) (q x : Int64) : Int64 :=
  let r := x - q * y
  r + y * (adjU r.toUInt64 (sgn x) ns).toInt64

theorem floorDivQ64_eq (x y : Int64) : floorDivQ64 y (sgn y) (x / y) x = floorDivI64 x y := by
  unfold floorDivQ64 floorDivI64; rw [← mod_eq_sub_div, adjU_eq]
theorem floorModQ64_eq (x y : Int64) : floorModQ64 y (sgn y) (x / y) x = floorModI64 x y := by
  unfold floorModQ64 floorModI64; simp only [← mod_eq_sub_div, adjU_eq]

/-- As de `int32`, com o resto e os sinais em 64 bits. -/
@[inline] def floorDivQ32 (y : Int32) (ns : UInt64) (q x : Int32) : Int32 :=
  q - (adjU (x - q * y).toInt64.toUInt64 (sgn x.toInt64) ns).toUInt32.toInt32
@[inline] def floorModQ32 (y : Int32) (ns : UInt64) (q x : Int32) : Int32 :=
  let r := x - q * y
  r + y * (adjU r.toInt64.toUInt64 (sgn x.toInt64) ns).toUInt32.toInt32

theorem lt_zero32 (x : Int32) : decide (x.toInt64 < 0) = decide (x < 0) := by
  simp only [Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt, Int32.toInt_toInt64, Int32.toInt_zero, Int64.toInt_zero]

theorem adjU_eq32 (r x y : Int32) : (adjU r.toInt64.toUInt64 (sgn x.toInt64) (sgn y.toInt64)).toUInt32 = floorAdj (r != 0) (x < 0) (y < 0) := by
  have : (r.toInt64 != 0) = (r != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, ← Int64.toInt_inj, ← Int32.toInt_inj, Int32.toInt_toInt64, Int32.toInt_zero, Int64.toInt_zero]
  rw [adjU_eq, this, lt_zero32, lt_zero32]
  exact UInt32.toUInt32_toUInt64 _

theorem floorDivQ32_eq (x y : Int32) : floorDivQ32 y (sgn y.toInt64) (x / y) x = floorDivI32 x y := by
  unfold floorDivQ32 floorDivI32; rw [← mod_eq_sub_div32, adjU_eq32]
theorem floorModQ32_eq (x y : Int32) : floorModQ32 y (sgn y.toInt64) (x / y) x = floorModI32 x y := by
  unfold floorModQ32 floorModI32; simp only [← mod_eq_sub_div32, adjU_eq32]

theorem Magic.ne {y : Int64} (M : Magic y) : (y == 0) = false := by
  have := M.pos
  refine beq_eq_false_iff_ne.mpr fun e => ?_
  subst e
  exact absurd this (by decide)

theorem Magic.ne32 {y : Int32} (M : Magic y.toInt64) : (y == 0) = false := by
  have := M.pos
  refine beq_eq_false_iff_ne.mpr fun e => ?_
  subst e
  exact absurd this (by decide)

/-! ## O kernel -/

/-- `K`, com um laço próprio para coluna e literal: `prep` calcula o que depende só do literal, uma vez, e `laco` é o laço, igual ao de `g`.
Se alguma linha está `fora`, a coluna inteira vai por `K`. -/
@[inline] def Kern2.litP {t u v : DType} {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) {P : u.Val → Type} (prep : (y : u.Val) → Option (P y))
    (fora : t.Val → Bool) (g : (y : u.Val) → P y → t.Val → v.Val) (e : ∀ y p x, fora x = false → f x y = some (g y p x))
    (laco : (y : u.Val) → P y → (N : Nat) → t.Store N → (q n : Nat) → 8 * q + n ≤ N → N * 8 < USize.size → v.Store n)
    (el : ∀ y p N d q n hc h, laco y p N d q n hc h =
      v.buildIx n (fun k hk => g y p (t.loadOff d (8 * q) (USize.ofNat (8 * q)) rfl k (by omega))) (by omega)) : Kern2 f where
  run {n} h a b := match a, b with
    | .win (N := N) c q hc, .lit (some y) => match prep y with
      | some p =>
        let o := USize.ofNat (8 * q)
        if hN : N * 8 < USize.size then
          if noneFrom (USize.ofNat n) (toNat_ofNat_lt (by omega)) (fun k hk => fora (t.loadOff c.data (8 * q) o rfl k (by omega))) 0 then
            { data := laco y p N c.data q n hc hN, valid := winValid c.valid q n hc }
          else K.run h (.win c q hc) (.lit (some y))
        else K.run h (.win c q hc) (.lit (some y))
      | none => K.run h (.win c q hc) (.lit (some y))
    | a, b => K.run h a b
  ok {n} h a b i := by
    split
    · rename_i N c q hc y
      split
      · rename_i p _
        simp only
        split
        · split
          · rename_i hf
            have hx := noneFrom_spec (fun i => fora (t.load c.data ⟨8 * q + i.val, by omega⟩)) (fun k hk => by rw [DType.loadOff_eq]) 0 hf i (Nat.zero_le _)
            rw [Opd.get_win, Column.get_eq_vget]
            simp only [Opd.get, el]
            rw [DType.load_buildIx (g := fun i => g y p (t.load c.data ⟨8 * q + i.val, by omega⟩)), v.canon_id]
            · cases vget (winValid c.valid q n hc) i
              · rfl
              · exact (e y p _ hx).symm
            · intro k hk; simp only [DType.loadOff_eq]
          · exact K.ok h _ _ i
        · exact K.ok h _ _ i
      · exact K.ok h _ _ i
    · exact K.ok h a b i

/-- O laço de `int64`. Uma função à parte, com `m`, `k` e os sinais soltos: dentro do laço, eles seriam lidos de um objeto a cada linha. -/
@[specialize] def lacoDiv64 (G : Int64 → UInt64 → Int64 → Int64 → Int64) (y : Int64) (m k ns : UInt64) (N : Nat) (d : Buf UInt64 N) (q n : Nat)
    (hc : 8 * q + n ≤ N) (h : N * 8 < USize.size) : DType.Store .int64 n :=
  let o := USize.ofNat (8 * q)
  DType.buildIx .int64 n (fun j hj => let x : Int64 := DType.loadOff .int64 d (8 * q) o rfl j (by omega); G y ns (mulDiv m k ns x) x) (by omega)

@[specialize] def lacoDiv32 (G : Int32 → UInt64 → Int32 → Int32 → Int32) (y : Int32) (m k ns : UInt64) (N : Nat) (d : Buf UInt32 N) (q n : Nat)
    (hc : 8 * q + n ≤ N) (h : N * 8 < USize.size) : DType.Store .int32 n :=
  let o := USize.ofNat (8 * q)
  DType.buildIx .int32 n (fun j hj => let x : Int32 := DType.loadOff .int32 d (8 * q) o rfl j (by omega); G y ns (divC32 m k ns x) x) (by omega)

/-- `K`, a conta `h x y` com nulo no divisor zero, com um laço próprio para literal: `h` refeita a partir do quociente (`G`). -/
@[inline] def Kern2.divLit64 {h : Int64 → Int64 → Int64} (K : Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (h x y))
    (G : Int64 → UInt64 → Int64 → Int64 → Int64) (e : ∀ x y, G y (sgn y) (x / y) x = h x y) :
    Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (h x y) :=
  K.litP (P := Magic) magic foraC (fun y M x => G y (sgn y) (mulDiv M.m M.k (sgn y) x) x)
    (fun y M x hx => by
      show (if (y == 0) = true then none else some (h x y)) = some (G y (sgn y) (mulDiv M.m M.k (sgn y) x) x)
      rw [M.ne, mulDiv_of_foraC M x hx, e]; rfl)
    (fun y M N d q n hc h => lacoDiv64 G y M.m M.k (sgn y) N d q n hc h) (fun _ _ _ _ _ _ _ _ => rfl)

@[inline] def Kern2.divLit32 {h : Int32 → Int32 → Int32} (K : Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (h x y))
    (G : Int32 → UInt64 → Int32 → Int32 → Int32) (e : ∀ x y, G y (sgn y.toInt64) (x / y) x = h x y) :
    Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (h x y) :=
  K.litP (P := fun y : Int32 => Magic y.toInt64) (fun y => magic y.toInt64) (fun _ => false)
    (fun y M x => G y (sgn y.toInt64) (divC32 M.m M.k (sgn y.toInt64) x) x)
    (fun y M x _ => by
      show (if (y == 0) = true then none else some (h x y)) = some (G y (sgn y.toInt64) (divC32 M.m M.k (sgn y.toInt64) x) x)
      rw [M.ne32, divC32_eq, e]; rfl)
    (fun y M N d q n hc h => lacoDiv32 G y M.m M.k (sgn y.toInt64) N d q n hc h) (fun _ _ _ _ _ _ _ _ => rfl)

/-! ## Os kernels de `IntT`

São definições, e não campos escritos dentro da `instance`: ali o compilador não especializa os laços, e quem recebe a `instance` pronta,
como `Tabulean.Dyn`, passaria por uma chamada indireta em cada linha. -/

def tdivK32 : Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (x / y) :=
  (Kern2.guardR (t := .int32) (u := .int32) (v := .int32) (· == 0) (· / ·)).divLit32 (fun _ _ q _ => q) (fun _ _ => rfl)

def tmodK32 : Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (x % y) :=
  (Kern2.guardR (t := .int32) (u := .int32) (v := .int32) (· == 0) (· % ·)).divLit32 (fun y _ q x => x - q * y) (fun x y => (mod_eq_sub_div32 x y).symm)

def floorDivK32 : Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (floorDivI32 x y) :=
  (Kern2.guardR (t := .int32) (u := .int32) (v := .int32) (· == 0) floorDivI32).divLit32 floorDivQ32 floorDivQ32_eq

def floorModK32 : Kern2 (t := .int32) (u := .int32) (v := .int32) fun x y => if y == 0 then none else some (floorModI32 x y) :=
  (Kern2.guardR (t := .int32) (u := .int32) (v := .int32) (· == 0) floorModI32).divLit32 floorModQ32 floorModQ32_eq

def tdivK64 : Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (x / y) :=
  (Kern2.guardR (t := .int64) (u := .int64) (v := .int64) (· == 0) (· / ·)).divLit64 (fun _ _ q _ => q) (fun _ _ => rfl)

def tmodK64 : Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (x % y) :=
  (Kern2.guardR (t := .int64) (u := .int64) (v := .int64) (· == 0) (· % ·)).divLit64 (fun y _ q x => x - q * y) (fun x y => (mod_eq_sub_div x y).symm)

def floorDivK64 : Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (floorDivI64 x y) :=
  (Kern2.guardR (t := .int64) (u := .int64) (v := .int64) (· == 0) floorDivI64).divLit64 floorDivQ64 floorDivQ64_eq

def floorModK64 : Kern2 (t := .int64) (u := .int64) (v := .int64) fun x y => if y == 0 then none else some (floorModI64 x y) :=
  (Kern2.guardR (t := .int64) (u := .int64) (v := .int64) (· == 0) floorModI64).divLit64 floorModQ64 floorModQ64_eq

end Tabulean
