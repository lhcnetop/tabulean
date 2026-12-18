import Tabulean.Api.AggCore
import Tabulean.DecArith

/-! # Contas com decimais

`+`, `-` e `*` entre dois decimais (`decimal` ou `decimal128`, de escalas quaisquer) dão um `decimal128 38 s`, com `s` a maior das duas
escalas, como no polars; `sum` dá `decimal128 38 s` na escala da coluna. As contas são as de `DecArith`, sobre `Int`, e os teoremas de
lá dizem o valor do resultado:

* `+` e `-` são exatos (`eval_add`, `add_exact`);
* `*` dá o produto exato levado à maior das escalas, arredondado para o mais próximo e, no meio de dois, para o par (`mul_round`);
* um resultado com mais de 38 dígitos é nulo (`add_eq_none`); no pacote Python é erro, como no polars.

O `cast` entre decimais muda a escala do mesmo jeito (para cima sem perda, para baixo arredondando metade para o par) e dá nulo se o
valor não cabe na precisão de destino; para inteiros corta a fração na direção do zero; de inteiros e de floats faz o caminho de volta. -/

namespace Tabulean

/-- Tipos decimais: `decimal p s` (64 bits) e `decimal128 p s` (128 bits). O valor `x` vale `units x · 10⁻ˢ`. -/
class DecT (t : DType) where
  prec : Nat
  scale : Nat
  scale_le : scale ≤ 38
  units : t.Val → Int
  /-- O valor com essas unidades, se tem no máximo `prec` dígitos. -/
  ofUnits? : Int → Option t.Val
  ofUnits?_spec : ∀ {n : Int} {x : t.Val}, ofUnits? n = some x → units x = n

instance {p s ok} : DecT (.decimal p s ok) where
  prec := p
  scale := s
  scale_le := by have := ok.2.1; have := ok.2.2; omega
  units (x : Decimal p s ok) := x.units.toInt
  ofUnits? n := Decimal.ofUnits? p s n ok
  ofUnits?_spec h := (Decimal.ofUnits?_eq_some.1 h).1

instance {p s ok} : DecT (.decimal128 p s ok) where
  prec := p
  scale := s
  scale_le := by have := ok.2.1; have := ok.2.2; omega
  units (x : Decimal128 p s ok) := x.toInt
  ofUnits? n := Decimal128.ofUnits? p s n ok
  ofUnits?_spec h := (Decimal128.ofUnits?_eq_some.1 h).1

theorem Decimal128.ok38 {s : Nat} (h : s ≤ 38) : Decimal128.Ok 38 s := ⟨by decide, Nat.le_refl _, h⟩

/-- `decimal128 38 s`, o tipo dos resultados. -/
abbrev Dec38 (s : Nat) (h : s ≤ 38) : DType := .decimal128 38 s (Decimal128.ok38 h)

namespace DecT
variable {t u : DType} [DecT t] [DecT u]

/-- A maior das duas escalas. -/
abbrev maxScale (t u : DType) [DecT t] [DecT u] : Nat := max (scale t) (scale u)

theorem maxScale_le : maxScale t u ≤ 38 := Nat.max_le.2 ⟨scale_le, scale_le⟩

/-- O tipo de `a + b`, `a - b` e `a * b`. -/
abbrev Res (t u : DType) [DecT t] [DecT u] : DType := Dec38 (maxScale t u) maxScale_le

/-- O decimal de 38 dígitos com essas unidades (já conferidas por `DecArith.fit`). -/
@[inline] def mk38 {s : Nat} {h : s ≤ 38} (n : Int) : (Dec38 s h).Val := (⟨I128.ofInt n⟩ : Decimal128 38 s (Decimal128.ok38 h))

theorem units_mk38 {s : Nat} {h : s ≤ 38} {n : Int} (hn : -DecArith.lim < n ∧ n < DecArith.lim) :
    units (mk38 (s := s) (h := h) n) = n := by
  show (I128.ofInt n).toInt = n
  rw [DecArith.lim_eq] at hn
  exact I128.toInt_ofInt (by omega) (by omega)

/-- `x + y`, na maior das escalas; `none` se passa de 38 dígitos. -/
@[inline] def addF (x : t.Val) (y : u.Val) : Option (Res t u).Val :=
  (DecArith.add (units x) (scale t) (units y) (scale u)).map mk38

@[inline] def subF (x : t.Val) (y : u.Val) : Option (Res t u).Val :=
  (DecArith.sub (units x) (scale t) (units y) (scale u)).map mk38

@[inline] def mulF (x : t.Val) (y : u.Val) : Option (Res t u).Val :=
  (DecArith.mul (units x) (scale t) (units y) (scale u)).map mk38

theorem map_mk38 {s : Nat} {h : s ≤ 38} {o : Option Int} {z : (Dec38 s h).Val}
    (hf : ∀ r, o = some r → -DecArith.lim < r ∧ r < DecArith.lim) (e : o.map mk38 = some z) : ∃ r, o = some r ∧ units z = r := by
  cases ho : o with
  | none => rw [ho] at e; cases e
  | some r =>
    rw [ho] at e; cases e
    exact ⟨r, rfl, units_mk38 (hf r ho)⟩

/-- **A soma é exata.** Nas escalas `sa` de `x`, `sb` de `y` e `s = max sa sb` de `z`: `z · 10⁻ˢ = x · 10⁻ˢᵃ + y · 10⁻ˢᵇ`, escrito sem
divisão. -/
theorem add_exact {x : t.Val} {y : u.Val} {z : (Res t u).Val} (h : addF x y = some z) :
    units z * 10 ^ scale t * 10 ^ scale u = (units x * 10 ^ scale u + units y * 10 ^ scale t) * 10 ^ maxScale t u := by
  obtain ⟨r, hr, e⟩ := map_mk38 (fun r e => by obtain ⟨h1, h2⟩ := DecArith.fit_eq_some.1 e; rw [h1]; exact h2) h
  rw [e]; exact (DecArith.add_spec hr).1

theorem sub_exact {x : t.Val} {y : u.Val} {z : (Res t u).Val} (h : subF x y = some z) :
    units z * 10 ^ scale t * 10 ^ scale u = (units x * 10 ^ scale u - units y * 10 ^ scale t) * 10 ^ maxScale t u := by
  obtain ⟨r, hr, e⟩ := map_mk38 (fun r e => by obtain ⟨h1, h2⟩ := DecArith.fit_eq_some.1 e; rw [h1]; exact h2) h
  rw [e]; exact (DecArith.sub_spec hr).1

/-- **O produto arredonda para o mais próximo, e no meio de dois, para o par.** Com `m = 10^(min sa sb)`, as casas que sobram:
`z` é o inteiro mais próximo de `x·y / m`, e num empate é par. -/
theorem mul_round {x : t.Val} {y : u.Val} {z : (Res t u).Val} (h : mulF x y = some z) :
    let m : Int := 10 ^ min (scale t) (scale u);
    -m ≤ 2 * (units x * units y - units z * m) ∧ 2 * (units x * units y - units z * m) ≤ m ∧
    ((2 * (units x * units y - units z * m) = m ∨ 2 * (units x * units y - units z * m) = -m) → units z % 2 = 0) := by
  obtain ⟨r, hr, e⟩ := map_mk38 (fun r e => by obtain ⟨h1, h2⟩ := DecArith.fit_eq_some.1 e; rw [h1]; exact h2) h
  rw [e, (DecArith.mul_spec hr).1]; exact DecArith.roundDiv_spec _ _ (Int.pow_pos (by decide))

/-- Sem casas para cortar (um dos dois tem escala 0), o produto é exato. -/
theorem mul_exact {x : t.Val} {y : u.Val} {z : (Res t u).Val} (h0 : min (scale t) (scale u) = 0) (h : mulF x y = some z) :
    units z = units x * units y := by
  obtain ⟨r, hr, e⟩ := map_mk38 (fun r e => by obtain ⟨h1, h2⟩ := DecArith.fit_eq_some.1 e; rw [h1]; exact h2) h
  rw [e]; exact DecArith.mul_exact h0 hr

/-- `addF` é nulo exatamente quando a soma exata passa de 38 dígitos. -/
theorem addF_eq_none {x : t.Val} {y : u.Val} : addF x y = none ↔
    ¬ (-DecArith.lim < units x * 10 ^ (maxScale t u - scale t) + units y * 10 ^ (maxScale t u - scale u) ∧
      units x * 10 ^ (maxScale t u - scale t) + units y * 10 ^ (maxScale t u - scale u) < DecArith.lim) := by
  unfold addF; rw [Option.map_eq_none_iff]; exact DecArith.fit_eq_none

/-- A soma de uma lista, na escala de `t`, com 38 dígitos. Exata: só o total precisa caber. -/
@[inline] def sumF (vs : List (Option t.Val)) : Option (Dec38 (scale t) scale_le).Val :=
  (DecArith.sum (vs.filterMap fun v => v.map units)).map mk38

theorem sum_exact {vs : List (Option t.Val)} {z : (Dec38 (scale t) scale_le).Val} (h : sumF vs = some z) :
    units z = (vs.filterMap fun v => v.map units).sum := by
  obtain ⟨r, hr, e⟩ := map_mk38 (fun r e => (DecArith.sum_spec e).2) h
  rw [e]; exact (DecArith.sum_spec hr).1

/-- A mudança de escala (e de largura) de `cast`: nulo se não cabe em `prec u` dígitos. -/
@[inline] def castF (x : t.Val) : Option u.Val := ofUnits? (DecArith.rescale (units x) (scale t) (scale u))

theorem cast_up {x : t.Val} {y : u.Val} (hs : scale t ≤ scale u) (h : castF x = some y) :
    units y * 10 ^ scale t = units x * 10 ^ scale u := by
  rw [ofUnits?_spec h]; exact DecArith.rescale_up hs

theorem cast_down {x : t.Val} {y : u.Val} (hs : scale u < scale t) (h : castF x = some y) :
    units y = DecArith.roundDiv (units x) (10 ^ (scale t - scale u)) := by
  rw [ofUnits?_spec h]; exact DecArith.rescale_down hs

/-- `-x`: o mesmo tipo, sem estouro (`-x` tem os mesmos dígitos). -/
@[inline] def negF (x : t.Val) : Option t.Val := ofUnits? (-units x)
@[inline] def absF (x : t.Val) : Option t.Val := ofUnits? (units x).natAbs

/-- `x < y` e `x = y` pelos valores exatos, em escalas quaisquer. -/
@[inline] def ltF (x : t.Val) (y : u.Val) : Bool :=
  decide (units x * 10 ^ (maxScale t u - scale t) < units y * 10 ^ (maxScale t u - scale u))
@[inline] def eqF (x : t.Val) (y : u.Val) : Bool :=
  decide (units x * 10 ^ (maxScale t u - scale t) = units y * 10 ^ (maxScale t u - scale u))

end DecT

/-! ## Expressões -/

namespace Expr
variable {σ : Schema} {t u : DType} [DecT t] [DecT u]

/-- `a + b` entre decimais: `decimal128 38 s`, com `s` a maior das escalas. Exato; nulo se passa de 38 dígitos. -/
def addD (a : Expr σ t) (b : Expr σ u) : Expr σ (DecT.Res t u) := .zipK "+" DecT.addF (.slow _) a b
/-- `a - b` entre decimais, como `addD`. -/
def subD (a : Expr σ t) (b : Expr σ u) : Expr σ (DecT.Res t u) := .zipK "-" DecT.subF (.slow _) a b
/-- `a * b` entre decimais: `decimal128 38 s`, com `s` a **maior** das escalas, como no polars. As casas a mais do produto exato
(`min` das escalas) são cortadas pelo inteiro mais próximo e, no meio de dois, pelo par: com escala 2, `0.25 * 0.30 = 0.08` e
`0.05 * 0.10 = 0.00`. Para guardar todas as casas, faça antes o `cast` de um dos lados para escala 0, ou aumente a escala do outro.
Nulo se passa de 38 dígitos. -/
def mulD (a : Expr σ t) (b : Expr σ u) : Expr σ (DecT.Res t u) := .zipK "*" DecT.mulF (.slow _) a b

instance : HAdd (Expr σ t) (Expr σ u) (Expr σ (DecT.Res t u)) := ⟨addD⟩
instance : HSub (Expr σ t) (Expr σ u) (Expr σ (DecT.Res t u)) := ⟨subD⟩
instance : HMul (Expr σ t) (Expr σ u) (Expr σ (DecT.Res t u)) := ⟨mulD⟩
instance : Neg (Expr σ t) := ⟨.mapK "neg" DecT.negF (.slow _)⟩

/-- Valor absoluto de um decimal, no mesmo tipo. -/
def absD (a : Expr σ t) : Expr σ t := .mapK "abs" DecT.absF (.slow _) a

/-- Comparação entre decimais de escalas quaisquer, pelos valores exatos. -/
def ltD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK "<" (fun x y => some (DecT.ltF x y)) (.slow _) a b
def gtD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK ">" (fun x y => some (DecT.ltF y x)) (.slow _) a b
def leD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK "<=" (fun x y => some !(DecT.ltF y x)) (.slow _) a b
def geD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK ">=" (fun x y => some !(DecT.ltF x y)) (.slow _) a b
def eqD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK "==" (fun x y => some (DecT.eqF x y)) (.slow _) a b
def neD (a : Expr σ t) (b : Expr σ u) : Expr σ .bool := .zipK "!=" (fun x y => some !(DecT.eqF x y)) (.slow _) a b

theorem eval_addD (a : Expr σ t) (b : Expr σ u) (r : Row σ) :
    (a + b).eval r = match a.eval r, b.eval r with | some x, some y => DecT.addF x y | _, _ => none := by
  show lift2 _ _ _ = _; cases a.eval r <;> cases b.eval r <;> rfl

theorem eval_mulD (a : Expr σ t) (b : Expr σ u) (r : Row σ) :
    (a * b).eval r = match a.eval r, b.eval r with | some x, some y => DecT.mulF x y | _, _ => none := by
  show lift2 _ _ _ = _; cases a.eval r <;> cases b.eval r <;> rfl

end Expr

/-! ## `cast` -/

/-- Entre decimais: muda a escala (para baixo, metade para o par) e dá nulo se não cabe na precisão de destino. -/
instance (priority := mid) {t u : DType} [DecT t] [DecT u] : CastT t u := ⟨DecT.castF, .slow _⟩

/-- De decimal para inteiro: corta a fração na direção do zero; nulo fora de `[lo, hi]`. -/
@[inline, instance_reducible] def CastT.decToInt {t u : DType} [DecT t] (lo hi : Int) (g : Int → u.Val) : CastT t u :=
  let f (x : t.Val) : Option u.Val :=
    let q := DecArith.trunc (DecT.units x) (DecT.scale t)
    if lo ≤ q ∧ q ≤ hi then some (g q) else none
  ⟨f, .slow f⟩

/-- De inteiro para decimal: `n · 10ˢ` unidades, nulo se não cabe. -/
@[inline, instance_reducible] def CastT.intToDec {t u : DType} [DecT u] (w : t.Val → Int) : CastT t u :=
  let f (x : t.Val) : Option u.Val := DecT.ofUnits? (w x * 10 ^ DecT.scale u)
  ⟨f, .slow f⟩

instance {t : DType} [DecT t] : CastT t .int8 := .decToInt (-128) 127 fun q => Int8.ofInt q
instance {t : DType} [DecT t] : CastT t .int16 := .decToInt (-32768) 32767 fun q => Int16.ofInt q
instance {t : DType} [DecT t] : CastT t .int32 := .decToInt (-2147483648) 2147483647 fun q => Int32.ofInt q
instance {t : DType} [DecT t] : CastT t .int64 := .decToInt (-9223372036854775808) 9223372036854775807 fun q => Int64.ofInt q
instance {t : DType} [DecT t] : CastT t .uint8 := .decToInt 0 255 fun q => UInt8.ofInt q
instance {t : DType} [DecT t] : CastT t .uint16 := .decToInt 0 65535 fun q => UInt16.ofInt q
instance {t : DType} [DecT t] : CastT t .uint32 := .decToInt 0 4294967295 fun q => UInt32.ofInt q
instance {t : DType} [DecT t] : CastT t .uint64 := .decToInt 0 18446744073709551615 fun q => UInt64.ofInt q

instance {u : DType} [DecT u] : CastT .int8 u := .intToDec fun (x : Int8) => x.toInt
instance {u : DType} [DecT u] : CastT .int16 u := .intToDec fun (x : Int16) => x.toInt
instance {u : DType} [DecT u] : CastT .int32 u := .intToDec fun (x : Int32) => x.toInt
instance {u : DType} [DecT u] : CastT .int64 u := .intToDec fun (x : Int64) => x.toInt
instance {u : DType} [DecT u] : CastT .uint8 u := .intToDec fun (x : UInt8) => (x.toNat : Int)
instance {u : DType} [DecT u] : CastT .uint16 u := .intToDec fun (x : UInt16) => (x.toNat : Int)
instance {u : DType} [DecT u] : CastT .uint32 u := .intToDec fun (x : UInt32) => (x.toNat : Int)
instance {u : DType} [DecT u] : CastT .uint64 u := .intToDec fun (x : UInt64) => (x.toNat : Int)

/-- O decimal como `float64`: o float mais próximo de `n · 10⁻ˢ`. -/
@[inline] def DecT.toFloat {t : DType} [DecT t] (x : t.Val) : Float :=
  let n := DecT.units x
  let f := Float.ofScientific n.natAbs true (DecT.scale t)
  if n < 0 then -f else f

instance {t : DType} [DecT t] : CastT t .float64 :=
  ⟨fun x => some (DecT.toFloat x), .slow _⟩
instance {t : DType} [DecT t] : CastT t .float32 :=
  ⟨fun x => some (DecT.toFloat x).toFloat32, .slow _⟩

/-- O inteiro mais próximo de um float finito (no meio de dois, o par), exato: `x = m · 2ᵉ` com `m` inteiro de até 53 bits. -/
def Float.roundEven? (x : Float) : Option Int :=
  if x.isNaN || x.isInf then none
  else
    let (fr, e) := x.abs.frExp
    -- `fr ∈ [0.5, 1)`: `fr · 2⁵³` é inteiro
    let m : Int := (fr * 9007199254740992.0).toUInt64.toNat
    let k := e - 53
    let a : Int := if 0 ≤ k then m * 2 ^ k.toNat else DecArith.roundDiv m (2 ^ (-k).toNat)
    some (if x < 0 then -a else a)

/-- De float para decimal, como no polars: `x · 10ˢ` em float, e esse float levado ao inteiro mais próximo (no meio, o par).
`NaN`, infinitos e o que não cabe dão nulo. -/
@[inline] def DecT.ofFloat? {u : DType} [DecT u] (x : Float) : Option u.Val :=
  (Float.roundEven? (x * Float.ofScientific 1 false (DecT.scale u))).bind DecT.ofUnits?

instance {u : DType} [DecT u] : CastT .float64 u := ⟨DecT.ofFloat?, .slow _⟩
instance {u : DType} [DecT u] : CastT .float32 u := ⟨fun x => DecT.ofFloat? x.toFloat, .slow _⟩

/-! ## `sum` -/

instance {t : DType} [DecT t] : SumAgg t (Dec38 (DecT.scale t) DecT.scale_le) :=
  ⟨fun e => { name := "sum", e, f := fun vs => DecT.sumF (vs.map (·.1)) }⟩

end Tabulean
