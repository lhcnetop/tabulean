/-! # `ceil`, `floor` e `truncate` de `float64` nos bits

`Float.ceil` e `Float.floor` do Lean são opacas: nenhum teorema diz o que devolvem, e cada chamada converte os bits em `Float` e de volta.
Aqui as contas são feitas com inteiros, nos bits guardados. O significado está em `Proof/CeilBits.lean` (`ceilF_spec`, `floorF_spec`,
`truncF_spec`). -/

namespace Tabulean.CeilBits

/-- O campo do expoente. -/
@[inline] def expo (b : UInt64) : UInt64 := (b >>> 52) &&& 0x7FF

/-- Os bits depois da vírgula, para expoentes de 1023 a 1074. -/
@[inline] def frac (b e : UInt64) : UInt64 := b &&& ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023))

/-- `ceil` nos bits. A partir de `2^52` todo valor é inteiro; infinitos e `NaN` também ficam como estão. Abaixo de 1, o resultado é um
zero ou 1. No meio, a fração é cortada e, nos positivos, soma-se 1. -/
@[inline] def ceilB (b : UInt64) : UInt64 :=
  let e := expo b
  if 1075 ≤ e then b
  else if e < 1023 then (if 0x8000000000000000 ≤ b then 0x8000000000000000 else if b = 0 then 0 else 0x3FF0000000000000)
  else
    let r := frac b e
    if r = 0 then b
    else if 0x8000000000000000 ≤ b then b - r
    else b - r + ((0x000FFFFFFFFFFFFF : UInt64) >>> (e - 1023)) + 1

/-- `floor` nos bits: `-ceil(-x)`. -/
@[inline] def floorB (b : UInt64) : UInt64 := ceilB (b ^^^ 0x8000000000000000) ^^^ 0x8000000000000000

/-- `truncate` nos bits, na direção do zero. -/
@[inline] def truncB (b : UInt64) : UInt64 := if 0x8000000000000000 ≤ b then ceilB b else floorB b

/-- `ceil` de um `Float`, pela conta nos bits. -/
@[inline] def ceilF (x : Float) : Float := Float.ofBits (ceilB x.toBits)
/-- `floor` de um `Float`, pela conta nos bits. -/
@[inline] def floorF (x : Float) : Float := Float.ofBits (floorB x.toBits)
/-- `truncate` de um `Float`, pela conta nos bits. -/
@[inline] def truncF (x : Float) : Float := Float.ofBits (truncB x.toBits)

end Tabulean.CeilBits
