import Tabulean.Compute.Sort
import Tabulean.Compute.Agg

/-! Peças dos agrupamentos por hash: a mistura dos bits da chave, a tabela aberta (sondagem linear) em
`ByteArray` e a faixa das chaves. Quem agrupa é `GroupAgg.lean` e `GroupFind.lean`. -/

namespace Tabulean
open Raw

namespace Hash

@[inline] def mix (k : UInt64) : UInt64 :=
  let h := k * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 32)

/-- Slot onde está a chave `k`, ou o primeiro slot vazio. -/
def probe (slots keys : ByteArray) (k : UInt64) (h mask : USize) : Nat → USize
  | 0 => h
  | fuel + 1 =>
    let s := rd32 slots h
    if s == 0 then h
    else if rd64 keys (s.toUSize - 1) == k then h
    else probe slots keys k ((h + 1) &&& mask) mask fuel

/-- Reinsere os grupos `[g, ng)` numa tabela nova, exceto `skip` (o grupo nulo, que não
pode entrar na tabela: sua chave `0` colidiria com uma chave válida de bits `0`). -/
def rehash (keys : ByteArray) (g ng skip : USize) (mask : USize) (slots : ByteArray) : ByteArray :=
  if g < ng then
    if g == skip then rehash keys (g + 1) ng skip mask slots
    else
      let k := rd64 keys g
      let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      rehash keys (g + 1) ng skip mask (wr32 slots p (g + 1).toUInt32)
  else slots
termination_by ng.toNat - g.toNat
decreasing_by
  all_goals (have h : g < ng := by assumption
             rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Garante capacidade para o grupo `ng` em `keys`/`first`. -/
@[inline] def ensure (keys first : ByteArray) (ng : USize) : ByteArray × ByteArray :=
  if ng < keys.usize / 8 then (keys, first)
  else
    let c := keys.size / 8 + 64
    (keys ++ zeros64 c, first ++ zeros32 c)

/-- Mín/máx das chaves válidas em `[i, hi)`. -/
@[specialize] def keyRange {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool)
    (i hi : USize) (hhi : hi.toNat ≤ n) (mn mx : UInt64) : UInt64 × UInt64 :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      keyRange key valid (i + 1) hi hhi (if k < mn then k else mn) (if k > mx then k else mx)
    else keyRange key valid (i + 1) hi hhi mn mx
  else (mn, mx)
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

end Hash
end Tabulean
