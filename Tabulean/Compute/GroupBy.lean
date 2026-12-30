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

/-- `keyRange` cobre as chaves válidas do intervalo (e só alarga a faixa inicial). -/
theorem keyRange_spec {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (hi : USize) (hhi : hi.toNat ≤ n) :
    ∀ (r : Nat) (i : USize) (mn mx : UInt64), hi.toNat - i.toNat = r →
      (keyRange key valid i hi hhi mn mx).1 ≤ mn ∧ mx ≤ (keyRange key valid i hi hhi mn mx).2 ∧
      ∀ j (h : j < n), i.toNat ≤ j → j < hi.toNat → valid ⟨j, h⟩ = true →
        (keyRange key valid i hi hhi mn mx).1 ≤ key ⟨j, h⟩ ∧ key ⟨j, h⟩ ≤ (keyRange key valid i hi hhi mn mx).2 := by
  intro r
  induction r with
  | zero =>
    intro i mn mx hr
    unfold keyRange
    rw [dite_eq_right_of_eq_false (eq_false (by rw [USize.lt_iff_toNat_lt]; omega))]
    exact ⟨UInt64.le_refl _, UInt64.le_refl _, fun j _ h1 h2 => by omega⟩
  | succ r ih =>
    intro i mn mx hr
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hs := usize_toNat_succ i hi hlt
    unfold keyRange
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases hv : valid ⟨i.toNat, hin⟩ = true
    · simp only [hv, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (if key ⟨i.toNat, hin⟩ < mn then key ⟨i.toNat, hin⟩ else mn)
        (if key ⟨i.toNat, hin⟩ > mx then key ⟨i.toNat, hin⟩ else mx) (by omega)
      generalize keyRange key valid (i + 1) hi hhi _ _ = p at h1 h2 h3 ⊢
      have a1 : p.1 ≤ mn ∧ p.1 ≤ key ⟨i.toNat, hin⟩ := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at h1 ⊢
        split at h1 <;> omega
      have a2 : mx ≤ p.2 ∧ key ⟨i.toNat, hin⟩ ≤ p.2 := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, GT.gt] at h2 ⊢
        split at h2 <;> omega
      refine ⟨a1.1, a2.1, fun j h hj1 hj2 hvj => ?_⟩
      by_cases e : j = i.toNat
      · subst e; exact ⟨a1.2, a2.2⟩
      · exact h3 j h (by omega) hj2 hvj
    · simp only [hv, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) mn mx (by omega)
      refine ⟨h1, h2, fun j h hj1 hj2 hvj => ?_⟩
      by_cases e : j = i.toNat
      · subst e; exact absurd hvj hv
      · exact h3 j h (by omega) hj2 hvj

end Hash
end Tabulean
