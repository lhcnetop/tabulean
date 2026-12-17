import Tabulean.Api.Partition
import Tabulean.Api.GroupSpec

/-! # Numerar os grupos na ordem em que aparecem

`Parts` separa as linhas, com números quaisquer. `Parts.firstIds` troca esses números pela posição do grupo
na ordem da primeira ocorrência, a ordem em que `group_by` devolve os grupos, e guarda a primeira linha de cada um.
É uma passada em sequência, com uma tabela de `ng` posições. O laço leva o invariante como argumento de prova,
que não existe em tempo de execução. -/

namespace Tabulean

theorem distinct_snoc {K : Type} [BEq K] (l : List K) (a : K) :
    distinct (l ++ [a]) = if (distinct l).contains a then distinct l else distinct l ++ [a] := by
  unfold distinct; rw [List.foldl_append]; rfl

/-- `distinct` de posições, comparadas por `g`. -/
def distinctBy {α : Type} (g : α → Nat) (l : List α) : List α := @distinct α ⟨fun a b => g a == g b⟩ l

theorem distinctBy_snoc {α : Type} (g : α → Nat) (l : List α) (a : α) :
    distinctBy g (l ++ [a]) = if g a ∈ (distinctBy g l).map g then distinctBy g l else distinctBy g l ++ [a] := by
  unfold distinctBy
  rw [@distinct_snoc α ⟨fun a b => g a == g b⟩ l a]
  generalize @distinct α ⟨fun a b => g a == g b⟩ l = d
  have : (@List.contains α ⟨fun a b => g a == g b⟩ d a = true) ↔ g a ∈ d.map g := by
    rw [@List.contains_eq_any_beq α ⟨fun a b => g a == g b⟩, List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h1, (show g a = g y from eq_of_beq (α := Nat) h2).symm⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, h1, show (g a == g y) = true from h2 ▸ beq_self_eq_true _⟩
  by_cases h : g a ∈ d.map g
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (this.mp e)), ite_eq_right h]

/-- Os grupos de `g` na ordem da primeira ocorrência: a primeira linha de cada um e o grupo de cada linha. -/
structure FirstIds {n : Nat} (g : Fin n → Nat) where
  firsts : Array (Fin n)
  ids : Buf UInt32 n
  order : firsts.toList = distinctBy g (List.finRange n)
  nodup : (firsts.toList.map g).Nodup
  same : ∀ i : Fin n, firsts[(ids.get i).toNat]?.map g = some (g i)

theorem take_succ_finRange {n : Nat} (i : Fin n) : (List.finRange n).take (i.val + 1) = (List.finRange n).take i.val ++ [i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length)]
  simp

namespace Parts
variable {n : Nat}

def firstIdsGo (p : Parts n) (h32 : n < 2 ^ 32) (nU : USize) (hn : nU.toNat = n) (k : USize) (lut ids : ByteArray) (fs : Array (Fin n))
    (hl : lut.size = p.ng * 4) (hl' : lut.size < USize.size) (hi : ids.size = n * 4) (hi' : ids.size < USize.size)
    (hk : k.toNat ≤ n) (hf : fs.size ≤ k.toNat)
    (H1 : fs.toList.map p.g = distinct (((List.finRange n).take k.toNat).map p.g))
    (H1' : fs.toList = distinctBy p.g ((List.finRange n).take k.toNat))
    (H2 : ∀ g < p.ng, (W32.read lut g = 0 → g ∉ ((List.finRange n).take k.toNat).map p.g) ∧
      (W32.read lut g ≠ 0 → fs[(W32.read lut g - 1).toNat]?.map p.g = some g))
    (H3 : ∀ i : Fin n, i.val < k.toNat → fs[(W32.read ids i.val).toNat]?.map p.g = some (p.g i)) : FirstIds p.g :=
  if h : k < nU then
    have hkn : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    have e1 := usize_toNat_succ k nU h
    let r : Fin n := ⟨k.toNat, hkn⟩
    let g := p.gid.get r
    have hg : g.toUSize.toNat = p.g r := UInt32.toNat_toUSize _
    have hlt : p.g r < p.ng := p.lt r
    have bl : g.toUSize.toNat * 4 + 4 ≤ lut.size ∧ lut.size < USize.size := ⟨by rw [hg, hl]; omega, hl'⟩
    have bi : k.toNat * 4 + 4 ≤ ids.size ∧ ids.size < USize.size := ⟨by rw [hi]; omega, hi'⟩
    let v := W32.uread lut g.toUSize bl
    have ev : v = W32.read lut (p.g r) := (W32.uread_eq ..).trans (by rw [hg])
    have eT : (List.finRange n).take (k + 1).toNat = (List.finRange n).take k.toNat ++ [r] := by rw [e1]; exact take_succ_finRange r
    if hv : v = 0 then
      have hs : (UInt32.ofNat fs.size).toNat = fs.size := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
      have hs1 : (UInt32.ofNat (fs.size + 1)).toNat = fs.size + 1 := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
      have hne : UInt32.ofNat (fs.size + 1) ≠ 0 := fun e => by rw [e] at hs1; simp at hs1
      have hs2 : (UInt32.ofNat (fs.size + 1) - 1).toNat = fs.size := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hs1]; simp), hs1]; simp
      have hno : p.g r ∉ ((List.finRange n).take k.toNat).map p.g := (H2 _ hlt).1 (ev ▸ hv)
      have old : ∀ (j x : Nat), fs[j]?.map p.g = some x → (fs.push r)[j]?.map p.g = some x := fun j x hj => by
        have : j < fs.size := by
          rcases Nat.lt_or_ge j fs.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hj; cases hj
        rw [Array.getElem?_push_lt this, ← Array.getElem?_eq_getElem this]; exact hj
      firstIdsGo p h32 nU hn (k + 1) (W32.uwrite lut g.toUSize (UInt32.ofNat (fs.size + 1)) bl) (W32.uwrite ids k (UInt32.ofNat fs.size) bi) (fs.push r)
        (by rw [W32.uwrite_eq, W32.size_write]; exact hl) (by rw [W32.uwrite_eq, W32.size_write]; exact hl')
        (by rw [W32.uwrite_eq, W32.size_write]; exact hi) (by rw [W32.uwrite_eq, W32.size_write]; exact hi')
        (by omega) (by rw [Array.size_push]; omega)
        (by
          rw [eT, List.map_append, List.map_cons, List.map_nil, distinct_append_single, ← H1, Array.toList_push, List.map_append]
          rw [ite_eq_right]
          · rfl
          · rw [H1, List.contains_iff_mem, mem_distinct]; exact hno)
        (by
          rw [eT, distinctBy_snoc, ← H1', ite_eq_right, Array.toList_push]
          rw [H1, mem_distinct]; exact hno)
        (by
          intro x hx
          rw [W32.uwrite_eq, hg, eT]
          by_cases e : p.g r = x
          · subst e
            rw [W32.read_write_self _ _ _ (by rw [hl]; omega) hl']
            refine ⟨fun h0 => absurd h0 hne, fun _ => ?_⟩
            rw [hs2, Array.getElem?_push_size]; rfl
          · rw [W32.read_write_ne _ _ _ _ e]
            refine ⟨fun h0 hm => ?_, fun h0 => old _ _ ((H2 x hx).2 h0)⟩
            rw [List.map_append, List.mem_append] at hm
            rcases hm with hm | hm
            · exact (H2 x hx).1 h0 hm
            · simp at hm; exact e hm.symm)
        (by
          intro i hik
          rw [W32.uwrite_eq]
          by_cases e : k.toNat = i.val
          · rw [← e, W32.read_write_self _ _ _ (by rw [hi]; omega) hi', hs, Array.getElem?_push_size]
            exact congrArg (some <| p.g ·) (Fin.ext e)
          · rw [W32.read_write_ne _ _ _ _ e]
            exact old _ _ (H3 i (by omega)))
    else
      have hy := (H2 _ hlt).2 (ev ▸ hv)
      have hm : p.g r ∈ ((List.finRange n).take k.toNat).map p.g := by
        have : p.g r ∈ fs.toList.map p.g := by
          obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.mp hy
          exact List.mem_map.mpr ⟨y, Array.mem_toList_iff.mpr (Array.mem_of_getElem? e1), e2⟩
        rw [H1, mem_distinct] at this; exact this
      firstIdsGo p h32 nU hn (k + 1) lut (W32.uwrite ids k (v - 1) bi) fs hl hl'
        (by rw [W32.uwrite_eq, W32.size_write]; exact hi) (by rw [W32.uwrite_eq, W32.size_write]; exact hi')
        (by omega) (by omega)
        (by
          rw [eT, List.map_append, List.map_cons, List.map_nil, distinct_append_single, ite_eq_left, H1]
          rw [List.contains_iff_mem, mem_distinct]; exact hm)
        (by
          rw [eT, distinctBy_snoc, ← H1', ite_eq_left]
          rw [H1, mem_distinct]; exact hm)
        (by
          intro x hx
          refine ⟨fun h0 hm' => ?_, (H2 x hx).2⟩
          rw [eT, List.map_append, List.mem_append] at hm'
          rcases hm' with hm' | hm'
          · exact (H2 x hx).1 h0 hm'
          · simp at hm'; subst hm'; exact hv (ev.trans h0))
        (by
          intro i hik
          rw [W32.uwrite_eq]
          by_cases e : k.toNat = i.val
          · rw [← e, W32.read_write_self _ _ _ (by rw [hi]; omega) hi', ev, hy]
            exact congrArg (some <| p.g ·) (Fin.ext e)
          · rw [W32.read_write_ne _ _ _ _ e]
            exact H3 i (by omega))
  else
    have e : k.toNat = n := by
      have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
      omega
    { firsts := fs, ids := ⟨ids, hi, hi'⟩
      order := by rw [H1', e, List.take_of_length_le (by simp)]
      nodup := by rw [H1]; exact nodup_distinct _
      same := fun i => H3 i (by rw [e]; exact i.isLt) }
termination_by n - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k nU h]; omega)

/-- **Os grupos na ordem da primeira ocorrência.** -/
def firstIds (p : Parts n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) : FirstIds p.g :=
  have hs := p.small
  p.firstIdsGo h32 (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0 (ByteArray.replicate (p.ng * 4) 0) (ByteArray.replicate (n * 4) 0) #[]
    (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; omega) (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; omega)
    (by simp) (by simp) (by simp [distinct]) (by simp [distinctBy, distinct])
    (by
      intro g hg
      have hz : W32.read (ByteArray.replicate (p.ng * 4) 0) g = 0 := by
        have := Raw.rd32_zeros p.ng (USize.ofNat g) (by omega)
        rwa [Raw.rd32_eq _ _ (by rw [Raw.size_zeros32]; omega), toNat_ofNat_lt (by omega)] at this
      exact ⟨fun _ => by simp, fun h0 => absurd hz h0⟩)
    (by intro i hi; simp at hi)

end Parts
end Tabulean
