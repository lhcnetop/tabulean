import Tabulean.Compute.Agg

/-! # A primeira linha de maior chave

Cada bloco de `blockSize` linhas dá só a sua maior chave, num laço com um acumulador de 32 bits. Guarda-se também o primeiro bloco em
que a maior de todas aparece, e só nele se procura a linha. A chave `0` é a das linhas que não contam.

**Prova:** `keyRow_spec`. -/

namespace Tabulean
namespace KeyMax
variable {n : Nat}

/-- A maior chave de `[k, hi)`, ou `s`. -/
@[specialize] def maxGo (f : (k : USize) → k.toNat < n → UInt32) (hi : USize) (hh : hi.toNat ≤ n) (k : USize) (s : UInt32) : UInt32 :=
  if h : k < hi then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := usize_toNat_succ k hi h
    let v := f k (by omega)
    maxGo f hi hh (k + 1) (if s < v then v else s)
  else s
termination_by hi.toNat - k.toNat
decreasing_by omega

theorem maxGo_spec (f : (k : USize) → k.toNat < n → UInt32) (g : Fin n → UInt32) (hg : ∀ k h, f k h = g ⟨k.toNat, h⟩) (hi : USize) (hh) (k : USize) (s : UInt32) :
    s ≤ maxGo f hi hh k s ∧ (∀ i : Fin n, k.toNat ≤ i.val → i.val < hi.toNat → g i ≤ maxGo f hi hh k s) ∧
      (maxGo f hi hh k s = s ∨ ∃ i : Fin n, k.toNat ≤ i.val ∧ i.val < hi.toNat ∧ g i = maxGo f hi hh k s) := by
  induction hm : hi.toNat - k.toNat generalizing k s with
  | zero =>
    have : ¬ k < hi := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold maxGo; rw [dite_eq_right this]
    exact ⟨UInt32.le_refl _, fun i h1 h2 => by omega, .inl rfl⟩
  | succ m ih =>
    have h : k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have e := usize_toNat_succ k hi h
    unfold maxGo; rw [dite_eq_left h]
    simp only [hg]
    generalize hv : g ⟨k.toNat, by omega⟩ = v
    obtain ⟨i1, i2, i3⟩ := ih (k + 1) (if s < v then v else s) (by omega)
    generalize maxGo f hi hh (k + 1) (if s < v then v else s) = r at i1 i2 i3
    simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at i1 i2 i3 ⊢
    refine ⟨?_, fun i h1 h2 => ?_, ?_⟩
    · split at i1 <;> omega
    · by_cases hk : i.val = k.toNat
      · have : i = ⟨k.toNat, by omega⟩ := Fin.ext hk
        rw [this, hv]; split at i1 <;> omega
      · exact i2 i (by omega) h2
    · rcases i3 with h3 | ⟨i, h1, h2, h3⟩
      · split at h3
        · exact .inr ⟨⟨k.toNat, by omega⟩, Nat.le_refl _, by show k.toNat < _; omega, hv.trans h3.symm⟩
        · exact .inl h3
      · exact .inr ⟨i, by omega, h2, h3⟩

/-- A primeira linha de `[k, hi)` com a chave `m`, ou `hi`. -/
@[specialize] def findGo (f : (k : USize) → k.toNat < n → UInt32) (m : UInt32) (hi : USize) (hh : hi.toNat ≤ n) (k : USize) : USize :=
  if h : k < hi then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := usize_toNat_succ k hi h
    if f k (by omega) = m then k else findGo f m hi hh (k + 1)
  else hi
termination_by hi.toNat - k.toNat
decreasing_by omega

theorem findGo_spec (f : (k : USize) → k.toNat < n → UInt32) (g : Fin n → UInt32) (hg : ∀ k h, f k h = g ⟨k.toNat, h⟩) (m : UInt32) (hi : USize) (hh) (k : USize)
    (hex : ∃ i : Fin n, k.toNat ≤ i.val ∧ i.val < hi.toNat ∧ g i = m) :
    ∃ r : Fin n, (findGo f m hi hh k).toNat = r.val ∧ g r = m ∧ ∀ j : Fin n, k.toNat ≤ j.val → j.val < r.val → g j ≠ m := by
  induction hm : hi.toNat - k.toNat generalizing k with
  | zero => obtain ⟨i, _, _, _⟩ := hex; omega
  | succ q ih =>
    have h : k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have e := usize_toNat_succ k hi h
    unfold findGo; rw [dite_eq_left h]
    simp only [hg]
    split
    · rename_i hv; exact ⟨⟨k.toNat, by omega⟩, rfl, hv, fun j h1 h2 => absurd h2 (by show ¬ j.val < k.toNat; omega)⟩
    · rename_i hv
      obtain ⟨i, h1, h2, h3⟩ := hex
      have hne : i.val ≠ k.toNat := fun x => hv (by rw [← h3]; exact congrArg g (Fin.ext x.symm))
      obtain ⟨r, r1, r2, r3⟩ := ih (k + 1) ⟨i, by omega, h2, h3⟩ (by omega)
      refine ⟨r, r1, r2, fun j j1 j2 => ?_⟩
      by_cases hj : j.val = k.toNat
      · rw [show j = ⟨k.toNat, by omega⟩ from Fin.ext hj]; exact hv
      · exact r3 j (by omega) j2

/-- O fim do bloco `b`. -/
@[inline] def fim (n b : Nat) : USize := USize.ofNat (min ((b + 1) * blockSize) n)

theorem fim_toNat (hn : n < 2 ^ 31) (b : Nat) : (fim n b).toNat = min ((b + 1) * blockSize) n :=
  toNat_ofNat_lt (by have := USize.le_size; omega)

theorem ini_toNat (hn : n < 2 ^ 31) (b : Fin (nBlocks n)) : (USize.ofNat (b.val * blockSize)).toNat = b.val * blockSize :=
  toNat_ofNat_lt (by have := USize.le_size; have := b.isLt; unfold nBlocks at this; unfold blockSize at *; omega)

/-- A maior chave (`.1`) e o primeiro bloco com ela (`.2`). -/
@[inline] def keyMax (f : (k : USize) → k.toNat < n → UInt32) (hn : n < 2 ^ 31) (T : Nat) : UInt32 × Nat :=
  parCombine (nBlocks n) (fun b => (maxGo f (fim n b.val) (by rw [fim_toNat hn]; omega) (USize.ofNat (b.val * blockSize)) 0, b.val))
    (fun a x => if a.1 < x.1 then x else a) (0, 0) T

/-- A linha, mais um, da primeira com a chave `p.1` no bloco `p.2`. -/
@[inline] def rowOf (f : (k : USize) → k.toNat < n → UInt32) (hn : n < 2 ^ 31) (p : UInt32 × Nat) : UInt32 :=
  if p.1 = 0 then 0 else (findGo f p.1 (fim n p.2) (by rw [fim_toNat hn]; omega) (USize.ofNat (p.2 * blockSize))).toNat.toUInt32 + 1

/-- A linha, mais um, da primeira das maiores chaves; `0` se toda chave é `0`. -/
@[inline] def keyRow (f : (k : USize) → k.toNat < n → UInt32) (hn : n < 2 ^ 31) (T : Nat) : UInt32 := rowOf f hn (keyMax f hn T)

/-- O que `keyMax` garante do par. -/
def IsMax (g : Fin n → UInt32) (p : UInt32 × Nat) : Prop :=
  (∀ i, g i ≤ p.1) ∧ (p.1 ≠ 0 → p.2 < nBlocks n ∧ (∀ i : Fin n, i.val < p.2 * blockSize → g i < p.1) ∧
    ∃ i : Fin n, p.2 * blockSize ≤ i.val ∧ i.val < (p.2 + 1) * blockSize ∧ g i = p.1)

theorem keyMax_spec (f : (k : USize) → k.toNat < n → UInt32) (g : Fin n → UInt32) (hg : ∀ k h, f k h = g ⟨k.toNat, h⟩) (hn : n < 2 ^ 31) (T : Nat) : IsMax g (keyMax f hn T) := by
  unfold IsMax
  simp only [keyMax, parCombine_eq]
  have key : ∀ q, q ≤ nBlocks n → let p := foldR (fun (a : UInt32 × Nat) (b : Fin (nBlocks n)) => if a.1 < (maxGo f (fim n b.val) (by rw [fim_toNat hn]; omega) (USize.ofNat (b.val * blockSize)) 0) then
        (maxGo f (fim n b.val) (by rw [fim_toNat hn]; omega) (USize.ofNat (b.val * blockSize)) 0, b.val) else a) 0 q ((0, 0) : UInt32 × Nat)
      (∀ i : Fin n, i.val < q * blockSize → g i ≤ p.1) ∧ (p.1 ≠ 0 → p.2 < q ∧ (∀ i : Fin n, i.val < p.2 * blockSize → g i < p.1) ∧
        ∃ i : Fin n, p.2 * blockSize ≤ i.val ∧ i.val < (p.2 + 1) * blockSize ∧ g i = p.1) := by
    intro q hq
    induction q with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; exact ⟨fun i h => by omega, fun h => absurd rfl h⟩
    | succ q ih =>
      rw [foldR_split _ 0 q (q + 1) _ (by omega) (by omega), foldR_step _ q (q + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (q + 1) (q + 1) _ (by omega)]
      have ih := ih (by omega)
      simp only at ih ⊢
      generalize foldR _ 0 q ((0, 0) : UInt32 × Nat) = s at ih ⊢
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨m1, m2, m3⟩ := maxGo_spec f g hg (fim n q) (by rw [fim_toNat hn]; omega) (USize.ofNat (q * blockSize)) 0
      rw [ini_toNat hn ⟨q, by omega⟩] at m2 m3
      generalize maxGo f (fim n q) _ (USize.ofNat (q * blockSize)) 0 = v at m1 m2 m3 ⊢
      rw [fim_toNat hn] at m2 m3
      have e0 : (0 : UInt32).toNat = 0 := rfl
      simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt] at i1 i2 m2 ⊢
      by_cases hv : s.1.toNat < v.toNat
      · rw [ite_eq_left hv]
        refine ⟨fun i hi => ?_, fun _ => ⟨by omega, fun i hi => ?_, ?_⟩⟩
        · by_cases h : i.val < q * blockSize
          · have := i1 i h; show _ ≤ v.toNat; omega
          · exact m2 i (by show q * blockSize ≤ _; omega) (by omega)
        · have := i1 i hi; show _ < v.toNat; omega
        · rcases m3 with h | ⟨i, h1, h2, h3⟩
          · rw [h, e0] at hv; omega
          · exact ⟨i, h1, by show i.val < (q + 1) * blockSize; omega, h3⟩
      · rw [ite_eq_right hv]
        refine ⟨fun i hi => ?_, fun h => ?_⟩
        · by_cases h : i.val < q * blockSize
          · exact i1 i h
          · have := m2 i (by show q * blockSize ≤ _; omega) (by omega); omega
        · obtain ⟨h1, h2, h3⟩ := i2 h; exact ⟨by omega, h2, h3⟩
  have h := key (nBlocks n) (Nat.le_refl (nBlocks n))
  simp only at h
  exact ⟨fun i => h.1 i (Nat.lt_of_lt_of_le i.isLt (nBlocks_cover n)), h.2⟩

/-- **`keyRow` acha a primeira linha de maior chave.** -/
theorem keyRow_spec (f : (k : USize) → k.toNat < n → UInt32) (g : Fin n → UInt32) (hg : ∀ k h, f k h = g ⟨k.toNat, h⟩) (hn : n < 2 ^ 31) (T : Nat) :
    keyRow f hn T = 0 ∨ ∃ r : Fin n, keyRow f hn T = r.val.toUInt32 + 1 ∧ g r ≠ 0 ∧ (∀ j, g j ≤ g r) ∧ ∀ j : Fin n, j.val < r.val → g j < g r := by
  suffices key : ∀ p, IsMax g p → rowOf f hn p = 0 ∨ ∃ r : Fin n, rowOf f hn p = r.val.toUInt32 + 1 ∧ g r ≠ 0 ∧ (∀ j, g j ≤ g r) ∧ ∀ j : Fin n, j.val < r.val → g j < g r from
    key _ (keyMax_spec f g hg hn T)
  intro p ⟨h1, h2⟩
  unfold rowOf
  by_cases hp : p.1 = 0
  · exact .inl (ite_eq_left hp)
  · obtain ⟨b1, b2, i, b3, b4, b5⟩ := h2 hp
    have hlo : (USize.ofNat (p.2 * blockSize)).toNat = p.2 * blockSize := ini_toNat hn ⟨p.2, b1⟩
    obtain ⟨r, r1, r2, r3⟩ := findGo_spec f g hg p.1 (fim n p.2) (by rw [fim_toNat hn]; omega) (USize.ofNat (p.2 * blockSize))
      ⟨i, by omega, by rw [fim_toNat hn]; omega, b5⟩
    refine .inr ⟨r, by rw [ite_eq_right hp, r1], by rw [r2]; exact hp, fun j => by rw [r2]; exact h1 j, fun j hj => ?_⟩
    rw [r2]
    by_cases h : j.val < p.2 * blockSize
    · exact b2 j h
    · have := h1 j
      have hne := r3 j (by omega) hj
      rw [UInt32.le_iff_toNat_le] at this
      rw [UInt32.lt_iff_toNat_lt]
      have : (g j).toNat ≠ p.1.toNat := fun e => hne (UInt32.toNat_inj.mp e)
      omega

end KeyMax
end Tabulean
