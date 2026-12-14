import Tabulean.Compute.GroupAgg
import Tabulean.Proof.RawWords
import Tabulean.Proof.GroupAggSpec

/-! # O acumulador do kernel representa uma lista de grupos

`Rep acc L`: o buffer `acc` (5 palavras por grupo) guarda os grupos `L`, em ordem, e só zeros
depois deles. `rep_empty`, `rep_upd`, `rep_new` e `rep_addInto` ligam as operações do kernel
(`upd`, `newGroup`, `addInto`) às operações sobre listas de `GroupAggSpec`.

Contagens são comparadas módulo 2^64 (`UInt64.ofNat`), então não há hipótese de estouro aqui. -/

namespace Tabulean.GAggRep
open Raw GAgg GAggSpec

theorem idx_toNat (a : ByteArray) (g : USize) (f : Nat) (hf : f < 5) (hc : (g.toNat * 5 + 5) * 8 ≤ a.size)
    (hs : a.size < USize.size) : (g * 5 + USize.ofNat f).toNat = g.toNat * 5 + f := by
  have h5 : (5 : USize).toNat = 5 := by simp
  have hf' : (USize.ofNat f).toNat = f :=
    USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (show f < 2 ^ 32 by omega) USize.le_size)
  have hm : (g * 5).toNat = g.toNat * 5 := by rw [usize_toNat_mul_lt _ _ (by rw [h5]; omega), h5]
  rw [usize_toNat_add_lt _ _ (by rw [hm, hf']; omega), hm, hf']

theorem idx0 (a : ByteArray) (g : USize) (hc : (g.toNat * 5 + 5) * 8 ≤ a.size)
    (hs : a.size < USize.size) : (g * 5).toNat = g.toNat * 5 := by
  have := idx_toNat a g 0 (by omega) hc hs
  simpa using this

theorem read_write (a : ByteArray) (i j : Nat) (v : UInt64) (hs : a.size < USize.size)
    (hi : (i + 1) * 8 ≤ a.size) : W64.read (W64.write a i v) j = if j = i then v else W64.read a j := by
  split
  · rename_i h; subst h; exact W64.read_write_self a j v hi hs
  · rename_i h; exact W64.read_write_ne a i j v (Ne.symm h)

variable (op : Op)

theorem size_upd (a : ByteArray) (g : USize) (hv : Bool) (x : UInt64) : (upd op a g hv x).size = a.size := by
  unfold upd; cases hv <;> simp

theorem size_addInto (a b : ByteArray) (d s : USize) : (addInto op a b d s).size = a.size := by
  unfold addInto; simp

/-- As palavras depois de `upd`. -/
theorem read_upd (a : ByteArray) (g : USize) (hv : Bool) (x : UInt64) (w : Nat)
    (hc : (g.toNat * 5 + 5) * 8 ≤ a.size) (hs : a.size < USize.size) :
    W64.read (upd op a g hv x) w =
      if w = g.toNat * 5 + 2 then W64.read a w + 1
      else if hv = true ∧ w = g.toNat * 5 + 3 then op.addS (W64.read a w) (W64.read a (w + 1)) x
      else if hv = true ∧ w = g.toNat * 5 + 4 then op.addC (W64.read a (g.toNat * 5 + 3)) (W64.read a w) x
      else W64.read a w := by
  have e2 : (g * 5 + 2).toNat = g.toNat * 5 + 2 := idx_toNat a g 2 (by omega) hc hs
  have e3 : (g * 5 + 3).toNat = g.toNat * 5 + 3 := idx_toNat a g 3 (by omega) hc hs
  have e4 : (g * 5 + 4).toNat = g.toNat * 5 + 4 := idx_toNat a g 4 (by omega) hc hs
  unfold upd
  cases hv
  · simp only [Bool.false_eq_true, ite_false, false_and]
    rw [wr64_eq _ _ _ hs, rd64_eq _ _ hs, e2, read_write _ _ _ _ hs (by omega)]
    split
    · rename_i h; rw [h]
    · rfl
  · simp only [ite_true, true_and]
    rw [rd64_eq a _ hs, wr64_eq a _ _ hs, e2]
    generalize ha1 : W64.write a (g.toNat * 5 + 2) _ = a1
    have s1 : a1.size = a.size := by rw [← ha1, W64.size_write]
    rw [rd64_eq a1 _ (by omega), rd64_eq a1 _ (by omega), wr64_eq a1 _ _ (by omega), e3, e4]
    generalize ha2 : W64.write a1 (g.toNat * 5 + 3) _ = a2
    have s2 : a2.size = a.size := by rw [← ha2, W64.size_write, s1]
    rw [wr64_eq a2 _ _ (by omega), e4, read_write _ _ _ _ (by omega) (by omega)]
    simp only [← ha2, read_write a1 _ _ _ (by omega) (show (g.toNat * 5 + 3 + 1) * 8 ≤ a1.size by omega)]
    simp only [← ha1, read_write a _ _ _ hs (show (g.toNat * 5 + 2 + 1) * 8 ≤ a.size by omega)]
    by_cases h2 : w = g.toNat * 5 + 2
    · subst h2; simp
    · by_cases h3 : w = g.toNat * 5 + 3
      · subst h3; simp
      · by_cases h4 : w = g.toNat * 5 + 4
        · subst h4; simp
        · simp [h2, h3, h4]

/-- As palavras depois de `addInto`. -/
theorem read_addInto (a b : ByteArray) (d s : USize) (w : Nat)
    (hc : (d.toNat * 5 + 5) * 8 ≤ a.size) (hs : a.size < USize.size)
    (hcb : (s.toNat * 5 + 5) * 8 ≤ b.size) (hsb : b.size < USize.size) :
    W64.read (addInto op a b d s) w =
      if w = d.toNat * 5 + 2 then W64.read a w + W64.read b (s.toNat * 5 + 2)
      else if w = d.toNat * 5 + 3 then
        op.mrgS (W64.read a w) (W64.read a (w + 1)) (W64.read b (s.toNat * 5 + 3)) (W64.read b (s.toNat * 5 + 4))
      else if w = d.toNat * 5 + 4 then
        op.mrgC (W64.read a (d.toNat * 5 + 3)) (W64.read a w) (W64.read b (s.toNat * 5 + 3)) (W64.read b (s.toNat * 5 + 4))
      else W64.read a w := by
  have e2 : (d * 5 + 2).toNat = d.toNat * 5 + 2 := idx_toNat a d 2 (by omega) hc hs
  have e3 : (d * 5 + 3).toNat = d.toNat * 5 + 3 := idx_toNat a d 3 (by omega) hc hs
  have e4 : (d * 5 + 4).toNat = d.toNat * 5 + 4 := idx_toNat a d 4 (by omega) hc hs
  have f2 : (s * 5 + 2).toNat = s.toNat * 5 + 2 := idx_toNat b s 2 (by omega) hcb hsb
  have f3 : (s * 5 + 3).toNat = s.toNat * 5 + 3 := idx_toNat b s 3 (by omega) hcb hsb
  have f4 : (s * 5 + 4).toNat = s.toNat * 5 + 4 := idx_toNat b s 4 (by omega) hcb hsb
  unfold addInto
  simp only [rd64_eq b _ hsb, f2, f3, f4]
  rw [rd64_eq a _ hs, wr64_eq a _ _ hs, e2]
  generalize ha1 : W64.write a (d.toNat * 5 + 2) _ = a1
  have s1 : a1.size = a.size := by rw [← ha1, W64.size_write]
  rw [rd64_eq a1 _ (by omega), rd64_eq a1 _ (by omega), wr64_eq a1 _ _ (by omega), e3, e4]
  generalize ha2 : W64.write a1 (d.toNat * 5 + 3) _ = a2
  have s2 : a2.size = a.size := by rw [← ha2, W64.size_write, s1]
  rw [wr64_eq a2 _ _ (by omega), e4, read_write _ _ _ _ (by omega) (by omega)]
  simp only [← ha2, read_write a1 _ _ _ (by omega) (show (d.toNat * 5 + 3 + 1) * 8 ≤ a1.size by omega)]
  simp only [← ha1, read_write a _ _ _ hs (show (d.toNat * 5 + 2 + 1) * 8 ≤ a.size by omega)]
  by_cases h2 : w = d.toNat * 5 + 2
  · subst h2; simp
  · by_cases h3 : w = d.toNat * 5 + 3
    · subst h3; simp
    · by_cases h4 : w = d.toNat * 5 + 4
      · subst h4; simp
      · simp [h2, h3, h4]

/-- Ler fora do buffer dá zero. -/
theorem read_oob (a : ByteArray) (w : Nat) (h : a.size < w * 8 + 8) : W64.read a w = 0 := by
  unfold W64.read
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Estender com zeros não muda nenhuma leitura. -/
theorem read_grow (a : ByteArray) (k w : Nat) (h8 : a.size % 8 = 0) (hs : a.size + k * 8 < USize.size) :
    W64.read (a ++ zeros64 k) w = W64.read a w := by
  have hsz : (a ++ zeros64 k).size = a.size + k * 8 := by rw [ByteArray.size_append, size_zeros64]
  by_cases hw : w * 8 + 8 ≤ a.size
  · have hi : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' (by omega)
    have := rd64_append_left a (zeros64 k) (USize.ofNat w) (by omega) (by rw [hi]; exact hw)
    rwa [rd64_eq _ _ (by omega), rd64_eq _ _ (by omega), hi] at this
  · rw [read_oob a w (by omega)]
    unfold W64.read
    split
    · rename_i h
      have h0 : ∀ i (hi : i < (a ++ zeros64 k).size), a.size ≤ i → (a ++ zeros64 k)[i] = 0 := by
        intro i hi hle
        rw [ByteArray.getElem_append_right hle]
        exact getElem_replicate ..
      have hi : (USize.ofNat (w * 8)).toNat = w * 8 := USize.toNat_ofNat_of_lt' (by omega)
      unfold ByteArray.ugetUInt64LE
      simp only [hi]
      rw [h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega),
        h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega)]
      rfl
    · rfl

/-- `acc` guarda os grupos `L` (a chave nula é gravada como 0). -/
structure Rep (acc : ByteArray) (L : List (Option UInt64 × Agg)) : Prop where
  al : acc.size % 8 = 0
  sz : acc.size ≤ 80 * L.length + 2640
  cap : L.length * 40 ≤ acc.size
  key : ∀ j (h : j < L.length), W64.read acc (j * 5) = (L[j].1).getD 0
  first : ∀ j (h : j < L.length), W64.read acc (j * 5 + 1) = UInt64.ofNat L[j].2.first
  len : ∀ j (h : j < L.length), W64.read acc (j * 5 + 2) = UInt64.ofNat L[j].2.len
  s : ∀ j (h : j < L.length), W64.read acc (j * 5 + 3) = L[j].2.st.1
  c : ∀ j (h : j < L.length), W64.read acc (j * 5 + 4) = L[j].2.st.2
  zero : ∀ w, L.length * 5 ≤ w → W64.read acc w = 0

theorem rep_empty (hs : 2640 < USize.size) : Rep (zeros64 320) [] where
  al := by simp
  sz := by simp
  cap := by simp
  key := by simp
  first := by simp
  len := by simp
  s := by simp
  c := by simp
  zero := fun w _ => by
    by_cases hw : w < USize.size
    · have hi : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' hw
      have := rd64_zeros 320 (USize.ofNat w) (by omega)
      rwa [rd64_eq _ _ (by simp; omega), hi] at this
    · exact read_oob _ _ (by simp; omega)

variable {acc : ByteArray} {L L' : List (Option UInt64 × Agg)}

/-- Uma linha acumulada no grupo `g`. -/
theorem rep_upd (R : Rep acc L) (hs : acc.size < USize.size) (g : USize) (hg : g.toNat < L.length)
    (vv : Nat → Bool) (vx : Nat → UInt64) (i : Nat) (hl : L'.length = L.length)
    (hL : ∀ j (h : j < L.length), L'[j] = if j = g.toNat then (L[j].1, rowUpd op vv vx L[j].2 i) else L[j]) :
    Rep (upd op acc g (vv i) (vx i)) L' := by
  have hc : (g.toNat * 5 + 5) * 8 ≤ acc.size := by have := R.cap; omega
  have rd := fun w => read_upd op acc g (vv i) (vx i) w hc hs
  constructor
  · rw [size_upd]; exact R.al
  · rw [size_upd, hl]; exact R.sz
  · rw [size_upd, hl]; exact R.cap
  · intro j h
    rw [hl] at h
    rw [rd, hL j h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), R.key j h]
    split <;> rfl
  · intro j h
    rw [hl] at h
    rw [rd, hL j h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), R.first j h]
    split <;> rfl
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = g.toNat
    · subst e; simp [R.len _ h, rowUpd, UInt64.ofNat_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.len j h]
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = g.toNat
    · subst e
      cases hv : vv i <;> simp [R.s _ h, R.c _ h, rowUpd, hv, Op.add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.s j h]
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = g.toNat
    · subst e
      cases hv : vv i <;> simp [R.s _ h, R.c _ h, rowUpd, hv, Op.add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.c j h]
  · intro w hw
    rw [hl] at hw
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact R.zero w hw

/-- `addInto`: o grupo `s` de `B` somado ao grupo `d` de `acc`. -/
theorem rep_addInto {b : ByteArray} {B : List (Option UInt64 × Agg)} (R : Rep acc L) (RB : Rep b B)
    (hs : acc.size < USize.size) (hsb : b.size < USize.size) (d s : USize)
    (hd : d.toNat < L.length) (hsB : s.toNat < B.length) (hl : L'.length = L.length)
    (hL : ∀ j (h : j < L.length), L'[j] = if j = d.toNat then (L[j].1, comb op L[j].2 B[s.toNat].2) else L[j]) :
    Rep (addInto op acc b d s) L' := by
  have hc : (d.toNat * 5 + 5) * 8 ≤ acc.size := by have := R.cap; omega
  have hcb : (s.toNat * 5 + 5) * 8 ≤ b.size := by have := RB.cap; omega
  have rd := fun w => read_addInto op acc b d s w hc hs hcb hsb
  constructor
  · rw [size_addInto]; exact R.al
  · rw [size_addInto, hl]; exact R.sz
  · rw [size_addInto, hl]; exact R.cap
  · intro j h
    rw [hl] at h
    rw [rd, hL j h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), R.key j h]
    split <;> rfl
  · intro j h
    rw [hl] at h
    rw [rd, hL j h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), R.first j h]
    split <;> rfl
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = d.toNat
    · subst e; simp [R.len _ h, RB.len _ hsB, comb, UInt64.ofNat_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.len j h]
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = d.toNat
    · subst e; simp [R.s _ h, R.c _ h, RB.s _ hsB, RB.c _ hsB, comb, Op.mrg]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.s j h]
  · intro j h
    rw [hl] at h
    rw [rd, hL j h]
    by_cases e : j = d.toNat
    · subst e; simp [R.s _ h, R.c _ h, RB.s _ hsB, RB.c _ hsB, comb, Op.mrg]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e, R.c j h]
  · intro w hw
    rw [hl] at hw
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact R.zero w hw

theorem grow_arith (s l B : Nat) (h1 : s % 8 = 0) (h3 : l * 40 ≤ s) (hh : ¬(l + 1) * 5 ≤ s / 8)
    (hb : 80 * (l + 1) + 2640 < B) :
    s + (s / 8 + 320) * 8 < B ∧ (s + (s / 8 + 320) * 8) % 8 = 0 ∧
      s + (s / 8 + 320) * 8 ≤ 80 * (l + 1) + 2640 ∧ (l + 1) * 40 ≤ s + (s / 8 + 320) * 8 := by omega

/-- `ensureAcc`: cabe mais um grupo, nenhuma leitura muda, e o tamanho segue linear em `ng`. -/
theorem ensureAcc_spec (R : Rep acc L) (ng : USize) (hn : ng.toNat = L.length)
    (hb : 80 * (L.length + 1) + 2640 < USize.size) :
    (ensureAcc acc ng).size % 8 = 0 ∧ (ensureAcc acc ng).size ≤ 80 * (L.length + 1) + 2640 ∧
      (L.length + 1) * 40 ≤ (ensureAcc acc ng).size ∧
      ∀ w, W64.read (ensureAcc acc ng) w = W64.read acc w := by
  have h1 := R.al; have h2 := R.sz; have h3 := R.cap
  have e1 : (1 : USize).toNat = 1 := by simp
  have e5 : (5 : USize).toNat = 5 := by simp
  have e8 : (8 : USize).toNat = 8 := by simp
  have a1 : (ng + 1).toNat = L.length + 1 := by
    rw [usize_toNat_add_lt _ _ (by rw [e1]; omega), e1, hn]
  have a5 : ((ng + 1) * 5).toNat = (L.length + 1) * 5 := by
    rw [usize_toNat_mul_lt _ _ (by rw [e5, a1]; omega), e5, a1]
  have hu := usize_toNat acc (by omega)
  have hcond : (ng + 1) * 5 ≤ acc.usize / 8 ↔ (L.length + 1) * 5 ≤ acc.size / 8 := by
    rw [USize.le_iff_toNat_le, a5, USize.toNat_div, hu, e8]
  unfold ensureAcc
  by_cases hh : (L.length + 1) * 5 ≤ acc.size / 8
  · rw [ite_eq_left (hcond.mpr hh)]
    exact ⟨h1, by omega, by omega, fun _ => rfl⟩
  · rw [ite_eq_right (fun h => hh (hcond.mp h))]
    have hsz : (acc ++ zeros64 (acc.size / 8 + 320)).size = acc.size + (acc.size / 8 + 320) * 8 := by
      rw [ByteArray.size_append, size_zeros64]
    obtain ⟨g1, g2, g3, g4⟩ := grow_arith _ _ _ h1 h3 hh hb
    rw [hsz]
    exact ⟨g2, g3, g4, fun w => read_grow acc (acc.size / 8 + 320) w h1 g1⟩

/-- Grupo novo com campos zerados. -/
theorem rep_new (R : Rep acc L) (ng : USize) (hn : ng.toNat = L.length)
    (hb : 80 * (L.length + 1) + 2640 < USize.size) (k : Option UInt64) (row : UInt64) (i : Nat)
    (hrow : row = UInt64.ofNat i) :
    Rep (newGroup acc ng (k.getD 0) row) (L ++ [(k, ⟨i, 0, (0, 0)⟩)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := ensureAcc_spec R ng hn hb
  have hs : (ensureAcc acc ng).size < USize.size := by omega
  have e0 := idx0 (ensureAcc acc ng) ng (by rw [hn]; omega) hs
  have e1 : (ng * 5 + 1).toNat = ng.toNat * 5 + 1 := idx_toNat (ensureAcc acc ng) ng 1 (by omega) (by rw [hn]; omega) hs
  have rd : ∀ w, W64.read (newGroup acc ng (k.getD 0) row) w =
      if w = L.length * 5 + 1 then row else if w = L.length * 5 then k.getD 0 else W64.read acc w := by
    intro w
    unfold newGroup
    rw [wr64_eq _ _ _ (by simpa using hs), wr64_eq _ _ _ hs, e0, e1, hn,
      read_write _ _ _ _ (by simpa [W64.size_write] using hs) (by simp only [W64.size_write]; omega),
      read_write _ _ _ _ hs (by omega), h4]
  have hsz : (newGroup acc ng (k.getD 0) row).size = (ensureAcc acc ng).size := by unfold newGroup; simp
  have hl : (L ++ [(k, (⟨i, 0, (0, 0)⟩ : Agg))]).length = L.length + 1 := by simp
  constructor
  · rw [hsz]; exact h1
  · rw [hsz, hl]; exact h2
  · rw [hsz, hl]; exact h3
  · intro j h
    rw [hl] at h
    rw [rd, ite_eq_right (by omega)]
    by_cases e : j = L.length
    · subst e; simp
    · rw [ite_eq_right (by omega), R.key j (by omega), List.getElem_append_left (by omega)]
  · intro j h
    rw [hl] at h
    rw [rd]
    by_cases e : j = L.length
    · subst e; simp [hrow]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), R.first j (by omega), List.getElem_append_left (by omega)]
  · intro j h
    rw [hl] at h
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases e : j = L.length
    · subst e; rw [R.zero _ (by omega)]; simp
    · rw [R.len j (by omega), List.getElem_append_left (by omega)]
  · intro j h
    rw [hl] at h
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases e : j = L.length
    · subst e; rw [R.zero _ (by omega)]; simp
    · rw [R.s j (by omega), List.getElem_append_left (by omega)]
  · intro j h
    rw [hl] at h
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases e : j = L.length
    · subst e; rw [R.zero _ (by omega)]; simp
    · rw [R.c j (by omega), List.getElem_append_left (by omega)]
  · intro w hw
    rw [hl] at hw
    rw [rd, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact R.zero w (by omega)

/-- Grupo novo já com a sua primeira linha (`upd (newGroup …)` do kernel). -/
theorem rep_newUpd (R : Rep acc L) (ng : USize) (hn : ng.toNat = L.length)
    (hb : 80 * (L.length + 1) + 2640 < USize.size) (k : Option UInt64) (row : UInt64)
    (vv : Nat → Bool) (vx : Nat → UInt64) (i : Nat) (hrow : row = UInt64.ofNat i) :
    Rep (upd op (newGroup acc ng (k.getD 0) row) ng (vv i) (vx i)) (L ++ [(k, newAgg op vv vx i)]) := by
  have RN := rep_new R ng hn hb k row i hrow
  apply rep_upd op RN (by have := RN.sz; simp at this; omega) ng (by simp [hn]) vv vx i (by simp)
  intro j h
  by_cases e : j = ng.toNat
  · rw [ite_eq_left e]; subst e; simp [hn, newAgg]
  · rw [ite_eq_right e]
    simp at h
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]

end Tabulean.GAggRep
