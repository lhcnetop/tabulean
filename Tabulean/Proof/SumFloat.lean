import Tabulean.Proof.AccRep

/-! # As somas de um bloco em `FloatArray`

`GAgg.aggFloat` guarda a soma de cada grupo num `FloatArray`, e as outras palavras no acumulador de sempre. `Par` diz que os dois juntos guardam
o que o acumulador de `aggDirect` guardaria; `Par.upd` e `Par.new` mantêm isso a cada linha, e `gravaSomas_spec` devolve as somas ao acumulador
no fim do bloco. O teorema do laço é `aggFloat_good` (`Proof/LocalAgg.lean`). -/

namespace Tabulean.GAgg

/-- O valor na posição `j`, ou zero. -/
def fat (fs : FloatArray) (j : Nat) : Float := fs.data.getD j 0

theorem uget_fat (fs : FloatArray) (g : USize) (h : g.toNat < fs.size) : fs.uget g h = fat fs g.toNat := by
  obtain ⟨d⟩ := fs
  have h' : g.toNat < d.size := h
  show d[g.toNat] = d.getD g.toNat 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']; rfl

theorem fat_uset (fs : FloatArray) (g : USize) (x : Float) (h : g.toNat < fs.size) (j : Nat) :
    fat (fs.uset g x h) j = if j = g.toNat then x else fat fs j := by
  obtain ⟨d⟩ := fs
  have h' : g.toNat < d.size := h
  show (d.set g.toNat x h').getD j 0 = if j = g.toNat then x else d.getD j 0
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  by_cases e : j = g.toNat
  · rw [ite_eq_left e, ite_eq_left e.symm]; rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

theorem size_uset (fs : FloatArray) (g : USize) (x : Float) (h : g.toNat < fs.size) : (fs.uset g x h).size = fs.size := by
  obtain ⟨d⟩ := fs; exact Array.size_set ..

theorem fat_push (fs : FloatArray) (x : Float) (j : Nat) : fat (fs.push x) j = if j = fs.size then x else fat fs j := by
  obtain ⟨d⟩ := fs
  show (d.push x).getD j 0 = if j = d.size then x else d.getD j 0
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem size_push (fs : FloatArray) (x : Float) : (fs.push x).size = fs.size + 1 := by
  obtain ⟨d⟩ := fs; exact Array.size_push ..

theorem fat_oob (fs : FloatArray) (j : Nat) (h : fs.size ≤ j) : fat fs j = 0 := by
  obtain ⟨d⟩ := fs
  show d.getD j 0 = 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]; rfl

theorem usizeF_lt {fs : FloatArray} {g : USize} (hs : fs.size < USize.size) (h : g.toNat < fs.size) : g < fs.usize := by
  rw [USize.lt_iff_toNat_lt]
  simp only [FloatArray.usize, Nat.toUSize, USize.toNat_ofNat']
  rwa [Nat.mod_eq_of_lt hs]

theorem somaEm_spec (fs : FloatArray) (g : USize) (x : Float) (hs : fs.size < USize.size) (h : g.toNat < fs.size) :
    (somaEm fs g x).size = fs.size ∧ ∀ j, fat (somaEm fs g x) j = if j = g.toNat then fat fs j + x else fat fs j := by
  unfold somaEm
  rw [dite_eq_left (usizeF_lt hs h)]
  refine ⟨size_uset .., fun j => ?_⟩
  rw [fat_uset, uget_fat]
  split
  · rename_i e; rw [e]
  · rfl

end Tabulean.GAgg

namespace Tabulean.GAggRep
open Raw GAgg GAggSpec

theorem zeroBits : (0 : Float).toBits = 0 := by decide +kernel

theorem size_conta (a : ByteArray) (g : USize) (hv : Bool) : (conta a g hv).size = a.size := by
  unfold conta; cases hv <;> simp

/-- As palavras depois de `conta`. -/
theorem read_conta (a : ByteArray) (g : USize) (hv : Bool) (w : Nat) (hc : (g.toNat * 5 + 5) * 8 ≤ a.size) (hs : a.size < USize.size) :
    W64.read (conta a g hv) w =
      if w = g.toNat * 5 + 2 then W64.read a w + 1 else if hv = true ∧ w = g.toNat * 5 + 4 then W64.read a w + 1 else W64.read a w := by
  have e2 : (g * 5 + 2).toNat = g.toNat * 5 + 2 := idx_toNat a g 2 (by omega) hc hs
  have e4 : (g * 5 + 4).toNat = g.toNat * 5 + 4 := idx_toNat a g 4 (by omega) hc hs
  unfold conta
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
    rw [rd64_eq a1 _ (by omega), wr64_eq a1 _ _ (by omega), e4, read_write _ _ _ _ (by omega) (by omega)]
    simp only [← ha1, read_write a _ _ _ hs (show (g.toNat * 5 + 2 + 1) * 8 ≤ a.size by omega)]
    by_cases h2 : w = g.toNat * 5 + 2
    · subst h2; simp
    · by_cases h4 : w = g.toNat * 5 + 4
      · subst h4; simp
      · simp [h2, h4]

/-- `acc` e as somas `fs` guardam, juntos, o que `a` guarda. A palavra da soma em `acc` fica em zero. -/
structure Par (acc : ByteArray) (fs : FloatArray) (a : ByteArray) (ng : Nat) : Prop where
  sz : acc.size = a.size
  fsz : fs.size = ng
  z : ∀ w, w % 5 = 3 → W64.read acc w = 0
  rd : ∀ w, W64.read a w = if w % 5 = 3 then (fat fs (w / 5)).toBits else W64.read acc w

theorem Par.upd {acc a : ByteArray} {fs : FloatArray} {ng : Nat} (P : Par acc fs a ng) (g : USize) (hg : g.toNat < ng) (hv : Bool) (x : UInt64)
    (hc : (g.toNat * 5 + 5) * 8 ≤ a.size) (hs : a.size < USize.size) (hng : ng < USize.size) :
    Par (conta acc g hv) (if hv then somaEm fs g (Float.ofBits x) else fs) (GAgg.upd .sumF a g hv x) ng := by
  have hf := P.fsz
  have S := somaEm_spec fs g (Float.ofBits x) (by omega) (by omega)
  have rc := fun w => read_conta acc g hv w (by rw [P.sz]; exact hc) (by rw [P.sz]; exact hs)
  refine ⟨by rw [size_conta, size_upd]; exact P.sz, ?_, fun w h3 => by rw [rc, ite_eq_right (by omega), ite_eq_right (by omega)]; exact P.z w h3, fun w => ?_⟩
  · split
    · rw [S.1]; exact hf
    · exact hf
  rw [read_upd .sumF a g hv x w hc hs, rc]
  by_cases h3 : w % 5 = 3
  · rw [ite_eq_left h3, ite_eq_right (by omega), P.rd w, ite_eq_left h3]
    cases hv with
    | false => simp
    | true =>
      simp only [true_and, ite_true, S.2]
      by_cases e : w = g.toNat * 5 + 3
      · rw [ite_eq_left e, ite_eq_left (by omega)]
        show (Float.ofBits (Float.toBits _) + Float.ofBits x).toBits = _
        rw [Float.ofBits_toBits]
      · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h3]
    have r := P.rd w
    rw [ite_eq_right h3] at r
    rw [r]
    by_cases h2 : w = g.toNat * 5 + 2
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (by omega)]; rfl

theorem Par.new {acc a : ByteArray} {fs : FloatArray} {L : List (Option UInt64 × Agg)} {ng : USize} (P : Par acc fs a ng.toNat) (R : Rep a L)
    (hn : ng.toNat = L.length) (hb : 80 * (L.length + 1) + 2640 < USize.size) (k row : UInt64) (hv : Bool) (x : UInt64) :
    Par (conta (newGroup acc ng k row) ng hv) (fs.push (if hv then 0 + Float.ofBits x else 0)) (GAgg.upd .sumF (newGroup a ng k row) ng hv x) (ng.toNat + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := ensureAcc_spec R ng hn hb
  have hf := P.fsz
  have es : (ensureAcc acc ng).size = (ensureAcc a ng).size := by
    unfold ensureAcc
    have : acc.usize = a.usize := by simp only [ByteArray.usize, P.sz]
    rw [this]; split <;> simp [P.sz]
  have h4' : ∀ w, W64.read (ensureAcc acc ng) w = W64.read acc w := by
    intro w
    unfold ensureAcc at es ⊢
    split
    · rfl
    · rename_i hh
      have : ensureAcc a ng = a ++ zeros64 (a.size / 8 + 320) := by
        unfold ensureAcc
        rw [ite_eq_right (by rwa [show a.usize = acc.usize by simp only [ByteArray.usize, P.sz]])]
      rw [this] at h2
      simp only [ByteArray.size_append, size_zeros64] at h2
      exact read_grow acc _ w (by rw [P.sz]; exact R.al) (by rw [P.sz]; exact Nat.lt_of_le_of_lt h2 hb)
  have hs : (ensureAcc a ng).size < USize.size := by omega
  have rdn : ∀ (b : ByteArray), b.size = (ensureAcc a ng).size → ∀ w, W64.read (wr64 (wr64 b (ng * 5) k) (ng * 5 + 1) row) w =
      if w = ng.toNat * 5 + 1 then row else if w = ng.toNat * 5 then k else W64.read b w := by
    intro b hbz w
    have e0 := idx0 b ng (by rw [hn]; omega) (by omega)
    have e1 : (ng * 5 + 1).toNat = ng.toNat * 5 + 1 := idx_toNat b ng 1 (by omega) (by rw [hn]; omega) (by omega)
    rw [wr64_eq _ _ _ (by simp; omega), wr64_eq _ _ _ (by omega), e0, e1,
      read_write _ _ _ _ (by simp only [W64.size_write]; omega) (by simp only [W64.size_write]; omega),
      read_write _ _ _ _ (by omega) (by omega)]
  have P' : Par (newGroup acc ng k row) (fs.push 0) (newGroup a ng k row) (ng.toNat + 1) := by
    refine ⟨by unfold newGroup; simp [es], by rw [GAgg.size_push, hf], fun w h3 => ?_, fun w => ?_⟩
    · unfold newGroup
      rw [rdn _ es, h4', ite_eq_right (by omega), ite_eq_right (by omega)]; exact P.z w h3
    unfold newGroup
    simp only [rdn _ es, rdn _ rfl, h4, h4', fat_push]
    have r := P.rd w
    by_cases h3 : w % 5 = 3
    · rw [ite_eq_left h3] at r ⊢
      rw [ite_eq_right (by omega), ite_eq_right (by omega), r]
      split
      · rename_i e; rw [fat_oob _ _ (by omega)]
      · rfl
    · rw [ite_eq_right h3] at r ⊢
      rw [r]
  have Q := P'.upd ng (Nat.lt_succ_self _) hv x (by unfold newGroup; simp; omega) (by unfold newGroup; simp; omega) (by omega)
  refine ⟨Q.sz, by rw [GAgg.size_push, hf], Q.z, fun w => ?_⟩
  rw [Q.rd w]
  congr 2
  cases hv with
  | false => rfl
  | true =>
    simp only [ite_true]
    rw [(somaEm_spec _ _ _ (by rw [GAgg.size_push]; omega) (by rw [GAgg.size_push]; omega)).2, fat_push, fat_push, hf]
    split <;> rfl

theorem gravaSomas_spec (fs : FloatArray) (ng : USize) (hf : fs.size = ng.toNat) :
    ∀ (r : Nat) (g : USize) (acc : ByteArray), ng.toNat - g.toNat = r → ng.toNat * 40 ≤ acc.size → acc.size < USize.size →
      (gravaSomas fs g ng acc).size = acc.size ∧
      ∀ w, W64.read (gravaSomas fs g ng acc) w = if w % 5 = 3 ∧ g.toNat ≤ w / 5 ∧ w / 5 < ng.toNat then (fat fs (w / 5)).toBits else W64.read acc w := by
  intro r
  induction r with
  | zero =>
    intro g acc hr _ _
    unfold gravaSomas
    rw [dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    exact ⟨rfl, fun w => by rw [ite_eq_right (by omega)]⟩
  | succ r ih =>
    intro g acc hr hc hs
    have hlt : g < ng := by rw [USize.lt_iff_toNat_lt]; omega
    have hsu := usize_toNat_succ g ng hlt
    unfold gravaSomas
    rw [dite_eq_left hlt, dite_eq_left (usizeF_lt (by omega) (by omega)), uget_fat]
    obtain ⟨z, R⟩ := ih (g + 1) (wr64 acc (g * 5 + 3) (fat fs g.toNat).toBits) (by omega) (by simpa using hc) (by simpa using hs)
    refine ⟨by rw [z]; simp, fun w => ?_⟩
    have e3 : (g * 5 + 3).toNat = g.toNat * 5 + 3 := idx_toNat acc g 3 (by omega) (by omega) hs
    rw [R, wr64_eq _ _ _ hs, e3, read_write _ _ _ _ hs (by omega), hsu]
    by_cases e : w = g.toNat * 5 + 3
    · rw [ite_eq_right (by omega), ite_eq_left e, ite_eq_left (by omega), show w / 5 = g.toNat by omega]
    · rw [ite_eq_right e]
      congr 1
      apply propext; constructor <;> intro h <;> omega

theorem par_empty : Par (zeros64 320) (.emptyWithCapacity 64) (zeros64 320) (0 : USize).toNat := by
  have z : ∀ w, W64.read (zeros64 320) w = 0 := fun w => (rep_empty (Nat.lt_of_lt_of_le (by decide) USize.le_size)).zero w (Nat.zero_le _)
  refine ⟨rfl, by simp; rfl, fun w _ => z w, fun w => ?_⟩
  split
  · rw [fat_oob _ _ (Nat.zero_le _), zeroBits, z]
  · rfl

end Tabulean.GAggRep
