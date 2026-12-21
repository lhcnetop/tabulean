import Tabulean.Compute.TextEq
import Tabulean.Compute.Chain

/-! # Hash e igualdade de textos pelos bytes

`TextBuf.hashRow` dá o hash de uma linha lendo o buffer, 8 bytes por vez, sem criar a `String`. Junto com `cmpRow`, deixa procurar textos
de uma coluna em outra sem alocar.

**Prova:** com os dois buffers válidos (`clean`), linhas de textos iguais têm o mesmo hash (`hashRow_congr`). -/

namespace Tabulean
namespace Utf8

/-- Junta os bytes `[p, pe)` a `h`, um por vez. -/
def hashB (a : ByteArray) (p pe : USize) (ha : pe.toNat ≤ a.size) (h : UInt64) : UInt64 :=
  if hp : p < pe then
    have hp' := USize.lt_iff_toNat_lt.mp hp
    hashB a (p + 1) pe ha (h * 256 + (a.uget p (by omega)).toUInt64)
  else h
termination_by pe.toNat - p.toNat
decreasing_by rw [usize_toNat_succ p pe hp]; omega

/-- Junta os bytes `[p, pe)` a `h`, 8 por vez, e os que sobram um por vez. -/
def hashW (a : ByteArray) (p pe : USize) (ha : pe.toNat ≤ a.size) (h : UInt64) : Nat → UInt64
  | 0 => hashB a p pe ha h
  | k + 1 =>
    if hp : p.toNat + 8 ≤ pe.toNat then hashW a (p + 8) pe ha (Chain.mix (h ^^^ a.ugetUInt64LE p (by omega))) k
    else hashB a p pe ha h

theorem hashB_congr (a b : ByteArray) (pe qe : USize) (ha hb) (p q : USize) (h : UInt64) (hl : pe.toNat - p.toNat = qe.toNat - q.toNat)
    (he : ∀ j (hj : j < pe.toNat - p.toNat), a[p.toNat + j]'(by omega) = b[q.toNat + j]'(by omega)) : hashB a p pe ha h = hashB b q qe hb h := by
  induction e : pe.toNat - p.toNat generalizing p q h with
  | zero =>
    rw [hashB, hashB, dite_eq_right (fun x => by have := USize.lt_iff_toNat_lt.mp x; omega),
      dite_eq_right (fun x => by have := USize.lt_iff_toNat_lt.mp x; omega)]
  | succ m ih =>
    have hp : p < pe := USize.lt_iff_toNat_lt.mpr (by omega)
    have hq : q < qe := USize.lt_iff_toNat_lt.mpr (by omega)
    rw [hashB, hashB, dite_eq_left hp, dite_eq_left hq]
    have h0 := he 0 (by omega)
    simp only [Nat.add_zero] at h0
    have e1 := usize_toNat_succ p pe hp
    have e2 := usize_toNat_succ q qe hq
    have hw : a.uget p (by omega) = b.uget q (by omega) := h0
    simp only [hw]
    refine ih (p + 1) (q + 1) _ (by omega) (fun j hj => ?_) (by omega)
    have := he (j + 1) (by omega)
    simp only [e1, e2, Nat.add_assoc, Nat.add_comm 1 j]
    exact this

theorem hashW_congr (a b : ByteArray) (pe qe : USize) (ha hb) (k : Nat) (p q : USize) (h : UInt64) (hl : pe.toNat - p.toNat = qe.toNat - q.toNat)
    (he : ∀ j (hj : j < pe.toNat - p.toNat), a[p.toNat + j]'(by omega) = b[q.toNat + j]'(by omega)) : hashW a p pe ha h k = hashW b q qe hb h k := by
  induction k generalizing p q h with
  | zero => exact hashB_congr a b pe qe ha hb p q h hl he
  | succ k ih =>
    unfold hashW
    by_cases hp : p.toNat + 8 ≤ pe.toNat
    · have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
      have e1 : (p + 8).toNat = p.toNat + 8 := by
        have := pe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
      have e2 : (q + 8).toNat = q.toNat + 8 := by
        have := qe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
      rw [dite_eq_left hp, dite_eq_left (by omega : q.toNat + 8 ≤ qe.toNat),
        word_of_bytes (a := a) (b := b) (p := p) (q := q) (by omega) (by omega) fun j hj => he j (by omega)]
      refine ih (p + 8) (q + 8) _ (by omega) fun j hj => ?_
      have := he (8 + j) (by omega)
      simp only [e1, e2, Nat.add_assoc]
      exact this
    · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ q.toNat + 8 ≤ qe.toNat)]
      exact hashB_congr a b pe qe ha hb p q h hl he

/-- Hash de `a[p, pe)`, com posições menores que `2^32`. -/
@[inline] def hashAt (a : ByteArray) (p pe : Nat) (ha : pe ≤ a.size) (h2 : pe < 2 ^ 32) : UInt64 :=
  hashW a (USize.ofNat p) (USize.ofNat pe) (by rw [toNat_ofNat_lt (Nat.lt_of_lt_of_le h2 USize.le_size)]; exact ha) (UInt64.ofNat (pe - p)) (pe - p)

theorem hashAt_congr (a b : ByteArray) (p pe q qe : Nat) (ha hb h1 h2) (hp : p ≤ pe) (hq : q ≤ qe) (h : a.extract p pe = b.extract q qe) :
    hashAt a p pe ha h1 = hashAt b q qe hb h2 := by
  have hs := congrArg ByteArray.size h
  simp only [ByteArray.size_extract] at hs
  have big := USize.le_size
  have e1 := toNat_ofNat_lt (n := p) (by omega)
  have e2 := toNat_ofNat_lt (n := pe) (by omega)
  have e3 := toNat_ofNat_lt (n := q) (by omega)
  have e4 := toNat_ofNat_lt (n := qe) (by omega)
  unfold hashAt
  rw [show pe - p = qe - q by omega]
  refine hashW_congr _ _ _ _ _ _ _ _ _ _ (by omega) fun j hj => ?_
  have hj1 : j < (a.extract p pe).size := by rw [ByteArray.size_extract]; omega
  have hj2 : j < (b.extract q qe).size := by rw [ByteArray.size_extract]; omega
  have : (a.extract p pe)[j] = (b.extract q qe)[j] := by congr 1
  simp only [ByteArray.getElem_extract] at this
  simp only [e1, e3]
  exact this

/-- Hash de um texto: o dos seus bytes. -/
def hashStr (x : String) : UInt64 :=
  let b := x.toByteArray
  if h : b.size < 2 ^ 32 then hashAt b 0 b.size (Nat.le_refl _) h else 0

end Utf8

namespace TextBuf
variable {n m : Nat}

/-- Hash do texto da linha `i`. -/
@[inline] def hashRow (s : TextBuf n) (i : Fin n) : UInt64 :=
  if h : s.rowOk i = true then Utf8.hashAt s.data (s.start i) (s.stop i) (rowOk_iff h).2.1 (s.stop_lt i) else Utf8.hashStr (s.load i)

/-- Num buffer válido, `hashRow` só depende do texto. -/
theorem hashRow_eq {s : TextBuf n} (hc : s.clean = true) (i : Fin n) : s.hashRow i = Utf8.hashStr (s.load i) := by
  unfold hashRow
  split
  · rename_i h
    have e := toByteArray_load hc h
    have hk := rowOk_iff h
    have hz := congrArg ByteArray.size e
    rw [ByteArray.size_extract] at hz
    have := s.stop_lt i
    unfold Utf8.hashStr
    simp only
    rw [dite_eq_left (by omega)]
    exact Utf8.hashAt_congr _ _ _ _ _ _ _ _ _ _ hk.1 (Nat.zero_le _) (by rw [← e, ByteArray.extract_zero_size])
  · rfl

/-- O texto da linha `i` de `a` é o da linha `j` de `b`? -/
@[inline] def eqRow (a : TextBuf n) (b : TextBuf m) (i : Fin n) (j : Fin m) : Bool :=
  if h : a.rowOk i = true ∧ b.rowOk j = true then
    a.stop i - a.start i == b.stop j - b.start j &&
      Utf8.cmpFast a.data b.data (a.start i) (a.stop i) (b.start j) (b.stop j) (rowOk_iff h.1).2.1 (rowOk_iff h.2).2.1
        (a.start_lt i) (a.stop_lt i) (b.start_lt j) (b.stop_lt j) == .eq
  else b.load j == a.load i

theorem eqRow_eq {a : TextBuf n} {b : TextBuf m} (ha : a.clean = true) (hb : b.clean = true) (i : Fin n) (j : Fin m) :
    a.eqRow b i j = (b.load j == a.load i) := by
  unfold eqRow
  split
  · rename_i h
    have hi := rowOk_iff h.1
    have hj := rowOk_iff h.2
    have e1 := toByteArray_load ha h.1
    have e2 := toByteArray_load hb h.2
    rw [Utf8.cmpFast_eq, ← e1, ← e2, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, Std.compare_eq_iff_eq, String.toByteArray_inj]
    constructor
    · intro x; exact x.2.symm
    · intro x
      refine ⟨?_, x.symm⟩
      have := congrArg (fun s => s.toByteArray.size) x
      simp only [e1, e2, ByteArray.size_extract] at this
      omega
  · rfl

theorem hashRow_congr {a : TextBuf n} {b : TextBuf m} (ha : a.clean = true) (hb : b.clean = true) (i : Fin n) (j : Fin m)
    (h : a.eqRow b i j = true) : b.hashRow j = a.hashRow i := by
  rw [eqRow_eq ha hb] at h
  rw [hashRow_eq ha, hashRow_eq hb, beq_iff_eq.mp h]

end TextBuf
end Tabulean
