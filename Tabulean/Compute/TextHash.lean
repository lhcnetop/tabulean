import Tabulean.Compute.TextEq
import Tabulean.Compute.TextCode
import Tabulean.Compute.Chain

/-! # Hash e igualdade de textos pelos bytes

`TextBuf.hashRow` dá o hash de uma linha lendo o buffer, 8 bytes por vez, sem criar a `String`. Junto com `cmpRow`, deixa procurar textos
de uma coluna em outra sem alocar.

Cada bloco de 8 bytes entra no hash e é misturado (`Chain.mix`). Os até 7 bytes que sobram entram como um número que também guarda quantos
são (`TextCode.code`), e são misturados como os outros. **Um byte que entra sem mistura estraga o hash:** ele empurra para fora bits do
que veio antes, e milhões de textos ficam com poucos hashes.

**Prova:** com os dois buffers válidos (`clean`), linhas de textos iguais têm o mesmo hash (`hashRow_congr`). E textos que só diferem
depois do último bloco inteiro nunca têm o mesmo hash (`hashAt_tail_inj`); em particular, os de até 7 bytes. -/

namespace Tabulean
namespace Utf8

/-- `mix` não junta duas chaves: multiplicar por ímpar e `h ^^^ (h >>> 32)` têm volta. -/
theorem mix_inj {x y : UInt64} (h : Chain.mix x = Chain.mix y) : x = y := by
  have fold : ∀ z : UInt64, (z ^^^ (z >>> 32)) ^^^ ((z ^^^ (z >>> 32)) >>> 32) = z := fun z => by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, BitVec.getLsbD_xor, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    rw [show (UInt64.toBitVec 32 % 64).toNat = 32 from rfl, BitVec.getLsbD_of_ge z.toBitVec (32 + (32 + i)) (by omega)]
    cases z.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD (32 + i) <;> rfl
  have mul : ∀ (c d : UInt64), c * d = 1 → ∀ {x y : UInt64}, x * c = y * c → x = y := fun c d e x y h => by
    have := congrArg (· * d) h
    simpa only [UInt64.mul_assoc, e, UInt64.mul_one] using this
  have unfold1 : ∀ {x y : UInt64}, x ^^^ (x >>> 32) = y ^^^ (y >>> 32) → x = y := fun {x y} h => by rw [← fold x, h, fold y]
  exact mul 0x9E3779B97F4A7C15 17428512612931826493 (by decide) (unfold1 (mul 0xD6E8FEB86659FD93 14982988110149298331 (by decide) (unfold1 h)))

theorem toNat_8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem toNat_sub {p pe : USize} (hp : p.toNat ≤ pe.toNat) : (pe - p).toNat = pe.toNat - p.toNat :=
  USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hp)

theorem word_left {p pe : USize} (hp : p.toNat ≤ pe.toNat) (h : 8 ≤ pe - p) : p.toNat + 8 ≤ pe.toNat ∧ (p + 8).toNat = p.toNat + 8 := by
  have h := USize.le_iff_toNat_le.mp h
  rw [toNat_8, toNat_sub hp] at h
  have := pe.toNat_lt_size
  exact ⟨by omega, by rw [usize_toNat_add_lt _ _ (by rw [toNat_8]; omega), toNat_8]⟩

theorem tail_left {p pe : USize} (hp : p.toNat ≤ pe.toNat) (h : ¬ 8 ≤ pe - p) : (pe - p).toNat ≤ 7 := by
  have h : ¬ (8 : USize).toNat ≤ (pe - p).toNat := fun x => h (USize.le_iff_toNat_le.mpr x)
  rw [toNat_8] at h; omega

/-- Junta os bytes `[p, pe)` a `h`: blocos de 8 e, no fim, os que sobram. -/
def hashGo (a : ByteArray) (p pe : USize) (hp : p.toNat ≤ pe.toNat) (ha : pe.toNat ≤ a.size) (h : UInt64) : UInt64 :=
  if h8 : 8 ≤ pe - p then
    have w := word_left hp h8
    hashGo a (p + 8) pe (by rw [w.2]; exact w.1) ha (Chain.mix (h ^^^ a.ugetUInt64LE p (Nat.le_trans w.1 ha)))
  else Chain.mix (h ^^^ TextCode.code a p (pe - p))
termination_by pe.toNat - p.toNat
decreasing_by rw [w.2]; omega

theorem byteAt_eq {a : ByteArray} {i : Nat} (h : i < a.size) : byteAt a i = a[i] := dite_eq_left h

theorem hashGo_congr (a b : ByteArray) (pe qe : USize) (ha hb) (p q : USize) (hp hq) (h : UInt64) (hl : pe.toNat - p.toNat = qe.toNat - q.toNat)
    (he : ∀ j, j < pe.toNat - p.toNat → byteAt a (p.toNat + j) = byteAt b (q.toNat + j)) : hashGo a p pe hp ha h = hashGo b q qe hq hb h := by
  induction p, hp, h using hashGo.induct (a := a) (pe := pe) (ha := ha) generalizing q with
  | case1 p hp h h8 w ih =>
    have h8' : 8 ≤ qe - q := USize.le_iff_toNat_le.mpr (by rw [toNat_sub hq, ← hl, ← toNat_sub hp]; exact USize.le_iff_toNat_le.mp h8)
    have w' := word_left hq h8'
    have e := word_of_bytes (a := a) (b := b) (p := p) (q := q) (by omega) (by omega) fun j hj => by
      have := he j (by omega); rwa [byteAt_eq (by omega), byteAt_eq (by omega)] at this
    rw [hashGo, hashGo.eq_1 b q, dite_eq_left h8, dite_eq_left h8']
    dsimp only
    rw [← e]
    refine ih (q + 8) _ (by omega) fun j hj => ?_
    have := he (8 + j) (by omega)
    rwa [w.2, w'.2, Nat.add_assoc, Nat.add_assoc]
  | case2 p hp h h8 =>
    have e := toNat_sub hp
    have e' := toNat_sub hq
    have h7 := tail_left hp h8
    have h8' : ¬ 8 ≤ qe - q := fun x => by have := USize.le_iff_toNat_le.mp x; rw [toNat_8] at this; omega
    rw [hashGo, hashGo.eq_1 b q, dite_eq_right h8, dite_eq_right h8']
    have : TextCode.code a p (pe - p) = TextCode.code b q (qe - q) := by
      apply UInt64.toNat_inj.mp
      rw [TextCode.code_eq _ _ _ h7, TextCode.code_eq _ _ _ (by omega), show (qe - q).toNat = (pe - p).toNat by omega]
      exact TextCode.codeNat_congr _ _ _ _ _ fun j hj => he j (by omega)
    rw [this]

theorem xor_left_inj {h x y : UInt64} (e : h ^^^ x = h ^^^ y) : x = y := by
  have := congrArg (h ^^^ ·) e
  simpa only [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor] using this

/-- `k` blocos iguais e menos de 8 bytes depois deles: se os hashes são iguais, os bytes que sobram também são. -/
theorem hashGo_tail_inj (a b : ByteArray) (pe qe : USize) (ha hb) : ∀ (k : Nat) (p q : USize) (hp hq) (h : UInt64),
    p.toNat + 8 * k ≤ pe.toNat → q.toNat + 8 * k ≤ qe.toNat → pe.toNat < p.toNat + 8 * k + 8 → qe.toNat < q.toNat + 8 * k + 8 →
    (∀ j, j < 8 * k → byteAt a (p.toNat + j) = byteAt b (q.toNat + j)) → hashGo a p pe hp ha h = hashGo b q qe hq hb h →
    pe.toNat - p.toNat = qe.toNat - q.toNat ∧ ∀ j, j < pe.toNat - p.toNat → byteAt a (p.toNat + j) = byteAt b (q.toNat + j) := by
  intro k
  induction k with
  | zero =>
    intro p q hp hq h _ _ h1 h2 _ e
    have e1 := toNat_sub hp
    have e2 := toNat_sub hq
    rw [hashGo, hashGo.eq_1 b q, dite_eq_right (fun x => by have := USize.le_iff_toNat_le.mp x; rw [toNat_8] at this; omega),
      dite_eq_right (fun x => by have := USize.le_iff_toNat_le.mp x; rw [toNat_8] at this; omega)] at e
    have e := congrArg UInt64.toNat (xor_left_inj (mix_inj e))
    rw [TextCode.code_eq _ _ _ (by omega), TextCode.code_eq _ _ _ (by omega)] at e
    have := TextCode.codeNat_inj _ _ _ _ _ _ e
    rw [e1, e2] at this
    exact this
  | succ k ih =>
    intro p q hp hq h g1 g2 h1 h2 hb' e
    have p8 : 8 ≤ pe - p := USize.le_iff_toNat_le.mpr (by rw [toNat_8, toNat_sub hp]; omega)
    have q8 : 8 ≤ qe - q := USize.le_iff_toNat_le.mpr (by rw [toNat_8, toNat_sub hq]; omega)
    have w := word_left hp p8
    have w' := word_left hq q8
    have ew := word_of_bytes (a := a) (b := b) (p := p) (q := q) (by omega) (by omega) fun j hj => by
      have := hb' j (by omega); rwa [byteAt_eq (by omega), byteAt_eq (by omega)] at this
    rw [hashGo, hashGo.eq_1 b q, dite_eq_left p8, dite_eq_left q8] at e
    dsimp only at e
    rw [← ew] at e
    obtain ⟨r1, r2⟩ := ih (p + 8) (q + 8) _ _ _ (by omega) (by omega) (by omega) (by omega) (fun j hj => by
      have := hb' (8 + j) (by omega)
      rwa [w.2, w'.2, Nat.add_assoc, Nat.add_assoc]) e
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases h : j < 8
    · exact hb' j (by omega)
    · have := r2 (j - 8) (by omega)
      rwa [w.2, w'.2, Nat.add_assoc, Nat.add_assoc, show 8 + (j - 8) = j by omega] at this

/-- Hash de `a[p, pe)`, com posições menores que `2^32`. Outra semente `z` dá outro hash: textos que se repetem numa não se repetem na outra,
a não ser por acaso. -/
@[inline] def hashAt (a : ByteArray) (p pe : Nat) (hp : p ≤ pe) (ha : pe ≤ a.size) (h2 : pe < 2 ^ 32) (z : UInt64 := 0) : UInt64 :=
  have big := USize.le_size
  hashGo a (USize.ofNat p) (USize.ofNat pe) (by rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; exact hp)
    (by rw [toNat_ofNat_lt (by omega)]; exact ha) (0x9E3779B97F4A7C15 ^^^ z)

theorem byteAt_of_extract {a b : ByteArray} {p pe q qe : Nat} (ha : pe ≤ a.size) (hb : qe ≤ b.size) (h : a.extract p pe = b.extract q qe) (j : Nat)
    (hj : j < pe - p) : byteAt a (p + j) = byteAt b (q + j) := by
  have hs := congrArg ByteArray.size h
  simp only [ByteArray.size_extract] at hs
  have hj1 : j < (a.extract p pe).size := by rw [ByteArray.size_extract]; omega
  have hj2 : j < (b.extract q qe).size := by rw [ByteArray.size_extract]; omega
  have : (a.extract p pe)[j] = (b.extract q qe)[j] := by congr 1
  simp only [ByteArray.getElem_extract] at this
  rw [byteAt_eq (by omega), byteAt_eq (by omega)]; exact this

theorem hashAt_congr (a b : ByteArray) (p pe q qe : Nat) (hp hq ha hb h1 h2) (h : a.extract p pe = b.extract q qe) (z : UInt64 := 0) :
    hashAt a p pe hp ha h1 z = hashAt b q qe hq hb h2 z := by
  have hs := congrArg ByteArray.size h
  simp only [ByteArray.size_extract] at hs
  have big := USize.le_size
  have e1 := toNat_ofNat_lt (n := p) (by omega)
  have e2 := toNat_ofNat_lt (n := pe) (by omega)
  have e3 := toNat_ofNat_lt (n := q) (by omega)
  have e4 := toNat_ofNat_lt (n := qe) (by omega)
  refine hashGo_congr _ _ _ _ _ _ _ _ _ _ _ (by omega) fun j hj => ?_
  rw [e1, e3]
  exact byteAt_of_extract ha hb h j (by omega)

/-- **Textos que só diferem depois do último bloco inteiro de 8 bytes não têm o mesmo hash.** -/
theorem hashAt_tail_inj (a b : ByteArray) (p pe q qe : Nat) (hp hq ha hb h1 h2) (z : UInt64) (k : Nat) (hk : (pe - p) / 8 = k) (hk' : (qe - q) / 8 = k)
    (hx : a.extract p (p + 8 * k) = b.extract q (q + 8 * k)) (e : hashAt a p pe hp ha h1 z = hashAt b q qe hq hb h2 z) :
    a.extract p pe = b.extract q qe := by
  have big := USize.le_size
  have e1 := toNat_ofNat_lt (n := p) (by omega)
  have e2 := toNat_ofNat_lt (n := pe) (by omega)
  have e3 := toNat_ofNat_lt (n := q) (by omega)
  have e4 := toNat_ofNat_lt (n := qe) (by omega)
  obtain ⟨r1, r2⟩ := hashGo_tail_inj a b _ _ _ _ k _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by rw [e1, e3]; exact byteAt_of_extract (by omega) (by omega) hx j (by omega)) e
  rw [e1, e2, e3, e4] at r1
  rw [e1, e2, e3] at r2
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]; omega
  · intro j hj hj'
    simp only [ByteArray.size_extract] at hj hj'
    have := r2 j (by omega)
    rw [byteAt_eq (by omega), byteAt_eq (by omega)] at this
    simp only [ByteArray.getElem_extract]
    exact this

/-- Hash de um texto: o dos seus bytes. -/
def hashStr (x : String) : UInt64 :=
  let b := x.toByteArray
  if h : b.size < 2 ^ 32 then hashAt b 0 b.size (Nat.zero_le _) (Nat.le_refl _) h else 0

end Utf8

namespace TextBuf
variable {n m : Nat}

/-- Hash do texto da linha `i`. -/
@[inline] def hashRow (s : TextBuf n) (i : Fin n) : UInt64 :=
  if h : s.rowOk i = true then Utf8.hashAt s.data (s.start i) (s.stop i) (rowOk_iff h).1 (rowOk_iff h).2.1 (s.stop_lt i) else Utf8.hashStr (s.load i)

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
    exact Utf8.hashAt_congr _ _ _ _ _ _ hk.1 (Nat.zero_le _) _ _ _ _ (by rw [← e, ByteArray.extract_zero_size])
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
