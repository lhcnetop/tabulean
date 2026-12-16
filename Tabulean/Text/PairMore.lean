import Tabulean.Text.Pair
import Tabulean.Text.JaroLoop
import Tabulean.Text.TrigramSort

/-! # Jaro-Winkler, Hamming, começo em comum e maior subsequência comum, por coluna -/

namespace Tabulean
open Utf8 Text

namespace Text

theorem toInt64_ofNat (n : Nat) : (UInt64.ofNat n).toInt64 = Int64.ofNat n := UInt64.toInt64_ofNat' ..

/-! ## Hamming -/

@[inline] def sameLenRow : PairRow Bool (fun l r => decide (l.length = r.length)) where
  run a b asc p pe q qe ha hb := lenU a asc p pe ha.size == lenU b asc q qe hb.size
  ok ha hb hl hr := by
    have s1 := ha.small; have s2 := hb.small
    have e1 := lenU_ok ha.ascii hl (by omega)
    have e2 := lenU_ok hb.ascii hr (by omega)
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, ← e1, ← e2, USize.toNat_inj]

@[inline] def diffsRow : PairRow Int64 (fun l r => Int64.ofNat (diffs l r)) where
  run a b _ p pe q qe ha hb := (diffGo a b pe qe ha.size hb.size (pe - p).toNat p q 0).toInt64
  ok {a b asc p pe q qe l r} ha hb hl hr := by
    have := hl.length_le
    rw [diffGo_ok _ _ _ _ _ _ hl hr (by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hl.le)]; exact this), UInt64.zero_add, toInt64_ofNat]

/-- Distância de Hamming, em caracteres: as posições diferentes. `none` se os comprimentos diferem. -/
def hamming (a b : String) : Option Nat := hammingList a.toList b.toList

def hammingK : Kern2 (t := .utf8) (u := .utf8) (v := .int64) (fun x y => (hamming x y).map Int64.ofNat) :=
  .pairOpt (v := .int64) (sameLenRow.col (v := .bool) _ fun _ _ => rfl) (diffsRow.col (v := .int64) _ fun _ _ => rfl) _ fun x y => by
    simp only [hamming, hammingList, decide_eq_true_eq]; split <;> rfl

/-! ## Começo em comum -/

@[inline] def prefixRow : PairRow Int64 (fun l r => Int64.ofNat (prefixLen l r)) where
  run a b asc p pe q qe ha hb := (prefixU a b asc p pe q qe ha hb).toInt64
  ok ha hb hl hr := by rw [prefixU_ok ha hb hl hr, toInt64_ofNat]

/-- Quantos caracteres do começo os dois textos têm em comum. -/
def commonPrefixLen (a b : String) : Nat := prefixLen a.toList b.toList

def commonPrefixLenK : Kern2 (t := .utf8) (u := .utf8) (v := .int64) (fun x y => some (Int64.ofNat (commonPrefixLen x y))) :=
  .pair (v := .int64) (prefixRow.col (v := .int64) _ fun _ _ => rfl) _ (fun _ _ => rfl)

/-! ## Maior subsequência comum -/

@[inline] def lcsRow : PairRow Int64 (fun l r => Int64.ofNat (lcs l r)) where
  run a b asc p pe q qe ha hb := (lcsU a b asc p pe q qe ha hb).toInt64
  ok ha hb hl hr := by rw [lcsU_ok ha hb hl hr, toInt64_ofNat]

/-- O comprimento da maior subsequência comum, em caracteres.

Com textos de 1 GiB ou mais, usa a própria definição, que nesse tamanho não termina em tempo útil. -/
def lcsLen (a b : String) : Nat :=
  if h : a.toByteArray.size < 2 ^ 30 ∧ b.toByteArray.size < 2 ^ 30 then
    (lcsU a.toByteArray b.toByteArray false 0 (USize.ofNat a.toByteArray.size) 0 (USize.ofNat b.toByteArray.size) (rowAt_string a h.1) (rowAt_string b h.2)).toNat
  else lcs a.toList b.toList

/-- **Especificação de `lcsLen`**: é a definição. -/
theorem lcsLen_spec (a b : String) : lcsLen a b = lcs a.toList b.toList := by
  unfold lcsLen
  split
  · rename_i h
    have s := span_string a h.1
    have := lcs_le a.toList b.toList
    have := s.length_le; have := s.size
    rw [lcsU_ok _ _ s (span_string b h.2), UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  · rfl

def lcsLenK : Kern2 (t := .utf8) (u := .utf8) (v := .int64) (fun x y => some (Int64.ofNat (lcsLen x y))) :=
  have h := fun x y => congrArg Int64.ofNat (lcsLen_spec x y)
  .pair (v := .int64) (lcsRow.col (v := .int64) _ h) _ h

/-! ## Jaro-Winkler -/

/-- Os códigos dos caracteres de `d[p, e)`. O número é o limite de passos. -/
def charsGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) : Nat → (p : USize) → Array Nat → Array Nat
  | 0, _, o => o
  | f + 1, p, o =>
    if h : p < e then
      let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
      if z < 0x80 then charsGo d e he f (p + 1) (o.push (Char.ofUInt8 z).toNat)
      else charsGo d e he f (nextU d p e he) (o.push (charU d p e he).toNat)
    else o

theorem charsGo_ok {d : ByteArray} {e : USize} {he} (f : Nat) (p : USize) (o : Array Nat) (l : List Char) (h : Span d p e l) (hf : l.length ≤ f) :
    (charsGo d e he f p o).toList = o.toList ++ l.map Char.toNat := by
  induction f generalizing p o l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [charsGo]
  | succ f ih =>
    unfold charsGo
    cases l with
    | nil =>
      have := h.nil_iff.mpr rfl
      subst this
      rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega)]; simp
    | cons c l =>
      obtain ⟨h1, z1, k1⟩ := h.ascii
      simp only [List.length_cons] at hf
      rw [dite_eq_left h1]
      simp only at z1 k1 ⊢
      split
      · rename_i hz
        obtain ⟨c1, s1⟩ := k1 hz
        rw [ih _ _ l s1 (by omega), c1]; simp
      · rename_i hz
        rw [ih _ _ l h.next (by omega), h.char (by rw [← z1]; exact hz)]; simp

def CodesOk (a : Array Nat) (l : List Char) : Prop := a.toList = l.map Char.toNat

/-- Os códigos de um texto. -/
def codesOf (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) : Array Nat := charsGo d e he (e - p).toNat p (Array.emptyWithCapacity (e - p).toNat)

theorem codesOf_ok {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) : CodesOk (codesOf d p e h.size) l := by
  have := h.length_le
  unfold CodesOk codesOf
  rw [charsGo_ok _ _ _ l h (by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h.le)]; exact this)]; rfl

def codesSlow (l : List Char) : Array Nat := (l.map Char.toNat).toArray
theorem codesSlow_ok (l : List Char) : CodesOk (codesSlow l) l := rfl

/-- Similaridade de Jaro-Winkler, entre 0 e 1. -/
def jaroWinkler (a b : String) : Float := jaroWinklerA (codesSlow a.toList) (codesSlow b.toList)

theorem jaroA_ok {a b : Array Nat} {l m : List Char} (ha : CodesOk a l) (hb : CodesOk b m) : jaroWinklerA a b = jaroWinklerList (l.map Char.toNat) (m.map Char.toNat) := by
  have key : ∀ {a : Array Nat} {l}, CodesOk a l → ∀ x ∈ a.toList, x ≠ gone := by
    intro a l h x hx
    rw [h] at hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    have := char_lt c; unfold gone; omega
  rw [jaroWinklerA_ok (key ha) (key hb), ha, hb]

/-- **Especificação de `jaroWinkler`**: é a definição sobre listas, `jaroWinklerList`. -/
theorem jaroWinkler_spec (a b : String) : jaroWinkler a b = jaroWinklerList (a.toList.map Char.toNat) (b.toList.map Char.toNat) :=
  jaroA_ok (codesSlow_ok _) (codesSlow_ok _)

/-- O rascunho do Jaro-Winkler: as cabeças das listas estão em zero. -/
abbrev JPad := {t : ByteArray // ∃ h : t.size = 24581 * 8, ∀ c, c < 4096 → Pad.at ⟨t, h⟩ c = 0}

/-- Põe no rascunho os códigos dos dois textos, e quantos são. -/
@[inline] def jaroLoad (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (t : Pad) : Pad :=
  let t := t.put 16384 (by decide) 0
  let t := charFold (putCode 4096 (by decide)) (fun t k => t.put 16385 (by decide) k) a pe ha p 0 t
  charFold (putCode 8192 (by decide)) (fun t k => t.put 16386 (by decide) k) b qe hb q 0 t

theorem loadA (u : List UInt64) (t : Pad) (hu : u.length ≤ 4096) :
    let t' := foldK (putCode 4096 (by decide)) (fun t k => t.put 16385 (by decide) k) u 0 t
    Area t' 4096 u ∧ t'.at 16385 = UInt64.ofNat u.length ∧ (t'.at 16384 = 0 → t.at 16384 = 0 ∧ ∀ x ∈ u, x.toNat < 4096) ∧
      ∀ i, i < 4096 ∨ 8192 ≤ i → i ≠ 16384 → i ≠ 16385 → t'.at i = t.at i := by
  have h := load_ok (b := 4096) (s := 16385) (by decide) (by decide) u [] t (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp only [List.length_nil]; omega)
  simp only [List.nil_append] at h
  exact h

theorem loadB (u : List UInt64) (t : Pad) (hu : u.length ≤ 4096) :
    let t' := foldK (putCode 8192 (by decide)) (fun t k => t.put 16386 (by decide) k) u 0 t
    Area t' 8192 u ∧ t'.at 16386 = UInt64.ofNat u.length ∧ (t'.at 16384 = 0 → t.at 16384 = 0 ∧ ∀ x ∈ u, x.toNat < 4096) ∧
      ∀ i, i < 8192 ∨ 12288 ≤ i → i ≠ 16384 → i ≠ 16386 → t'.at i = t.at i := by
  have h := load_ok (b := 8192) (s := 16386) (by decide) (by decide) u [] t (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simp only [List.length_nil]; omega)
  simp only [List.nil_append] at h
  exact h

theorem jaroLoad_ok {a b : ByteArray} {p pe q qe : USize} (ha hb) (hp : p.toNat ≤ pe.toNat) (hq : q.toNat ≤ qe.toNat) (h : pe - p ≤ 4096 ∧ qe - q ≤ 4096) {t : Pad}
    (ht : ∀ c, c < 4096 → t.at c = 0) :
    let t' := jaroLoad a b p pe q qe ha hb t
    let u := chL (bs a p.toNat pe.toNat)
    let v := chL (bs b q.toNat qe.toNat)
    u.length ≤ 4096 ∧ v.length ≤ 4096 ∧ Area t' 4096 u ∧ Area t' 8192 v ∧ t'.at 16385 = UInt64.ofNat u.length ∧ t'.at 16386 = UInt64.ofNat v.length ∧
      (t'.at 16384 = 0 → (∀ x ∈ u, x.toNat < 4096) ∧ ∀ x ∈ v, x.toNat < 4096) ∧ ∀ c, c < 4096 → t'.at c = 0 := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hp), k4096] at h1
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hq), k4096] at h2
  have l1 := length_chL (bs a p.toNat pe.toNat)
  have l2 := length_chL (bs b q.toNat qe.toNat)
  rw [length_bs ha] at l1
  rw [length_bs hb] at l2
  unfold jaroLoad
  simp only [charFold_eq]
  generalize chL (bs a p.toNat pe.toNat) = u at l1 ⊢
  generalize chL (bs b q.toNat qe.toNat) = v at l2 ⊢
  have key : ∀ i, (t.put 16384 (by decide) 0).at i = if 16384 = i then 0 else t.at i := fun i => Pad.at_put ..
  obtain ⟨a1, a2, a3, a4⟩ := loadA u (t.put 16384 (by decide) 0) (by omega)
  generalize foldK (putCode 4096 _) _ u 0 _ = t1 at a1 a2 a3 a4 ⊢
  obtain ⟨b1, b2, b3, b4⟩ := loadB v t1 (by omega)
  generalize foldK (putCode 8192 _) _ v 0 t1 = t2 at b1 b2 b3 b4 ⊢
  refine ⟨by omega, by omega, a1.congr fun j hj => b4 _ (by omega) (by omega) (by omega), b1, by rw [b4 _ (by omega) (by omega) (by omega)]; exact a2, b2,
    fun k => ⟨(a3 (b3 k).1).2, (b3 k).2⟩, fun c hc => ?_⟩
  rw [b4 _ (by omega) (by omega) (by omega), a4 _ (by omega) (by omega) (by omega), key, ite_eq_right (by omega)]; exact ht c hc

/-- O caminho com `Array`, para textos longos ou com letras fora da tabela. -/
@[inline] def jaroSlow (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (t : Pad) : Pad :=
  t.put 16389 (by decide) (jaroWinklerA (codesOf a p pe ha) (codesOf b q qe hb)).toBits

/-- Com os códigos no rascunho: a conta nele, ou o outro caminho. -/
@[inline] def jaroMid (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (t : Pad) : Pad :=
  let la := t.get 16385 (by decide)
  let lb := t.get 16386 (by decide)
  if h : t.get 16384 (by decide) = 0 ∧ la ≤ 4096 ∧ lb ≤ 4096 then jaroCore t la lb (UInt64.le_iff_toNat_le.mp h.2.1) (UInt64.le_iff_toNat_le.mp h.2.2)
  else jaroSlow a b p pe q qe ha hb t

/-- Jaro-Winkler de uma linha. O resultado fica na palavra 16389. -/
def jaroU (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (t : Pad) : Pad :=
  if pe - p ≤ 4096 ∧ qe - q ≤ 4096 then jaroMid a b p pe q qe ha hb (jaroLoad a b p pe q qe ha hb t) else jaroSlow a b p pe q qe ha hb t

/-- O que se quer do rascunho depois da linha. -/
def JaroDone (a b : ByteArray) (p pe q qe : USize) (t : Pad) : Prop :=
  (∀ c, c < 4096 → t.at c = 0) ∧ ∀ l m, Span a p pe l → Span b q qe m → t.at 16389 = (jaroWinklerList (l.map Char.toNat) (m.map Char.toNat)).toBits

theorem jaroSlow_ok {a b : ByteArray} {p pe q qe : USize} (ha hb) {t : Pad} (ht : ∀ c, c < 4096 → t.at c = 0) : JaroDone a b p pe q qe (jaroSlow a b p pe q qe ha hb t) := by
  have key : ∀ v i, (t.put 16389 (by decide) v).at i = if 16389 = i then v else t.at i := fun v i => Pad.at_put ..
  unfold jaroSlow
  exact ⟨fun c hc => by rw [key, ite_eq_right (by omega)]; exact ht c hc, fun l m hl hm => by rw [key, ite_eq_left rfl, jaroA_ok (codesOf_ok hl) (codesOf_ok hm)]⟩

theorem jaroMid_ok {a b : ByteArray} {p pe q qe : USize} (ha hb) {t : Pad} {u v : List UInt64} (eu : chL (bs a p.toNat pe.toNat) = u) (ev : chL (bs b q.toNat qe.toNat) = v)
    (u1 : u.length ≤ 4096) (u2 : v.length ≤ 4096) (c1 : Area t 4096 u) (c2 : Area t 8192 v) (c3 : t.at 16385 = UInt64.ofNat u.length) (c4 : t.at 16386 = UInt64.ofNat v.length)
    (c5 : t.at 16384 = 0 → (∀ x ∈ u, x.toNat < 4096) ∧ ∀ x ∈ v, x.toNat < 4096) (c6 : ∀ c, c < 4096 → t.at c = 0) :
    JaroDone a b p pe q qe (jaroMid a b p pe q qe ha hb t) := by
  have g0 : t.get 16384 (by decide) = t.at 16384 := Pad.get_eq ..
  have g1 : t.get 16385 (by decide) = t.at 16385 := Pad.get_eq ..
  have g2 : t.get 16386 (by decide) = t.at 16386 := Pad.get_eq ..
  have e1 : (t.get 16385 (by decide)).toNat = u.length := by rw [g1, c3]; exact ofNat_toNat (by omega)
  have e2 : (t.get 16386 (by decide)).toNat = v.length := by rw [g2, c4]; exact ofNat_toNat (by omega)
  unfold jaroMid
  dsimp only
  split
  · rename_i h
    have k := c5 (g0.symm.trans h.1)
    have r := jaroCore_ok (hla := UInt64.le_iff_toNat_le.mp h.2.1) (hlb := UInt64.le_iff_toNat_le.mp h.2.2) c1 c2 e1 e2 k.1 k.2 c6
    refine ⟨r.1, fun l m hl hm => r.2.trans ?_⟩
    have cm : ∀ l : List Char, (l.map fun c => c.val.toUInt64).map UInt64.toNat = l.map Char.toNat := fun l => by
      rw [List.map_map]; refine List.map_congr_left fun c _ => ?_; exact UInt32.toNat_toUInt64 _
    rw [← eu, ← ev, ← hl.enc, ← hm.enc, chL_enc, chL_enc, cm, cm]
  · exact jaroSlow_ok ha hb c6

theorem jaroU_ok {a b : ByteArray} {p pe q qe : USize} (ha hb) (hp : p.toNat ≤ pe.toNat) (hq : q.toNat ≤ qe.toNat) {t : Pad} (ht : ∀ c, c < 4096 → t.at c = 0) :
    JaroDone a b p pe q qe (jaroU a b p pe q qe ha hb t) := by
  unfold jaroU
  split
  · rename_i h
    obtain ⟨u1, u2, c1, c2, c3, c4, c5, c6⟩ := jaroLoad_ok ha hb hp hq h ht
    exact jaroMid_ok ha hb rfl rfl u1 u2 c1 c2 c3 c4 c5 c6
  · exact jaroSlow_ok ha hb ht

@[inline] def jaroRow : PairScratch .float64 (fun l m => jaroWinklerList (l.map Char.toNat) (m.map Char.toNat)) where
  Clean t := ∃ h : t.size = 24581 * 8, ∀ c, c < 4096 → Pad.at ⟨t, h⟩ c = 0
  init := ⟨pad0.1, pad0.2, fun _ _ => at_pad0 _⟩
  run a b _ p pe q qe ha hb t := ⟨(jaroU a b p pe q qe ha.size hb.size ⟨t.1, t.2.1⟩).1, (jaroU ..).2, (jaroU_ok ha.size hb.size ha.le hb.le t.2.2).1⟩
  out t := have h : t.1.size = 24581 * 8 := t.2.1; Pad.get ⟨t.1, h⟩ 16389 (by decide)
  dec := Float.ofBits
  enc := Float.toBits
  dec_enc := float_bits
  ok ha hb t hl hm := by
    dsimp only
    rw [Pad.get_eq]
    exact (congrArg Float.ofBits ((jaroU_ok ha.size hb.size ha.le hb.le t.2.2).2 _ _ hl hm)).trans (float_bits _)

def jaroWinklerK : Kern2 (t := .utf8) (u := .utf8) (v := .float64) (fun x y => some (jaroWinkler x y)) :=
  .pair (v := .float64) (jaroRow.col (v := .float64) _ jaroWinkler_spec) _ jaroWinkler_spec

#guard hamming "karolin" "kathrin" = some 3
#guard hamming "ab" "abc" = none
#guard commonPrefixLen "São Paulo" "São Pedro" = 5
#guard lcsLen "ABCBDAB" "BDCABA" = 4
#guard lcsLen "" "a" = 0
#guard (jaroWinkler "MARTHA" "MARHTA" * 10000).round == 9611
#guard (jaroWinkler "DIXON" "DICKSONX" * 10000).round == 8133
#guard jaroWinkler "" "" == 1
#guard jaroWinkler "a" "" == 0

end Text
end Tabulean
