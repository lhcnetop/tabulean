import Tabulean.Proof.ParquetBits
import Tabulean.Proof.ParquetDecode

/-! # Uma página com nulos volta como foi gravada

O escritor grava o bitmap de validade e só os valores das linhas válidas, em sequência (`compactFixed`);
o leitor devolve cada valor à sua linha (`expand`). A k-ésima linha válida guarda o k-ésimo valor, e quem liga
os dois lados é a contagem `cnt`. O que sobra nas linhas nulas não importa: a coluna as lê como `none`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-! ## Níveis de definição de uma página com nulos -/

/-- O que o escritor grava: cabeçalho de um run bit-packed e o próprio bitmap, sem os bits além de `e`. -/
theorem defLevels_some {bm : ByteArray} {s e c : Nat} (hs : s % 8 = 0) (hse : s < e) (hb : (e + 7) / 8 ≤ bm.size)
    (hc : c ≠ e - s) :
    let n := e - s
    let V := venc 10 ((n + 7) / 8 * 2 + 1)
    let L := E.defLevels (some bm) s e c
    L.size = V.length + (n + 7) / 8 ∧ Holds L 0 V ∧
      ∀ i < 8 * ((n + 7) / 8), bitAt L (8 * V.length + i) = (decide (i < n) && bitAt bm (s + i)) := by
  intro n V L
  have hL : L = (let out := E.pushVarint (ByteArray.emptyWithCapacity ((n + 7) / 8 + 8)) ((n + 7) / 8 * 2 + 1)
      let o := out.size
      let out := bm.copySlice (s / 8) (out ++ ByteArray.replicate ((n + 7) / 8) 0) o ((n + 7) / 8) false
      if n % 8 == 0 then out else wr8 out (o + (n + 7) / 8 - 1) (gb out (o + (n + 7) / 8 - 1) &&& ((1 <<< (n % 8).toUInt8) - 1))) := by
    simp only [L, E.defLevels]; rw [show (c != e - s) = true by simpa using hc]; rfl
  have hV : E.pushVarint (ByteArray.emptyWithCapacity ((n + 7) / 8 + 8)) ((n + 7) / 8 * 2 + 1) = ByteArray.mk V.toArray := by
    unfold E.pushVarint; rw [pushVarint_go]; apply ByteArray.ext; simp [V]; rfl
  have hVz : (ByteArray.mk V.toArray).size = V.length := by simp [← ByteArray.size_data]
  rw [hV] at hL
  dsimp only at hL
  rw [hVz] at hL
  obtain ⟨g, hg⟩ : ∃ g, g = (n + 7) / 8 := ⟨_, rfl⟩
  rw [← hg] at hL ⊢
  have hg0 : 0 < g := by omega
  have hbg : s / 8 + g ≤ bm.size := by omega
  have hr : (ByteArray.replicate g 0).size = g := Buf.size_replicate _ _
  have hz0 : (ByteArray.mk V.toArray ++ ByteArray.replicate g 0).size = V.length + g := by rw [ByteArray.size_append, hVz, hr]
  have hz1 := size_copySlice bm (ByteArray.mk V.toArray ++ ByteArray.replicate g 0) (s / 8) V.length g false hbg (by omega)
  have hg1 := fun j => gb_copySlice bm (ByteArray.mk V.toArray ++ ByteArray.replicate g 0) (s / 8) V.length g j false hbg (by omega)
  generalize bm.copySlice (s / 8) (ByteArray.mk V.toArray ++ ByteArray.replicate g 0) V.length g false = X at hL hz1 hg1
  have hX : ∀ i < V.length, gb X i = gb (ByteArray.mk V.toArray) i := by
    intro i hi; rw [hg1, gb_append]; simp [show ¬ V.length ≤ i by omega, hVz, hi]
  have hVg : ∀ i (h : i < V.length), gb (ByteArray.mk V.toArray) i = V[i] := by
    intro i h; rw [gb_lt (by omega)]; simp [ByteArray.getElem_eq_getElem_data]
  have hXb : ∀ i < 8 * g, bitAt X (8 * V.length + i) = bitAt bm (s + i) := by
    intro i hi
    refine bitAt_congr ?_ (by omega)
    rw [hg1]; simp only [show V.length ≤ (8 * V.length + i) / 8 ∧ (8 * V.length + i) / 8 < V.length + g by omega, and_self, ↓reduceIte]
    congr 1; omega
  by_cases h8 : n % 8 = 0
  · simp only [h8, beq_self_eq_true, ↓reduceIte] at hL
    rw [hL]
    refine ⟨by omega, fun i hi => by rw [Nat.zero_add, hX i hi, hVg i hi], fun i hi => ?_⟩
    rw [hXb i hi]; simp [show i < n by omega]
  · simp only [show (n % 8 == 0) = false by simpa using h8, Bool.false_eq_true, ↓reduceIte] at hL
    rw [hL]
    refine ⟨by rw [size_wr8]; omega, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Nat.zero_add, gb_wr8 _ _ _ _ (by omega)]
      simp only [show ¬ i = V.length + g - 1 by omega, ↓reduceIte]; rw [hX i hi, hVg i hi]
    · rw [bitAt_wr8 _ _ _ _ (by omega)]
      split
      · rename_i h
        rw [low_bits _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), ← h, ← bitAt_testBit, hXb i hi]
        congr 1; simp only [decide_eq_decide]; omega
      · rw [hXb i hi]; simp [show i < n by omega]

/-- O que o leitor faz com eles: o mesmo bitmap, contado a partir da linha 0 da página. -/
theorem defLevels_sparse {bm b : ByteArray} {s e c p : Nat} (hs : s % 8 = 0) (hse : s < e) (hb : (e + 7) / 8 ≤ bm.size)
    (hc : c ≠ e - s) (hbu : b.size < USize.size) (h60 : e < 2 ^ 62) (hu : (e - s + 7) / 8 + 8 < USize.size)
    (hp : p + (E.defLevels (some bm) s e c).size ≤ b.size)
    (hL : ∀ i < (E.defLevels (some bm) s e c).size, gb b (p + i) = gb (E.defLevels (some bm) s e c) i) :
    ∃ pv, K.defLevels b p (p + (E.defLevels (some bm) s e c).size) (e - s) = .ok (pv, cnt (bitAt bm) s (e - s)) ∧
      pv.size = (e - s + 7) / 8 ∧ ∀ i, bitAt pv i = (decide (i < e - s) && bitAt bm (s + i)) := by
  obtain ⟨z1, z2, z3⟩ := defLevels_some hs hse hb hc
  generalize E.defLevels (some bm) s e c = L at *
  obtain ⟨n, hn⟩ : ∃ n, n = e - s := ⟨_, rfl⟩
  rw [← hn] at hc hu z1 z2 z3 ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = venc 10 ((n + 7) / 8 * 2 + 1) := ⟨_, rfl⟩
  rw [← hV] at z1 z2 z3
  have hz : (ByteArray.replicate ((n + 7) / 8 + 8) 0).size = (n + 7) / 8 + 8 := Buf.size_replicate _ _
  have hlt : (n + 7) / 8 * 2 + 1 < 128 ^ 10 := by have : 2 ^ 63 < 128 ^ 10 := by decide
                                                  omega
  have hul := uleb_eq (b := b) (p := p) hlt (by
    rw [← hV]; intro i hi; rw [hL i (by omega)]; have := z2 i hi; rwa [Nat.zero_add] at this)
  rw [← hV] at hul
  obtain ⟨o1, o2⟩ := orBits_bits (src := b) (dst := ByteArray.replicate ((n + 7) / 8 + 8) 0) (sb := p + V.length) (row := 0)
    (c := n) (by omega) hbu (by omega) rfl (by omega) (by omega) (fun i _ => bitAt_zero (gb_replicate _ _))
  have hsb : ∀ i < n, bitAt b (8 * (p + V.length) + i) = bitAt bm (s + i) := by
    intro i hi
    have := z3 i (by omega)
    rw [← show (decide (i < n) && bitAt bm (s + i)) = bitAt bm (s + i) by simp [hi], ← this]
    refine bitAt_congr ?_ (by omega)
    rw [show (8 * (p + V.length) + i) / 8 = p + (8 * V.length + i) / 8 by omega]
    exact hL _ (by omega)
  have hr : defRuns b (p + L.size) (p + L.size - p + 1) p 0 n (ByteArray.replicate ((n + 7) / 8 + 8) 0) =
      .ok (orBits b (p + V.length) (ByteArray.replicate ((n + 7) / 8 + 8) 0) 0 n) := by
    obtain ⟨f, hf⟩ : ∃ f, p + L.size - p + 1 = f + 2 := ⟨L.size - 1, by omega⟩
    rw [hf]
    unfold defRuns
    have c1 : ¬ 0 ≥ n := by omega
    have c2 : ¬ p ≥ p + L.size := by omega
    have c3 : ((n + 7) / 8 * 2 + 1 &&& 1 == 0) = false := by simp [Nat.and_one_is_mod]
    have c4 : ((n + 7) / 8 * 2 + 1) >>> 1 = (n + 7) / 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have c5 : min ((n + 7) / 8 * 8) (n - 0) = n := by omega
    have c6 : ¬ p + V.length + (n + 7) / 8 > p + L.size := by omega
    simp only [c1, c2, ↓reduceIte, hul, c3, c4, c5, c6, Bool.false_eq_true]
    unfold defRuns
    simp
  generalize orBits b (p + V.length) (ByteArray.replicate ((n + 7) / 8 + 8) 0) 0 n = R at *
  have hR : ∀ i, bitAt (R.extract 0 ((n + 7) / 8)) i = (decide (i < n) && bitAt bm (s + i)) := by
    intro i
    by_cases hi : i < n
    · have := o2 i
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hi, decide_true, Bool.true_and, Nat.sub_zero] at this
      rw [bitAt_congr (b := R) (j := i) (gb_extract (by omega)) rfl, this, hsb i hi]; simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      by_cases hi2 : i / 8 < (n + 7) / 8
      · have := o2 i
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hi, decide_false, Bool.false_and] at this
        rw [bitAt_congr (b := R) (j := i) (gb_extract hi2) rfl, this]
      · exact bitAt_zero (gb_ge (by simp; omega))
  refine ⟨R.extract 0 ((n + 7) / 8), ?_, by simp; omega, hR⟩
  unfold K.defLevels
  rw [hr]
  simp only [bind, Except.bind]
  rw [popcount_eq, cnt_congr (q := bitAt bm) (s' := s) (fun i hi => by rw [Nat.zero_add, hR]; simp [hi])]
  rfl

/-! ## Compactar e espalhar valores -/

theorem cnt_succ (p : Nat → Bool) {a r : Nat} (h : a ≤ r) : cnt p a (r + 1 - a) = cnt p a (r - a) + (if p r then 1 else 0) := by
  rw [show r + 1 - a = (r - a) + 1 by omega]; simp only [cnt]; rw [show a + (r - a) = r by omega]

theorem shl_toNat (r : USize) (k w : Nat) (hk : k ≤ 8) (hw : w = 2 ^ k) (h : r.toNat * w < USize.size) :
    (r <<< (OfNat.ofNat k : USize)).toNat = r.toNat * w := by
  rw [USize.toNat_shiftLeft, lit_toNat k hk, Nat.mod_eq_of_lt (a := k) (by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega), Nat.shiftLeft_eq, ← hw]
  exact Nat.mod_eq_of_lt h

theorem w8_beq {w : Nat} (hw : w = 4 ∨ w = 8) : (w.toUSize == 8) = (w == 8) := by
  have := usize_big
  rcases hw with rfl | rfl
  · rw [show ((4 : Nat) == 8) = false from rfl]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg USize.toNat h
    rw [toUSize_toNat (by omega), lit_toNat 8 (by omega)] at this; omega
  · have : Nat.toUSize 8 = 8 := USize.toNat_inj.1 (by rw [toUSize_toNat (by omega), lit_toNat 8 (by omega)])
    rw [this]; simp

theorem gb_mv {w : Nat} (hw : w = 4 ∨ w = 8) (src out : ByteArray) (r o : USize) (j : Nat) (hs : out.size < USize.size)
    (h1 : o.toNat + w ≤ out.size) (h2 : r.toNat * w < USize.size) :
    gb (E.mv w.toUSize src out r o) j = if o.toNat ≤ j ∧ j < o.toNat + w then gb src (r.toNat * w + (j - o.toNat)) else gb out j := by
  unfold E.mv
  rw [w8_beq hw]
  rcases hw with rfl | rfl
  · simp only [show ((4 : Nat) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [wru32_eq _ _ hs h1, rdu32_eq, gb_mv32 _ _ _ _ _ h1 hs, shl_toNat r 2 4 (by omega) rfl h2]
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [wru64_eq _ _ hs h1, rdu64_eq, gb_mv64 _ _ _ _ _ h1 hs, shl_toNat r 3 8 (by omega) rfl h2]

theorem size_mv (w : USize) (src out : ByteArray) (r o : USize) : (E.mv w src out r o).size = out.size := by
  unfold E.mv; split
  · unfold wru64; split
    · exact W64.size_uset ..
    · rfl
  · unfold wru32; split
    · exact W32.size_uset ..
    · rfl

/-- As linhas válidas de `[a, r)` já estão em `d`, na ordem. -/
def Packed (p : Nat → Bool) (w : Nat) (src d : ByteArray) (a r : Nat) : Prop :=
  ∀ i, a ≤ i → i < r → p i = true → ∀ k < w, gb d (cnt p a (i - a) * w + k) = gb src (i * w + k)

theorem Packed.keep {p : Nat → Bool} {w : Nat} {src d d' : ByteArray} {a r : Nat} (h : Packed p w src d a r)
    (hk : ∀ j < cnt p a (r - a) * w, gb d' j = gb d j) : Packed p w src d' a r := by
  intro i h1 h2 hp k hkw
  have := cnt_mono p a (show i + 1 - a ≤ r - a by omega)
  rw [cnt_succ p h1, hp, ite_eq_left rfl] at this
  rw [hk _ (by have := Nat.mul_le_mul_right w this; rw [Nat.succ_mul] at this; omega)]
  exact h i h1 h2 hp k hkw

theorem cnt_byte {p : Nat → Bool} {v : Bool} {a r : Nat} (har : a ≤ r) (h : ∀ i < 8, p (r + i) = v) :
    ∀ i ≤ 8, cnt p a (r + i - a) = cnt p a (r - a) + (if v then i else 0) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [← Nat.add_assoc, cnt_succ p (by omega), ih (by omega), h i (by omega)]
    cases v <;> simp <;> omega

theorem compactGo_spec {bm src : ByteArray} {w a b : Nat} (hw : w = 4 ∨ w = 8) (hbm : bm.size < USize.size)
    (hsrc : src.size < USize.size) (hb : b * w ≤ src.size) (hb8 : b + 8 < USize.size) :
    ∀ (f : Nat) (r : Nat) (o : USize) (d : ByteArray), a ≤ r → r ≤ b → b - r < f →
      d.size < USize.size → d.size = cnt (bitAt bm) a (b - a) * w → o.toNat = cnt (bitAt bm) a (r - a) * w →
      (r % 8 = 0 ∨ b < r + 8 ∨ (gb bm (r / 8) ≠ 0xff ∧ gb bm (r / 8) ≠ 0)) → Packed (bitAt bm) w src d a r →
      let d' := E.compactGo w.toUSize src bm d r.toUSize b.toUSize o f
      d'.size = d.size ∧ Packed (bitAt bm) w src d' a b := by
  have hU := usize_big
  have tb := toUSize_toNat (n := b) (by omega)
  have tw : w.toUSize.toNat = w := toUSize_toNat (by omega)
  intro f
  induction f with
  | zero => intro r o d _ _ h; omega
  | succ f ih =>
    intro r o d har hrb hf hdu hds ho hm hP
    dsimp only
    have tr := toUSize_toNat (n := r) (by omega)
    have e8 : (8 : USize).toNat = 8 := lit_toNat 8 (by omega)
    have tr8 : (r.toUSize + 8).toNat = r + 8 := by rw [usize_toNat_add_lt _ _ (by rw [tr, e8]; omega), tr, e8]
    have r8 : r.toUSize + 8 = (r + 8).toUSize := USize.toNat_inj.1 (by rw [tr8, toUSize_toNat (by omega)])
    have r1 : r.toUSize + 1 = (r + 1).toUSize := USize.toNat_inj.1 (by
      rw [usize_toNat_add_lt _ _ (by rw [tr]; simp; omega), tr, toUSize_toNat (by omega)]; simp)
    have hrw : r * w ≤ b * w := Nat.mul_le_mul_right _ hrb
    unfold E.compactGo
    have c1 : (r.toUSize ≥ b.toUSize) ↔ b ≤ r := by show b.toUSize ≤ r.toUSize ↔ _; rw [USize.le_iff_toNat_le, tr, tb]
    have c2 : (r.toUSize + 8 ≤ b.toUSize) ↔ r + 8 ≤ b := by rw [USize.le_iff_toNat_le, tr8, tb]
    by_cases h1 : b ≤ r
    · simp only [c1, h1, ↓reduceIte]
      have : r = b := by omega
      subst this; exact ⟨trivial, hP⟩
    simp only [c1, h1, ↓reduceIte, gbu_eq _ hbm, shr3, tr, c2, bitU_eq _ hbm]
    by_cases h2 : r + 8 ≤ b ∧ gb bm (r / 8) = 0xff
    · simp only [h2.1, h2.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hr8 : r % 8 = 0 := by
        rcases hm with h | h | h
        · exact h
        · omega
        · exact absurd h2.2 h.1
      have hon : ∀ i < 8, bitAt bm (r + i) = true := fun i hi => bitAt_ff (by rw [show (r + i) / 8 = r / 8 by omega]; exact h2.2)
      have hc := cnt_byte har hon
      have hcap : cnt (bitAt bm) a (r - a) + 8 ≤ cnt (bitAt bm) a (b - a) := by
        have := hc 8 (by omega); simp at this; rw [← this]; exact cnt_mono _ _ (by omega)
      have hcw := Nat.mul_le_mul_right w hcap
      rw [Nat.add_mul] at hcw
      have hr8w := Nat.mul_le_mul_right w h2.1
      rw [Nat.add_mul] at hr8w
      have t1 : (r.toUSize * w.toUSize).toNat = r * w := by rw [usize_toNat_mul_lt _ _ (by rw [tr, tw]; omega), tr, tw]
      have t2 : (8 * w.toUSize).toNat = 8 * w := by rw [usize_toNat_mul_lt _ _ (by rw [e8, tw]; omega), e8, tw]
      have t3 : (o + 8 * w.toUSize).toNat = cnt (bitAt bm) a (r + 8 - a) * w := by
        rw [usize_toNat_add_lt _ _ (by rw [t2]; omega), t2, ho, hc 8 (by omega)]; simp [Nat.add_mul]
      rw [t1, t2, r8, ho]
      have z := size_copySlice src d (r * w) (cnt (bitAt bm) a (r - a) * w) (8 * w) false (by omega) (by omega)
      have g := fun j => gb_copySlice src d (r * w) (cnt (bitAt bm) a (r - a) * w) (8 * w) j false (by omega) (by omega)
      have := ih (r + 8) (o + 8 * w.toUSize) _ (by omega) (by omega) (by omega) (by rw [z]; omega) (by rw [z]; omega) t3 (by omega) (by
        intro i i1 i2 hp k hk
        by_cases c : i < r
        · exact hP.keep (fun j hj => by rw [g]; simp [show ¬ cnt (bitAt bm) a (r - a) * w ≤ j by omega]) i i1 c hp k hk
        · obtain ⟨m, rfl⟩ : ∃ m, i = r + m := ⟨i - r, by omega⟩
          have hm8 : m * w + w ≤ 8 * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rw [hc m (by omega), g]
          simp only [↓reduceIte, Nat.add_mul]
          rw [ite_eq_left (by omega)]; congr 1; omega)
      rw [z] at this; exact this
    · rw [ite_eq_right (by simpa using h2)]
      by_cases h3 : r + 8 ≤ b ∧ gb bm (r / 8) = 0
      · simp only [h3.1, h3.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hr8 : r % 8 = 0 := by
          rcases hm with h | h | h
          · exact h
          · omega
          · exact absurd h3.2 h.2
        have hoff : ∀ i < 8, bitAt bm (r + i) = false := fun i hi => bitAt_zero (by rw [show (r + i) / 8 = r / 8 by omega]; exact h3.2)
        have hc := cnt_byte har hoff
        rw [r8]
        refine ih (r + 8) o _ (by omega) (by omega) (by omega) hdu hds (by rw [ho, hc 8 (by omega)]; simp) (by omega) ?_
        intro i i1 i2 hp k hk
        by_cases c : i < r
        · exact hP i i1 c hp k hk
        · have := hoff (i - r) (by omega)
          rw [show r + (i - r) = i by omega, hp] at this; exact absurd this (by decide)
      · rw [ite_eq_right (by simpa using h3)]
        have hm' : (r + 1) % 8 = 0 ∨ b < r + 1 + 8 ∨ (gb bm ((r + 1) / 8) ≠ 0xff ∧ gb bm ((r + 1) / 8) ≠ 0) := by
          by_cases c : (r + 1) % 8 = 0
          · exact .inl c
          · by_cases d : b < r + 1 + 8
            · exact .inr (.inl d)
            · rw [show (r + 1) / 8 = r / 8 by omega]
              exact .inr (.inr ⟨fun h => h2 ⟨by omega, h⟩, fun h => h3 ⟨by omega, h⟩⟩)
        rw [r1]
        have hs := cnt_succ (bitAt bm) har
        by_cases hv : bitAt bm r = true
        · simp only [hv, ↓reduceIte] at hs ⊢
          have hcap := cnt_mono (bitAt bm) a (show r + 1 - a ≤ b - a by omega)
          rw [hs] at hcap
          have hcw := Nat.mul_le_mul_right w hcap
          rw [Nat.succ_mul] at hcw
          have g := fun j => gb_mv hw src d r.toUSize o j (by omega) (by omega) (by rw [tr]; omega)
          have := ih (r + 1) (o + w.toUSize) (E.mv w.toUSize src d r.toUSize o) (by omega) (by omega) (by omega) (by rw [size_mv]; omega) (by rw [size_mv]; omega)
            (by rw [usize_toNat_add_lt _ _ (by rw [tw]; omega), tw, ho, hs, Nat.succ_mul]) hm' (by
              intro i i1 i2 hp k hk
              by_cases c : i < r
              · exact hP.keep (fun j hj => by rw [g]; simp [show ¬ o.toNat ≤ j by omega]) i i1 c hp k hk
              · have : i = r := by omega
                subst this
                rw [g, ite_eq_left (by omega), tr]; congr 1; omega)
          rw [size_mv] at this; exact this
        · have hv' : bitAt bm r = false := by simpa using hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs ⊢
          refine ih (r + 1) o _ (by omega) (by omega) (by omega) hdu hds (by rw [ho, hs]) hm' ?_
          intro i i1 i2 hp k hk
          by_cases c : i < r
          · exact hP i i1 c hp k hk
          · rw [show i = r by omega, hv'] at hp; exact absurd hp (by decide)

/-- Os valores gravados de uma página: os das linhas válidas, em sequência. -/
theorem compactFixed_some {bm src : ByteArray} {w a b : Nat} (hw : w = 4 ∨ w = 8) (hbm : bm.size < USize.size)
    (hsrc : src.size < USize.size) (hab : a ≤ b) (ha : a % 8 = 0) (hb : b * w ≤ src.size) (hb8 : b + 8 < USize.size) :
    let V := E.compactFixed w src (some bm) a b (cnt (bitAt bm) a (b - a))
    V.size = cnt (bitAt bm) a (b - a) * w ∧ Packed (bitAt bm) w src V a b := by
  intro V
  have hV : V = E.compactGo w.toUSize src bm (ByteArray.replicate (cnt (bitAt bm) a (b - a) * w) 0) a.toUSize b.toUSize 0 (b - a + 1) :=
    ite_eq_left (by omega)
  rw [hV]
  have hz : (ByteArray.replicate (cnt (bitAt bm) a (b - a) * w) 0).size = cnt (bitAt bm) a (b - a) * w := Buf.size_replicate _ _
  have h1 : cnt (bitAt bm) a (b - a) * w ≤ b * w := Nat.mul_le_mul_right _ (Nat.le_trans (cnt_le _ _ _) (by omega))
  have := compactGo_spec hw hbm hsrc hb hb8 (b - a + 1) a 0 (ByteArray.replicate (cnt (bitAt bm) a (b - a) * w) 0) (Nat.le_refl a) hab
    (by omega) (by omega) hz (by simp [cnt]) (.inl ha) (by intro i h1 h2; omega)
  rw [hz] at this
  exact this

theorem gb_put {w : Nat} (hw : w = 4 ∨ w = 8) (src out : ByteArray) (p o : USize) (j : Nat) (hs : out.size < USize.size)
    (h1 : o.toNat + w ≤ out.size) :
    gb (putVal out w.toUSize o (if w.toUSize == 8 then rdu64 src p else (rdu32 src p).toUInt64)) j =
      if o.toNat ≤ j ∧ j < o.toNat + w then gb src (p.toNat + (j - o.toNat)) else gb out j := by
  unfold putVal
  rw [w8_beq hw]
  rcases hw with rfl | rfl
  · simp only [show ((4 : Nat) == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte, UInt32.toUInt32_toUInt64]
    rw [wru32_eq _ _ hs h1, rdu32_eq, gb_mv32 _ _ _ _ _ h1 hs]
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [wru64_eq _ _ hs h1, rdu64_eq, gb_mv64 _ _ _ _ _ h1 hs]

theorem size_put (w : USize) (out : ByteArray) (o : USize) (v : UInt64) : (putVal out w o v).size = out.size := by
  unfold putVal; split
  · unfold wru64; split
    · exact W64.size_uset ..
    · rfl
  · unfold wru32; split
    · exact W32.size_uset ..
    · rfl

theorem lit16_toNat : (16 : USize).toNat = 16 := by
  have h2 : 16 < 2 ^ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt h2

theorem w16_beq {w : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16) : (w.toUSize == 16) = (w == 16) := by
  have := usize_big
  have e : ∀ m, m < USize.size → (m.toUSize == 16) = (m == 16) := by
    intro m hm
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor
    · intro h; have := congrArg USize.toNat h; rwa [toUSize_toNat hm, lit16_toNat] at this
    · intro h; subst h; exact USize.toNat_inj.1 (by rw [toUSize_toNat hm, lit16_toNat])
  exact e w (by omega)

theorem size_wru64 (a : ByteArray) (i : USize) (v : UInt64) : (wru64 a i v).size = a.size := by
  unfold wru64; split
  · exact W64.size_uset ..
  · rfl

theorem size_putW (out : ByteArray) (w o : USize) (src : ByteArray) (p : USize) : (IO.K.putW out w o src p).size = out.size := by
  unfold IO.K.putW; split
  · rw [size_wru64, size_wru64]
  · exact size_put ..

theorem gb_putW {w : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16) (src out : ByteArray) (p o : USize) (j : Nat) (hs : out.size < USize.size)
    (h1 : o.toNat + w ≤ out.size) (hp : p.toNat + w < USize.size) :
    gb (IO.K.putW out w.toUSize o src p) j = if o.toNat ≤ j ∧ j < o.toNat + w then gb src (p.toNat + (j - o.toNat)) else gb out j := by
  unfold IO.K.putW
  rw [w16_beq hw]
  rcases hw with hw | hw | rfl
  · subst hw; exact gb_put (.inl rfl) src out p o j hs h1
  · subst hw; exact gb_put (.inr rfl) src out p o j hs h1
  · simp only [beq_self_eq_true, ↓reduceIte]
    have e8 : (8 : USize).toNat = 8 := lit_toNat 8 (by omega)
    have ho : (o + 8).toNat = o.toNat + 8 := by rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
    have hp8 : (p + 8).toNat = p.toNat + 8 := by rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
    have hz : (wru64 out o (rdu64 src p)).size = out.size := size_wru64 ..
    rw [wru64_eq _ _ (by rw [hz]; exact hs) (by rw [hz, ho]; omega), ho, wru64_eq _ _ hs (by omega), rdu64_eq, rdu64_eq, hp8]
    have hz' : (wr64 out o.toNat (rd64 src p.toNat)).size = out.size := size_wr64 ..
    rw [gb_mv64 _ _ _ _ _ (by rw [hz']; omega) (by rw [hz']; exact hs), gb_mv64 _ _ _ _ _ (by omega) hs]
    by_cases c1 : o.toNat ≤ j ∧ j < o.toNat + 16
    · rw [ite_eq_left c1]
      by_cases c2 : o.toNat + 8 ≤ j ∧ j < o.toNat + 8 + 8
      · rw [ite_eq_left c2]; congr 1; omega
      · rw [ite_eq_right c2, ite_eq_left (by omega)]
    · rw [ite_eq_right c1, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- As linhas válidas de `[0, r)` da página já estão em `d`, a partir do byte `ob`. -/
def Spread (p : Nat → Bool) (w : Nat) (src : ByteArray) (s : Nat) (d : ByteArray) (ob r : Nat) : Prop :=
  ∀ i < r, p i = true → ∀ k < w, gb d (ob + i * w + k) = gb src (s + cnt p 0 i * w + k)

theorem expand_spec {pv src : ByteArray} {w s ob n : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16) (hpv : pv.size < USize.size)
    (hsrc : src.size < USize.size) (hs : s + cnt (bitAt pv) 0 n * w ≤ src.size) (hn : n + 8 < USize.size) :
    ∀ (f r : Nat) (k : USize) (d : ByteArray), n - r ≤ f → r ≤ n + 8 → d.size < USize.size → ob + n * w ≤ d.size →
      (r ≤ n → k.toNat = cnt (bitAt pv) 0 r) → Spread (bitAt pv) w src s d ob (min r n) →
      let d' := IO.K.expand w.toUSize src s.toUSize pv d ob.toUSize r.toUSize k n.toUSize f
      d'.size = d.size ∧ Spread (bitAt pv) w src s d' ob n ∧ ∀ j < ob, gb d' j = gb d j := by
  have hU := usize_big
  have tn := toUSize_toNat (n := n) (by omega)
  have tw : w.toUSize.toNat = w := toUSize_toNat (by omega)
  have ts := toUSize_toNat (n := s) (by omega)
  intro f
  induction f with
  | zero =>
    intro r k d hf hr hdu hd hk hP
    rw [show min r n = n by omega] at hP
    exact ⟨rfl, hP, fun _ _ => rfl⟩
  | succ f ih =>
    intro r k d hf hr hdu hd hk hP
    dsimp only
    have tob := toUSize_toNat (n := ob) (by omega)
    unfold IO.K.expand
    by_cases h1 : r < n
    · have tr := toUSize_toNat (n := r) (by omega)
      have e8 : (8 : USize).toNat = 8 := lit_toNat 8 (by omega)
      have r8 : r.toUSize + 8 = (r + 8).toUSize := USize.toNat_inj.1 (by
        rw [usize_toNat_add_lt _ _ (by rw [tr, e8]; omega), tr, e8, toUSize_toNat (by omega)])
      have r1 : r.toUSize + 1 = (r + 1).toUSize := USize.toNat_inj.1 (by
        rw [usize_toNat_add_lt _ _ (by rw [tr]; simp; omega), tr, toUSize_toNat (by omega)]; simp)
      have c1 : r.toUSize < n.toUSize := by rw [USize.lt_iff_toNat_lt, tr, tn]; exact h1
      have hk := hk (by omega)
      rw [show min r n = r by omega] at hP
      have c7 : (r.toUSize &&& 7 == 0) = (r % 8 == 0) := by
        have e : (r.toUSize &&& 7).toNat = r % 8 := by
          rw [USize.toNat_and, lit_toNat 7 (by decide), tr, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        rw [← USize.toNat_inj, e]; simp
      simp only [c1, ↓reduceIte, c7, gbu_eq _ hpv, shr3, tr, bitAtU_eq _ hpv]
      by_cases h2 : r % 8 = 0 ∧ gb pv (r / 8) = 0
      · simp only [h2.1, h2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, r8]
        have hoff : ∀ i < 8, bitAt pv (r + i) = false := fun i hi => bitAt_zero (by rw [show (r + i) / 8 = r / 8 by omega]; exact h2.2)
        have hc := cnt_byte (a := 0) (Nat.zero_le r) hoff
        refine ih (r + 8) k d (by omega) (by omega) hdu hd (fun _ => by rw [hk]; have := hc 8 (by omega); simpa using this.symm) ?_
        intro i hi hp j hj
        by_cases c : i < r
        · exact hP i c hp j hj
        · have := hoff (i - r) (by omega)
          rw [show r + (i - r) = i by omega, hp] at this; exact absurd this (by decide)
      · rw [ite_eq_right (by simpa using h2)]
        have hc := cnt_succ (bitAt pv) (Nat.zero_le r)
        simp only [Nat.sub_zero] at hc
        have hnw : r * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
        by_cases hv : bitAt pv r = true
        · simp only [hv, ↓reduceIte] at hc ⊢
          have hcap := Nat.mul_le_mul_right w (cnt_mono (bitAt pv) 0 (show r + 1 ≤ n by omega))
          rw [hc, Nat.succ_mul] at hcap
          have tp : (s.toUSize + k * w.toUSize).toNat = s + cnt (bitAt pv) 0 r * w := by
            rw [usize_toNat_add_lt _ _ (by rw [usize_toNat_mul_lt _ _ (by rw [hk, tw]; omega), ts, hk, tw]; omega),
              usize_toNat_mul_lt _ _ (by rw [hk, tw]; omega), ts, hk, tw]
          have to : (ob.toUSize + r.toUSize * w.toUSize).toNat = ob + r * w := by
            rw [usize_toNat_add_lt _ _ (by rw [usize_toNat_mul_lt _ _ (by rw [tr, tw]; omega), tob, tr, tw]; omega),
              usize_toNat_mul_lt _ _ (by rw [tr, tw]; omega), tob, tr, tw]
          have g := fun j => gb_putW hw src d (s.toUSize + k * w.toUSize) (ob.toUSize + r.toUSize * w.toUSize) j hdu (by rw [to]; omega)
            (by rw [tp]; omega)
          rw [to, tp] at g
          rw [r1]
          have z := size_putW d w.toUSize (ob.toUSize + r.toUSize * w.toUSize) src (s.toUSize + k * w.toUSize)
          generalize IO.K.putW d w.toUSize (ob.toUSize + r.toUSize * w.toUSize) src (s.toUSize + k * w.toUSize) = d1 at g z ⊢
          have := ih (r + 1) (k + 1) d1 (by omega) (by omega) (by omega) (by omega)
            (fun _ => by rw [usize_toNat_add_lt _ _ (by
              have := cnt_le (bitAt pv) 0 r
              rw [hk]; simp; omega), hk, hc]; simp) (by
              rw [show min (r + 1) n = r + 1 by omega]
              intro i hi hp j hj
              by_cases c : i < r
              · have : i * w + w ≤ r * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
                rw [g, ite_eq_right (by omega)]; exact hP i c hp j hj
              · have : i = r := by omega
                subst this
                rw [g, ite_eq_left (by omega)]; congr 1; omega)
          obtain ⟨j1, j2, j3⟩ := this
          exact ⟨by omega, j2, fun j hj => by rw [j3 j hj, g, ite_eq_right (by omega)]⟩
        · have hv' : bitAt pv r = false := by simpa using hv
          simp only [hv', Bool.false_eq_true, ↓reduceIte, Nat.add_zero, r1] at hc ⊢
          refine ih (r + 1) k d (by omega) (by omega) hdu hd (fun _ => by rw [hk, hc]) ?_
          rw [show min (r + 1) n = r + 1 by omega]
          intro i hi hp j hj
          by_cases c : i < r
          · exact hP i c hp j hj
          · rw [show i = r by omega, hv'] at hp; exact absurd hp (by decide)
    · have c1 : ¬ r.toUSize < n.toUSize := by rw [USize.lt_iff_toNat_lt, toUSize_toNat (by omega), tn]; exact h1
      simp only [c1, ↓reduceIte]
      rw [show min r n = n by omega] at hP
      exact ⟨trivial, hP, fun _ _ => trivial⟩

/-! ## A página inteira -/

/-- A linha `i` é válida? -/
def vbit (valid : Option ByteArray) (i : Nat) : Bool :=
  match valid with
  | none => true
  | some bm => bitAt bm i

/-- O bitmap, se houver, cobre `n` linhas. -/
def ValidOK (valid : Option ByteArray) (n : Nat) : Prop := ∀ bm ∈ valid, (n + 7) / 8 ≤ bm.size ∧ bm.size < USize.size

theorem countValid_eq {valid : Option ByteArray} {n s e : Nat} (hv : ValidOK valid n) (hse : s ≤ e) (hen : e ≤ n)
    (hs : s % 8 = 0) (hn : n + 64 < USize.size) : E.countValid valid s e = cnt (vbit valid) s (e - s) := by
  cases valid with
  | none => exact (cnt_all.2 fun _ _ => rfl).symm
  | some bm => exact countValid_some bm (hv bm rfl).2 hse hs (by omega)

/-- O leitor recupera a validade das linhas da página e quantas são; com todas válidas, só importa a contagem. -/
theorem defLevels_page {valid : Option ByteArray} {b : ByteArray} {n s e p : Nat} (hv : ValidOK valid n) (hse : s < e)
    (hen : e ≤ n) (hs : s % 8 = 0) (hn : n * 8 < USize.size) (hbu : b.size < USize.size) :
    let c := cnt (vbit valid) s (e - s)
    let L := E.defLevels valid s e c
    p + L.size ≤ b.size → (∀ i < L.size, gb b (p + i) = gb L i) →
    ∃ pv, K.defLevels b p (p + L.size) (e - s) = .ok (pv, c) ∧
      (c ≠ e - s → pv.size = (e - s + 7) / 8 ∧ ∀ i, bitAt pv i = (decide (i < e - s) && vbit valid (s + i))) := by
  intro c L hp hL
  have hU := usize_big
  have hU2 := usize_le
  have h128 : 2 ^ 62 < 128 ^ 10 := by decide
  by_cases hc : c = e - s
  · have hd : L = ByteArray.mk (denseLevels (e - s)).toArray := by
      rw [← defLevels_none s e c]
      cases valid with
      | none => rfl
      | some bm => simp only [L, E.defLevels, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hz : L.size = (denseLevels (e - s)).length := by rw [hd]; simp [← ByteArray.size_data]
    obtain ⟨pv, h⟩ := defLevels_dense (b := b) (p := p) (n := e - s) (by omega) (by omega) (by
      intro i hi
      rw [hL i (by omega), hd, gb_lt (by rw [← hd]; omega)]; simp [ByteArray.getElem_eq_getElem_data])
    exact ⟨pv, by rw [hz, h, hc], fun h => absurd hc h⟩
  · cases valid with
    | none => exact absurd (cnt_all.2 fun _ _ => rfl) hc
    | some bm =>
      obtain ⟨b1, b2⟩ := hv bm rfl
      obtain ⟨pv, h1, h2, h3⟩ := defLevels_sparse (bm := bm) (b := b) (p := p) (c := c) hs hse (by omega) hc hbu (by omega) (by omega) hp hL
      exact ⟨pv, h1, fun _ => ⟨h2, h3⟩⟩

theorem copySlice_end (src out : ByteArray) (s w : Nat) (h : s + w ≤ src.size) :
    src.copySlice s out out.size w = out ++ src.extract s (s + w) := by
  rw [ByteArray.copySlice_eq_append]
  have e1 : min w (src.data.size - s) = w := by simp only [ByteArray.size_data]; omega
  rw [e1]
  have e2 : out.extract 0 out.size = out := by simp
  have e3 : out.extract (out.size + w) out.data.size = .empty := by
    apply ByteArray.ext; simp
  rw [e2, e3, ByteArray.append_empty]

theorem compactWide_spec {bm src : ByteArray} {w a : Nat} (hbm : bm.size < USize.size) :
    ∀ k r (out : ByteArray), a ≤ r → (r + k) * w ≤ src.size → r + k < USize.size → out.size = cnt (bitAt bm) a (r - a) * w →
      Packed (bitAt bm) w src out a r →
      (E.compactWide w src bm r out k).size = cnt (bitAt bm) a (r + k - a) * w ∧ Packed (bitAt bm) w src (E.compactWide w src bm r out k) a (r + k) := by
  intro k
  induction k with
  | zero => intro r out _ _ _ h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro r out har hs hu h1 h2
    unfold E.compactWide
    rw [bitU_eq _ hbm, toUSize_toNat (by omega)]
    have hc := cnt_succ (bitAt bm) har
    have hrw : r * w + w ≤ src.size := by
      have : (r + 1) * w ≤ (r + (k + 1)) * w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    rw [show r + (k + 1) = r + 1 + k by omega]
    by_cases hv : bitAt bm r = true
    · rw [if_pos hv, copySlice_end _ _ _ _ hrw]
      rw [if_pos hv] at hc
      apply ih (r + 1) _ (by omega) (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hs) (by omega)
      · rw [ByteArray.size_append, h1, hc, Nat.succ_mul]; simp; omega
      · intro i i1 i2 hp j hj
        rw [gb_append]
        by_cases c : i < r
        · have hm := Nat.mul_le_mul_right w (cnt_mono (bitAt bm) a (show i + 1 - a ≤ r - a by omega))
          rw [cnt_succ _ i1, if_pos hp, Nat.succ_mul] at hm
          rw [if_pos (by omega)]; exact h2 i i1 c hp j hj
        · obtain rfl : i = r := by omega
          rw [if_neg (by omega), h1, gb_extract', Nat.add_sub_cancel_left, if_pos (by omega)]
    · rw [if_neg hv]
      rw [if_neg hv] at hc
      apply ih (r + 1) _ (by omega) (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hs) (by omega) (by rw [h1, hc, Nat.add_zero])
      intro i i1 i2 hp j hj
      by_cases c : i < r
      · exact h2 i i1 c hp j hj
      · obtain rfl : i = r := by omega
        exact absurd hp hv

/-- Os valores gravados de uma página, com ou sem bitmap. -/
theorem compactFixed_page {valid : Option ByteArray} {src : ByteArray} {w n s e : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16)
    (hv : ValidOK valid n) (hsrc : src.size = n * w) (hse : s ≤ e) (hen : e ≤ n) (hs : s % 8 = 0) (hn : n * 8 < USize.size)
    (hnw : n * w < USize.size) :
    let c := cnt (vbit valid) s (e - s)
    (E.compactFixed w src valid s e c).size = c * w ∧ Packed (vbit valid) w src (E.compactFixed w src valid s e c) s e := by
  intro c
  have hU := usize_big
  have hew : e * w ≤ n * w := Nat.mul_le_mul_right _ hen
  cases valid with
  | none =>
    have hc : ∀ m, cnt (vbit none) s m = m := fun m => cnt_all.2 fun _ _ => rfl
    have hsw : s * w ≤ e * w := Nat.mul_le_mul_right _ hse
    have e1 : (e - s) * w = e * w - s * w := Nat.sub_mul ..
    simp only [c, E.compactFixed]
    refine ⟨by rw [hc]; simp; omega, fun i h1 h2 _ k hk => ?_⟩
    have e2 : (i - s) * w = i * w - s * w := Nat.sub_mul ..
    have e3 : s * w ≤ i * w := Nat.mul_le_mul_right _ h1
    have e4 : i * w + w ≤ e * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
    rw [hc, gb_extract', ite_eq_left (by omega)]; congr 1; omega
  | some bm =>
    rcases hw with hw | hw | rfl
    · exact compactFixed_some (.inl hw) (hv bm rfl).2 (by omega) hse hs (by omega) (by omega)
    · exact compactFixed_some (.inr hw) (hv bm rfl).2 (by omega) hse hs (by omega) (by omega)
    · simp only [c, E.compactFixed, show ¬ (16 ≤ 8) by omega, ↓reduceIte]
      have hz : (ByteArray.emptyWithCapacity (cnt (vbit (some bm)) s (e - s) * 16)).size = 0 := rfl
      have := compactWide_spec (src := src) (w := 16) (a := s) (hv bm rfl).2 (e - s) s (ByteArray.emptyWithCapacity (cnt (vbit (some bm)) s (e - s) * 16))
        (Nat.le_refl s) (by rw [show s + (e - s) = e by omega]; omega) (by omega) (by rw [hz, Nat.sub_self]; simp [cnt])
        (fun i h1 h2 => absurd h2 (by omega))
      rwa [show s + (e - s) - s = e - s by omega, show s + (e - s) = e by omega] at this

/-- O estado da leitura de uma coluna de `n` linhas depois das linhas `[0, r)`. -/
structure Got (p : Nat → Bool) (src : ByteArray) (n w r : Nat) (st : ColState) : Prop where
  size : st.vals.size = n * w
  vsize : st.valid.size = (n + 7) / 8
  bits : ∀ i, bitAt st.valid i = (decide (i < r) && p i)
  vals : ∀ i < r, p i = true → ∀ k < w, gb st.vals (i * w + k) = gb src (i * w + k)
  nulls : st.nulls = r - cnt p 0 r

/-- Uma página já localizada: se níveis e valores são os das linhas `[s, e)`, decodificá-la avança de `s` para `e`. -/
theorem decodeInto_page {t : DType} {p : Nat → Bool} {src pv : ByteArray} {n w s e : Nat} (ht : width t = w) (hw : 0 < w)
    (hse : s < e) (hen : e ≤ n) (hs : s % 8 = 0) (hn : n * 8 < USize.size) (hnw : n * w < USize.size) (pg : Page) (pb : PageBuf) (st : ColState)
    (d : Option Dict) (henc : pg.enc = pageEnc (physOf t) 0) (hnv : pg.nv = e - s) (hvu : pb.vb.size < USize.size)
    (hl : K.defLevels pb.lb pb.ls pb.le (e - s) = .ok (pv, cnt p s (e - s)))
    (hb : cnt p s (e - s) ≠ e - s → pv.size = (e - s + 7) / 8 ∧ ∀ i, bitAt pv i = (decide (i < e - s) && p (s + i)))
    (hve : pb.ve = pb.vs + cnt p s (e - s) * w) (hvs : pb.ve ≤ pb.vb.size)
    (hP : ∀ i, s ≤ i → i < e → p i = true → ∀ k < w, gb pb.vb (pb.vs + cnt p s (i - s) * w + k) = gb src (i * w + k))
    (hG : Got p src n w s st) :
    ∃ st', decodeInto t true d pg pb s st = .ok st' ∧ Got p src n w e st' := by
  have hU := usize_big
  have hU2 := usize_le
  have hw48 : w = 4 ∨ w = 8 ∨ w = 16 := by subst ht; cases t <;> simp [width] at hw ⊢
  have hcle := cnt_le p s (e - s)
  have hew : e * w ≤ n * w := Nat.mul_le_mul_right _ hen
  have e1 : (e - s) * w = e * w - s * w := Nat.sub_mul ..
  have hsw : s * w ≤ e * w := Nat.mul_le_mul_right _ (by omega)
  have hnull : st.nulls + (e - s - cnt p s (e - s)) = e - cnt p 0 e := by
    have h1 := cnt_le p 0 s
    have h2 := cnt_add p 0 s (e - s)
    rw [show s + (e - s) = e by omega, Nat.zero_add] at h2
    rw [hG.nulls]; omega
  obtain ⟨vals', valid', hdec, hz, hvz, hbits, hlow, hnew⟩ : ∃ vals' valid',
      decodeInto t true d pg pb s st = .ok ⟨vals', valid', st.nulls + (e - s - cnt p s (e - s))⟩ ∧
      vals'.size = n * w ∧ valid'.size = (n + 7) / 8 ∧ (∀ i, bitAt valid' i = (decide (i < e) && p i)) ∧
      (∀ j < s * w, gb vals' j = gb st.vals j) ∧
      ∀ i, s ≤ i → i < e → p i = true → ∀ k < w, gb vals' (i * w + k) = gb src (i * w + k) := by
    obtain ⟨sv, sb, sn⟩ := st
    obtain ⟨z1, z2, z3, z4, z5⟩ := hG
    dsimp only at z1 z2 z3 z4 z5 ⊢
    by_cases hc : cnt p s (e - s) = e - s
    · -- todas válidas
      have hall := cnt_all.1 hc
      obtain ⟨o1, o2⟩ := setRange_bits sb s e (by omega) (by omega)
      rw [hc] at hve
      have g := fun j => gb_copySlice pb.vb sv pb.vs (s * w) ((e - s) * w) j false (by omega) (by omega)
      refine ⟨pb.vb.copySlice pb.vs sv (s * w) ((e - s) * w) false, setRange sb s e, ?_, ?_, by omega, ?_, ?_, ?_⟩
      · unfold decodeInto
        have hlt : ¬ pb.ve - pb.vs < (e - s) * w := by omega
        have hse' : s + (e - s) = e := by omega
        have hpl := asPlain_page ht pb.vb (pres := e - s) (s := pb.vs) (e := pb.ve) (by omega) hvs hvu
        rw [← henc] at hpl
        cases t <;> simp [width] at ht <;> first
          | (exfalso; omega)
          | (subst ht
             simp only [↓reduceIte, hnv, hl, hc]
             simp only [bind, Except.bind, pure, Except.pure, hpl, hlt, ↓reduceIte, width, beq_self_eq_true, Bool.not_true,
               Bool.false_eq_true, hse']
             rfl)
      · rw [size_copySlice _ _ _ _ _ _ (by omega) (by omega)]; exact z1
      · intro i; rw [o2, z3]
        by_cases c1 : i < s
        · simp [c1, show i < e by omega]; omega
        · by_cases c2 : i < e
          · have := hall (i - s) (by omega)
            rw [show s + (i - s) = i by omega] at this
            simp [c1, c2, this]; omega
          · simp [c1, c2]
      · intro j hj; rw [g, ite_eq_right (by omega)]
      · intro i h1 h2 hp k hk
        have e2 : (i - s) * w = i * w - s * w := Nat.sub_mul ..
        have e3 : s * w ≤ i * w := Nat.mul_le_mul_right _ h1
        have e4 : i * w + w ≤ e * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
        rw [g, ite_eq_left (by omega), ← hP i h1 h2 hp k hk,
          show cnt p s (i - s) = i - s from cnt_all.2 fun m hm => hall m (by omega)]
        congr 1; omega
    · -- com nulos
      obtain ⟨b1, b2⟩ := hb hc
      obtain ⟨o1, o2⟩ := orBits_bits (src := pv) (dst := sb) (sb := 0) (row := s) (c := e - s) (by omega) (by omega) (by omega) hs
        (by omega) (by omega) (fun i hi => by rw [z3]; simp; omega)
      have hcc : ∀ m ≤ e - s, cnt (bitAt pv) 0 m = cnt p s m := fun m hm =>
        cnt_congr fun i hi => by rw [Nat.zero_add, b2]; simp [show i < e - s by omega]
      obtain ⟨x1, x2, x3⟩ := expand_spec (pv := pv) (src := pb.vb) (w := w) (s := pb.vs) (ob := s * w) (n := e - s) hw48 (by omega) hvu
        (by rw [hcc _ (Nat.le_refl _)]; omega) (by omega) (e - s) 0 0 sv (by omega) (by omega) (by omega) (by omega)
        (fun _ => by simp [cnt]) (by intro i hi; omega)
      refine ⟨_, orBits pv 0 sb s (e - s), ?_, x1.trans z1, by omega, ?_, x3, ?_⟩
      · unfold decodeInto
        have hlt : ¬ pb.ve - pb.vs < cnt p s (e - s) * w := by omega
        have hcb : (cnt p s (e - s) == e - s) = false := by simpa using hc
        have hpl := asPlain_page ht pb.vb (pres := cnt p s (e - s)) (s := pb.vs) (e := pb.ve) (by omega) hvs hvu
        rw [← henc] at hpl
        cases t <;> simp [width] at ht <;> first
          | (exfalso; omega)
          | (subst ht
             simp only [↓reduceIte, hnv, hl]
             simp only [bind, Except.bind, pure, Except.pure, hpl, hlt, ↓reduceIte, width, hcb, Bool.not_true, Bool.false_eq_true]
             rfl)
      · intro i; rw [o2, z3, b2]
        by_cases c1 : i < s
        · simp [c1, show i < e by omega]
        · by_cases c2 : i < e
          · simp [c1, c2, show i < s + (e - s) by omega, show i - s < e - s by omega, show s + (i - s) = i by omega]
          · simp [c1, c2, show ¬ i < s + (e - s) by omega]
      · intro i h1 h2 hp k hk
        have e2 : (i - s) * w = i * w - s * w := Nat.sub_mul ..
        have e3 : s * w ≤ i * w := Nat.mul_le_mul_right _ h1
        have := x2 (i - s) (by omega) (by rw [b2]; simp [show s + (i - s) = i by omega, hp]; omega) k hk
        rw [hcc _ (by omega), show s * w + (i - s) * w = i * w by omega] at this
        rw [this, hP i h1 h2 hp k hk]
  refine ⟨_, hdec, hz, hvz, hbits, ?_, hnull⟩
  intro i hi hp k hk
  by_cases c : i < s
  · have : i * w + w ≤ s * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ c
    rw [hlow _ (by omega)]; exact hG.vals i c hp k hk
  · exact hnew i (by omega) hi hp k hk

end Tabulean.Parquet
