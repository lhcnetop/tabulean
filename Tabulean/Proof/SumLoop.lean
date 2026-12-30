import Tabulean.Compute.GroupAgg
import Tabulean.Proof.RawWords
import Tabulean.Proof.FloatBits

/-! # O laço das somas é o laço direto

`aggSum` guarda a soma do grupo corrente em registradores enquanto a chave se repete, e só a grava quando a chave muda.
`aggSum_eq`: o resultado é, byte a byte, o de `aggDirect` com `.sumF`, que grava a cada linha. -/

namespace Tabulean.W64

theorem set_congr (a b : ByteArray) (j k : Nat) (v : UInt8) (ha : j < a.size) (hb : j < b.size) (h : j ≠ k → a[k]! = b[k]!) :
    (a.set! j v)[k]! = (b.set! j v)[k]! := by
  rw [ByteArray.getElem!_set! _ _ _ _ ha, ByteArray.getElem!_set! _ _ _ _ hb]
  split
  · rfl
  · rename_i hn; exact h hn

/-- Dentro da palavra escrita, o byte não depende do que havia antes. -/
theorem uset_get_inside (a b : ByteArray) (i : USize) (v : UInt64) (ha : i.toNat + 8 ≤ a.size) (hb : i.toNat + 8 ≤ b.size)
    (k : Nat) (h1 : i.toNat ≤ k) (h2 : k < i.toNat + 8) : (a.usetUInt64LE i v ha)[k]! = (b.usetUInt64LE i v hb)[k]! := by
  unfold ByteArray.usetUInt64LE
  iterate 8
    refine set_congr _ _ _ _ _ (by (try simp only [ByteArray.size_set!]); omega) (by (try simp only [ByteArray.size_set!]); omega) (fun _ => ?_)
  omega

theorem ext! {a b : ByteArray} (h : a.size = b.size) (hk : ∀ k : Nat, a[k]! = b[k]!) : a = b :=
  ByteArray.ext_getElem h fun k h1 h2 => by have := hk k; rwa [getElem!_pos a k h1, getElem!_pos b k h2] at this

end Tabulean.W64

namespace Tabulean.Raw

theorem wr64_wr64_same (a : ByteArray) (i : USize) (u v : UInt64) : wr64 (wr64 a i u) i v = wr64 a i v := by
  by_cases h : i < a.usize / 8
  · have e : ∀ u, wr64 a i u = a.usetUInt64LE (i * 8) u (ok a i 8 (by decide) h) := fun u => dite_eq_left h
    have hs : (wr64 a i u).usize = a.usize := by simp only [ByteArray.usize, size_wr64]
    have h' : i < (wr64 a i u).usize / 8 := by rw [hs]; exact h
    have e' : wr64 (wr64 a i u) i v = (wr64 a i u).usetUInt64LE (i * 8) v (ok _ i 8 (by decide) h') := dite_eq_left h'
    refine W64.ext! (by simp) fun k => ?_
    rw [e', e v]
    by_cases hk : (i * 8).toNat ≤ k ∧ k < (i * 8).toNat + 8
    · exact W64.uset_get_inside _ _ _ _ _ _ _ hk.1 hk.2
    · rw [W64.uset_get_outside _ _ _ _ _ (by omega), W64.uset_get_outside _ _ _ _ _ (by omega), e u, W64.uset_get_outside _ _ _ _ _ (by omega)]
  · have e : ∀ u, wr64 a i u = a := fun u => dite_eq_right h
    rw [e u]

theorem wr64_comm (a : ByteArray) (i j : USize) (u v : UInt64) (hs : a.size < USize.size) (hij : i ≠ j) :
    wr64 (wr64 a i u) j v = wr64 (wr64 a j v) i u := by
  have su : ∀ (b : ByteArray), b.size = a.size → b.usize = a.usize := fun b h => by simp only [ByteArray.usize, h]
  by_cases hi : i < a.usize / 8
  · by_cases hj : j < a.usize / 8
    · have ci := (cond8 a i hs).mp hi
      have cj := (cond8 a j hs).mp hj
      have ei : (i * 8).toNat = i.toNat * 8 := by rw [idx8 i (by omega), toNat_ofNat_lt (by omega)]
      have ej : (j * 8).toNat = j.toNat * 8 := by rw [idx8 j (by omega), toNat_ofNat_lt (by omega)]
      have hne : i.toNat ≠ j.toNat := fun e => hij (USize.toNat_inj.mp e)
      have w : ∀ (b : ByteArray) (hb : b.size = a.size) (u : UInt64), wr64 b i u = b.usetUInt64LE (i * 8) u (by rw [hb]; omega) :=
        fun b hb u => dite_eq_left (by rw [su b hb]; exact hi)
      have w' : ∀ (b : ByteArray) (hb : b.size = a.size) (u : UInt64), wr64 b j u = b.usetUInt64LE (j * 8) u (by rw [hb]; omega) :=
        fun b hb u => dite_eq_left (by rw [su b hb]; exact hj)
      refine W64.ext! (by simp) fun k => ?_
      rw [w' (wr64 a i u) (by simp), w (wr64 a j v) (by simp)]
      by_cases k1 : i.toNat * 8 ≤ k ∧ k < i.toNat * 8 + 8
      · rw [W64.uset_get_outside _ _ _ _ _ (by omega), w a rfl]
        exact W64.uset_get_inside _ _ _ _ _ _ _ (by omega) (by omega)
      · rw [W64.uset_get_outside (wr64 a j v) _ _ _ _ (by omega)]
        by_cases k2 : j.toNat * 8 ≤ k ∧ k < j.toNat * 8 + 8
        · rw [w' a rfl]
          exact W64.uset_get_inside _ _ _ _ _ _ _ (by omega) (by omega)
        · rw [W64.uset_get_outside _ _ _ _ _ (by omega), w a rfl, w' a rfl, W64.uset_get_outside _ _ _ _ _ (by omega),
            W64.uset_get_outside _ _ _ _ _ (by omega)]
    · have e : ∀ b : ByteArray, b.size = a.size → wr64 b j v = b := fun b h => dite_eq_right (by rw [su b h]; exact hj)
      rw [e a rfl, e _ (by simp)]
  · have e : ∀ b : ByteArray, b.size = a.size → wr64 b i u = b := fun b h => dite_eq_right (by rw [su b h]; exact hi)
    rw [e a rfl, e _ (by simp)]

end Tabulean.Raw

namespace Tabulean.GAgg
open Raw

theorem add_ne (b : USize) (x y : Nat) (hx : x < 8) (hy : y < 8) (h : x ≠ y) : b + USize.ofNat x ≠ b + USize.ofNat y := by
  intro e
  have e : USize.ofNat x = USize.ofNat y := by
    have := congrArg (fun z => z - b) e
    simpa [USize.add_comm b, USize.add_sub_cancel] using this
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  have := congrArg USize.toNat e
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
  exact h this

/-- O grupo `g` está dentro de `acc`, e `acc` cabe na memória. -/
structure Cabe (acc : ByteArray) (g : USize) : Prop where
  sz : acc.size < USize.size
  h2 : g * 5 + 2 < acc.usize / 8
  h3 : g * 5 + 3 < acc.usize / 8
  h4 : g * 5 + 4 < acc.usize / 8

/-- Começar a acumular em registradores. -/
theorem upd_grava {acc : ByteArray} {g : USize} (H : Cabe acc g) (x : UInt64) :
    upd .sumF acc g true x = grava acc g (rd64 acc (g * 5 + 2) + 1) (Float.ofBits (rd64 acc (g * 5 + 3)) + Float.ofBits x) (rd64 acc (g * 5 + 4) + 1) := by
  have n23 : g * 5 + 2 ≠ g * 5 + 3 := add_ne _ 2 3 (by decide) (by decide) (by decide)
  have n24 : g * 5 + 2 ≠ g * 5 + 4 := add_ne _ 2 4 (by decide) (by decide) (by decide)
  simp only [upd, ite_true, grava, rd64_wr64_ne _ _ _ _ H.sz n23, rd64_wr64_ne _ _ _ _ H.sz n24]
  rfl

/-- Mais uma linha do mesmo grupo. -/
theorem upd_grava_grava {acc : ByteArray} {g : USize} (H : Cabe acc g) (r c : UInt64) (x : Float) (hv : Bool) (y : UInt64) :
    upd .sumF (grava acc g r x c) g hv y = if hv then grava acc g (r + 1) (x + Float.ofBits y) (c + 1) else grava acc g (r + 1) x c := by
  have n23 : g * 5 + 2 ≠ g * 5 + 3 := add_ne _ 2 3 (by decide) (by decide) (by decide)
  have n24 : g * 5 + 2 ≠ g * 5 + 4 := add_ne _ 2 4 (by decide) (by decide) (by decide)
  have n34 : g * 5 + 3 ≠ g * 5 + 4 := add_ne _ 3 4 (by decide) (by decide) (by decide)
  have hs := H.sz
  have i2 := (cond8 _ _ hs).mp H.h2; have i3 := (cond8 _ _ hs).mp H.h3; have i4 := (cond8 _ _ hs).mp H.h4
  have r2 : rd64 (grava acc g r x c) (g * 5 + 2) = r := by
    unfold grava
    rw [rd64_wr64_ne _ _ _ _ (by simpa using hs) n24.symm, rd64_wr64_ne _ _ _ _ (by simpa using hs) n23.symm, rd64_wr64_self _ _ _ hs i2]
  have g1 : wr64 (grava acc g r x c) (g * 5 + 2) (r + 1) = grava acc g (r + 1) x c := by
    unfold grava
    rw [wr64_comm _ _ _ _ _ (by simpa using hs) n24.symm, wr64_comm _ _ _ _ _ (by simpa using hs) n23.symm, wr64_wr64_same]
  have r3 : rd64 (grava acc g (r + 1) x c) (g * 5 + 3) = x.toBits := by
    unfold grava
    rw [rd64_wr64_ne _ _ _ _ (by simpa using hs) n34.symm, rd64_wr64_self _ _ _ (by simpa using hs) (by simpa using i3)]
  have r4 : rd64 (grava acc g (r + 1) x c) (g * 5 + 4) = c := by
    unfold grava
    rw [rd64_wr64_self _ _ _ (by simpa using hs) (by simpa using i4)]
  simp only [upd, r2, g1, r3, r4]
  split
  · simp only [Op.addS, Op.addC, Float.ofBits_toBits]
    unfold grava
    rw [wr64_comm _ _ _ _ _ (by simpa using hs) n34.symm, wr64_wr64_same, wr64_wr64_same]
  · rfl

/-- **O laço das somas dá o mesmo resultado que o laço direto.** -/
theorem aggSum_eq {n : Nat} (key : Fin n → UInt64) (valid vv : Fin n → Bool) (vx : Fin n → UInt64) (mn : UInt64) (hi : USize) (hhi : hi.toNat ≤ n) :
    ∀ (m : Nat) (i : USize) (slots acc : ByteArray) (ng nullG : USize) (hasNull : Bool), hi.toNat - i.toNat = m →
      (∀ g ck r x c, aggSum key valid vv vx mn hi hhi slots false i acc ng nullG hasNull g ck r x c =
        aggDirect .sumF key valid vv vx mn i hi hhi slots acc ng nullG hasNull) ∧
      (∀ g ck r x c, Cabe acc g → (rd32 slots (ck - mn).toUSize == 0) = false → g = (rd32 slots (ck - mn).toUSize).toUSize - 1 →
        aggSum key valid vv vx mn hi hhi slots true i acc ng nullG hasNull g ck r x c =
        aggDirect .sumF key valid vv vx mn i hi hhi slots (grava acc g r x c) ng nullG hasNull) := by
  intro m
  induction m with
  | zero =>
    intro i slots acc ng nullG hasNull hm
    have hlt : ¬ i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    constructor
    · intros; unfold aggSum aggDirect; rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
    · intros; unfold aggSum aggDirect; rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
  | succ m ih =>
    intro i slots acc ng nullG hasNull hm
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hs := usize_toNat_succ i hi hlt
    have ih := fun slots acc ng nullG hasNull => ih (i + 1) slots acc ng nullG hasNull (by omega)
    have F : ∀ (acc : ByteArray) g ck r x c, aggSum key valid vv vx mn hi hhi slots false i acc ng nullG hasNull g ck r x c =
        aggDirect .sumF key valid vv vx mn i hi hhi slots acc ng nullG hasNull := by
      intro acc g ck r x c
      unfold aggSum aggDirect
      rw [dite_eq_left hlt, dite_eq_left hlt]
      simp only [Bool.false_eq_true, ite_false]
      split
      · split
        · exact (ih ..).1 ..
        · rename_i hz
          split
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
            have H : Cabe acc ((rd32 slots (key ⟨i.toNat, _⟩ - mn).toUSize).toUSize - 1) := ⟨Nat.lt_of_lt_of_le c2 USize.le_size, c3, c4, c5⟩
            rw [c1, upd_grava H]
            exact (ih ..).2 _ _ _ _ _ H (by simpa using hz) rfl
          · exact (ih ..).1 ..
      · split
        · exact (ih ..).1 ..
        · exact (ih ..).1 ..
    refine ⟨F acc, fun g ck r x c H hz hg => ?_⟩
    unfold aggSum
    rw [dite_eq_left hlt]
    simp only [ite_true, FloatDecode.decode_eq]
    split
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have D : aggDirect .sumF key valid vv vx mn i hi hhi slots (grava acc g r x c) ng nullG hasNull =
          aggDirect .sumF key valid vv vx mn (i + 1) hi hhi slots (upd .sumF (grava acc g r x c) g (vv ⟨i.toNat, by omega⟩) (vx ⟨i.toNat, by omega⟩)) ng nullG hasNull := by
        rw [aggDirect, dite_eq_left hlt]
        simp only [hk.1, hk.2, ite_true, hz, Bool.false_eq_true, ite_false, ← hg]
      rw [D, upd_grava_grava H]
      split
      · rename_i hv
        rw [(ih ..).2 _ _ _ _ _ H hz hg]
      · rename_i hv
        rw [(ih ..).2 _ _ _ _ _ H hz hg]
    · exact F ..

end Tabulean.GAgg
