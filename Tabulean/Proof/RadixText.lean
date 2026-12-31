import Tabulean.Proof.RadixPar
import Tabulean.Compute.SortText
import Tabulean.Compute.TextCmp

/-! # O radix de textos ordena pelos bytes

`textOrder` recebe as linhas em ordem de comprimento e as põe na ordem dos bytes, do último pedaço de 8 bytes para o primeiro
(`textOrder_spec`). `ordAt q` é a ordem das linhas depois dos pedaços `q`, `q + 1`, …: pelos bytes a partir de `8 * q` e, se empatam, pelo
comprimento. Com `q = 0` ela é a dos textos, porque textos com os mesmos bytes têm o mesmo comprimento. -/

namespace Tabulean.Radix
open Raw
open Tabulean.Utf8 (byteAt cmpGo)
open Tabulean.Parquet (size_copySlice)

/-! ## Oito bytes como um número -/

/-- Os bytes `f 0, f 1, …, f (k - 1)` como um número, o primeiro na frente. -/
def beN (f : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => (f 0).toNat * 256 ^ k + beN (fun i => f (i + 1)) k

theorem beN_lt (k : Nat) : ∀ f, beN f k < 256 ^ k := by
  induction k with
  | zero => intro f; simp [beN]
  | succ k ih =>
    intro f
    have := ih fun i => f (i + 1)
    have h := (f 0).toNat_lt
    have := Nat.mul_le_mul_right (256 ^ k) (show (f 0).toNat + 1 ≤ 256 by omega)
    rw [Nat.add_mul] at this
    rw [beN, Nat.pow_succ]; omega

theorem beN_congr {f g : Nat → UInt8} (k : Nat) (h : ∀ i < k, f i = g i) : beN f k = beN g k := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [beN, beN, h 0 (by omega), ih fun i hi => h (i + 1) (by omega)]

theorem beN_zero (k : Nat) {f : Nat → UInt8} (h : ∀ i < k, f i = 0) : beN f k = 0 := by
  rw [beN_congr k (g := fun _ => 0) h]
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [beN, ih]; simp

theorem beN_bit (k : Nat) : ∀ (f : Nat → UInt8) (j r : Nat), j < k → r < 8 → (beN f k).testBit (8 * (k - 1 - j) + r) = (f j).toNat.testBit r := by
  induction k with
  | zero => intro f j r h; omega
  | succ k ih =>
    intro f j r hj hr
    have hl := beN_lt k fun i => f (i + 1)
    have e : 256 ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
    rw [e] at hl
    rw [beN, e, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hl]
    cases j with
    | zero => rw [ite_eq_right (by omega)]; congr 1; omega
    | succ j =>
      rw [ite_eq_left (by omega), ← ih (fun i => f (i + 1)) j r (by omega) hr]; congr 1; omega

/-- Um número de 8 bytes é decidido pelos bits deles. -/
theorem eq_beN {w : UInt64} {f : Nat → UInt8} (h : ∀ j < 8, ∀ r < 8, w.toNat.testBit (8 * (7 - j) + r) = (f j).toNat.testBit r) : w.toNat = beN f 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have := h (7 - i / 8) (by omega) (i % 8) (by omega)
    have e : 8 * (7 - (7 - i / 8)) + i % 8 = i := by omega
    have b := beN_bit 8 f (7 - i / 8) (i % 8) (by omega) (by omega)
    rw [show 8 - 1 - (7 - i / 8) = 7 - (7 - i / 8) by omega, e] at b
    rw [e] at this
    rw [this, b]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (beN_lt 8 f) (by rw [show 256 ^ 8 = 2 ^ 64 from rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## A ordem dos pedaços e a dos bytes -/

/-- O byte `k` do trecho `[p, pe)`, com zeros depois do fim. -/
def padAt (a : ByteArray) (p pe : Nat) (k : Nat) : UInt8 := if p + k < pe then byteAt a (p + k) else 0

theorem padAt_succ (a : ByteArray) (p pe : Nat) : (fun k => padAt a p pe (k + 1)) = padAt a (p + 1) pe := by
  funext k; unfold padAt; rw [show p + (k + 1) = p + 1 + k by omega]

theorem padAt_zero (a : ByteArray) {p pe : Nat} (h : pe ≤ a.size) (hp : p < pe) : padAt a p pe 0 = a[p] := by
  unfold padAt byteAt; rw [ite_eq_left (by omega), dite_eq_left (by omega)]; rfl

theorem padAt_end (a : ByteArray) {p pe : Nat} (hp : pe ≤ p) (k : Nat) : padAt a p pe k = 0 := by
  unfold padAt; rw [ite_eq_right (by omega)]

/-- Pedaço menor, texto menor. -/
theorem cmpGo_of_lt (a : ByteArray) (K : Nat) : ∀ (p pe q qe : Nat) (ha : pe ≤ a.size) (hb : qe ≤ a.size),
    beN (padAt a p pe) K < beN (padAt a q qe) K → cmpGo a a p pe q qe ha hb = .lt := by
  induction K with
  | zero => intro p pe q qe _ _ h; simp [beN] at h
  | succ K ih =>
    intro p pe q qe ha hb h
    rw [cmpGo]
    by_cases hq : q < qe
    · by_cases hp : p < pe
      · rw [dite_eq_left hp, dite_eq_left hq]
        rw [beN, beN, padAt_succ, padAt_succ, padAt_zero a ha hp, padAt_zero a hb hq] at h
        have l1 := beN_lt K (padAt a (p + 1) pe)
        have l2 := beN_lt K (padAt a (q + 1) qe)
        by_cases h1 : a[p] < a[q]
        · rw [ite_eq_left h1]
        · have h1' : a[q].toNat ≤ a[p].toNat := UInt8.le_iff_toNat_le.mp (UInt8.not_lt.mp h1)
          have h2 : ¬ a[q] < a[p] := fun k => by
            have := Nat.mul_le_mul_right (256 ^ K) (show a[q].toNat + 1 ≤ a[p].toNat from UInt8.lt_iff_toNat_lt.mp k)
            rw [Nat.add_mul] at this; omega
          have h2' : a[p].toNat ≤ a[q].toNat := UInt8.le_iff_toNat_le.mp (UInt8.not_lt.mp h2)
          rw [ite_eq_right h1, ite_eq_right h2]
          rw [show a[p].toNat = a[q].toNat by omega] at h
          exact ih _ _ _ _ ha hb (by omega)
      · rw [dite_eq_right hp, ite_eq_left hq]
    · rw [beN_zero (K + 1) fun i _ => padAt_end a (Nat.le_of_not_lt hq) i] at h; omega

/-- Pedaços iguais: decide o que vem depois, e no fim o comprimento. -/
theorem cmpGo_of_eq (a : ByteArray) (K : Nat) : ∀ (p pe q qe : Nat) (ha : pe ≤ a.size) (hb : qe ≤ a.size),
    beN (padAt a p pe) K = beN (padAt a q qe) K →
      (cmpGo a a (p + K) pe (q + K) qe ha hb = .lt → cmpGo a a p pe q qe ha hb = .lt) ∧
      (cmpGo a a (p + K) pe (q + K) qe ha hb = .eq → pe - p < qe - q → cmpGo a a p pe q qe ha hb = .lt) ∧
      (cmpGo a a (p + K) pe (q + K) qe ha hb = .eq → pe - p = qe - q → cmpGo a a p pe q qe ha hb = .eq) := by
  induction K with
  | zero =>
    intro p pe q qe ha hb _
    refine ⟨id, fun h hl => ?_, fun h _ => h⟩
    -- iguais byte a byte, com comprimentos diferentes: não pode ser
    exfalso
    rw [Nat.add_zero, Nat.add_zero, Utf8.cmpGo_eq] at h
    have := congrArg ByteArray.size (Std.LawfulEqCmp.eq_of_compare h)
    rw [ByteArray.size_extract, ByteArray.size_extract] at this; omega
  | succ K ih =>
    intro p pe q qe ha hb h
    rw [cmpGo.eq_def a a p]
    by_cases hp : p < pe
    · by_cases hq : q < qe
      · rw [beN, beN, padAt_succ, padAt_succ, padAt_zero a ha hp, padAt_zero a hb hq] at h
        have l1 := beN_lt K (padAt a (p + 1) pe)
        have l2 := beN_lt K (padAt a (q + 1) qe)
        have e : a[p].toNat = a[q].toNat := by
          rcases Nat.lt_trichotomy a[p].toNat a[q].toNat with k | k | k
          · have := Nat.mul_le_mul_right (256 ^ K) (show a[p].toNat + 1 ≤ a[q].toNat from k)
            rw [Nat.add_mul] at this; omega
          · exact k
          · have := Nat.mul_le_mul_right (256 ^ K) (show a[q].toNat + 1 ≤ a[p].toNat from k)
            rw [Nat.add_mul] at this; omega
        rw [e] at h
        have e' : a[p] = a[q] := UInt8.toNat_inj.mp e
        have := ih (p + 1) pe (q + 1) qe ha hb (by omega)
        rw [dite_eq_left hp, dite_eq_left hq, e', ite_eq_right (UInt8.lt_irrefl _), ite_eq_right (UInt8.lt_irrefl _)]
        rw [show p + 1 + K = p + (K + 1) by omega, show q + 1 + K = q + (K + 1) by omega] at this
        exact ⟨this.1, fun h1 h2 => this.2.1 h1 (by omega), fun h1 h2 => this.2.2 h1 (by omega)⟩
      · have : cmpGo a a (p + (K + 1)) pe (q + (K + 1)) qe ha hb ≠ .lt := by
          rw [cmpGo]; split
          · rw [dite_eq_right (by omega)]; simp
          · rw [ite_eq_right (by omega)]; simp
        exact ⟨fun h => absurd h this, fun _ _ => by omega, fun _ _ => by omega⟩
    · rw [dite_eq_right hp]
      by_cases hq : q < qe
      · rw [ite_eq_left hq]; exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => by omega⟩
      · rw [ite_eq_right hq]
        have : cmpGo a a (p + (K + 1)) pe (q + (K + 1)) qe ha hb = .eq := by
          rw [cmpGo, dite_eq_right (by omega), ite_eq_right (by omega)]
        rw [this]; exact ⟨fun h => h, fun _ _ => by omega, fun _ _ => rfl⟩

/-! ## O pedaço, como é calculado -/

theorem tailChunk_nat (data : ByteArray) (e : Nat) (k : Nat) : ∀ (p : Nat) (acc : UInt64), k ≤ 8 → acc.toNat < 256 ^ (8 - k) →
    (tailChunk data p e k acc).toNat = acc.toNat * 256 ^ k + beN (padAt data p e) k := by
  induction k with
  | zero => intro p acc _ _; simp [tailChunk, beN]
  | succ k ih =>
    intro p acc hk ha
    have hx : ∀ x : UInt8, ((acc <<< 8) ||| x.toUInt64).toNat = acc.toNat * 256 + x.toNat := by
      intro x
      have hx := x.toNat_lt
      have h8 : acc.toNat * 256 < 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_pos_right ha (show 0 < 256 by decide)
        rw [← Nat.pow_succ] at this
        exact Nat.lt_of_lt_of_le this (show _ ≤ 256 ^ 8 from Nat.pow_le_pow_right (by decide) (by omega))
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h8, UInt8.toNat_toUInt64,
        Nat.mul_comm, show 256 = 2 ^ 8 from rfl, Nat.two_pow_add_eq_or_of_lt hx]
    have hlt : acc.toNat * 256 + 256 ≤ 256 ^ (8 - k) := by
      have := Nat.mul_le_mul_right 256 (show acc.toNat + 1 ≤ 256 ^ (8 - (k + 1)) from ha)
      rw [← Nat.pow_succ, Nat.add_mul, show (8 - (k + 1)).succ = 8 - k by omega] at this; omega
    rw [tailChunk, ih _ _ (by omega) (by rw [hx]; have := UInt8.toNat_lt (if p < e then byteAt data p else 0); omega), hx, beN, padAt_succ]
    show _ = _ + ((if p + 0 < e then byteAt data (p + 0) else 0).toNat * 256 ^ k + _)
    rw [Nat.add_zero, Nat.add_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]
    rfl

theorem swapBy_bit (x m sh : UInt64) (hs : sh.toNat < 64) (i : Nat) :
    (swapBy x m sh).toNat.testBit i = (x.toNat.testBit (i + sh.toNat) && m.toNat.testBit i ||
      decide (i < 64) && (decide (sh.toNat ≤ i) && (x.toNat.testBit (i - sh.toNat) && m.toNat.testBit (i - sh.toNat)))) := by
  unfold swapBy
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.toNat_and, Nat.mod_eq_of_lt hs, Nat.testBit_or,
    Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.add_comm sh.toNat]


theorem swap_lvl {x m sh : UInt64} {s : Nat} (hs : sh.toNat = s) (h : s = 8 ∨ s = 16 ∨ s = 32)
    (hm : ∀ i < 64, m.toNat.testBit i = decide (i / s % 2 = 0)) (i : Nat) (hi : i < 64) :
    (swapBy x m sh).toNat.testBit i = x.toNat.testBit (i + s - 2 * s * (i / s % 2)) := by
  rw [swapBy_bit _ _ _ (by omega), hs, hm i hi, hm (i - s) (by omega)]
  have key : (i / s % 2 = 0 ∧ (s ≤ i → ¬ (i - s) / s % 2 = 0)) ∨ (i / s % 2 = 1 ∧ s ≤ i ∧ (i - s) / s % 2 = 0) := by
    rcases h with rfl | rfl | rfl <;> omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · by_cases h8 : s ≤ i
    · simp [h1, h2 h8]
    · simp [h1, h8]
  · rw [show i + s - 2 * s * (i / s % 2) = i - s by rw [h1]; omega]
    simp [h1, h2, h3, hi]

/-- `bswap64` troca o byte `k` pelo `7 - k`. -/
theorem bswap64_bit (x : UInt64) (k r : Nat) (hk : k < 8) (hr : r < 8) : (bswap64 x).toNat.testBit (8 * k + r) = x.toNat.testBit (8 * (7 - k) + r) := by
  have m1 : ∀ i < 64, (0x00FF00FF00FF00FF : UInt64).toNat.testBit i = decide (i / 8 % 2 = 0) := by decide +kernel
  have m2 : ∀ i < 64, (0x0000FFFF0000FFFF : UInt64).toNat.testBit i = decide (i / 16 % 2 = 0) := by decide +kernel
  have m3 : ∀ i < 64, (0x00000000FFFFFFFF : UInt64).toNat.testBit i = decide (i / 32 % 2 = 0) := by decide +kernel
  unfold bswap64
  rw [swap_lvl (s := 32) rfl (by omega) m3 _ (by omega), swap_lvl (s := 16) rfl (by omega) m2 _ (by omega), swap_lvl (s := 8) rfl (by omega) m1 _ (by omega)]
  congr 1; omega

theorem uget_bit (a : ByteArray) (p : USize) (h : p.toNat + 8 ≤ a.size) (k r : Nat) (hk : k < 8) (hr : r < 8) :
    (a.ugetUInt64LE p h).toNat.testBit (8 * k + r) = (byteAt a (p.toNat + k)).toNat.testBit r := by
  have e := Utf8.byte_of_join (fun k => a[p.toNat + k.val]'(by omega)) ⟨k, hk⟩
  have b := Utf8.byte_bit (a.ugetUInt64LE p h) k r hk hr
  rw [show ((a.ugetUInt64LE p h) >>> (8 * UInt64.ofNat k)).toUInt8 = a[p.toNat + k]'(by omega) from e] at b
  unfold byteAt
  rw [dite_eq_left (by omega)]
  exact b.symm

/-- **O pedaço é os 8 bytes a partir de `off`, com zeros depois do fim.** -/
theorem chunk_nat (offs data : ByteArray) (r : USize) (off : UInt64) (ho : off.toNat < 2 ^ 40) :
    (chunk offs data r off).toNat = beN (padAt data ((rd32 offs r).toNat + off.toNat) (rd32 offs (r + 1)).toNat) 8 := by
  have ha := (rd32 offs r).toNat_lt
  have he2 := (rd32 offs (r + 1)).toNat_lt
  have hb := big
  unfold chunk
  dsimp only
  generalize rd32 offs r = a at ha ⊢
  generalize rd32 offs (r + 1) = e at he2 ⊢
  have hp : (a.toUInt64 + off).toNat = a.toNat + off.toNat := by
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64]; omega
  have hee : e.toUInt64.toNat = e.toNat := UInt32.toNat_toUInt64 e
  generalize a.toUInt64 + off = p at hp ⊢
  split
  · rename_i hlt
    have hlt := UInt64.lt_iff_toNat_lt.mp hlt
    rw [hp, hee] at hlt
    have hpu : p.toUSize.toNat = a.toNat + off.toNat := by
      rw [UInt64.toNat_toUSize, hp]; exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
    split
    · rename_i h8
      have B : ∀ k < 8, ∀ r < 8, (bswap64 (data.ugetUInt64LE p.toUSize h8)).toNat.testBit (8 * (7 - k) + r) = (byteAt data (a.toNat + off.toNat + k)).toNat.testBit r := by
        intro k hk r hr
        rw [bswap64_bit _ _ _ (by omega) hr, show 7 - (7 - k) = k by omega, uget_bit _ _ _ _ _ hk hr, hpu]
      have hrest : (e.toUInt64 - p).toNat = e.toNat - (a.toNat + off.toNat) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hp, hee]
      generalize e.toUInt64 - p = rest at hrest ⊢
      split
      · rename_i hr8
        have hr8 : 8 ≤ rest.toNat := UInt64.le_iff_toNat_le.mp hr8
        apply eq_beN
        intro k hk r hr
        rw [B k hk r hr]; unfold padAt; rw [ite_eq_left (by omega)]
      · rename_i hr8
        have hr8 : ¬ 8 ≤ rest.toNat := fun h => hr8 (UInt64.le_iff_toNat_le.mpr h)
        have hsh : (64 - 8 * rest).toNat = 64 - 8 * rest.toNat := by
          have : (8 * rest).toNat = 8 * rest.toNat := by rw [UInt64.toNat_mul]; show 8 * _ % _ = _; omega
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [this]; show _ ≤ 64; omega)), this]; rfl
        apply eq_beN
        intro k hk r hr
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hsh, Nat.mod_eq_of_lt (show 64 - 8 * rest.toNat < 64 by omega), Nat.testBit_mod_two_pow,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        unfold padAt
        by_cases h1 : k < rest.toNat
        · rw [ite_eq_left (by omega), decide_eq_true (by omega), decide_eq_true (by omega), Bool.true_and, Bool.true_and, ← B k hk r hr]
          congr 1; omega
        · rw [ite_eq_right (by omega), decide_eq_false (p := _ ≥ _) (by omega)]; simp
    · rw [tailChunk_nat _ _ _ _ _ (by omega) (by simp), hp, hee]; simp
  · rename_i hlt
    have hlt := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    rw [hp, hee] at hlt
    rw [beN_zero 8 fun i _ => padAt_end _ (Nat.le_of_not_lt hlt) i]; rfl

/-! ## As linhas de um buffer de índices -/

variable {n : Nat}

/-- `idx` começa pelas linhas `W`. -/
def RowsAre (idx : ByteArray) (W : List (Fin n)) : Prop := ∀ k (h : k < W.length), g32 idx k = UInt32.ofNat W[k].val

/-- O índice de uma linha, de volta de 32 bits. -/
theorem row_nat (hn : n ≤ 2 ^ 32) (r : Fin n) : (UInt32.ofNat r.val).toNat = r.val := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le r.isLt hn)

theorem RowsAre.at (hn : n ≤ 2 ^ 32) {idx : ByteArray} {W : List (Fin n)} (h : RowsAre idx W) {k : USize} (hk : k.toNat < W.length) :
    (rd32 idx k).toUSize.toNat = W[k.toNat].val := by
  rw [rd32_g, h _ hk, UInt32.toNat_toUSize, row_nat hn]

/-- **Ordenar as linhas `V` pela chave.** -/
theorem sortRows_spec {keys idx : ByteArray} (hn : n ≤ 2 ^ 32) (mu : USize) (T : Nat) (hm : mu.toNat * 8 < USize.size)
    (hk : mu.toNat * 8 ≤ keys.size ∧ keys.size < USize.size) (hi4 : mu.toNat * 4 ≤ idx.size) (his : idx.size < USize.size)
    {V : List (Fin n)} (hV : V.length = mu.toNat) (key : Fin n → UInt64) (h1 : ∀ k (h : k < V.length), g64 keys k = key V[k]) (h2 : RowsAre idx V) :
    (sortPairs keys idx mu T).size = idx.size ∧ ∃ W, Stable (fun r => (key r).toNat) V W ∧ RowsAre (sortPairs keys idx mu T) W := by
  obtain ⟨p1, L, p2, p3⟩ := sortPairs_spec (keys := keys) (idx := idx) mu T hm hk hi4 his
  refine ⟨p1, ?_⟩
  let f : Fin n → UInt64 × UInt32 := fun r => (key r, UInt32.ofNat r.val)
  have e : prs keys idx mu.toNat = V.map f := by
    apply List.ext_getElem
    · simp [hV]
    · intro i a b
      have hi : i < V.length := by simpa using b
      rw [getElem_prs, List.getElem_map, h1 i hi, h2 i hi]
  rw [e] at p2
  cases V with
  | nil =>
    refine ⟨[], ⟨.refl _, fun _ _ => .nil⟩, fun k h => by simp at h⟩
  | cons v V =>
    let g : UInt64 × UInt32 → Fin n := fun x => if h : x.2.toNat < n then ⟨x.2.toNat, h⟩ else v
    have gf : ∀ r, g (f r) = r := fun r => by
      simp only [g, f, row_nat hn, r.isLt, dite_true]
    have fg : ∀ x ∈ L, f (g x) = x := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp (p2.perm.mem_iff.mp hx)
      rw [gf]
    refine ⟨L.map g, ⟨?_, fun R hR => ?_⟩, fun k h => ?_⟩
    · have := p2.perm.map g
      rwa [List.map_map, show g ∘ f = id from funext gf, List.map_id] at this
    · rw [List.pairwise_map]
      have := p2.ord (fun x y => R (g x) (g y)) (by rw [List.pairwise_map]; exact hR.imp fun h => by rwa [gf, gf])
      refine List.Pairwise.imp_of_mem ?_ this
      intro x y hx hy hxy
      have a := fg x hx
      have b := fg y hy
      have a : key (g x) = x.1 := congrArg Prod.fst a
      have b : key (g y) = y.1 := congrArg Prod.fst b
      rw [a, b]; exact hxy
    · have hl : L.length = mu.toNat := by rw [p2.perm.length_eq, List.length_map, hV]
      have hk : k < L.length := by simpa using h
      rw [p3.get hl.symm k hk, List.getElem_map]
      exact (congrArg Prod.snd (fg _ (List.getElem_mem hk))).symm

/-! ## A ordem depois de alguns pedaços -/

/-- Início, fim e comprimento do texto da linha `r`. -/
def tA (offs : ByteArray) (r : Fin n) : Nat := (g32 offs r.val).toNat
def tE (offs : ByteArray) (r : Fin n) : Nat := (g32 offs (r.val + 1)).toNat
def tL (offs : ByteArray) (r : Fin n) : Nat := tE offs r - tA offs r

/-- O trecho da linha está dentro dos bytes. -/
def Fits (offs data : ByteArray) (r : Fin n) : Prop := tA offs r ≤ tE offs r ∧ tE offs r ≤ data.size

/-- Compara os textos de `i` e `j` a partir do byte `8 * q`. -/
def cq (offs data : ByteArray) (q : Nat) (i j : Fin n) : Ordering :=
  compare (data.extract (tA offs i + 8 * q) (tE offs i)) (data.extract (tA offs j + 8 * q) (tE offs j))

/-- `i` vem antes de `j` pelos bytes a partir de `8 * q`; se empatam, pelo comprimento; e se empatam, por `R`. -/
def up (offs data : ByteArray) (q : Nat) (R : Prop) (i j : Fin n) : Prop :=
  cq offs data q i j = .lt ∨ cq offs data q i j = .eq ∧ (tL offs i < tL offs j ∨ tL offs i = tL offs j ∧ R)

/-- O mesmo, na direção pedida. -/
def ordAt (offs data : ByteArray) (d : Bool) (q : Nat) (R : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  if d then up offs data q (R i j) j i else up offs data q (R i j) i j

theorem cq_nil {offs data : ByteArray} {q : Nat} {i j : Fin n} (hi : tL offs i ≤ 8 * q) (hj : tL offs j ≤ 8 * q) : cq offs data q i j = .eq := by
  have e : ∀ r : Fin n, tL offs r ≤ 8 * q → data.extract (tA offs r + 8 * q) (tE offs r) = .empty := by
    intro r h
    unfold tL at h
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract]; simp; omega
    · intro k h1 _; rw [ByteArray.size_extract] at h1; omega
  unfold cq; rw [e i hi, e j hj]; exact Std.ReflCmp.compare_self

theorem cq_eq {offs data : ByteArray} {q : Nat} {i j : Fin n} (hi : tE offs i ≤ data.size) (hj : tE offs j ≤ data.size) :
    cq offs data q i j = cmpGo data data (tA offs i + 8 * q) (tE offs i) (tA offs j + 8 * q) (tE offs j) hi hj := (Utf8.cmpGo_eq ..).symm

theorem cq_short {offs data : ByteArray} {q : Nat} {i j : Fin n} (hi : tE offs i ≤ data.size) (hj : tE offs j ≤ data.size) (h1 : tL offs i ≤ 8 * q)
    (h2 : 8 * q < tL offs j) : cq offs data q i j = .lt := by
  unfold tL at h1 h2
  rw [cq_eq hi hj, cmpGo, dite_eq_right (by omega), ite_eq_left (by omega)]

theorem cq_not_lt {offs data : ByteArray} {q : Nat} {i j : Fin n} (hi : tE offs i ≤ data.size) (hj : tE offs j ≤ data.size) (h : tL offs j ≤ 8 * q) :
    cq offs data q i j ≠ .lt := by
  unfold tL at h
  rw [cq_eq hi hj, cmpGo]
  split
  · rw [dite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by omega)]; simp

/-- O pedaço `q` da linha `r`, como número. -/
def piece (offs data : ByteArray) (q : Nat) (r : Fin n) : Nat := beN (padAt data (tA offs r + 8 * q) (tE offs r)) 8

theorem up_of_lt {offs data : ByteArray} {q : Nat} {R : Prop} {i j : Fin n} (hi : tE offs i ≤ data.size) (hj : tE offs j ≤ data.size)
    (h : piece offs data q i < piece offs data q j) : up offs data q R i j := by
  left; rw [cq_eq hi hj]; exact cmpGo_of_lt _ 8 _ _ _ _ _ _ h

theorem up_of_eq {offs data : ByteArray} {q : Nat} {R : Prop} {i j : Fin n} (hi : Fits offs data i) (hj : Fits offs data j)
    (h : piece offs data q i = piece offs data q j) (hu : up offs data (q + 1) R i j) : up offs data q R i j := by
  have K := cmpGo_of_eq data 8 _ _ _ _ hi.2 hj.2 h
  unfold up at hu ⊢
  rw [cq_eq hi.2 hj.2] at hu ⊢
  rw [show tA offs i + 8 * (q + 1) = tA offs i + 8 * q + 8 by omega, show tA offs j + 8 * (q + 1) = tA offs j + 8 * q + 8 by omega] at hu
  have hu' := hu
  rcases hu with h1 | ⟨h1, h2⟩
  · exact .inl (K.1 h1)
  · by_cases hl : tL offs i = tL offs j
    · rcases h2 with h2 | ⟨_, r⟩
      · omega
      · unfold tL at hl
        -- mesmo comprimento: os restos também têm
        exact .inr ⟨K.2.2 h1 (by omega), .inr ⟨hl, r⟩⟩
    · have h2 : tL offs i < tL offs j := by omega
      by_cases hr : tE offs i - (tA offs i + 8 * q) < tE offs j - (tA offs j + 8 * q)
      · exact .inl (K.2.1 h1 hr)
      · unfold tL at h2 hl
        exact .inr ⟨K.2.2 h1 (by omega), .inl h2⟩

/-! ## Um pedaço -/

theorem textLen_nat {offs data : ByteArray} {r : Fin n} (h : Fits offs data r) {u : USize} (hu : u.toNat = r.val) (hU : r.val + 1 < USize.size) :
    (textLen offs u).toNat = tL offs r := by
  have h1 : (1 : USize).toNat = 1 := by simp
  have hs : (u + 1).toNat = r.val + 1 := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
  unfold textLen
  rw [UInt32.toNat_toUInt64, rd32_g, rd32_g, hs, hu, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h.1)]; rfl

/-- A chave de um pedaço. -/
def ckey (offs data : ByteArray) (off flip : UInt64) (r : Fin n) : UInt64 := chunk offs data (USize.ofNat r.val) off ^^^ flip

theorem fillChunk_spec {offs data idx : ByteArray} {off flip : UInt64} (hn : n ≤ 2 ^ 32) {M : List (Fin n)} (a mu : USize) (hmu : mu.toNat = M.length)
    (ha : a.toNat + M.length < USize.size) (hM : ∀ k (h : k < M.length), g32 idx (a.toNat + k) = UInt32.ofNat M[k].val) :
    ∀ (j : USize) (keys seg : ByteArray), j.toNat ≤ M.length → M.length * 8 ≤ keys.size → keys.size < USize.size → M.length * 4 ≤ seg.size → seg.size < USize.size →
      (∀ k (h : k < M.length), k < j.toNat → g64 keys k = ckey offs data off flip M[k]) → (∀ k (h : k < M.length), k < j.toNat → g32 seg k = UInt32.ofNat M[k].val) →
      let r := fillChunk offs data idx off flip a j mu keys seg
      r.1.size = keys.size ∧ r.2.size = seg.size ∧ (∀ k (h : k < M.length), g64 r.1 k = ckey offs data off flip M[k]) ∧ RowsAre r.2 M := by
  intro j keys seg
  have hb := big
  induction j, keys, seg using fillChunk.induct (offs := offs) (data := data) (idx := idx) (off := off) (flip := flip) (a := a) (m := mu) with
  | case1 j keys seg h r ih =>
    intro hj k1 k2 s1 s2 h1 h2
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hj' : j.toNat < M.length := by omega
    have hs1 := usize_toNat_succ j mu h
    rw [fillChunk, ite_eq_left h]
    have hr : r = UInt32.ofNat M[j.toNat].val := by
      show rd32 idx (a + j) = _
      rw [rd32_g, usize_toNat_add_lt _ _ (by omega)]; exact hM _ hj'
    have hru : r.toUSize = USize.ofNat M[j.toNat].val := by
      apply USize.toNat_inj.mp
      rw [hr, UInt32.toNat_toUSize, row_nat hn, toNat_ofNat_lt (by have := M[j.toNat].isLt; omega)]
    have := ih (by omega) (by rw [size_wr64]; exact k1) (by rw [size_wr64]; exact k2) (by rw [size_wr32]; exact s1) (by rw [size_wr32]; exact s2)
      (fun k hk hk2 => by
        rw [g64_wr k2 (by omega) (by omega)]
        split
        · rename_i e; subst e; rw [hru]; rfl
        · exact h1 k hk (by omega))
      (fun k hk hk2 => by
        rw [g32_wr s2 (by omega) (by omega)]
        split
        · rename_i e; subst e; exact hr
        · exact h2 k hk (by omega))
    simpa only [size_wr64, size_wr32] using this
  | case2 j keys seg h =>
    intro hj k1 k2 s1 s2 h1 h2
    have hlt : ¬ j.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [fillChunk, ite_eq_right h]
    exact ⟨rfl, rfl, fun k hk => h1 k hk (by omega), fun k hk => h2 k hk (by omega)⟩

/-- Ordena só as linhas do meio, `M`, pela chave do pedaço. -/
theorem sortChunk_spec {offs data idx : ByteArray} (off flip : UInt64) (T : Nat) (hn : n ≤ 2 ^ 32) {A M B : List (Fin n)} (hW : RowsAre idx (A ++ (M ++ B)))
    (hs : (A ++ (M ++ B)).length * 8 < USize.size) (h4 : (A ++ (M ++ B)).length * 4 ≤ idx.size) (his : idx.size < USize.size) {a b : USize}
    (ha : a.toNat = A.length) (hb : b.toNat = A.length + M.length) :
    (sortChunk offs data idx off flip a b T).size = idx.size ∧
      ∃ M', Stable (fun r => (ckey offs data off flip r).toNat) M M' ∧ RowsAre (sortChunk offs data idx off flip a b T) (A ++ (M' ++ B)) := by
  simp only [List.length_append] at hs h4
  have hm : (b - a).toNat = M.length := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega
  unfold sortChunk
  dsimp only
  generalize b - a = mu at hm ⊢
  split
  · rename_i h
    have h := USize.le_iff_toNat_le.mp h
    have h1 : (1 : USize).toNat = 1 := by simp
    refine ⟨rfl, M, Stable.const fun x hx y hy => ?_, hW⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have : i = j := by omega
    subst this; rfl
  · have hM : ∀ k (h : k < M.length), g32 idx (a.toNat + k) = UInt32.ofNat M[k].val := by
      intro k h
      have := hW (A.length + k) (by simp only [List.length_append]; omega)
      rw [ha, this, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have F := fillChunk_spec (offs := offs) (data := data) (idx := idx) (off := off) (flip := flip) hn (M := M) a mu hm (by omega) hM 0
      (zeros64 mu.toNat) (zeros32 mu.toNat) (by simp) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (fun k _ h => by simp at h)
      (fun k _ h => by simp at h)
    dsimp only at F
    generalize fillChunk offs data idx off flip a 0 mu (zeros64 mu.toNat) (zeros32 mu.toNat) = f at F ⊢
    obtain ⟨keys, sg⟩ := f
    obtain ⟨F1, F2, F3, F4⟩ := F
    dsimp only at F1 F2 F3 F4 ⊢
    rw [size_zeros64] at F1
    rw [size_zeros32] at F2
    obtain ⟨p1, M', p2, p3⟩ := sortRows_spec (keys := keys) (idx := sg) hn mu T (by omega) (by omega) (by omega) (by omega) hm.symm _ F3 F4
    have hl : M'.length = M.length := p2.perm.length_eq
    refine ⟨size_copySlice _ _ _ _ _ _ (by omega) (by omega), M', p2, fun k hk => ?_⟩
    simp only [List.length_append] at hk
    have g := g32_copySlice (src := sortPairs keys sg mu T) (dst := idx) (s := 0) (d := a.toNat) (len := mu.toNat) (j := k) (ex := true) (by omega) his (by omega)
      (by omega) (by omega)
    rw [Nat.zero_mul] at g
    rw [g]
    have w := hW k (by simp only [List.length_append]; omega)
    by_cases k1 : k < A.length
    · rw [ite_eq_right (by omega), w, List.getElem_append_left k1, List.getElem_append_left k1]
    · by_cases k2 : k < A.length + M.length
      · rw [ite_eq_left (by omega), List.getElem_append_right (by omega), List.getElem_append_left (by omega), p3 _ (by omega)]
        simp only [ha, Nat.zero_add]
      · rw [ite_eq_right (by omega), w, List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_append_right (by omega)]
        simp only [hl]

/-- A chave de `sortChunk` ordena pelo pedaço, na direção pedida. -/
theorem ckey_nat (offs data : ByteArray) (d : Bool) {q : Nat} (hq : q < 2 ^ 32) (r : Fin n) (hU : r.val + 1 < USize.size) :
    (ckey offs data (q * 8).toUInt64 (if d then 0xFFFFFFFFFFFFFFFF else 0) r).toNat =
      if d then 2 ^ 64 - 1 - piece offs data q r else piece offs data q r := by
  have ho : (q * 8).toUInt64.toNat = 8 * q := by
    show (UInt64.ofNat (q * 8)).toNat = _
    rw [UInt64.toNat_ofNat_of_lt' (show q * 8 < 2 ^ 64 by omega)]; omega
  have h1 : (1 : USize).toNat = 1 := by simp
  have hu : (USize.ofNat r.val).toNat = r.val := toNat_ofNat_lt (by omega)
  have hs : (USize.ofNat r.val + 1).toNat = r.val + 1 := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
  have C := chunk_nat offs data (USize.ofNat r.val) (q * 8).toUInt64 (by omega)
  rw [rd32_g, rd32_g, hs, hu, ho] at C
  unfold ckey
  cases d
  · simp only [Bool.false_eq_true, ite_false, UInt64.xor_zero]; exact C
  · simp only [ite_true]
    rw [show chunk offs data (USize.ofNat r.val) (q * 8).toUInt64 ^^^ 0xFFFFFFFFFFFFFFFF = ~~~ chunk offs data (USize.ofNat r.val) (q * 8).toUInt64 from by
      rw [show (0xFFFFFFFFFFFFFFFF : UInt64) = -1 from rfl, UInt64.xor_neg_one], UInt64.toNat_not, C]; rfl

/-! ## Todos os pedaços -/

/-- O comprimento da linha que está na posição `k`. -/
theorem len_at {offs data idx : ByteArray} (hn : n ≤ 2 ^ 32) (hnU : n < USize.size) {W : List (Fin n)} (hW : RowsAre idx W) (hF : ∀ r ∈ W, Fits offs data r)
    (hU : W.length < USize.size) {k : Nat} (hk : k < W.length) : (textLen offs (rd32 idx (USize.ofNat k)).toUSize).toNat = tL offs W[k] := by
  have e : (USize.ofNat k).toNat = k := toNat_ofNat_lt (by omega)
  refine textLen_nat (hF _ (List.getElem_mem hk)) ?_ (by have := W[k].isLt; omega)
  rw [hW.at hn (by rw [e]; exact hk)]; simp only [e]

theorem longFrom_spec {offs data idx : ByteArray} {off : UInt64} (hn : n ≤ 2 ^ 32) (hnU : n < USize.size) {W : List (Fin n)} (hW : RowsAre idx W)
    (hF : ∀ r ∈ W, Fits offs data r) (hU : W.length < USize.size) : ∀ p, p ≤ W.length →
      longFrom offs idx off p ≤ p ∧ (∀ k (h : k < W.length), longFrom offs idx off p ≤ k → k < p → off.toNat < tL offs W[k]) ∧
        ∀ k (h : k < W.length), k + 1 = longFrom offs idx off p → tL offs W[k] ≤ off.toNat := by
  intro p
  induction p with
  | zero => intro _; exact ⟨by simp [longFrom], fun k _ _ h => by omega, fun k _ h => by simp [longFrom] at h⟩
  | succ p ih =>
    intro hp
    have L := len_at (offs := offs) hn hnU hW hF hU (show p < W.length by omega)
    unfold longFrom
    split
    · rename_i h
      have h := UInt64.lt_iff_toNat_lt.mp h
      rw [L] at h
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      refine ⟨by omega, fun k hk h1 h2 => ?_, i3⟩
      by_cases e : k = p
      · subst e; exact h
      · exact i2 k hk h1 (by omega)
    · rename_i h
      have h := Nat.not_lt.mp fun k => h (UInt64.lt_iff_toNat_lt.mpr k)
      rw [L] at h
      refine ⟨Nat.le_refl _, fun k _ _ _ => by omega, fun k hk e => ?_⟩
      have : k = p := by omega
      subst this; omega

theorem longTo_spec {offs data idx : ByteArray} {off : UInt64} (hn : n ≤ 2 ^ 32) (hnU : n < USize.size) {W : List (Fin n)} (hW : RowsAre idx W)
    (hF : ∀ r ∈ W, Fits offs data r) (hU : W.length < USize.size) (p : Nat) (hp : p ≤ W.length) :
      p ≤ longTo offs idx off W.length p ∧ longTo offs idx off W.length p ≤ W.length ∧
      (∀ k (h : k < W.length), p ≤ k → k < longTo offs idx off W.length p → off.toNat < tL offs W[k]) ∧
        ∀ (h : longTo offs idx off W.length p < W.length), tL offs W[longTo offs idx off W.length p] ≤ off.toNat := by
  fun_induction longTo offs idx off W.length p with
  | case1 b h1 h2 ih =>
    have L := len_at (offs := offs) hn hnU hW hF hU h1
    have h2 := UInt64.lt_iff_toNat_lt.mp h2
    rw [L] at h2
    obtain ⟨i0, i1, i2, i3⟩ := ih (by omega)
    refine ⟨by omega, i1, fun k hk k1 k2 => ?_, i3⟩
    by_cases e : k = b
    · subst e; exact h2
    · exact i2 k hk (by omega) k2
  | case2 b h1 h2 =>
    have L := len_at (offs := offs) hn hnU hW hF hU h1
    have h2 := Nat.not_lt.mp fun k => h2 (UInt64.lt_iff_toNat_lt.mpr k)
    rw [L] at h2
    exact ⟨Nat.le_refl _, by omega, fun k _ _ _ => by omega, fun _ => by omega⟩
  | case3 b h1 => exact ⟨Nat.le_refl _, hp, fun k _ _ _ => by omega, fun h => absurd h h1⟩

/-- **Um pedaço a mais.** As linhas que chegam ao pedaço `q` são as do meio. -/
theorem ordAt_step {offs data : ByteArray} {d : Bool} {q : Nat} {R : Fin n → Fin n → Prop} {A M M' B : List (Fin n)} {key : Fin n → Nat}
    (hF : ∀ r ∈ A ++ (M ++ B), Fits offs data r) (hO : (A ++ (M ++ B)).Pairwise (ordAt offs data d (q + 1) R)) (hM : ∀ r ∈ M, 8 * q < tL offs r)
    (hA : ∀ r ∈ A, tL offs r ≤ 8 * q) (hB : ∀ r ∈ B, tL offs r ≤ 8 * q) (dA : d = true → A = []) (dB : d = false → B = [])
    (hk : ∀ r ∈ M, key r = if d then 2 ^ 64 - 1 - piece offs data q r else piece offs data q r) (S : Stable key M M') :
    (A ++ (M' ++ B)).Pairwise (ordAt offs data d q R) := by
  have fA : ∀ r ∈ A, Fits offs data r := fun r h => hF r (List.mem_append_left _ h)
  have fM : ∀ r ∈ M, Fits offs data r := fun r h => hF r (List.mem_append_right _ (List.mem_append_left _ h))
  have fB : ∀ r ∈ B, Fits offs data r := fun r h => hF r (List.mem_append_right _ (List.mem_append_right _ h))
  rw [List.pairwise_append, List.pairwise_append] at hO
  obtain ⟨oA, ⟨oM, oB, _⟩, _⟩ := hO
  have short : ∀ (L : List (Fin n)), (∀ r ∈ L, tL offs r ≤ 8 * q) → L.Pairwise (ordAt offs data d (q + 1) R) → L.Pairwise (ordAt offs data d q R) := by
    intro L hL h
    refine List.Pairwise.imp_of_mem ?_ h
    intro x y hx hy hxy
    have hx := hL x hx
    have hy := hL y hy
    have a1 : cq offs data (q + 1) x y = .eq := cq_nil (by omega) (by omega)
    have a2 : cq offs data (q + 1) y x = .eq := cq_nil (by omega) (by omega)
    have b1 : cq offs data q x y = .eq := cq_nil hx hy
    have b2 : cq offs data q y x = .eq := cq_nil hy hx
    unfold ordAt up at hxy ⊢
    rw [a1, a2] at hxy; rw [b1, b2]; exact hxy
  have mM : ∀ r, r ∈ M' → r ∈ M := fun r => S.perm.mem_iff.mp
  have oM' : M'.Pairwise (ordAt offs data d q R) := by
    refine List.Pairwise.imp_of_mem ?_ (S.ord _ oM)
    intro x y hx hy hxy
    have hx := mM x hx
    have hy := mM y hy
    have px : piece offs data q x < 2 ^ 64 := beN_lt 8 _
    have py : piece offs data q y < 2 ^ 64 := beN_lt 8 _
    rw [hk x hx, hk y hy] at hxy
    cases d
    · simp only [Bool.false_eq_true, ite_false, ordAt] at hxy ⊢
      rcases hxy with h | ⟨h, h'⟩
      · exact up_of_lt (fM x hx).2 (fM y hy).2 h
      · exact up_of_eq (fM x hx) (fM y hy) h h'
    · simp only [ite_true, ordAt] at hxy ⊢
      rcases hxy with h | ⟨h, h'⟩
      · exact up_of_lt (fM y hy).2 (fM x hx).2 (by omega)
      · exact up_of_eq (fM y hy) (fM x hx) (by omega) h'
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨short A hA oA, ⟨oM', short B hB oB, ?_⟩, ?_⟩
  · intro x hx y hy
    cases d
    · rw [dB rfl] at hy; cases hy
    · have hx := mM x hx
      simp only [ordAt, ite_true]
      exact .inl (cq_short (fB y hy).2 (fM x hx).2 (hB y hy) (hM x hx))
  · intro x hx y hy
    cases d
    · rw [dB rfl, List.append_nil] at hy
      have hy := mM y hy
      simp only [ordAt, Bool.false_eq_true, ite_false]
      exact .inl (cq_short (fA x hx).2 (fM y hy).2 (hA x hx) (hM y hy))
    · rw [dA rfl] at hx; cases hx

theorem chunks_spec {offs data : ByteArray} {d : Bool} {nv : Nat} (T : Nat) (hn : n ≤ 2 ^ 32) (hnU : n < USize.size) (hnv : nv * 8 < USize.size) :
    ∀ (q p : Nat) (idx : ByteArray) (W : List (Fin n)), q ≤ 2 ^ 32 → W.length = nv → RowsAre idx W → nv * 4 ≤ idx.size → idx.size < USize.size →
      (∀ r ∈ W, Fits offs data r) → p ≤ nv →
      (∀ k (h : k < W.length), if d then (k < p → 8 * q < tL offs W[k]) ∧ (p ≤ k → tL offs W[k] ≤ 8 * q)
        else (p ≤ k → 8 * q < tL offs W[k]) ∧ (k < p → tL offs W[k] ≤ 8 * q)) →
      W.Pairwise (ordAt offs data d q fun _ _ => True) →
      (chunks offs data d nv T q p idx).size = idx.size ∧ ∃ W', W'.Perm W ∧ RowsAre (chunks offs data d nv T q p idx) W' ∧
        ∀ R, W.Pairwise (ordAt offs data d q R) → W'.Pairwise (ordAt offs data d 0 R) := by
  intro q
  induction q with
  | zero => intro p idx W _ _ hW _ _ _ _ _ _; exact ⟨rfl, W, .refl _, hW, fun _ h => h⟩
  | succ q ih =>
    intro p idx W hq hl hW h4 his hF hp hL hO
    have hb := big
    have ho : (q * 8).toUInt64.toNat = 8 * q := by
      show (UInt64.ofNat (q * 8)).toNat = _
      rw [UInt64.toNat_ofNat_of_lt' (show q * 8 < 2 ^ 64 by omega)]; omega
    have ord := List.pairwise_iff_getElem.mp hO
    -- o passo, com o meio `M` achado
    have go : ∀ (A M B : List (Fin n)) (a b : USize) (p' : Nat), W = A ++ (M ++ B) → a.toNat = A.length → b.toNat = A.length + M.length → p' ≤ nv →
        (∀ r ∈ M, 8 * q < tL offs r) → (∀ r ∈ A, tL offs r ≤ 8 * q) → (∀ r ∈ B, tL offs r ≤ 8 * q) → (d = true → A = [] ∧ p' = M.length) →
        (d = false → B = [] ∧ p' = A.length) →
        let r := sortChunk offs data idx (q * 8).toUInt64 (if d then 0xFFFFFFFFFFFFFFFF else 0) a b T
        (chunks offs data d nv T q p' r).size = idx.size ∧ ∃ W', W'.Perm W ∧ RowsAre (chunks offs data d nv T q p' r) W' ∧
          ∀ R, W.Pairwise (ordAt offs data d (q + 1) R) → W'.Pairwise (ordAt offs data d 0 R) := by
      intro A M B a b p' e ha hbb hp' hM hA hB dA dB
      subst e
      obtain ⟨s1, M', s2, s3⟩ := sortChunk_spec (offs := offs) (data := data) (q * 8).toUInt64 (if d then 0xFFFFFFFFFFFFFFFF else 0) T hn hW (by rw [hl]; exact hnv)
        (by rw [hl]; exact h4) his ha hbb
      have ml : M'.length = M.length := s2.perm.length_eq
      have pm : (A ++ (M' ++ B)).Perm (A ++ (M ++ B)) := (s2.perm.append_right B).append_left A
      have st := fun R h => ordAt_step (R := R) hF h hM hA hB (fun h => (dA h).1) (fun h => (dB h).1)
        (fun r _ => ckey_nat offs data d (by omega) r (by have := r.isLt; omega)) s2
      dsimp only
      obtain ⟨t1, W', t2, t3, t4⟩ := ih p' _ (A ++ (M' ++ B)) (by omega) (by rw [pm.length_eq, hl]) s3 (by rw [s1]; exact h4) (by rw [s1]; exact his)
        (fun r h => hF r (pm.mem_iff.mp h)) hp' (fun k hk => by
          have mM : ∀ r ∈ M', 8 * q < tL offs r := fun r h => hM r (s2.perm.mem_iff.mp h)
          have hk2 := hk
          simp only [List.length_append] at hk2
          cases d
          · obtain ⟨b1, b2⟩ := dB rfl
            subst b1
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [List.getElem_append_right (by omega)]
              exact mM _ (by simp)
            · rw [List.getElem_append_left (by omega)]; exact hA _ (List.getElem_mem _)
          · obtain ⟨a1, a2⟩ := dA rfl
            subst a1
            simp only [ite_true, List.nil_append]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [List.getElem_append_left (by omega)]; exact mM _ (List.getElem_mem _)
            · rw [List.getElem_append_right (by omega)]; exact hB _ (List.getElem_mem _)) (st _ hO)
      exact ⟨t1.trans s1, W', t2.trans pm, t3, fun R h => t4 R (st R h)⟩
    have mem_take : ∀ k r, r ∈ W.take k → ∃ i, ∃ h : i < W.length, i < k ∧ W[i] = r := by
      intro k r h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      rw [List.length_take] at hi
      exact ⟨i, by omega, by omega, by rw [List.getElem_take]⟩
    have mem_drop : ∀ k r, r ∈ W.drop k → ∃ i, ∃ h : i < W.length, k ≤ i ∧ W[i] = r := by
      intro k r h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      rw [List.length_drop] at hi
      exact ⟨k + i, by omega, by omega, by rw [List.getElem_drop]⟩
    unfold chunks
    cases d
    · simp only [Bool.false_eq_true, ite_false] at hL ord go ⊢
      obtain ⟨l1, l2, l3⟩ := longFrom_spec (offs := offs) (off := (q * 8).toUInt64) hn hnU hW hF (by omega) p (by omega)
      generalize longFrom offs idx (q * 8).toUInt64 p = p' at l1 l2 l3 ⊢
      rw [ho] at l2 l3
      have hlo : ∀ k (h : k < W.length), k < p' → tL offs W[k] ≤ 8 * q := by
        intro k h hk
        have e := l3 (p' - 1) (by omega) (by omega)
        by_cases k1 : k = p' - 1
        · subst k1; exact e
        · have := ord k (p' - 1) h (by omega) (by omega)
          simp only [ordAt, Bool.false_eq_true, ite_false] at this
          rcases this with h1 | ⟨_, h1⟩
          · exact absurd h1 (cq_not_lt (hF _ (List.getElem_mem _)).2 (hF _ (List.getElem_mem _)).2 (by omega))
          · omega
      have hhi : ∀ k (h : k < W.length), p' ≤ k → 8 * q < tL offs W[k] := by
        intro k h hk
        by_cases k1 : k < p
        · exact l2 k h hk k1
        · have := (hL k h).1 (by omega); omega
      have := go (W.take p') (W.drop p') [] (USize.ofNat p') (USize.ofNat nv) p' (by simp) (by rw [toNat_ofNat_lt (by omega), List.length_take]; omega)
        (by rw [toNat_ofNat_lt (by omega), List.length_take, List.length_drop]; omega) (by omega)
        (fun r h => by obtain ⟨i, hi, h1, rfl⟩ := mem_drop _ _ h; exact hhi i hi h1) (fun r h => by obtain ⟨i, hi, h1, rfl⟩ := mem_take _ _ h; exact hlo i hi h1)
        (fun r h => by cases h) (fun h => by cases h) (fun _ => ⟨rfl, by rw [List.length_take]; omega⟩)
      exact this
    · simp only [ite_true] at hL ord go ⊢
      rw [show longTo offs idx (q * 8).toUInt64 nv p = longTo offs idx (q * 8).toUInt64 W.length p by rw [hl]]
      obtain ⟨l0, l1, l2, l3⟩ := longTo_spec (offs := offs) (off := (q * 8).toUInt64) hn hnU hW hF (by omega) p (by omega)
      generalize longTo offs idx (q * 8).toUInt64 W.length p = p' at l0 l1 l2 l3 ⊢
      rw [ho] at l2 l3
      have hlo : ∀ k (h : k < W.length), p' ≤ k → tL offs W[k] ≤ 8 * q := by
        intro k h hk
        have e := l3 (by omega)
        by_cases k1 : k = p'
        · subst k1; exact e
        · have := ord p' k (by omega) h (by omega)
          simp only [ordAt, ite_true] at this
          rcases this with h1 | ⟨_, h1⟩
          · exact absurd h1 (cq_not_lt (hF _ (List.getElem_mem _)).2 (hF _ (List.getElem_mem _)).2 (by omega))
          · omega
      have hhi : ∀ k (h : k < W.length), k < p' → 8 * q < tL offs W[k] := by
        intro k h hk
        by_cases k1 : p ≤ k
        · exact l2 k h k1 hk
        · have := (hL k h).1 (by omega); omega
      have := go [] (W.take p') (W.drop p') 0 (USize.ofNat p') p' (by simp) (by simp) (by rw [toNat_ofNat_lt (by omega), List.length_take]; simp; omega) (by omega)
        (fun r h => by obtain ⟨i, hi, h1, rfl⟩ := mem_take _ _ h; exact hhi i hi h1) (fun r h => by cases h)
        (fun r h => by obtain ⟨i, hi, h1, rfl⟩ := mem_drop _ _ h; exact hlo i hi h1) (fun _ => ⟨rfl, by rw [List.length_take]; omega⟩) (fun h => by cases h)
      exact this

/-- **`textOrder` põe em ordem de texto as linhas que vêm em ordem de comprimento.** -/
theorem textOrder_spec {offs data idx : ByteArray} (d : Bool) {nv : Nat} (T : Nat) (hn : n ≤ 2 ^ 32) (hnU : n < USize.size) (hnv : nv * 8 < USize.size)
    {W : List (Fin n)} (hl : W.length = nv) (hW : RowsAre idx W) (h4 : nv * 4 ≤ idx.size) (his : idx.size < USize.size) (hF : ∀ r ∈ W, Fits offs data r)
    (hO : W.Pairwise fun i j => if d then tL offs j ≤ tL offs i else tL offs i ≤ tL offs j) :
    (textOrder offs data d nv idx T).size = idx.size ∧ ∃ W', W'.Perm W ∧ RowsAre (textOrder offs data d nv idx T) W' ∧
      ∀ R : Fin n → Fin n → Prop, (W.Pairwise fun i j => (if d then tL offs j < tL offs i else tL offs i < tL offs j) ∨ tL offs i = tL offs j ∧ R i j) →
        W'.Pairwise fun i j => (if d then cq offs data 0 j i else cq offs data 0 i j) = .lt ∨ cq offs data 0 i j = .eq ∧ R i j := by
  have hb := big
  unfold textOrder
  split
  · rename_i h0
    subst h0
    rw [List.length_eq_zero_iff.mp hl]
    exact ⟨rfl, [], .refl _, fun k h => by simp at h, fun _ _ => .nil⟩
  · rename_i h0
    have hk : (if d then 0 else nv - 1) < W.length := by split <;> omega
    have hlen := len_at (offs := offs) hn hnU hW hF (by omega) hk
    dsimp only
    rw [hlen]
    have hmax : ∀ k (h : k < W.length), tL offs W[k] ≤ tL offs (W[if d then 0 else nv - 1]'hk) := by
      intro k h
      have ord := List.pairwise_iff_getElem.mp hO
      cases d
      · simp only [Bool.false_eq_true, ite_false] at ord ⊢
        by_cases e : k = nv - 1
        · subst e; exact Nat.le_refl _
        · exact ord k (nv - 1) h (by omega) (by omega)
      · simp only [ite_true] at ord ⊢
        by_cases e : k = 0
        · subst e; exact Nat.le_refl _
        · exact ord 0 k (by omega) h (by omega)
    have hbig : tL offs (W[if d then 0 else nv - 1]'hk) < 2 ^ 32 := by
      unfold tL tE; have := (g32 offs ((W[if d then 0 else nv - 1]'hk).val + 1)).toNat_lt; omega
    generalize tL offs (W[if d then 0 else nv - 1]'hk) = longest at hmax hbig ⊢
    have hall : ∀ r ∈ W, tL offs r ≤ 8 * ((longest + 7) / 8) := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have := hmax k hk; omega
    have start : ∀ R : Fin n → Fin n → Prop, (W.Pairwise fun i j => (if d then tL offs j < tL offs i else tL offs i < tL offs j) ∨ tL offs i = tL offs j ∧ R i j) →
        W.Pairwise (ordAt offs data d ((longest + 7) / 8) R) := by
      intro R h
      refine List.Pairwise.imp_of_mem ?_ h
      intro x y hx hy hxy
      unfold ordAt up
      rw [cq_nil (hall x hx) (hall y hy), cq_nil (hall y hy) (hall x hx)]
      cases d
      · simp only [Bool.false_eq_true, ite_false] at hxy ⊢; exact .inr ⟨trivial, hxy⟩
      · simp only [ite_true] at hxy ⊢
        exact .inr ⟨trivial, hxy.imp id fun h => ⟨h.1.symm, h.2⟩⟩
    obtain ⟨c1, W', c2, c3, c4⟩ := chunks_spec (offs := offs) (data := data) (d := d) (nv := nv) T hn hnU hnv ((longest + 7) / 8) (if d then 0 else nv) idx W (by omega) hl hW h4
      his hF (by split <;> omega) (fun k hk => by
        have := hall _ (List.getElem_mem hk)
        cases d
        · simp only [Bool.false_eq_true, ite_false]; exact ⟨fun h => by omega, fun _ => this⟩
        · simp only [ite_true]; exact ⟨fun h => by omega, fun _ => this⟩)
      (start _ (hO.imp fun {x y} h => by
        cases d
        · simp only [Bool.false_eq_true, ite_false, and_true] at h ⊢; omega
        · simp only [ite_true, and_true] at h ⊢; omega))
    refine ⟨c1, W', c2, c3, fun R h => ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (c4 R (start R h))
    intro x y hx hy hxy
    have hx := hF x (c2.mem_iff.mp hx)
    have hy := hF y (c2.mem_iff.mp hy)
    have same : ∀ x y : Fin n, Fits offs data x → Fits offs data y → cq offs data 0 x y = .eq → tL offs x = tL offs y ∧ cq offs data 0 y x = .eq := by
      intro x y hx hy h
      unfold cq at h
      have e := Std.LawfulEqCmp.eq_of_compare h
      have s := congrArg ByteArray.size e
      rw [ByteArray.size_extract, ByteArray.size_extract] at s
      have := hx.1; have := hx.2; have := hy.1; have := hy.2
      refine ⟨by unfold tL; omega, ?_⟩
      unfold cq; rw [e]; exact Std.compare_self
    unfold ordAt up at hxy
    cases d
    · simp only [Bool.false_eq_true, ite_false] at hxy ⊢
      rcases hxy with h | ⟨h, h2⟩
      · exact .inl h
      · have := same x y hx hy h
        exact .inr ⟨h, (h2.resolve_left (by omega)).2⟩
    · simp only [ite_true] at hxy ⊢
      rcases hxy with h | ⟨h, h2⟩
      · exact .inl h
      · have := same y x hy hx h
        exact .inr ⟨this.2, (h2.resolve_left (by omega)).2⟩

end Tabulean.Radix
