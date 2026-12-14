import Tabulean.Proof.ParquetHybridWrite

/-! # O dicionário de uma coluna de largura fixa

`dictFixed_spec`: se `E.dictFixed` monta um dicionário, cada linha válida ganhou um índice, e o valor do dicionário nesse
índice é o da linha, byte a byte. A tabela de hash nunca enche (ela tem mais que o dobro do limite de valores), então a
busca sempre para numa posição vazia ou na do próprio valor. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Palavras de 32 bits numa tabela -/

theorem rd32_congr {a b : ByteArray} {i j : Nat} (h : ∀ k < 4, gb a (i + k) = gb b (j + k)) : rd32 a i = rd32 b j := by
  rw [rd32_bytes, rd32_bytes]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

theorem rd32_wr32 (a : ByteArray) (i j : Nat) (v : UInt32) (h : 4 * i + 4 ≤ a.size) (hs : a.size < USize.size) :
    rd32 (wr32 a (4 * i) v) (4 * j) = if i = j then v else rd32 a (4 * j) := by
  split
  · rename_i e; subst e
    apply UInt32.toNat_inj.1
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases c : t < 32
    · rw [rd32_testBit _ _ _ c, bitAt_wr32 _ _ _ _ h hs c]
    · have h32 : ∀ x : UInt32, x.toNat.testBit t = false := fun x =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h32, h32]
  · rename_i e
    exact rd32_congr fun k hk => by rw [gb_wr32 _ _ _ _ h hs, ite_eq_right (by omega)]

theorem wrIdx (a : ByteArray) {i : Nat} (v : UInt32) (h : 4 * i + 4 ≤ a.size) (hs : a.size < USize.size) :
    wru32 a (i.toUSize <<< 2) v = wr32 a (4 * i) v := by
  have t := toUSize_toNat (n := i) (by omega)
  have := shl_toNat i.toUSize 2 4 (by omega) rfl (by rw [t]; omega)
  have e : (i.toUSize <<< (2 : USize)).toNat = 4 * i := by rw [Nat.mul_comm, ← t]; rw [t] at this ⊢; exact this
  rw [wru32_eq _ _ hs (by rw [e]; exact h), e]

/-! ## Uma tabela que não enche -/

theorem cnt_set {p q : Nat → Bool} {z : Nat} (hz : p z = false) (hq : q z = true) (h : ∀ i, i ≠ z → q i = p i) :
    ∀ n, cnt q 0 n = cnt p 0 n + if z < n then 1 else 0 := by
  intro n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have e1 := cnt_succ p (Nat.zero_le n)
    have e2 := cnt_succ q (Nat.zero_le n)
    simp only [Nat.sub_zero] at e1 e2
    rw [e1, e2, ih]
    by_cases c : n = z
    · subst c; rw [hz, hq]; simp
    · rw [h n c]; by_cases d : z < n
      · rw [ite_eq_left d, ite_eq_left (show z < n + 1 by omega)]; omega
      · rw [ite_eq_right d, ite_eq_right (show ¬ z < n + 1 by omega)]; omega

/-- Com menos ocupados que posições, há uma vazia. -/
theorem exists_free {p : Nat → Bool} {n : Nat} (h : cnt p 0 n < n) : ∃ z < n, p z = false := by
  apply Classical.byContradiction
  intro hc
  have : cnt p 0 n = n := cnt_all.2 fun i hi => by
    cases c : p (0 + i) with
    | true => rfl
    | false => exact absurd ⟨0 + i, by omega, c⟩ hc
  omega

/-! ## Chaves -/

/-- A posição `h` da tabela está ocupada? -/
def busy (tab : ByteArray) (h : Nat) : Bool := rd32 tab (4 * h) != 0

theorem key_bytes {w : Nat} (hw : w = 4 ∨ w = 8) {a b : ByteArray} {i j : Nat} (hi : i * w < USize.size) (hj : j * w < USize.size)
    (h : E.keyAt w.toUSize a i.toUSize = E.keyAt w.toUSize b j.toUSize) : ∀ k < w, gb a (i * w + k) = gb b (j * w + k) := by
  intro k hk
  rw [← dictVal_byt hw a i k hk hi, ← dictVal_byt hw b j k hk hj]
  exact congrArg (byt · k) h

theorem probe_spec {tab vals : ByteArray} {w : USize} {k : UInt64} {bits : Nat} (hb : 4 * 2 ^ bits < USize.size) {z : Nat} (hz : z < 2 ^ bits)
    (hfree : busy tab z = false) : ∀ (f h : Nat), h < 2 ^ bits → (z + 2 ^ bits - h) % 2 ^ bits < f →
    ∃ h' < 2 ^ bits, E.probe tab vals w k (2 ^ bits - 1).toUSize h.toUSize f = h'.toUSize ∧
      (busy tab h' = true → E.keyAt w vals (rd32 tab (4 * h') - 1).toUSize = k) := by
  intro f
  induction f with
  | zero => intro h _ hd; omega
  | succ f ih =>
    intro h hh hd
    unfold E.probe
    rw [rdIdx _ (by omega)]
    dsimp only
    split
    · rename_i c
      refine ⟨h, hh, rfl, fun hb => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at c
      rcases c with c | c
      · unfold busy at hb; rw [c] at hb; exact absurd hb (by decide)
      · exact c
    · rename_i c
      have hne : h ≠ z := by
        rintro rfl
        unfold busy at hfree
        apply c; simp only [bne_eq_false_iff_eq] at hfree; rw [hfree]; rfl
      have e1 : (h.toUSize + 1) &&& (2 ^ bits - 1).toUSize = ((h + 1) % 2 ^ bits).toUSize := by
        rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
        apply USize.toNat_inj.1
        have := Nat.mod_lt (h + 1) (Nat.two_pow_pos bits)
        rw [USize.toNat_and, toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod]
      rw [e1]
      refine ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
      generalize 2 ^ bits = N at *
      by_cases c1 : h + 1 = N
      · rw [c1, Nat.mod_self]
        by_cases c2 : z ≤ h
        · rw [show z + N - 0 = z + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
          rw [show z + N - h = z + 1 by omega, Nat.mod_eq_of_lt (by omega)] at hd; omega
        · omega
      · rw [Nat.mod_eq_of_lt (a := h + 1) (by omega)]
        by_cases c2 : z < h
        · rw [Nat.mod_eq_of_lt (by omega)] at hd ⊢; omega
        · rw [show z + N - h = (z - h) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd
          rw [show z + N - (h + 1) = (z - (h + 1)) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem hash_lt (k : UInt64) {bits : Nat} (h0 : 0 < bits) (h : bits < 32) : ∃ x < 2 ^ bits, E.hashU k bits.toUInt64 = x.toUSize := by
  refine ⟨((k * 0x9E3779B97F4A7C15) >>> (64 - bits.toUInt64)).toNat, ?_, ?_⟩
  · have e : (64 - bits.toUInt64).toNat = 64 - bits := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    rw [UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (a := 64 - bits) (by omega), Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add, show 64 - bits + bits = 64 by omega]; exact UInt64.toNat_lt _
  · unfold E.hashU
    apply USize.toNat_inj.1
    simp

/-! ## O laço -/

/-- Estado do laço depois das linhas `[a, r)`: `nd` valores distintos e `o` índices. -/
structure DictInv (p : Nat → Bool) (w : Nat) (src : ByteArray) (N limit tot a r : Nat) (tab vals idx : ByteArray) (nd : Nat) : Prop where
  tsize : tab.size = 4 * N
  vsize : vals.size = w * limit
  isize : idx.size = 4 * tot
  ndle : nd ≤ limit
  load : cnt (busy tab) 0 N = nd
  ents : ∀ h < N, (rd32 tab (4 * h)).toNat ≤ nd
  lt : ∀ k < cnt p a (r - a), (rd32 idx (4 * k)).toNat < nd
  rows : ∀ i, a ≤ i → i < r → p i = true → ∀ k < w, gb vals ((rd32 idx (4 * cnt p a (i - a))).toNat * w + k) = gb src (i * w + k)

/-- O que se pede de um dicionário: índices dentro do limite, e o valor de cada linha válida no seu índice. -/
structure DictOK (p : Nat → Bool) (w : Nat) (src : ByteArray) (limit a b : Nat) (d : E.DictOut) : Prop where
  n : d.n ≤ limit
  vsize : d.vals.size = d.n * w
  isize : d.idx.size = 4 * cnt p a (b - a)
  idx : ∀ k < cnt p a (b - a), (rd32 d.idx (4 * k)).toNat < d.n
  rows : ∀ i, a ≤ i → i < b → p i = true →
    ∀ k < w, gb d.vals ((rd32 d.idx (4 * cnt p a (i - a))).toNat * w + k) = gb src (i * w + k)

def okU (valid : Option ByteArray) (r : USize) : Bool := match valid with | none => true | some bm => E.bitU bm r

theorem ok_eq {valid : Option ByteArray} (hv : ∀ bm ∈ valid, bm.size < USize.size) {r : Nat} (hr : r < USize.size) :
    okU valid r.toUSize = vbit valid r := by
  cases valid with
  | none => rfl
  | some bm => dsimp only [vbit, okU]; rw [bitU_eq _ (hv bm rfl), toUSize_toNat hr]

theorem dictGo_spec {valid : Option ByteArray} {src : ByteArray} {w a b limit bits : Nat} (hw : w = 4 ∨ w = 8)
    (hv : ∀ bm ∈ valid, bm.size < USize.size) (hb : b * 8 + 64 < USize.size) (h0 : 0 < bits) (h31 : bits < 30) (hlim : limit < 2 ^ bits) :
    ∀ (f r nd : Nat) (tab vals idx : ByteArray), a ≤ r → r ≤ b → b - r < f →
      DictInv (vbit valid) w src (2 ^ bits) limit (cnt (vbit valid) a (b - a)) a r tab vals idx nd →
      ∀ d, E.dictGo w.toUSize src valid bits.toUInt64 (2 ^ bits - 1).toUSize limit.toUSize tab vals idx nd.toUSize
        (cnt (vbit valid) a (r - a)).toUSize r.toUSize b.toUSize f = some d → DictOK (vbit valid) w src limit a b d := by
  have hU := usize_big
  have hN : 2 ^ bits ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlw : w * limit ≤ 8 * limit := Nat.mul_le_mul_right _ (by omega)
  intro f
  induction f with
  | zero => intro r nd tab vals idx _ _ h; omega
  | succ f ih =>
    intro r nd tab vals idx har hrb hf I d hd
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := I
    have hcr := cnt_le (vbit valid) a (r - a)
    have hcb := cnt_le (vbit valid) a (b - a)
    have hrw : r * w ≤ r * 8 := Nat.mul_le_mul_left _ (by omega)
    unfold E.dictGo at hd
    by_cases c1 : b ≤ r
    · obtain rfl : r = b := by omega
      rw [ite_eq_left (by exact (ofN_le (by omega) (by omega)).2 (Nat.le_refl _))] at hd
      have hnw : nd * w ≤ w * limit := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ i4
      have e1 : (nd.toUSize * w.toUSize).toNat = nd * w := by
        rw [usize_toNat_mul_lt _ _ (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega), toUSize_toNat (by omega)]
      rw [e1, toUSize_toNat (by omega)] at hd
      obtain rfl := Option.some.inj hd
      refine ⟨i4, by simp; omega, i3, i7, fun i h1 h2 h3 k hk => ?_⟩
      have := i7 (cnt (vbit valid) a (i - a)) (by
        have := cnt_mono (vbit valid) a (show i + 1 - a ≤ r - a by omega)
        rw [cnt_succ _ h1, h3, ite_eq_left rfl] at this; omega)
      have hx : (rd32 idx (4 * cnt (vbit valid) a (i - a))).toNat * w + w ≤ nd * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this
      dsimp only
      rw [gb_extract (by omega)]; exact i8 i h1 h2 h3 k hk
    · rw [ite_eq_right (by exact fun h => c1 ((ofN_le (by omega) (by omega)).1 h))] at hd
      have hok := ok_eq hv (r := r) (by omega)
      have hcs := cnt_succ (vbit valid) har
      have e1 : (1 : USize) = (1 : Nat).toUSize := rfl
      dsimp only at hd
      change (if (!(okU valid r.toUSize)) = true then _ else _) = some d at hd
      rw [hok, e1, ofN_add (by omega)] at hd
      cases hvr : vbit valid r with
      | false =>
        rw [hvr] at hd hcs
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hd hcs
        rw [← hcs] at hd
        refine ih (r + 1) nd tab vals idx (by omega) (by omega) (by omega) ⟨i1, i2, i3, i4, i5, i6, by rw [hcs]; exact i7, ?_⟩ d hd
        intro i h1 h2 h3
        by_cases c : i < r
        · exact i8 i h1 c h3
        · rw [show i = r by omega, hvr] at h3; exact absurd h3 (by decide)
      | true =>
        rw [hvr] at hd hcs
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd hcs
        have hct : cnt (vbit valid) a (r - a) < cnt (vbit valid) a (b - a) := by
          have := cnt_mono (vbit valid) a (show r + 1 - a ≤ b - a by omega); omega
        obtain ⟨x, x1, x2⟩ := hash_lt (E.keyAt w.toUSize src r.toUSize) h0 (by omega)
        obtain ⟨z, z1, z2⟩ := exists_free (p := busy tab) (n := 2 ^ bits) (by omega)
        obtain ⟨h, h1, h2, h3⟩ := probe_spec (vals := vals) (w := w.toUSize) (k := E.keyAt w.toUSize src r.toUSize) (by omega) z1 z2
          (2 ^ bits - 1 + 1) x x1 (by have := Nat.mod_lt (z + 2 ^ bits - x) (Nat.two_pow_pos bits); omega)
        rw [x2, toUSize_toNat (by omega), h2, rdIdx _ (by omega), ofN_add (by omega), ← hcs] at hd
        generalize hk : E.keyAt w.toUSize src r.toUSize = key at *
        generalize hcn : cnt (vbit valid) a (r - a) = c at *
        have hent := i6 h h1
        -- gravar o índice `v` da linha `r`
        have put : ∀ v : UInt32, ∀ j, rd32 (wru32 idx (c.toUSize <<< 2) v) (4 * j) = if c = j then v else rd32 idx (4 * j) := by
          intro v j; rw [wrIdx _ _ (by omega) (by omega), rd32_wr32 _ _ _ _ (by omega) (by omega)]
        have step : ∀ (vals' : ByteArray) (nd' : Nat) (v : UInt32), nd ≤ nd' → v.toNat < nd' →
            (∀ x < nd * w, gb vals' x = gb vals x) → (∀ k < w, gb vals' (v.toNat * w + k) = gb src (r * w + k)) →
            (∀ k < cnt (vbit valid) a (r + 1 - a), (rd32 (wru32 idx (c.toUSize <<< 2) v) (4 * k)).toNat < nd') ∧
            ∀ i, a ≤ i → i < r + 1 → vbit valid i = true →
              ∀ k < w, gb vals' ((rd32 (wru32 idx (c.toUSize <<< 2) v) (4 * cnt (vbit valid) a (i - a))).toNat * w + k) = gb src (i * w + k) := by
          intro vals' nd' v n1 n2 n3 n4
          refine ⟨fun k hk => ?_, fun i j1 j2 j3 k hkw => ?_⟩
          · rw [put]; split
            · exact n2
            · exact Nat.lt_of_lt_of_le (i7 k (by omega)) n1
          · by_cases ci : i < r
            · have hlt : cnt (vbit valid) a (i - a) < c := by
                have := cnt_mono (vbit valid) a (show i + 1 - a ≤ r - a by omega)
                rw [cnt_succ _ j1, j3, ite_eq_left rfl] at this; omega
              rw [put, ite_eq_right (by omega)]
              have hx : (rd32 idx (4 * cnt (vbit valid) a (i - a))).toNat * w + w ≤ nd * w := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (i7 _ hlt)
              rw [n3 _ (by omega)]; exact i8 i j1 ci j3 k hkw
            · obtain rfl : i = r := by omega
              rw [hcn, put, ite_eq_left rfl]; exact n4 k hkw
        by_cases he : rd32 tab (4 * h) = 0
        · -- valor novo
          simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases cl : limit ≤ nd
          · rw [ite_eq_left (by exact (ofN_le (by omega) (by omega)).2 cl)] at hd; exact absurd hd (by simp)
          · rw [ite_eq_right (by exact fun h => cl ((ofN_le (by omega) (by omega)).1 h))] at hd
            have t32 : ∀ n < 2 ^ 32, n.toUSize.toUInt32.toNat = n := by
              intro n hn; rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; exact Nat.mod_eq_of_lt hn
            have hnw : nd * w + w ≤ w * limit := by rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
            have eshl : (if w.toUSize == 8 then wru64 vals (nd.toUSize <<< 3) key else wru32 vals (nd.toUSize <<< 2) key.toUInt32) =
                putVal vals w.toUSize (nd * w).toUSize key := by
              unfold putVal
              rcases hw with rfl | rfl
              · have : nd.toUSize <<< 2 = (nd * 4).toUSize := USize.toNat_inj.1 (by
                  rw [toUSize_toNat (by omega)]
                  exact (shl_toNat nd.toUSize 2 4 (by omega) rfl (by rw [toUSize_toNat (by omega)]; omega)).trans (by rw [toUSize_toNat (by omega)]))
                rw [this, w8_beq (Or.inl rfl)]; rfl
              · have : nd.toUSize <<< 3 = (nd * 8).toUSize := USize.toNat_inj.1 (by
                  rw [toUSize_toNat (by omega)]
                  exact (shl_toNat nd.toUSize 3 8 (by omega) rfl (by rw [toUSize_toNat (by omega)]; omega)).trans (by rw [toUSize_toNat (by omega)]))
                rw [this, w8_beq (Or.inr rfl)]; rfl
            rw [eshl] at hd
            have kb : ∀ k < w, byt key k = gb src (r * w + k) := by
              intro k hkw
              rw [← hk]; exact dictVal_byt hw src r k hkw (by omega)
            have W := wrote_put (V := fun _ k => gb src (r * w + k)) hw vals (nd * w) key (by omega) (by omega) kb
            obtain ⟨s1, s2⟩ := step (putVal vals w.toUSize (nd * w).toUSize key) (nd + 1) nd.toUSize.toUInt32 (by omega) (by rw [t32 _ (by omega)]; omega)
              (fun x hx => W.old x (Or.inl hx)) (fun k hkw => by
                rw [t32 _ (by omega)]; have := W.new 0 (by omega) k hkw; rwa [Nat.zero_mul, Nat.add_zero] at this)
            have rt : ∀ j, rd32 (wru32 tab (h.toUSize <<< 2) (nd + 1).toUSize.toUInt32) (4 * j) =
                if h = j then (nd + 1).toUSize.toUInt32 else rd32 tab (4 * j) := by
              intro j; rw [wrIdx _ _ (by omega) (by omega), rd32_wr32 _ _ _ _ (by omega) (by omega)]
            refine ih (r + 1) (nd + 1) _ _ _ (by omega) (by omega) (by omega) ⟨(size_wru32 ..).trans i1, by rw [W.size]; exact i2,
              (size_wru32 ..).trans i3, by omega, ?_, fun j hj => ?_, s1, s2⟩ d (by rw [ofN_add (by omega)] at hd; exact hd)
            · rw [cnt_set (p := busy tab) (z := h) (by unfold busy; rw [he]; rfl) (by
                unfold busy; rw [rt, ite_eq_left rfl]
                simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg UInt32.toNat h
                rw [t32 _ (by omega)] at this; simp at this) (fun j hj => by unfold busy; rw [rt, ite_eq_right (Ne.symm hj)]), i5, ite_eq_left h1]
            · rw [rt]; split
              · rw [t32 _ (by omega)]; exact Nat.le_refl _
              · exact Nat.le_succ_of_le (i6 j hj)
        · -- valor já visto
          have hb : busy tab h = true := by unfold busy; simpa using he
          have hkey := h3 hb
          have c2 : (rd32 tab (4 * h) != 0) = true := hb
          rw [ite_eq_left c2] at hd
          have hpos : 0 < (rd32 tab (4 * h)).toNat := Nat.pos_of_ne_zero fun h => he (UInt32.toNat_inj.1 h)
          have em : (rd32 tab (4 * h) - 1).toNat = (rd32 tab (4 * h)).toNat - 1 := by
            rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact hpos)]; rfl
          have hmw : (rd32 tab (4 * h) - 1).toNat * w ≤ w * limit := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          rw [u32_usize _ (by omega), ← hk] at hkey
          obtain ⟨s1, s2⟩ := step vals nd (rd32 tab (4 * h) - 1) (Nat.le_refl _) (by omega) (fun _ _ => rfl)
            (key_bytes hw (by omega) (by omega) hkey)
          exact ih (r + 1) nd tab vals _ (by omega) (by omega) (by omega) ⟨i1, i2, (size_wru32 ..).trans i3, i4, i5, i6, s1, s2⟩ d hd

/-- **O dicionário guarda cada linha:** quando `dictFixed` devolve um dicionário, o valor no índice de cada linha válida de
`[a, b)` é o da linha. -/
theorem dictFixed_spec {valid : Option ByteArray} {src : ByteArray} {w a b limit : Nat} (hw : w = 4 ∨ w = 8)
    (hv : ∀ bm ∈ valid, bm.size < USize.size) (hab : a ≤ b) (hb : b * 8 + 64 < USize.size) (hlim : limit ≤ 2 ^ 26) {d : E.DictOut}
    (hd : E.dictFixed w src valid a b (cnt (vbit valid) a (b - a)) limit = some d) : DictOK (vbit valid) w src limit a b d := by
  have hU := usize_big
  unfold E.dictFixed at hd
  have h1 : 2 * limit + 1 < 2 ^ (Nat.log2 (2 * limit + 1) + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 (2 * limit + 1) < 28 := (Nat.log2_lt (by omega)).2 (by omega)
  generalize hg : Nat.log2 (2 * limit + 1) + 1 = bits at h1 hd
  have hN : 2 ^ bits ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [Nat.one_shiftLeft] at hd
  have z4 : ∀ j, rd32 (ByteArray.replicate (4 * 2 ^ bits) 0) (4 * j) = 0 := by
    intro j
    apply UInt32.toNat_inj.1
    rw [rd32_sum]; simp [gb_replicate]
  refine dictGo_spec (bits := bits) hw hv hb (by omega) (by omega) (by omega) (b - a + 1) a 0 _ _ _ (Nat.le_refl _) hab (by omega)
    ⟨Buf.size_replicate _ _, Buf.size_replicate _ _, Buf.size_replicate _ _, by omega, ?_, fun h _ => by rw [z4]; exact Nat.le_refl _,
      fun k hk => ?_, fun i h1 h2 => by omega⟩ d (by rw [Nat.sub_self]; exact hd)
  · have : ∀ n, cnt (busy (ByteArray.replicate (4 * 2 ^ bits) 0)) 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [show cnt _ 0 (n + 1) = _ from cnt_succ _ (Nat.zero_le n)]; simp only [Nat.sub_zero, ih]; unfold busy; rw [z4]; rfl
    exact this _
  · rw [Nat.sub_self] at hk; exact absurd hk (by simp [cnt])

end Tabulean.Parquet
