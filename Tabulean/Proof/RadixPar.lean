import Tabulean.Proof.RadixSeq
import Tabulean.Proof.KernelWords
import Tabulean.Compute.Shift

/-! # O radix em paralelo ordena

`sortPairs_spec`: o mesmo enunciado de `sortPairsSeq_spec`, para qualquer número de tarefas. As faixas crescem com a chave (`bucketOf_mono`),
quaisquer que sejam os cortes: a amostra só decide o equilíbrio entre as tarefas. -/

namespace Tabulean.Radix
open Raw
open Tabulean.IO (gb)
open Tabulean.Parquet (gb_lt gb_ge gb_append gb_extract' gb_copySlice size_copySlice)

/-! ## A faixa de uma chave -/

theorem leCut_nat (cuts : ByteArray) (i : USize) (k : UInt64) : (leCut cuts i k).toNat = if g64 cuts i.toNat ≤ k then 1 else 0 := by
  unfold leCut; rw [rd64_g]
  have := big
  have e : (1 : Nat) % USize.size = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases h : g64 cuts i.toNat ≤ k
  · rw [ite_eq_left h, decide_eq_true h, UInt64.toNat_toUSize]; exact e
  · rw [ite_eq_right h, decide_eq_false h, UInt64.toNat_toUSize]; exact Nat.zero_mod _

/-- Um nível da busca: soma `s` se o corte do meio é `≤ k`. -/
def lvl (cuts : ByteArray) (k : UInt64) (s b : Nat) : Nat := b + s * if g64 cuts (b + (s - 1)) ≤ k then 1 else 0

theorem lvl_le (cuts : ByteArray) (k : UInt64) (s b : Nat) : lvl cuts k s b ≤ b + s := by unfold lvl; split <;> omega

theorem lvl_mono {cuts : ByteArray} {k k' : UInt64} (hk : k ≤ k') {s b b' : Nat} (h : b = b' ∨ b + 2 * s ≤ b') :
    lvl cuts k s b = lvl cuts k' s b' ∨ lvl cuts k s b + s ≤ lvl cuts k' s b' := by
  rcases h with rfl | h
  · unfold lvl
    by_cases h1 : g64 cuts (b + (s - 1)) ≤ k
    · rw [ite_eq_left h1, ite_eq_left (UInt64.le_trans h1 hk)]; exact .inl rfl
    · rw [ite_eq_right h1]; split <;> omega
  · have := lvl_le cuts k s b
    have : b' ≤ lvl cuts k' s b' := by unfold lvl; omega
    omega

/-- A faixa, em `Nat`. -/
def bdg (cuts : ByteArray) (k : UInt64) : Nat := lvl cuts k 1 (lvl cuts k 2 (lvl cuts k 4 (lvl cuts k 8 (lvl cuts k 16 0))))

theorem bucketOf_nat (cuts : ByteArray) (k : UInt64) : (bucketOf cuts k).toNat = bdg cuts k := by
  have hb := big
  have step : ∀ (b : USize) (s e : Nat) (o : USize), b.toNat ≤ 32 → e ≤ 8 → s = 2 ^ e → s ≤ 16 → o.toNat = b.toNat + (s - 1) →
      (b + leCut cuts o k <<< (OfNat.ofNat e : USize)).toNat = lvl cuts k s b.toNat := by
    intro b s e o h1 h2 h3 h4 h5
    have hl : (leCut cuts o k).toNat ≤ 1 := by rw [leCut_nat]; split <;> omega
    have hm : (leCut cuts o k).toNat * s ≤ s := by have := Nat.mul_le_mul_right s hl; omega
    have hsh := Parquet.shl_toNat (leCut cuts o k) e s h2 h3 (by omega)
    rw [usize_toNat_add_lt _ _ (by rw [hsh]; omega), hsh, leCut_nat, h5, Nat.mul_comm]; rfl
  have lit : ∀ c : Nat, c < 2 ^ 32 → (USize.ofNat c).toNat = c := fun c h => toNat_ofNat_lt (by omega)
  have add : ∀ (b : USize) (c : Nat), b.toNat ≤ 32 → c < 32 → (b + USize.ofNat c).toNat = b.toNat + c := fun b c h1 h2 => by
    rw [usize_toNat_add_lt _ _ (by rw [lit c (by omega)]; omega), lit c (by omega)]
  unfold bucketOf bdg
  dsimp only
  have e1 : (leCut cuts 15 k <<< 4).toNat = lvl cuts k 16 0 := by
    have := step 0 16 4 15 (by simp) (by omega) rfl (by omega) (by rw [show (15 : USize) = USize.ofNat 15 from rfl, lit 15 (by omega)]; simp)
    rw [show (0 : USize) + leCut cuts 15 k <<< (OfNat.ofNat 4 : USize) = leCut cuts 15 k <<< 4 from by simp] at this
    simpa using this
  have l1 := lvl_le cuts k 16 0
  generalize leCut cuts 15 k <<< 4 = b1 at e1 ⊢
  have e2 := step b1 8 3 (b1 + 7) (by omega) (by omega) rfl (by omega) (add b1 7 (by omega) (by omega))
  have l2 := lvl_le cuts k 8 b1.toNat
  rw [e1] at e2 l2
  generalize b1 + leCut cuts (b1 + 7) k <<< (OfNat.ofNat 3 : USize) = b2 at e2 ⊢
  have e3 := step b2 4 2 (b2 + 3) (by omega) (by omega) rfl (by omega) (add b2 3 (by omega) (by omega))
  have l3 := lvl_le cuts k 4 b2.toNat
  rw [e2] at e3 l3
  generalize b2 + leCut cuts (b2 + 3) k <<< (OfNat.ofNat 2 : USize) = b3 at e3 ⊢
  have e4 := step b3 2 1 (b3 + 1) (by omega) (by omega) rfl (by omega) (add b3 1 (by omega) (by omega))
  have l4 := lvl_le cuts k 2 b3.toNat
  rw [e3] at e4 l4
  generalize b3 + leCut cuts (b3 + 1) k <<< (OfNat.ofNat 1 : USize) = b4 at e4 ⊢
  have hl : (leCut cuts b4 k).toNat ≤ 1 := by rw [leCut_nat]; split <;> omega
  rw [usize_toNat_add_lt _ _ (by omega), leCut_nat, ← e4]; unfold lvl; simp

theorem bdg_lt (cuts : ByteArray) (k : UInt64) : bdg cuts k < 32 := by
  have h1 := lvl_le cuts k 16 0
  have h2 := lvl_le cuts k 8 (lvl cuts k 16 0)
  have h3 := lvl_le cuts k 4 (lvl cuts k 8 (lvl cuts k 16 0))
  have h4 := lvl_le cuts k 2 (lvl cuts k 4 (lvl cuts k 8 (lvl cuts k 16 0)))
  have h5 := lvl_le cuts k 1 (lvl cuts k 2 (lvl cuts k 4 (lvl cuts k 8 (lvl cuts k 16 0))))
  unfold bdg; omega

/-- **Quem está numa faixa menor tem chave menor**, quaisquer que sejam os cortes. -/
theorem bdg_mono (cuts : ByteArray) {k k' : UInt64} (h : bdg cuts k < bdg cuts k') : k.toNat < k'.toNat := by
  rcases Nat.lt_or_ge k.toNat k'.toNat with h' | h'
  · exact h'
  · have hk : k' ≤ k := UInt64.le_iff_toNat_le.mpr h'
    have := lvl_mono (cuts := cuts) hk (s := 1) (lvl_mono (cuts := cuts) hk (s := 2) (lvl_mono (cuts := cuts) hk (s := 4)
      (lvl_mono (cuts := cuts) hk (s := 8) (lvl_mono (cuts := cuts) hk (s := 16) (.inl (rfl : 0 = 0))))))
    unfold bdg at h; omega

/-! ## Bytes -/

theorem rd8_gb {a : ByteArray} {i : USize} (hs : a.size < USize.size) : rd8 a i = gb a i.toNat := by
  unfold rd8
  split
  · rename_i h
    have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat a hs] at this
    rw [gb_lt this]; rfl
  · rename_i h
    rw [gb_ge (Nat.le_of_not_lt fun k => h (USize.lt_iff_toNat_lt.mpr (by rwa [usize_toNat a hs])))]

theorem size_wr8 (a : ByteArray) (i : USize) (v : UInt8) : (wr8 a i v).size = a.size := by
  unfold wr8; split
  · simp [← ByteArray.size_data, ByteArray.uset]
  · rfl

theorem gb_wr8 {a : ByteArray} {i : USize} {v : UInt8} (hs : a.size < USize.size) (hi : i.toNat < a.size) (j : Nat) :
    gb (wr8 a i v) j = if j = i.toNat then v else gb a j := by
  have hc : i < a.usize := USize.lt_iff_toNat_lt.mpr (by rwa [usize_toNat a hs])
  have hsz := size_wr8 a i v
  by_cases hj : j < a.size
  · rw [gb_lt (by omega), gb_lt hj]
    have e : wr8 a i v = ⟨a.data.set i.toNat v hi⟩ := by unfold wr8; rw [dite_eq_left hc]; rfl
    have key : ∀ (b : ByteArray), b = ⟨a.data.set i.toNat v hi⟩ → ∀ h : j < b.size, b[j] = if j = i.toNat then v else a[j] := by
      intro b hb h
      subst hb
      refine (Array.getElem_set (xs := a.data) (h' := hi) (v := v) (by simpa using hj)).trans ?_
      simp only [eq_comm (a := j)]; rfl
    exact key _ e _
  · rw [gb_ge (by omega), gb_ge (by omega), ite_eq_right (by omega)]

theorem g64_congr {a b : ByteArray} {i j : Nat} (ha : a.size < USize.size) (hb : b.size < USize.size) (hi : i * 8 + 8 ≤ a.size) (hj : j * 8 + 8 ≤ b.size)
    (h : ∀ k < 8, gb a (i * 8 + k) = gb b (j * 8 + k)) : g64 a i = g64 b j := by
  unfold g64
  rw [rd64_eq _ _ ha, rd64_eq _ _ hb, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  unfold W64.read
  rw [dite_eq_left ⟨hi, ha⟩, dite_eq_left ⟨hj, hb⟩]
  unfold ByteArray.ugetUInt64LE
  have ei : (USize.ofNat (i * 8)).toNat = i * 8 := toNat_ofNat_lt (by omega)
  have ej : (USize.ofNat (j * 8)).toNat = j * 8 := toNat_ofNat_lt (by omega)
  have key : ∀ k (hk : k < 8), a[i * 8 + k]'(by omega) = b[j * 8 + k]'(by omega) := fun k hk => by
    have := h k hk; rwa [gb_lt (by omega), gb_lt (by omega)] at this
  have k0 := key 0 (by omega)
  simp only [Nat.add_zero] at k0
  simp only [ei, ej, key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega), key 5 (by omega), key 6 (by omega), key 7 (by omega),
    k0, Nat.add_zero]

theorem g32_congr {a b : ByteArray} {i j : Nat} (ha : a.size < USize.size) (hb : b.size < USize.size) (hi : i * 4 + 4 ≤ a.size) (hj : j * 4 + 4 ≤ b.size)
    (h : ∀ k < 4, gb a (i * 4 + k) = gb b (j * 4 + k)) : g32 a i = g32 b j := by
  unfold g32
  rw [rd32_eq _ _ ha, rd32_eq _ _ hb, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  unfold W32.read
  rw [dite_eq_left ⟨hi, ha⟩, dite_eq_left ⟨hj, hb⟩]
  unfold ByteArray.ugetUInt32LE
  have ei : (USize.ofNat (i * 4)).toNat = i * 4 := toNat_ofNat_lt (by omega)
  have ej : (USize.ofNat (j * 4)).toNat = j * 4 := toNat_ofNat_lt (by omega)
  have key : ∀ k (hk : k < 4), a[i * 4 + k]'(by omega) = b[j * 4 + k]'(by omega) := fun k hk => by
    have := h k hk; rwa [gb_lt (by omega), gb_lt (by omega)] at this
  have k0 := key 0 (by omega)
  simp only [Nat.add_zero] at k0
  simp only [ei, ej, key 1 (by omega), key 2 (by omega), key 3 (by omega), k0, Nat.add_zero]

/-- Copiar palavras de 32 bits: as de `[d, d + len)` passam a ser as de `src`, e as outras ficam. -/
theorem g32_copySlice {src dst : ByteArray} {s d len j : Nat} {ex : Bool} (hs : src.size < USize.size) (hd : dst.size < USize.size)
    (h1 : s * 4 + len * 4 ≤ src.size) (h2 : d * 4 + len * 4 ≤ dst.size) (hj : j * 4 + 4 ≤ dst.size) :
    g32 (src.copySlice (s * 4) dst (d * 4) (len * 4) ex) j = if d ≤ j ∧ j < d + len then g32 src (s + (j - d)) else g32 dst j := by
  have hz := size_copySlice src dst (s * 4) (d * 4) (len * 4) ex h1 h2
  split
  · rename_i h
    refine g32_congr (by omega) hs (by omega) (by omega) fun k hk => ?_
    rw [gb_copySlice _ _ _ _ _ _ _ h1 h2, ite_eq_left (by omega)]; congr 1; omega
  · rename_i h
    refine g32_congr (by omega) hd (by omega) hj fun k hk => ?_
    rw [gb_copySlice _ _ _ _ _ _ _ h1 h2, ite_eq_right (by omega)]

/-! ## Um trecho separado por faixas -/

/-- Os pares das posições `[lo, lo + m)`. -/
def seg (keys idx : ByteArray) (lo m : Nat) : List (UInt64 × UInt32) := (List.range m).map fun j => (g64 keys (lo + j), g32 idx (lo + j))

@[simp] theorem length_seg (keys idx : ByteArray) (lo m : Nat) : (seg keys idx lo m).length = m := by simp [seg]

theorem getElem_seg (keys idx : ByteArray) (lo m i : Nat) (h : i < (seg keys idx lo m).length) :
    (seg keys idx lo m)[i] = (g64 keys (lo + i), g32 idx (lo + i)) := by simp [seg]

/-- A faixa de um par. -/
def bk (cuts : ByteArray) (x : UInt64 × UInt32) : Nat := bdg cuts x.1

theorem foldU_ind {β : Type} (P : Nat → β → Prop) (f : β → USize → β) (hi : USize) :
    ∀ (i : USize) (acc : β), i.toNat ≤ hi.toNat → P i.toNat acc → (∀ (i : USize) acc, i.toNat < hi.toNat → P i.toNat acc → P (i.toNat + 1) (f acc i)) →
      P hi.toNat (foldU f i hi acc) := by
  intro i acc
  induction i, acc using foldU.induct (f := f) (hi := hi) with
  | case1 i acc h ih =>
    intro hi' h0 hs
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hs1 := usize_toNat_succ i hi h
    rw [foldU, ite_eq_left h]
    exact ih (by omega) (by rw [hs1]; exact hs i acc hlt h0) hs
  | case2 i acc h =>
    intro hi' h0 _
    have hlt : ¬ i.toNat < hi.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [foldU, ite_eq_right h, ← show i.toNat = hi.toNat by omega]; exact h0

theorem labelGo_spec {keys cuts : ByteArray} {L : List (UInt64 × UInt32)} (lo mu : USize) (hmu : mu.toNat = L.length) (hlo : lo.toNat + L.length < USize.size)
    (hL : ∀ i (h : i < L.length), L[i].1 = g64 keys (lo.toNat + i)) :
    ∀ (j : USize) (lab cnt : ByteArray), j.toNat ≤ L.length → lab.size = L.length → cnt.size = 32 * 8 →
      (∀ i (h : i < L.length), i < j.toNat → (gb lab i).toNat = bk cuts L[i]) →
      (∀ b < 32, (g64 cnt b).toNat = (L.take j.toNat).countP (bk cuts · == b)) →
      let r := labelGo keys cuts lo j mu lab cnt
      r.1.size = L.length ∧ (∀ i (h : i < L.length), (gb r.1 i).toNat = bk cuts L[i]) ∧ ∀ b < 32, (g64 r.2 b).toNat = L.countP (bk cuts · == b) := by
  intro j lab cnt
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  induction j, lab, cnt using labelGo.induct (keys := keys) (cuts := cuts) (lo := lo) (m := mu) with
  | case1 j lab cnt h b ih =>
    intro hj hs hc h1 h2
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hj' : j.toNat < L.length := by omega
    have hs1 := usize_toNat_succ j mu h
    have hbn : b.toNat = bk cuts L[j.toNat] := by
      show (bucketOf cuts _).toNat = _
      rw [bucketOf_nat, rd64_g, usize_toNat_add_lt _ _ (by omega)]; unfold bk; rw [hL _ hj']
    have hbl : bk cuts L[j.toNat] < 32 := bdg_lt _ _
    rw [labelGo, ite_eq_left h]
    refine ih (by omega) (by rw [size_wr8]; exact hs) (by rw [size_wr64]; exact hc) ?_ ?_
    · intro i hi hij
      rw [gb_wr8 (by omega) (by omega)]
      split
      · rename_i e; subst e
        have : (b.toUInt8).toNat = b.toNat % 2 ^ 8 := USize.toNat_toUInt8 b
        rw [this, hbn]; omega
      · exact h1 i hi (by omega)
    · intro c hc2
      rw [g64_wr (by omega) (by rw [hbn]; omega) (by omega), hbn, hs1, List.take_succ_eq_append_getElem hj', List.countP_append]
      have hcb := h2 c hc2
      have hle : (L.take j.toNat).countP (bk cuts · == c) ≤ j.toNat := Nat.le_trans List.countP_le_length (by simp; omega)
      by_cases e : c = bk cuts L[j.toNat]
      · rw [ite_eq_left e, rd64_g, hbn, ← e, UInt64.toNat_add, hcb]
        simp [← e]
        omega
      · have : (bk cuts L[j.toNat] == c) = false := by simpa using fun h => e h.symm
        rw [ite_eq_right e, hcb]; simp [this]
  | case2 j lab cnt h =>
    intro hj hs hc h1 h2
    have hlt : ¬ j.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [labelGo, ite_eq_right h]
    refine ⟨hs, fun i hi => h1 i hi (by omega), fun b hb => ?_⟩
    rw [h2 b hb, show j.toNat = L.length by omega, List.take_length]

theorem splitGo_spec {keys idx lab cuts : ByteArray} {L : List (UInt64 × UInt32)} (lo mu : USize) (hmu : mu.toNat = L.length)
    (hlo : lo.toNat + L.length < USize.size) (hL : ∀ i (h : i < L.length), L[i] = (g64 keys (lo.toNat + i), g32 idx (lo.toNat + i)))
    (hls : lab.size = L.length) (hlab : ∀ i (h : i < L.length), (gb lab i).toNat = bk cuts L[i]) :
    ∀ (j : USize) (pos dk di : ByteArray), j.toNat ≤ L.length → pos.size = 32 * 8 → L.length * 8 ≤ dk.size → dk.size < USize.size →
      L.length * 4 ≤ di.size → di.size < USize.size →
      Scat (bk cuts) 32 L j.toNat (fun b => (g64 pos b).toNat) (fun q => (g64 dk q, g32 di q)) →
      let r := splitGo keys idx lab lo j mu pos dk di
      r.1.size = dk.size ∧ r.2.size = di.size ∧ prs r.1 r.2 L.length = Stable.bkt (bk cuts) 32 L := by
  intro i pos dk di
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  induction i, pos, dk, di using splitGo.induct (keys := keys) (idx := idx) (lab := lab) (lo := lo) (m := mu) with
  | case1 i pos dk di h d p ih =>
    intro hi hp h1 h2 h3 h4 S
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hi' : i.toNat < L.length := by omega
    have hs1 := usize_toNat_succ i mu h
    rw [splitGo, ite_eq_left h]
    have hdl : bk cuts L[i.toNat] < 32 := bdg_lt _ _
    have hd : d.toNat = bk cuts L[i.toNat] := by
      show (rd8 lab i).toUSize.toNat = _
      rw [rd8_gb (by omega), UInt8.toNat_toUSize, hlab _ hi']
    have hpp : p.toNat = (g64 pos (bk cuts L[i.toNat])).toNat := by rw [← hd, ← rd64_g]
    have hpl := S.pos_lt hi' hdl
    have hpu : p.toUSize.toNat = p.toNat := by
      rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
    have hli : (lo + i).toNat = lo.toNat + i.toNat := usize_toNat_add_lt _ _ (by omega)
    have := ih (by omega) (by rw [size_wr64]; exact hp) (by rw [size_wr64]; exact h1) (by rw [size_wr64]; exact h2) (by rw [size_wr32]; exact h3)
      (by rw [size_wr32]; exact h4) (by
        rw [hs1]
        refine S.step hi' hdl ?_ ?_
        · intro b hb
          show (g64 (wr64 pos d (p + 1)) b).toNat = _
          rw [g64_wr (by omega) (by rw [hd]; omega) (by omega), hd]
          split
          · rename_i e; rw [UInt64.toNat_add, hpp, ← e]; simp; rw [e]; omega
          · rfl
        · intro q hq
          show (g64 (wr64 dk p.toUSize _) q, g32 (wr32 di p.toUSize _) q) = _
          rw [g64_wr h2 (by omega) (by omega), g32_wr h4 (by omega) (by omega), hpu, hpp]
          split
          · rw [hL _ hi', rd64_g, rd32_g, hli]
          · rfl)
    simpa only [size_wr64, size_wr32] using this
  | case2 i pos dk di h =>
    intro hi hp h1 h2 h3 h4 S
    have hlt : ¬ i.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [splitGo, ite_eq_right h]
    rw [show i.toNat = L.length by omega] at S
    exact ⟨rfl, rfl, S.done fun x _ => bdg_lt _ _⟩

/-- `s` é o trecho `L` separado por faixas. -/
structure SplitOK (cuts : ByteArray) (s : Split) (L : List (UInt64 × UInt32)) : Prop where
  lo : ∀ b < 32, s.lo b = startOf (bk cuts) L b
  hi : ∀ b < 32, s.hi b = startOf (bk cuts) L (b + 1)
  skeys : s.keys.size = L.length * 8
  sidx : s.idx.size = L.length * 4
  eq : prs s.keys s.idx L.length = Stable.bkt (bk cuts) 32 L

theorem make_ok {keys idx : ByteArray} (cuts : ByteArray) {lo hi : Nat} (hle : lo ≤ hi) (h : hi * 8 < USize.size) :
    SplitOK cuts (Split.make keys idx cuts lo hi) (seg keys idx lo (hi - lo)) := by
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have elo : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  have em : (USize.ofNat (hi - lo)).toNat = hi - lo := toNat_ofNat_lt (by omega)
  have hlen := length_seg keys idx lo (hi - lo)
  have R := labelGo_spec (keys := keys) (cuts := cuts) (L := seg keys idx lo (hi - lo)) (USize.ofNat lo) (USize.ofNat (hi - lo)) (by rw [em, hlen])
    (by rw [elo, hlen]; omega) (fun i h => by rw [getElem_seg, elo]) 0
    (ByteArray.replicate (hi - lo) 0) (zeros64 32) (by simp) (by rw [Buf.size_replicate, hlen]) (by simp) (fun i h h' => by simp at h') (fun b hb => by
      unfold g64; rw [rd64_zeros _ _ (by omega)]; simp)
  unfold Split.make
  dsimp only
  rw [show nBuckets = 32 from rfl]
  generalize labelGo keys cuts (USize.ofNat lo) 0 (USize.ofNat (hi - lo)) (ByteArray.replicate (hi - lo) 0) (zeros64 32) = r at R ⊢
  obtain ⟨lab, cnt⟩ := r
  obtain ⟨R1, R2, R3⟩ := R
  dsimp only at R1 R2 R3 ⊢
  generalize hLL : seg keys idx lo (hi - lo) = L at *
  have F := foldU_ind (fun b (a : ByteArray × ByteArray × UInt64) => a.1.size = 32 * 8 ∧ a.2.1.size = 32 * 8 ∧ a.2.2.toNat = startOf (bk cuts) L b ∧
        (∀ c < b, (g64 a.1 c).toNat = startOf (bk cuts) L c) ∧ ∀ c < b, (g64 a.2.1 c).toNat = startOf (bk cuts) L (c + 1))
    (fun (a : ByteArray × ByteArray × UInt64) b => (wr64 a.1 b a.2.2, wr64 a.2.1 b (a.2.2 + rd64 cnt b), a.2.2 + rd64 cnt b)) (USize.ofNat 32) 0 (zeros64 32, zeros64 32, 0) (by simp)
    ⟨by simp, by simp, by simp [startOf], fun c hc => by simp at hc, fun c hc => by simp at hc⟩
    (fun i a hi ⟨h1, h2, h3, h4, h5⟩ => by
      rw [toNat_ofNat_lt (by omega)] at hi
      have z : (rd64 cnt i).toNat = L.countP (bk cuts · == i.toNat) := by rw [rd64_g]; exact R3 _ hi
      have s1 := startOf_succ (bk cuts) L i.toNat
      have s2 := startOf_le (bk cuts) L (i.toNat + 1)
      have hc : (a.2.2 + rd64 cnt i).toNat = startOf (bk cuts) L (i.toNat + 1) := by rw [UInt64.toNat_add, h3, z, s1]; omega
      refine ⟨by rw [size_wr64]; exact h1, by rw [size_wr64]; exact h2, hc, fun c hc => ?_, fun c hc => ?_⟩
      · show (g64 (wr64 a.1 i a.2.2) c).toNat = _
        rw [g64_wr (by omega) (by omega) (by omega)]
        split
        · rename_i e; rw [e, h3]
        · exact h4 c (by omega)
      · show (g64 (wr64 a.2.1 i (a.2.2 + rd64 cnt i)) c).toNat = _
        rw [g64_wr (by omega) (by omega) (by omega)]
        split
        · rename_i e; rw [e]; assumption
        · exact h5 c (by omega))
  rw [toNat_ofNat_lt (by omega)] at F
  generalize foldU _ 0 (USize.ofNat 32) (zeros64 32, zeros64 32, (0 : UInt64)) = q at F ⊢
  obtain ⟨pos, ends, t⟩ := q
  obtain ⟨F1, F2, _, F4, F5⟩ := F
  dsimp only at F1 F2 F4 F5 ⊢
  have G := splitGo_spec (keys := keys) (idx := idx) (lab := lab) (cuts := cuts) (L := L) (USize.ofNat lo) (USize.ofNat (hi - lo)) (by rw [em, hlen])
    (by rw [elo, hlen]; omega) (fun i h => by subst hLL; rw [getElem_seg, elo]) R1 R2 0 pos (zeros64 (hi - lo)) (zeros32 (hi - lo)) (by simp) F1 (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (Scat.init fun b hb => F4 b hb)
  dsimp only at G
  generalize splitGo keys idx lab (USize.ofNat lo) 0 (USize.ofNat (hi - lo)) pos (zeros64 (hi - lo)) (zeros32 (hi - lo)) = g at G ⊢
  obtain ⟨dk, di⟩ := g
  obtain ⟨G1, G2, G3⟩ := G
  refine ⟨fun b hb => ?_, fun b hb => F5 b hb, by simpa [hlen] using G1, by simpa [hlen] using G2, G3⟩
  unfold Split.lo; split
  · rename_i e; subst e; simp [startOf]
  · have := F5 (b - 1) (by omega)
    rwa [show b - 1 + 1 = b by omega] at this

/-! ## Uma faixa inteira -/

theorem length_bkt {α : Type} (d : α → Nat) (L : List α) (b : Nat) : (Stable.bkt d b L).length = startOf d L b := by
  induction b with
  | zero => simp [Stable.bkt, startOf]
  | succ b ih => rw [Stable.bkt_succ, List.length_append, ih, startOf_succ, List.countP_eq_length_filter]

theorem bkt_split {α : Type} (d : α → Nat) (L : List α) {b D : Nat} (h : b < D) :
    ∃ rest, Stable.bkt d D L = Stable.bkt d b L ++ (L.filter (d · == b) ++ rest) := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [Stable.bkt_succ]
    by_cases e : b = D
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ L.filter (d · == D), by rw [hr]; simp [List.append_assoc]⟩

/-- A faixa `b` de um trecho, no lugar dela. -/
theorem SplitOK.get {cuts : ByteArray} {s : Split} {L : List (UInt64 × UInt32)} (S : SplitOK cuts s L) {b : Nat} (hb : b < 32) :
    s.hi b - s.lo b = (L.filter (bk cuts · == b)).length ∧ s.hi b ≤ L.length ∧ s.lo b ≤ s.hi b ∧
      ∀ r (h : r < (L.filter (bk cuts · == b)).length), (g64 s.keys (s.lo b + r), g32 s.idx (s.lo b + r)) = (L.filter (bk cuts · == b))[r] := by
  have e := startOf_succ (bk cuts) L b
  have e2 := startOf_le (bk cuts) L (b + 1)
  rw [List.countP_eq_length_filter] at e
  refine ⟨by rw [S.lo b hb, S.hi b hb]; omega, by rw [S.hi b hb]; exact e2, by rw [S.lo b hb, S.hi b hb]; omega, fun r h => ?_⟩
  obtain ⟨rest, hr⟩ := bkt_split (bk cuts) L hb
  have l := length_bkt (bk cuts) L b
  have hq : startOf (bk cuts) L b + r < L.length := by omega
  have g1 := getElem_prs s.keys s.idx L.length (startOf (bk cuts) L b + r) (by rw [length_prs]; exact hq)
  rw [S.lo b hb, ← g1]
  have : ∀ (X Y : List (UInt64 × UInt32)) (h : X = Y) (i : Nat) (h1 : i < X.length) (h2 : i < Y.length), X[i] = Y[i] := by intro X Y h; subst h; intros; rfl
  rw [this _ _ (S.eq.trans hr) _ _ (by rw [List.length_append, List.length_append, l]; omega), List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  simp only [l, Nat.add_sub_cancel_left]

/-- `k` e `i` são os pares `A`, sem sobra. -/
structure Exact (k i : ByteArray) (A : List (UInt64 × UInt32)) : Prop where
  sk : k.size = A.length * 8
  si : i.size = A.length * 4
  eq : prs k i A.length = A

theorem Exact.append {k i K I : ByteArray} {A B : List (UInt64 × UInt32)} (E : Exact k i A) {lo : Nat} (hs : (A.length + B.length) * 8 < USize.size)
    (hK : lo * 8 + B.length * 8 ≤ K.size) (hK' : K.size < USize.size) (hI : lo * 4 + B.length * 4 ≤ I.size) (hI' : I.size < USize.size)
    (h : ∀ r (h : r < B.length), (g64 K (lo + r), g32 I (lo + r)) = B[r]) :
    Exact (K.copySlice (lo * 8) k k.size (B.length * 8) false) (I.copySlice (lo * 4) i i.size (B.length * 4) false) (A ++ B) := by
  rw [Buf.copySlice_append, Buf.copySlice_append]
  have s1 : (k ++ K.extract (lo * 8) (lo * 8 + B.length * 8)).size = (A ++ B).length * 8 := by
    simp only [ByteArray.size_append, ByteArray.size_extract, List.length_append, E.sk]; omega
  have s2 : (i ++ I.extract (lo * 4) (lo * 4 + B.length * 4)).size = (A ++ B).length * 4 := by
    simp only [ByteArray.size_append, ByteArray.size_extract, List.length_append, E.si]; omega
  refine ⟨s1, s2, ?_⟩
  have hk := E.sk
  have hi := E.si
  have hl : (A ++ B).length = A.length + B.length := List.length_append
  apply List.ext_getElem
  · simp
  · intro q h1 h2
    rw [getElem_prs]
    by_cases hq : q < A.length
    · rw [List.getElem_append_left hq]
      have g := getElem_prs k i A.length q (by rw [length_prs]; exact hq)
      have : ∀ (X Y : List (UInt64 × UInt32)) (h : X = Y) (i : Nat) (h1 : i < X.length) (h2 : i < Y.length), X[i] = Y[i] := by intro X Y h; subst h; intros; rfl
      rw [← this _ _ E.eq q (by rw [length_prs]; exact hq) hq, g]
      congr 1
      · refine g64_congr (by omega) (by omega) (by omega) (by omega) fun c hc => ?_
        rw [gb_append, ite_eq_left (by omega)]
      · refine g32_congr (by omega) (by omega) (by omega) (by omega) fun c hc => ?_
        rw [gb_append, ite_eq_left (by omega)]
    · rw [List.getElem_append_right (by omega), ← h (q - A.length) (by omega)]
      congr 1
      · refine g64_congr (by omega) (by omega) (by omega) (by omega) fun c hc => ?_
        rw [gb_append, ite_eq_right (by omega), gb_extract', ite_eq_left (by omega)]; congr 1; omega
      · refine g32_congr (by omega) (by omega) (by omega) (by omega) fun c hc => ?_
        rw [gb_append, ite_eq_right (by omega), gb_extract', ite_eq_left (by omega)]; congr 1; omega

theorem gather_spec {cuts : ByteArray} {b : Nat} (hb : b < 32) : ∀ (l : List (Split × List (UInt64 × UInt32))) (k i : ByteArray) (A : List (UInt64 × UInt32)),
    (∀ x ∈ l, SplitOK cuts x.1 x.2 ∧ x.2.length * 8 < USize.size) → Exact k i A →
    (A.length + (l.flatMap fun x => x.2.filter (bk cuts · == b)).length) * 8 < USize.size →
    let r := (l.map (·.1)).foldl (fun (a : ByteArray × ByteArray) s =>
      let lo := s.lo b
      let len := s.hi b - lo
      (s.keys.copySlice (lo * 8) a.1 a.1.size (len * 8) false, s.idx.copySlice (lo * 4) a.2 a.2.size (len * 4) false)) (k, i)
    Exact r.1 r.2 (A ++ l.flatMap fun x => x.2.filter (bk cuts · == b)) := by
  intro l
  induction l with
  | nil => intro k i A _ E _; simpa using E
  | cons x l ih =>
    intro k i A hl E hs
    obtain ⟨S, hx⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨g1, g2, g3, g4⟩ := S.get hb
    rw [List.flatMap_cons, List.length_append] at hs
    have s1 := S.skeys
    have s2 := S.sidx
    have E' := E.append (lo := x.1.lo b) (K := x.1.keys) (I := x.1.idx) (B := x.2.filter (bk cuts · == b)) (by omega) (by omega) (by omega) (by omega) (by omega) g4
    have := ih _ _ _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) E' (by rw [List.length_append]; omega)
    rw [List.flatMap_cons, ← List.append_assoc]
    simp only [List.map_cons, List.foldl_cons, g1]
    exact this

theorem sum_spec {cuts : ByteArray} {b : Nat} (hb : b < 32) : ∀ (l : List (Split × List (UInt64 × UInt32))) (a : Nat), (∀ x ∈ l, SplitOK cuts x.1 x.2) →
    (l.map (·.1)).foldl (fun a s => a + (s.hi b - s.lo b)) a = a + (l.flatMap fun x => x.2.filter (bk cuts · == b)).length := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons x l ih =>
    intro a hl
    rw [List.map_cons, List.foldl_cons, ih _ fun y hy => hl y (List.mem_cons_of_mem _ hy), ((hl x (List.mem_cons_self ..)).get hb).1,
      List.flatMap_cons, List.length_append]
    omega

/-- Uma faixa ordenada: as linhas de `S`, que são os pares `A` em ordem, e mais nada. -/
theorem sortBucket_spec {cuts : ByteArray} {b : Nat} (hb : b < 32) (l : List (Split × List (UInt64 × UInt32)))
    (hl : ∀ x ∈ l, SplitOK cuts x.1 x.2 ∧ x.2.length * 8 < USize.size) (hs : (l.flatMap fun x => x.2.filter (bk cuts · == b)).length * 8 < USize.size) :
    ∃ S, Stable (fun x => x.1.toNat) (l.flatMap fun x => x.2.filter (bk cuts · == b)) S ∧
      (sortBucket (l.map (·.1)).toArray b).size = S.length * 4 ∧ IdxIs (sortBucket (l.map (·.1)).toArray b) S.length S := by
  unfold sortBucket
  have hsum := sum_spec hb l 0 fun x hx => (hl x hx).1
  have G := gather_spec hb l (ByteArray.emptyWithCapacity ((l.flatMap fun x => x.2.filter (bk cuts · == b)).length * 8))
    (ByteArray.emptyWithCapacity ((l.flatMap fun x => x.2.filter (bk cuts · == b)).length * 4)) [] hl ⟨rfl, rfl, rfl⟩ (by simpa using hs)
  simp only [List.foldl_toArray', hsum, Nat.zero_add]
  generalize (l.flatMap fun x => x.2.filter (bk cuts · == b)) = A at G hs ⊢
  split
  · rename_i h
    have : A = [] := List.length_eq_zero_iff.mp h
    subst this
    exact ⟨[], ⟨.refl _, fun _ _ => .nil⟩, rfl, rfl⟩
  · dsimp only at G
    generalize List.foldl _ (ByteArray.emptyWithCapacity (A.length * 8), ByteArray.emptyWithCapacity (A.length * 4)) (l.map (·.1)) = g at G ⊢
    obtain ⟨k, i⟩ := g
    rw [List.nil_append] at G
    have em : (USize.ofNat A.length).toNat = A.length := toNat_ofNat_lt (by omega)
    obtain ⟨p1, S, p2, p3⟩ := sortPairsSeq_spec (keys := k) (idx := i) (USize.ofNat A.length) (by rw [em]; exact hs) (by rw [em, G.sk]; omega)
      (by rw [em, G.si]; exact Nat.le_refl _) (by rw [G.si]; omega)
    rw [em] at p2 p3
    rw [G.eq] at p2
    have e := p2.perm.length_eq
    exact ⟨S, p2, by dsimp only; rw [p1, G.si, e], by rw [e]; exact p3⟩

/-! ## As faixas coladas -/

theorem IdxIs.get {idx : ByteArray} {m : Nat} {L : List (UInt64 × UInt32)} (h : IdxIs idx m L) (hm : m = L.length) (i : Nat) (hi : i < L.length) :
    g32 idx i = L[i].2 := by
  unfold IdxIs at h
  have : ∀ (X Y : List UInt32) (h : X = Y) (i : Nat) (h1 : i < X.length) (h2 : i < Y.length), X[i] = Y[i] := by intro X Y h; subst h; intros; rfl
  have := this _ _ h i (by simpa [hm] using hi) (by simpa using hi)
  simpa using this

theorem IdxIs.of_get {idx : ByteArray} {L : List (UInt64 × UInt32)} (h : ∀ i (hi : i < L.length), g32 idx i = L[i].2) : IdxIs idx L.length L := by
  unfold IdxIs
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp; exact h i (by simpa using h2)

theorem glue_spec (N : Nat) (hN : N < USize.size) : ∀ (l : List (ByteArray × List (UInt64 × UInt32))) (idx : ByteArray) (o : Nat) (A : List (UInt64 × UInt32)),
    (∀ x ∈ l, x.1.size = x.2.length * 4 ∧ IdxIs x.1 x.2.length x.2) → idx.size = N → o = A.length * 4 → IdxIs idx A.length A →
    (A.length + (l.flatMap (·.2)).length) * 4 ≤ N →
    let r := (l.map (·.1)).foldl (fun (a : ByteArray × Nat) r => (r.copySlice 0 a.1 a.2 r.size, a.2 + r.size)) (idx, o)
    r.1.size = N ∧ IdxIs r.1 (A ++ l.flatMap (·.2)).length (A ++ l.flatMap (·.2)) := by
  intro l
  induction l with
  | nil => intro idx o A _ h1 _ h2 _; simpa using ⟨h1, h2⟩
  | cons x l ih =>
    intro idx o A hl h1 h2 h3 h4
    obtain ⟨x1, x2⟩ := hl x (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.length_append] at h4
    rw [List.flatMap_cons, ← List.append_assoc]
    simp only [List.map_cons, List.foldl_cons]
    refine ih _ _ (A ++ x.2) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_ (by rw [List.length_append, x1, h2]; omega) ?_ (by rw [List.length_append]; omega)
    · rw [size_copySlice _ _ _ _ _ _ (by omega) (by omega)]; exact h1
    · refine IdxIs.of_get fun i hi => ?_
      have hl' : (A ++ x.2).length = A.length + x.2.length := List.length_append
      have g := g32_copySlice (src := x.1) (dst := idx) (s := 0) (d := A.length) (len := x.2.length) (j := i) (ex := true) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [Nat.zero_mul] at g
      rw [h2, x1, g]
      by_cases hq : i < A.length
      · rw [ite_eq_right (by omega), List.getElem_append_left hq]; exact h3.get rfl i hq
      · rw [ite_eq_left (by omega), List.getElem_append_right (by omega), Nat.zero_add]; exact x2.get rfl _ (by omega)

/-- Trechos seguidos cobrem tudo. -/
theorem seg_flat (keys idx : ByteArray) (n T : Nat) (t : Nat) :
    ((List.range t).flatMap fun t => seg keys idx (n * t / T) (n * (t + 1) / T - n * t / T)) = seg keys idx 0 (n * t / T) := by
  induction t with
  | zero => simp [seg]
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    have hle : n * t / T ≤ n * (t + 1) / T := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have e : n * (t + 1) / T = n * t / T + (n * (t + 1) / T - n * t / T) := by omega
    conv => rhs; rw [e]
    unfold seg
    rw [List.range_add, List.map_append, List.map_map]
    simp [Function.comp_def]

/-- **`sortPairs` ordena pela chave, e é estável**, com qualquer número de tarefas. O que está depois de `m` pode mudar. -/
theorem sortPairs_spec {keys idx : ByteArray} (mu : USize) (T : Nat) (hm : mu.toNat * 8 < USize.size) (hk : mu.toNat * 8 ≤ keys.size ∧ keys.size < USize.size)
    (hi4 : mu.toNat * 4 ≤ idx.size) (his : idx.size < USize.size) :
    (sortPairs keys idx mu T).size = idx.size ∧
      ∃ L', Stable (fun x => x.1.toNat) (prs keys idx mu.toNat) L' ∧ IdxIs (sortPairs keys idx mu T) mu.toNat L' := by
  unfold sortPairs
  split
  · exact sortPairsSeq_spec mu hm hk hi4 his
  · rename_i hT
    have hT : 1 < T ∧ 65536 ≤ mu.toNat := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hT
      have h2 := Nat.le_of_not_lt fun h => hT.2 (USize.lt_iff_toNat_lt.mpr h)
      rw [show (65536 : USize).toNat = 65536 from USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)] at h2
      exact ⟨hT.1, h2⟩
    have P := passes_all (keys := keys) (idx := idx) (dk := zeros64 mu.toNat) (di := ByteArray.replicate idx.size 0) mu (by omega) hm hk (by simpa using hm)
      (by rw [Buf.size_replicate]) (by rw [Buf.size_replicate]; exact hi4) (by rw [Buf.size_replicate]; exact his)
    have R := range_zero (keys := keys) (idx := idx) (mu := mu)
    dsimp only at P ⊢
    generalize keyRange keys mu = r at P R ⊢
    obtain ⟨mn, range, sh⟩ := r
    dsimp only at P R ⊢
    split
    · rename_i hz
      exact ⟨rfl, _, R (beq_iff_eq.mp hz), idxIs_prs keys idx _⟩
    split
    · exact P
    · generalize cutsOf keys mu = cuts
      -- os trechos
      let l : List (Split × List (UInt64 × UInt32)) := (List.range T).map fun t =>
        (Split.make keys idx cuts (mu.toNat * t / T) (mu.toNat * (t + 1) / T), seg keys idx (mu.toNat * t / T) (mu.toNat * (t + 1) / T - mu.toNat * t / T))
      have hcut : ∀ t ≤ T, mu.toNat * t / T ≤ mu.toNat := fun t ht =>
        Nat.div_le_of_le_mul (by rw [Nat.mul_comm T]; exact Nat.mul_le_mul_left _ ht)
      have hl : ∀ x ∈ l, SplitOK cuts x.1 x.2 ∧ x.2.length * 8 < USize.size := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        have := hcut (t + 1) (List.mem_range.mp ht)
        exact ⟨make_ok cuts (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) (by omega), by
          simp only [length_seg]; have := Nat.sub_le (mu.toNat * (t + 1) / T) (mu.toNat * t / T); omega⟩
      have hflat : (l.flatMap (·.2)) = prs keys idx mu.toNat := by
        simp only [l, List.flatMap_map]
        rw [seg_flat, Nat.mul_div_cancel _ (by omega)]
        simp [seg, prs]
      have hfil : ∀ b, (l.flatMap fun x => x.2.filter (bk cuts · == b)) = (prs keys idx mu.toNat).filter (bk cuts · == b) := by
        intro b; rw [← hflat, List.filter_flatMap]
      have hB : ∀ b, b < 32 → ∃ S, Stable (fun x => x.1.toNat) ((prs keys idx mu.toNat).filter (bk cuts · == b)) S ∧
          (sortBucket (l.map (·.1)).toArray b).size = S.length * 4 ∧ IdxIs (sortBucket (l.map (·.1)).toArray b) S.length S := by
        intro b hb
        have := sortBucket_spec hb l hl (by
          rw [hfil]
          have := List.length_filter_le (bk cuts · == b) (prs keys idx mu.toNat)
          rw [length_prs] at this; omega)
        rwa [hfil] at this
      let S : Nat → List (UInt64 × UInt32) := fun b => if h : b < 32 then (hB b h).choose else []
      have hS : ∀ b (h : b < 32), Stable (fun x => x.1.toNat) ((prs keys idx mu.toNat).filter (bk cuts · == b)) (S b) ∧
          (sortBucket (l.map (·.1)).toArray b).size = (S b).length * 4 ∧ IdxIs (sortBucket (l.map (·.1)).toArray b) (S b).length (S b) := by
        intro b h; simp only [S, h, dite_true]; exact (hB b h).choose_spec
      have hst : Stable (fun x => x.1.toNat) (prs keys idx mu.toNat) ((List.range 32).flatMap S) :=
        Stable.buckets (d := bk cuts) (fun x _ => bdg_lt _ _) (fun x _ y _ h => bdg_mono cuts h) fun b hb => (hS b hb).1
      have hlen : ((List.range 32).flatMap S).length = mu.toNat := by rw [hst.perm.length_eq, length_prs]
      have G := glue_spec idx.size his ((List.range 32).map fun b => (sortBucket (l.map (·.1)).toArray b, S b)) idx 0 []
        (fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact (hS b (List.mem_range.mp hb)).2) rfl rfl rfl (by
          simp only [List.flatMap_map, List.length_nil, Nat.zero_add]
          show ((List.range 32).flatMap S).length * 4 ≤ _
          rw [hlen]; exact hi4)
      have e1 : ((List.range T).map fun t => Task.spawn fun _ => Split.make keys idx cuts (mu.toNat * t / T) (mu.toNat * (t + 1) / T)).map (·.get) = l.map (·.1) := by
        simp only [l, List.map_map]; rfl
      simp only [List.flatMap_map, List.nil_append] at G
      rw [show (List.range 32).flatMap (fun b => S b) = (List.range 32).flatMap S from rfl, hlen] at G
      rw [e1, show nBuckets = 32 from rfl, List.foldl_map]
      rw [List.map_map, List.foldl_map] at G
      exact ⟨G.1, _, hst, G.2⟩

end Tabulean.Radix
