import Tabulean.Compute.SortPar
import Tabulean.Proof.RawWords
import Tabulean.Proof.Stable

/-! # O radix em série ordena

`sortPairsSeq` recebe `m` pares (chave, linha) e devolve as linhas em ordem de chave, com os empates na ordem em que estavam
(`sortPairsSeq_spec`). Cada passada é a do dígito (`Stable.pass`), e duas passadas seguidas ordenam pelos dois dígitos (`Stable.comp`). -/

namespace Tabulean.Radix
open Raw

/-! ## Palavras por índice `Nat` -/

def g64 (a : ByteArray) (i : Nat) : UInt64 := rd64 a (USize.ofNat i)
def g32 (a : ByteArray) (i : Nat) : UInt32 := rd32 a (USize.ofNat i)

theorem rd64_g (a : ByteArray) (i : USize) : rd64 a i = g64 a i.toNat := by simp [g64]
theorem rd32_g (a : ByteArray) (i : USize) : rd32 a i = g32 a i.toNat := by simp [g32]

theorem g64_wr {a : ByteArray} {p : USize} {v : UInt64} (hs : a.size < USize.size) (hp : p.toNat * 8 + 8 ≤ a.size) {j : Nat} (hj : j < USize.size) :
    g64 (wr64 a p v) j = if j = p.toNat then v else g64 a j := by
  unfold g64
  split
  · rename_i h; subst h; rw [USize.ofNat_toNat]; exact rd64_wr64_self a p v hs hp
  · rename_i h; refine rd64_wr64_ne a _ _ v hs fun e => h ?_
    rw [e, toNat_ofNat_lt hj]

theorem g32_wr {a : ByteArray} {p : USize} {v : UInt32} (hs : a.size < USize.size) (hp : p.toNat * 4 + 4 ≤ a.size) {j : Nat} (hj : j < USize.size) :
    g32 (wr32 a p v) j = if j = p.toNat then v else g32 a j := by
  unfold g32
  split
  · rename_i h; subst h; rw [USize.ofNat_toNat]; exact rd32_wr32_self a p v hs hp
  · rename_i h; refine rd32_wr32_ne a _ _ v hs fun e => h ?_
    rw [e, toNat_ofNat_lt hj]

/-- Os pares (chave, linha) das posições `[0, m)`. -/
def prs (keys idx : ByteArray) (m : Nat) : List (UInt64 × UInt32) := (List.range m).map fun p => (g64 keys p, g32 idx p)

@[simp] theorem length_prs (keys idx : ByteArray) (m : Nat) : (prs keys idx m).length = m := by simp [prs]

theorem getElem_prs (keys idx : ByteArray) (m i : Nat) (h : i < (prs keys idx m).length) : (prs keys idx m)[i] = (g64 keys i, g32 idx i) := by
  simp [prs]

/-- `idx[0, m)` são as linhas dos pares `L`. -/
def IdxIs (idx : ByteArray) (m : Nat) (L : List (UInt64 × UInt32)) : Prop := (List.range m).map (g32 idx) = L.map Prod.snd

theorem idxIs_prs (keys idx : ByteArray) (m : Nat) : IdxIs idx m (prs keys idx m) := by simp [IdxIs, prs]

/-! ## Uma passada -/

/-- O dígito da chave em `sh`. -/
def dig (mn sh : UInt64) (x : UInt64 × UInt32) : Nat := (((x.1 - mn) >>> sh) &&& 2047).toNat

theorem dig_lt (mn sh : UInt64) (x : UInt64 × UInt32) : dig mn sh x < 2048 := by
  unfold dig; rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem big : 2 ^ 32 ≤ USize.size := USize.le_size

theorem dig_usize (mn sh : UInt64) (x : UInt64 × UInt32) : (((x.1 - mn) >>> sh) &&& 2047).toUSize.toNat = dig mn sh x := by
  have h1 := dig_lt mn sh x
  have := big
  unfold dig at h1 ⊢
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (show _ < USize.size by omega)

theorem hist_spec {keys : ByteArray} {mn sh : UInt64} {L : List (UInt64 × UInt32)} (hm : L.length * 8 < USize.size)
    (hL : ∀ i (h : i < L.length), L[i].1 = g64 keys i) (mu : USize) (hmu : mu.toNat = L.length) :
    ∀ (i : USize) (cnt : ByteArray), i.toNat ≤ L.length → cnt.size = 2048 * 8 →
      (∀ b < 2048, (g64 cnt b).toNat = (L.take i.toNat).countP (dig mn sh · == b)) →
      (hist keys i mu mn sh cnt).size = 2048 * 8 ∧
        ∀ b < 2048, (g64 (hist keys i mu mn sh cnt) b).toNat = L.countP (dig mn sh · == b) := by
  intro i cnt
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  induction i, cnt using hist.induct (keys := keys) (m := mu) (mn := mn) (sh := sh) with
  | case1 i cnt h d ih =>
    intro hi hs hc
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hi' : i.toNat < L.length := by omega
    have hs1 := usize_toNat_succ i mu h
    rw [hist, ite_eq_left h]
    have hd : (((rd64 keys i - mn) >>> sh) &&& 2047).toUSize.toNat = dig mn sh L[i.toNat] := by
      rw [← dig_usize, hL _ hi', rd64_g]
    have hdl := dig_lt mn sh L[i.toNat]
    refine ih (by omega) (by rw [size_wr64]; exact hs) ?_
    intro b hb2
    rw [g64_wr (by omega) (by rw [hd]; omega) (by omega), hd, hs1, List.take_succ_eq_append_getElem hi', List.countP_append]
    have hcb := hc b hb2
    have hle : (L.take i.toNat).countP (dig mn sh · == b) ≤ L.length := Nat.le_trans List.countP_le_length (by simp; omega)
    by_cases e : b = dig mn sh L[i.toNat]
    · rw [ite_eq_left e, rd64_g, hd, ← e, UInt64.toNat_add, hcb]
      simp [← e]
      omega
    · have : (dig mn sh L[i.toNat] == b) = false := by simpa using fun h => e h.symm
      rw [ite_eq_right e, hcb]; simp [this]
  | case2 i cnt h =>
    intro hi hs hc
    have hlt : ¬ i.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [hist, ite_eq_right h]
    refine ⟨hs, fun b hb => ?_⟩
    rw [hc b hb, show i.toNat = L.length by omega, List.take_length]

theorem n2048 : (2048 : USize).toNat = 2048 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)

theorem scan_spec {α : Type} {dg : α → Nat} {L : List α} (hm : L.length < USize.size) :
    ∀ (d : USize) (cnt : ByteArray) (acc bg : UInt64), d.toNat ≤ 2048 → cnt.size = 2048 * 8 → acc.toNat = startOf dg L d.toNat →
      (∀ b < d.toNat, (g64 cnt b).toNat = startOf dg L b) →
      (∀ b, d.toNat ≤ b → b < 2048 → (g64 cnt b).toNat = L.countP (dg · == b)) →
      (bg = 0 ∨ ∃ b < 2048, bg.toNat = L.countP (dg · == b)) →
      (scan cnt d acc bg).1.size = 2048 * 8 ∧ (∀ b < 2048, (g64 (scan cnt d acc bg).1 b).toNat = startOf dg L b) ∧
        ((scan cnt d acc bg).2 = 0 ∨ ∃ b < 2048, (scan cnt d acc bg).2.toNat = L.countP (dg · == b)) := by
  intro d cnt acc bg
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  induction cnt, d, acc, bg using scan.induct with
  | case1 cnt d acc bg h c ih =>
    intro hd hs ha h1 h2 h3
    have hlt := USize.lt_iff_toNat_lt.mp h
    rw [n2048] at hlt
    have hs1 := usize_toNat_succ d 2048 h
    rw [scan, ite_eq_left h]
    have hc : c.toNat = L.countP (dg · == d.toNat) := by rw [← h2 _ (Nat.le_refl _) hlt, ← rd64_g]
    have e := startOf_succ dg L d.toNat
    have hle := startOf_le dg L (d.toNat + 1)
    refine ih (by omega) (by rw [size_wr64]; exact hs) ?_ ?_ ?_ ?_
    · rw [UInt64.toNat_add, ha, hc, hs1, e]; omega
    · intro b hb2
      rw [g64_wr (by omega) (by omega) (by omega)]
      split
      · rename_i e; rw [e, ha]
      · exact h1 b (by omega)
    · intro b hb2 hb3
      rw [g64_wr (by omega) (by omega) (by omega), ite_eq_right (by omega)]
      exact h2 b (by omega) hb3
    · split
      · exact .inr ⟨_, hlt, hc⟩
      · exact h3
  | case2 cnt d acc bg h =>
    intro hd hs ha h1 h2 h3
    have hlt : ¬ d.toNat < 2048 := fun k => h (USize.lt_iff_toNat_lt.mpr (by rw [n2048]; exact k))
    rw [scan, ite_eq_right h]
    exact ⟨hs, fun b hb => h1 b (by omega), h3⟩

/-- O laço que espalha pares, com o dígito `dg`. -/
theorem scatter_spec {sk si : ByteArray} {mn sh : UInt64} {L : List (UInt64 × UInt32)}
    (hL : ∀ i (h : i < L.length), L[i] = (g64 sk i, g32 si i)) (mu : USize) (hmu : mu.toNat = L.length) :
    ∀ (i : USize) (pos dk di : ByteArray), i.toNat ≤ L.length → pos.size = 2048 * 8 → L.length * 8 ≤ dk.size → dk.size < USize.size →
      L.length * 4 ≤ di.size → di.size < USize.size →
      Scat (dig mn sh) 2048 L i.toNat (fun b => (g64 pos b).toNat) (fun q => (g64 dk q, g32 di q)) →
      (scatter sk si i mu mn sh pos dk di).2.1.size = dk.size ∧ (scatter sk si i mu mn sh pos dk di).2.2.size = di.size ∧
        prs (scatter sk si i mu mn sh pos dk di).2.1 (scatter sk si i mu mn sh pos dk di).2.2 L.length = Stable.bkt (dig mn sh) 2048 L := by
  intro i pos dk di
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  induction i, pos, dk, di using scatter.induct (sk := sk) (si := si) (m := mu) (mn := mn) (sh := sh) with
  | case1 i pos dk di h k d p pu ih =>
    intro hi hp h1 h2 h3 h4 S
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hi' : i.toNat < L.length := by omega
    have hs1 := usize_toNat_succ i mu h
    rw [scatter, ite_eq_left h]
    have hk : k = L[i.toNat].1 := by rw [hL _ hi', ← rd64_g]
    have hd : d.toNat = dig mn sh L[i.toNat] := by rw [← dig_usize, ← hk]
    have hdl := dig_lt mn sh L[i.toNat]
    have hpp : p.toNat = (g64 pos (dig mn sh L[i.toNat])).toNat := by rw [← hd, ← rd64_g]
    have hpl := S.pos_lt hi' hdl
    have hpu : pu.toNat = p.toNat := by
      show p.toUSize.toNat = _
      rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (show _ < USize.size by omega)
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
          show (g64 (wr64 dk pu k) q, g32 (wr32 di pu (rd32 si i)) q) = _
          rw [g64_wr h2 (by omega) (by omega), g32_wr h4 (by omega) (by omega), hpu, hpp]
          split
          · rw [hL _ hi', hk, hL _ hi', ← rd32_g]
          · rfl)
    simpa only [size_wr64, size_wr32] using this
  | case2 i pos dk di h =>
    intro hi hp h1 h2 h3 h4 S
    have hlt : ¬ i.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [scatter, ite_eq_right h]
    rw [show i.toNat = L.length by omega] at S
    exact ⟨rfl, rfl, S.done fun x _ => dig_lt mn sh x⟩

/-! ## As passadas -/

/-- Os `sh` primeiros bits da chave, contada a partir de `mn`. -/
def low (mn : UInt64) (sh : Nat) (x : UInt64 × UInt32) : Nat := (x.1 - mn).toNat % 2 ^ sh

theorem dig_eq (mn sh : UInt64) (h : sh.toNat < 64) (x : UInt64 × UInt32) : dig mn sh x = (x.1 - mn).toNat / 2 ^ sh.toNat % 2 ^ 11 := by
  unfold dig
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, show (2047 : UInt64).toNat = 2 ^ 11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem low_add (mn sh : UInt64) (h : sh.toNat < 64) (x : UInt64 × UInt32) :
    low mn (sh.toNat + 11) x = low mn sh.toNat x + 2 ^ sh.toNat * dig mn sh x := by
  rw [dig_eq mn sh h]; unfold low; rw [Nat.pow_add, Nat.mod_mul]

theorem low_lt (mn : UInt64) (sh : Nat) (x : UInt64 × UInt32) : low mn sh x < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Do dígito `sh` em diante. -/
theorem comp_dig {mn sh : UInt64} (h : sh.toNat < 64) {L0 L L' : List (UInt64 × UInt32)} (S : Stable (low mn sh.toNat) L0 L)
    (S' : Stable (dig mn sh) L L') : Stable (low mn (sh.toNat + 11)) L0 L' := by
  refine S.comp S' ?_ ?_ ?_ <;> intro x _ y _ <;> rw [low_add mn sh h, low_add mn sh h]
  · intro h
    have := low_lt mn sh.toNat x
    have := Nat.mul_le_mul_left (2 ^ sh.toNat) (show dig mn sh x + 1 ≤ dig mn sh y from h)
    rw [Nat.mul_add] at this; omega
  · intro h; rw [h]; omega
  · intro h h'; rw [h, h']

theorem passes_spec {mn range : UInt64} {L0 : List (UInt64 × UInt32)} (mu : USize) (hm : mu.toNat * 8 < USize.size)
    (hr : ∀ x ∈ L0, (x.1 - mn).toNat ≤ range.toNat) :
    ∀ (fuel : Nat) (sk si dk di : ByteArray) (sh : UInt64), (mu.toNat * 8 ≤ sk.size ∧ sk.size < USize.size) → (mu.toNat * 8 ≤ dk.size ∧ dk.size < USize.size) → si.size = di.size →
      mu.toNat * 4 ≤ di.size → di.size < USize.size → 64 ≤ fuel * 11 + sh.toNat → sh.toNat < 128 →
      Stable (low mn sh.toNat) L0 (prs sk si mu.toNat) →
      (passes fuel sk si dk di mu mn range sh).size = di.size ∧
        ∃ L', Stable (fun x => (x.1 - mn).toNat) L0 L' ∧ IdxIs (passes fuel sk si dk di mu mn range sh) mu.toNat L' := by
  have hb := big
  have h64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have fim : ∀ (sk si : ByteArray) (sh : Nat), (∀ x ∈ L0, (x.1 - mn).toNat < 2 ^ sh) → Stable (low mn sh) L0 (prs sk si mu.toNat) →
      ∃ L', Stable (fun x => (x.1 - mn).toNat) L0 L' ∧ IdxIs si mu.toNat L' := by
    intro sk si sh h S
    have e : ∀ x ∈ L0, low mn sh x = (x.1 - mn).toNat := fun x hx => Nat.mod_eq_of_lt (h x hx)
    exact ⟨_, S.mono (fun x hx y hy k => by rwa [e x hx, e y hy] at k) (fun x hx y hy k => by rwa [e x hx, e y hy] at k), idxIs_prs sk si _⟩
  have alto : ∀ sh : Nat, 64 ≤ sh → ∀ x ∈ L0, (x.1 - mn).toNat < 2 ^ sh := fun sh h x _ =>
    Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) h)
  intro fuel
  induction fuel with
  | zero =>
    intro sk si dk di sh h1 h2 h3 h4 h5 h6 h7 S
    exact ⟨h3, fim sk si _ (alto _ (by omega)) S⟩
  | succ fuel ih =>
    intro sk si dk di sh h1 h2 h3 h4 h5 h6 h7 S
    unfold passes
    split
    · rename_i hc
      refine ⟨h3, fim sk si _ ?_ S⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
      by_cases hs : 64 ≤ sh.toNat
      · exact alto _ hs
      · rcases hc with hc | ⟨_, hc⟩
        · exact absurd (UInt64.le_iff_toNat_le.mp hc) hs
        · intro x hx
          have := congrArg UInt64.toNat hc
          rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at this
          have := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
          have := hr x hx
          omega
    · rename_i hc
      have hs : sh.toNat < 64 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        have := fun h => hc.1 (UInt64.le_iff_toNat_le.mpr h)
        exact Nat.lt_of_not_le this
      have hs11 : (sh + 11).toNat = sh.toNat + 11 := by rw [UInt64.toNat_add]; show (_ + 11) % _ = _; omega
      have hlen : (prs sk si mu.toNat).length = mu.toNat := length_prs ..
      have H := hist_spec (keys := sk) (mn := mn) (sh := sh) (L := prs sk si mu.toNat) (by rw [hlen]; exact hm)
        (fun i h => by rw [getElem_prs]) mu hlen.symm 0 (zeros64 2048) (by simp) (by simp) (fun b hb => by
          unfold g64; rw [rd64_zeros _ _ (by omega)]; simp)
      have C := scan_spec (dg := dig mn sh) (L := prs sk si mu.toNat) (by omega) 0 (hist sk 0 mu mn sh (zeros64 2048)) 0 0 (by simp) H.1
        (by simp [startOf]) (fun b hb => by simp at hb) (fun b _ hb => H.2 b hb) (.inl rfl)
      dsimp only
      generalize scan (hist sk 0 mu mn sh (zeros64 2048)) 0 0 0 = c at C ⊢
      obtain ⟨pos, bg⟩ := c
      obtain ⟨C1, C2, C3⟩ := C
      dsimp only at C1 C2 C3 ⊢
      split
      · rename_i hbig
        refine ih sk si dk di (sh + 11) h1 h2 h3 h4 h5 (by omega) (by omega) ?_
        rw [hs11]
        refine comp_dig hs S (Stable.const ?_)
        have hbig := congrArg USize.toNat (beq_iff_eq.mp hbig)
        by_cases h0 : mu.toNat = 0
        · intro x hx; have := List.length_pos_of_mem hx; omega
        rcases C3 with C3 | ⟨b, hb', C3⟩
        · subst C3; simp at hbig; omega
        · have hle : (prs sk si mu.toNat).countP (dig mn sh · == b) ≤ mu.toNat := by
            have := List.countP_le_length (p := (dig mn sh · == b)) (l := prs sk si mu.toNat); omega
          rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (show _ < USize.size by omega), C3] at hbig
          have := List.countP_eq_length.mp (hbig.trans hlen.symm)
          intro x hx y hy
          rw [beq_iff_eq.mp (this x hx), beq_iff_eq.mp (this y hy)]
      · have E := scatter_spec (sk := sk) (si := si) (mn := mn) (sh := sh) (L := prs sk si mu.toNat)
          (fun i h => getElem_prs ..) mu hlen.symm 0 pos dk di (by simp) C1 (by omega) (by omega) (by omega) h5 (Scat.init fun b hb => C2 b hb)
        generalize scatter sk si 0 mu mn sh pos dk di = r at E ⊢
        obtain ⟨_, dk', di'⟩ := r
        obtain ⟨E1, E2, E3⟩ := E
        dsimp only at E1 E2 E3 ⊢
        rw [hlen] at E3
        have := ih dk' di' sk si (sh + 11) (by omega) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by
          rw [hs11, E3]
          exact comp_dig hs S (Stable.pass fun x _ => dig_lt mn sh x))
        exact ⟨by rw [this.1, h3], this.2⟩

/-! ## Quais bits olhar -/

theorem lowZeros_spec (k : Nat) : ∀ x : UInt64, (lowZeros x k).toNat ≤ k ∧ (k < 64 → x.toNat % 2 ^ (lowZeros x k).toNat = 0) := by
  induction k with
  | zero => intro x; simp [lowZeros, Nat.mod_one]
  | succ k ih =>
    intro x
    unfold lowZeros
    split
    · simp [Nat.mod_one]
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (x >>> 1)
      by_cases hk : k + 1 < 64
      · have e : (lowZeros (x >>> 1) k + 1).toNat = (lowZeros (x >>> 1) k).toNat + 1 := by
          rw [UInt64.toNat_add]; show (_ + 1) % _ = _; omega
        refine ⟨by omega, fun _ => ?_⟩
        have h2 := h2 (by omega)
        rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow] at h2
        have hx : x.toNat % 2 = 0 := by
          have : ¬ x.toNat % 2 = 1 := fun hh => h (by
            rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_and]; show x.toNat &&& 2 ^ 1 - 1 = 1
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact hh)
          omega
        rw [e, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, hx]
        simp only [Nat.pow_one] at h2
        rw [h2]
      · refine ⟨?_, fun h => absurd h hk⟩
        have := UInt64.toNat_add (lowZeros (x >>> 1) k) 1
        have h11 : (1 : UInt64).toNat = 1 := rfl
        rw [h11] at this
        have := Nat.mod_le ((lowZeros (x >>> 1) k).toNat + 1) (2 ^ 64)
        omega

theorem rangeGo_spec {keys : ByteArray} {k0 : UInt64} (mu : USize) : ∀ (i : USize) (mn mx df : UInt64), i.toNat ≤ mu.toNat →
    (∀ j < i.toNat, mn ≤ g64 keys j ∧ g64 keys j ≤ mx ∧ ∃ z, df = z ||| (g64 keys j ^^^ k0)) →
    ∀ j < mu.toNat, (rangeGo keys k0 i mu mn mx df).1 ≤ g64 keys j ∧ g64 keys j ≤ (rangeGo keys k0 i mu mn mx df).2.1 ∧
      ∃ z, (rangeGo keys k0 i mu mn mx df).2.2 = z ||| (g64 keys j ^^^ k0) := by
  intro i mn mx df
  induction i, mn, mx, df using rangeGo.induct (keys := keys) (k0 := k0) (m := mu) with
  | case1 i mn mx df h k ih =>
    intro hi H
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hs1 := usize_toNat_succ i mu h
    rw [rangeGo, ite_eq_left h]
    refine ih (by omega) fun j hj => ?_
    have hk : k = g64 keys i.toNat := rd64_g ..
    by_cases e : j = i.toNat
    · rw [e, ← hk]
      refine ⟨?_, ?_, df, rfl⟩
      · split
        · exact UInt64.le_refl _
        · rename_i h; exact UInt64.not_lt.mp h
      · split
        · exact UInt64.le_refl _
        · rename_i h; exact UInt64.not_lt.mp h
    · obtain ⟨h1, h2, z, h3⟩ := H j (by omega)
      refine ⟨?_, ?_, z ||| (k ^^^ k0), ?_⟩
      · split
        · rename_i h; exact UInt64.le_trans (UInt64.le_of_lt h) h1
        · exact h1
      · split
        · rename_i h; exact UInt64.le_trans h2 (UInt64.le_of_lt h)
        · exact h2
      · rw [h3, UInt64.or_assoc, UInt64.or_assoc, UInt64.or_comm (_ ^^^ _)]
  | case2 i mn mx df h =>
    intro hi H
    have hlt : ¬ i.toNat < mu.toNat := fun k => h (USize.lt_iff_toNat_lt.mpr k)
    rw [rangeGo, ite_eq_right h]
    exact fun j hj => H j (by omega)

/-- `mn` é a menor chave, `range` alcança todas e os `sh` primeiros bits são iguais em todas. -/
theorem keyRange_spec (keys : ByteArray) (mu : USize) (j : Nat) (hj : j < mu.toNat) :
    let r := keyRange keys mu
    r.1 ≤ g64 keys j ∧ (g64 keys j - r.1).toNat ≤ r.2.1.toNat ∧ r.2.2.toNat < 64 ∧ (g64 keys j).toNat % 2 ^ r.2.2.toNat = (g64 keys 0).toNat % 2 ^ r.2.2.toNat := by
  have H := rangeGo_spec (keys := keys) (k0 := rd64 keys 0) mu 0 0xFFFFFFFFFFFFFFFF 0 0 (by simp) (fun j hj => by simp at hj) j hj
  unfold keyRange
  generalize rangeGo keys (rd64 keys 0) 0 mu 0xFFFFFFFFFFFFFFFF 0 0 = r at H ⊢
  obtain ⟨mn, mx, df⟩ := r
  obtain ⟨h1, h2, z, h3⟩ := H
  dsimp only at h1 h2 h3 ⊢
  obtain ⟨l1, l2⟩ := lowZeros_spec 63 df
  have h1' := UInt64.le_iff_toNat_le.mp h1
  have h2' := UInt64.le_iff_toNat_le.mp h2
  refine ⟨h1, ?_, by omega, ?_⟩
  · rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_trans h1 h2)]; omega
  · have l2 := l2 (by decide)
    generalize (lowZeros df 63).toNat = s at l1 l2 ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < s
    · have := congrArg (fun v : Nat => v.testBit i) l2
      simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.zero_testBit, h3, UInt64.toNat_or, UInt64.toNat_xor, Nat.testBit_or,
        Nat.testBit_xor, Bool.or_eq_false_iff] at this
      have h0 : rd64 keys 0 = g64 keys 0 := rd64_g ..
      rw [h0] at this
      simp only [hi, decide_true, Bool.true_and]
      revert this
      cases (g64 keys j).toNat.testBit i <;> cases (g64 keys 0).toNat.testBit i <;> simp
    · simp [hi]

theorem sub_mod_of {a b s : Nat} (e : a % s = b % s) : (a - b) % s = 0 := by
  exact Nat.sub_mod_eq_zero_of_mod_eq e

/-- O começo das passadas: nos bits pulados não há o que ordenar. -/
theorem passes_all {keys idx dk di : ByteArray} (mu : USize) (h0 : 0 < mu.toNat) (hm : mu.toNat * 8 < USize.size) (hk : mu.toNat * 8 ≤ keys.size ∧ keys.size < USize.size)
    (hdk : mu.toNat * 8 ≤ dk.size ∧ dk.size < USize.size) (hi : idx.size = di.size) (hi4 : mu.toNat * 4 ≤ di.size) (his : di.size < USize.size) :
    let r := keyRange keys mu
    (passes 6 keys idx dk di mu r.1 r.2.1 r.2.2).size = idx.size ∧
      ∃ L', Stable (fun x => x.1.toNat) (prs keys idx mu.toNat) L' ∧ IdxIs (passes 6 keys idx dk di mu r.1 r.2.1 r.2.2) mu.toNat L' := by
  have K := keyRange_spec keys mu
  dsimp only at K ⊢
  generalize keyRange keys mu = r at K ⊢
  obtain ⟨mn, range, sh⟩ := r
  dsimp only at K ⊢
  have mem : ∀ x ∈ prs keys idx mu.toNat, ∃ j < mu.toNat, x.1 = g64 keys j := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  have hsh := (K 0 h0).2.2.1
  -- a menor chave é uma delas? não é preciso: basta que todas tenham os mesmos bits depois de tirar `mn`
  have lows : ∀ x ∈ prs keys idx mu.toNat, ∀ y ∈ prs keys idx mu.toNat, low mn sh.toNat x = low mn sh.toNat y := by
    intro x hx y hy
    obtain ⟨i, hi, ex⟩ := mem x hx
    obtain ⟨j, hj, ey⟩ := mem y hy
    obtain ⟨a1, _, _, a2⟩ := K i hi
    obtain ⟨b1, _, _, b2⟩ := K j hj
    unfold low
    rw [ex, ey, UInt64.toNat_sub_of_le _ _ a1, UInt64.toNat_sub_of_le _ _ b1]
    have a1 := UInt64.le_iff_toNat_le.mp a1
    have b1 := UInt64.le_iff_toNat_le.mp b1
    have e := a2.trans b2.symm
    generalize 2 ^ sh.toNat = s at e ⊢
    rcases Nat.le_total (g64 keys i).toNat (g64 keys j).toNat with h | h
    · have := sub_mod_of e.symm
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero this
      rw [show (g64 keys j).toNat - mn.toNat = (g64 keys i).toNat - mn.toNat + s * c by omega, Nat.add_mul_mod_self_left]
    · have := sub_mod_of e
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero this
      rw [show (g64 keys i).toNat - mn.toNat = (g64 keys j).toNat - mn.toNat + s * c by omega, Nat.add_mul_mod_self_left]
  obtain ⟨p1, L', p2, p3⟩ := passes_spec (mn := mn) (range := range) (L0 := prs keys idx mu.toNat) mu hm
    (fun x hx => by obtain ⟨j, hj, e⟩ := mem x hx; rw [e]; exact (K j hj).2.1) 6 keys idx dk di sh hk hdk hi hi4 his (by omega) (by omega)
    (Stable.const lows)
  refine ⟨p1.trans hi.symm, L', p2.mono ?_ ?_, p3⟩ <;> intro x hx y hy h <;> obtain ⟨i, hi, ex⟩ := mem x hx <;> obtain ⟨j, hj, ey⟩ := mem y hy <;>
    rw [ex, ey, UInt64.toNat_sub_of_le _ _ (K i hi).1, UInt64.toNat_sub_of_le _ _ (K j hj).1] at h <;> rw [ex, ey] <;>
    have a1 := UInt64.le_iff_toNat_le.mp (K i hi).1 <;> have b1 := UInt64.le_iff_toNat_le.mp (K j hj).1 <;> omega

theorem range_zero {keys idx : ByteArray} {mu : USize} (h : (keyRange keys mu).2.1 = 0) :
    Stable (fun x => x.1.toNat) (prs keys idx mu.toNat) (prs keys idx mu.toNat) := by
  refine Stable.const fun x hx y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have key : ∀ j < mu.toNat, (g64 keys j).toNat = (keyRange keys mu).1.toNat := by
    intro j hj
    obtain ⟨a1, a2, _⟩ := keyRange_spec keys mu j hj
    rw [h, UInt64.toNat_sub_of_le _ _ a1] at a2
    have a1 := UInt64.le_iff_toNat_le.mp a1
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  exact (key i (List.mem_range.mp hi)).trans (key j (List.mem_range.mp hj)).symm

/-- **O radix em série ordena pela chave, e é estável.** -/
theorem sortPairsSeq_spec {keys idx : ByteArray} (mu : USize) (hm : mu.toNat * 8 < USize.size) (hk : mu.toNat * 8 ≤ keys.size ∧ keys.size < USize.size)
    (hi4 : mu.toNat * 4 ≤ idx.size) (his : idx.size < USize.size) :
    (sortPairsSeq keys idx mu).size = idx.size ∧
      ∃ L', Stable (fun x => x.1.toNat) (prs keys idx mu.toNat) L' ∧ IdxIs (sortPairsSeq keys idx mu) mu.toNat L' := by
  unfold sortPairsSeq
  split
  · rename_i h
    have h := USize.le_iff_toNat_le.mp h
    have h1 : (1 : USize).toNat = 1 := by simp
    refine ⟨rfl, _, Stable.const fun x hx y hy => ?_, idxIs_prs keys idx _⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hi; have := List.mem_range.mp hj
    rw [show i = j by omega]
  · rename_i h
    have h1 : (1 : USize).toNat = 1 := by simp
    have h0 : ¬ mu.toNat ≤ 1 := fun k => h (USize.le_iff_toNat_le.mpr (by omega))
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
    · exact P

end Tabulean.Radix
