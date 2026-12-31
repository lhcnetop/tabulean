import Tabulean.Compute.GroupFind
import Tabulean.Proof.SlotRep

/-! # A tabela de `GroupFind` tem todas as chaves, uma vez cada

`TabOk t ks`: a tabela `t` guarda as chaves `ks`, sem repetir, e a sondagem acha cada uma (`HashInv.Inv`). `fill_spec`: depois de `fill`, estão
na tabela as chaves de antes e as das linhas lidas, e só elas. -/

namespace Tabulean.GroupFind
open Raw HashInv GAggRep
open Hash (mix probe rehash ensure)

def kG (ks : List UInt64) (j : Nat) : UInt64 := ks.getD j 0

theorem kG_lt {ks : List UInt64} {j : Nat} (h : j < ks.length) : kG ks j = ks[j] := by simp [kG, h]
theorem kG_append {ks l : List UInt64} {j : Nat} (h : j < ks.length) : kG (ks ++ l) j = kG ks j := by
  simp [kG, List.getElem?_append_left h]
theorem kG_concat (ks : List UInt64) (k : UInt64) : kG (ks ++ [k]) ks.length = k := by simp [kG]

/-- `keys` tem as chaves de `ks`, em ordem. -/
structure KeysAt (keys : ByteArray) (ks : List UInt64) : Prop where
  cap : ks.length * 8 ≤ keys.size
  lt : keys.size < USize.size
  key : ∀ j < ks.length, W64.read keys j = kG ks j

/-- Os slots indexam as chaves de `ks` que são de `P`. -/
structure Core (slots : ByteArray) (mask : USize) (ks : List UInt64) (P : Nat → Bool) : Prop where
  pow : ∃ m, mask.toNat + 1 = 2 ^ m
  size : slots.size = (mask.toNat + 1) * 4
  lt : slots.size < USize.size
  inv : Inv (mask.toNat + 1) (slotS slots) (kG ks) P (hsh mask) ks.length

theorem slot_sub (s : UInt32) (h0 : s.toNat ≠ 0) : (s.toUSize - 1).toNat = s.toNat - 1 := by
  have e1 : (1 : USize).toNat = 1 := by simp
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, e1, UInt32.toNat_toUSize]; omega), e1, UInt32.toNat_toUSize]

theorem probe_eqN {slots keys : ByteArray} {mask : USize} {ks : List UInt64} (m : Nat) (hm : mask.toNat + 1 = 2 ^ m)
    (hsz : slots.size = (mask.toNat + 1) * 4) (hlt : slots.size < USize.size) (A : KeysAt keys ks)
    (hok : ∀ q < mask.toNat + 1, slotS slots q ≠ 0 → slotS slots q - 1 < ks.length) (k : UInt64) :
    ∀ (f : Nat) (h : USize), h.toNat < mask.toNat + 1 →
      (probe slots keys k h mask f).toNat = probeN (mask.toNat + 1) (slotS slots) (kG ks) k h.toNat f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hh
    unfold probe probeN
    have hr : (rd32 slots h).toNat = slotS slots h.toNat := by rw [rd32_eq _ _ hlt]; rfl
    simp only [u32_beq_zero, hr, decide_eq_true_eq]
    by_cases h0 : slotS slots h.toNat = 0
    · simp [h0]
    · have hj := hok _ hh h0
      have hkey : rd64 keys ((rd32 slots h).toUSize - 1) = kG ks (slotS slots h.toNat - 1) := by
        rw [rd64_eq _ _ A.lt, slot_sub _ (by rw [hr]; exact h0), hr, A.key _ hj]
      simp only [h0, ite_false, hkey, beq_iff_eq]
      by_cases hk : kG ks (slotS slots h.toNat - 1) = k
      · simp [hk]
      · simp only [hk, ite_false]
        have hn := next_toNat h mask m hm hh (by omega)
        rw [ih _ (by rw [hn]; exact Nat.mod_lt _ (by omega)), hn]

/-- A sondagem de `fill`. -/
abbrev probeF (slots keys : ByteArray) (k : UInt64) (mask : USize) : USize :=
  probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)

variable {slots keys : ByteArray} {mask : USize} {ks : List UInt64} {P : Nat → Bool}

theorem Core.probe_eq (C : Core slots mask ks P) (A : KeysAt keys ks) (k : UInt64) :
    (probeF slots keys k mask).toNat = probeN (mask.toNat + 1) (slotS slots) (kG ks) k (hsh mask k) (mask.toNat + 1) := by
  obtain ⟨m, hm⟩ := C.pow
  exact probe_eqN m hm C.size C.lt A (fun q hq h => (C.inv.slot_ok q hq h).1) k _ _ (hsh_lt mask k)

theorem Core.found (C : Core slots mask ks fun _ => true) (A : KeysAt keys ks) {j : Nat} (hj : j < ks.length) :
    (rd32 slots (probeF slots keys ks[j] mask)).toNat = j + 1 := by
  rw [rd32_eq _ _ C.lt, C.probe_eq A]
  have := probe_found C.inv j hj rfl
  rwa [kG_lt hj] at this

theorem Core.absent (C : Core slots mask ks P) (A : KeysAt keys ks) {k : UInt64} (hk : ∀ j < ks.length, P j = true → kG ks j ≠ k) :
    (rd32 slots (probeF slots keys k mask)).toNat = 0 ∧ (probeF slots keys k mask).toNat < mask.toNat + 1 := by
  obtain ⟨d, _, h1, h2, _⟩ := probe_absent C.inv k hk
  rw [rd32_eq _ _ C.lt, C.probe_eq A k, h1]
  exact ⟨h2, Nat.mod_lt _ (by omega)⟩

/-- Indexa a chave `g` no slot livre em que a sondagem dela para. -/
theorem Core.index (C : Core slots mask ks P) (A : KeysAt keys ks) (g : Nat) (hg : g < ks.length) (hPg : P g = false)
    (hne : ∀ j < ks.length, P j = true → kG ks j ≠ kG ks g) (hload : ks.length < mask.toNat + 1) (v : UInt32) (hv : v.toNat = g + 1) :
    Core (wr32 slots (probeF slots keys (kG ks g) mask) v) mask ks (fun j => if j = g then true else P j) where
  pow := C.pow
  size := by rw [size_wr32]; exact C.size
  lt := by rw [size_wr32]; exact C.lt
  inv := by
    have I := C.inv.insert g hg hPg hne (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [List.length_range]; exact hload))
    have hp := (C.absent A hne).2
    simp only [← C.probe_eq A (kG ks g)] at I
    apply inv_congrS I
    intro q hq
    have hsz := C.size
    unfold slotS
    rw [wr32_eq _ _ _ C.lt]
    by_cases e : q = (probeF slots keys (kG ks g) mask).toNat
    · rw [ite_eq_left e, e, W32.read_write_self _ _ _ (by omega) C.lt, hv]
    · rw [ite_eq_right e, W32.read_write_ne _ _ _ _ (Ne.symm e)]

theorem Core.extend (C : Core slots mask ks fun _ => true) (k : UInt64) : Core slots mask (ks ++ [k]) (fun j => decide (j ≠ ks.length)) where
  pow := C.pow
  size := C.size
  lt := C.lt
  inv := by
    rw [List.length_append, List.length_singleton]
    exact C.inv.extend (fun j hj => kG_append hj) (fun j hj => by simp; omega) (by simp)

theorem core_zeros (mask : USize) (ks : List UInt64) (hp : ∃ m, mask.toNat + 1 = 2 ^ m) (hs : (mask.toNat + 1) * 4 < USize.size) :
    Core (zeros32 (mask.toNat + 1)) mask ks (fun _ => false) where
  pow := hp
  size := by simp
  lt := by simpa using hs
  inv := inv_congrS (inv_empty (by omega) (hsh_lt mask) _ _) (fun q _ => by unfold slotS; rw [read32_zeros _ _ hs]; rfl)

theorem kG_inj (hnd : ks.Nodup) {i j : Nat} (hi : i < ks.length) (hj : j < ks.length) (e : kG ks i = kG ks j) : i = j := by
  rw [kG_lt hi, kG_lt hj] at e
  exact hnd.getElem_inj.mp e

theorem rehash_ok (A : KeysAt keys ks) (hnd : ks.Nodup) (ng : USize) (hn : ng.toNat = ks.length) (hload : ks.length < mask.toNat + 1)
    (h32 : ks.length < 2 ^ 32) :
    ∀ (r : Nat) (g : USize) (slots : ByteArray), ks.length - g.toNat = r → g.toNat ≤ ks.length →
      Core slots mask ks (fun j => decide (j < g.toNat)) → Core (rehash keys g ng ng mask slots) mask ks fun _ => true := by
  intro r
  induction r with
  | zero =>
    intro g slots hr hg C
    unfold rehash
    rw [ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    exact ⟨C.pow, C.size, C.lt, inv_congrP C.inv (fun j hj => by simp; omega)⟩
  | succ r ih =>
    intro g slots hr hg C
    have hlt : g < ng := by rw [USize.lt_iff_toNat_lt]; omega
    have hg' : g.toNat < ks.length := by omega
    have hs := usize_toNat_succ g ng hlt
    unfold rehash
    rw [ite_eq_left hlt, ite_eq_right (by rw [beq_iff_eq]; intro e; subst e; omega)]
    have hkey : rd64 keys g = kG ks g.toNat := by rw [rd64_eq _ _ A.lt, A.key _ hg']
    simp only [hkey]
    apply ih _ _ (by omega) (by omega)
    have hv : (g + 1).toUInt32.toNat = g.toNat + 1 := by
      rw [USize.toNat_toUInt32, hs]; exact Nat.mod_eq_of_lt (by omega)
    have C' := C.index A g.toNat hg' (by simp) (fun j hj hP e => by
      have := kG_inj hnd hj hg' e
      simp at hP; omega) hload _ hv
    refine ⟨C'.pow, C'.size, C'.lt, inv_congrP C'.inv (fun j hj => ?_)⟩
    rw [hs]
    by_cases ej : j = g.toNat
    · simp [ej]
    · simp only [ej, ite_false, decide_eq_decide]; omega

/-- A chave nova no slot livre em que a sondagem parou. A sondagem leu as chaves de antes. -/
theorem Core.push {keys' : ByteArray} {k : UInt64} (C : Core slots mask ks fun _ => true) (A : KeysAt keys ks) (A' : KeysAt keys' (ks ++ [k]))
    (hnd : (ks ++ [k]).Nodup) (hload : ks.length + 1 < mask.toNat + 1) (v : UInt32) (hv : v.toNat = ks.length + 1) :
    Core (wr32 slots (probeF slots keys k mask) v) mask (ks ++ [k]) fun _ => true := by
  have hlen : (ks ++ [k]).length = ks.length + 1 := by simp
  have E := C.extend k
  have same : probeF slots keys k mask = probeF slots keys' k mask := by
    apply USize.toNat_inj.mp
    rw [C.probe_eq A, E.probe_eq A']
    have : ∀ (f q : Nat), q < mask.toNat + 1 → probeN (mask.toNat + 1) (slotS slots) (kG ks) k q f =
        probeN (mask.toNat + 1) (slotS slots) (kG (ks ++ [k])) k q f := by
      intro f
      induction f with
      | zero => intro q _; rfl
      | succ f ih =>
        intro q hq
        unfold probeN
        by_cases h0 : slotS slots q = 0
        · simp [h0]
        · rw [kG_append (C.inv.slot_ok q hq h0).1, ih _ (Nat.mod_lt _ (by omega))]
    exact this _ _ (hsh_lt _ _)
  have I := E.index A' ks.length (by omega) (by simp) (fun j hj hP e => by
    have := kG_inj hnd hj (by omega) e
    simp at hP; exact hP this) (by omega) _ hv
  rw [kG_concat, ← same] at I
  exact ⟨I.pow, I.size, I.lt, inv_congrP I.inv (fun j hj => by by_cases e : j = ks.length <;> simp [e])⟩

/-! ## A tabela -/

/-- `t` guarda as chaves `ks`; `Q k r` diz o que se sabe da linha `r` guardada com a chave `k`, e `N` limita o número de chaves. -/
structure TabOk (t : Tab) (ks : List UInt64) (Q : UInt64 → UInt32 → Prop) (N : Nat) : Prop where
  nodup : ks.Nodup
  ng : t.ng.toNat = ks.length
  keys : KeysAt t.keys ks
  core : Core t.slots t.mask ks fun _ => true
  load : ks.length * 2 ≤ t.mask.toNat + 1
  mask : t.mask.toNat + 1 ≤ 1024 ∨ t.mask.toNat + 1 ≤ 4 * N
  first : t.first.size * 2 = t.keys.size
  grow : t.keys.size ≤ 512 ∨ t.keys.size ≤ 16 * N + 512
  word : t.keys.size % 8 = 0
  row : ∀ j (h : j < ks.length), Q ks[j] (W32.read t.first j)

/-- Limites de `n` linhas para que nada passe de `USize`. -/
def Fits (N : Nat) : Prop := 16384 * (N + 256) < USize.size ∧ N < 2 ^ 31

instance (N : Nat) : Decidable (Fits N) := by unfold Fits; exact instDecidableAnd

theorem read64_append_left (a b : ByteArray) (j : Nat) (hs : (a ++ b).size < USize.size) (h : (j + 1) * 8 ≤ a.size) :
    W64.read (a ++ b) j = W64.read a j := by
  have hab := ByteArray.size_append (a := a) (b := b)
  unfold W64.read
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, hs⟩), dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  exact W64.uget_congr _ _ _ _ _ fun k hka hkb _ _ => ByteArray.getElem_append_left hkb

theorem read32_append_left (a b : ByteArray) (j : Nat) (hs : (a ++ b).size < USize.size) (h : (j + 1) * 4 ≤ a.size) :
    W32.read (a ++ b) j = W32.read a j := by
  have hab := ByteArray.size_append (a := a) (b := b)
  unfold W32.read
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, hs⟩), dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  exact W32.uget_congr _ _ _ _ _ fun k hka hkb _ _ => ByteArray.getElem_append_left hkb

theorem Fits.big {N : Nat} (h : Fits N) : 16384 * N + 4194304 < USize.size := by
  have h := h.1
  rw [Nat.mul_add] at h
  exact h

/-- A chave nova, com a linha dela, depois das outras. -/
theorem push_ok {t : Tab} {Q : UInt64 → UInt32 → Prop} {N : Nat} (T : TabOk t ks Q N) (hN : Fits N) (hks : ks.length < N) (k : UInt64) (r : UInt32) (hQ : Q k r) :
    let e := ensure t.keys t.first t.ng
    let keys := wr64 e.1 t.ng k
    let first := wr32 e.2 t.ng r
    KeysAt keys (ks ++ [k]) ∧ first.size * 2 = keys.size ∧ (keys.size ≤ 512 ∨ keys.size ≤ 16 * N + 512) ∧ keys.size % 8 = 0 ∧
      (∀ j (h : j < (ks ++ [k]).length), Q (ks ++ [k])[j] (W32.read first j)) ∧ (∀ j < ks.length, W64.read e.1 j = kG ks j) := by
  have hf := T.first
  have hw := T.word
  have hg := T.grow
  have hc := T.keys.cap
  have hl := T.keys.lt
  have hn := T.ng
  have h1 := hN.big
  have E : ∃ keys first, ensure t.keys t.first t.ng = (keys, first) ∧ first.size * 2 = keys.size ∧ (keys.size ≤ 512 ∨ keys.size ≤ 16 * N + 512) ∧
      keys.size % 8 = 0 ∧ (ks.length + 1) * 8 ≤ keys.size ∧ (∀ j < ks.length, W64.read keys j = kG ks j) ∧
      (∀ j < ks.length, W32.read first j = W32.read t.first j) := by
    unfold ensure
    have hu : (t.keys.usize / 8).toNat = t.keys.size / 8 := by
      rw [USize.toNat_div, show t.keys.usize.toNat = t.keys.size from toNat_ofNat_lt hl]; simp
    split
    · rename_i h
      rw [USize.lt_iff_toNat_lt, hu] at h
      exact ⟨_, _, rfl, hf, hg, hw, by omega, T.keys.key, fun _ _ => rfl⟩
    · rename_i h
      rw [USize.lt_iff_toNat_lt, hu] at h
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · simp only [ByteArray.size_append, size_zeros32, size_zeros64]; omega
      · simp only [ByteArray.size_append, size_zeros64]; omega
      · simp only [ByteArray.size_append, size_zeros64]; omega
      · simp only [ByteArray.size_append, size_zeros64]; omega
      · rw [read64_append_left _ _ _ (by simp only [ByteArray.size_append, size_zeros64]; omega) (by omega)]; exact T.keys.key j hj
      · rw [read32_append_left _ _ _ (by simp only [ByteArray.size_append, size_zeros32]; omega) (by omega)]
  obtain ⟨keys, first, e, e1, e2, e3, e4, e5, e6⟩ := E
  have hs : keys.size < USize.size := by omega
  simp only [e]
  refine ⟨⟨by simp; omega, by simpa using hs, fun j hj => ?_⟩, by simpa using e1, by simpa using e2, by simpa using e3, fun j hj => ?_, e5⟩
  · rw [wr64_eq _ _ _ hs, hn]
    by_cases ej : j = ks.length
    · subst ej; rw [W64.read_write_self _ _ _ e4 hs, kG_concat]
    · have : j < ks.length := by simp at hj; omega
      rw [W64.read_write_ne _ _ _ _ (Ne.symm ej), e5 j this, kG_append this]
  · rw [wr32_eq _ _ _ (by omega), hn]
    by_cases ej : j = ks.length
    · subst ej; rw [W32.read_write_self _ _ _ (by omega) (by omega)]; simpa using hQ
    · have : j < ks.length := by simp at hj; omega
      rw [W32.read_write_ne _ _ _ _ (Ne.symm ej), e6 j this, List.getElem_append_left this]
      exact T.row j this

theorem nodup_le {l U : List UInt64} (h : l.Nodup) (hs : ∀ x ∈ l, x ∈ U) : l.length ≤ U.length := h.length_le_of_subset hs

/-- **`fill` acrescenta as chaves das linhas lidas, e só elas.** -/
theorem fill_spec {n : Nat} (key : Fin n → UInt64) (mine : UInt64 → Bool) (row : USize → UInt32) (hi : USize) (hhi : hi.toNat ≤ n)
    {Q : UInt64 → UInt32 → Prop} {U : List UInt64} {N : Nat} (hN : Fits N) (hU : U.length ≤ N) (hkU : ∀ i, key i ∈ U)
    (hQ : ∀ (i : USize) (h : i.toNat < n), i < hi → Q (key ⟨i.toNat, h⟩) (row i)) :
    ∀ (r : Nat) (i : USize) (t : Tab) (ks : List UInt64), hi.toNat - i.toNat = r → TabOk t ks Q N → (∀ x ∈ ks, x ∈ U) →
      ∃ ks', TabOk (fill key mine row i hi hhi t.slots t.mask t.keys t.first t.ng) ks' Q N ∧ (∀ x ∈ ks, x ∈ ks') ∧
        (∀ j : Fin n, i.toNat ≤ j.val → j.val < hi.toNat → mine (key j) = true → key j ∈ ks') ∧
        (∀ x ∈ ks', x ∈ ks ∨ mine x = true ∧ ∃ j, key j = x) := by
  intro r
  induction r with
  | zero =>
    intro i t ks hr T hs
    unfold fill
    rw [dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    exact ⟨ks, T, fun _ h => h, fun j h1 h2 => by omega, fun _ h => .inl h⟩
  | succ r ih =>
    intro i t ks hr T hs
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hsu := usize_toNat_succ i hi hlt
    -- o que falta depois de tratar a linha `i`, com a tabela `t'`
    have go : ∀ (sl : ByteArray) (ma : USize) (ke fi : ByteArray) (ng : USize) (ks' : List UInt64), TabOk ⟨sl, ma, ke, fi, ng⟩ ks' Q N → (∀ x ∈ ks, x ∈ ks') → (mine (key ⟨i.toNat, hin⟩) = true → key ⟨i.toNat, hin⟩ ∈ ks') →
        (∀ x ∈ ks', x ∈ ks ∨ mine x = true ∧ ∃ j, key j = x) →
        ∃ ks'', TabOk (fill key mine row (i + 1) hi hhi sl ma ke fi ng) ks'' Q N ∧ (∀ x ∈ ks, x ∈ ks'') ∧
          (∀ j : Fin n, i.toNat ≤ j.val → j.val < hi.toNat → mine (key j) = true → key j ∈ ks'') ∧
          (∀ x ∈ ks'', x ∈ ks ∨ mine x = true ∧ ∃ j, key j = x) := by
      intro sl ma ke fi ng ks' T' h1 h2 h3
      obtain ⟨ks'', a, b, c, d⟩ := ih (i + 1) _ ks' (by omega) T' (fun x hx => by
        rcases h3 x hx with h | ⟨_, j, rfl⟩
        · exact hs x h
        · exact hkU j)
      refine ⟨ks'', a, fun x hx => b x (h1 x hx), fun j j1 j2 j3 => ?_, fun x hx => ?_⟩
      · by_cases e : j.val = i.toNat
        · have : j = ⟨i.toNat, hin⟩ := Fin.ext e
          subst this; exact b _ (h2 j3)
        · exact c j (by omega) j2 j3
      · rcases d x hx with h | h
        · exact h3 x h
        · exact .inr h
    unfold fill
    rw [dite_eq_left hlt]
    generalize hk : key ⟨i.toNat, hin⟩ = k at go
    by_cases hm : mine k = true
    · rw [ite_eq_left hm]
      by_cases hmem : k ∈ ks
      · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hmem
        have := T.core.found T.keys hj
        rw [e] at this
        rw [ite_eq_right (by rw [u32_beq_zero, decide_eq_true_eq]; show ¬ (rd32 t.slots (probeF t.slots t.keys k t.mask)).toNat = 0; omega)]
        exact go _ _ _ _ _ ks T (fun _ h => h) (fun _ => hmem) (fun _ h => .inl h)
      · have hne : ∀ j < ks.length, kG ks j ≠ k := fun j hj e => hmem (by rw [← e, kG_lt hj]; exact List.getElem_mem hj)
        obtain ⟨p0, p1⟩ := T.core.absent T.keys (k := k) (fun j hj _ => hne j hj)
        rw [ite_eq_left (by rw [u32_beq_zero, decide_eq_true_eq]; exact p0)]
        have hnd : (ks ++ [k]).Nodup := by
          rw [List.nodup_append]
          exact ⟨T.nodup, by simp, fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun e => hmem (e ▸ ha)⟩
        have hlen : (ks ++ [k]).length = ks.length + 1 := by simp
        have hN' : ks.length + 1 ≤ N := by
          rw [← hlen]
          refine Nat.le_trans (nodup_le hnd fun x hx => ?_) hU
          rcases List.mem_append.mp hx with h | h
          · exact hs x h
          · rw [List.mem_singleton.mp h, ← hk]; exact hkU _
        have Pu := push_ok T hN hN' k (row i) (by rw [← hk]; exact hQ i hin hlt)
        have hng := T.ng
        have f1 := hN.big
        have f2 := hN.2
        have hu := T.keys.lt
        have hc := T.keys.cap
        have ng' : (t.ng + 1).toNat = ks.length + 1 := by
          rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp [hng]
        generalize ensure t.keys t.first t.ng = e at Pu ⊢
        obtain ⟨kk, ff⟩ := e
        obtain ⟨A, a1, a2, a3, a4, a5⟩ := Pu
        simp only at A a1 a2 a3 a4 a5 ⊢
        have fin : ∀ (slots : ByteArray) (mask : USize), Core slots mask (ks ++ [k]) (fun _ => true) → (ks.length + 1) * 2 ≤ mask.toNat + 1 →
            (mask.toNat + 1 ≤ 1024 ∨ mask.toNat + 1 ≤ 4 * N) →
            TabOk ⟨slots, mask, wr64 kk t.ng k, wr32 ff t.ng (row i), t.ng + 1⟩ (ks ++ [k]) Q N := fun slots mask C l m =>
          ⟨hnd, by rw [hlen]; exact ng', A, C, by rw [hlen]; exact l, m, a1, a2, a3, a4⟩
        have done := fun sl ma ke fi ng (T' : TabOk ⟨sl, ma, ke, fi, ng⟩ (ks ++ [k]) Q N) => go sl ma ke fi ng (ks ++ [k]) T' (fun x h => List.mem_append_left _ h) (fun _ => by simp)
          (fun x hx => by
            rcases List.mem_append.mp hx with h | h
            · exact .inl h
            · rw [List.mem_singleton.mp h]; exact .inr ⟨hm, _, hk⟩)
        have hl := T.load
        have hma := T.mask
        have m2 : ((t.ng + 1) * 2).toNat = (ks.length + 1) * 2 := by
          rw [usize_toNat_mul_lt _ _ (by rw [ng']; simp; omega), ng']; simp
        have m1 : (t.mask + 1).toNat = t.mask.toNat + 1 := by
          rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp
        obtain ⟨m, hm⟩ := T.core.pow
        split
        · rename_i hb
          have hb : (ks.length + 1) * 2 > t.mask.toNat + 1 := by
            have := USize.lt_iff_toNat_lt.mp hb; rw [m1, m2] at this; exact this
          have mm : (t.mask * 2 + 1).toNat = t.mask.toNat * 2 + 1 := by
            have : (t.mask * 2).toNat = t.mask.toNat * 2 := by rw [usize_toNat_mul_lt _ _ (by simp; omega)]; simp
            rw [usize_toNat_add_lt _ _ (by rw [this]; simp; omega), this]; simp
          refine done _ _ _ _ _ (fin _ _ (rehash_ok A hnd _ (by rw [hlen]; exact ng') (by rw [hlen, mm]; omega) (by rw [hlen]; omega) _ 0 _ rfl (by simp) ?_)
            (by rw [mm]; omega) (by rw [mm]; omega))
          have Z := core_zeros (t.mask * 2 + 1) (ks ++ [k]) ⟨m + 1, by rw [mm, Nat.pow_succ]; omega⟩ (by rw [mm]; omega)
          exact ⟨Z.pow, Z.size, Z.lt, inv_congrP Z.inv (fun j hj => by simp)⟩
        · rename_i hb
          have hb : (ks.length + 1) * 2 ≤ t.mask.toNat + 1 := by
            have := mt USize.lt_iff_toNat_lt.mpr hb; rw [m1, m2] at this; omega
          refine done _ _ _ _ _ (fin _ _ ?_ hb hma)
          have hv : (t.ng + 1).toUInt32.toNat = ks.length + 1 := by
            rw [USize.toNat_toUInt32, ng']; exact Nat.mod_eq_of_lt (by omega)
          exact T.core.push T.keys A hnd (by omega) _ hv
    · rw [ite_eq_right hm]
      exact go _ _ _ _ _ ks T (fun _ h => h) (fun h => absurd h hm) (fun _ h => .inl h)

end Tabulean.GroupFind
