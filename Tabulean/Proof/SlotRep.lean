import Tabulean.Proof.AccRep
import Tabulean.Proof.HashInv

/-! # A tabela hash concreta segue o modelo abstrato

`SCore slots mask ks`: os slots de 32 bits indexam os grupos de chaves `ks` (`none` é a chave
nula, que não é indexada) segundo `HashInv.Inv`. Daí: `probe` acha o grupo da chave
(`probe_mem`) ou um slot livre (`probe_not_mem`), ocupar o slot livre mantém a invariante
(`SCore.insert`), e `rehash` reconstrói o índice numa tabela zerada (`rehash_spec`). -/

namespace Tabulean.GAggRep
open Raw GAgg HashInv

/-- Chave do grupo `j` (`none`: nula ou fora da lista). -/
def keyAt (ks : List (Option UInt64)) (j : Nat) : Option UInt64 := ks[j]?.join
def keyG (ks : List (Option UInt64)) (j : Nat) : UInt64 := (keyAt ks j).getD 0
def keyP (ks : List (Option UInt64)) (j : Nat) : Bool := (keyAt ks j).isSome
def slotS (slots : ByteArray) (q : Nat) : Nat := (W32.read slots q).toNat
def hsh (mask : USize) (k : UInt64) : Nat := ((Hash.mix k).toUSize &&& mask).toNat

theorem keyAt_lt {ks : List (Option UInt64)} {j : Nat} (h : j < ks.length) : keyAt ks j = ks[j] := by
  simp [keyAt, List.getElem?_eq_getElem h]

theorem keyAt_append_left {ks l : List (Option UInt64)} {j : Nat} (h : j < ks.length) :
    keyAt (ks ++ l) j = keyAt ks j := by
  simp [keyAt, List.getElem?_append_left h]

theorem keyAt_concat (ks : List (Option UInt64)) (k : Option UInt64) : keyAt (ks ++ [k]) ks.length = k := by
  simp [keyAt]

theorem mem_iff_keyAt {ks : List (Option UInt64)} {k : UInt64} :
    some k ∈ ks ↔ ∃ j < ks.length, keyAt ks j = some k := by
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    exact ⟨j, hj, by rw [keyAt_lt hj, e]⟩
  · rintro ⟨j, hj, e⟩
    rw [keyAt_lt hj] at e; rw [← e]; exact List.getElem_mem hj

theorem keyP_G {ks : List (Option UInt64)} {j : Nat} {k : UInt64} (hP : keyP ks j = true) (hG : keyG ks j = k) :
    keyAt ks j = some k := by
  unfold keyP at hP; unfold keyG at hG
  cases h : keyAt ks j with
  | none => rw [h] at hP; cases hP
  | some v => rw [h] at hG; simp at hG; rw [hG]

/-- `acc` tem as chaves de `ks` (o que a sondagem lê). -/
structure KeysIn (acc : ByteArray) (ks : List (Option UInt64)) : Prop where
  cap : ks.length * 40 ≤ acc.size
  lt : acc.size < USize.size
  key : ∀ j < ks.length, W64.read acc (j * 5) = keyG ks j

theorem Rep.keysIn {acc : ByteArray} {L : List (Option UInt64 × GAggSpec.Agg)} (R : Rep acc L)
    (hs : acc.size < USize.size) : KeysIn acc (L.map (·.1)) where
  cap := by simpa using R.cap
  lt := hs
  key := fun j hj => by
    have hj' : j < L.length := by simpa using hj
    rw [R.key j hj', keyG, keyAt_lt hj]; simp

theorem hsh_lt (mask : USize) (k : UInt64) : hsh mask k < mask.toNat + 1 := by
  unfold hsh; rw [USize.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right

theorem next_toNat (h mask : USize) (m : Nat) (hm : mask.toNat + 1 = 2 ^ m) (hh : h.toNat < mask.toNat + 1)
    (hlt : mask.toNat + 1 < USize.size) : ((h + 1) &&& mask).toNat = (h.toNat + 1) % (mask.toNat + 1) := by
  have e1 : (1 : USize).toNat = 1 := by simp
  have hmask : mask.toNat = 2 ^ m - 1 := by omega
  rw [USize.toNat_and, usize_toNat_add_lt _ _ (by rw [e1]; omega), e1, hm, hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- O slot `s > 0` aponta para a palavra-chave do grupo `s - 1`. -/
theorem slot_idx (acc : ByteArray) (s : UInt32) (h0 : s.toNat ≠ 0) (hc : s.toNat * 40 ≤ acc.size)
    (hs : acc.size < USize.size) :
    (s.toUSize - 1).toNat = s.toNat - 1 ∧ ((s.toUSize - 1) * 5).toNat = (s.toNat - 1) * 5 := by
  have e1 : (1 : USize).toNat = 1 := by simp
  have h1 : (s.toUSize - 1).toNat = s.toNat - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, e1, UInt32.toNat_toUSize]; omega), e1,
      UInt32.toNat_toUSize]
  refine ⟨h1, ?_⟩
  rw [idx0 acc _ (by rw [h1]; omega) hs, h1]

theorem u32_beq_zero (s : UInt32) : (s == 0) = decide (s.toNat = 0) := by
  by_cases h : s = 0
  · subst h; rfl
  · have : s.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp (by simpa using e))
    simp [h, this]

/-- A sondagem do kernel é a sondagem abstrata. -/
theorem probe_eq {slots acc : ByteArray} {mask : USize} {ks : List (Option UInt64)} (m : Nat)
    (hm : mask.toNat + 1 = 2 ^ m) (hsz : slots.size = (mask.toNat + 1) * 4) (hlt : slots.size < USize.size)
    (A : KeysIn acc ks) (hok : ∀ q < mask.toNat + 1, slotS slots q ≠ 0 → slotS slots q - 1 < ks.length) (k : UInt64) :
    ∀ (f : Nat) (h : USize), h.toNat < mask.toNat + 1 →
      (probe slots acc k h mask f).toNat = probeN (mask.toNat + 1) (slotS slots) (keyG ks) k h.toNat f := by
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
      have hc := A.cap
      have hi := slot_idx acc (rd32 slots h) (by rw [hr]; exact h0) (by rw [hr]; omega) A.lt
      have hkey : rd64 acc (((rd32 slots h).toUSize - 1) * 5) = keyG ks (slotS slots h.toNat - 1) := by
        rw [rd64_eq _ _ A.lt, hi.2, hr, A.key _ hj]
      simp only [h0, ite_false, hkey, beq_iff_eq]
      by_cases hk : keyG ks (slotS slots h.toNat - 1) = k
      · simp [hk]
      · simp only [hk, ite_false]
        have hn := next_toNat h mask m hm hh (by omega)
        rw [ih _ (by rw [hn]; exact Nat.mod_lt _ (by omega)), hn]

/-- Índice hash consistente com a lista de chaves `ks`, indexando os grupos de `P`. -/
structure SCoreP (slots : ByteArray) (mask : USize) (ks : List (Option UInt64)) (P : Nat → Bool) : Prop where
  pow : ∃ m, mask.toNat + 1 = 2 ^ m
  size : slots.size = (mask.toNat + 1) * 4
  lt : slots.size < USize.size
  inv : Inv (mask.toNat + 1) (slotS slots) (keyG ks) P (hsh mask) ks.length

abbrev SCore (slots : ByteArray) (mask : USize) (ks : List (Option UInt64)) : Prop :=
  SCoreP slots mask ks (keyP ks)

/-- A sondagem que o kernel faz (com `mask + 1` passos). -/
abbrev probeK (slots acc : ByteArray) (k : UInt64) (mask : USize) : USize :=
  probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1)

variable {slots acc : ByteArray} {mask : USize} {ks : List (Option UInt64)} {P : Nat → Bool}

theorem SCoreP.probeK_eq (C : SCoreP slots mask ks P) (A : KeysIn acc ks) (k : UInt64) :
    (probeK slots acc k mask).toNat =
      probeN (mask.toNat + 1) (slotS slots) (keyG ks) k (hsh mask k) (mask.toNat + 1) := by
  obtain ⟨m, hm⟩ := C.pow
  exact probe_eq m hm C.size C.lt A (fun q hq h => (C.inv.slot_ok q hq h).1) k _ _ (hsh_lt mask k)

/-- Chave presente: a sondagem dá o slot do seu grupo. -/
theorem probe_mem (C : SCore slots mask ks) (A : KeysIn acc ks) {k : UInt64} {j : Nat} (hj : j < ks.length)
    (hk : ks[j] = some k) : (rd32 slots (probeK slots acc k mask)).toNat = j + 1 := by
  rw [rd32_eq _ _ C.lt, C.probeK_eq A k]
  have hkj : keyAt ks j = some k := by rw [keyAt_lt hj, hk]
  have := probe_found C.inv j hj (by simp [keyP, hkj])
  rw [show keyG ks j = k by simp [keyG, hkj]] at this
  exact this

/-- Chave ausente: a sondagem dá um slot livre. -/
theorem probe_not_mem (C : SCoreP slots mask ks P) (A : KeysIn acc ks) {k : UInt64}
    (hk : ∀ j < ks.length, P j = true → keyG ks j ≠ k) :
    (rd32 slots (probeK slots acc k mask)).toNat = 0 ∧ (probeK slots acc k mask).toNat < mask.toNat + 1 := by
  obtain ⟨d, _, h1, h2, _⟩ := probe_absent C.inv k hk
  rw [rd32_eq _ _ C.lt, C.probeK_eq A k, h1]
  exact ⟨h2, Nat.mod_lt _ (by omega)⟩

theorem inv_congrP {M : Nat} {S : Nat → Nat} {G : Nat → UInt64} {P P' : Nat → Bool} {hash : UInt64 → Nat} {ng : Nat}
    (I : Inv M S G P hash ng) (h : ∀ j < ng, P' j = P j) : Inv M S G P' hash ng where
  hash_lt := I.hash_lt
  slot_ok := fun q hq hne => by have := I.slot_ok q hq hne; exact ⟨this.1, by rw [h _ this.1]; exact this.2⟩
  placed := fun j hj hP => I.placed j hj (by rw [← h j hj]; exact hP)
  inj := I.inj
  keys := fun j1 h1 j2 h2 p1 p2 e => I.keys j1 h1 j2 h2 (by rw [← h j1 h1]; exact p1) (by rw [← h j2 h2]; exact p2) e
  load := by rw [List.filter_congr (fun j hj => h j (List.mem_range.mp hj))]; exact I.load

theorem inv_congrS {M : Nat} {S S' : Nat → Nat} {G : Nat → UInt64} {P : Nat → Bool} {hash : UInt64 → Nat} {ng : Nat}
    (I : Inv M S G P hash ng) (h : ∀ q < M, S' q = S q) : Inv M S' G P hash ng where
  hash_lt := I.hash_lt
  slot_ok := fun q hq hne => by rw [h q hq] at hne ⊢; exact I.slot_ok q hq hne
  placed := fun j hj hP => by
    obtain ⟨d, hd, e, hp⟩ := I.placed j hj hP
    have hM := I.pos
    exact ⟨d, hd, by rw [h _ (Nat.mod_lt _ hM)]; exact e, fun d' hd' => by rw [h _ (Nat.mod_lt _ hM)]; exact hp d' hd'⟩
  inj := fun q1 h1 q2 h2 e hne => by rw [h _ h1, h _ h2] at e; rw [h _ h1] at hne; exact I.inj q1 h1 q2 h2 e hne
  keys := I.keys
  load := I.load

/-- Indexar o grupo `g` (ainda não indexado) no slot livre da sua chave. -/
theorem SCoreP.index (C : SCoreP slots mask ks P) (A : KeysIn acc ks) (g : Nat) (hg : g < ks.length)
    (hPg : P g = false) (hne : ∀ j < ks.length, P j = true → keyG ks j ≠ keyG ks g)
    (hload : ks.length < mask.toNat + 1) (v : UInt32) (hv : v.toNat = g + 1) :
    SCoreP (wr32 slots (probeK slots acc (keyG ks g) mask) v) mask ks (fun j => if j = g then true else P j) where
  pow := C.pow
  size := by rw [size_wr32]; exact C.size
  lt := by rw [size_wr32]; exact C.lt
  inv := by
    have I := C.inv.insert g hg hPg hne
      (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [List.length_range]; exact hload))
    have hp := (probe_not_mem C A hne).2
    simp only [← C.probeK_eq A (keyG ks g)] at I
    apply inv_congrS I
    intro q hq
    have hsz := C.size
    unfold slotS
    rw [wr32_eq _ _ _ C.lt]
    by_cases e : q = (probeK slots acc (keyG ks g) mask).toNat
    · rw [ite_eq_left e, e, W32.read_write_self _ _ _ (by omega) C.lt, hv]
    · rw [ite_eq_right e, W32.read_write_ne _ _ _ _ (Ne.symm e)]

/-- Acrescentar um grupo, por enquanto sem indexar. -/
theorem SCore.extend (C : SCore slots mask ks) (k : Option UInt64) :
    SCoreP slots mask (ks ++ [k]) (fun j => if j = ks.length then false else keyP ks j) where
  pow := C.pow
  size := C.size
  lt := C.lt
  inv := by
    rw [List.length_append, List.length_singleton]
    apply C.inv.extend
    · intro j hj; simp only [keyG, keyAt_append_left hj]
    · intro j hj; rw [ite_eq_right (by omega)]
    · simp

/-- Grupo da chave nula: entra na lista, não no índice. -/
theorem SCore.addNull (C : SCore slots mask ks) : SCore slots mask (ks ++ [none]) where
  pow := C.pow
  size := C.size
  lt := C.lt
  inv := by
    apply inv_congrP (C.extend none).inv
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases e : j = ks.length
    · subst e; simp [keyP, keyAt_concat]
    · simp only [e, ite_false, keyP, keyAt_append_left (show j < ks.length by omega)]

/-- Grupo novo de chave `k`: entra na lista e no slot onde a sondagem parou. A sondagem lê o
acumulador já com o grupo novo ou o antigo, tanto faz: os slots ainda não o apontam. -/
theorem SCore.insert (C : SCore slots mask ks) (A : KeysIn acc ks) {k : UInt64} (hk : some k ∉ ks)
    (hload : ks.length + 1 < mask.toNat + 1) (v : UInt32) (hv : v.toNat = ks.length + 1) :
    SCore (wr32 slots (probeK slots acc k mask) v) mask (ks ++ [some k]) where
  pow := C.pow
  size := by rw [size_wr32]; exact C.size
  lt := by rw [size_wr32]; exact C.lt
  inv := by
    have hne : ∀ j < ks.length, keyP ks j = true → keyG ks j ≠ k := fun j hj hP e =>
      hk (mem_iff_keyAt.mpr ⟨j, hj, keyP_G hP e⟩)
    have E := (C.extend (some k)).inv
    have hG : keyG (ks ++ [some k]) ks.length = k := by simp [keyG, keyAt_concat]
    have hlen : (ks ++ [some k]).length = ks.length + 1 := by simp
    have I := E.insert ks.length (by omega) (by simp) (by
      intro j hj hP
      rw [hG]
      by_cases e : j = ks.length
      · subst e; simp at hP
      · simp only [e, ite_false] at hP
        have hj' : j < ks.length := by omega
        have := hne j hj' hP
        simpa only [keyG, keyAt_append_left hj'] using this)
      (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [List.length_range, hlen]; exact hload))
    rw [hG] at I
    -- a sondagem não depende do grupo novo
    have hsame : ∀ (f q : Nat), q < mask.toNat + 1 →
        probeN (mask.toNat + 1) (slotS slots) (keyG (ks ++ [some k])) k q f =
          probeN (mask.toNat + 1) (slotS slots) (keyG ks) k q f := by
      intro f
      induction f with
      | zero => intro q _; rfl
      | succ f ih =>
        intro q hq
        unfold probeN
        by_cases h0 : slotS slots q = 0
        · simp [h0]
        · have := (C.inv.slot_ok q hq h0).1
          simp only [keyG, keyAt_append_left this] at ih ⊢
          rw [ih _ (Nat.mod_lt _ (by omega))]
          simp only [h0, ite_false]
          by_cases hk' : (keyAt ks (slotS slots q - 1)).getD 0 = k <;> simp only [hk', ite_true, ite_false]
    rw [hsame _ _ (hsh_lt mask k), ← C.probeK_eq A k] at I
    have hp := (probe_not_mem C A hne).2
    have hsz := C.size
    apply inv_congrP (inv_congrS I _)
    · intro j hj
      rw [hlen] at hj
      by_cases e : j = ks.length
      · subst e; simp [keyP, keyAt_concat]
      · simp only [e, ite_false, keyP, keyAt_append_left (show j < ks.length by omega)]
    · intro q hq
      unfold slotS
      rw [wr32_eq _ _ _ C.lt]
      by_cases e : q = (probeK slots acc k mask).toNat
      · rw [ite_eq_left e, e, W32.read_write_self _ _ _ (by omega) C.lt, hv]
      · rw [ite_eq_right e, W32.read_write_ne _ _ _ _ (Ne.symm e)]

theorem read32_zeros (k q : Nat) (hs : k * 4 < USize.size) : W32.read (zeros32 k) q = 0 := by
  by_cases hq : q < USize.size
  · have := rd32_zeros k (USize.ofNat q) hs
    rwa [rd32_eq _ _ (by simpa using hs), USize.toNat_ofNat_of_lt' hq] at this
  · unfold W32.read
    rw [dite_eq_right_of_eq_false (eq_false (by simp; omega))]

/-- Índice de uma tabela zerada: nada indexado. -/
theorem score_zeros (mask : USize) (ks : List (Option UInt64)) (hp : ∃ m, mask.toNat + 1 = 2 ^ m)
    (hs : (mask.toNat + 1) * 4 < USize.size) :
    SCoreP (zeros32 (mask.toNat + 1)) mask ks (fun _ => false) where
  pow := hp
  size := by simp
  lt := by simpa using hs
  inv := inv_congrS (inv_empty (by omega) (hsh_lt mask) _ _) (fun q _ => by
    unfold slotS; rw [read32_zeros _ _ hs]; rfl)

/-- `rehash` indexa os grupos `[g, ng)`, pulando o nulo. -/
theorem rehash_spec (A : KeysIn acc ks) (hnd : ks.Nodup) (ng skip : USize) (hn : ng.toNat = ks.length)
    (hskip : ∀ g < ks.length, g = skip.toNat ↔ keyAt ks g = none) (hload : ks.length < mask.toNat + 1)
    (h32 : ks.length < 2 ^ 32) :
    ∀ (r : Nat) (g : USize) (slots : ByteArray), ks.length - g.toNat = r → g.toNat ≤ ks.length →
      SCoreP slots mask ks (fun j => decide (j < g.toNat) && keyP ks j) →
      SCore (rehash acc g ng skip mask slots) mask ks := by
  intro r
  induction r with
  | zero =>
    intro g slots hr hg C
    unfold rehash
    rw [ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    exact ⟨C.pow, C.size, C.lt, inv_congrP C.inv (fun j hj => by simp; intro _; omega)⟩
  | succ r ih =>
    intro g slots hr hg C
    have hlt : g < ng := by rw [USize.lt_iff_toNat_lt]; omega
    have hg' : g.toNat < ks.length := by omega
    have hs := usize_toNat_succ g ng hlt
    unfold rehash
    rw [ite_eq_left hlt]
    have hsk : (g == skip) = true ↔ keyAt ks g.toNat = none := by
      rw [beq_iff_eq, ← USize.toNat_inj]; exact hskip _ hg'
    by_cases e : (g == skip) = true
    · rw [ite_eq_left e]
      apply ih _ _ (by omega) (by omega)
      refine ⟨C.pow, C.size, C.lt, inv_congrP C.inv (fun j hj => ?_)⟩
      by_cases ej : j = g.toNat
      · subst ej; simp [keyP, hsk.mp e]
      · rw [hs]; congr 1; simp only [decide_eq_decide]; omega
    · rw [ite_eq_right e]
      have hsome : keyP ks g.toNat = true := by
        unfold keyP; cases h : keyAt ks g.toNat with
        | none => exact absurd (hsk.mpr h) e
        | some _ => rfl
      have hkey : rd64 acc (g * 5) = keyG ks g.toNat := by
        have hc := A.cap
        rw [rd64_eq _ _ A.lt, idx0 acc g (by omega) A.lt, A.key _ hg']
      simp only [hkey]
      apply ih _ _ (by omega) (by omega)
      have hv : (g + 1).toUInt32.toNat = g.toNat + 1 := by
        rw [USize.toNat_toUInt32, hs]; exact Nat.mod_eq_of_lt (by omega)
      have C' := C.index A g.toNat hg' (by simp) (by
        intro j hj hP hG
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        have h1 := keyP_G hP.2 hG
        have h2 := keyP_G hsome rfl
        rw [← h2, keyAt_lt hj, keyAt_lt hg'] at h1
        have := List.pairwise_iff_getElem.mp hnd j g.toNat hj hg' hP.1
        exact this h1) hload _ hv
      refine ⟨C'.pow, C'.size, C'.lt, inv_congrP C'.inv (fun j hj => ?_)⟩
      by_cases ej : j = g.toNat
      · subst ej; simp [hs, hsome]
      · rw [hs]; simp only [ej, ite_false]; congr 1; simp only [decide_eq_decide]; omega

end Tabulean.GAggRep
