import Tabulean.Proof.FindTab
import Tabulean.Compute.KeyTab

/-! # `GroupFind.find` acha a chave de cada linha

`build_spec`: o número da chave de uma linha é menor que `ng`, e `first` guarda nesse número uma linha com a mesma chave. Logo números iguais
têm chaves iguais, e quem usa não precisa conferir. -/

namespace Tabulean.GroupFind
open Raw HashInv GAggRep

/-! ## Ler do meio de bytes juntados -/

theorem read64_shift (a b : ByteArray) (i j : Nat) (ha : a.size < USize.size) (hb : b.size < USize.size) (hi : (i + 1) * 8 ≤ a.size) (hj : (j + 1) * 8 ≤ b.size)
    (h : ∀ k (h : k < 8), a[i * 8 + k]'(by omega) = b[j * 8 + k]'(by omega)) : W64.read a i = W64.read b j := by
  unfold W64.read
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, ha⟩), dite_eq_left_of_eq_true (eq_true ⟨by omega, hb⟩)]
  have e1 : (USize.ofNat (i * 8)).toNat = i * 8 := toNat_ofNat_lt (by omega)
  have e2 : (USize.ofNat (j * 8)).toNat = j * 8 := toNat_ofNat_lt (by omega)
  unfold ByteArray.ugetUInt64LE
  simp only [e1, e2]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7]

theorem read32_shift (a b : ByteArray) (i j : Nat) (ha : a.size < USize.size) (hb : b.size < USize.size) (hi : (i + 1) * 4 ≤ a.size) (hj : (j + 1) * 4 ≤ b.size)
    (h : ∀ k (h : k < 4), a[i * 4 + k]'(by omega) = b[j * 4 + k]'(by omega)) : W32.read a i = W32.read b j := by
  unfold W32.read
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, ha⟩), dite_eq_left_of_eq_true (eq_true ⟨by omega, hb⟩)]
  have e1 : (USize.ofNat (i * 4)).toNat = i * 4 := toNat_ofNat_lt (by omega)
  have e2 : (USize.ofNat (j * 4)).toNat = j * 4 := toNat_ofNat_lt (by omega)
  unfold ByteArray.ugetUInt32LE
  simp only [e1, e2]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [Nat.add_zero, h0, h1, h2, h3]

/-- O que `join` faz com as chaves e as linhas: `g` bytes de `b` depois de `a`. -/
theorem copy_eq (a b : ByteArray) (g : Nat) : b.copySlice 0 a a.size g false = a ++ b.extract 0 g := by
  rw [ByteArray.copySlice_eq_append]; simp

theorem tail64 (a b : ByteArray) (m g j : Nat) (hm : a.size = m * 8) (hg : g * 8 ≤ b.size) (hj : j < g) (hb : b.size < USize.size) (hs : a.size + g * 8 < USize.size) :
    W64.read (a ++ b.extract 0 (g * 8)) (m + j) = W64.read b j := by
  have e : (a ++ b.extract 0 (g * 8)).size = a.size + g * 8 := by simp; omega
  refine read64_shift _ _ _ _ (by omega) hb (by omega) (by omega) fun k hk => ?_
  rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]
  congr 1; omega

theorem tail32 (a b : ByteArray) (m g j : Nat) (hm : a.size = m * 4) (hg : g * 4 ≤ b.size) (hj : j < g) (hb : b.size < USize.size) (hs : a.size + g * 4 < USize.size) :
    W32.read (a ++ b.extract 0 (g * 4)) (m + j) = W32.read b j := by
  have e : (a ++ b.extract 0 (g * 4)).size = a.size + g * 4 := by simp; omega
  refine read32_shift _ _ _ _ (by omega) hb (by omega) (by omega) fun k hk => ?_
  rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_extract]
  congr 1; omega

/-! ## A busca -/

/-- `look` acha a chave `j` da parte cujas posições começam em `o` e cujas chaves começam em `b`. -/
theorem look_hit {slots keys S : ByteArray} {mask o b : USize} {ks : List UInt64} (C : Core S mask ks fun _ => true)
    (hs : slots.size < USize.size) (hk : keys.size < USize.size) (ho : o.toNat + mask.toNat + 1 ≤ slots.size / 4) (hb : b.toNat + ks.length ≤ keys.size / 8)
    (h32 : b.toNat + ks.length < 2 ^ 32)
    (rs : ∀ q < mask.toNat + 1, W32.read slots (o.toNat + q) = W32.read S q) (rk : ∀ j < ks.length, W64.read keys (b.toNat + j) = kG ks j) (k : UInt64) (j : Nat) :
    ∀ (f : Nat) (h : USize) (d : Nat), h.toNat < mask.toNat + 1 → d < f → slotS S ((h.toNat + d) % (mask.toNat + 1)) = j + 1 → kG ks j = k → j < ks.length →
      (∀ d' < d, slotS S ((h.toNat + d') % (mask.toNat + 1)) ≠ 0 ∧ kG ks (slotS S ((h.toNat + d') % (mask.toNat + 1)) - 1) ≠ k) →
      (look slots keys k o b h mask f).toNat = b.toNat + j := by
  obtain ⟨m, hm⟩ := C.pow
  intro f
  induction f with
  | zero => intro h d _ hd; omega
  | succ f ih =>
    intro h d hh hd hS hG hj hpre
    have h0 : (h.toNat + 0) % (mask.toNat + 1) = h.toNat := by simpa using Nat.mod_eq_of_lt hh
    have hr : (rd32 slots (o + h)).toNat = slotS S h.toNat := by
      rw [rd32_eq _ _ hs, usize_toNat_add_lt _ _ (by omega), rs _ hh]; rfl
    have one : (1 : USize).toNat = 1 := by simp
    -- a posição de uma chave da parte
    have pos : slotS S h.toNat ≠ 0 → (b + (rd32 slots (o + h)).toUSize - 1).toNat = b.toNat + (slotS S h.toNat - 1) := fun hz => by
      have := (C.inv.slot_ok _ hh hz).1
      have e : (b + (rd32 slots (o + h)).toUSize).toNat = b.toNat + slotS S h.toNat := by
        rw [usize_toNat_add_lt _ _ (by rw [UInt32.toNat_toUSize, hr]; omega), UInt32.toNat_toUSize, hr]
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, one, e]; omega), e, one]; omega
    unfold look
    simp only [u32_beq_zero, hr, decide_eq_true_eq]
    have kk : slotS S h.toNat ≠ 0 → rd64 keys (b + (rd32 slots (o + h)).toUSize - 1) = kG ks (slotS S h.toNat - 1) := fun hz => by
      rw [rd64_eq _ _ hk, pos hz, rk _ (C.inv.slot_ok _ hh hz).1]
    cases d with
    | zero =>
      rw [h0] at hS
      have hz : slotS S h.toNat ≠ 0 := by omega
      rw [ite_eq_right hz, kk hz, hS, Nat.add_sub_cancel, hG, ite_eq_left (by simp), USize.toNat_toUInt32, pos hz, hS]
      exact Nat.mod_eq_of_lt (by omega)
    | succ e =>
      have hp := hpre 0 (by omega); rw [h0] at hp
      rw [ite_eq_right hp.1, kk hp.1, ite_eq_right (by rw [beq_iff_eq]; exact hp.2)]
      have hn := next_toNat h mask m hm hh (by have := C.lt; have := C.size; omega)
      refine ih _ e (by rw [hn]; exact Nat.mod_lt _ (by omega)) (by omega) ?_ hG hj fun d' hd' => ?_
      · rw [hn, step_mod]; exact hS
      · rw [hn, step_mod]; exact hpre (d' + 1) (by omega)

theorem look_found {slots keys S : ByteArray} {mask o b : USize} {ks : List UInt64} (C : Core S mask ks fun _ => true)
    (hs : slots.size < USize.size) (hk : keys.size < USize.size) (ho : o.toNat + mask.toNat + 1 ≤ slots.size / 4) (hb : b.toNat + ks.length ≤ keys.size / 8)
    (h32 : b.toNat + ks.length < 2 ^ 32)
    (rs : ∀ q < mask.toNat + 1, W32.read slots (o.toNat + q) = W32.read S q) (rk : ∀ j < ks.length, W64.read keys (b.toNat + j) = kG ks j) (j : Nat) (hj : j < ks.length) :
    (look slots keys (kG ks j) o b ((Hash.mix (kG ks j)).toUSize &&& mask) mask (mask.toNat + 1)).toNat = b.toNat + j := by
  have I := C.inv
  have hM := I.pos
  obtain ⟨d, hd, hSd, hpre⟩ := I.placed j hj rfl
  have hh := I.hash_lt (kG ks j)
  refine look_hit C hs hk ho hb h32 rs rk _ j _ _ d hh hd hSd rfl hj fun d' hd' => ⟨hpre d' hd', fun e => ?_⟩
  have hne := hpre d' hd'
  have ok := I.slot_ok _ (Nat.mod_lt _ hM) hne
  have := I.keys _ ok.1 j hj rfl rfl e
  have := I.inj _ (Nat.mod_lt _ hM) _ (Nat.mod_lt _ hM) (show _ = slotS S ((hsh mask (kG ks j) + d) % (mask.toNat + 1)) by rw [hSd]; omega) hne
  have := mod_inj _ _ _ _ hh (by omega) hd this
  omega

/-! ## As partes juntas -/

/-- A parte `t` de `F` é a tabela `T`, que tem as chaves `ks`. -/
structure PartOk (F : GroupFind) (t : Nat) (T : Tab) (ks : List UInt64) : Prop where
  core : Core T.slots T.mask ks fun _ => true
  mask : (W64.read F.mask t).toUSize = T.mask
  ho : (W64.read F.off t).toUSize.toNat + T.mask.toNat + 1 ≤ F.slots.size / 4
  hb : (W64.read F.base t).toUSize.toNat + ks.length ≤ F.ng
  slots : ∀ q < T.mask.toNat + 1, W32.read F.slots ((W64.read F.off t).toUSize.toNat + q) = W32.read T.slots q
  keys : ∀ j < ks.length, W64.read F.keys ((W64.read F.base t).toUSize.toNat + j) = kG ks j

/-- As chaves de todas as tabelas. -/
def allKeys (L : List (Tab × List UInt64)) : List UInt64 := (L.map (·.2)).flatten

theorem allKeys_append (L : List (Tab × List UInt64)) (t : Tab) (ks : List UInt64) : allKeys (L ++ [(t, ks)]) = allKeys L ++ ks := by simp [allKeys]

/-- `F` depois de juntar as tabelas de `L`, de `P`. -/
structure JoinOk (P : Nat) (F : GroupFind) (L : List (Tab × List UInt64)) (Q : UInt64 → UInt32 → Prop) : Prop where
  parts : F.parts = UInt64.ofNat P
  num : F.num = .empty
  ng : F.ng = (allKeys L).length
  so : F.off.size = P * 8
  sm : F.mask.size = P * 8
  sb : F.base.size = P * 8
  sk : F.keys.size = F.ng * 8
  sf : F.first.size = F.ng * 4
  ss : F.slots.size % 4 = 0
  part : ∀ t (h : t < L.length), PartOk F t L[t].1 L[t].2
  keys : KeysAt F.keys (allKeys L)
  row : ∀ g (h : g < (allKeys L).length), Q (allKeys L)[g] (W32.read F.first g)

/-- Um passo de `join`. -/
def joinStep (s : GroupFind × USize) (t : Tab) : GroupFind × USize :=
  let (⟨ng, parts, off, mask, base, slots, keys, first, num⟩, q) := s
  let o := (slots.size / 4).toUInt64
  let g := t.ng.toNat
  (⟨ng + g, parts, wr64 off q o, wr64 mask q (t.mask.toUInt64), wr64 base q (UInt64.ofNat ng),
    slots ++ t.slots, t.keys.copySlice 0 keys keys.size (g * 8) false, t.first.copySlice 0 first first.size (g * 4) false, num⟩, q + 1)

theorem toNat_usize64 {a : Nat} (h : a < USize.size) : (UInt64.ofNat a).toUSize.toNat = a := by
  have : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [UInt64.toNat_toUSize, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  exact Nat.mod_eq_of_lt h

theorem usize64 (a : USize) : a.toUInt64.toUSize = a := by simp

theorem joinStep_ok {P : Nat} {F : GroupFind} {L : List (Tab × List UInt64)} {Q : UInt64 → UInt32 → Prop} {N : Nat} {q : USize} (hP : P * 8 < USize.size) (J : JoinOk P F L Q)
    (hq : q.toNat = L.length) (hL : L.length < P) {t : Tab} {ks : List UInt64} (T : TabOk t ks Q N)
    (hs : F.slots.size + t.slots.size < USize.size) (hg : (F.ng + ks.length) * 8 < USize.size) :
    JoinOk P (joinStep (F, q) t).1 (L ++ [(t, ks)]) Q ∧ (joinStep (F, q) t).2.toNat = (L ++ [(t, ks)]).length ∧
      (joinStep (F, q) t).1.slots.size = F.slots.size + t.slots.size := by
  have hn := J.ng
  have hTk := T.keys.cap
  have hTl := T.keys.lt
  have hTf := T.first
  have hTs := T.core.size
  have hTn := T.ng
  have hsk := J.sk
  have hsf := J.sf
  have hss := J.ss
  have hso := J.so
  have hsm := J.sm
  have hsb := J.sb
  have hsz : ByteArray.size (F.slots ++ t.slots) = F.slots.size + t.slots.size := ByteArray.size_append
  have hk' : (F.keys ++ t.keys.extract 0 (ks.length * 8)).size = (F.ng + ks.length) * 8 := by simp; omega
  have hf' : (F.first ++ t.first.extract 0 (ks.length * 4)).size = (F.ng + ks.length) * 4 := by simp; omega
  have hu : F.slots.size / 4 < USize.size := by omega
  have oval : (F.slots.size / 4).toUInt64.toUSize.toNat = F.slots.size / 4 := toNat_usize64 hu
  have bval : (UInt64.ofNat F.ng).toUSize.toNat = F.ng := toNat_usize64 (by omega)
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9⟩ := F
  simp only at *
  unfold joinStep
  simp only [copy_eq, hTn]
  -- as posições de antes não mudam, e a nova fica no fim
  have old : ∀ (a : ByteArray) (v : UInt64) (t' : Nat), a.size = P * 8 → t' ≠ L.length → W64.read (wr64 a q v) t' = W64.read a t' := fun a v t' ha h => by
    rw [wr64_eq _ _ _ (by omega), hq]; exact W64.read_write_ne _ _ _ _ (Ne.symm h)
  have new : ∀ (a : ByteArray) (v : UInt64), a.size = P * 8 → W64.read (wr64 a q v) L.length = v := fun a v ha => by
    rw [wr64_eq _ _ _ (by omega), hq]; exact W64.read_write_self _ _ _ (by omega) (by omega)
  have kold : ∀ g < F1, W64.read (F7 ++ t.keys.extract 0 (ks.length * 8)) g = W64.read F7 g := fun g hg' =>
    read64_append_left _ _ _ (by omega) (by omega)
  have knew : ∀ j < ks.length, W64.read (F7 ++ t.keys.extract 0 (ks.length * 8)) (F1 + j) = kG ks j := fun j hj => by
    rw [tail64 _ _ _ _ _ (by omega) (by omega) hj hTl (by omega)]; exact T.keys.key j hj
  refine ⟨⟨J.parts, J.num, by rw [allKeys_append, List.length_append, ← hn], by simpa using hso, by simpa using hsm, by simpa using hsb, hk', hf',
    by rw [hsz]; omega, fun t' ht' => ?_, ⟨?_, by rw [hk']; omega, fun g hg' => ?_⟩, fun g hg' => ?_⟩, ?_, hsz⟩
  · rw [List.length_append, List.length_singleton] at ht'
    by_cases e : t' = L.length
    · subst e
      simp only [List.getElem_concat_length]
      refine ⟨T.core, ?_, ?_, ?_, fun x hx => ?_, fun j hj => ?_⟩
      · simp only [new F4 _ hsm]; exact usize64 _
      · simp only [new F3 _ hso, oval, hsz]; omega
      · simp only [new F5 _ hsb, bval]; omega
      · simp only [new F3 _ hso, oval]
        refine read32_shift _ _ _ _ (by omega) T.core.lt (by omega) (by omega) fun k hk => ?_
        rw [ByteArray.getElem_append_right (by omega)]
        congr 1; omega
      · simp only [new F5 _ hsb, bval]; exact knew j hj
    · have hl : t' < L.length := by omega
      rw [List.getElem_append_left hl]
      have H := J.part t' hl
      have h1 := H.mask; have h2 := H.ho; have h3 := H.hb; have h4 := H.slots; have h5 := H.keys
      simp only at h1 h2 h3 h4 h5
      refine ⟨H.core, ?_, ?_, ?_, fun x hx => ?_, fun j hj => ?_⟩
      · simp only [old F4 _ t' hsm e]; exact h1
      · simp only [old F3 _ t' hso e, hsz]; omega
      · simp only [old F5 _ t' hsb e]; omega
      · simp only [old F3 _ t' hso e]
        rw [read32_append_left _ _ _ (by omega) (by omega)]; exact h4 x hx
      · simp only [old F5 _ t' hsb e]
        rw [kold _ (by omega)]; exact h5 j hj
  · rw [allKeys_append, List.length_append, ← hn, hk']; exact Nat.le_refl _
  · rw [allKeys_append, List.length_append, ← hn] at hg'
    rw [allKeys_append]
    by_cases e : g < F1
    · rw [kold g e, kG_append (by omega)]; exact J.keys.key g (by omega)
    · have := knew (g - F1) (by omega)
      rw [show F1 + (g - F1) = g by omega] at this
      rw [this, kG_lt (by omega), kG_lt (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
      simp only [hn]
  · have hg'' := hg'
    rw [allKeys_append, List.length_append, ← hn] at hg''
    simp only [allKeys_append]
    by_cases e : g < F1
    · rw [List.getElem_append_left (by omega), read32_append_left _ _ _ (by omega) (by omega)]
      exact J.row g (by omega)
    · rw [List.getElem_append_right (by omega)]
      have := tail32 F8 t.first F1 ks.length (g - F1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show F1 + (g - F1) = g by omega] at this
      rw [this]
      simp only [← hn]
      exact T.row _ (by omega)
  · rw [List.length_append, List.length_singleton, ← hq]
    rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp

/-- Todas as tabelas de `L` estão certas. -/
def AllOk (L : List (Tab × List UInt64)) (Q : UInt64 → UInt32 → Prop) (N : Nat) : Prop := ∀ x ∈ L, TabOk x.1 x.2 Q N

theorem slots_le {t : Tab} {ks : List UInt64} {Q : UInt64 → UInt32 → Prop} {N : Nat} (T : TabOk t ks Q N) : t.slots.size ≤ 16 * N + 4096 := by
  have := T.core.size; have := T.mask; omega

theorem join_ok {L : List (Tab × List UInt64)} {Q : UInt64 → UInt32 → Prop} {N : Nat} (hL : AllOk L Q N) (hN : Fits N) (hP : L.length ≤ 256) (hk : (allKeys L).length ≤ N) :
    JoinOk L.length (join (L.map (·.1)).toArray) L Q ∧ (join (L.map (·.1)).toArray).slots.size < USize.size := by
  have big := hN.big
  have key : ∀ (R M : List (Tab × List UInt64)) (s : GroupFind × USize), AllOk R Q N → JoinOk L.length s.1 M Q → s.2.toNat = M.length → M.length + R.length = L.length →
      s.1.slots.size ≤ M.length * (16 * N + 4096) → (allKeys (M ++ R)).length ≤ N →
      JoinOk L.length ((R.map (·.1)).foldl joinStep s).1 (M ++ R) Q ∧ ((R.map (·.1)).foldl joinStep s).1.slots.size ≤ L.length * (16 * N + 4096) := by
    intro R
    induction R with
    | nil => intro M s _ J _ hl hs _; rw [← hl]; exact ⟨by simpa [← hl] using J, by simpa using hs⟩
    | cons x R ih =>
      intro M s hR J hq hl hs hk
      obtain ⟨t, ks⟩ := x
      obtain ⟨F, q⟩ := s
      have T := hR _ (List.mem_cons_self ..)
      have st := slots_le T
      simp only at T st hs hq
      rw [List.length_cons] at hl
      have hkk : (allKeys M).length + ks.length ≤ N := by
        refine Nat.le_trans ?_ hk
        rw [show M ++ (t, ks) :: R = (M ++ [(t, ks)]) ++ R by simp]
        unfold allKeys; simp only [List.map_append, List.flatten_append, List.length_append]
        simp
      have hm : M.length * (16 * N + 4096) ≤ 255 * (16 * N + 4096) := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨J', q', s'⟩ := joinStep_ok (by omega) J hq (by omega) T (by show F.slots.size + _ < _; omega) (by rw [J.ng]; omega)
      have := ih (M ++ [(t, ks)]) (joinStep (F, q) t) (fun x hx => hR x (List.mem_cons_of_mem _ hx)) J' q' (by simp; omega)
        (by rw [s', List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; show F.slots.size + _ ≤ _; omega) (by simpa using hk)
      simpa using this
  have h0 := key L [] (⟨0, UInt64.ofNat L.length, zeros64 L.length, zeros64 L.length, zeros64 L.length, .empty, .empty, .empty, .empty⟩, 0) hL
    ⟨rfl, rfl, rfl, by simp, by simp, by simp, rfl, rfl, rfl, fun t h => by simp at h, ⟨by simp [allKeys], by simp; omega, fun j h => by simp [allKeys] at h⟩,
      fun g h => by simp [allKeys] at h⟩ (by simp) (by simp) (by simp) (by simpa using hk)
  rw [List.nil_append] at h0
  unfold join
  simp only [List.size_toArray, List.length_map, List.foldl_toArray']
  refine ⟨h0.1, Nat.lt_of_le_of_lt h0.2 ?_⟩
  have : L.length * (16 * N + 4096) ≤ 256 * (16 * N + 4096) := Nat.mul_le_mul_right _ hP
  omega

/-! ## A parte de cada chave -/

theorem part_lt {P : Nat} (hP : 0 < P) (h : P ≤ 256) (k : UInt64) : (part (UInt64.ofNat P) k).toNat < P := by
  unfold part
  generalize ((k ^^^ (k >>> 32)) * 0xD6E8FEB86659FD93) = x
  have := x.toNat_lt
  have e : (UInt64.ofNat P).toNat = P := UInt64.toNat_ofNat_of_lt' (by show P < 2 ^ 64; omega)
  have h1 : (x >>> 32).toNat < 2 ^ 32 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, e]
  generalize (x >>> 32).toNat = y at h1
  have h2 : y * P ≤ (2 ^ 32 - 1) * P := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mod_eq_of_lt (by omega)]
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-- **Sem renumerar, `find` acha a posição da chave na lista de todas.** -/
theorem find_join {F : GroupFind} {L : List (Tab × List UInt64)} {Q : UInt64 → UInt32 → Prop} {N : Nat} (hN : Fits N) (hP : L.length ≤ 256)
    (hk : (allKeys L).length ≤ N) (J : JoinOk L.length F L Q) (hsl : F.slots.size < USize.size) {k : UInt64}
    (hm : ∀ t (h : t < L.length), (part (UInt64.ofNat L.length) k).toNat = t → k ∈ L[t].2) (h0 : 0 < L.length) :
    (F.find k).toNat < F.ng ∧ W64.read F.keys (F.find k).toNat = k := by
  have big := hN.big
  have big2 := hN.2
  have ht := part_lt h0 hP k
  have hn := J.ng
  have H := J.part _ ht
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hm _ ht rfl)
  rw [← kG_lt hj] at e
  have tu : (part F.parts k).toUSize.toNat = (part (UInt64.ofNat L.length) k).toNat := by
    rw [J.parts, UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have hb := H.hb
  have so := J.so; have sm := J.sm; have sb := J.sb; have sk := J.sk
  have g : (F.find k).toNat = (W64.read F.base (part (UInt64.ofNat L.length) k).toNat).toUSize.toNat + j := by
    unfold find
    simp only [J.num, show ByteArray.empty.isEmpty = true from rfl, ite_true]
    rw [rd64_eq F.mask _ (by omega), rd64_eq F.off _ (by omega), rd64_eq F.base _ (by omega), tu, H.mask]
    have := look_found H.core hsl (by omega) H.ho (by omega) (by omega) H.slots H.keys j hj
    rwa [e] at this
  rw [g]
  exact ⟨by omega, by rw [H.keys j hj, e]⟩

/-! ## Os grupos na ordem das linhas -/

section
variable {n G : Nat} {first : ByteArray}

/-- As primeiras linhas dos `G` grupos: menores que `n`, uma por grupo. -/
structure Firsts (first : ByteArray) (n G : Nat) : Prop where
  size : first.size = G * 4
  n_lt : n * 4 < USize.size
  g_lt : G < 2 ^ 31
  g_le : G ≤ n
  n32 : n < 2 ^ 31
  lt : ∀ g < G, (W32.read first g).toNat < n
  inj : ∀ g < G, ∀ g' < G, (W32.read first g).toNat = (W32.read first g').toNat → g = g'

theorem mark_spec (Fi : Firsts first n G) (ng : USize) (hng : ng.toNat = G) :
    ∀ (r : Nat) (g : USize) (own : ByteArray), G - g.toNat = r → own.size = n * 4 →
      (mark first g ng own).size = n * 4 ∧ (∀ j, g.toNat ≤ j → j < G → (W32.read (mark first g ng own) (W32.read first j).toNat).toNat = j + 1) ∧
        (∀ i, (∀ j, g.toNat ≤ j → j < G → (W32.read first j).toNat ≠ i) → W32.read (mark first g ng own) i = W32.read own i) := by
  have f1 := Fi.size; have f2 := Fi.n_lt; have f3 := Fi.g_lt; have f4 := Fi.g_le
  intro r
  induction r with
  | zero =>
    intro g own hr hs
    unfold mark
    rw [dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    exact ⟨hs, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ r ih =>
    intro g own hr hs
    have hlt : g < ng := by rw [USize.lt_iff_toNat_lt]; omega
    have hsu := usize_toNat_succ g ng hlt
    unfold mark
    rw [dite_eq_left hlt]
    have hv : (g + 1).toUInt32.toNat = g.toNat + 1 := by rw [USize.toNat_toUInt32, hsu]; exact Nat.mod_eq_of_lt (by omega)
    have hf : (rd32 first g).toUSize.toNat = (W32.read first g.toNat).toNat := by rw [rd32_eq _ _ (by omega), UInt32.toNat_toUSize]
    obtain ⟨a, b, c⟩ := ih (g + 1) (wr32 own (rd32 first g).toUSize (g + 1).toUInt32) (by omega) (by simpa using hs)
    have hl := Fi.lt g.toNat (by omega)
    refine ⟨a, fun j h1 h2 => ?_, fun i hi => ?_⟩
    · by_cases e : j = g.toNat
      · subst e
        rw [c _ (fun j' h1' h2' e' => by have := Fi.inj _ h2' _ h2 e'; omega), wr32_eq _ _ _ (by omega), hf, W32.read_write_self _ _ _ (by omega) (by omega), hv]
      · exact b j (by omega) h2
    · rw [c i (fun j h1 h2 => hi j (by omega) h2), wr32_eq _ _ _ (by omega), hf, W32.read_write_ne _ _ _ _ (hi _ (Nat.le_refl _) (by omega))]

/-- O que `renum` já fez quando chega à linha `i`: numerou os grupos `vis`, na ordem. -/
structure Ren (first : ByteArray) (n G : Nat) (i : Nat) (k : USize) (num out : ByteArray) (vis : List Nat) : Prop where
  sn : num.size = G * 4
  so : out.size = G * 4
  k_eq : k.toNat = vis.length
  nodup : vis.Nodup
  mem : ∀ g ∈ vis, g < G ∧ (W32.read first g).toNat < i
  all : ∀ g < G, (W32.read first g).toNat < i → g ∈ vis
  at_ : ∀ p (h : p < vis.length), (W32.read num vis[p]).toNat = p ∧ (W32.read out p).toNat = (W32.read first vis[p]).toNat

theorem renum_spec (Fi : Firsts first n G) (own : ByteArray) (hs : own.size = n * 4)
    (ho : ∀ i < n, (W32.read own i).toNat = 0 ∧ (∀ g < G, (W32.read first g).toNat ≠ i) ∨ ∃ g < G, (W32.read first g).toNat = i ∧ (W32.read own i).toNat = g + 1)
    (hi : USize) (hn : hi.toNat = n) :
    ∀ (r : Nat) (i k : USize) (num out : ByteArray) (vis : List Nat), n - i.toNat = r → i.toNat ≤ n → Ren first n G i.toNat k num out vis →
      ∃ vis' k', Ren first n G n k' (renum own i hi k num out).1 (renum own i hi k num out).2 vis' := by
  have f1 := Fi.size; have f2 := Fi.n_lt; have f3 := Fi.g_lt; have f4 := Fi.g_le; have f5 := Fi.n32
  intro r
  induction r with
  | zero =>
    intro i k num out vis hr hin R
    unfold renum
    rw [dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)]
    rw [show i.toNat = n by omega] at R
    exact ⟨vis, k, R⟩
  | succ r ih =>
    intro i k num out vis hr hin R
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hsu := usize_toNat_succ i hi hlt
    have hrd : rd32 own i = W32.read own i.toNat := rd32_eq _ _ (by omega)
    unfold renum
    rw [dite_eq_left hlt]
    simp only [hrd, u32_beq_zero, decide_eq_true_eq]
    rcases ho i.toNat (by omega) with ⟨h0, hno⟩ | ⟨g, hg, hfg, hog⟩
    · rw [ite_eq_left h0]
      refine ih (i + 1) k num out vis (by omega) (by omega) ⟨R.sn, R.so, R.k_eq, R.nodup, fun g hg => ?_, fun g hg h => ?_, R.at_⟩
      · have := R.mem g hg; exact ⟨this.1, by omega⟩
      · exact R.all g hg (by have := hno g hg; omega)
    · rw [ite_eq_right (by omega)]
      have hnew : g ∉ vis := fun h => by have := (R.mem g h).2; omega
      have hnd : (g :: vis).Nodup := List.nodup_cons.mpr ⟨hnew, R.nodup⟩
      have hle : vis.length + 1 ≤ G := by
        have := hnd.length_le_of_subset (l₂ := List.range G) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_range.mpr hg
          · exact List.mem_range.mpr (R.mem x hx).1)
        simpa using this
      have sn := R.sn; have so := R.so; have kq := R.k_eq
      have hv : (W32.read own i.toNat - 1).toUSize.toNat = g := by
        rw [UInt32.toNat_toUSize, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
      have hk32 : k.toUInt32.toNat = vis.length := by rw [USize.toNat_toUInt32, kq]; exact Nat.mod_eq_of_lt (by omega)
      have hi32 : i.toUInt32.toNat = i.toNat := by rw [USize.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
      refine ih (i + 1) (k + 1) _ _ (vis ++ [g]) (by omega) (by omega) ⟨by simpa using sn, by simpa using so, ?_, ?_, fun x hx => ?_, fun x hx h => ?_, fun p hp => ?_⟩
      · rw [usize_toNat_add_lt _ _ (by simp; omega)]; simp [kq]
      · rw [List.nodup_append]
        exact ⟨R.nodup, by simp, fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun e => hnew (e ▸ ha)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · have := R.mem x hx; exact ⟨this.1, by omega⟩
        · rw [List.mem_singleton.mp hx]; exact ⟨hg, by omega⟩
      · by_cases e : x = g
        · simp [e]
        · refine List.mem_append_left _ (R.all x hx ?_)
          have : (W32.read first x).toNat ≠ i.toNat := fun e' => e (Fi.inj x hx g hg (by omega))
          omega
      · rw [wr32_eq _ _ _ (by omega), wr32_eq _ _ _ (by omega), hv, kq]
        by_cases e : p = vis.length
        · subst e
          simp only [List.getElem_concat_length]
          rw [W32.read_write_self _ _ _ (by omega) (by omega), W32.read_write_self _ _ _ (by omega) (by omega), hk32, hi32]
          exact ⟨rfl, hfg.symm⟩
        · have hp' : p < vis.length := by simp at hp; omega
          rw [List.getElem_append_left hp']
          have hne : g ≠ vis[p] := fun e => hnew (e ▸ List.getElem_mem hp')
          rw [W32.read_write_ne _ _ _ _ hne, W32.read_write_ne _ _ _ _ (Ne.symm e)]
          exact R.at_ p hp'

/-- **Renumerar troca os números sem misturar grupos**: o número novo de `g` guarda a primeira linha de `g`. -/
theorem inOrder_spec {F : GroupFind} (Fi : Firsts F.first n F.ng) :
    (inOrder F n).num.size = F.ng * 4 ∧ (inOrder F n).first.size = F.ng * 4 ∧ ∀ g < F.ng, (W32.read (inOrder F n).num g).toNat < F.ng ∧
      (W32.read (inOrder F n).first (W32.read (inOrder F n).num g).toNat).toNat = (W32.read F.first g).toNat := by
  have f1 := Fi.size; have f2 := Fi.n_lt; have f3 := Fi.g_lt; have f4 := Fi.g_le; have f5 := Fi.n32
  have hng : (USize.ofNat F.ng).toNat = F.ng := toNat_ofNat_lt (by omega)
  have hn : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  obtain ⟨m1, m2, m3⟩ := mark_spec Fi _ hng _ 0 (zeros32 n) rfl (by simp)
  have z : (0 : USize).toNat = 0 := by simp
  obtain ⟨vis, k, R⟩ := renum_spec Fi _ m1 (fun i _ => by
    by_cases h : ∃ g < F.ng, (W32.read F.first g).toNat = i
    · obtain ⟨g, hg, e⟩ := h
      exact .inr ⟨g, hg, e, by rw [← e]; exact m2 g (by omega) hg⟩
    · refine .inl ⟨?_, fun g hg e => h ⟨g, hg, e⟩⟩
      rw [m3 i (fun g _ hg e => h ⟨g, hg, e⟩), read32_zeros _ _ f2]; rfl) _ hn _ 0 0 (zeros32 F.ng) (zeros32 F.ng) [] rfl (by omega)
    ⟨by simp, by simp, by simp, by simp, fun g h => (by cases h), fun g _ h => (by omega), fun p h => (by cases h)⟩
  refine ⟨R.sn, R.so, fun g hg => ?_⟩
  obtain ⟨p, hp, e⟩ := List.getElem_of_mem (R.all g hg (Fi.lt g hg))
  have := R.at_ p hp
  rw [e] at this
  have hl : vis.length ≤ F.ng := by
    have := R.nodup.length_le_of_subset (l₂ := List.range F.ng) (fun x hx => List.mem_range.mpr (R.mem x hx).1)
    simpa using this
  show (W32.read (renum _ _ _ _ _ _).1 g).toNat < _ ∧ (W32.read (renum _ _ _ _ _ _).2 (W32.read (renum _ _ _ _ _ _).1 g).toNat).toNat = _
  rw [this.1]
  exact ⟨by omega, this.2⟩

end

/-! ## As três formas de `build` -/

section
variable {n : Nat} (key : Fin n → UInt64)

/-- A linha guardada com uma chave tem essa chave. -/
def RowOf (k : UInt64) (r : UInt32) : Prop := ∃ i : Fin n, r.toNat = i.val ∧ key i = k

theorem empty_ok (Q : UInt64 → UInt32 → Prop) {N : Nat} (hN : Fits N) :
    TabOk { slots := zeros32 1024, mask := 1023, keys := zeros64 64, first := zeros32 64, ng := 0 } [] Q N := by
  have big := hN.big
  have hm : (1023 : USize).toNat = 1023 := by
    rw [show (1023 : USize) = USize.ofNat 1023 from rfl]; exact toNat_ofNat_lt (by omega)
  have C := core_zeros 1023 [] ⟨10, by rw [hm]⟩ (by rw [hm]; omega)
  rw [hm] at C
  exact ⟨by simp, by simp, ⟨by simp, by simp; omega, fun j h => by simp at h⟩, ⟨C.pow, C.size, C.lt, inv_congrP C.inv (fun j h => by simp at h)⟩, by simp, .inl (by rw [hm]; exact Nat.le_refl _),
    by simp, .inl (by simp), by simp, fun j h => by simp at h⟩

theorem rows_ok (hN : Fits n) (mine : UInt64 → Bool) (lo hi : Nat) (hh : hi ≤ n) (hl : lo ≤ n) :
    ∃ ks, TabOk (rows key mine lo hi) ks (RowOf key) n ∧ (∀ j : Fin n, lo ≤ j.val → j.val < hi → mine (key j) = true → key j ∈ ks) ∧
      (∀ x ∈ ks, mine x = true ∧ ∃ j, key j = x) := by
  have big := hN.big
  have big2 := hN.2
  have u1 : (USize.ofNat hi).toNat = hi := toNat_ofNat_lt (by omega)
  have u2 : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  unfold rows
  simp only
  rw [dite_eq_left (by omega)]
  obtain ⟨ks, a, _, c, d⟩ := fill_spec key mine (·.toUInt32) (USize.ofNat hi) (by omega) (Q := RowOf key) (U := List.ofFn key) hN (by simp) (fun i => List.mem_ofFn.mpr ⟨i, rfl⟩)
    (fun i h _ => ⟨⟨i.toNat, h⟩, by simp only [USize.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega), rfl⟩) _ (USize.ofNat lo) _ [] rfl (empty_ok _ hN) (fun x h => by cases h)
  exact ⟨ks, a, fun j h1 h2 => c j (by omega) (by omega), fun x hx => by rcases d x hx with h | h; cases h; exact h⟩

theorem merge_ok (hN : Fits n) {a b : Tab} {ka kb : List UInt64} (A : TabOk a ka (RowOf key) n) (B : TabOk b kb (RowOf key) n)
    (ha : ∀ x ∈ ka, ∃ j, key j = x) (hb : ∀ x ∈ kb, ∃ j, key j = x) :
    ∃ ks, TabOk (merge a b) ks (RowOf key) n ∧ (∀ x ∈ ka, x ∈ ks) ∧ (∀ x ∈ kb, x ∈ ks) ∧ (∀ x ∈ ks, ∃ j, key j = x) := by
  have big := hN.big
  have hng := B.ng
  have hcap := B.keys.cap
  have hlt := B.keys.lt
  have hf := B.first
  have hk : ∀ j : Fin b.ng.toNat, rd64 b.keys (USize.ofNat j.val) = kb[j.val]'(by have := j.isLt; omega) := fun j => by
    have := j.isLt
    rw [rd64_eq _ _ hlt, toNat_ofNat_lt (by omega), B.keys.key _ (by omega), kG_lt]
  have mem : ∀ x : UInt64, (∃ j, key j = x) → x ∈ List.ofFn key := fun x h => List.mem_ofFn.mpr h
  obtain ⟨ks, p, q, r, s⟩ := fill_spec (n := b.ng.toNat) (fun j => rd64 b.keys (USize.ofNat j.val)) (fun _ => true) (fun j => rd32 b.first j) b.ng (Nat.le_refl _)
    (Q := RowOf key) (U := List.ofFn key) hN (by simp) (fun j => by rw [hk]; exact mem _ (hb _ (List.getElem_mem _)))
    (fun j h _ => by
      have e := hk ⟨j.toNat, h⟩
      simp only at e ⊢
      rw [rd32_eq _ _ (by omega), e]
      exact B.row j.toNat (by omega)) _ 0 a ka rfl A (fun x h => mem x (ha x h))
  refine ⟨ks, p, q, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
    have := r ⟨j, by omega⟩ (by simp) (by show j < _; omega) rfl
    rwa [hk, e] at this
  · rcases s x hx with h | ⟨_, j, e⟩
    · exact ha x h
    · rw [← e, hk]; exact hb _ (List.getElem_mem _)

/-- **O número da chave de cada linha**: é menor que `ng`, e `first` guarda nele uma linha com a mesma chave. -/
def Good (F : GroupFind) : Prop :=
  F.ng ≤ n ∧ F.first.size = F.ng * 4 ∧ ∀ i : Fin n, (F.find (key i)).toNat < F.ng ∧ RowOf key (key i) (W32.read F.first (F.find (key i)).toNat)

theorem good_join (hN : Fits n) {L : List (Tab × List UInt64)} (hL : AllOk L (RowOf key) n) (hP : L.length ≤ 256) (h0 : 0 < L.length)
    (hnd : (allKeys L).Nodup) (hs : ∀ x ∈ allKeys L, ∃ j, key j = x)
    (hm : ∀ i t (h : t < L.length), (part (UInt64.ofNat L.length) (key i)).toNat = t → key i ∈ L[t].2) :
    Good key (join (L.map (·.1)).toArray) ∧ Good key (inOrder (join (L.map (·.1)).toArray) n) := by
  have big := hN.big
  have big2 := hN.2
  have hk : (allKeys L).length ≤ n := by
    have := nodup_le (U := List.ofFn key) hnd (fun x hx => List.mem_ofFn.mpr (hs x hx))
    simpa using this
  obtain ⟨J, hsl⟩ := join_ok hL hN hP hk
  generalize join (L.map (·.1)).toArray = F at J hsl
  have hng := J.ng
  have hsf := J.sf
  have row : ∀ g (h : g < F.ng), ∃ i : Fin n, (W32.read F.first g).toNat = i.val ∧ key i = W64.read F.keys g := fun g h => by
    rw [J.keys.key g (by omega), kG_lt (by omega)]; exact J.row g (by omega)
  have fnd := fun i => find_join hN hP hk J hsl (k := key i) (hm i) h0
  refine ⟨⟨by omega, hsf, fun i => ⟨(fnd i).1, ?_⟩⟩, ?_⟩
  · have := row _ (fnd i).1; rw [(fnd i).2] at this; exact this
  have Fi : Firsts F.first n F.ng := ⟨hsf, by omega, by omega, by omega, big2, fun g hg => by obtain ⟨i, e, _⟩ := row g hg; omega, fun g hg g' hg' e => by
    obtain ⟨i, e1, e2⟩ := row g hg
    obtain ⟨i', e1', e2'⟩ := row g' hg'
    have : i = i' := Fin.ext (by omega)
    subst this
    rw [J.keys.key g (by omega)] at e2
    rw [J.keys.key g' (by omega)] at e2'
    exact kG_inj hnd (by omega) (by omega) (e2.symm.trans e2')⟩
  obtain ⟨s1, s2, s3⟩ := inOrder_spec Fi
  refine ⟨show F.ng ≤ n by omega, s2, fun i => ?_⟩
  have hf : ((inOrder F n).find (key i)) = W32.read (inOrder F n).num (F.find (key i)).toNat := by
    have e : F.find (key i) = look F.slots F.keys (key i) (rd64 F.off (part F.parts (key i)).toUSize).toUSize (rd64 F.base (part F.parts (key i)).toUSize).toUSize
        ((Hash.mix (key i)).toUSize &&& (rd64 F.mask (part F.parts (key i)).toUSize).toUSize) (rd64 F.mask (part F.parts (key i)).toUSize).toUSize
        ((rd64 F.mask (part F.parts (key i)).toUSize).toUSize.toNat + 1) := by
      unfold find; simp only [J.num, show ByteArray.empty.isEmpty = true from rfl, ite_true]
    have hne : (inOrder F n).num.isEmpty = false := by
      have := (fnd i).1
      rw [ByteArray.isEmpty, beq_eq_false_iff_ne]; omega
    unfold find
    simp only [hne, Bool.false_eq_true, ite_false]
    show rd32 (inOrder F n).num (look F.slots F.keys _ _ _ _ _ _).toUSize = _
    rw [rd32_eq _ _ (by omega), UInt32.toNat_toUSize]
    exact congrArg (fun x : UInt32 => W32.read (inOrder F n).num x.toNat) e.symm
  obtain ⟨a, b⟩ := s3 _ (fnd i).1
  rw [hf]
  refine ⟨a, ?_⟩
  have := row _ (fnd i).1; rw [(fnd i).2] at this
  unfold RowOf
  rw [b]; exact this

/-- Uma tabela só, com todas as chaves. -/
theorem good_one (hN : Fits n) {t : Tab} {ks : List UInt64} (T : TabOk t ks (RowOf key) n) (h1 : ∀ i, key i ∈ ks) (h2 : ∀ x ∈ ks, ∃ j, key j = x) :
    Good key (join #[t]) :=
  (good_join key hN (L := [(t, ks)]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact T) (by simp) (by simp) (by simpa [allKeys] using T.nodup) (by simpa [allKeys] using h2)
    (fun i t' h _ => by
      have : t' = 0 := by simp at h; exact h
      subst this; exact h1 i)).1

theorem nodup_flatten_ofFn {α : Type} {P : Nat} (f : Fin P → List α) (h : ∀ i, (f i).Nodup) (hd : ∀ i j x, x ∈ f i → x ∈ f j → i = j) : (List.ofFn f).flatten.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl; exact h i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx y hy e
    subst e
    rw [List.getElem_ofFn] at hx hy
    have := hd _ _ _ hx hy
    simp at this; omega

/-- **`build` está certo**, em qualquer das suas formas e com qualquer número de tarefas. -/
theorem build_spec (hN : Fits n) (T : Nat) : Good key (build key T) := by
  have big := hN.big
  have big2 := hN.2
  unfold build
  simp only
  generalize hP : max 1 (min T 256) = P
  have hP1 : 1 ≤ P := by omega
  have hP2 : P ≤ 256 := by omega
  split
  · obtain ⟨ks, a, b, c⟩ := rows_ok key hN (fun _ => true) 0 n (Nat.le_refl _) (Nat.zero_le _)
    exact good_one key hN a (fun i => b i (Nat.zero_le _) i.isLt rfl) (fun x hx => (c x hx).2)
  split
  · have cl : ∀ t, t ≤ P → t * n / P ≤ n := fun t ht => Nat.div_le_of_le_mul (Nat.mul_le_mul_right n ht)
    have hb := fun t : Fin P => rows_ok key hN (fun _ => true) (t.val * n / P) ((t.val + 1) * n / P) (cl _ t.isLt) (cl _ (Nat.le_of_lt t.isLt))
    have go : ∀ (l : List (Fin P)) (a : Tab) (ka : List UInt64), TabOk a ka (RowOf key) n → (∀ x ∈ ka, ∃ j, key j = x) →
        ∃ ks, TabOk ((l.map fun t => rows key (fun _ => true) (t.val * n / P) ((t.val + 1) * n / P)).foldl merge a) ks (RowOf key) n ∧ (∀ x ∈ ka, x ∈ ks) ∧
          (∀ t ∈ l, ∀ j : Fin n, t.val * n / P ≤ j.val → j.val < (t.val + 1) * n / P → key j ∈ ks) ∧ (∀ x ∈ ks, ∃ j, key j = x) := by
      intro l
      induction l with
      | nil => intro a ka A h; exact ⟨ka, A, fun _ h => h, fun t ht => (by cases ht), h⟩
      | cons t l ih =>
        intro a ka A h
        obtain ⟨kb, b1, b2, b3⟩ := hb t
        obtain ⟨km, m1, m2, m3, m4⟩ := merge_ok key hN A b1 h (fun x hx => (b3 x hx).2)
        obtain ⟨ks, k1, k2, k3, k4⟩ := ih _ km m1 m4
        refine ⟨ks, k1, fun x hx => k2 x (m2 x hx), fun t' ht' j h1 h2 => ?_, k4⟩
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact k2 _ (m3 _ (b2 j h1 h2 rfl))
        · exact k3 t' ht' j h1 h2
    obtain ⟨ks, k1, _, k3, k4⟩ := go (List.finRange P) _ [] (empty_ok _ hN) (fun x h => by cases h)
    have e : ((Array.ofFn (n := P) fun t => Task.spawn fun _ => rows key (fun _ => true) (t.val * n / P) ((t.val + 1) * n / P)).map (·.get)).foldl merge
        { slots := zeros32 1024, mask := 1023, keys := zeros64 64, first := zeros32 64, ng := 0 } =
        ((List.finRange P).map fun t => rows key (fun _ => true) (t.val * n / P) ((t.val + 1) * n / P)).foldl merge
          { slots := zeros32 1024, mask := 1023, keys := zeros64 64, first := zeros32 64, ng := 0 } := by
      rw [← Array.foldl_toList]
      congr 1
      rw [Array.toList_map, Array.toList_ofFn, List.finRange, List.map_ofFn, List.map_ofFn]
      rfl
    rw [e]
    refine good_one key hN k1 (fun i => ?_) k4
    obtain ⟨q, q1, q2, q3⟩ := KeyTab.cut_find (T := P) (by omega) i.val i.isLt
    exact k3 ⟨q, q1⟩ (List.mem_finRange _) i q2 q3
  · have eu : ∀ t : Fin P, (UInt64.ofNat t.val).toNat = t.val := fun t => UInt64.toNat_ofNat_of_lt' (by have := t.isLt; show _ < 2 ^ 64; omega)
    have hb := fun t : Fin P => rows_ok key hN (fun k => part (UInt64.ofNat P) k == UInt64.ofNat t.val) 0 n (Nat.le_refl _) (Nat.zero_le _)
    let ks := fun t => Classical.choose (hb t)
    have hk := fun t => Classical.choose_spec (hb t)
    let L : List (Tab × List UInt64) := List.ofFn fun t : Fin P => (rows key (fun k => part (UInt64.ofNat P) k == UInt64.ofNat t.val) 0 n, ks t)
    have len : L.length = P := by simp [L]
    have hall : allKeys L = (List.ofFn ks).flatten := by simp only [allKeys, L, List.map_ofFn]; rfl
    have e : ((Array.ofFn (n := P) fun t => Task.spawn fun _ => rows key (fun k => part (UInt64.ofNat P) k == UInt64.ofNat t.val) 0 n).map (·.get)) = (L.map (·.1)).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_map, Array.toList_ofFn, List.map_ofFn, L]
      rfl
    rw [e]
    refine (good_join key hN (L := L) (fun x hx => ?_) (by omega) (by omega) ?_ (fun x hx => ?_) (fun i t h ht => ?_)).2
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; exact (hk t).1
    · rw [hall]
      refine nodup_flatten_ofFn _ (fun t => (hk t).1.nodup) fun i j x hi hj => ?_
      have h1 := beq_iff_eq.mp ((hk i).2.2 x hi).1
      have h2 := beq_iff_eq.mp ((hk j).2.2 x hj).1
      have := congrArg UInt64.toNat (h1.symm.trans h2)
      rw [eu, eu] at this
      exact Fin.ext this
    · rw [hall] at hx
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hl
      exact ((hk t).2.2 x hx).2
    · rw [len] at ht h
      simp only [L, List.getElem_ofFn]
      refine (hk ⟨t, h⟩).2.1 i (Nat.zero_le _) i.isLt ?_
      rw [beq_iff_eq]; apply UInt64.toNat_inj.mp; rw [eu]; exact ht

end

end Tabulean.GroupFind
