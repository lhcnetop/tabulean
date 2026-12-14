import Tabulean.Proof.LocalAgg

/-! # Reunir as partes da fusão em paralelo

`S` é a tabela de grupos da especificação, e a parte `t` tem os grupos de `S` cuja chave cai em
`t` (`inPart`). `gather` copia os grupos na ordem que `order` sugere, sobre a qual nada se supõe, e
só confere que as primeiras linhas crescem. Basta: são `S.length` grupos de `S` em ordem
estritamente crescente de 1ª linha, e `S` está nessa ordem, logo são `S` (`eq_of_firsts`).
O resultado é `mergeParts_spec`. -/

namespace Tabulean.GAggRep
open Raw GAgg GAggSpec

local notation "Ent" => (Option UInt64 × Agg)

/-! ## A especificação está em ordem de 1ª linha -/

section
variable {K : Type} [BEq K] [LawfulBEq K]

theorem mem_rowsTo {m i : Nat} : i ∈ rowsTo 0 m ↔ i < m := by simp [rowsTo, List.mem_range'_1]

/-- 1ª linha de cada chave: crescente, e menor que `m`. -/
theorem firsts_lt (kk : Nat → K) (m : Nat) :
    ((distinct ((rowsTo 0 m).map kk)).map fun k => ((rowsTo 0 m).filter (kk · == k)).headD 0).Pairwise (· < ·) ∧
      ∀ k ∈ distinct ((rowsTo 0 m).map kk), ((rowsTo 0 m).filter (kk · == k)).headD 0 < m := by
  induction m with
  | zero => simp [rowsTo, distinct]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [rowsTo_succ 0 m (Nat.zero_le _), List.map_append, List.map_cons, List.map_nil, distinct_append_single]
    have hold : ∀ k ∈ distinct ((rowsTo 0 m).map kk),
        ((rowsTo 0 m ++ [m]).filter (kk · == k)).headD 0 = ((rowsTo 0 m).filter (kk · == k)).headD 0 := by
      intro k hk
      have hne := (contains_distinct_map kk (rowsTo 0 m) k).mp (List.contains_iff_mem.mpr hk)
      rw [List.filter_append]
      obtain ⟨x, X, hx⟩ := List.exists_cons_of_ne_nil hne
      rw [hx]; rfl
    have e1 : (distinct ((rowsTo 0 m).map kk)).map (fun k => ((rowsTo 0 m ++ [m]).filter (kk · == k)).headD 0) =
        (distinct ((rowsTo 0 m).map kk)).map (fun k => ((rowsTo 0 m).filter (kk · == k)).headD 0) :=
      List.map_congr_left hold
    split
    · rw [e1]
      exact ⟨ih1, fun k hk => by rw [hold k hk]; have := ih2 k hk; omega⟩
    · rename_i hc
      have hnew : ((rowsTo 0 m ++ [m]).filter (kk · == kk m)).headD 0 = m := by
        have : (rowsTo 0 m).filter (kk · == kk m) = [] :=
          Classical.byContradiction fun h => hc ((contains_distinct_map kk (rowsTo 0 m) (kk m)).mpr h)
        rw [List.filter_append, this]; simp
      constructor
      · rw [List.map_append, e1, List.map_cons, List.map_nil, hnew, List.pairwise_append]
        refine ⟨ih1, by simp, ?_⟩
        intro a ha b hb
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]; exact ih2 k hk
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · rw [hold k hk]; have := ih2 k hk; omega
        · rw [List.mem_singleton.mp hk, hnew]; omega

theorem tbl_firsts (kk : Nat → K) (acc : List Nat → Op.St) (m : Nat) :
    (tbl kk acc (rowsTo 0 m)).Pairwise (fun a b => a.2.first < b.2.first) ∧
      ∀ e ∈ tbl kk acc (rowsTo 0 m), e.2.first < m := by
  obtain ⟨h1, h2⟩ := firsts_lt kk m
  unfold tbl
  constructor
  · rw [List.pairwise_map] at h1 ⊢; exact h1
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact h2 k hk

end

/-- Mesmos elementos e mesma quantidade, os dois em ordem estrita: a mesma lista. -/
theorem eq_of_firsts (O S : List Ent) (hO : O.Pairwise (fun a b => a.2.first < b.2.first))
    (hS : S.Pairwise (fun a b => a.2.first < b.2.first)) (hsub : O ⊆ S) (hl : O.length = S.length) : O = S := by
  have nd : ∀ {l : List Ent}, l.Pairwise (fun a b => a.2.first < b.2.first) → l.Nodup :=
    fun h => h.imp fun hab e => by subst e; omega
  have hsub' : S ⊆ O := fun a ha => Classical.byContradiction fun hn => by
    have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, nd hO⟩) (l₂ := S) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hsub hx)
    simp only [List.length_cons] at this; omega
  refine List.Perm.eq_of_pairwise (le := fun a b => a.2.first < b.2.first) (fun a b _ _ h1 h2 => by omega) hO hS ?_
  rw [List.perm_ext_iff_of_nodup (nd hO) (nd hS)]
  exact fun a => ⟨fun h => hsub h, fun h => hsub' h⟩

/-! ## As partes cobrem tudo -/

/-- A chave (nula = 0) cai na parte `t`, de `P`. -/
def inPart (P t : Nat) (e : Ent) : Bool := part (UInt64.ofNat P) (e.1.getD 0) == UInt64.ofNat t

theorem part_lt (P : Nat) (hP : 0 < P) (hP2 : P ≤ 256) (k : UInt64) : (part (UInt64.ofNat P) k).toNat < P := by
  unfold part
  generalize (k ^^^ (k >>> 32)) * 0xD6E8FEB86659FD93 = h
  have hp : (UInt64.ofNat P).toNat = P := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  have h1 := h.toNat_lt
  have e : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.toNat_shiftRight, hp, e, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h2 : h.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have h3 : h.toNat / 2 ^ 32 * P ≤ (2 ^ 32 - 1) * P := Nat.mul_le_mul_right _ (by omega)
  have h4 : h.toNat / 2 ^ 32 * P < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h4]
  omega

theorem inPart_iff (P t : Nat) (hP2 : P ≤ 256) (ht : t < P) (e : Ent) :
    inPart P t e = true ↔ (part (UInt64.ofNat P) (e.1.getD 0)).toNat = t := by
  unfold inPart
  have : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  rw [beq_iff_eq, ← UInt64.toNat_inj, this]

theorem sum_ind (c P : Nat) : ((List.range P).map fun t => if c = t then 1 else 0).sum = if c < P then 1 else 0 := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> split <;> split <;> omega

theorem sum_add_map (f g : Nat → Nat) (l : List Nat) : (l.map fun t => f t + g t).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_parts (P : Nat) (hP : 0 < P) (hP2 : P ≤ 256) (S : List Ent) :
    ((List.range P).map fun t => (S.filter (inPart P t)).length).sum = S.length := by
  induction S with
  | nil => simp only [List.filter_nil, List.length_nil]; induction (List.range P) <;> simp_all
  | cons e S ih =>
    have h : ((List.range P).map fun t => ((e :: S).filter (inPart P t)).length) =
        (List.range P).map fun t => (if (part (UInt64.ofNat P) (e.1.getD 0)).toNat = t then 1 else 0) + (S.filter (inPart P t)).length := by
      apply List.map_congr_left
      intro t ht
      have hi := inPart_iff P t hP2 (List.mem_range.mp ht) e
      rw [List.filter_cons]
      by_cases hc : inPart P t e = true
      · rw [ite_eq_left hc, ite_eq_left (hi.mp hc), List.length_cons]; omega
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hi.mpr h))]; omega
    rw [h, sum_add_map, ih, sum_ind, ite_eq_left (part_lt P hP hP2 _), List.length_cons]; omega

/-! ## `gather` -/

/-- As 5 palavras de um grupo. -/
def word5 (e : Ent) : Nat → UInt64
  | 0 => e.1.getD 0
  | 1 => UInt64.ofNat e.2.first
  | 2 => UInt64.ofNat e.2.len
  | 3 => e.2.st.1
  | _ => e.2.st.2

theorem Rep.word {acc : ByteArray} {L : List Ent} (R : Rep acc L) (j f : Nat) (h : j < L.length) (hf : f < 5) :
    W64.read acc (j * 5 + f) = word5 L[j] f := by
  match f, hf with
  | 0, _ => exact R.key j h
  | 1, _ => exact R.first j h
  | 2, _ => exact R.len j h
  | 3, _ => exact R.s j h
  | 4, _ => exact R.c j h

/-- `out` (de `tot` grupos) tem os grupos `O` e zeros depois. -/
structure Pre (out : ByteArray) (tot : Nat) (O : List Ent) : Prop where
  size : out.size = tot * 40
  word : ∀ j f (h : j < O.length), f < 5 → W64.read out (j * 5 + f) = word5 O[j] f
  zero : ∀ w, O.length * 5 ≤ w → W64.read out w = 0

theorem Pre.rep {out : ByteArray} {tot : Nat} {O : List Ent} (H : Pre out tot O) (h : O.length = tot) : Rep out O where
  al := by rw [H.size]; omega
  sz := by rw [H.size]; omega
  cap := by rw [H.size]; omega
  key := fun j hj => H.word j 0 hj (by omega)
  first := fun j hj => H.word j 1 hj (by omega)
  len := fun j hj => H.word j 2 hj (by omega)
  s := fun j hj => H.word j 3 hj (by omega)
  c := fun j hj => H.word j 4 hj (by omega)
  zero := H.zero

theorem read_put5 (out a : ByteArray) (g j : USize) (w : Nat) (hc : (g.toNat * 5 + 5) * 8 ≤ out.size) (hs : out.size < USize.size)
    (hca : (j.toNat * 5 + 5) * 8 ≤ a.size) (hsa : a.size < USize.size) :
    W64.read (put5 out g a j) w =
      if g.toNat * 5 ≤ w ∧ w < g.toNat * 5 + 5 then W64.read a (j.toNat * 5 + (w - g.toNat * 5)) else W64.read out w := by
  have d0 := idx0 out g hc hs
  have d1 : (g * 5 + 1).toNat = g.toNat * 5 + 1 := idx_toNat out g 1 (by omega) hc hs
  have d2 : (g * 5 + 2).toNat = g.toNat * 5 + 2 := idx_toNat out g 2 (by omega) hc hs
  have d3 : (g * 5 + 3).toNat = g.toNat * 5 + 3 := idx_toNat out g 3 (by omega) hc hs
  have d4 : (g * 5 + 4).toNat = g.toNat * 5 + 4 := idx_toNat out g 4 (by omega) hc hs
  have s0 := idx0 a j hca hsa
  have s1 : (j * 5 + 1).toNat = j.toNat * 5 + 1 := idx_toNat a j 1 (by omega) hca hsa
  have s2 : (j * 5 + 2).toNat = j.toNat * 5 + 2 := idx_toNat a j 2 (by omega) hca hsa
  have s3 : (j * 5 + 3).toNat = j.toNat * 5 + 3 := idx_toNat a j 3 (by omega) hca hsa
  have s4 : (j * 5 + 4).toNat = j.toNat * 5 + 4 := idx_toNat a j 4 (by omega) hca hsa
  unfold put5
  simp only [rd64_eq a _ hsa, s0, s1, s2, s3, s4]
  rw [wr64_eq _ _ _ (by simpa using hs), wr64_eq _ _ _ (by simpa using hs), wr64_eq _ _ _ (by simpa using hs),
    wr64_eq _ _ _ (by simpa using hs), wr64_eq _ _ _ hs, d0, d1, d2, d3, d4]
  rw [read_write _ _ _ _ (by simpa [W64.size_write] using hs) (by simp only [W64.size_write]; omega),
    read_write _ _ _ _ (by simpa [W64.size_write] using hs) (by simp only [W64.size_write]; omega),
    read_write _ _ _ _ (by simpa [W64.size_write] using hs) (by simp only [W64.size_write]; omega),
    read_write _ _ _ _ (by simpa [W64.size_write] using hs) (by simp only [W64.size_write]; omega),
    read_write _ _ _ _ hs (by omega)]
  by_cases h : g.toNat * 5 ≤ w ∧ w < g.toNat * 5 + 5
  · rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := h
    have : w = g.toNat * 5 ∨ w = g.toNat * 5 + 1 ∨ w = g.toNat * 5 + 2 ∨ w = g.toNat * 5 + 3 ∨ w = g.toNat * 5 + 4 := by omega
    rcases this with e | e | e | e | e <;> subst e <;> simp
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

theorem size_put5 (out a : ByteArray) (g j : USize) : (put5 out g a j).size = out.size := by unfold put5; simp

theorem Pre.push {out a : ByteArray} {tot : Nat} {O L : List Ent} (H : Pre out tot O) (R : Rep a L) (g j : USize)
    (hg : g.toNat = O.length) (hgt : O.length < tot) (hs : tot * 40 < USize.size) (hj : j.toNat < L.length) (hsa : a.size < USize.size) :
    Pre (put5 out g a j) tot (O ++ [L[j.toNat]]) := by
  have hca := R.cap
  have hz := H.size
  have rd := fun w => read_put5 out a g j w (by omega) (by omega) (by omega) hsa
  constructor
  · rw [size_put5, H.size]
  · intro i f hi hf
    rw [List.length_append, List.length_singleton] at hi
    rw [rd]
    by_cases e : i = O.length
    · subst e
      rw [ite_eq_left (by omega), show j.toNat * 5 + (O.length * 5 + f - g.toNat * 5) = j.toNat * 5 + f by omega, R.word _ _ hj hf]
      simp
    · rw [ite_eq_right (by omega), H.word i f (by omega) hf, List.getElem_append_left (by omega)]
  · intro w hw
    rw [List.length_append, List.length_singleton] at hw
    rw [rd, ite_eq_right (by omega), H.zero w (by omega)]

/-- As tabelas das partes representam as partes de `S`. -/
structure Parts (P : Nat) (S : List Ent) (tabs : Array (ByteArray × USize)) : Prop where
  size : tabs.size = P
  rep : ∀ t (h : t < tabs.size), Rep tabs[t].1 (S.filter (inPart P t))
  len : ∀ t (h : t < tabs.size), tabs[t].2.toNat = (S.filter (inPart P t)).length

theorem gather_spec {P : Nat} {S : List Ent} {tabs : Array (ByteArray × USize)} (H : Parts P S tabs) (src : ByteArray) (tot : USize)
    (hb : 80 * S.length + 2640 < USize.size) (htot : tot.toNat = S.length) (hf : ∀ e ∈ S, e.2.first < 2 ^ 31) :
    ∀ (r : Nat) (g : USize) (prev : UInt64) (out : ByteArray) (O : List Ent) (a : ByteArray), tot.toNat - g.toNat = r →
      g.toNat = O.length → O.length ≤ S.length → Pre out S.length O → O ⊆ S → O.Pairwise (fun a b => a.2.first < b.2.first) →
      (∀ e ∈ O, e.2.first < prev.toNat) → gather tabs src tot g prev out = some a →
      ∃ O', O'.length = S.length ∧ Pre a S.length O' ∧ O' ⊆ S ∧ O'.Pairwise (fun a b => a.2.first < b.2.first) := by
  intro r
  induction r with
  | zero =>
    intro g prev out O a hr hg hle HP hsub hpw _ h
    unfold gather at h
    rw [ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)] at h
    cases h
    exact ⟨O, by omega, HP, hsub, hpw⟩
  | succ r ih =>
    intro g prev out O a hr hg hle HP hsub hpw hprev h
    have hlt : g < tot := by rw [USize.lt_iff_toNat_lt]; omega
    unfold gather at h
    rw [ite_eq_left hlt] at h
    simp only at h
    split at h
    · rename_i ht
      generalize hjj : (rd64 src g &&& 0xFFFFFFFF).toUSize = j at h
      split at h
      · rename_i hj
        split at h
        · rename_i hp
          have R := H.rep _ ht
          have hL := H.len _ ht
          have hj : j.toNat < (S.filter (inPart P ((rd64 src g >>> 32).toNat))).length := by
            rw [← hL]; exact USize.lt_iff_toNat_lt.mp hj
          have hFl : (S.filter (inPart P ((rd64 src g >>> 32).toNat))).length ≤ S.length := List.length_filter_le ..
          have hsa := R.sz
          have hca := R.cap
          have hmem : (S.filter (inPart P ((rd64 src g >>> 32).toNat)))[j.toNat] ∈ S :=
            (List.mem_filter.mp (List.getElem_mem hj)).1
          have hfe : (rd64 (tabs[(rd64 src g >>> 32).toNat]).1 (j * 5 + 1)).toNat =
              ((S.filter (inPart P ((rd64 src g >>> 32).toNat)))[j.toNat]).2.first := by
            have hi : (j * 5 + 1).toNat = j.toNat * 5 + 1 :=
              idx_toNat (tabs[(rd64 src g >>> 32).toNat]).1 j 1 (by omega) (by omega) (by omega)
            rw [rd64_eq _ _ (by omega), hi, R.first _ hj]
            have := hf _ hmem
            exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
          have hfb := hf _ hmem
          have hp := UInt64.le_iff_toNat_le.mp hp
          rw [hfe] at hp
          have hs := usize_toNat_succ g tot hlt
          have hn1 : (rd64 (tabs[(rd64 src g >>> 32).toNat]).1 (j * 5 + 1) + 1).toNat =
              ((S.filter (inPart P ((rd64 src g >>> 32).toNat)))[j.toNat]).2.first + 1 := by
            rw [UInt64.toNat_add, hfe]
            show (_ + 1) % 2 ^ 64 = _
            omega
          refine ih (g + 1) _ _ (O ++ [(S.filter (inPart P ((rd64 src g >>> 32).toNat)))[j.toNat]]) a (by omega)
            (by rw [hs, List.length_append, List.length_singleton]; omega) (by rw [List.length_append, List.length_singleton]; omega)
            (HP.push R g j hg (by omega) (by omega) hj (by omega)) ?_ ?_ ?_ h
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hsub hx
            · rw [List.mem_singleton.mp hx]; exact hmem
          · rw [List.pairwise_append]
            refine ⟨hpw, by simp, ?_⟩
            intro x hx y hy
            rw [List.mem_singleton.mp hy]
            have := hprev x hx
            omega
          · intro x hx
            rw [hn1]
            rcases List.mem_append.mp hx with hx | hx
            · have := hprev x hx; omega
            · rw [List.mem_singleton.mp hx]; omega
        · cases h
      · cases h
    · cases h

/-- **As partes reunidas são a tabela inteira**, sempre que a conferência passa. -/
theorem mergeParts_spec (op : Op) (bs : Array Tbl) (P n : Nat) (S : List Ent) (hP : 0 < P) (hP2 : P ≤ 256)
    (hb : 80 * S.length + 2640 < USize.size) (hpw : S.Pairwise (fun a b => a.2.first < b.2.first))
    (hf : ∀ e ∈ S, e.2.first < 2 ^ 31) (H : Parts P S (partTabs op bs P)) (r : Nat × ByteArray) (h : mergeParts op bs P n = some r) :
    r.1 = S.length ∧ Rep r.2 S := by
  unfold mergeParts at h
  simp only at h
  generalize partTabs op bs P = tabs at H h
  have htot : tabs.foldl (fun a r => a + r.2.toNat) 0 = S.length := by
    have e : ∀ (l : List (ByteArray × USize)) (a : Nat), l.foldl (fun a r => a + r.2.toNat) a = a + (l.map fun r => r.2.toNat).sum := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
    rw [← Array.foldl_toList, e, Nat.zero_add, ← sum_parts P hP hP2 S]
    congr 1
    apply List.ext_getElem
    · simp [H.size]
    · intro t h1 h2
      simp only [List.length_map, Array.length_toList] at h1
      simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
      exact H.len t h1
  rw [htot] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hz : (zeros64 (S.length * 5)).size = S.length * 40 := by rw [size_zeros64]; omega
  obtain ⟨O, h1, h2, h3, h4⟩ := gather_spec H _ (USize.ofNat S.length) hb (USize.toNat_ofNat_of_lt' (by omega)) hf _ 0 0 _ [] a rfl
    (by simp) (by simp) ⟨hz, fun j f h => by simp at h, fun w _ => by
      by_cases hw : w < USize.size
      · have hi : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' hw
        have := rd64_zeros (S.length * 5) (USize.ofNat w) (by omega)
        rwa [rd64_eq _ _ (by omega), hi] at this
      · exact read_oob _ _ (by omega)⟩ (by simp) (by simp) (by simp) ha
  have := eq_of_firsts O S h4 hpw h3 h1
  subst this
  exact ⟨rfl, h2.rep h1⟩

end Tabulean.GAggRep
