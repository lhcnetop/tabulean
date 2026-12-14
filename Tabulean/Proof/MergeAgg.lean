import Tabulean.Proof.PartMerge
import Tabulean.Compute.Fused

/-! # A fusão dos blocos e o resultado inteiro do `groupAgg`

`GTab T g`: o estado global `g` do kernel representa a lista de grupos `T`. `merge_spec`:
fundir a tabela de um bloco é `GroupMerge.mergeAbs` sobre as listas. Com `merge_tbl`, a
indução sobre os blocos dá `build_spec`: o resultado de `GroupAgg.build` representa a
especificação `tbl kk (gacc …)` de todas as linhas, para qualquer número de tarefas.

A fusão pode levar só as chaves que passam em `keep`; o resultado é então a tabela inteira
filtrada (`mergeAbs_filter`). Com `keep` constante é a fusão em série, e com uma parte das chaves
é a tarefa de `partTabs`, que `mergeParts_spec` reúne. -/

namespace Tabulean.GAggRep
open Raw GAgg GAggSpec HashInv GroupMerge

local notation "Ent" => (Option UInt64 × Agg)

variable (op : Op)

/-- Fundir num grupo existente: mesmo comprimento, só o grupo da chave muda. -/
theorem mergeOne_old (k : Option UInt64) (a : Agg) : ∀ (T : List Ent) (g : Nat) (hg : g < T.length),
    (T.map (·.1)).Nodup → T[g].1 = k →
    ∃ hl : (mergeOne (comb op) (lift op) k a T).length = T.length, ∀ j (h : j < T.length),
      (mergeOne (comb op) (lift op) k a T)[j]'(by rw [hl]; exact h) = if j = g then (T[j].1, comb op T[j].2 a) else T[j] := by
  intro T
  induction T with
  | nil => intro g hg; simp at hg
  | cons e T ih =>
    intro g hg hnd hk
    obtain ⟨k', b⟩ := e
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases e0 : k' = k
    · have hg0 : g = 0 := by
        cases g with
        | zero => rfl
        | succ g =>
          simp at hk hg
          exact absurd (List.mem_map.mpr ⟨T[g], List.getElem_mem hg, by rw [hk, e0]⟩) hnd.1
      subst hg0
      refine ⟨by simp [mergeOne, e0], ?_⟩
      intro j h
      cases j <;> simp [mergeOne, e0]
    · cases g with
      | zero => simp at hk; exact absurd hk e0
      | succ g =>
        simp at hk hg
        obtain ⟨hl, hj⟩ := ih g hg hnd.2 hk
        refine ⟨by simp [mergeOne, e0, hl], ?_⟩
        intro j h
        cases j with
        | zero => simp [mergeOne, e0]
        | succ j => simp at h; simp [mergeOne, e0, hj j h]

/-- Fundir uma chave nova: o grupo vai para o fim. -/
theorem mergeOne_new (k : Option UInt64) (a : Agg) : ∀ (T : List Ent), k ∉ T.map (·.1) →
    mergeOne (comb op) (lift op) k a T = T ++ [(k, lift op a)] := by
  intro T
  induction T with
  | nil => intro _; rfl
  | cons e T ih =>
    intro h
    rw [List.map_cons, List.mem_cons, not_or] at h
    have : (e.1 == k) = false := by simpa using Ne.symm h.1
    simp [mergeOne, this, ih h.2]

/-- `acc` e contadores representam a lista de grupos `T`. -/
structure LTab (T : List Ent) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool) : Prop where
  rep : Rep acc T
  met : Meta (T.map (·.1)) ng nullG hasNull

theorem LTab.lt {T : List Ent} {acc : ByteArray} {ng nullG : USize} {hasNull : Bool} (A : LTab T acc ng nullG hasNull)
    (hb : 80 * T.length + 2640 < USize.size) : acc.size < USize.size := by
  have := A.rep.sz; omega

/-- Estado global (tabela + índice) representa `T`. -/
structure GTab (T : List Ent) (g : G) : Prop where
  tab : LTab T g.t.acc g.t.ng g.t.nullG g.t.hasNull
  idx : HIdx g.slots g.mask (T.map (·.1)) g.t.hasNull

variable {T B : List Ent} {acc : ByteArray} {ng nullG : USize} {hasNull : Bool}

theorem keys_mergeOne_old (k : Option UInt64) (a : Agg) (g : Nat) (hg : g < T.length)
    (hnd : (T.map (·.1)).Nodup) (hk : T[g].1 = k) : (mergeOne (comb op) (lift op) k a T).map (·.1) = T.map (·.1) := by
  obtain ⟨hl, hj⟩ := mergeOne_old op k a T g hg hnd hk
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp at h1 h2
  simp only [List.getElem_map, hj j h2]
  split <;> rfl

/-- Passo da fusão num grupo existente. -/
theorem LTab.old (A : LTab T acc ng nullG hasNull) {b : ByteArray} (RB : Rep b B)
    (hb : 80 * T.length + 2640 < USize.size) (hsb : b.size < USize.size) (g j : USize)
    (hg : g.toNat < T.length) (hj : j.toNat < B.length) (hk : T[g.toNat].1 = B[j.toNat].1) :
    LTab (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T) (addInto op acc b g j) ng nullG hasNull := by
  obtain ⟨hl, hT⟩ := mergeOne_old op B[j.toNat].1 B[j.toNat].2 T g.toNat hg A.met.nd hk
  refine ⟨rep_addInto op A.rep RB (A.lt hb) hsb g j hg hj hl hT, ?_⟩
  rw [keys_mergeOne_old op _ _ g.toNat hg A.met.nd hk]; exact A.met

/-- Passo da fusão numa chave nova: acumulador e contador. -/
theorem LTab.newRep (A : LTab T acc ng nullG hasNull) {b : ByteArray} (RB : Rep b B)
    (hb : 80 * (T.length + 1) + 2640 < USize.size) (hsb : b.size < USize.size) (j : USize)
    (hj : j.toNat < B.length) (hk : B[j.toNat].1 ∉ T.map (·.1)) :
    Rep (addInto op (newGroup acc ng (B[j.toNat].1.getD 0) (rd64 b (j * 5 + 1))) b ng j)
        (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T) ∧
      (ng + 1).toNat = T.length + 1 := by
  have hng : ng.toNat = T.length := by simpa using A.met.ngEq
  have hcb := RB.cap
  have e1 : (1 : USize).toNat = 1 := by simp
  have hrow : rd64 b (j * 5 + 1) = UInt64.ofNat B[j.toNat].2.first := by
    have hi : (j * 5 + 1).toNat = j.toNat * 5 + 1 := idx_toNat b j 1 (by omega) (by omega) hsb
    rw [rd64_eq _ _ hsb, hi, RB.first _ hj]
  have R1 := rep_new A.rep ng hng hb B[j.toNat].1 _ _ hrow
  constructor
  · rw [mergeOne_new op _ _ _ hk]
    apply rep_addInto op R1 RB (by have := R1.sz; simp at this; omega) hsb ng j (by simp [hng]) hj (by simp)
    intro i hi
    by_cases e : i = ng.toNat
    · rw [ite_eq_left e]; subst e
      simp [hng, comb, lift]
    · rw [ite_eq_right e]
      simp at hi
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · rw [usize_toNat_add_lt _ _ (by rw [e1]; omega), e1, hng]

theorem Meta.concat {ks : List (Option UInt64)} (M : Meta ks ng nullG hasNull) (k : UInt64) (hk : some k ∉ ks)
    (hn : (ng + 1).toNat = ks.length + 1) : Meta (ks ++ [some k]) (ng + 1) nullG hasNull where
  ngEq := by simp [hn]
  nul := by rw [M.nul]; simp
  nulG := fun h => by
    have := M.nulG h
    rw [keyAt_append_left this.1]; exact ⟨by simp; omega, this.2⟩
  nd := by
    rw [List.nodup_append]; refine ⟨M.nd, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; intro e; subst e; exact hk hx

theorem Meta.concatNull {ks : List (Option UInt64)} (M : Meta ks ng nullG hasNull) (hk : none ∉ ks)
    (hn : (ng + 1).toNat = ks.length + 1) : Meta (ks ++ [none]) (ng + 1) ng true where
  ngEq := by simp [hn]
  nul := by simp
  nulG := fun _ => by rw [M.ngEq, keyAt_concat]; exact ⟨by simp, rfl⟩
  nd := by
    rw [List.nodup_append]; refine ⟨M.nd, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; intro e; subst e; exact hk hx

theorem length_mergeOne_le (k : Option UInt64) (a : Agg) (T : List Ent) :
    (mergeOne (comb op) (lift op) k a T).length ≤ T.length + 1 := by
  induction T with
  | nil => simp [mergeOne]
  | cons e T ih => unfold mergeOne; split <;> simp <;> omega

/-- `keep` como filtro de grupos. -/
def keepE (keep : UInt64 → Bool) (e : Ent) : Bool := keep (e.1.getD 0)

theorem mergeOne_filter (keep : UInt64 → Bool) (k : Option UInt64) (a : Agg) (T : List Ent) :
    (mergeOne (comb op) (lift op) k a T).filter (keepE keep) =
      if keep (k.getD 0) then mergeOne (comb op) (lift op) k a (T.filter (keepE keep)) else T.filter (keepE keep) := by
  induction T with
  | nil => cases h : keep (k.getD 0) <;> simp [mergeOne, keepE, h]
  | cons e T ih =>
    obtain ⟨k', b⟩ := e
    by_cases e0 : k' = k
    · subst e0
      cases h : keep (k'.getD 0) <;> simp [mergeOne, keepE, h]
    · have e1 : (k' == k) = false := by simpa using e0
      simp only [mergeOne, e1, Bool.false_eq_true, ite_false, List.filter_cons, ih]
      cases h : keep (k.getD 0) <;> cases h' : keep (k'.getD 0) <;> simp [keepE, h', mergeOne, e1]

/-- Filtrar as duas tabelas pela chave e fundir é fundir e filtrar. -/
theorem mergeAbs_filter (keep : UInt64 → Bool) (B : List Ent) : ∀ T : List Ent,
    mergeAbs (comb op) (lift op) (T.filter (keepE keep)) (B.filter (keepE keep)) =
      (mergeAbs (comb op) (lift op) T B).filter (keepE keep) := by
  induction B with
  | nil => intro T; rfl
  | cons e B ih =>
    intro T
    have h1 := ih (mergeOne (comb op) (lift op) e.1 e.2 T)
    rw [mergeOne_filter] at h1
    rw [show mergeAbs (comb op) (lift op) T (e :: B) = mergeAbs (comb op) (lift op) (mergeOne (comb op) (lift op) e.1 e.2 T) B from rfl, ← h1]
    cases h : keep (e.1.getD 0) <;> simp [keepE, h] <;> rfl

/-- `mergeGo` funde os grupos `[j, ng)` do bloco, em ordem. -/
theorem mergeGo_spec (keep : UInt64 → Bool) (L : Tbl) (LB : LTab B L.acc L.ng L.nullG L.hasNull) (hsb : L.acc.size < USize.size) (N : Nat)
    (hN : 128 * N + 16384 < USize.size) (hN32 : N < 2 ^ 31) :
    ∀ (r : Nat) (j : USize) (T : List Ent) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool) (slots : ByteArray) (mask : USize),
      B.length - j.toNat = r → j.toNat ≤ B.length → T.length + (B.length - j.toNat) ≤ N →
      LTab T acc ng nullG hasNull → HIdx slots mask (T.map (·.1)) hasNull →
      GTab (mergeAbs (comb op) (lift op) T ((B.drop j.toNat).filter (keepE keep))) (mergeGo op keep L j acc ng nullG hasNull slots mask) := by
  have hBn : L.ng.toNat = B.length := by simpa using LB.met.ngEq
  intro r
  induction r with
  | zero =>
    intro j T acc ng nullG hasNull slots mask hr hjl _ A H
    unfold mergeGo
    rw [ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨A, H⟩
  | succ r ih =>
    intro j T acc ng nullG hasNull slots mask hr hjl hlen A H
    have hlt : j < L.ng := by rw [USize.lt_iff_toNat_lt]; omega
    have hj : j.toNat < B.length := by omega
    have hs := usize_toNat_succ j L.ng hlt
    have hkey0 : rd64 L.acc (j * 5) = B[j.toNat].1.getD 0 := by
      have hcb := LB.rep.cap
      rw [rd64_eq _ _ hsb, idx0 L.acc j (by omega) hsb, LB.rep.key _ hj]
    by_cases hkeep : keep (B[j.toNat].1.getD 0) = true
    case neg =>
      have hstep : (B.drop j.toNat).filter (keepE keep) = (B.drop (j + 1).toNat).filter (keepE keep) := by
        rw [hs, List.drop_eq_getElem_cons hj, List.filter_cons, ite_eq_right (by simpa [keepE] using hkeep)]
      rw [hstep]
      unfold mergeGo
      rw [ite_eq_left hlt, hkey0, ite_eq_left (by simpa using hkeep)]
      exact ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) A H
    have hstep : mergeAbs (comb op) (lift op) T ((B.drop j.toNat).filter (keepE keep)) =
        mergeAbs (comb op) (lift op) (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T) ((B.drop (j + 1).toNat).filter (keepE keep)) := by
      rw [hs, List.drop_eq_getElem_cons hj, List.filter_cons, ite_eq_left (by simpa [keepE] using hkeep)]; rfl
    have hT1 := length_mergeOne_le op B[j.toNat].1 B[j.toNat].2 T
    have hkB : keyAt (B.map (·.1)) j.toNat = B[j.toNat].1 := by rw [keyAt_lt (by simpa using hj)]; simp
    have KI := A.rep.keysIn (A.lt (by omega))
    have hcb := LB.rep.cap
    rw [hstep]
    unfold mergeGo
    rw [ite_eq_left hlt, ite_eq_right (by rw [hkey0]; simpa using hkeep)]
    -- o teste do kernel reconhece o grupo nulo do bloco
    have hnulB : (L.hasNull && j == L.nullG) = true ↔ B[j.toNat].1 = none := by
      have hsk := LB.met.skip j.toNat (by simpa using hj)
      rw [hkB] at hsk
      cases hL : L.hasNull with
      | true => rw [hL] at hsk; simpa [USize.toNat_inj] using hsk
      | false =>
        rw [hL] at hsk
        simp only [Bool.false_and, Bool.false_eq_true, false_iff]
        intro e; have := hsk.mpr e; simp at this; omega
    by_cases hnB : B[j.toNat].1 = none
    · rw [ite_eq_left (hnulB.mpr hnB)]
      by_cases hnl : hasNull = true
      · rw [ite_eq_left hnl]
        have hG := A.met.nulG hnl
        have hg : nullG.toNat < T.length := by simpa using hG.1
        have hk : T[nullG.toNat].1 = B[j.toNat].1 := by
          have := hG.2; rw [keyAt_lt hG.1] at this; simpa [hnB] using this
        have A' := A.old op LB.rep (by omega) hsb nullG j hg hj hk
        have hks := keys_mergeOne_old op B[j.toNat].1 B[j.toNat].2 nullG.toNat hg A.met.nd hk
        apply ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) A'
        rw [hks]; exact H
      · rw [ite_eq_right hnl]
        have hmem : none ∉ T.map (·.1) := fun h => hnl (A.met.nul.mpr h)
        have h := A.newRep op LB.rep (by omega) hsb j hj (by rw [hnB]; exact hmem)
        have hks : (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T).map (·.1) = T.map (·.1) ++ [none] := by
          rw [mergeOne_new op _ _ _ (by rw [hnB]; exact hmem)]; simp [hnB]
        have hR := h.1
        rw [show B[j.toNat].1.getD 0 = 0 by rw [hnB]; rfl] at hR
        have hld := H.load' (by simpa using hnl); have hsm := H.small
        simp only [List.length_map] at hld hsm
        apply ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · exact ⟨hR, by rw [hks]; exact A.met.concatNull hmem (by simpa using h.2)⟩
        · rw [hks]
          exact ⟨H.core.addNull, by simp; omega, (fun h => by cases h), H.big, by simp; omega⟩
    · rw [ite_eq_right (fun h => hnB (hnulB.mp h))]
      obtain ⟨k, hkk⟩ := Option.ne_none_iff_exists'.mp hnB
      have hkey : rd64 L.acc (j * 5) = k := by
        rw [rd64_eq _ _ hsb, idx0 L.acc j (by omega) hsb, LB.rep.key _ hj, hkk]; rfl
      simp only [hkey, u32_beq_zero, decide_eq_true_eq]
      by_cases hmem : some k ∈ T.map (·.1)
      · obtain ⟨g, hg, hgk⟩ := List.getElem_of_mem hmem
        have hp := probe_mem H.core KI hg hgk
        simp only [probeK] at hp
        have hgT : g < T.length := by simpa using hg
        rw [ite_eq_right (by omega)]
        have hc := KI.cap
        simp only [List.length_map] at hc
        have hsl := (slot_idx acc (rd32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1)))
          (by omega) (by rw [hp]; omega) KI.lt).1
        rw [hp] at hsl
        have hk : T[g].1 = B[j.toNat].1 := by rw [hkk]; simpa using hgk
        generalize (rd32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1))).toUSize - 1 = gu at hsl ⊢
        have hgu : gu.toNat = g := by omega
        subst hgu
        have A' := A.old op LB.rep (by omega) hsb gu j hgT hj hk
        have hks := keys_mergeOne_old op B[j.toNat].1 B[j.toNat].2 gu.toNat hgT A.met.nd hk
        apply ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) A'
        rw [hks]; exact H
      · have hne : ∀ i < (T.map (·.1)).length, keyP (T.map (·.1)) i = true → keyG (T.map (·.1)) i ≠ k := fun i hi hP e =>
          hmem (mem_iff_keyAt.mpr ⟨i, hi, keyP_G hP e⟩)
        have hp := (probe_not_mem H.core KI hne).1
        simp only [probeK] at hp
        rw [ite_eq_left hp]
        have h := A.newRep op LB.rep (by omega) hsb j hj (by rw [hkk]; exact hmem)
        have hks : (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T).map (·.1) = T.map (·.1) ++ [some k] := by
          rw [mergeOne_new op _ _ _ (by rw [hkk]; exact hmem)]; simp [hkk]
        have hR := h.1
        rw [show B[j.toNat].1.getD 0 = k by rw [hkk]; rfl] at hR
        have hld := H.load; have hbg := H.big; have hsm := H.small
        simp only [List.length_map] at hld hsm
        have A' : LTab (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T) _ (ng + 1) nullG hasNull :=
          ⟨hR, by rw [hks]; exact A.met.concat k hmem (by simpa using h.2)⟩
        have hlk : ((mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T).map (·.1)).length = T.length + 1 := by rw [hks]; simp
        have hl1 : (mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T).length = T.length + 1 := by simpa using hlk
        have C' : SCore (wr32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1)) (ng + 1).toUInt32)
            mask ((mergeOne (comb op) (lift op) B[j.toNat].1 B[j.toNat].2 T).map (·.1)) := by
          rw [hks]
          exact H.core.insert KI hmem (by simp; omega) _ (by
            rw [USize.toNat_toUInt32, h.2]; simp; omega)
        split
        · rename_i hov
          apply ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) A'
          exact HIdx.grow A'.met (A'.rep.keysIn (A'.lt (by omega))) (by omega) (by omega) C' hbg (by omega) (by omega) hov
        · rename_i hov
          rw [overload _ _ (by omega) (by omega)] at hov
          apply ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) A'
          exact ⟨C', by omega, fun _ => by omega, hbg, by omega⟩

/-- **Fundir um bloco** na tabela global é `mergeAbs`. -/
theorem merge_spec (keep : UInt64 → Bool) (g : G) (L : Tbl) (T B : List Ent) (N : Nat) (GT : GTab T g) (LB : LTab B L.acc L.ng L.nullG L.hasNull)
    (hN : 128 * N + 16384 < USize.size) (hN32 : N < 2 ^ 31) (hl : T.length + B.length ≤ N) :
    GTab (mergeAbs (comb op) (lift op) T (B.filter (keepE keep))) (merge op keep g L) := by
  have := mergeGo_spec op keep L LB (LB.lt (by omega)) N hN hN32 _ 0 T _ _ _ _ _ _ rfl (by simp) (by simpa using hl) GT.tab GT.idx
  simpa [merge] using this

section
variable {n : Nat} (key : Fin n → UInt64) (valid vv : Fin n → Bool) (vx : Fin n → UInt64)

/-- A especificação do `groupAgg`: grupos de todas as linhas, acumuladas por blocos. -/
abbrev specTbl (m : Nat) : List Ent :=
  tbl (kkN key valid) (gacc op (vvN vv) (vxN vx)) (rowsTo 0 m)

theorem gtab_empty (hs : 16384 < USize.size) : GTab [] G.empty := by
  have e : (1023 : USize).toNat = 1023 := by simp
  have Z := score_zeros (1023 : USize) [] ⟨10, by rw [e]⟩ (by rw [e]; omega)
  rw [e] at Z
  exact ⟨⟨rep_empty (by omega), ⟨by simp [G.empty], by simp [G.empty], by simp [G.empty], by simp⟩⟩,
    ⟨⟨Z.pow, Z.size, Z.lt, inv_congrP Z.inv (fun j hj => by simp at hj)⟩, by simp, by simp, by
      show 1024 ≤ (1023 : USize).toNat + 1; rw [e]; omega, by show (1023 : USize).toNat + 1 ≤ _; rw [e]; simp⟩⟩

theorem specTbl_len_le (m : Nat) : (specTbl op key valid vv vx m).length ≤ m := by
  have := lks_len_le (kkN key valid) (rowsTo 0 m)
  simpa [tbl] using this

/-- O bloco `b` como o `build` o calcula. -/
def blkOf (b : Fin (nBlocks n)) : Tbl :=
  let lo := USize.ofNat (b.val * blockSize)
  let hi := USize.ofNat (min ((b.val + 1) * blockSize) n)
  if hhi : hi.toNat ≤ n then aggBlock op key valid vv vx lo hi hhi else default

theorem foldBlocks_spec (keep : UInt64 → Bool) (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) :
    ∀ b, b ≤ nBlocks n →
      GTab ((specTbl op key valid vv vx (min (b * blockSize) n)).filter (keepE keep))
        (foldR (fun g i => merge op keep g (blkOf op key valid vv vx i)) 0 b G.empty) := by
  intro b
  induction b with
  | zero =>
    intro _
    rw [foldR_stop_of_ge _ _ _ _ (by omega)]
    have : specTbl op key valid vv vx (min (0 * blockSize) n) = [] := by simp [tbl, distinct, rowsTo]
    rw [this, List.filter_nil]; exact gtab_empty (by omega)
  | succ b ih =>
    intro hb
    rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), foldR_step _ b (b + 1) _ (by omega) (by omega),
      foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega)]
    have hbn : b * blockSize < n := by unfold nBlocks blockSize at *; omega
    have hlo : (USize.ofNat (b * blockSize)).toNat = b * blockSize := USize.toNat_ofNat_of_lt' (by omega)
    have hhi : (USize.ofNat (min ((b + 1) * blockSize) n)).toNat = min ((b + 1) * blockSize) n :=
      USize.toNat_ofNat_of_lt' (by omega)
    have hbs : (b + 1) * blockSize = b * blockSize + blockSize := Nat.succ_mul ..
    have hle : b * blockSize ≤ min ((b + 1) * blockSize) n := by omega
    have I := ih (by omega)
    rw [Nat.min_eq_left (by omega)] at I
    have GB := aggBlock_good op key valid vv vx (USize.ofNat (b * blockSize)) (USize.ofNat (min ((b + 1) * blockSize) n))
      (by rw [hhi]; omega) (by rw [hlo, hhi]; exact hle) hn hn32
    have hblk : blkOf op key valid vv vx ⟨b, by omega⟩ = aggBlock op key valid vv vx (USize.ofNat (b * blockSize))
        (USize.ofNat (min ((b + 1) * blockSize) n)) (by rw [hhi]; omega) := by
      unfold blkOf
      exact dite_eq_left_of_eq_true (eq_true (by rw [hhi]; omega))
    simp only [hblk]
    have hrw : rowsTo (USize.ofNat (b * blockSize)).toNat (USize.ofNat (min ((b + 1) * blockSize) n)).toNat =
        rowsTo (b * blockSize) (min ((b + 1) * blockSize) n) := by rw [hlo, hhi]
    rw [hrw] at GB
    unfold Good at GB
    have LB : LTab _ _ _ _ _ := ⟨GB.rep, by rw [ltbl_keys]; exact GB.meta⟩
    have hBl : (ltbl op (kkN key valid) (vvN vv) (vxN vx) (rowsTo (b * blockSize) (min ((b + 1) * blockSize) n))).length ≤
        min ((b + 1) * blockSize) n - b * blockSize := by
      rw [ltbl_len]; have := lks_len_le (kkN key valid) (rowsTo (b * blockSize) (min ((b + 1) * blockSize) n)); simpa using this
    have hTl := specTbl_len_le op key valid vv vx (b * blockSize)
    have hFl := List.length_filter_le (keepE keep) (specTbl op key valid vv vx (b * blockSize))
    have M := merge_spec op keep _ _ _ _ n I LB hn hn32 (by omega)
    have hrows : rowsTo 0 (min ((b + 1) * blockSize) n) =
        rowsTo 0 (b * blockSize) ++ rowsTo (b * blockSize) (min ((b + 1) * blockSize) n) := by
      unfold rowsTo
      have := List.range'_append_1 (s := 0) (m := b * blockSize) (n := min ((b + 1) * blockSize) n - b * blockSize)
      simp only [Nat.zero_add] at this
      rw [Nat.sub_zero, Nat.sub_zero, this]; congr 1; omega
    unfold specTbl
    rw [hrows, ← merge_tbl op (kkN key valid) (vvN vv) (vxN vx) _ _ b ?_ ?_]
    · rw [← mergeAbs_filter]; exact M
    · intro i hi
      simp [rowsTo, List.mem_range'_1] at hi
      intro e
      have : b * blockSize ≤ i := by rw [← e]; exact Nat.div_mul_le_self ..
      omega
    · intro i hi
      simp only [rowsTo, List.mem_range'_1] at hi
      exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Fundir as tabelas dos blocos, guardadas num array: a especificação, filtrada por `keep`. -/
theorem foldTabs_spec (keep : UInt64 → Bool) (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) (T : Nat) :
    GTab ((specTbl op key valid vv vx n).filter (keepE keep))
      ((parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T).foldl (merge op keep) G.empty) := by
  have hF := foldBlocks_spec op key valid vv vx keep hn hn32 (nBlocks n) (Nat.le_refl _)
  rw [Nat.min_eq_right (nBlocks_cover n)] at hF
  rw [parCombine_eq, foldR_proj (fun (a : Array Tbl) i => a.push (blkOf op key valid vv vx i)) (fun g i => merge op keep g (blkOf op key valid vv vx i)) (fun a => a.foldl (merge op keep) G.empty)
    (fun a i => by simp)]
  exact hF

theorem filter_true (S : List Ent) : S.filter (keepE fun _ => true) = S :=
  List.filter_eq_self.mpr fun _ _ => rfl

/-- **O kernel `groupAgg` calcula a especificação**, para qualquer número de tarefas `T`: mesmos
grupos, na mesma ordem, com a mesma 1ª linha, contagem e par acumulado (bit a bit). -/
theorem build_spec (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) (T : Nat) :
    (GroupAgg.build op key valid vv vx T).ng = (specTbl op key valid vv vx n).length ∧
      Rep (GroupAgg.build op key valid vv vx T).acc (specTbl op key valid vv vx n) := by
  have hlen := specTbl_len_le op key valid vv vx n
  have hser : (mergeAll op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T)).1 =
      (specTbl op key valid vv vx n).length ∧
      Rep (mergeAll op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T)).2
        (specTbl op key valid vv vx n) := by
    have h := foldTabs_spec op key valid vv vx (fun _ => true) hn hn32 T
    rw [filter_true] at h
    have h1 := h.tab.met.ngEq
    rw [List.length_map] at h1
    exact ⟨h1, h.tab.rep⟩
  have hR : (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).1 =
      (specTbl op key valid vv vx n).length ∧
      Rep (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).2
        (specTbl op key valid vv vx n) := by
    unfold fuse
    split
    · exact hser
    · rename_i hT
      have hT : 2 ≤ T := by simp at hT; omega
      cases h' : mergeParts op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) (min T 256) n with
      | none => exact hser
      | some r =>
        have hord := tbl_firsts (kkN key valid) (gacc op (vvN vv) (vxN vx)) n
        refine mergeParts_spec op _ (min T 256) n _ (by omega) (by omega)
          (by show 80 * (specTbl op key valid vv vx n).length + 2640 < _; omega) hord.1
          (fun e he => Nat.lt_trans (hord.2 e he) hn32) ?_ r h'
        have hG := fun t : Nat => foldTabs_spec op key valid vv vx
          (fun k => part (UInt64.ofNat (min T 256)) k == UInt64.ofNat t) hn hn32 T
        refine ⟨by simp [partTabs], fun t ht => ?_, fun t ht => ?_⟩
        · have := (hG t).tab.rep
          simp only [partTabs, Array.getElem_map, Array.getElem_ofFn]
          exact this
        · have := (hG t).tab.met.ngEq
          rw [List.length_map] at this
          simp only [partTabs, Array.getElem_map, Array.getElem_ofFn]
          exact this
  have hb : GroupAgg.build op key valid vv vx T =
      { ng := (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).1
        acc := (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).2
        small := by rw [hR.1]; omega
        ng_le := by rw [hR.1]; omega } := by
    have hc : (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).1 * 8 < USize.size ∧
        (fuse op (parCombine (nBlocks n) (blkOf op key valid vv vx) (fun (a : Array Tbl) L => a.push L) #[] T) T n).1 ≤ n := by
      rw [hR.1]; omega
    unfold GroupAgg.build
    exact dite_eq_left_of_eq_true (eq_true hc)
  rw [hb]
  exact hR

end
end Tabulean.GAggRep
