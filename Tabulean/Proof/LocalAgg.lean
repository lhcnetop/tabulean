import Tabulean.Proof.SlotRep
import Tabulean.Proof.SumLoop
import Tabulean.Proof.SumFloat

/-! # Um bloco: `aggHash` e `aggDirect` calculam a tabela da especificação

`Good rows t`: a tabela `t` do kernel representa `tbl kk (lacc op vv vx) rows`, isto é, os
grupos das linhas `rows` em ordem de primeira aparição, com 1ª linha, contagem e par
acumulado. `aggBlock_good`: o kernel de um bloco, por endereçamento direto ou por hash, produz
uma tabela `Good` para as linhas `[lo, hi)`. -/

namespace Tabulean.GAggRep
open Raw GAgg GAggSpec HashInv

/-- Contadores do kernel coerentes com a lista de chaves `ks`. -/
structure Meta (ks : List (Option UInt64)) (ng nullG : USize) (hasNull : Bool) : Prop where
  ngEq : ng.toNat = ks.length
  nul : hasNull = true ↔ none ∈ ks
  nulG : hasNull = true → nullG.toNat < ks.length ∧ keyAt ks nullG.toNat = none
  nd : ks.Nodup

/-- O grupo que `rehash` pula é o da chave nula (ou nenhum). -/
theorem Meta.skip {ks : List (Option UInt64)} {ng nullG : USize} {hasNull : Bool} (A : Meta ks ng nullG hasNull)
    (g : Nat) (hg : g < ks.length) : g = (if hasNull then nullG else ng).toNat ↔ keyAt ks g = none := by
  have hnd := List.pairwise_iff_getElem.mp A.nd
  cases hn : hasNull with
  | true =>
    have h := A.nulG hn
    simp only [ite_true]
    constructor
    · intro e; rw [e]; exact h.2
    · intro e
      rw [keyAt_lt hg] at e
      have e2 := h.2; rw [keyAt_lt h.1] at e2
      rcases Nat.lt_trichotomy g nullG.toNat with h' | h' | h'
      · exact absurd (e.trans e2.symm) (hnd _ _ hg h.1 h')
      · exact h'
      · exact absurd (e2.trans e.symm) (hnd _ _ h.1 hg h')
  | false =>
    simp only [Bool.false_eq_true, ite_false, A.ngEq]
    constructor
    · intro e; omega
    · intro e
      rw [keyAt_lt hg] at e
      exact absurd (A.nul.mpr (by rw [← e]; exact List.getElem_mem hg)) (by rw [hn]; simp)

section
variable {n : Nat} (key : Fin n → UInt64) (valid vv : Fin n → Bool) (vx : Fin n → UInt64)

/-- Entradas do kernel vistas como funções de `Nat` (fora de `n`, valores quaisquer). -/
def kkN (i : Nat) : Option UInt64 := if h : i < n then (if valid ⟨i, h⟩ then some (key ⟨i, h⟩) else none) else none
def vvN (i : Nat) : Bool := if h : i < n then vv ⟨i, h⟩ else false
def vxN (i : Nat) : UInt64 := if h : i < n then vx ⟨i, h⟩ else 0
end

section
variable (op : Op) (kk : Nat → Option UInt64) (vv : Nat → Bool) (vx : Nat → UInt64)

/-- Tabela local das linhas `rows`. -/
abbrev ltbl (rows : List Nat) : List (Option UInt64 × Agg) := tbl kk (lacc op vv vx) rows
/-- Chaves da tabela. -/
abbrev lks (rows : List Nat) : List (Option UInt64) := distinct (rows.map kk)

theorem ltbl_keys (rows : List Nat) : (ltbl op kk vv vx rows).map (·.1) = lks kk rows := by
  simp [tbl, List.map_map, Function.comp_def]

theorem ltbl_len (rows : List Nat) : (ltbl op kk vv vx rows).length = (lks kk rows).length := by
  simp [tbl]

theorem distinct_len_le {K : Type} [BEq K] [LawfulBEq K] (l : List K) : (distinct l).length ≤ l.length :=
  (nodup_distinct l).length_le_of_subset (fun _ h => (mem_distinct _ _).mp h)

theorem lks_len_le (rows : List Nat) : (lks kk rows).length ≤ rows.length := by
  have := distinct_len_le (rows.map kk); simpa using this

theorem lks_snoc_mem (rows : List Nat) (i : Nat) (h : kk i ∈ lks kk rows) : lks kk (rows ++ [i]) = lks kk rows := by
  unfold lks
  rw [List.map_append, List.map_cons, List.map_nil, distinct_append_single, ite_eq_left (List.contains_iff_mem.mpr h)]

theorem lks_snoc_new (rows : List Nat) (i : Nat) (h : kk i ∉ lks kk rows) : lks kk (rows ++ [i]) = lks kk rows ++ [kk i] := by
  unfold lks
  rw [List.map_append, List.map_cons, List.map_nil, distinct_append_single,
    ite_eq_right (fun e => h (List.contains_iff_mem.mp e))]

theorem ltbl_snoc_new (rows : List Nat) (i : Nat) (h : kk i ∉ lks kk rows) :
    ltbl op kk vv vx (rows ++ [i]) = ltbl op kk vv vx rows ++ [(kk i, newAgg op vv vx i)] := by
  unfold ltbl
  rw [tbl_snoc, ite_eq_right (fun e => h (List.contains_iff_mem.mp e))]

/-- O acumulador e os contadores do kernel representam a tabela das linhas `rows`. -/
structure Acc (rows : List Nat) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool) : Prop where
  rep : Rep acc (ltbl op kk vv vx rows)
  ngEq : ng.toNat = (lks kk rows).length
  nul : hasNull = true ↔ none ∈ lks kk rows
  nulG : hasNull = true → nullG.toNat < (lks kk rows).length ∧ keyAt (lks kk rows) nullG.toNat = none

variable {op kk vv vx} {rows : List Nat} {acc : ByteArray} {ng nullG : USize} {hasNull : Bool}

theorem Acc.lt (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * rows.length + 2640 < USize.size) :
    acc.size < USize.size := by
  have := A.rep.sz; rw [ltbl_len] at this; have := lks_len_le kk rows; omega

theorem Acc.keysIn (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * rows.length + 2640 < USize.size) :
    KeysIn acc (lks kk rows) := by
  have := A.rep.keysIn (A.lt hb); rwa [ltbl_keys] at this

/-- Linha de um grupo que já existe. -/
theorem Acc.old (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * rows.length + 2640 < USize.size)
    (i : Nat) (g : USize) (hg : g.toNat < (lks kk rows).length) (hk : keyAt (lks kk rows) g.toNat = kk i) :
    Acc op kk vv vx (rows ++ [i]) (upd op acc g (vv i) (vx i)) ng nullG hasNull := by
  have hmem : kk i ∈ lks kk rows := by rw [← hk, keyAt_lt hg]; exact List.getElem_mem hg
  have hks := lks_snoc_mem kk rows i hmem
  refine ⟨?_, by rw [hks]; exact A.ngEq, by rw [hks]; exact A.nul, by rw [hks]; exact A.nulG⟩
  have hgL : g.toNat < (ltbl op kk vv vx rows).length := by rw [ltbl_len]; exact hg
  apply rep_upd op A.rep (A.lt hb) g hgL vv vx i (by rw [ltbl_len, ltbl_len, hks])
  intro j hj
  have hjk : j < (lks kk rows).length := by rw [← ltbl_len op kk vv vx]; exact hj
  have hkey : (ltbl op kk vv vx rows)[j].1 = (lks kk rows)[j] := by simp [tbl]
  have e1 : ltbl op kk vv vx (rows ++ [i]) =
      (ltbl op kk vv vx rows).map fun e => (e.1, if e.1 == kk i then rowUpd op vv vx e.2 i else e.2) := by
    unfold ltbl; rw [tbl_snoc, ite_eq_left (List.contains_iff_mem.mpr hmem)]
  simp only [e1, List.getElem_map, hkey]
  by_cases e : j = g.toNat
  · subst e
    have : (lks kk rows)[g.toNat] = kk i := by rw [← hk, keyAt_lt hg]
    simp [this]
  · have : (lks kk rows)[j] ≠ kk i := by
      intro h
      rw [← hk, keyAt_lt hg] at h
      have hnd := List.pairwise_iff_getElem.mp (nodup_distinct (rows.map kk))
      rcases Nat.lt_or_gt_of_ne e with h' | h'
      · exact hnd j g.toNat hjk hg h' h
      · exact hnd g.toNat j hg hjk h' h.symm
    simp only [beq_iff_eq, this, ite_false, e]
    rw [← hkey]

theorem Acc.newRep (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * (rows.length + 1) + 2640 < USize.size)
    (i : Nat) (row : UInt64) (hrow : row = UInt64.ofNat i) (hk : kk i ∉ lks kk rows) :
    Rep (upd op (newGroup acc ng ((kk i).getD 0) row) ng (vv i) (vx i)) (ltbl op kk vv vx (rows ++ [i])) ∧
      (ng + 1).toNat = (lks kk (rows ++ [i])).length := by
  have hle := lks_len_le kk rows
  rw [ltbl_snoc_new op kk vv vx rows i hk, lks_snoc_new kk rows i hk]
  constructor
  · exact rep_newUpd op A.rep ng (by rw [ltbl_len]; exact A.ngEq) (by rw [ltbl_len]; omega) (kk i) row vv vx i hrow
  · have e1 : (1 : USize).toNat = 1 := by simp
    rw [usize_toNat_add_lt _ _ (by rw [e1, A.ngEq]; omega), e1, A.ngEq]; simp

/-- Linha de uma chave (não nula) nova. -/
theorem Acc.newKey (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * (rows.length + 1) + 2640 < USize.size)
    (i : Nat) (row : UInt64) (hrow : row = UInt64.ofNat i) {k : UInt64} (hki : kk i = some k) (hk : some k ∉ lks kk rows) :
    Acc op kk vv vx (rows ++ [i]) (upd op (newGroup acc ng k row) ng (vv i) (vx i)) (ng + 1) nullG hasNull := by
  have h := A.newRep hb i row hrow (by rw [hki]; exact hk)
  have hks := lks_snoc_new kk rows i (by rw [hki]; exact hk)
  rw [hki] at h hks
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [hks, A.nul]; simp
  · intro hn
    have := A.nulG hn
    rw [hks, keyAt_append_left this.1]
    exact ⟨by simp; omega, this.2⟩

/-- Primeira linha de chave nula. -/
theorem Acc.newNull (A : Acc op kk vv vx rows acc ng nullG hasNull) (hb : 80 * (rows.length + 1) + 2640 < USize.size)
    (i : Nat) (row : UInt64) (hrow : row = UInt64.ofNat i) (hki : kk i = none) (hk : none ∉ lks kk rows) :
    Acc op kk vv vx (rows ++ [i]) (upd op (newGroup acc ng 0 row) ng (vv i) (vx i)) (ng + 1) ng true := by
  have h := A.newRep hb i row hrow (by rw [hki]; exact hk)
  have hks := lks_snoc_new kk rows i (by rw [hki]; exact hk)
  rw [hki] at h hks
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [hks]; simp
  · intro _
    rw [hks, A.ngEq, keyAt_concat]
    exact ⟨by simp, rfl⟩

theorem Acc.meta (A : Acc op kk vv vx rows acc ng nullG hasNull) : Meta (lks kk rows) ng nullG hasNull :=
  ⟨A.ngEq, A.nul, A.nulG, nodup_distinct _⟩

theorem acc_empty (hs : 2640 < USize.size) : Acc op kk vv vx [] (zeros64 320) 0 0 false :=
  ⟨rep_empty hs, by simp [distinct], by simp [distinct], by simp⟩

end

/-- Linhas `[lo, i)`. -/
abbrev rowsTo (lo i : Nat) : List Nat := List.range' lo (i - lo)

theorem rowsTo_succ (lo i : Nat) (h : lo ≤ i) : rowsTo lo (i + 1) = rowsTo lo i ++ [i] := by
  unfold rowsTo
  rw [show i + 1 - lo = (i - lo) + 1 by omega, List.range'_concat]
  simp [show lo + (i - lo) = i by omega]

section
variable {n : Nat} (op : Op) (key : Fin n → UInt64) (valid vv : Fin n → Bool) (vx : Fin n → UInt64)

/-- A tabela `t` do kernel representa os grupos das linhas `rows`. -/
def Good (rows : List Nat) (t : Tbl) : Prop :=
  Acc op (kkN key valid) (vvN vv) (vxN vx) rows t.acc t.ng t.nullG t.hasNull

/-- Índice hash de um bloco, com tamanho linear no número de grupos e carga ≤ 1/2. O kernel
não confere a carga ao criar o grupo nulo (que não ocupa slot), daí a folga de um grupo. -/
structure HIdx (slots : ByteArray) (mask : USize) (ks : List (Option UInt64)) (hasNull : Bool) : Prop where
  core : SCore slots mask ks
  load : 2 * ks.length ≤ mask.toNat + 3
  load' : hasNull = false → 2 * ks.length ≤ mask.toNat + 1
  big : 1024 ≤ mask.toNat + 1
  small : mask.toNat + 1 ≤ 4 * ks.length + 1024

theorem u64_row (i : USize) : i.toUInt64 = UInt64.ofNat i.toNat := by
  apply UInt64.toNat_inj.mp
  simp

theorem grow_mask (mask : USize) (h : 2 * (mask.toNat + 1) < USize.size) :
    (mask * 2 + 1).toNat + 1 = 2 * (mask.toNat + 1) := by
  have e1 : (1 : USize).toNat = 1 := by simp
  have e2 : (2 : USize).toNat = 2 := by simp
  have h2 : (mask * 2).toNat = mask.toNat * 2 := by rw [usize_toNat_mul_lt _ _ (by rw [e2]; omega), e2]
  rw [usize_toNat_add_lt _ _ (by rw [e1, h2]; omega), e1, h2]; omega

theorem overload (mask ng : USize) (h1 : ng.toNat * 2 < USize.size) (h2 : mask.toNat + 1 < USize.size) :
    ng * 2 > mask + 1 ↔ mask.toNat + 1 < ng.toNat * 2 := by
  have e1 : (1 : USize).toNat = 1 := by simp
  have e2 : (2 : USize).toNat = 2 := by simp
  rw [GT.gt, USize.lt_iff_toNat_lt, usize_toNat_mul_lt _ _ (by rw [e2]; exact h1),
    usize_toNat_add_lt _ _ (by rw [e1]; exact h2), e1, e2]

/-- Índice depois de um grupo novo, com crescimento da tabela se passar da carga 1/2. -/
theorem HIdx.grow {ks : List (Option UInt64)} {acc slots : ByteArray} {mask ng nullG : USize} {hasNull : Bool}
    (A : Meta ks ng nullG hasNull) (KI : KeysIn acc ks) (hb : 128 * ks.length + 16384 < USize.size)
    (h32 : ks.length < 2 ^ 31) (C : SCore slots mask ks) (hbig : 1024 ≤ mask.toNat + 1)
    (hsm : mask.toNat + 1 ≤ 4 * ks.length + 1024)
    (hpre : 2 * ks.length ≤ mask.toNat + 5) (hov : ng * 2 > mask + 1) :
    HIdx (rehash acc 0 ng (if hasNull then nullG else ng) (mask * 2 + 1) (zeros32 ((mask * 2 + 1).toNat + 1)))
      (mask * 2 + 1) ks hasNull := by
  have hng := A.ngEq
  have hov' := (overload mask ng (by omega) (by omega)).mp hov
  have hM := grow_mask mask (by omega)
  obtain ⟨m, hm⟩ := C.pow
  refine ⟨?_, by omega, fun _ => by omega, by omega, by omega⟩
  apply rehash_spec KI A.nd ng _ hng (fun g hg => A.skip g hg) (by omega) (by omega)
    _ 0 _ rfl (by simp)
  have Z := score_zeros (mask * 2 + 1) ks ⟨m + 1, by rw [hM, hm, Nat.pow_succ]; omega⟩ (by omega)
  exact ⟨Z.pow, Z.size, Z.lt, inv_congrP Z.inv (fun j _ => by simp)⟩

theorem aggHash_good (lo : Nat) (hi : USize) (hhi : hi.toNat ≤ n) (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) :
    ∀ (r : Nat) (i : USize) (slots : ByteArray) (mask : USize) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool),
      hi.toNat - i.toNat = r → lo ≤ i.toNat → i.toNat ≤ hi.toNat →
      Good op key valid vv vx (rowsTo lo i.toNat) { acc, ng, nullG, hasNull } →
      HIdx slots mask (lks (kkN key valid) (rowsTo lo i.toNat)) hasNull →
      Good op key valid vv vx (rowsTo lo hi.toNat) (aggHash op key valid vv vx i hi hhi slots mask acc ng nullG hasNull) := by
  intro r
  induction r with
  | zero =>
    intro i slots mask acc ng nullG hasNull hr _ hih A _
    unfold aggHash
    rw [dite_eq_right_of_eq_false (eq_false (by rw [USize.lt_iff_toNat_lt]; omega))]
    rwa [show hi.toNat = i.toNat by omega]
  | succ r ih =>
    intro i slots mask acc ng nullG hasNull hr hlo hih A H
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hs := usize_toNat_succ i hi hlt
    have hrl : (rowsTo lo i.toNat).length = i.toNat - lo := by simp
    have hsucc := rowsTo_succ lo i.toNat hlo
    have hle := lks_len_le (kkN key valid) (rowsTo lo i.toNat)
    have hvv : vv ⟨i.toNat, hin⟩ = vvN vv i.toNat := by simp [vvN, hin]
    have hvx : vx ⟨i.toNat, hin⟩ = vxN vx i.toNat := by simp [vxN, hin]
    unfold Good at A
    dsimp only at A
    have KI := A.keysIn (by omega)
    unfold aggHash
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [hvv, hvx]
    by_cases hv : valid ⟨i.toNat, hin⟩ = true
    · simp only [hv, ite_true]
      have hki : kkN key valid i.toNat = some (key ⟨i.toNat, hin⟩) := by simp [kkN, hin, hv]
      generalize key ⟨i.toNat, hin⟩ = k at hki
      simp only [u32_beq_zero, decide_eq_true_eq]
      by_cases hmem : some k ∈ lks (kkN key valid) (rowsTo lo i.toNat)
      · -- grupo existente
        obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hmem
        have hp := probe_mem H.core KI hj hjk
        simp only [probeK] at hp
        rw [ite_eq_right (by omega)]
        have hc := KI.cap; have hl := KI.lt
        have hg := (slot_idx acc (rd32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1)))
          (by omega) (by rw [hp]; omega) hl).1
        rw [hp] at hg
        have hg' : ((rd32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1))).toUSize - 1).toNat = j := by
          rw [hg]; omega
        have A' := Acc.old A (by omega) i.toNat _ (by rw [hg']; exact hj) (by rw [hg', keyAt_lt hj, hjk, hki])
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        apply ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]; exact H
      · -- grupo novo
        have hne : ∀ j < (lks (kkN key valid) (rowsTo lo i.toNat)).length,
            keyP (lks (kkN key valid) (rowsTo lo i.toNat)) j = true →
              keyG (lks (kkN key valid) (rowsTo lo i.toNat)) j ≠ k := fun j hj hP e =>
          hmem (mem_iff_keyAt.mpr ⟨j, hj, keyP_G hP e⟩)
        have hp := (probe_not_mem H.core KI hne).1
        simp only [probeK] at hp
        rw [ite_eq_left hp]
        have A' := Acc.newKey A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        have hng := A.ngEq
        have hng' := A'.ngEq
        have hld := H.load; have hbg := H.big; have hsm := H.small
        have hlen : (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])).length =
            (lks (kkN key valid) (rowsTo lo i.toNat)).length + 1 := by rw [hks]; simp
        have C' : SCore (wr32 slots (probe slots acc k ((Hash.mix k).toUSize &&& mask) mask (mask.toNat + 1)) (ng + 1).toUInt32)
            mask (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])) := by
          rw [hks]
          exact H.core.insert KI hmem (by omega) _ (by
            rw [USize.toNat_toUInt32, hng', hlen]; exact Nat.mod_eq_of_lt (by omega))
        split
        · rename_i hov
          apply ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
          · rw [hs, hsucc]; exact A'
          · rw [hs, hsucc]
            exact HIdx.grow A'.meta (A'.keysIn (by simp; omega)) (by omega) (by omega) C' hbg (by omega) (by omega) hov
        · rename_i hov
          rw [overload _ _ (by omega) (by omega)] at hov
          apply ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
          · rw [hs, hsucc]; exact A'
          · rw [hs, hsucc]
            exact ⟨C', by omega, fun _ => by omega, hbg, by omega⟩
    · simp only [hv, Bool.false_eq_true, ite_false]
      have hki : kkN key valid i.toNat = none := by simp [kkN, hin, hv]
      by_cases hnl : hasNull = true
      · simp only [hnl, ite_true]
        have hN := A.nulG hnl
        have hmem := A.nul.mp hnl
        have A' := Acc.old A (by omega) i.toNat nullG hN.1 (by rw [hN.2, hki])
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        simp only [hnl] at A'
        rw [hnl] at H
        apply ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]; exact H
      · simp only [hnl, Bool.false_eq_true, ite_false]
        have hmem : none ∉ lks (kkN key valid) (rowsTo lo i.toNat) := fun h => hnl (A.nul.mpr h)
        have A' := Acc.newNull A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        have hng := A.ngEq
        have hld := H.load; have hbg := H.big; have hsm := H.small
        have hlen : (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])).length =
            (lks (kkN key valid) (rowsTo lo i.toNat)).length + 1 := by rw [hks]; simp
        have C' : SCore slots mask (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])) := by
          rw [hks]; exact H.core.addNull
        have hld' := H.load' (by simpa using hnl)
        apply ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc]
          exact ⟨C', by omega, (fun h => by cases h), hbg, by omega⟩

/-- Índice direto: o slot `k - mn` guarda o grupo da chave `k`, para toda chave da faixa. -/
structure DIdx (slots : ByteArray) (mn mx : UInt64) (ks : List (Option UInt64)) : Prop where
  size : slots.size = ((mx - mn).toNat + 1) * 4
  rng : (mx - mn).toNat < 65536
  ok : ∀ k, mn ≤ k → k ≤ mx →
    (slotS slots (k - mn).toNat = 0 → some k ∉ ks) ∧
    (slotS slots (k - mn).toNat ≠ 0 → slotS slots (k - mn).toNat - 1 < ks.length ∧
      keyAt ks (slotS slots (k - mn).toNat - 1) = some k)

theorem off_le {mn mx k : UInt64} (h1 : mn ≤ k) (h2 : k ≤ mx) : (k - mn).toNat ≤ (mx - mn).toNat := by
  have h3 := UInt64.le_iff_toNat_le.mp h1
  have h4 := UInt64.le_iff_toNat_le.mp h2
  rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

theorem off_inj {mn k k' : UInt64} (h1 : mn ≤ k) (h2 : mn ≤ k') (h : (k - mn).toNat = (k' - mn).toNat) : k = k' := by
  have h3 := UInt64.le_iff_toNat_le.mp h1
  have h4 := UInt64.le_iff_toNat_le.mp h2
  rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_sub_of_le _ _ h2] at h
  exact UInt64.toNat_inj.mp (by omega)

theorem off_usize {mn k : UInt64} (h : (k - mn).toNat < 65536) : (k - mn).toUSize.toNat = (k - mn).toNat := by
  rw [UInt64.toNat_toUSize]
  apply Nat.mod_eq_of_lt
  have : 2 ^ 32 ≤ USize.size := USize.le_size
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  omega

theorem didx_empty (mn mx : UInt64) (hr : (mx - mn).toNat < 65536) :
    DIdx (zeros32 ((mx - mn).toNat + 1)) mn mx [] where
  size := by simp
  rng := hr
  ok := fun k _ _ => by
    have : 2 ^ 32 ≤ USize.size := USize.le_size
    have h0 : slotS (zeros32 ((mx - mn).toNat + 1)) (k - mn).toNat = 0 := by
      unfold slotS; rw [read32_zeros _ _ (by omega)]; rfl
    exact ⟨fun _ => by simp, fun h => absurd h0 h⟩

theorem DIdx.addNull {slots : ByteArray} {mn mx : UInt64} {ks : List (Option UInt64)} (D : DIdx slots mn mx ks) :
    DIdx slots mn mx (ks ++ [none]) where
  size := D.size
  rng := D.rng
  ok := fun k h1 h2 => by
    have := D.ok k h1 h2
    refine ⟨fun h => by simpa using this.1 h, fun h => ?_⟩
    have := this.2 h
    rw [keyAt_append_left this.1]
    exact ⟨by simp; omega, this.2⟩

theorem DIdx.insert {slots : ByteArray} {mn mx : UInt64} {ks : List (Option UInt64)} (D : DIdx slots mn mx ks)
    {k : UInt64} (h1 : mn ≤ k) (h2 : k ≤ mx) (v : UInt32) (hv : v.toNat = ks.length + 1) :
    DIdx (wr32 slots (k - mn).toUSize v) mn mx (ks ++ [some k]) where
  size := by rw [size_wr32]; exact D.size
  rng := D.rng
  ok := fun k' h1' h2' => by
    have hr := D.rng
    have hsz := D.size
    have hl : 2 ^ 32 ≤ USize.size := USize.le_size
    have ho := off_le h1 h2
    have hrd : slotS (wr32 slots (k - mn).toUSize v) (k' - mn).toNat =
        if k' = k then ks.length + 1 else slotS slots (k' - mn).toNat := by
      unfold slotS
      rw [wr32_eq _ _ _ (by omega), off_usize (by omega)]
      by_cases e : k' = k
      · subst e; rw [W32.read_write_self _ _ _ (by omega) (by omega), hv, ite_eq_left rfl]
      · rw [W32.read_write_ne _ _ _ _ (fun h => e (off_inj h1' h1 h.symm)), ite_eq_right e]
    rw [hrd]
    by_cases e : k' = k
    · subst e
      simp [keyAt_concat]
    · simp only [e, ite_false]
      have := D.ok k' h1' h2'
      refine ⟨fun h => by simpa [e] using this.1 h, fun h => ?_⟩
      have := this.2 h
      rw [keyAt_append_left this.1]
      exact ⟨by simp; omega, this.2⟩

theorem aggDirect_good (lo : Nat) (hi : USize) (hhi : hi.toNat ≤ n) (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31)
    (mn mx : UInt64) (hkr : ∀ i (h : i < n), lo ≤ i → i < hi.toNat → valid ⟨i, h⟩ = true → mn ≤ key ⟨i, h⟩ ∧ key ⟨i, h⟩ ≤ mx) :
    ∀ (r : Nat) (i : USize) (slots acc : ByteArray) (ng nullG : USize) (hasNull : Bool),
      hi.toNat - i.toNat = r → lo ≤ i.toNat → i.toNat ≤ hi.toNat →
      Good op key valid vv vx (rowsTo lo i.toNat) { acc, ng, nullG, hasNull } →
      DIdx slots mn mx (lks (kkN key valid) (rowsTo lo i.toNat)) →
      Good op key valid vv vx (rowsTo lo hi.toNat) (aggDirect op key valid vv vx mn i hi hhi slots acc ng nullG hasNull) := by
  intro r
  induction r with
  | zero =>
    intro i slots acc ng nullG hasNull hr _ hih A _
    unfold aggDirect
    rw [dite_eq_right_of_eq_false (eq_false (by rw [USize.lt_iff_toNat_lt]; omega))]
    rwa [show hi.toNat = i.toNat by omega]
  | succ r ih =>
    intro i slots acc ng nullG hasNull hr hlo hih A D
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hs := usize_toNat_succ i hi hlt
    have hrl : (rowsTo lo i.toNat).length = i.toNat - lo := by simp
    have hsucc := rowsTo_succ lo i.toNat hlo
    have hle := lks_len_le (kkN key valid) (rowsTo lo i.toNat)
    have hvv : vv ⟨i.toNat, hin⟩ = vvN vv i.toNat := by simp [vvN, hin]
    have hvx : vx ⟨i.toNat, hin⟩ = vxN vx i.toNat := by simp [vxN, hin]
    unfold Good at A
    dsimp only at A
    have KI := A.keysIn (by omega)
    unfold aggDirect
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [hvv, hvx]
    by_cases hv : valid ⟨i.toNat, hin⟩ = true
    · simp only [hv, ite_true]
      have hki : kkN key valid i.toNat = some (key ⟨i.toNat, hin⟩) := by simp [kkN, hin, hv]
      obtain ⟨hk1, hk2⟩ := hkr i.toNat hin hlo (by omega) hv
      generalize key ⟨i.toNat, hin⟩ = k at hki hk1 hk2
      have hl32 : 2 ^ 32 ≤ USize.size := USize.le_size
      have hrg := D.rng; have hdsz := D.size; have hol := off_le hk1 hk2
      have hrd : (rd32 slots (k - mn).toUSize).toNat = slotS slots (k - mn).toNat := by
        rw [rd32_eq _ _ (by omega), off_usize (by omega)]; rfl
      simp only [u32_beq_zero, decide_eq_true_eq]
      have hok := D.ok k hk1 hk2
      by_cases h0 : slotS slots (k - mn).toNat = 0
      · rw [ite_eq_left (by rw [hrd]; exact h0)]
        have hmem := hok.1 h0
        have A' := Acc.newKey A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        have hng' := A'.ngEq
        have hlen : (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])).length =
            (lks (kkN key valid) (rowsTo lo i.toNat)).length + 1 := by rw [hks]; simp
        apply ih _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]
          exact D.insert hk1 hk2 _ (by rw [USize.toNat_toUInt32, hng', hlen]; exact Nat.mod_eq_of_lt (by omega))
      · rw [ite_eq_right (by rw [hrd]; exact h0)]
        obtain ⟨hj, hjk⟩ := hok.2 h0
        have hc := KI.cap; have hl := KI.lt
        have hg := (slot_idx acc (rd32 slots (k - mn).toUSize) (by omega) (by rw [hrd]; omega) hl).1
        rw [hrd] at hg
        have A' := Acc.old A (by omega) i.toNat _ (by rw [hg]; exact hj) (by rw [hg, hjk, hki])
        have hmem : some k ∈ lks (kkN key valid) (rowsTo lo i.toNat) := mem_iff_keyAt.mpr ⟨_, hj, hjk⟩
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        apply ih _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]; exact D
    · simp only [hv, Bool.false_eq_true, ite_false]
      have hki : kkN key valid i.toNat = none := by simp [kkN, hin, hv]
      by_cases hnl : hasNull = true
      · simp only [hnl, ite_true]
        have hN := A.nulG hnl
        have hmem := A.nul.mp hnl
        have A' := Acc.old A (by omega) i.toNat nullG hN.1 (by rw [hN.2, hki])
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        simp only [hnl] at A'
        apply ih _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]; exact D
      · simp only [hnl, Bool.false_eq_true, ite_false]
        have hmem : none ∉ lks (kkN key valid) (rowsTo lo i.toNat) := fun h => hnl (A.nul.mpr h)
        have A' := Acc.newNull A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        apply ih _ _ _ _ _ _ (by omega) (by omega) (by omega)
        · rw [hs, hsucc]; exact A'
        · rw [hs, hsucc, hks]; exact D.addNull

/-- No fim, as somas voltam a `acc`, que fica igual, palavra por palavra, ao acumulador `a`. -/
theorem Par.fin {rows : List Nat} {acc a : ByteArray} {fs : FloatArray} {ng nullG : USize} {hasNull : Bool} (P : Par acc fs a ng.toNat)
    (hs : a.size < USize.size) (A : Good .sumF key valid vv vx rows { acc := a, ng, nullG, hasNull }) :
    Good .sumF key valid vv vx rows { acc := gravaSomas fs 0 ng acc, ng, nullG, hasNull } := by
  have hlen : (ltbl .sumF (kkN key valid) (vvN vv) (vxN vx) rows).length = ng.toNat := by rw [ltbl_len]; exact A.ngEq.symm
  have hc := A.rep.cap
  rw [hlen] at hc
  dsimp only at hc
  obtain ⟨z, R⟩ := gravaSomas_spec fs ng P.fsz _ 0 acc rfl (by rw [P.sz]; exact hc) (by rw [P.sz]; exact hs)
  have e : ∀ w, W64.read (gravaSomas fs 0 ng acc) w = W64.read a w := by
    intro w
    rw [R, P.rd w]
    have h0 : (0 : USize).toNat = 0 := by simp
    by_cases h3 : w % 5 = 3
    · rw [ite_eq_left h3]
      by_cases h : w / 5 < ng.toNat
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), P.z w h3, fat_oob _ _ (by rw [P.fsz]; omega), zeroBits]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]
  have R := A.rep
  dsimp only at R
  exact ⟨⟨by rw [z, P.sz]; exact R.al, by rw [z, P.sz]; exact R.sz, by rw [z, P.sz]; exact R.cap, fun j h => by rw [e]; exact R.key j h,
    fun j h => by rw [e]; exact R.first j h, fun j h => by rw [e]; exact R.len j h, fun j h => by rw [e]; exact R.s j h,
    fun j h => by rw [e]; exact R.c j h, fun w h => by rw [e]; exact R.zero w h⟩, A.ngEq, A.nul, A.nulG⟩

/-- **O laço com as somas em `FloatArray` calcula a tabela da especificação**, como `aggDirect_good`. -/
theorem aggFloat_good (lo : Nat) (hi : USize) (hhi : hi.toNat ≤ n) (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31)
    (mn mx : UInt64) (hkr : ∀ i (h : i < n), lo ≤ i → i < hi.toNat → valid ⟨i, h⟩ = true → mn ≤ key ⟨i, h⟩ ∧ key ⟨i, h⟩ ≤ mx) :
    ∀ (r : Nat) (i : USize) (slots acc : ByteArray) (fs : FloatArray) (a : ByteArray) (ng nullG : USize) (hasNull : Bool),
      hi.toNat - i.toNat = r → lo ≤ i.toNat → i.toNat ≤ hi.toNat →
      Good .sumF key valid vv vx (rowsTo lo i.toNat) { acc := a, ng, nullG, hasNull } → Par acc fs a ng.toNat →
      DIdx slots mn mx (lks (kkN key valid) (rowsTo lo i.toNat)) →
      Good .sumF key valid vv vx (rowsTo lo hi.toNat) (aggFloat key valid vv vx mn i hi hhi slots acc fs ng nullG hasNull) := by
  intro r
  induction r with
  | zero =>
    intro i slots acc fs a ng nullG hasNull hr _ hih A P _
    have hs : a.size < USize.size := Acc.lt A (by have := lks_len_le (kkN key valid) (rowsTo lo i.toNat); have : (rowsTo lo i.toNat).length = i.toNat - lo := by simp
                                                  omega)
    unfold aggFloat
    rw [dite_eq_right_of_eq_false (eq_false (by rw [USize.lt_iff_toNat_lt]; omega))]
    rw [show hi.toNat = i.toNat by omega]
    exact P.fin key valid vv vx hs A
  | succ r ih =>
    intro i slots acc fs a ng nullG hasNull hr hlo hih A P D
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hs := usize_toNat_succ i hi hlt
    have hrl : (rowsTo lo i.toNat).length = i.toNat - lo := by simp
    have hsucc := rowsTo_succ lo i.toNat hlo
    have hle := lks_len_le (kkN key valid) (rowsTo lo i.toNat)
    have hvv : vv ⟨i.toNat, hin⟩ = vvN vv i.toNat := by simp [vvN, hin]
    have hvx : vx ⟨i.toNat, hin⟩ = vxN vx i.toNat := by simp [vxN, hin]
    unfold Good at A
    dsimp only at A
    have KI := A.keysIn (by omega)
    have hs' : a.size < USize.size := A.lt (by omega)
    have hlen := ltbl_len .sumF (kkN key valid) (vvN vv) (vxN vx) (rowsTo lo i.toNat)
    have hng := A.ngEq
    have hcp := A.rep.cap
    unfold aggFloat
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [hvv, hvx, FloatDecode.decode_eq]
    by_cases hv : valid ⟨i.toNat, hin⟩ = true
    · simp only [hv, ite_true]
      have hki : kkN key valid i.toNat = some (key ⟨i.toNat, hin⟩) := by simp [kkN, hin, hv]
      obtain ⟨hk1, hk2⟩ := hkr i.toNat hin hlo (by omega) hv
      generalize key ⟨i.toNat, hin⟩ = k at hki hk1 hk2
      have hl32 : 2 ^ 32 ≤ USize.size := USize.le_size
      have hrg := D.rng; have hdsz := D.size; have hol := off_le hk1 hk2
      have hrd : (rd32 slots (k - mn).toUSize).toNat = slotS slots (k - mn).toNat := by
        rw [rd32_eq _ _ (by omega), off_usize (by omega)]; rfl
      simp only [u32_beq_zero, decide_eq_true_eq]
      have hok := D.ok k hk1 hk2
      by_cases h0 : slotS slots (k - mn).toNat = 0
      · rw [ite_eq_left (by rw [hrd]; exact h0)]
        have hmem := hok.1 h0
        have A' := Acc.newKey A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        have hng' := A'.ngEq
        have hlen : (lks (kkN key valid) (rowsTo lo i.toNat ++ [i.toNat])).length =
            (lks (kkN key valid) (rowsTo lo i.toNat)).length + 1 := by rw [hks]; simp
        refine ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hs, hsucc]; exact A') ?_ ?_
        · rw [hng', hlen, ← hng]; exact P.new A.rep (by omega) (by omega) k i.toUInt64 (vvN vv i.toNat) (vxN vx i.toNat)
        · rw [hs, hsucc, hks]
          exact D.insert hk1 hk2 _ (by rw [USize.toNat_toUInt32, hng', hlen]; exact Nat.mod_eq_of_lt (by omega))
      · rw [ite_eq_right (by rw [hrd]; exact h0)]
        obtain ⟨hj, hjk⟩ := hok.2 h0
        have hc := KI.cap; have hl := KI.lt
        have hg := (slot_idx a (rd32 slots (k - mn).toUSize) (by omega) (by rw [hrd]; omega) hl).1
        rw [hrd] at hg
        have A' := Acc.old A (by omega) i.toNat _ (by rw [hg]; exact hj) (by rw [hg, hjk, hki])
        have hmem : some k ∈ lks (kkN key valid) (rowsTo lo i.toNat) := mem_iff_keyAt.mpr ⟨_, hj, hjk⟩
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        have P' := P.upd ((rd32 slots (k - mn).toUSize).toUSize - 1) (by rw [hng]; rw [hg]; exact hj) (vvN vv i.toNat) (vxN vx i.toNat) (by omega) hs' (by omega)
        cases hv1 : vvN vv i.toNat <;> rw [hv1] at P' A' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at P' ⊢ <;>
          exact ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hs, hsucc]; exact A') P' (by rw [hs, hsucc, hks]; exact D)
    · simp only [hv, Bool.false_eq_true, ite_false]
      have hki : kkN key valid i.toNat = none := by simp [kkN, hin, hv]
      by_cases hnl : hasNull = true
      · simp only [hnl, ite_true]
        have hN := A.nulG hnl
        have hmem := A.nul.mp hnl
        have A' := Acc.old A (by omega) i.toNat nullG hN.1 (by rw [hN.2, hki])
        have hks := lks_snoc_mem (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        simp only [hnl] at A'
        have P' := P.upd nullG (by rw [hng]; exact hN.1) (vvN vv i.toNat) (vxN vx i.toNat) (by omega) hs' (by omega)
        cases hv1 : vvN vv i.toNat <;> rw [hv1] at P' A' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at P' ⊢ <;>
          exact ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hs, hsucc]; exact A') P' (by rw [hs, hsucc, hks]; exact D)
      · simp only [hnl, Bool.false_eq_true, ite_false]
        have hmem : none ∉ lks (kkN key valid) (rowsTo lo i.toNat) := fun h => hnl (A.nul.mpr h)
        have A' := Acc.newNull A (by omega) i.toNat i.toUInt64 (u64_row i) hki hmem
        have hks := lks_snoc_new (kkN key valid) (rowsTo lo i.toNat) i.toNat (by rw [hki]; exact hmem)
        rw [hki] at hks
        refine ih _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hs, hsucc]; exact A') ?_ ?_
        · have hng' := A'.ngEq
          rw [hng', hks, List.length_append, ← hng]; exact P.new A.rep (by omega) (by omega) 0 i.toUInt64 (vvN vv i.toNat) (vxN vx i.toNat)
        · rw [hs, hsucc, hks]; exact D.addNull

/-- `keyRange` cobre as chaves válidas do intervalo (e só alarga a faixa inicial). -/
theorem keyRange_spec (hi : USize) (hhi : hi.toNat ≤ n) :
    ∀ (r : Nat) (i : USize) (mn mx : UInt64), hi.toNat - i.toNat = r →
      (Hash.keyRange key valid i hi hhi mn mx).1 ≤ mn ∧ mx ≤ (Hash.keyRange key valid i hi hhi mn mx).2 ∧
      ∀ j (h : j < n), i.toNat ≤ j → j < hi.toNat → valid ⟨j, h⟩ = true →
        (Hash.keyRange key valid i hi hhi mn mx).1 ≤ key ⟨j, h⟩ ∧ key ⟨j, h⟩ ≤ (Hash.keyRange key valid i hi hhi mn mx).2 := by
  intro r
  induction r with
  | zero =>
    intro i mn mx hr
    unfold Hash.keyRange
    rw [dite_eq_right_of_eq_false (eq_false (by rw [USize.lt_iff_toNat_lt]; omega))]
    exact ⟨UInt64.le_refl _, UInt64.le_refl _, fun j _ h1 h2 => by omega⟩
  | succ r ih =>
    intro i mn mx hr
    have hlt : i < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hin : i.toNat < n := by omega
    have hs := usize_toNat_succ i hi hlt
    unfold Hash.keyRange
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    by_cases hv : valid ⟨i.toNat, hin⟩ = true
    · simp only [hv, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (if key ⟨i.toNat, hin⟩ < mn then key ⟨i.toNat, hin⟩ else mn)
        (if key ⟨i.toNat, hin⟩ > mx then key ⟨i.toNat, hin⟩ else mx) (by omega)
      generalize Hash.keyRange key valid (i + 1) hi hhi _ _ = p at h1 h2 h3 ⊢
      have a1 : p.1 ≤ mn ∧ p.1 ≤ key ⟨i.toNat, hin⟩ := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at h1 ⊢
        split at h1 <;> omega
      have a2 : mx ≤ p.2 ∧ key ⟨i.toNat, hin⟩ ≤ p.2 := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, GT.gt] at h2 ⊢
        split at h2 <;> omega
      refine ⟨a1.1, a2.1, fun j h hj1 hj2 hvj => ?_⟩
      by_cases e : j = i.toNat
      · subst e; exact ⟨a1.2, a2.2⟩
      · exact h3 j h (by omega) hj2 hvj
    · simp only [hv, Bool.false_eq_true, ite_false]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) mn mx (by omega)
      refine ⟨h1, h2, fun j h hj1 hj2 hvj => ?_⟩
      by_cases e : j = i.toNat
      · subst e; exact absurd hvj hv
      · exact h3 j h (by omega) hj2 hvj

/-- **Um bloco do kernel = a especificação local** das linhas `[lo, hi)`. -/
theorem aggBlock_good (lo hi : USize) (hhi : hi.toNat ≤ n) (hle : lo.toNat ≤ hi.toNat)
    (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) :
    Good op key valid vv vx (rowsTo lo.toNat hi.toNat) (aggBlock op key valid vv vx lo hi hhi) := by
  have h0 : rowsTo lo.toNat lo.toNat = [] := by simp [rowsTo]
  have hk0 : lks (kkN key valid) [] = [] := by simp [distinct]
  have E : Good op key valid vv vx (rowsTo lo.toNat lo.toNat) { acc := zeros64 320, ng := 0, nullG := 0, hasNull := false } := by
    rw [h0]; exact acc_empty (by omega)
  obtain ⟨_, _, hkr⟩ := keyRange_spec key valid hi hhi _ lo 0xFFFFFFFFFFFFFFFF 0 rfl
  unfold aggBlock
  generalize Hash.keyRange key valid lo hi hhi 0xFFFFFFFFFFFFFFFF 0 = p at hkr
  obtain ⟨mn, mx⟩ := p
  dsimp only at hkr ⊢
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hr : (mx - mn).toNat < 65536 := by have := UInt64.lt_iff_toNat_lt.mp hc.2; simpa using this
    have D := aggDirect_good op key valid vv vx lo.toNat hi hhi hn hn32 mn mx
      (fun i h h1 h2 hv => hkr i h h1 h2 hv) _ lo (zeros32 ((mx - mn).toNat + 1)) _ _ _ _ rfl (Nat.le_refl _) hle E
      (by rw [h0, hk0]; exact didx_empty mn mx hr)
    cases op with
    | sumF =>
      dsimp only
      split
      · rw [(aggSum_eq key valid vv vx mn hi hhi _ lo _ _ _ _ _ rfl).1]; exact D
      · exact aggFloat_good key valid vv vx lo.toNat hi hhi hn hn32 mn mx (fun i h h1 h2 hv => hkr i h h1 h2 hv) _ lo _ _ _ _ _ _ _ rfl
          (Nat.le_refl _) hle E par_empty (by rw [h0, hk0]; exact didx_empty mn mx hr)
    | _ => exact D
  · apply aggHash_good op key valid vv vx lo.toNat hi hhi hn hn32 _ lo _ _ _ _ _ _ rfl (Nat.le_refl _) hle E
    rw [h0, hk0]
    have e : (1023 : USize).toNat = 1023 := by simp
    have Z := score_zeros (1023 : USize) [] ⟨10, by rw [e]⟩ (by rw [e]; omega)
    rw [e] at Z
    exact ⟨⟨Z.pow, Z.size, Z.lt, inv_congrP Z.inv (fun j hj => by simp at hj)⟩, by simp, by simp, by rw [e]; omega, by rw [e]; simp⟩

end
end Tabulean.GAggRep
