import Tabulean.Api.PartSum

/-! # As tabelas do kernel a partir das linhas já numeradas

O kernel `groupAgg` refaz os grupos em cada passada. Com as linhas numeradas uma vez (`Parts`), somar é só ir à posição do grupo.
`PartBase c` é a numeração de `c`, com a primeira linha e o número de linhas de cada grupo; `PartBase.tabOf` dá, para cada agregação, a mesma
tabela que `tabOf` (`GroupOf`), e o resto do `agg` não muda.

`PartBase.of` confere que os números seguem a ordem da primeira linha dos grupos. Disso sai que o grupo `j` da especificação tem o número `j`. -/

namespace Tabulean
open Raw GAgg

namespace Parts
variable {n : Nat}

/-- Dobra com uma operação associativa de neutro 0: por blocos de linhas, se as tabelas das tarefas couberem no número de linhas; senão, por
partição, em até 8 tarefas: cada uma relê o número de todas as linhas. -/
@[inline] def foldA (p : Parts n) (op : UInt64 → UInt64 → UInt64) (val : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  if T * p.ng ≤ n then
    Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) op 0 val p.small (by omega) T
  else p.foldP (fun a i => op a (val i)) 0 (Nat.le_refl 8) h (min T 8)

theorem get_foldA (p : Parts n) (op : UInt64 → UInt64 → UInt64) (val : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (lid : ∀ a, op 0 a = a) (rid : ∀ a, op a 0 = a) (x : Fin p.ng) :
    (p.foldA op val h T).get x = (p.rowsOf x.val).foldl (fun a i => op a (val i)) 0 := by
  unfold foldA
  split
  · rw [Cells.get_fold _ _ _ _ _ _ _ _ assoc lid rid]
    congr 1
  · rw [p.get_foldP]

/-- As linhas em que `ok` vale. -/
theorem foldl_conta (l : List (Fin n)) (ok : Fin n → Bool) (a : Nat) :
    l.foldl (fun (acc : UInt64) i => acc + if ok i then 1 else 0) (UInt64.ofNat a) = UInt64.ofNat (a + (l.filter ok).length) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.filter_cons]
    cases ok i with
    | false => simp only [Bool.false_eq_true, ite_false, UInt64.add_zero]; exact ih a
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, show UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) from (UInt64.ofNat_add ..).symm, ih, List.length_cons]
      congr 1; omega

/-- O primeiro não zero. -/
@[inline] def primeiro (a b : UInt64) : UInt64 := if a == 0 then b else a

theorem foldl_primeiro (l : List (Fin n)) (hn : n < 2 ^ 32) (a : UInt64) :
    l.foldl (fun a i => primeiro a (UInt64.ofNat i.val + 1)) a = if a == 0 then (match l with | [] => 0 | i :: _ => UInt64.ofNat i.val + 1) else a := by
  induction l generalizing a with
  | nil => by_cases h : a = 0 <;> simp [h]
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    have hne : UInt64.ofNat i.val + 1 ≠ 0 := by
      intro e
      have e := congrArg UInt64.toNat e
      have := i.isLt
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at e
      simp at e; omega
    unfold primeiro
    by_cases h : a = 0
    · simp [h, hne]
    · simp [h]

/-- A primeira linha (mais um) de cada partição, numa passada: numa numeração pela ordem, a linha `k` é a primeira da partição `prox`, a próxima
sem linha, exatamente quando tem esse número. Só escreve nas primeiras, em posições seguidas. `none` se um número vem fora de ordem. -/
def firstGo (p : Parts n) (nU : USize) (hn : nU.toNat = n) (k : USize) (prox : UInt32) (st : ByteArray) : Option ByteArray :=
  if h : k < nU then
    let g := p.gid.get ⟨k.toNat, hn ▸ USize.lt_iff_toNat_lt.mp h⟩
    if g < prox then firstGo p nU hn (k + 1) prox st
    else if g == prox then firstGo p nU hn (k + 1) (prox + 1) (wr64 st prox.toUSize (k.toUInt64 + 1))
    else none
  else some st
termination_by n - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k nU h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- A primeira linha de uma lista, mais um. -/
def cab (l : List (Fin n)) : UInt64 := match l with | [] => 0 | i :: _ => UInt64.ofNat i.val + 1

theorem cab_append (l r : List (Fin n)) (h : l ≠ []) : cab (l ++ r) = cab l := by cases l with | nil => exact absurd rfl h | cons => rfl

theorem firstGo_spec (p : Parts n) (hn32 : n < 2 ^ 31) (hng : p.ng ≤ n) (nU : USize) (hn : nU.toNat = n) (k : USize) (prox : UInt32) (st : ByteArray)
    (hs : st.size = p.ng * 8) (hs' : p.ng * 8 < USize.size) (hk : k.toNat ≤ n) (hpk : prox.toNat ≤ k.toNat)
    (A : ∀ i : Fin n, i.val < k.toNat → p.g i < prox.toNat) (C : ∀ j < prox.toNat, p.seg 0 k.toNat j ≠ [])
    (B : ∀ j < p.ng, W64.read st j = cab (p.seg 0 k.toNat j)) (st' : ByteArray) (e : p.firstGo nU hn k prox st = some st') :
    st'.size = p.ng * 8 ∧ ∀ j < p.ng, W64.read st' j = cab (p.rowsOf j) := by
  induction k, prox, st using firstGo.induct (p := p) (nU := nU) (hn := hn) with
  | case1 k prox st h g hg ih =>
    rw [firstGo, dite_eq_left h] at e
    simp only [show p.gid.get ⟨k.toNat, _⟩ < prox from hg, ite_true] at e
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    let i : Fin n := ⟨k.toNat, hn ▸ hlt⟩
    have hg : p.g i < prox.toNat := UInt32.lt_iff_toNat_lt.mp hg
    have s := fun x => p.seg_succ 0 x i (Nat.zero_le _)
    refine ih hs (by omega) (by omega) (fun r hr => ?_) (fun j hj => ?_) (fun j hj => ?_) e
    · rcases Nat.lt_or_ge r.val k.toNat with h1 | h1
      · exact A r h1
      · rw [show r = i from Fin.ext (by show r.val = k.toNat; omega)]; exact hg
    · rw [e1, show k.toNat = i.val from rfl, s]; exact fun h => C j hj (List.append_eq_nil_iff.mp h).1
    · rw [e1, show k.toNat = i.val from rfl, s, B j hj]
      by_cases hj' : p.g i = j
      · exact (cab_append _ _ (C j (by omega))).symm
      · rw [ite_eq_right hj', List.append_nil]
  | case2 k prox st h g hg1 hg ih =>
    rw [firstGo, dite_eq_left h] at e
    simp only [show ¬ p.gid.get ⟨k.toNat, _⟩ < prox from hg1, show (p.gid.get ⟨k.toNat, _⟩ == prox) = true from hg, ite_true, ite_false] at e
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    let i : Fin n := ⟨k.toNat, hn ▸ hlt⟩
    have hg : p.g i = prox.toNat := congrArg UInt32.toNat (beq_iff_eq.mp hg)
    have hgn : p.g i < p.ng := p.lt i
    have s := fun x => p.seg_succ 0 x i (Nat.zero_le _)
    have ep : (prox + 1).toNat = prox.toNat + 1 := by
      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by show prox.toNat + 1 < 2 ^ 32; omega)
    have e0 : p.seg 0 k.toNat prox.toNat = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by
      have h1 := A r (p.mem_seg _ _ _ r hr).2
      have h2 : p.g r = prox.toNat := by unfold seg at hr; simpa using (List.mem_filter.mp hr).2
      omega
    refine ih (by simp [hs]) (by omega) (by omega) (fun r hr => ?_) (fun j hj => ?_) (fun j hj => ?_) e
    · rcases Nat.lt_or_ge r.val k.toNat with h1 | h1
      · have := A r h1; omega
      · rw [show r = i from Fin.ext (by show r.val = k.toNat; omega)]; omega
    · rw [e1, show k.toNat = i.val from rfl, s]
      by_cases hj' : p.g i = j
      · rw [ite_eq_left hj']; simp
      · exact fun h => C j (by omega) (List.append_eq_nil_iff.mp h).1
    · rw [wr64_eq _ _ _ (by omega), UInt32.toNat_toUSize, rw64 _ _ _ _ (by omega) (by omega), e1, show k.toNat = i.val from rfl, s]
      by_cases hj' : prox.toNat = j
      · rw [ite_eq_left hj', ite_eq_left (hg.trans hj'), ← hj', show i.val = k.toNat from rfl, e0]
        show k.toUInt64 + 1 = UInt64.ofNat k.toNat + 1
        congr 1
        apply UInt64.toNat_inj.mp
        rw [USize.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
      · rw [ite_eq_right hj', ite_eq_right (by omega), List.append_nil]; exact B j hj
  | case3 k prox st h g hg1 hg =>
    rw [firstGo, dite_eq_left h] at e
    simp only [show ¬ p.gid.get ⟨k.toNat, _⟩ < prox from hg1, show (p.gid.get ⟨k.toNat, _⟩ == prox) = false by simpa using hg, ite_false, Bool.false_eq_true] at e
    cases e
  | case4 k prox st h =>
    rw [firstGo, dite_eq_right h] at e
    cases e
    have hkn : k.toNat = n := by have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h'); omega
    exact ⟨hs, fun j hj => by rw [B j hj, hkn, seg_all _ _ _ (Nat.le_refl _)]⟩

/-- A primeira linha, mais um, de cada partição. Com poucas partições, por blocos; com muitas, numa passada só, que não espera a memória. -/
def firstRowOf (p : Parts n) (hn : n < 2 ^ 31) (h : n * 8 < USize.size) (T : Nat) : Option { f : Buf UInt64 p.ng // ∀ x, f.get x = cab (p.rowsOf x.val) } :=
  if T * p.ng ≤ n then
    some ⟨p.foldA primeiro (fun i => UInt64.ofNat i.val + 1) h T, fun x => by
      rw [p.get_foldA _ _ h T (fun a b c => by unfold primeiro; by_cases h : a = 0 <;> simp [h]) (fun a => by simp [primeiro])
        (fun a => by unfold primeiro; by_cases h : a = 0 <;> simp [h]), foldl_primeiro _ (by omega)]
      unfold cab; rfl⟩
  else if hng : p.ng ≤ n then
    match e : p.firstGo (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0 0 (zeros64 p.ng) with
    | none => none
    | some st =>
      have R := p.firstGo_spec hn hng _ (toNat_ofNat_lt (by omega)) 0 0 _ (by simp) p.small (by simp) (by simp) (fun i h => by simp at h) (fun j h => by simp at h)
        (fun j hj => by rw [read_zeros64 _ _ p.small, show ((0 : USize).toNat) = 0 by simp, seg_self]; rfl) st e
      some ⟨⟨st, R.1, by rw [R.1]; exact p.small⟩, fun x => R.2 x.val x.isLt⟩
  else none

end Parts

/-! ## A ordem dos números -/

theorem distinct_nums (ks : List Nat) (m : Nat) (F : Nat → Nat) (hlt : ∀ k ∈ ks, k < m) (hF : ∀ j < m, ks[F j]? = some j)
    (hmin : ∀ j < m, ∀ i < F j, ks[i]? ≠ some j) (hinc : ∀ i j, i < j → j < m → F i < F j) : distinct ks = List.range m := by
  have key : ∀ r, r ≤ ks.length → ∃ t ≤ m, distinct (ks.take r) = List.range t ∧ ∀ j < m, (j < t ↔ F j < r) := by
    intro r hr
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, by simp [distinct], fun j _ => by omega⟩
    | succ r ih =>
      obtain ⟨t, ht, e, hj⟩ := ih (by omega)
      have hk : ks[r]? = some ks[r] := List.getElem?_eq_getElem (by omega)
      have hkm := hlt ks[r] (List.getElem_mem _)
      rw [List.take_add_one, hk, Option.toList_some, distinct_append_single]
      by_cases hc : ks[r] < t
      · refine ⟨t, ht, ?_, fun j h => ?_⟩
        · rw [ite_eq_left, e]
          rw [List.contains_iff_mem, e]; exact List.mem_range.mpr hc
        · rw [hj j h]
          constructor
          · omega
          · intro h1
            rcases Nat.lt_or_ge (F j) r with h2 | h2
            · exact h2
            · have : F j = r := by omega
              have e2 := hF j h
              rw [this, hk] at e2
              have e2 := Option.some.inj e2
              have := (hj _ hkm).mp hc
              rw [e2] at this; omega
      · have hFr : F ks[r] = r := by
          have h1 : ¬ F ks[r] < r := fun h => hc ((hj _ hkm).mpr h)
          rcases Nat.lt_or_ge r (F ks[r]) with h2 | h2
          · exact absurd hk (hmin _ hkm r h2)
          · omega
        have hkt : ks[r] = t := by
          rcases Nat.lt_or_ge t ks[r] with h2 | h2
          · have := hinc t _ h2 hkm
            have := (hj t (by omega)).mpr (by omega)
            omega
          · omega
        refine ⟨t + 1, by omega, ?_, fun j h => ?_⟩
        · rw [ite_eq_right, e, hkt, List.range_succ]
          rw [List.contains_iff_mem, e]; exact fun h => hc (List.mem_range.mp h)
        · rcases Nat.lt_trichotomy j t with h1 | h1 | h1
          · have := (hj j h).mp h1; omega
          · rw [h1, ← hkt, hFr]; omega
          · have := hinc t j h1 h
            rw [← hkt, hFr] at this; omega
  obtain ⟨t, ht, e, hj⟩ := key ks.length (Nat.le_refl _)
  rw [List.take_length] at e
  rw [e]
  congr 1
  rcases Nat.lt_or_ge t m with h | h
  · have := (hj t h).mpr (by obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp (hF t h); exact h2)
    omega
  · omega

section
variable {k : DType} {n : Nat}

/-- As linhas numeradas, com a primeira de cada grupo (mais um) e quantas são. -/
structure PartBase (c : Column k n) where
  p : Parts n
  first : Buf UInt64 p.ng
  cnt : Buf UInt64 p.ng
  ng : p.ng = (grp c).length
  rows : ∀ j (h : j < (grp c).length), (grp c)[j].2 = p.rowsOf j
  hfirst : ∀ j (h : j < (grp c).length), first.get ⟨j, ng ▸ h⟩ = UInt64.ofNat (grp c)[j].1.val + 1
  hcnt : ∀ x : Fin p.ng, cnt.get x = UInt64.ofNat (p.rowsOf x.val).length

/-- A primeira linha de cada número cresce com ele? -/
def emOrdem {m : Nat} (first : Buf UInt64 m) (T : Nat) : Bool :=
  allRows (fun j : Fin m => first.get j != 0 && (if hj : 0 < j.val then decide (first.get ⟨j.val - 1, by omega⟩ < first.get j) else true)) T

theorem emOrdem_spec {m : Nat} {first : Buf UInt64 m} {T : Nat} (h : emOrdem first T = true) :
    (∀ j, first.get j ≠ 0) ∧ ∀ i j : Fin m, i.val < j.val → first.get i < first.get j := by
  have h := allRows_spec _ _ h
  refine ⟨fun j => by have := (Bool.and_eq_true_iff.mp (h j)).1; simpa using this, fun i j => ?_⟩
  obtain ⟨j, hj⟩ := j
  intro hij
  induction j with
  | zero => simp at hij
  | succ j ih =>
    have := (Bool.and_eq_true_iff.mp (h ⟨j + 1, hj⟩)).2
    simp only [Nat.zero_lt_succ, dite_true, Nat.add_sub_cancel, decide_eq_true_eq] at this
    rcases Nat.lt_or_ge i.val j with h1 | h1
    · exact UInt64.lt_trans (ih (by omega) h1) this
    · have e : i = ⟨j, by omega⟩ := Fin.ext (by simp at hij ⊢; omega)
      rw [e]; exact this

/-- A numeração de `c`, se os números seguem a ordem dos grupos. -/
def PartBase.of (c : Column k n) (p : Parts n) (hp : ∀ i j, (p.g i == p.g j) = (c.get i == c.get j)) (h : n * 8 < USize.size) (T : Nat) :
    Option (PartBase c) :=
  if hn : n < 2 ^ 31 then
  match p.firstRowOf hn h T with
  | none => none
  | some ⟨first, hf⟩ =>
  if hc : n < 2 ^ 32 ∧ emOrdem first T = true then
    let cnt := p.foldA (· + ·) (fun _ => 1) h T
    have hf : ∀ x : Fin p.ng, first.get x = match p.rowsOf x.val with | [] => 0 | i :: _ => UInt64.ofNat i.val + 1 := hf
    have hv : ∀ i : Fin n, (UInt64.ofNat i.val + 1).toNat = i.val + 1 := fun i => by
      have := i.isLt
      have := hc.1
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
      exact Nat.mod_eq_of_lt (by show i.val + 1 < 2 ^ 64; omega)
    have key : ∀ x : Fin p.ng, ∃ i l, p.rowsOf x.val = i :: l ∧ (first.get x).toNat = i.val + 1 := fun x => by
      have h1 := (emOrdem_spec hc.2).1 x
      have h2 := hf x
      cases e : p.rowsOf x.val with
      | nil => rw [e] at h2; exact absurd h2 h1
      | cons i l => rw [e] at h2; exact ⟨i, l, rfl, by rw [h2]; exact hv i⟩
    have hd : distinct ((List.finRange n).map p.g) = List.range p.ng := by
      refine distinct_nums _ p.ng (fun j => if hj : j < p.ng then (first.get ⟨j, hj⟩).toNat - 1 else 0) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; exact p.lt i
      · intro j hj
        obtain ⟨i, l, e1, e2⟩ := key ⟨j, hj⟩
        have hi : i ∈ p.rowsOf j := by rw [e1]; exact List.mem_cons_self ..
        have hi : p.g i = j := by simpa [Parts.rowsOf] using hi
        simp only [hj, dite_true, e2, Nat.add_sub_cancel]
        simp [hi]
      · intro j hj r hr
        obtain ⟨i, l, e1, e2⟩ := key ⟨j, hj⟩
        simp only [hj, dite_true, e2, Nat.add_sub_cancel] at hr
        have hrn : r < n := by have := i.isLt; omega
        simp only [List.getElem?_map, List.getElem?_eq_getElem (show r < (List.finRange n).length by simpa using hrn), Option.map_some, List.getElem_finRange]
        intro e
        have hm : (⟨r, hrn⟩ : Fin n) ∈ p.rowsOf j := List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using e⟩
        have hs : (p.rowsOf j).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
        rw [e1] at hm hs
        rcases List.mem_cons.mp hm with h | h
        · have := congrArg Fin.val h; simp at this; omega
        · have : i.val < r := (List.pairwise_cons.mp hs).1 _ h; omega
      · intro i j hij hj
        have h1 := (emOrdem_spec hc.2).2 ⟨i, by omega⟩ ⟨j, hj⟩ hij
        have h2 := (emOrdem_spec hc.2).1 ⟨i, by omega⟩
        have h3 := UInt64.lt_iff_toNat_lt.mp h1
        have h4 : (first.get ⟨i, by omega⟩).toNat ≠ 0 := fun e => h2 (UInt64.toNat_inj.mp e)
        simp only [hj, show i < p.ng by omega, dite_true]; omega
    have hg : (grp c).map (fun q => (p.g q.1, q.2)) = (List.range p.ng).map fun k => (k, p.rowsOf k) := by
      rw [← groupList_grp c p.g (fun i j => (hp i j).symm), groupList_eq, hd]; rfl
    have hng : p.ng = (grp c).length := by have := congrArg List.length hg; simpa using this.symm
    have hr : ∀ j (h : j < (grp c).length), (grp c)[j].2 = p.rowsOf j := fun j h => by
      have := List.getElem_of_eq hg (show j < _ by simpa using h)
      simp only [List.getElem_map, List.getElem_range] at this
      exact congrArg Prod.snd this
    some ⟨p, first, cnt, hng, hr, fun j h => by
      obtain ⟨ys, e⟩ := grp_head c _ (List.getElem_mem h)
      rw [hf, ← hr j h, e], fun x => by
      rw [p.get_foldA _ _ h T UInt64.add_assoc (fun _ => UInt64.zero_add _) (fun _ => UInt64.add_zero _)]
      have := Parts.foldl_conta (p.rowsOf x.val) (fun _ => true) 0
      rw [List.filter_eq_self.mpr fun _ _ => rfl] at this
      simpa using this⟩
  else none
  else none

namespace PartBase
variable {c : Column k n}

/-- A tabela do kernel com o par `(s, v)` de cada grupo. A palavra 0, a chave, ninguém lê. -/
@[inline] def tab (B : PartBase c) (hn : KernelFits n) (s v : Buf UInt64 B.p.ng) (T : Nat) : GroupAgg n :=
  have hle : B.p.ng ≤ n := B.ng ▸ grp_len_le c
  let acc : Buf UInt64 (B.p.ng * 5) := Buf.ofFnT (B.p.ng * 5) (fun i =>
    let j : Fin B.p.ng := ⟨i.val / 5, by have := i.isLt; omega⟩
    match i.val % 5 with
    | 0 => 0
    | 1 => B.first.get j - 1
    | 2 => B.cnt.get j
    | 3 => s.get j
    | _ => v.get j) (by have := hn.1; show _ * 8 < _; omega) T
  ⟨B.p.ng, acc.bytes, B.p.small, hle⟩

theorem tab_groupOf (B : PartBase c) (hn : KernelFits n) (s v : Buf UInt64 B.p.ng) (T : Nat) (op : Op) (w : Fin n → Option UInt64)
    (hs : ∀ x : Fin B.p.ng, (s.get x, v.get x) = op.blocks ((B.p.rowsOf x.val).map fun i => (w i, i.val))) : GroupOf c op w (B.tab hn s v T) := by
  have hle : B.p.ng ≤ n := B.ng ▸ grp_len_le c
  have hN := hn.1
  have raw : ∀ j (hj : j < B.p.ng) f (hf : f < 5), (B.tab hn s v T).raw j f =
      match f with | 0 => 0 | 1 => B.first.get ⟨j, hj⟩ - 1 | 2 => B.cnt.get ⟨j, hj⟩ | 3 => s.get ⟨j, hj⟩ | _ => v.get ⟨j, hj⟩ := by
    intro j hj f hf
    unfold GroupAgg.raw tab
    simp only
    rw [rd64_eq _ _ (Buf.lt_usize _), toNat_ofNat_lt (by omega)]
    refine (Buf.get_ofFnT (B.p.ng * 5) _ _ T ⟨j * 5 + f, by omega⟩).trans ?_
    have e1 : (j * 5 + f) / 5 = j := by omega
    have e2 : (j * 5 + f) % 5 = f := by omega
    simp only [e1, e2]
    rcases f with _ | _ | _ | _ | _ | f
    all_goals first | rfl | omega
  refine ⟨B.ng, fun j h => ?_, fun j h => ?_, fun j h => ?_⟩
  · rw [raw j (B.ng ▸ h) 1 (by omega)]
    simp only [B.hfirst j h]
    exact UInt64.add_sub_cancel _ _
  · rw [raw j (B.ng ▸ h) 2 (by omega)]
    simp only [B.hcnt, B.rows j h]
  · rw [raw j (B.ng ▸ h) 3 (by omega), raw j (B.ng ▸ h) 4 (by omega), B.rows j h]
    exact hs ⟨j, B.ng ▸ h⟩

/-- O melhor de dois valores com os bits invertidos. O zero (nenhum valor) é neutro dos dois lados. -/
@[inline] def melhor (mx : Bool) (a b : UInt64) : UInt64 := if a == 0 then b else if b == 0 then a else ~~~(pickF mx (~~~a) (~~~b))

/-- Os bits invertidos, ou zero para `NaN`, que nunca é escolhido. -/
@[inline] def semNaN (x : UInt64) : UInt64 := if (Float.ofBits x).isNaN then 0 else ~~~x

theorem zero_melhor (mx : Bool) (a : UInt64) : melhor mx 0 a = a := rfl

theorem melhor_zero (mx : Bool) (a : UInt64) : melhor mx a 0 = a := by unfold melhor; by_cases h : a = 0 <;> simp [h]

theorem melhor_ne (mx : Bool) {a b : UInt64} (ha : a ≠ 0) (hb : b ≠ 0) : melhor mx a b = ~~~(pickF mx (~~~a) (~~~b)) ∧ melhor mx a b ≠ 0 := by
  have e : melhor mx a b = ~~~(pickF mx (~~~a) (~~~b)) := by simp [melhor, ha, hb]
  refine ⟨e, ?_⟩
  rw [e]; unfold pickF; split <;> simpa

theorem melhor_assoc (mx : Bool) (a b c : UInt64) : melhor mx (melhor mx a b) c = melhor mx a (melhor mx b c) := by
  by_cases ha : a = 0
  · rw [ha, zero_melhor, zero_melhor]
  by_cases hb : b = 0
  · rw [hb, melhor_zero, zero_melhor]
  by_cases hc : c = 0
  · rw [hc, melhor_zero, melhor_zero]
  obtain ⟨e1, n1⟩ := melhor_ne mx ha hb
  obtain ⟨e2, n2⟩ := melhor_ne mx hb hc
  rw [(melhor_ne mx n1 hc).1, (melhor_ne mx ha n2).1, e1, e2]
  simp only [UInt64.not_not, pickF_assoc]

theorem melhor_semNaN (mx : Bool) (s x : UInt64) : ~~~(pickF mx (~~~s) x) = melhor mx s (semNaN x) := by
  unfold semNaN
  cases hx : (Float.ofBits x).isNaN with
  | true =>
    rw [ite_eq_left rfl, melhor_zero]
    unfold pickF
    cases h : betterF mx (~~~s) x with
    | false => simp
    | true => have := fBetter_nan ((betterF_eq ..).symm.trans h); rw [hx] at this; cases this
  | false =>
    rw [ite_eq_right (by simp)]
    by_cases hs : s = 0
    · rw [hs, zero_melhor]
      unfold pickF
      rw [show betterF mx (~~~0) x = true from (betterF_eq ..).trans (fBetter_of_nan nan_ones hx)]; rfl
    · have hx0 : ~~~x ≠ 0 := fun e => by
        have : x = ~~~0 := by rw [← e, UInt64.not_not]
        rw [this, nan_ones] at hx; cases hx
      rw [(melhor_ne mx hs hx0).1, UInt64.not_not]

/-- A tabela de uma operação sobre os valores `vx i` em que `vv i` vale. Se valem todos (`todos`), os não nulos são as linhas. -/
@[inline] def build (B : PartBase c) (hn : KernelFits n) (op : Op) (todos : Bool) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) :
    GroupAgg n :=
  let v := if todos then B.cnt else B.p.foldA (· + ·) (fun i => if vv i then 1 else 0) h T
  let s := match op with
    | .count => Buf.ofFnT B.p.ng (fun _ => 0) B.p.small T
    | .sumF => B.p.sumF vv vx h T
    | .sumI => B.p.foldA (· + ·) (fun i => if vv i then vx i else 0) h T
    | .maxU => B.p.foldA (fun a b => if a < b then b else a) (fun i => if vv i then vx i else 0) h T
    | .minU => B.p.foldA (fun a b => if a < b then b else a) (fun i => if vv i then ~~~vx i else 0) h T
    | .minF => B.p.foldA (melhor false) (fun i => if vv i then semNaN (vx i) else 0) h T
    | .maxF => B.p.foldA (melhor true) (fun i => if vv i then semNaN (vx i) else 0) h T
  B.tab hn s v T

theorem maior_assoc (a b c : UInt64) : (if (if a < b then b else a) < c then c else if a < b then b else a) =
    if a < (if b < c then c else b) then (if b < c then c else b) else a := by
  simp only [UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals first | rfl | (apply UInt64.toNat_inj.mp; omega)

theorem maior_zero (a : UInt64) : (if 0 < a then a else 0) = a := by
  split
  · rfl
  · rename_i h; rw [UInt64.lt_iff_toNat_lt] at h; apply UInt64.toNat_inj.mp; simp at h ⊢; omega

theorem zero_maior (a : UInt64) : (if a < 0 then 0 else a) = a := ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; simp)

/-- A primeira palavra de `Op.run`, por uma operação de neutro 0. -/
theorem run_fst (op : Op) (f : UInt64 → UInt64 → UInt64) (e : UInt64 → UInt64) (rid : ∀ a, f a 0 = a) (hf : ∀ s c x, op.addS s c x = f s (e x))
    (vv : Fin n → Bool) (vx : Fin n → UInt64) (l : List (Fin n)) :
    (op.run (l.map (Parts.ent vv vx))).1 = l.foldl (fun a i => f a (if vv i then e (vx i) else 0)) 0 := by
  have : ∀ (l : List (Fin n)) (p : Op.St), ((l.map (Parts.ent vv vx)).foldl op.addO p).1 = l.foldl (fun a i => f a (if vv i then e (vx i) else 0)) p.1 := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons i l ih =>
      intro p
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
      congr 1
      unfold Parts.ent Op.addO
      cases vv i
      · simp [rid]
      · simp [Op.add, hf]
  exact this l (0, 0)

theorem build_of (B : PartBase c) (hn : KernelFits n) (op : Op) (todos : Bool) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat)
    (w : Fin n → Option UInt64) (hw : ∀ i, w i = if vv i then some (vx i) else none) (ht : todos = true → ∀ i, vv i = true) :
    GroupOf c op w (B.build hn op todos vv vx h T) := by
  have hle : B.p.ng ≤ n := B.ng ▸ grp_len_le c
  refine B.tab_groupOf hn _ _ T op w fun x => ?_
  have hl : ((B.p.rowsOf x.val).map fun i => (w i, i.val)) = (B.p.rowsOf x.val).map (Parts.ent vv vx) := by
    simp only [hw]; rfl
  rw [hl]
  refine Prod.ext ?_ ?_
  · have hN := hn.1
    cases op with
    | count =>
      simp only [Buf.get_ofFnT]
      have : ∀ (l : List (Option UInt64 × Nat)), Op.count.blocks l = Op.count.run l :=
        Op.blocks_eq_run _ (fun p => by simp [Op.mrg, Op.mrgS, Op.mrgC]) (fun p q x => by simp [Op.mrg, Op.add, Op.mrgS, Op.mrgC, Op.addS, Op.addC, UInt64.add_assoc])
      rw [this, run_fst .count (fun a _ => a) id (fun _ => rfl) (fun _ _ _ => rfl)]
      generalize B.p.rowsOf x.val = l
      symm
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    | sumF => exact B.p.get_sumF vv vx h (by omega) T x
    | sumI =>
      rw [sumI_run, run_fst .sumI (· + ·) id (fun _ => UInt64.add_zero _) (fun _ _ _ => rfl)]
      exact B.p.get_foldA _ _ h T UInt64.add_assoc (fun _ => UInt64.zero_add _) (fun _ => UInt64.add_zero _) x
    | maxU =>
      rw [show ∀ l, Op.maxU.blocks l = Op.maxU.run l from extU_run true, run_fst .maxU (fun a b => if a < b then b else a) id zero_maior (fun _ _ _ => rfl)]
      exact B.p.get_foldA _ _ h T maior_assoc maior_zero zero_maior x
    | minU =>
      rw [show ∀ l, Op.minU.blocks l = Op.minU.run l from extU_run false, run_fst .minU (fun a b => if a < b then b else a) (~~~ ·) zero_maior (fun _ _ _ => rfl)]
      exact B.p.get_foldA _ _ h T maior_assoc maior_zero zero_maior x
    | minF =>
      rw [show ∀ l, Op.minF.blocks l = Op.minF.run l from extF_run false, run_fst .minF (melhor false) semNaN (melhor_zero _)
        (fun s _ x => melhor_semNaN false s x)]
      exact B.p.get_foldA _ _ h T (melhor_assoc _) (zero_melhor _) (melhor_zero _) x
    | maxF =>
      rw [show ∀ l, Op.maxF.blocks l = Op.maxF.run l from extF_run true, run_fst .maxF (melhor true) semNaN (melhor_zero _)
        (fun s _ x => melhor_semNaN true s x)]
      exact B.p.get_foldA _ _ h T (melhor_assoc _) (zero_melhor _) (melhor_zero _) x
  · rw [Op.blocks_snd]
    have e : (((B.p.rowsOf x.val).map (Parts.ent vv vx)).filter fun e => e.1.isSome).length = ((B.p.rowsOf x.val).filter vv).length := by
      rw [List.filter_map, List.length_map]
      congr 2; funext i; simp only [Function.comp, Parts.ent]; cases vv i <;> rfl
    rw [e]
    simp only
    split
    · rename_i h'
      rw [B.hcnt, List.filter_eq_self.mpr fun i _ => ht h' i]
    · rw [B.p.get_foldA _ _ h T UInt64.add_assoc (fun _ => UInt64.zero_add _) (fun _ => UInt64.add_zero _)]
      have := Parts.foldl_conta (B.p.rowsOf x.val) vv 0
      simpa using this

/-! As linhas numeradas podem ser algumas das de uma tabela maior, de `N` linhas: `sel` diz qual é cada uma, e os valores são lidos lá,
sem copiá-los (`Api/GroupPicked.lean`). Com a tabela toda, `sel` é a identidade (`tabOf`). -/

variable {N : Nat}

/-- `build` dos valores de uma coluna, nas linhas `sel`. -/
@[inline] def col (B : PartBase c) (hn : KernelFits n) (op : Op) {t : DType} (sel : Fin n → Fin N) (v : Column t N) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) : GroupAgg n :=
  match v.valid with
  | none => B.build hn op true (fun _ => true) vx h T
  | some b => B.build hn op false (fun i => b.get (sel i)) vx h T

theorem col_of (B : PartBase c) (hn : KernelFits n) (op : Op) {t : DType} (sel : Fin n → Fin N) (v : Column t N) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) :
    GroupOf c op (fun i => if v.validAt (sel i) then some (vx i) else none) (B.col hn op sel v vx h T) := by
  unfold col
  split
  · rename_i hv
    exact B.build_of hn op _ _ _ h T _ (fun i => by rw [Column.validAt, hv]) (fun _ _ => rfl)
  · rename_i b hv
    exact B.build_of hn op _ _ _ h T _ (fun i => by rw [Column.validAt, hv]) (fun e => by cases e)

/-- `col` de `min` ou `max` de um tipo exato. -/
@[specialize] def ext (B : PartBase c) (hn : KernelFits n) (mx : Bool) {t : DType} (sel : Fin n → Fin N) (v : Column t N) (h : n * 8 < USize.size) (T : Nat) : Option (GroupAgg n) := go t.prim v.data
where
  @[specialize] go : (p : Prim) → p.layout.Store N → Option (GroupAgg n)
  | .bool, d => some (cor fun i => if Bitmap.get d (sel i) then 1 else 0)
  | .int32, d => some (cor fun i => (Buf.get d (sel i) : UInt32).toInt32.toInt64.toUInt64 + 0x8000000000000000)
  | .int8, d => some (cor fun i => Prim.ordCode .int8 (Buf.get d (sel i)))
  | .int16, d => some (cor fun i => Prim.ordCode .int16 (Buf.get d (sel i)))
  | .uint8, d => some (cor fun i => Prim.ordCode .uint8 (Buf.get d (sel i)))
  | .uint16, d => some (cor fun i => Prim.ordCode .uint16 (Buf.get d (sel i)))
  | .uint32, d => some (cor fun i => Prim.ordCode .uint32 (Buf.get d (sel i)))
  | .uint64, d => some (cor fun i => Prim.ordCode .uint64 (Buf.get d (sel i)))
  | .int64, d => some (cor fun i => (Buf.get d (sel i) : UInt64) + 0x8000000000000000)
  | _, _ => none
  @[inline] cor (vx : Fin n → UInt64) : GroupAgg n := if mx then B.col hn .maxU sel v vx h T else B.col hn .minU sel v vx h T

/-- `col` da soma em 64 bits dos inteiros de `Prim.sums64`. -/
@[specialize] def sumN (B : PartBase c) (hn : KernelFits n) {t : DType} (sel : Fin n → Fin N) (v : Column t N) (h : n * 8 < USize.size) (T : Nat) : Option (GroupAgg n) := go t.prim v.data
where
  @[specialize] go : (p : Prim) → p.layout.Store N → Option (GroupAgg n)
  | .int8, d => some (B.col hn .sumI sel v (fun i => Prim.wide .int8 (Buf.get d (sel i))) h T)
  | .int16, d => some (B.col hn .sumI sel v (fun i => Prim.wide .int16 (Buf.get d (sel i))) h T)
  | .uint8, d => some (B.col hn .sumI sel v (fun i => Prim.wide .uint8 (Buf.get d (sel i))) h T)
  | .uint16, d => some (B.col hn .sumI sel v (fun i => Prim.wide .uint16 (Buf.get d (sel i))) h T)
  | .uint32, d => some (B.col hn .sumI sel v (fun i => Prim.wide .uint32 (Buf.get d (sel i))) h T)
  | .uint64, d => some (B.col hn .sumI sel v (fun i => Prim.wide .uint64 (Buf.get d (sel i))) h T)
  | _, _ => none

/-- A tabela do kernel para os valores de `v` nas linhas `sel`. -/
@[specialize] def tabAt (B : PartBase c) (hn : KernelFits n) (sel : Fin n → Fin N) : {t : DType} → KernIn t → Column t N → (h : n * 8 < USize.size) → Nat → Option (GroupAgg n)
  | _, .sumF, v, h, T => some (B.col hn .sumF sel v (fun i => Buf.get v.data (sel i)) h T)
  | _, .sum64, v, h, T => some (B.col hn .sumI sel v (fun i => (DType.load .int64 v.data (sel i)).toUInt64) h T)
  | _, .sum32, v, h, T => some (B.col hn .sumI sel v (fun i => (DType.load .int32 v.data (sel i)).toInt64.toUInt64) h T)
  | _, .sumN _, v, h, T => B.sumN hn sel v h T
  | _, .ext mx _, v, h, T => B.ext hn mx sel v h T
  | _, .extF mx, v, h, T => some (if mx then B.col hn .maxF sel v (fun i => Buf.get v.data (sel i)) h T else B.col hn .minF sel v (fun i => Buf.get v.data (sel i)) h T)
  | _, .valid, v, h, T | _, .none, v, h, T => some (B.col hn .count sel v (fun _ => 0) h T)

theorem ext_spec (B : PartBase c) (hn : KernelFits n) (mx : Bool) {t : DType} (ht : t.prim.exact = true) (sel : Fin n → Fin N) (v : Column t N) (h : n * 8 < USize.size)
    (T : Nat) (g : GroupAgg n) (e : B.ext hn mx sel v h T = some g) : GroupOf c (.extU mx) (fun i => (v.get (sel i)).map fun x => t.prim.ordCode (t.toRaw x)) g := by
  have cor : ∀ vx, GroupOf c (.extU mx) (fun i => if v.validAt (sel i) then some (vx i) else none) (ext.cor B hn mx sel v h T vx) := fun vx => by
    unfold ext.cor
    cases mx
    · exact B.col_of hn .minU sel v vx h T
    · exact B.col_of hn .maxU sel v vx h T
  have key : ∀ (p : Prim) (d : p.layout.Store N), p.exact = true → ext.go B hn mx sel v h T p d = some g →
      GroupOf c (.extU mx) (fun i => if v.validAt (sel i) then some (p.ordCode (p.layout.load d (sel i))) else none) g := by
    intro p d hp e
    cases p with
    | bool => cases e; exact cor _
    | int32 => cases e; exact cor _
    | int8 => cases e; exact cor _
    | int16 => cases e; exact cor _
    | uint8 => cases e; exact cor _
    | uint16 => cases e; exact cor _
    | uint32 => cases e; exact cor _
    | uint64 => cases e; exact cor _
    | int64 => cases e; exact cor _
    | _ => cases hp
  have e2 : (fun i => (v.get (sel i)).map fun x => t.prim.ordCode (t.toRaw x)) =
      fun i => if v.validAt (sel i) then some (t.prim.ordCode (t.layout.load v.data (sel i))) else none := funext fun i => by
    rw [Column.get_eq_validAt, t.load_eq]
    cases v.validAt (sel i) with
    | false => rfl
    | true => show some (t.prim.ordCode (t.toRaw (t.ofRaw _))) = _; rw [t.toRaw_ofRaw ht]; rfl
  rw [e2]; exact key _ _ ht e

theorem sumN_spec (B : PartBase c) (hn : KernelFits n) {t : DType} (ht : t.prim.sums64 = true) (sel : Fin n → Fin N) (v : Column t N) (h : n * 8 < USize.size)
    (T : Nat) (g : GroupAgg n) (e : B.sumN hn sel v h T = some g) : GroupOf c .sumI (fun i => (v.get (sel i)).map fun x => t.prim.wide (t.toRaw x)) g := by
  have key : ∀ (p : Prim) (d : p.layout.Store N), p.sums64 = true → sumN.go B hn sel v h T p d = some g →
      GroupOf c .sumI (fun i => if v.validAt (sel i) then some (p.wide (p.layout.load d (sel i))) else none) g := by
    intro p d hp e
    cases p with
    | int8 => cases e; exact B.col_of hn .sumI sel v _ h T
    | int16 => cases e; exact B.col_of hn .sumI sel v _ h T
    | uint8 => cases e; exact B.col_of hn .sumI sel v _ h T
    | uint16 => cases e; exact B.col_of hn .sumI sel v _ h T
    | uint32 => cases e; exact B.col_of hn .sumI sel v _ h T
    | uint64 => cases e; exact B.col_of hn .sumI sel v _ h T
    | _ => cases hp
  have e2 : (fun i => (v.get (sel i)).map fun x => t.prim.wide (t.toRaw x)) =
      fun i => if v.validAt (sel i) then some (t.prim.wide (t.layout.load v.data (sel i))) else none := funext fun i => by
    rw [Column.get_eq_validAt, t.load_eq]
    cases v.validAt (sel i) with
    | false => rfl
    | true => show some (t.prim.wide (t.toRaw (t.ofRaw _))) = _; rw [t.toRaw_ofRaw (Prim.exact_of_sums64 ht)]; rfl
  rw [e2]; exact key _ _ ht e

theorem tabAt_spec (B : PartBase c) (hn : KernelFits n) (sel : Fin n → Fin N) {t : DType} (kd : KernIn t) (v : Column t N) (h : n * 8 < USize.size) (T : Nat)
    (g : GroupAgg n) (e : B.tabAt hn sel kd v h T = some g) : GroupOf c kd.op (fun i => (v.get (sel i)).map kd.enc) g := by
  cases kd with
  | sumF =>
    cases e
    refine (B.col_of hn .sumF sel v _ h T).congr fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt (sel i) with
    | false => rfl
    | true =>
      show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data (sel i))))
      simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  | sum64 =>
    cases e
    refine (B.col_of hn .sumI sel v _ h T).congr fun i p j => ?_
    rw [Column.get_eq_validAt]; cases v.validAt (sel i) <;> rfl
  | sum32 =>
    cases e
    refine (B.col_of hn .sumI sel v _ h T).congr fun i p j => ?_
    rw [Column.get_eq_validAt]; cases v.validAt (sel i) <;> rfl
  | sumN ht => exact B.sumN_spec hn ht sel v h T g e
  | ext mx ht => exact B.ext_spec hn mx ht sel v h T g e
  | extF mx =>
    cases e
    have G : GroupOf c (.extF mx) (fun i => if v.validAt (sel i) then some (Buf.get v.data (sel i)) else none)
        (if mx then B.col hn .maxF sel v (fun i => Buf.get v.data (sel i)) h T else B.col hn .minF sel v (fun i => Buf.get v.data (sel i)) h T) := by
      cases mx
      · exact B.col_of hn .minF sel v _ h T
      · exact B.col_of hn .maxF sel v _ h T
    refine G.congr fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt (sel i) with
    | false => rfl
    | true => exact extF_add_bits mx p _
  | valid =>
    cases e
    refine (B.col_of hn .count sel v _ h T).congr fun i p j => ?_
    rw [Column.get_eq_validAt]; cases v.validAt (sel i) <;> rfl
  | none =>
    cases e
    refine (B.col_of hn .count sel v _ h T).congr fun i p j => ?_
    rw [Column.get_eq_validAt]; cases v.validAt (sel i) <;> rfl

/-- `tabAt` de todas as linhas, em ordem. -/
def tabOf (B : PartBase c) (hn : KernelFits n) {t : DType} (kd : KernIn t) (v : Column t n) (h : n * 8 < USize.size) (T : Nat) : Option (GroupAgg n) :=
  B.tabAt hn (fun i => i) kd v h T

theorem tabOf_spec (B : PartBase c) (hn : KernelFits n) {t : DType} (kd : KernIn t) (v : Column t n) (h : n * 8 < USize.size) (T : Nat)
    (g : GroupAgg n) (e : B.tabOf hn kd v h T = some g) : GroupOf c kd.op (fun i => (v.get i).map kd.enc) g :=
  B.tabAt_spec hn (fun i => i) kd v h T g e

end PartBase
end
end Tabulean
