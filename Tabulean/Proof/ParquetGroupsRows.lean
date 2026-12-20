import Tabulean.Proof.ParquetGroupsCol

/-! # A coluna inteira é a concatenação das colunas dos row groups

`colRead_split`: para qualquer tipo, se a coluna pode ser lida de todos os row groups de uma vez, pode ser lida de cada um,
e as linhas são as deles, em ordem. `colRead_sublist`: também pode ser lida de qualquer parte deles. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

abbrev RG := Nat × Array ColMeta

/-- A coluna `nm` dos row groups `l`, que somam `n` linhas. -/
def colRead (bs : ByteArray) (nm : String) (t : DType) (opt : Bool) (l : List RG) (n : Nat) : Except String (Column t n) := do
  let cs ← chunksFrom bs nm l 0
  let c ← finishCol t opt bs n cs
  mkColumn t n c

/-- As linhas da coluna `nm` num row group; vazio se ele não puder ser lido. -/
def groupRows (bs : ByteArray) (nm : String) (t : DType) (opt : Bool) (rg : RG) : List (Option t.Val) :=
  match colRead bs nm t opt [rg] rg.1 with
  | .ok c => colRows c
  | .error _ => []

/-! ## Textos -/

def groupFrags (bs : ByteArray) (nm : String) (opt : Bool) (rg : RG) : Except String (List Frag) := do
  let ch ← chunkOf bs nm rg
  fragPages opt (dictOf .utf8 bs ch) (pageBuf opt bs ch.codec) ch.pages.toList

def gf (bs : ByteArray) (nm : String) (opt : Bool) (rg : RG) : List Frag :=
  match groupFrags bs nm opt rg with
  | .ok fs => fs
  | .error _ => []

theorem gf_eq {bs : ByteArray} {nm : String} {opt : Bool} {rg : RG} {fs : List Frag} (h : groupFrags bs nm opt rg = .ok fs) : gf bs nm opt rg = fs := by
  unfold gf; rw [h]

theorem fragPages_ok {opt : Bool} {d : Except String (Option Dict)} {buf : Page → Except String PageBuf} (hd : ∀ x, d = .ok (some x) → StrDict x)
    {r e : Nat} {ps : List Page} (hr : RowsFrom r ps e) : ∀ fs, fragPages opt d buf ps = .ok fs → (∀ f ∈ fs, FragOK f) ∧ r + nvs fs = e := by
  induction hr with
  | nil r => intro fs h; cases h; simp [nvs]
  | @cons r e p ps hp hs ih =>
    intro fs h
    unfold fragPages at h
    cases d with
    | error e => cases h
    | ok d =>
    cases hb : buf p with
    | error e => simp only [hb] at h; cases h
    | ok pb =>
    cases hf : decodeStrPage opt d p pb with
    | error e => simp only [hb, bind, Except.bind, hf] at h; cases h
    | ok f =>
    cases hg : fragPages opt (.ok d) buf ps with
    | error e => simp only [hb, bind, Except.bind, hf, hg] at h; cases h
    | ok gs =>
    simp only [hb, bind, Except.bind, hf, hg, pure, Except.pure] at h
    cases h
    obtain ⟨f1, f2⟩ := decodeStrPage_ok (fun x hx => hd x (by rw [hx])) hf
    obtain ⟨g1, g2⟩ := ih gs hg
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact f1
      · exact g1 x hx
    · simp only [nvs, List.map_cons, List.sum_cons] at g2 ⊢; omega

theorem dictOf_ok {bs : ByteArray} {ch : Chunk} : ∀ x, dictOf .utf8 bs ch = .ok (some x) → StrDict x := by
  intro x h
  unfold dictOf at h
  split at h
  · cases h
  · cases hd : decodeDict .utf8 bs ch.codec _ with
    | error e => rw [hd] at h; cases h
    | ok d => rw [hd] at h; cases h; exact decodeDict_ok hd

theorem groupFrags_ok {bs : ByteArray} {nm : String} {opt : Bool} {rg : RG} {fs : List Frag} (h : groupFrags bs nm opt rg = .ok fs) :
    (∀ f ∈ fs, FragOK f) ∧ nvs fs = rg.1 := by
  unfold groupFrags at h
  cases hc : chunkOf bs nm rg with
  | error e => rw [hc] at h; cases h
  | ok ch =>
    rw [hc] at h
    obtain ⟨a, b⟩ := fragPages_ok dictOf_ok (chunkOf_rows hc) fs h
    exact ⟨a, by omega⟩

theorem frags_split {bs : ByteArray} {nm : String} {opt : Bool} : ∀ (l : List RG) (B : Nat) (cs : List (Nat × Chunk)) (fs : List Frag),
    chunksFrom bs nm l B = .ok cs → fragChunks .utf8 opt bs cs = .ok fs →
    (∀ rg ∈ l, groupFrags bs nm opt rg = .ok (gf bs nm opt rg)) ∧ fs = l.flatMap (gf bs nm opt) := by
  intro l
  induction l with
  | nil => intro B cs fs h g; cases h; cases g; simp
  | cons rg l ih =>
    intro B cs fs h g
    unfold chunksFrom at h
    cases hc : chunkOf bs nm rg with
    | error e => rw [hc] at h; cases h
    | ok ch =>
    cases hl : chunksFrom bs nm l (B + rg.1) with
    | error e => rw [hc, hl] at h; cases h
    | ok cs' =>
    rw [hc, hl] at h; cases h
    unfold fragChunks at g
    cases hp : fragPages opt (dictOf .utf8 bs ch) (pageBuf opt bs ch.codec) ch.pages.toList with
    | error e => rw [hp] at g; cases g
    | ok f1 =>
    cases hq : fragChunks .utf8 opt bs cs' with
    | error e => rw [hp, hq] at g; cases g
    | ok f2 =>
    rw [hp, hq] at g; cases g
    obtain ⟨i1, i2⟩ := ih _ _ _ hl hq
    have hg : groupFrags bs nm opt rg = .ok f1 := by unfold groupFrags; rw [hc]; exact hp
    have e := gf_eq hg
    refine ⟨fun x hx => ?_, by rw [List.flatMap_cons, e, i2]⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hg, e]
    · exact i1 x hx

theorem frags_join {bs : ByteArray} {nm : String} {opt : Bool} : ∀ (l : List RG) (B : Nat), (∀ rg ∈ l, groupFrags bs nm opt rg = .ok (gf bs nm opt rg)) →
    ∃ cs, chunksFrom bs nm l B = .ok cs ∧ fragChunks .utf8 opt bs cs = .ok (l.flatMap (gf bs nm opt)) := by
  intro l
  induction l with
  | nil => intro B _; exact ⟨[], rfl, rfl⟩
  | cons rg l ih =>
    intro B h
    obtain ⟨cs, c1, c2⟩ := ih (B + rg.1) fun x hx => h x (by simp [hx])
    have hg := h rg (by simp)
    generalize gf bs nm opt rg = G at hg
    have e := gf_eq hg
    unfold groupFrags at hg
    cases hc : chunkOf bs nm rg with
    | error e => rw [hc] at hg; cases hg
    | ok ch =>
      rw [hc] at hg
      replace hg : fragPages opt (dictOf .utf8 bs ch) (pageBuf opt bs ch.codec) ch.pages.toList = .ok G := hg
      refine ⟨(B, ch) :: cs, ?_, ?_⟩
      · unfold chunksFrom; rw [hc, c1]; rfl
      · unfold fragChunks; rw [hg, c2, List.flatMap_cons, e]; rfl

theorem nvs_append (a b : List Frag) : nvs (a ++ b) = nvs a + nvs b := by simp [nvs]
theorem flens_append (a b : List Frag) : flens (a ++ b) = flens a + flens b := by simp [flens]

theorem str_finish {opt : Bool} {bs : ByteArray} {n : Nat} {cs : List (Nat × Chunk)} :
    finishCol .utf8 opt bs n cs = (fragChunks .utf8 opt bs cs >>= assembleStr n) := rfl

theorem flatMap_ext {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), flatMap_ext fun y hy => h y (by simp [hy])]

theorem str_ok {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} (h : ∀ rg ∈ l, groupFrags bs nm opt rg = .ok (gf bs nm opt rg))
    {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size) (hb : flens (l.flatMap (gf bs nm opt)) < 2 ^ 31) :
    ∃ col, colRead bs nm .utf8 opt l n = .ok col ∧ colRows col = (l.flatMap (gf bs nm opt)).flatMap fragRows := by
  obtain ⟨cs, c1, c2⟩ := frags_join l 0 h
  have hv : nvs (l.flatMap (gf bs nm opt)) = n := by
    subst hn; clear hu hb c1 c2
    induction l with
    | nil => rfl
    | cons rg l ih =>
      rw [List.flatMap_cons, nvs_append, rowsOf_cons, ih fun x hx => h x (by simp [hx]), (groupFrags_ok (h rg (by simp))).2]
  obtain ⟨c, a1, col, a2, a3⟩ := assembleStr_rows hu (fs := l.flatMap (gf bs nm opt)) (fun f hf => by
    obtain ⟨rg, r1, r2⟩ := List.mem_flatMap.1 hf
    exact (groupFrags_ok (h rg r1)).1 f r2) hv hb
  refine ⟨col, ?_, a3⟩
  unfold colRead
  rw [c1]
  show (finishCol .utf8 opt bs n cs >>= _) = _
  rw [show finishCol .utf8 opt bs n cs = .ok c from by rw [str_finish, c2]; exact a1]
  exact a2

theorem flens_sublist {g : RG → List Frag} {a b : List RG} (h : a.Sublist b) : flens (a.flatMap g) ≤ flens (b.flatMap g) := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [List.flatMap_cons, flens_append]; omega
  | cons_cons x _ ih => rw [List.flatMap_cons, List.flatMap_cons, flens_append, flens_append]; omega

theorem str_split {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} {n : Nat} {col : Column .utf8 n} (hc : colRead bs nm .utf8 opt l n = .ok col) :
    (∀ rg ∈ l, groupFrags bs nm opt rg = .ok (gf bs nm opt rg)) ∧ flens (l.flatMap (gf bs nm opt)) < 2 ^ 31 := by
  unfold colRead at hc
  cases h1 : chunksFrom bs nm l 0 with
  | error e => rw [h1] at hc; cases hc
  | ok cs =>
  rw [h1] at hc
  replace hc : (finishCol .utf8 opt bs n cs >>= mkColumn .utf8 n) = .ok col := hc
  rw [str_finish] at hc
  cases h2 : fragChunks .utf8 opt bs cs with
  | error e => rw [h2] at hc; cases hc
  | ok fs =>
  rw [h2] at hc
  obtain ⟨i1, i2⟩ := frags_split l 0 cs fs h1 h2
  refine ⟨i1, ?_⟩
  subst i2
  by_cases c : flens (l.flatMap (gf bs nm opt)) < 2 ^ 31
  · exact c
  · replace hc : (assembleStr n (l.flatMap (gf bs nm opt)) >>= mkColumn .utf8 n) = .ok col := hc
    rw [assembleStr_eq, ite_eq_left (by omega)] at hc; cases hc

/-! ## Largura fixa e booleanos -/

theorem rows_glue {α : Type} {g : RG → List α} {f : Nat → α} : ∀ (l : List RG) (B : Nat),
    (∀ l1 rg l2, l = l1 ++ rg :: l2 → g rg = (List.range rg.1).map fun i => f (B + rowsOf l1 + i)) →
    (List.range (rowsOf l)).map (fun i => f (B + i)) = l.flatMap g := by
  intro l
  induction l with
  | nil => intro B _; rfl
  | cons rg l ih =>
    intro B h
    rw [rowsOf_cons, range_map_add, List.flatMap_cons, h [] rg l rfl]
    congr 1
    rw [← ih (B + rg.1) fun l1 x l2 e => by rw [h (rg :: l1) x l2 (by rw [e]; rfl), rowsOf_cons]; simp only [Nat.add_assoc]]
    simp only [Nat.add_assoc]

theorem colRows_eq {t : DType} {n : Nat} {c : Column t n} {f : Nat → Option t.Val} (h : ∀ (i : Nat) (hi : i < n), c.get ⟨i, hi⟩ = f i) :
    colRows c = (List.range n).map f := by
  apply List.ext_getElem (by simp [colRows])
  intro i h1 h2
  simp only [colRows, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h i _

theorem chunksFrom_one {bs : ByteArray} {nm : String} {rg : RG} {ch : Chunk} (h : chunkOf bs nm rg = .ok ch) : chunksFrom bs nm [rg] 0 = .ok [(0, ch)] := by
  unfold chunksFrom; rw [h]; rfl

theorem fix_finish {t : DType} (ht : t ≠ .utf8) {opt : Bool} {bs : ByteArray} {n : Nat} {cs : List (Nat × Chunk)}
    (hw : n * width t < USize.size) : finishCol t opt bs n cs = (runChunks t opt bs cs (emptyState t opt n)).map bufsOf := by
  unfold finishCol
  rw [ite_eq_right (by simpa using ht)]
  have hge : ¬ (n * width t ≥ USize.size) := by omega
  simp only [hge, ↓reduceIte]
  cases runChunks t opt bs cs (emptyState t opt n) <;> rfl

/-- O leitor recusa uma coluna de largura fixa cujo buffer não cabe na memória: lida, ela cabe. -/
theorem fix_wide {t : DType} (ht : t ≠ .utf8) {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} {n : Nat}
    {col : Column t n} (hc : colRead bs nm t opt l n = .ok col) : n * width t < USize.size := by
  refine Classical.byContradiction fun hw => ?_
  unfold colRead at hc
  cases h1 : chunksFrom bs nm l 0 with
  | error e => rw [h1] at hc; cases hc
  | ok cs =>
  rw [h1] at hc
  replace hc : (finishCol t opt bs n cs >>= mkColumn t n) = .ok col := hc
  unfold finishCol at hc
  rw [ite_eq_right (by simpa using ht)] at hc
  have hge : n * width t ≥ USize.size := by omega
  simp only [hge, ↓reduceIte] at hc
  cases hc

theorem fix_split {t : DType} (ht : t ≠ .utf8) {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size)
    {col : Column t n} (hc : colRead bs nm t opt l n = .ok col) :
    (∀ rg ∈ l, ∃ ch s, chunkOf bs nm rg = .ok ch ∧ groupRun t opt bs rg.1 ch = .ok s) ∧ (∀ rg ∈ l, ∃ c, colRead bs nm t opt [rg] rg.1 = .ok c) ∧
      colRows col = l.flatMap (groupRows bs nm t opt) := by
  have hw := fix_wide ht hc
  unfold colRead at hc
  cases h1 : chunksFrom bs nm l 0 with
  | error e => rw [h1] at hc; cases hc
  | ok cs =>
  rw [h1] at hc
  replace hc : (finishCol t opt bs n cs >>= mkColumn t n) = .ok col := hc
  rw [fix_finish ht hw] at hc
  cases h2 : runChunks t opt bs cs (emptyState t opt n) with
  | error e => rw [h2] at hc; cases hc
  | ok S =>
  rw [h2] at hc
  replace hc : mkColumn t n (bufsOf S) = .ok col := hc
  obtain ⟨r1, _, r3, _, _, r6⟩ := runChunks_split ht hu hw l 0 cs _ S h1 (emptyState_ready t opt n) (by omega) h2
  rw [Nat.zero_add, ← hn] at r1
  have key : ∀ l1 rg l2, l = l1 ++ rg :: l2 → ∃ ch s, chunkOf bs nm rg = .ok ch ∧ groupRun t opt bs rg.1 ch = .ok s ∧
      ∃ c, colRead bs nm t opt [rg] rg.1 = .ok c ∧ ∀ (i : Nat) (hi : i < rg.1), ∃ hj, c.get ⟨i, hi⟩ = col.get ⟨rowsOf l1 + i, hj⟩ := by
    intro l1 rg l2 e
    obtain ⟨ch, s, a1, a2, a3⟩ := r6 l1 rg l2 e
    rw [Nat.zero_add] at a3
    have hle : rowsOf l1 + rg.1 ≤ n := by rw [hn, e, rowsOf_append, rowsOf_cons]; omega
    obtain ⟨c, b1, b2⟩ := a3.get ht hu hle r1 (fun o => r3 o) hc
    refine ⟨ch, s, a1, a2, c, ?_, fun i hi => ⟨by omega, b2 i hi⟩⟩
    unfold colRead
    rw [chunksFrom_one a1]
    show (finishCol t opt bs rg.1 [(0, ch)] >>= mkColumn t rg.1) = _
    rw [fix_finish ht (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show rg.1 ≤ n by omega)) hw), runChunks_one, a2]; exact b1
  refine ⟨fun rg h => ?_, fun rg h => ?_, ?_⟩
  · obtain ⟨l1, l2, e⟩ := List.append_of_mem h
    obtain ⟨ch, s, a, b, _⟩ := key l1 rg l2 e; exact ⟨ch, s, a, b⟩
  · obtain ⟨l1, l2, e⟩ := List.append_of_mem h
    obtain ⟨_, _, _, _, c, a, _⟩ := key l1 rg l2 e; exact ⟨c, a⟩
  · let f : Nat → Option t.Val := fun i => if h : i < n then col.get ⟨i, h⟩ else none
    have hf : ∀ (i : Nat) (hi : i < n), col.get ⟨i, hi⟩ = f i := fun i hi => by simp only [f]; rw [dite_eq_left hi]
    have := rows_glue (g := groupRows bs nm t opt) (f := f) l 0 fun l1 rg l2 e => by
      obtain ⟨_, _, _, _, c, a, b⟩ := key l1 rg l2 e
      unfold groupRows; rw [a]
      rw [Nat.zero_add]
      exact colRows_eq fun i hi => by obtain ⟨hj, b⟩ := b i hi; rw [b, hf]
    simp only [Nat.zero_add] at this
    rw [← this, ← hn]; exact colRows_eq hf

theorem fix_join {t : DType} (ht : t ≠ .utf8) {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size)
    (hw : n * width t < USize.size) (h : ∀ rg ∈ l, ∃ ch s, chunkOf bs nm rg = .ok ch ∧ groupRun t opt bs rg.1 ch = .ok s) : ∃ col, colRead bs nm t opt l n = .ok col := by
  obtain ⟨cs, S, h1, h2⟩ := runChunks_ok ht hu hw l 0 _ h (emptyState_ready t opt n) (by omega)
  obtain ⟨r1, _, r3, _⟩ := runChunks_split ht hu hw l 0 cs _ S h1 (emptyState_ready t opt n) (by omega) h2
  rw [Nat.zero_add, ← hn] at r1
  obtain ⟨col, c1, _⟩ := mkColumn_state ht hu r1 (fun o => r3 o)
  refine ⟨col, ?_⟩
  unfold colRead
  rw [h1]
  show (finishCol t opt bs n cs >>= mkColumn t n) = _
  rw [fix_finish ht hw, h2]; exact c1

/-! ## Qualquer tipo -/

theorem colRead_split {t : DType} {bs : ByteArray} {nm : String} {opt : Bool} {l : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size)
    {col : Column t n} (hc : colRead bs nm t opt l n = .ok col) :
    (∀ rg ∈ l, ∃ c, colRead bs nm t opt [rg] rg.1 = .ok c) ∧ colRows col = l.flatMap (groupRows bs nm t opt) := by
  by_cases ht : t = .utf8
  · subst ht
    obtain ⟨s1, s2⟩ := str_split hc
    obtain ⟨col', a1, a2⟩ := str_ok s1 hn hu s2
    rw [a1] at hc; cases hc
    have one : ∀ rg ∈ l, ∃ c, colRead bs nm .utf8 opt [rg] rg.1 = .ok c ∧ colRows c = (gf bs nm opt rg).flatMap fragRows := by
      intro rg h
      have hsub := flens_sublist (g := gf bs nm opt) (List.singleton_sublist.2 h)
      obtain ⟨c, c1, c2⟩ := str_ok (l := [rg]) (fun x hx => by rw [List.mem_singleton.1 hx]; exact s1 rg h) (n := rg.1) (by simp [rowsOf])
        (by
          obtain ⟨l1, l2, e⟩ := List.append_of_mem h
          have : rg.1 ≤ n := by rw [hn, e, rowsOf_append, rowsOf_cons]; omega
          omega) (by omega)
      exact ⟨c, c1, by rw [c2]; simp⟩
    refine ⟨fun rg h => (one rg h).imp fun _ x => x.1, ?_⟩
    rw [a2, List.flatMap_assoc]
    refine flatMap_ext fun rg h => ?_
    obtain ⟨c, c1, c2⟩ := one rg h
    unfold groupRows; rw [c1]; exact c2.symm
  · exact (fix_split ht hn hu hc).2

theorem colRead_sublist {t : DType} {bs : ByteArray} {nm : String} {opt : Bool} {l l' : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size)
    {col : Column t n} (hc : colRead bs nm t opt l n = .ok col) (hs : l'.Sublist l) (hu' : rowsOf l' * 8 < USize.size) :
    ∃ col', colRead bs nm t opt l' (rowsOf l') = .ok col' := by
  by_cases ht : t = .utf8
  · subst ht
    obtain ⟨s1, s2⟩ := str_split hc
    have := flens_sublist (g := gf bs nm opt) hs
    obtain ⟨c, h, _⟩ := str_ok (fun rg h => s1 rg (hs.subset h)) rfl hu' (by omega)
    exact ⟨c, h⟩
  · have hw := fix_wide ht hc
    have hle : rowsOf l' ≤ n := by
      rw [hn]
      clear hn hc hw hu' hu
      induction hs with
      | slnil => exact Nat.le_refl _
      | cons a _ ih => rw [rowsOf_cons]; omega
      | cons_cons a _ ih => rw [rowsOf_cons, rowsOf_cons]; omega
    exact fix_join ht rfl hu' (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hw) fun rg h => (fix_split ht hn hu hc).1 rg (hs.subset h)

end Tabulean.Parquet
