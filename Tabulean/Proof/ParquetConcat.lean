import Tabulean.Proof.ParquetGroupsRows
import Tabulean.Proof.ParquetSkip
import Tabulean.Proof.ParquetTime

/-! # A leitura completa é a concatenação dos row groups

`readBytes_chunks`: se `readBytes` lê o arquivo, `readChunksBytes` também lê, e as linhas são as dos pedaços, em ordem.
`readWhereBytes_chunks`: se `readBytes` lê o arquivo, qualquer leitura seletiva dá certo, contígua ou em pedaços, e as duas
têm as mesmas linhas. Valem para qualquer sequência de bytes que o leitor aceite, não só para arquivos bem formados. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- As colunas de `σ` nos row groups `l`, uma depois da outra, numa thread só. -/
def colsRead (bs : ByteArray) (fm : FileMeta) (l : List RG) (n : Nat) : (σ : Schema) → Except String (Cols σ n)
  | [] => .ok .nil
  | (nm, t) :: σ => do
    let leaf ← checkColumn fm nm t
    let c ← colRead bs nm t (leaf.rep == 1) l n
    let cs ← colsRead bs fm l n σ
    pure (.cons nm c cs)

theorem colsRead_cons {bs : ByteArray} {fm : FileMeta} {l : List RG} {n : Nat} {nm : String} {t : DType} {σ : Schema} {cs : Cols ((nm, t) :: σ) n}
    (h : colsRead bs fm l n ((nm, t) :: σ) = .ok cs) : ∃ leaf c rest, checkColumn fm nm t = .ok leaf ∧ colRead bs nm t (leaf.rep == 1) l n = .ok c ∧
      colsRead bs fm l n σ = .ok rest ∧ cs = .cons nm c rest := by
  unfold colsRead at h
  cases h1 : checkColumn fm nm t with
  | error e => rw [h1] at h; cases h
  | ok leaf =>
  cases h2 : colRead bs nm t (leaf.rep == 1) l n with
  | error e => simp only [h1, bind, Except.bind, h2] at h; cases h
  | ok c =>
  cases h3 : colsRead bs fm l n σ with
  | error e => simp only [h1, bind, Except.bind, h2, h3] at h; cases h
  | ok rest =>
  simp only [h1, bind, Except.bind, h2, h3] at h; cases h
  exact ⟨leaf, c, rest, rfl, h2, rfl, rfl⟩

theorem colsRead_mk {bs : ByteArray} {fm : FileMeta} {l : List RG} {n : Nat} {nm : String} {t : DType} {σ : Schema} {leaf : Leaf} {c : Column t n} {rest : Cols σ n}
    (h1 : checkColumn fm nm t = .ok leaf) (h2 : colRead bs nm t (leaf.rep == 1) l n = .ok c) (h3 : colsRead bs fm l n σ = .ok rest) :
    colsRead bs fm l n ((nm, t) :: σ) = .ok (.cons nm c rest) := by
  unfold colsRead; simp only [h1, bind, Except.bind, h2, h3]; rfl

theorem task_of {bs : ByteArray} {fm : FileMeta} {nm : String} {t : DType} {leaf : Leaf} (hc : checkColumn fm nm t = .ok leaf) (rgs : Array RG) (n : Nat) (par : Bool)
    (c : Column t n) : (∃ tk, columnTask bs fm rgs n par nm t = .ok tk ∧ (tk.get >>= mkColumn t n) = .ok c) ↔ colRead bs nm t (leaf.rep == 1) rgs.toList n = .ok c := by
  have := columnTask_eq (bs := bs) hc rgs n par
  unfold colRead
  cases h : chunksFrom bs nm rgs.toList 0 with
  | error e =>
    rw [h] at this
    constructor
    · rintro ⟨tk, a, _⟩; rw [show columnTask bs fm rgs n par nm t = .error e from this] at a; cases a
    · intro a; cases a
  | ok cs =>
    rw [h] at this
    obtain ⟨tk, a, b⟩ := this
    constructor
    · rintro ⟨tk', a', b'⟩; rw [a] at a'; cases a'; rw [b] at b'; exact b'
    · intro g; exact ⟨tk, a, by rw [b]; exact g⟩

/-- As tarefas em paralelo dão certo quando a leitura em sequência dá, e com o mesmo resultado. -/
theorem buildCols_iff {bs : ByteArray} {fm : FileMeta} (rgs : Array RG) (n : Nat) (par : Bool) : ∀ (σ : Schema) (cs : Cols σ n),
    buildCols bs fm rgs n par σ = .ok cs ↔ colsRead bs fm rgs.toList n σ = .ok cs := by
  intro σ
  induction σ with
  | nil => intro cs; unfold buildCols colsRead; simp only [List.mapM_nil]; exact Iff.rfl
  | cons x σ ih =>
    obtain ⟨nm, t⟩ := x
    intro cs
    unfold buildCols at ih ⊢
    rw [List.mapM_cons]
    constructor
    · intro h
      cases h1 : columnTask bs fm rgs n par nm t with
      | error e => simp only [h1, bind, Except.bind] at h; cases h
      | ok tk =>
      cases h2 : σ.mapM (fun (nm, t) => columnTask bs fm rgs n par nm t) with
      | error e => simp only [h1, bind, Except.bind, h2] at h; cases h
      | ok tks =>
      simp only [h1, bind, Except.bind, h2, pure, Except.pure, buildCols.go] at h ih
      cases h3 : tk.get with
      | error e => simp only [h3] at h; cases h
      | ok b =>
      cases h4 : mkColumn t n b with
      | error e => simp only [h3, h4] at h; cases h
      | ok c =>
      cases h5 : buildCols.go n σ tks with
      | error e => simp only [h3, h4, h5] at h; cases h
      | ok rest =>
      simp only [h3, h4, h5] at h; cases h
      have hr := (ih rest).1 h5
      cases h6 : checkColumn fm nm t with
      | error e => unfold columnTask at h1; rw [h6] at h1; cases h1
      | ok leaf => exact colsRead_mk h6 ((task_of h6 rgs n par c).1 ⟨tk, h1, by rw [h3]; exact h4⟩) hr
    · intro h
      obtain ⟨leaf, c, rest, h1, h2, h3, rfl⟩ := colsRead_cons h
      obtain ⟨tk, a, b⟩ := (task_of h1 rgs n par c).2 h2
      have hr := (ih rest).2 h3
      cases h2 : σ.mapM (fun (nm, t) => columnTask bs fm rgs n par nm t) with
      | error e => rw [h2] at hr; cases hr
      | ok tks =>
      rw [h2] at hr
      replace hr : buildCols.go n σ tks = .ok rest := hr
      cases h3 : tk.get with
      | error e => rw [h3] at b; cases b
      | ok b' =>
      rw [h3] at b
      replace b : mkColumn t n b' = .ok c := b
      simp only [a, bind, Except.bind, pure, Except.pure, buildCols.go, h3, b, hr]

/-! ## Linhas -/

def colsRows {σ : Schema} {n : Nat} (cs : Cols σ n) : List (Row σ) := List.ofFn cs.row

/-- As linhas de um row group; vazio se ele não puder ser lido. -/
def rgRows (bs : ByteArray) (fm : FileMeta) (σ : Schema) (rg : RG) : List (Row σ) :=
  match colsRead bs fm [rg] rg.1 σ with
  | .ok c => colsRows c
  | .error _ => []

theorem ofFn_pair {α β : Type} {n : Nat} (f : Fin n → α) (g : Fin n → β) : List.ofFn (fun i => (f i, g i)) = List.zip (List.ofFn f) (List.ofFn g) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem colsRows_cons {σ : Schema} {n : Nat} {nm : String} {t : DType} (c : Column t n) (rest : Cols σ n) :
    colsRows (.cons nm c rest) = List.zip (colRows c) (colsRows rest) := ofFn_pair c.get rest.row

theorem colsRows_length {σ : Schema} {n : Nat} (cs : Cols σ n) : (colsRows cs).length = n := List.length_ofFn

theorem unit_ext {a b : List (Row [])} (h : a.length = b.length) : a = b := List.ext_getElem h fun _ _ _ => rfl

theorem flatMap_zip {α β γ : Type} {f : α → List β} {g : α → List γ} : ∀ {l : List α}, (∀ x ∈ l, (f x).length = (g x).length) →
    List.zip (l.flatMap f) (l.flatMap g) = l.flatMap fun x => List.zip (f x) (g x)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zip_append (h x (by simp)), flatMap_zip fun y hy => h y (by simp [hy])]

theorem colsRead_split {bs : ByteArray} {fm : FileMeta} {l : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size) : ∀ (σ : Schema) (cs : Cols σ n),
    colsRead bs fm l n σ = .ok cs → (∀ rg ∈ l, ∃ c, colsRead bs fm [rg] rg.1 σ = .ok c) ∧ colsRows cs = l.flatMap (rgRows bs fm σ) := by
  intro σ
  induction σ with
  | nil =>
    intro cs h
    clear h
    refine ⟨fun rg _ => ⟨.nil, rfl⟩, ?_⟩
    apply unit_ext
    rw [colsRows_length, hn]
    clear hn
    induction l with
    | nil => rfl
    | cons rg l ih =>
      rw [rowsOf_cons, List.flatMap_cons, List.length_append, ← ih]
      congr 1; exact (colsRows_length (.nil : Cols [] rg.1)).symm
  | cons x σ ih =>
    obtain ⟨nm, t⟩ := x
    intro cs h
    obtain ⟨leaf, c, rest, h1, h2, h3, rfl⟩ := colsRead_cons h
    obtain ⟨i1, i2⟩ := ih rest h3
    obtain ⟨j1, j2⟩ := colRead_split hn hu h2
    refine ⟨fun rg hr => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := i1 rg hr
      obtain ⟨b, hb⟩ := j1 rg hr
      exact ⟨_, colsRead_mk h1 hb ha⟩
    · rw [colsRows_cons, i2, j2, flatMap_zip]
      · refine flatMap_ext fun rg hr => ?_
        obtain ⟨a, ha⟩ := i1 rg hr
        obtain ⟨b, hb⟩ := j1 rg hr
        unfold rgRows groupRows
        rw [colsRead_mk h1 hb ha, ha, hb]
        exact (colsRows_cons b a).symm
      · intro rg hr
        obtain ⟨a, ha⟩ := i1 rg hr
        obtain ⟨b, hb⟩ := j1 rg hr
        unfold rgRows groupRows
        rw [ha, hb]
        simp [colRows, colsRows]

theorem colsRead_sublist {bs : ByteArray} {fm : FileMeta} {l l' : List RG} {n : Nat} (hn : n = rowsOf l) (hu : n * 8 < USize.size) (hs : l'.Sublist l)
    (hu' : rowsOf l' * 8 < USize.size) : ∀ (σ : Schema) (cs : Cols σ n), colsRead bs fm l n σ = .ok cs → ∃ c, colsRead bs fm l' (rowsOf l') σ = .ok c := by
  intro σ
  induction σ with
  | nil => intro cs _; exact ⟨.nil, rfl⟩
  | cons x σ ih =>
    obtain ⟨nm, t⟩ := x
    intro cs h
    obtain ⟨leaf, c, rest, h1, h2, h3, rfl⟩ := colsRead_cons h
    obtain ⟨a, ha⟩ := ih rest h3
    obtain ⟨b, hb⟩ := colRead_sublist hn hu h2 hs hu'
    exact ⟨_, colsRead_mk h1 hb ha⟩

theorem rowsOf_sublist {a b : List RG} (h : a.Sublist b) : rowsOf a ≤ rowsOf b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [rowsOf_cons]; omega
  | cons_cons x _ ih => rw [rowsOf_cons, rowsOf_cons]; omega

theorem rowsOf_le {l : List RG} {rg : RG} (h : rg ∈ l) : rg.1 ≤ rowsOf l := by
  have := rowsOf_sublist (List.singleton_sublist.2 h); simpa [rowsOf] using this

theorem foldl_rowsOf (l : List RG) : ∀ a, l.foldl (fun a rg => a + rg.1) a = a + rowsOf l := by
  induction l with
  | nil => intro a; rfl
  | cons x l ih => intro a; rw [List.foldl_cons, ih, rowsOf_cons]; omega

/-! ## Os pedaços -/

theorem colsRows_nanos (fm : FileMeta) {σ : Schema} {n : Nat} (h : n * 8 < USize.size) (cs : Cols σ n) :
    colsRows (nanosCols fm h cs) = (colsRows cs).map (nanosRow fm) := by
  unfold colsRows; rw [List.map_ofFn]; congr 1; funext i; exact nanosCols_row fm h cs i

theorem checks_ok {bs : ByteArray} {fm : FileMeta} {l : List RG} {n : Nat} : ∀ (σ : Schema) (cs : Cols σ n), colsRead bs fm l n σ = .ok cs →
    (σ.forM fun (nm, t) => discard (checkColumn fm nm t) : Except String PUnit) = .ok () := by
  intro σ
  induction σ with
  | nil => intro _ _; rfl
  | cons x σ ih =>
    obtain ⟨nm, t⟩ := x
    intro cs h
    obtain ⟨leaf, c, rest, h1, _, h3, _⟩ := colsRead_cons h
    have := ih rest h3
    show (discard (checkColumn fm nm t) >>= fun _ => σ.forM _ : Except String PUnit) = _
    rw [h1]; exact this

theorem readGroups_ok {bs : ByteArray} {fm : FileMeta} {σ : Schema} {l : List RG} {n : Nat} {cs : Cols σ n} (par : Bool) (hn : n = rowsOf l)
    (hu : n * 8 < USize.size) (h : colsRead bs fm l n σ = .ok cs) :
    ∃ dfs, readGroups σ bs fm l par = .ok dfs ∧ dfs.flatMap (·.toRows) = colsRows (nanosCols fm hu cs) := by
  obtain ⟨h1, h2⟩ := colsRead_split hn hu σ cs h
  have hz : ∀ rg ∈ l, rg.1 * 8 < USize.size := fun rg hr => by have := rowsOf_le hr; omega
  have key : ∀ l : List RG, (∀ rg ∈ l, ∃ c, colsRead bs fm [rg] rg.1 σ = .ok c) → (∀ rg ∈ l, rg.1 * 8 < USize.size) →
      ∃ ps dfs, l.mapM (startGroup σ bs fm par) = .ok ps ∧ ps.mapM (finishGroup σ fm) = .ok dfs ∧
        dfs.flatMap (·.toRows) = (l.flatMap (rgRows bs fm σ)).map (nanosRow fm) := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨[], [], rfl, rfl, rfl⟩
    | cons rg l ih =>
      intro h1 hz
      obtain ⟨ps, dfs, i1, i2, i3⟩ := ih (fun x hx => h1 x (by simp [hx])) (fun x hx => hz x (by simp [hx]))
      obtain ⟨c, hc⟩ := h1 rg (by simp)
      have hb := (buildCols_iff #[rg] rg.1 par σ c).2 hc
      unfold buildCols at hb
      cases ht : σ.mapM (fun (nm, t) => columnTask bs fm #[rg] rg.1 par nm t) with
      | error e => rw [ht] at hb; cases hb
      | ok tks =>
      rw [ht] at hb
      replace hb : buildCols.go rg.1 σ tks = .ok c := hb
      have s1 : startGroup σ bs fm par rg = .ok (rg.1, tks) := by unfold startGroup; rw [ht]; rfl
      have s2 : finishGroup σ fm (rg.1, tks) = .ok ⟨rg.1, nanosCols fm (hz rg (by simp)) c, hz rg (by simp)⟩ := by
        unfold finishGroup; rw [dite_eq_left (hz rg (by simp))]; dsimp only; rw [hb]; rfl
      refine ⟨(rg.1, tks) :: ps, ⟨rg.1, nanosCols fm (hz rg (by simp)) c, hz rg (by simp)⟩ :: dfs, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, s1, i1]; rfl
      · rw [List.mapM_cons, s2, i2]; rfl
      · rw [List.flatMap_cons, List.flatMap_cons, i3, List.map_append]; congr 1
        unfold rgRows; rw [hc]; exact colsRows_nanos fm _ c
  obtain ⟨ps, dfs, k1, k2, k3⟩ := key l h1 hz
  refine ⟨dfs, ?_, by rw [k3, colsRows_nanos, h2]⟩
  unfold readGroups
  rw [checks_ok σ cs h]
  simp only [bind, Except.bind]
  rw [k1]; exact k2

theorem readBytes_inv {σ : Schema} {bs : ByteArray} {par : Bool} {df : DataFrame σ} (h : readBytes σ bs par = .ok df) :
    ∃ fm cs, readFooter bs = .ok fm ∧ df.nrows = rowsOf fm.rowGroups.toList ∧ colsRead bs fm fm.rowGroups.toList df.nrows σ = .ok cs ∧
      df.cols = nanosCols fm df.small cs := by
  unfold readBytes at h
  cases hf : readFooter bs with
  | error e => rw [hf] at h; cases h
  | ok fm =>
  rw [hf] at h
  simp only [bind, Except.bind] at h
  cases hk : checkRows fm with
  | error e => rw [hk] at h; cases h
  | ok u =>
  rw [hk] at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hu
  cases hb : buildCols bs fm fm.rowGroups fm.numRows par σ with
  | error e => rw [hb] at h; cases h
  | ok cs =>
  rw [hb] at h; cases h
  refine ⟨fm, cs, rfl, ?_, (buildCols_iff ..).1 hb, rfl⟩
  unfold checkRows at hk
  split at hk
  · rename_i e
    show fm.numRows = _
    rw [← e]; unfold groupsRows
    rw [← Array.foldl_toList, foldl_rowsOf]; omega
  · cases hk

/-- **A leitura completa é a concatenação dos pedaços.** Se `readBytes` lê o arquivo, `readChunksBytes` também lê, e as linhas
são as mesmas, na mesma ordem. `par` e `par'` dizem se cada leitura usa várias threads. -/
theorem readBytes_chunks (σ : Schema) (bs : ByteArray) (par par' : Bool) (df : DataFrame σ) (h : readBytes σ bs par = .ok df) :
    ∃ dfs, readChunksBytes σ bs par' = .ok dfs ∧ chunkRows dfs = df.toRows := by
  obtain ⟨fm, cs, h1, h2, h3, h4⟩ := readBytes_inv h
  obtain ⟨dfs, g1, g2⟩ := readGroups_ok par' h2 df.small h3
  refine ⟨dfs.toArray, ?_, ?_⟩
  · unfold readChunksBytes; rw [h1]; simp only [bind, Except.bind]; rw [g1]; rfl
  · unfold chunkRows; refine g2.trans ?_; rw [← h4]; rfl

/-- **A leitura seletiva contígua é a concatenação da seletiva em pedaços.** Se `readBytes` lê o arquivo inteiro, as duas dão
certo para qualquer `keep`, com as mesmas linhas. -/
theorem readWhereBytes_chunks (σ : Schema) (bs : ByteArray) (keep : GroupStats σ → Bool) (par par' par'' : Bool) (df : DataFrame σ)
    (h : readBytes σ bs par = .ok df) : ∃ df' dfs, readWhereBytes σ bs keep par' = .ok df' ∧ readChunksWhereBytes σ bs keep par'' = .ok dfs ∧
      chunkRows dfs = df'.toRows := by
  obtain ⟨fm, cs0, h1, h2, h3, _⟩ := readBytes_inv h
  have hs : (fm.rowGroups.toList.filter fun rg => keep (groupStats σ fm rg)).Sublist fm.rowGroups.toList := List.filter_sublist
  have hl := rowsOf_sublist hs
  have hsm := df.small
  have hu' : rowsOf (fm.rowGroups.toList.filter fun rg => keep (groupStats σ fm rg)) * 8 < USize.size := by omega
  have hn : (fm.rowGroups.filter fun rg => keep (groupStats σ fm rg)).foldl (fun a rg => a + rg.1) 0 =
      rowsOf (fm.rowGroups.toList.filter fun rg => keep (groupStats σ fm rg)) := by
    rw [← Array.foldl_toList, foldl_rowsOf, Array.toList_filter]; omega
  obtain ⟨cs, hc⟩ : ∃ cs, colsRead bs fm (fm.rowGroups.toList.filter fun rg => keep (groupStats σ fm rg))
      ((fm.rowGroups.filter fun rg => keep (groupStats σ fm rg)).foldl (fun a rg => a + rg.1) 0) σ = .ok cs := by
    rw [hn]; exact colsRead_sublist h2 df.small hs hu' σ cs0 h3
  rw [← hn] at hu'
  obtain ⟨dfs, g1, g2⟩ := readGroups_ok par'' hn hu' hc
  refine ⟨⟨_, nanosCols fm hu' cs, hu'⟩, dfs.toArray, ?_, ?_, ?_⟩
  · have hb := (buildCols_iff (fm.rowGroups.filter fun rg => keep (groupStats σ fm rg)) _ par' σ cs).2 (by rw [Array.toList_filter]; exact hc)
    unfold readWhereBytes
    rw [h1]
    simp only [bind, Except.bind]
    rw [checks_ok σ _ h3]
    dsimp only
    rw [dite_eq_left hu', hb]; rfl
  · unfold readChunksWhereBytes; rw [h1]; simp only [bind, Except.bind]; rw [g1]; rfl
  · unfold chunkRows; exact g2

end Tabulean.Parquet
