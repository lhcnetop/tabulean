import Estudo.Vistas

/-! # Duas etapas sem a tabela do meio

A versão simples (juntar e depois ordenar, juntar e depois agrupar) é a especificação; a versão que não monta o meio é provada igual a ela.

* `mergeSort_append`: ordenar `a ++ b`, com `a` e `b` já em ordem, é intercalar os dois.
* `intercala?`: `concat` seguido de `sort`. Só as chaves são juntadas; cada linha é lida uma vez da tabela de onde veio.
* `agrupa?`: `concat` seguido de `group_by`. Um estado por grupo, que recebe uma tabela por vez. -/

namespace Tabulean.Estudo
open Tabulean DataFrame AggStream

/-! ## Intercalar = juntar e ordenar -/

/-- **Ordenar a junção de duas listas em ordem é intercalá-las**, empates incluídos: os de `a` vêm antes. -/
theorem mergeSort_append {α : Type} (le : α → α → Bool) (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    {a b : List α} (ha : a.Pairwise (le · ·)) (hb : b.Pairwise (le · ·)) : (a ++ b).mergeSort le = List.merge a b le := by
  -- com a posição de desempate a ordem é total, e a lista em ordem é única
  have key : ∀ (z : List (α × Nat)), z.map (·.1) = a ++ b → z.map (·.2) = List.range (a ++ b).length →
      (a ++ b).mergeSort le = List.merge a b le := by
    intro z h1 h2
    let za := z.take a.length
    let zb := z.drop a.length
    have hz : z.length = a.length + b.length := by have := congrArg List.length h1; simpa using this
    have e1 : za.map (·.1) = a := by rw [List.map_take, h1]; simp
    have e2 : zb.map (·.1) = b := by rw [List.map_drop, h1]; simp
    have p2 : z.Pairwise (fun x y => x.2 < y.2) := by
      rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), h2]; exact List.pairwise_lt_range
    have hle : ∀ x ∈ za, ∀ y ∈ zb, x.2 < y.2 := by
      have := p2
      rw [← List.take_append_drop a.length z, List.pairwise_append] at this
      exact this.2.2
    let le' : α × Nat → α × Nat → Bool := List.zipIdxLE le
    have tr : ∀ x y w, le' x y → le' y w → le' x w := List.zipIdxLE_trans trans
    have to : ∀ x y, le' x y || le' y x := List.zipIdxLE_total total
    have pw : ∀ (l : List (α × Nat)), (l.map (·.1)).Pairwise (le · ·) → l.Pairwise (fun x y => x.2 < y.2) → l.Pairwise (le' · ·) := by
      intro l h h'
      rw [List.pairwise_map] at h
      refine (h.and h').imp fun {x y} hxy => ?_
      show List.zipIdxLE le x y = true
      unfold List.zipIdxLE
      simp only [hxy.1, ite_true]
      split <;> simp [Nat.le_of_lt hxy.2]
    have h3 : (List.merge za zb le').Pairwise (le' · ·) :=
      List.pairwise_merge tr to _ _ (pw _ (by rw [e1]; exact ha) (p2.sublist (List.take_sublist ..))) (pw _ (by rw [e2]; exact hb) (p2.sublist (List.drop_sublist ..)))
    have h4 : (z.mergeSort le').Pairwise (le' · ·) := List.pairwise_mergeSort tr to _
    have anti : ∀ x ∈ z, ∀ y ∈ z, le' x y → le' y x → x = y := by
      intro x hx y hy h h'
      have hn : x.2 = y.2 := by
        change List.zipIdxLE le x y = true at h
        change List.zipIdxLE le y x = true at h'
        unfold List.zipIdxLE at h h'
        split at h <;> simp_all
        omega
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have r : ∀ k (hk : k < z.length), z[k].2 = k := fun k hk => by
        have := congrArg (·[k]?) h2
        simp [hk] at this
        rw [List.getElem?_range (by simpa [hz] using hk)] at this
        simpa using this
      rw [r, r] at hn; subst hn; rfl
    have h5 : z.mergeSort le' = List.merge za zb le' := by
      refine List.Perm.eq_of_pairwise (le := (le' · ·)) (fun x y hx hy => anti x (List.mem_mergeSort.mp hx) y (by
        rcases List.mem_merge.mp hy with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop h)) h4 h3 ?_
      refine (List.mergeSort_perm z le').trans ?_
      have := (List.merge_perm_append (le := le') (xs := za) (ys := zb)).symm
      rwa [List.take_append_drop] at this
    have h6 : (List.merge za zb le').map (·.1) = List.merge a b le := by
      rw [List.merge_stable za zb fun x y hx hy => Nat.le_of_lt (hle x hx y hy), e1, e2]
    have h7 : (z.mergeSort le').map (·.1) = (a ++ b).mergeSort le := by
      have hz2 : z = (a ++ b).zipIdx := by
        apply List.ext_getElem
        · simp [hz]
        · intro i hi hi'
          have q1 := congrArg (·[i]?) h1
          have q2 := congrArg (·[i]?) h2
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at q1 q2
          rw [List.getElem?_range (by simpa [hz] using hi)] at q2
          rw [List.getElem?_eq_getElem (by simpa [hz] using hi)] at q1
          apply Prod.ext
          · simpa using q1
          · simpa using q2
      rw [hz2]; exact List.mergeSort_zipIdx
    rw [← h7, h5, h6]
  exact key (a ++ b).zipIdx (by simp) (by simp [List.range_eq_range'])

/-! ## Ler de duas tabelas -/

@[inline] def de2 {na nb : Nat} {β : Type} (f : Fin na → β) (g : Fin nb → β) (i : Fin (na + nb)) : β :=
  if h : i.val < na then f ⟨i.val, h⟩ else g ⟨i.val - na, by omega⟩

theorem de2_esq {na nb : Nat} {β : Type} (f : Fin na → β) (g : Fin nb → β) {i : Fin (na + nb)} (h : i.val < na) : de2 f g i = f ⟨i.val, h⟩ := dite_eq_left h
theorem de2_dir {na nb : Nat} {β : Type} (f : Fin na → β) (g : Fin nb → β) {i : Fin (na + nb)} (h : ¬ i.val < na) : de2 f g i = g ⟨i.val - na, by omega⟩ := dite_eq_right h

@[specialize] def layout2 : (l : Layout) → {na nb m : Nat} → l.Store na → l.Store nb → (Fin m → Fin (na + nb)) → m * 8 < USize.size → Nat → l.Store m
  | .bit, _, _, m, s, r, p, h, T => Bitmap.ofFnT m (fun i => de2 (Bitmap.get s) (Bitmap.get r) (p i)) h T
  | .w8, _, _, m, s, r, p, h, T => Buf.ofFnBy gatherBlock m (fun i => de2 (Buf.get s) (Buf.get r) (p i)) (by show _ * 1 < _; omega) T
  | .w16, _, _, m, s, r, p, h, T => Buf.ofFnBy gatherBlock m (fun i => de2 (Buf.get s) (Buf.get r) (p i)) (by show _ * 2 < _; omega) T
  | .w32, _, _, m, s, r, p, h, T => Buf.ofFnBy gatherBlock m (fun i => de2 (Buf.get s) (Buf.get r) (p i)) (by show _ * 4 < _; omega) T
  | .w64, _, _, m, s, r, p, h, T => Buf.ofFnBy gatherBlock m (fun i => de2 (Buf.get s) (Buf.get r) (p i)) (by show _ * 8 < _; omega) T
  | .str, _, _, m, s, r, p, h, _ => .boxed (Array.ofFn fun i : Fin m => de2 (Layout.load .str s) (Layout.load .str r) (p i))

/-- Colunas de largura fixa: lê direto dos dois lados. Texto: junta a coluna e lê dela. -/
@[specialize] def coluna2 {t : DType} {na nb m : Nat} (a : Column t na) (b : Column t nb) (hn : (na + nb) * 8 < USize.size) (p : Fin m → Fin (na + nb))
    (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  if t = .utf8 then (a.vstack b (na + nb) (Nat.le_refl _) hn).takeFn p h T
  else
    { data := layout2 t.layout a.data b.data p h T
      valid := match a.valid, b.valid with
        | none, none => none
        | _, _ => some (Bitmap.ofFnT m (fun i => de2 a.validAt b.validAt (p i)) h T) }

theorem get_vstack {t : DType} {na nb : Nat} (a : Column t na) (b : Column t nb) (hn : (na + nb) * 8 < USize.size) (i : Fin (na + nb)) :
    (a.vstack b (na + nb) (Nat.le_refl _) hn).get i = de2 a.get b.get i := by
  have e := Column.toL_cat (t := t) [⟨na, a⟩, ⟨nb, b⟩] (na + nb) hn (by simp)
  have := congrArg (·[i.val]?) e
  simp only [Column.toL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_take, i.isLt, ite_true, List.getElem?_append, List.length_ofFn] at this
  rw [List.getElem?_eq_getElem (by simp)] at this
  unfold de2
  split
  · rename_i hi
    rw [ite_eq_left hi, List.getElem?_eq_getElem (by simpa using hi)] at this
    simpa [Column.vstack] using this
  · rename_i hi
    rw [ite_eq_right hi, List.getElem?_eq_getElem (by simp; omega)] at this
    simpa [Column.vstack] using this

theorem load_layout2 (l : Layout) (hl : l ≠ .str) {na nb m : Nat} (s : l.Store na) (r : l.Store nb) (p : Fin m → Fin (na + nb)) (h) (T : Nat) (i : Fin m) :
    l.load (layout2 l s r p h T) i = de2 (l.load s) (l.load r) (p i) := by
  cases l
  case str => exact absurd rfl hl
  case bit => exact Bitmap.get_ofFnT _ _ h _ _
  all_goals exact Buf.get_ofFnBy ..

theorem get_coluna2 {t : DType} {na nb m : Nat} (a : Column t na) (b : Column t nb) (hn) (p : Fin m → Fin (na + nb)) (h) (T : Nat) (j : Fin m) :
    (coluna2 a b hn p h T).get j = de2 a.get b.get (p j) := by
  unfold coluna2
  split
  · rw [Column.get_takeFn, get_vstack]
  · rename_i ht
    have hl : t.layout ≠ .str := by intro e; cases t <;> first | exact absurd rfl ht | cases e
    have hd : t.load (layout2 t.layout a.data b.data p h T) j = de2 (t.load a.data) (t.load b.data) (p j) := by
      rw [DType.load_eq, load_layout2 _ hl]
      unfold de2; split <;> rw [DType.load_eq]
    obtain ⟨da, va⟩ := a
    obtain ⟨db, vb⟩ := b
    rw [Column.get_eq_validAt]
    simp only at hd ⊢
    rw [hd]
    have g : ∀ {n} (c : Column t n) i, c.get i = if c.validAt i then some (t.load c.data i) else none := fun c i => Column.get_eq_validAt c i
    unfold de2
    cases va <;> cases vb <;> simp only [Column.validAt, Bitmap.get_ofFnT, de2, ite_true] <;> split <;> simp [g, Column.validAt] <;> rfl

@[specialize] def cols2 : {σ : Schema} → {na nb m : Nat} → Cols σ na → Cols σ nb → (na + nb) * 8 < USize.size → (Fin m → Fin (na + nb)) → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, _, _, _, _, _, _, _ => .nil
  | _ :: _, _, _, _, .cons nm a as, .cons _ b bs, hn, p, h, T =>
    let c := coluna2 a b hn p h T
    .cons nm c (cols2 as bs hn p h T)

theorem row_cols2 {σ : Schema} {na nb m : Nat} (as : Cols σ na) (bs : Cols σ nb) (hn) (p : Fin m → Fin (na + nb)) (h) (T : Nat) (j : Fin m) :
    (cols2 as bs hn p h T).row j = de2 as.row bs.row (p j) := by
  induction as with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons nm a as ih =>
    cases bs with
    | cons _ b bs =>
      show ((coluna2 a b hn p h T).get j, (cols2 as bs hn p h T).row j) = _
      rw [ih, get_coluna2]
      unfold de2; split <;> rfl

/-! ## A permutação -/

/-- Quantas linhas de `a` estão entre as `d` primeiras da saída. -/
@[specialize] def corte (le : Nat → Nat → Bool) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi => if lo < hi then let md := (lo + hi) / 2; if le md (d - 1 - md) then corte le d f (md + 1) hi else corte le d f lo md else lo

@[specialize] def anda {n : Nat} (hn : 0 < n) (c : Fin n → Fin n → Ordering) (na nU : USize) (i j k m : USize) (out : ByteArray) : ByteArray :=
  if h : k < m then
    let at' (x : USize) : Fin n := if h : x.toNat < n then ⟨x.toNat, h⟩ else ⟨0, hn⟩
    if i < na && (nU ≤ j || (c (at' i) (at' j)) != .gt) then anda hn c na nU (i + 1) j (k + 1) m (Raw.wr32 out k i.toUInt32)
    else anda hn c na nU i (j + 1) (k + 1) m (Raw.wr32 out k j.toUInt32)
  else out
termination_by m.toNat - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k m h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- As posições intercaladas, em `T` tarefas. O resultado é conferido por `intercala?`. -/
@[specialize] def ordem {na nb : Nat} (hn : 0 < na + nb) (c : Fin (na + nb) → Fin (na + nb) → Ordering) (T : Nat) : Option (Buf UInt32 (na + nb)) :=
  let n := na + nb
  let B := 65536
  let at' (x : Nat) : Fin n := if h : x < n then ⟨x, h⟩ else ⟨0, hn⟩
  let ts := lanes ((n + B - 1) / B) T fun q =>
    let d := q.val * B
    let i := corte (fun i j => c (at' i) (at' (na + j)) != .gt) d 64 (d - nb) (min d na)
    let m := min B (n - d)
    let r := anda hn c (USize.ofNat na) (USize.ofNat n) (USize.ofNat i) (USize.ofNat (na + (d - i))) 0 (USize.ofNat m) (Raw.zeros32 m)
    (if h : r.size = m * Word.width UInt32 ∧ r.size < USize.size then ⟨m, r, h.1, h.2⟩
     else ⟨0, Buf.ofFn 0 (fun _ => 0) (by rw [Nat.zero_mul]; exact Nat.lt_of_lt_of_le (by decide) USize.le_size)⟩ : (k : Nat) × Buf UInt32 k)
  Cat.catT? ts n

variable {σ : Schema}

theorem cmpOpt_eval (k : SortKey σ) (r s : Row σ) :
    SortCol.cmpOpt k.t k.descending k.nullsLast (k.e.evalM r) (k.e.evalM s) = k.cmpVals (k.e.eval r) (k.e.eval s) := by
  rw [Expr.evalM_eq_map_canon _ _ k.t.canon_id, Expr.evalM_eq_map_canon _ _ k.t.canon_id]
  have h := @OrdT.asymm k.t k.ord
  cases k.e.eval r <;> cases k.e.eval s <;> simp only [SortCol.cmpOpt, SortKey.cmpVals, ← @OrdT.lt_eq k.t k.ord]
  rename_i a b
  have h := @h a b
  revert h
  generalize @OrdT.lt k.t k.ord a b = x
  generalize @OrdT.lt k.t k.ord b a = y
  cases x <;> cases y <;> cases k.descending <;> simp

theorem de2_col (k : SortKey σ) (a b : DataFrame σ) (i : Fin (a.nrows + b.nrows)) :
    de2 (k.col a).col.get (k.col b).col.get i = k.e.evalM (de2 a.row b.row i) := by
  by_cases h : i.val < a.nrows
  · exact (de2_esq _ _ h).trans ((Expr.get_evalCol ..).trans (congrArg k.e.evalM (de2_esq _ _ h).symm))
  · exact (de2_dir _ _ h).trans ((Expr.get_evalCol ..).trans (congrArg k.e.evalM (de2_dir _ _ h).symm))

/-- A chave das duas tabelas. -/
def chave2 (a b : DataFrame σ) (hn : (a.nrows + b.nrows) * 8 < USize.size) (k : SortKey σ) : SortCol (a.nrows + b.nrows) :=
  ⟨(k.col a).col.vstack (k.col b).col (a.nrows + b.nrows) (Nat.le_refl _) hn, k.descending, k.nullsLast⟩

theorem cmp_chave2 (a b : DataFrame σ) (hn) (k : SortKey σ) (i j) :
    (chave2 a b hn k).cmp i j = k.cmpVals (k.e.eval (de2 a.row b.row i)) (k.e.eval (de2 a.row b.row j)) := by
  have v : ∀ i, ((k.col a).col.vstack (k.col b).col (a.nrows + b.nrows) (Nat.le_refl _) hn).get i = k.e.evalM (de2 a.row b.row i) :=
    fun i => (get_vstack _ _ _ i).trans (de2_col k a b i)
  exact (SortCol.cmp_eq ..).trans ((congr (congrArg (SortCol.cmpOpt k.t k.descending k.nullsLast) (v i)) (v j)).trans (cmpOpt_eval ..))

theorem lexCmp_chave2 (a b : DataFrame σ) (hn) (ks : List (SortKey σ)) :
    lexCmp (((ks.map (chave2 a b hn)).map SortCol.plain).map (·.cmp)) = fun i j => SortKey.cmpRows ks (de2 a.row b.row i) (de2 a.row b.row j) := by
  rw [SortCol.map_plain, List.map_map]
  funext i j
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    show (match (chave2 a b hn k).cmp i j with | .eq => lexCmp (ks.map ((fun k : SortCol _ => k.cmp) ∘ chave2 a b hn)) i j | o => o) = _
    rw [cmp_chave2, ih]
    show _ = (k.cmpVals (k.e.eval (de2 a.row b.row i)) (k.e.eval (de2 a.row b.row j))).then (SortKey.cmpRows ks (de2 a.row b.row i) (de2 a.row b.row j))
    cases k.cmpVals (k.e.eval (de2 a.row b.row i)) (k.e.eval (de2 a.row b.row j)) <;> rfl

@[specialize] def codPor {n : Nat} (key : Fin n → UInt64) (flip : UInt64) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 n :=
  Buf.ofFnBy gatherBlock n (fun i => key i ^^^ flip) h T

/-- A chave de cada linha em 64 bits, na ordem pedida. -/
def codigos {n : Nat} (k : SortCol n) (T : Nat) : Option (Buf UInt64 n) :=
  if h : n * 8 < USize.size then
    let flip : UInt64 := if k.descending then 0xFFFFFFFFFFFFFFFF else 0
    k.t.prim.withKey k.col.data fun key => codPor key flip h T
  else none

/-- `ordem` pelos códigos. -/
def ordemPor {na nb : Nat} (hn : 0 < na + nb) (cod : Buf UInt64 (na + nb)) (T : Nat) : Option (Buf UInt32 (na + nb)) :=
  ordem hn (fun i j => if cod.get i ≤ cod.get j then .lt else .gt) T

/-- `concat [a, b]` seguido de `sort ks`, sem montar a tabela do meio. `none`: um dos lados não está em ordem, ou a
chave não é uma só, de largura fixa e sem nulos. -/
def intercala? (a b : DataFrame σ) (ks : List (SortKey σ)) (T : Nat := 16) : Option (DataFrame σ) :=
  if hn : (a.nrows + b.nrows) * 8 < USize.size ∧ 0 < a.nrows + b.nrows then
    if inOrder ((ks.map fun k => k.col a).map SortCol.plain) T && inOrder ((ks.map fun k => k.col b).map SortCol.plain) T then
      let cs := (ks.map (chave2 a b hn.1)).map SortCol.plain
      let r := match cs with
        | [k] => match k.col.valid, codigos k T with
          | none, some cod => ordemPor hn.2 cod T
          | _, _ => none
        | _ => none
      match r with
      | none => none
      | some perm =>
        if checkPerm cs perm.bytes T then some ⟨_, cols2 a.cols b.cols hn.1 (permAt perm.bytes) hn.1 T, hn.1⟩ else none
    else none
  else none

/-- **As linhas são as de juntar e ordenar.** -/
theorem toRows_intercala? {a b r : DataFrame σ} {ks : List (SortKey σ)} {T : Nat} (e : intercala? a b ks T = some r) :
    r.toRows = (a.toRows ++ b.toRows).mergeSort (SortKey.leRows ks) := by
  unfold intercala? at e
  split at e
  case isFalse => cases e
  rename_i hn
  split at e
  case isFalse => cases e
  simp only at e
  split at e
  · cases e
  rename_i perm _
  split at e
  case isFalse => cases e
  rename_i hc
  cases e
  let R : Fin (a.nrows + b.nrows) → Row σ := de2 a.row b.row
  have ec := lexCmp_chave2 a b hn.1 ks
  have : Std.TransCmp (lexCmp (((ks.map (chave2 a b hn.1)).map SortCol.plain).map (·.cmp))) := by
    rw [ec]
    exact { eq_swap := Std.OrientedCmp.eq_swap (cmp := SortKey.cmpRows ks)
            isLE_trans := Std.TransCmp.isLE_trans (cmp := SortKey.cmpRows ks) }
  have hc := checkPerm_spec _ perm.bytes _ hc
  rw [ec] at hc
  have el : a.toRows ++ b.toRows = (List.finRange (a.nrows + b.nrows)).map R := by
    apply List.ext_getElem
    · simp [DataFrame.length_toRows]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange]
      show _ = de2 a.row b.row _
      by_cases h : i < a.nrows
      · rw [de2_esq _ _ (by exact h), List.getElem_append_left (by rw [DataFrame.length_toRows]; exact h)]
        simp [DataFrame.toRows]
      · rw [de2_dir _ _ (by exact h), List.getElem_append_right (by rw [DataFrame.length_toRows]; omega)]
        simp [DataFrame.toRows, DataFrame.length_toRows]
  rw [el]
  have := congrArg (List.map R) hc
  rw [List.map_ofFn] at this
  refine Eq.trans ?_ (this.trans (List.map_mergeSort fun i _ j _ => rfl))
  show List.ofFn (fun j => (cols2 ..).row j) = _
  exact congrArg List.ofFn (funext fun j => row_cols2 ..)

/-! ## `concat` seguido de `group_by` -/

/-- Agrupa várias tabelas sem juntá-las. `none`: alguma agregação precisa do grupo inteiro (a mediana, por exemplo). -/
def agrupa? {κ α ρ : Schema} (dfs : List (DataFrame σ)) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) (T : Nat := 16) :
    Option { r : DataFrame ρ // r.toRows = groupRows ks.evalRow as A (dfs.flatMap DataFrame.toRows) } :=
  if hs : as.canStream = true then
    match numera ks T dfs with
    | none => none
    | some ⟨cs, h⟩ => match (Acc.empty ks as).push cs T with
      | none => none
      | some ⟨acc, H⟩ => if hn : acc.total < 2 ^ 31 then
          some ⟨acc.finish A, by
            have ok := H [] (Acc.empty_ok ks as hs)
            rw [List.nil_append, h] at ok
            exact Acc.toRows_finish A ok (ok.total ▸ hn)⟩
        else none
  else none
where
  numera {κ : Schema} (ks : Exprs σ κ) (T : Nat) : (dfs : List (DataFrame σ)) → Option { cs : List (Chunk ks) // cs.flatMap (·.d.toRows) = dfs.flatMap DataFrame.toRows }
    | [] => some ⟨[], rfl⟩
    | d :: ds => match chunk? ks d T, numera ks T ds with
      | some ⟨c, hc⟩, some ⟨cs, h⟩ => some ⟨c :: cs, by rw [List.flatMap_cons, List.flatMap_cons, h, hc]⟩
      | _, _ => none

end Tabulean.Estudo
