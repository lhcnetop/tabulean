import Tabulean.Api.Picked
import Tabulean.Api.TopK

/-! # `filter` seguido de `sort`, com uma cópia só

`(v.force).sort ks` copia as linhas do filtro e depois copia tudo de novo, na ordem. `Picked.sort` copia só as chaves das linhas
escolhidas, calcula a permutação sobre elas e lê cada linha da tabela de origem uma vez, já na posição final. **`toRows_sort`**: as linhas
são as de copiar e ordenar.

`Picked.sortSlice` é o `sort` seguido de um corte pequeno: só as linhas que podem entrar no corte são ordenadas (`sortHead`). -/

namespace Tabulean

theorem selAt_congr {n m : Nat} (hn : 0 < n) {a b : Buf UInt32 m} {i j : Fin m} (h : a.get i = b.get j) : selAt hn a i = selAt hn b j := by
  have rd : ∀ (c : Buf UInt32 m) (i : Fin m), Raw.rd32 c.bytes (USize.ofNat i.val) = c.get i := fun c i => by
    have h1 : c.bytes.size = m * 4 := c.size_eq
    have h2 := c.lt_usize
    have := i.isLt
    rw [Raw.rd32_eq _ _ h2, toNat_ofNat_lt (by omega)]; rfl
  unfold selAt
  simp only [rd, h]

/-- A chave das linhas `f 0, f 1, …`. -/
@[specialize] def SortCol.pick {n m : Nat} (k : SortCol n) (f : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : SortCol m :=
  ⟨k.col.takeFn f h T, k.descending, k.nullsLast⟩

theorem SortCol.cmp_pick {n m : Nat} (k : SortCol n) (f : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    (k.pick f h T).cmp = fun i j => k.cmp (f i) (f j) := by
  funext i j
  rw [SortCol.cmp_eq, SortCol.cmp_eq]
  show SortCol.cmpOpt k.t _ _ ((k.col.takeFn f h T).get i) ((k.col.takeFn f h T).get j) = _
  rw [Column.get_takeFn, Column.get_takeFn]; rfl

theorem lexCmp_pick {n m : Nat} (ks : List (SortCol n)) (f : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    lexCmp ((ks.map fun k : SortCol n => k.pick f h T).map fun k : SortCol m => k.cmp) = fun i j => lexCmp (ks.map fun k : SortCol n => k.cmp) (f i) (f j) := by
  funext i j
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    show (match (k.pick f h T).cmp i j with | .eq => lexCmp ((ks.map fun k : SortCol n => k.pick f h T).map fun k : SortCol m => k.cmp) i j | o => o) = _
    rw [ih, SortCol.cmp_pick]; rfl

namespace DataFrame
variable {σ : Schema}

/-- As linhas de índice `b[0], b[1], …`, ordenadas. `none` se a permutação não passar na conferência. -/
def sortPicked? (df : DataFrame σ) (hn : 0 < df.nrows) {m : Nat} (b : Buf UInt32 m) (h : m * 8 < USize.size) (ks : List (SortKey σ)) (T : Nat) :
    Option (DataFrame σ) :=
  let cs := (ks.map fun k => (k.col df).pick (selAt hn b) h T).map SortCol.plain
  if inOrder cs T then some (df.takeFn (selAt hn b) h T) else
  match sortPerm cs T with
  | some perm =>
    if checkPerm cs perm T then
      -- uma leitura fora de ordem por linha, e não uma por coluna
      let ix : Buf UInt32 m := Buf.ofFnBy gatherBlock m (fun j => b.get (permAt perm j)) (by show m * 4 < _; omega) T
      some (df.takeFn (selAt hn ix) h T)
    else none
  | none => none

theorem toRows_sortPicked? {df : DataFrame σ} {hn : 0 < df.nrows} {m : Nat} {b : Buf UInt32 m} {h : m * 8 < USize.size} {ks : List (SortKey σ)} {T : Nat}
    {r : DataFrame σ} (e : df.sortPicked? hn b h ks T = some r) :
    r.toRows = ((List.ofFn (selAt hn b)).map df.row).mergeSort (SortKey.leRows ks) := by
  unfold sortPicked? at e
  have ec : lexCmp (((ks.map fun k => (k.col df).pick (selAt hn b) h T).map SortCol.plain).map (·.cmp)) =
      fun i j => SortKey.cmpRows ks (df.row (selAt hn b i)) (df.row (selAt hn b j)) := by
    have := lexCmp_pick (ks.map fun k => k.col df) (selAt hn b) h T
    rw [List.map_map, List.map_map] at this
    rw [SortCol.map_plain, List.map_map]
    refine this.trans (funext fun i => funext fun j => ?_)
    rw [List.map_map]; exact SortKey.lexCmp_cols ks df _ _
  have : Std.TransCmp (lexCmp (((ks.map fun k => (k.col df).pick (selAt hn b) h T).map SortCol.plain).map (·.cmp))) := by
    rw [ec]
    exact { eq_swap := Std.OrientedCmp.eq_swap (cmp := SortKey.cmpRows ks)
            isLE_trans := Std.TransCmp.isLE_trans (cmp := SortKey.cmpRows ks) }
  have el : (List.ofFn (selAt hn b)).map df.row = (List.finRange m).map fun i => df.row (selAt hn b i) := by
    rw [List.map_ofFn, List.finRange, List.map_ofFn]; rfl
  dsimp only at e
  rw [el]
  split at e
  · rename_i hi
    cases e
    have hi := inOrder_spec _ _ hi
    rw [ec] at hi
    rw [toRows_takeFn, el]
    exact (congrArg (List.map fun i => df.row (selAt hn b i)) hi).trans (List.map_mergeSort fun i _ j _ => rfl)
  split at e
  · split at e
    · rename_i perm _ hc
      cases e
      have hc := checkPerm_spec _ perm _ hc
      rw [ec] at hc
      rw [toRows_takeFn, show selAt hn (Buf.ofFnBy gatherBlock m (fun j => b.get (permAt perm j)) _ T) = fun j => selAt hn b (permAt perm j) from
        funext fun j => selAt_congr hn (Buf.get_ofFnBy gatherBlock m (fun j => b.get (permAt perm j)) _ T j)]
      have := congrArg (List.map fun i => df.row (selAt hn b i)) hc
      rw [List.map_ofFn] at this
      rw [List.map_ofFn]
      exact this.trans (List.map_mergeSort fun i _ j _ => rfl)
    · cases e
  · cases e

/-- `sortHead`, também com os nulos primeiro, se a coluna da primeira chave não tem nulos: aí tanto faz onde eles ficariam. -/
def sortTop (df : DataFrame σ) (ks : List (SortKey σ)) (k : Nat) : DataFrame σ :=
  match ks with
  | [] => df.sortHead [] k
  | k0 :: ks =>
    if !k0.nullsLast && (k0.e.evalCol df).valid.isNone then df.sortHead ({ k0 with nullsLast := true } :: ks) k
    else df.sortHead (k0 :: ks) k

/-- **Especificação de `sortTop`**: as `k` primeiras linhas de `sort`. -/
theorem toRows_sortTop (df : DataFrame σ) (ks : List (SortKey σ)) (k : Nat) :
    (df.sortTop ks k).toRows = (df.toRows.mergeSort (SortKey.leRows ks)).take k := by
  unfold sortTop
  split
  · exact toRows_sortHead ..
  · rename_i k0 ks
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hv := Option.isNone_iff_eq_none.mp h.2
      have some_ : ∀ r ∈ df.toRows, ∃ x, k0.e.eval r = some x := by
        intro r hr
        rw [toRows_eq_map] at hr
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        have e := Column.get_eq_validAt (k0.e.evalCol df) i
        rw [Expr.get_evalCol, Expr.evalM_eq_eval] at e
        simp only [Column.validAt, hv, ite_true] at e
        exact ⟨_, e⟩
      rw [toRows_sortHead]
      congr 1
      have := List.map_mergeSort (f := id) (l := df.toRows) (r := SortKey.leRows ({ k0 with nullsLast := true } :: ks)) (s := SortKey.leRows (k0 :: ks)) (by
        intro a ha b hb
        obtain ⟨x, hx⟩ := some_ a ha
        obtain ⟨y, hy⟩ := some_ b hb
        show ((SortKey.cmpVals { k0 with nullsLast := true } (k0.e.eval a) (k0.e.eval b)).then _ != .gt) = ((k0.cmpVals (k0.e.eval a) (k0.e.eval b)).then _ != .gt)
        rw [hx, hy]; rfl)
      simpa using this
    · exact toRows_sortHead ..

end DataFrame

namespace Picked
variable {σ : Schema}

/-- A chave é uma coluna, sem contas? -/
def _root_.Tabulean.DataFrame.SortKey.plain (k : DataFrame.SortKey σ) : Bool := match k.e with | .col _ => true | _ => false

/-- `sort` das linhas escolhidas, com uma cópia só. Uma chave calculada seria calculada também nas linhas descartadas: aí as linhas são
copiadas antes. -/
def sort (v : Picked σ) (ks : List (DataFrame.SortKey σ)) : DataFrame σ :=
  match v with
  | ⟨df, .all⟩ => df.sort ks
  | ⟨df, .mask m⟩ =>
    let r : Option (DataFrame σ) :=
      if hn : 0 < df.nrows ∧ ks.all (·.plain) then
        have hn := hn.1
        match selBits? m (if df.nrows < 65536 then 1 else 16) with
        | some ⟨k, b⟩ => if h : k * 8 < USize.size then df.sortPicked? hn b h ks (if k < 65536 then 1 else 16) else none
        | none => none
      else none
    r.getD ((force ⟨df, .mask m⟩).sort ks)

/-- **Especificação de `Picked.sort`**: ordenar as linhas escolhidas = copiar todas e depois ordenar. -/
theorem toRows_sort (v : Picked σ) (ks : List (DataFrame.SortKey σ)) : (v.sort ks).toRows = v.toRows.mergeSort (DataFrame.SortKey.leRows ks) := by
  obtain ⟨df, _ | m⟩ := v
  · rw [← toRows_force]; exact df.toRows_sort ks
  · have key : ((force ⟨df, .mask m⟩).sort ks).toRows = (toRows ⟨df, .mask m⟩).mergeSort (DataFrame.SortKey.leRows ks) := by
      rw [DataFrame.toRows_sort, toRows_force]
    unfold sort
    simp only
    split
    · rename_i hn
      split
      · rename_i k b hb
        split
        · rename_i h
          cases hr : df.sortPicked? hn.1 b h ks (if k < 65536 then 1 else 16) with
          | none => exact key
          | some r =>
            have e2 : (DataFrame.selIdx df.nrows fun i => m.get i).toList = (List.finRange df.nrows).filter m.get := by
              rw [DataFrame.selIdx, Array.toList_filter]; congr 1; simp [Array.finRange, List.finRange]
            rw [Option.getD_some, DataFrame.toRows_sortPicked? hr, selBits?_spec hn.1 hb, e2]; rfl
        · exact key
      · exact key
    · exact key

/-- `sort` e depois as linhas `o … o + len - 1`. Com um corte pequeno, só se ordenam as linhas que podem entrar nele. -/
def sortSlice (v : Picked σ) (ks : List (DataFrame.SortKey σ)) (o len : Nat) : DataFrame σ :=
  if o + len ≤ v.base.nrows / 8 then (v.force.sortTop ks (o + len)).slice o len else (v.sort ks).slice o len

/-- **Especificação de `Picked.sortSlice`**: ordenar tudo e depois cortar. -/
theorem toRows_sortSlice (v : Picked σ) (ks : List (DataFrame.SortKey σ)) (o len : Nat) :
    (v.sortSlice ks o len).toRows = ((v.toRows.mergeSort (DataFrame.SortKey.leRows ks)).drop o).take len := by
  unfold sortSlice
  split
  · rw [DataFrame.toRows_slice, DataFrame.toRows_sortTop, toRows_force, List.drop_take, List.take_take, Nat.add_sub_cancel_left, Nat.min_self]
  · rw [DataFrame.toRows_slice, toRows_sort]

end Picked
end Tabulean
