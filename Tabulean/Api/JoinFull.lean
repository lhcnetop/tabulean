import Tabulean.Api.Join

/-! # `fullJoin` e `crossJoin`

No polars são `join(how="full")` e `join(how="cross")`. Aqui são verbos próprios, como `semiJoin` e
`antiJoin`, porque o schema do resultado é outro: todas as colunas da direita ficam, inclusive as chaves,
com o sufixo `_right` no nome que já existe à esquerda.

* `fullJoin`: as linhas do left join e, no fim, as da direita que não casaram com nenhuma, na ordem
  delas e com nulos à esquerda (como `maintain_order="left_right"`). Chave nula não casa, então a linha
  aparece sozinha.
* `crossJoin`: cada linha da esquerda com todas as da direita. -/

namespace Tabulean

/-- A linha `i`, ou a linha de nulos se `i` está fora do dataframe. -/
def Cols.rowOr {σ : Schema} {n : Nat} (cs : Cols σ n) (i : Nat) : Row σ :=
  if h : i < n then cs.row ⟨i, h⟩ else Row.nulls σ

namespace JoinFull

/-- `a[i] = true` para cada `i` de `ix`. -/
def mark (n : Nat) (ix : Array Nat) : Array Bool :=
  ix.foldl (fun a i => a.setIfInBounds i true) (Array.replicate n false)

theorem mark_spec (n : Nat) (ix : Array Nat) (i : Nat) (hi : i < n) :
    (mark n ix).getD i false = decide (i ∈ ix.toList) := by
  have key : ∀ (l : List Nat) (a : Array Bool), a.size = n →
      (l.foldl (fun a i => a.setIfInBounds i true) a).getD i false = (a.getD i false || decide (i ∈ l)) := by
    intro l
    induction l with
    | nil => intro a _; simp
    | cons x l ih =>
      intro a ha
      rw [List.foldl_cons, ih _ (by simpa using ha)]
      by_cases hx : x = i
      · subst hx; simp [Array.getD, ha, hi]
      · have hx' : ¬ i = x := fun h => hx h.symm
        simp [Array.getD, ha, hi, hx, hx']
  unfold mark
  rw [← Array.foldl_toList, key _ _ (by simp)]
  simp [Array.getD, hi]

/-- Índices dos dois lados do full join: os pares do left join e depois as linhas da direita sem par. Quem não
tem par sai com o número de linhas do outro lado. -/
def index {nl nr : Nat} (p : Array (Fin nl) × Array Nat) (T : Nat) : Array Nat × Array Nat :=
  let seen := mark nr p.2
  let rest := DataFrame.selIdxT nr (fun r => !seen.getD r.val false) T
  (p.1.map (·.val) ++ rest.map (fun _ => nl), p.2 ++ rest.map (·.val))

theorem zip_index {nl nr : Nat} (p : Array (Fin nl) × Array Nat) (l : List (Fin nl × Nat)) (h : Chain.Rep p l) (T : Nat) :
    (index (nr := nr) p T).1.toList = (l.map fun x => (x.1.val, x.2)).map (·.1) ++
        ((List.finRange nr).filter fun r => !decide (r.val ∈ l.map (·.2))).map (fun _ => nl) ∧
    (index (nr := nr) p T).2.toList = (l.map fun x => (x.1.val, x.2)).map (·.2) ++
        ((List.finRange nr).filter fun r => !decide (r.val ∈ l.map (·.2))).map (·.val) := by
  have hr : (DataFrame.selIdxT nr (fun r => !(mark nr p.2).getD r.val false) T).toList =
      (List.finRange nr).filter fun r => !decide (r.val ∈ l.map (·.2)) := by
    rw [DataFrame.selIdxT_eq, DataFrame.selIdx, Array.toList_filter]
    have : (Array.finRange nr).toList = List.finRange nr := by simp [Array.finRange, List.finRange]
    rw [this]
    congr 1; funext r
    rw [mark_spec nr p.2 r.val r.isLt, h.2]
  unfold index
  simp only [Array.toList_append, Array.toList_map, hr, h.1, h.2, List.map_map]
  exact ⟨rfl, rfl⟩

/-- Linhas lidas por dois arrays de índices. -/
theorem ofFn_two {C : Type} (a b : Array Nat) (hs : b.size = a.size) (f : Nat → Nat → C) :
    List.ofFn (fun j : Fin a.size => f a[j.val] (b[j.val]'(by rw [hs]; exact j.isLt))) =
      (a.toList.zip b.toList).map fun p => f p.1 p.2 := by
  apply List.ext_getElem
  · simp [hs]
  · intro j h1 h2; simp

theorem divmod_map {C : Type} (nl nr : Nat) (g : Nat → Nat → C) :
    (List.range (nl * nr)).map (fun j => g (j / nr) (j % nr)) = (List.range nl).flatMap fun i => (List.range nr).map (g i) := by
  induction nl with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]
    congr 1
    simp only [List.map_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    have h0 : 0 < nr := by omega
    show g ((n * nr + j) / nr) ((n * nr + j) % nr) = _
    rw [Nat.mul_comm n nr, Nat.mul_add_div h0, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]

end JoinFull

namespace DataFrame
variable {σ τ τ' ρ : Schema}

theorem toRows_rowOr (df : DataFrame σ) : df.toRows = (List.range df.nrows).map df.cols.rowOr := by
  rw [toRows_eq_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < df.nrows := by simpa using h1
    simp [Cols.rowOr, this, row]

/-! ## `fullJoin` -/

/-- As linhas do full join: as do left join, e depois as da direita sem par. -/
def fullJoinList {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinOn σ τ on]
    [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : List (Row ρ) :=
  (df.toRows.flatMap fun l =>
    let ms := other.toRows.filter (J.rel l)
    if ms.isEmpty then [A.row l (S.row (Row.nulls τ))] else ms.map fun r => A.row l (S.row r)) ++
  (other.toRows.filter fun r => !df.toRows.any fun l => J.rel l r).map fun r => A.row (Row.nulls σ) (S.row r)

/-- `fullJoin` com até `T` tarefas. -/
def fullJoinT {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (T : Nat) [J : JoinOn σ τ on]
    [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : DataFrame ρ :=
  let T := joinTasks (df.nrows + other.nrows) T
  if other.nrows < 2 ^ 32 then
    let p := J.left df.cols other.cols df.small other.small T
    let x := JoinFull.index (nr := other.nrows) p T
    if h : x.2.size = x.1.size ∧ x.1.size * 8 < USize.size then
      { nrows := x.1.size, small := h.2
        cols := A.cols (df.cols.takeOpt x.1 rfl h.2 T) (S.cols (other.cols.takeOpt x.2 h.1 h.2 T)) }
    else ofRows ρ (df.fullJoinList other on)
  else ofRows ρ (df.fullJoinList other on)

theorem toRows_fullJoinT {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (T : Nat) [J : JoinOn σ τ on]
    [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] (hsize : (df.fullJoinList (ρ := ρ) other on).length ≤ maxRows) :
    (df.fullJoinT (ρ := ρ) other on T).toRows = df.fullJoinList other on := by
  have href := (toRows_ofRows _ _ hsize).trans (by
    rw [show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id])
  unfold fullJoinT
  simp only
  split
  · rename_i h32
    split
    · rename_i h
      have R := J.left_spec df.cols other.cols df.small other.small (joinTasks (df.nrows + other.nrows) T) h32
      obtain ⟨z1, z2⟩ := JoinFull.zip_index (nr := other.nrows) _ _ R (joinTasks (df.nrows + other.nrows) T)
      show List.ofFn (fun j => (A.cols _ _).row j) = _
      simp only [A.row_cols, S.row_cols, Cols.row_takeOpt]
      refine (JoinFull.ofFn_two _ _ h.1 fun a b => A.row (df.cols.rowOr a) (S.row (other.cols.rowOr b))).trans ?_
      rw [z1, z2, List.zip_append (by simp), List.map_append]
      unfold fullJoinList
      congr 1
      · rw [List.zip_map', List.map_map, List.map_map, List.map_flatMap, toRows_eq_map df, List.flatMap_map]
        congr 1; funext i
        rw [filter_rel]
        cases (List.finRange other.nrows).filter fun r => J.rel (df.cols.row i) (other.cols.row r) with
        | nil => simp [Cols.rowOr, row]
        | cons r rs => simp [Cols.rowOr, row]
      · rw [List.zip_map', List.map_map, toRows_eq_map other, List.filter_map, List.map_map]
        have hp : ∀ r : Fin other.nrows, decide (r.val ∈ ((List.finRange df.nrows).flatMap fun i =>
            let ms := (List.finRange other.nrows).filter fun r => J.rel (df.cols.row i) (other.cols.row r)
            if ms.isEmpty then [(i, other.nrows)] else ms.map fun r => (i, r.val)).map (·.2)) =
            df.toRows.any fun l => J.rel l (other.row r) := by
          intro r
          rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
          simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
          constructor
          · rintro ⟨⟨i, v⟩, ⟨i', hm⟩, hv⟩
            have hv : v = r.val := hv
            subst hv
            split at hm
            · rw [List.mem_singleton, Prod.mk.injEq] at hm
              exact absurd hm.2 (Nat.ne_of_lt r.isLt)
            · rw [List.mem_map] at hm
              obtain ⟨r', hr', e⟩ := hm
              rw [Prod.mk.injEq] at e
              have : r' = r := Fin.ext e.2
              subst this
              refine ⟨df.row i', ?_, (List.mem_filter.mp hr').2⟩
              rw [toRows_eq_map]; exact List.mem_map.mpr ⟨i', List.mem_finRange _, rfl⟩
          · rintro ⟨l, hl, hr⟩
            rw [toRows_eq_map, List.mem_map] at hl
            obtain ⟨i, _, rfl⟩ := hl
            have hm : r ∈ (List.finRange other.nrows).filter fun r => J.rel (df.cols.row i) (other.cols.row r) :=
              List.mem_filter.mpr ⟨List.mem_finRange _, hr⟩
            refine ⟨(i, r.val), ⟨i, ?_⟩, rfl⟩
            rw [ite_eq_right (by intro e; rw [List.isEmpty_iff] at e; rw [e] at hm; cases hm)]
            exact List.mem_map.mpr ⟨r, hm, rfl⟩
        simp only [hp]
        show List.map _ (List.filter _ _) = List.map _ (List.filter _ _)
        apply List.map_congr_left
        intro r _
        simp [Cols.rowOr, row]
    · exact href
  · exact href

/-- Full join (`join(how="full")` no polars, com o padrão de lá para as chaves: as duas colunas ficam, `id` e
`id_right`). `on` é um nome, uma lista de nomes, ou `leftRight`. -/
def fullJoin {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinOn σ τ on]
    [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ :=
  df.fullJoinT other on 16

/-- **Especificação de `fullJoin`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_fullJoin {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinOn σ τ on]
    [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] {hd : ρ.Distinct}
    (hsize : (df.fullJoinList (ρ := ρ) other on).length ≤ maxRows) :
    (df.fullJoin other on hd).toRows = df.fullJoinList other on :=
  toRows_fullJoinT df other on 16 hsize

/-! ## `crossJoin` -/

/-- As linhas do produto: cada uma da esquerda com todas as da direita. -/
def crossJoinList (df : DataFrame σ) (other : DataFrame τ) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : List (Row ρ) :=
  df.toRows.flatMap fun l => other.toRows.map fun r => A.row l (S.row r)

/-- `crossJoin` com até `T` tarefas. -/
def crossJoinT (df : DataFrame σ) (other : DataFrame τ) (T : Nat) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : DataFrame ρ :=
  let m := df.nrows * other.nrows
  if hm : m * 8 < USize.size then
    have h0 : ∀ j : Fin m, 0 < other.nrows := fun j => Nat.pos_of_ne_zero fun h => by
      have := j.isLt; simp only [m, h, Nat.mul_zero] at this; omega
    let a : Array (Fin df.nrows) := Array.ofFn fun j : Fin m => ⟨j.val / other.nrows, (Nat.div_lt_iff_lt_mul (h0 j)).mpr j.isLt⟩
    let b : Array (Fin other.nrows) := Array.ofFn fun j : Fin m => ⟨j.val % other.nrows, Nat.mod_lt _ (h0 j)⟩
    let T := joinTasks m T
    { nrows := m, small := hm
      cols := A.cols (df.cols.takeIx a (Array.size_ofFn) hm T) (S.cols (other.cols.takeIx b (Array.size_ofFn) hm T)) }
  else ofRows ρ (df.crossJoinList other)

theorem length_crossJoinList (df : DataFrame σ) (other : DataFrame τ) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] :
    (df.crossJoinList (ρ := ρ) other).length = df.nrows * other.nrows := by
  unfold crossJoinList
  rw [List.length_flatMap]
  simp only [List.length_map, length_toRows]
  rw [List.map_const', List.sum_replicate_nat, length_toRows]

theorem toRows_crossJoinT (df : DataFrame σ) (other : DataFrame τ) (T : Nat) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
    (hsize : df.nrows * other.nrows ≤ maxRows) : (df.crossJoinT (ρ := ρ) other T).toRows = df.crossJoinList other := by
  unfold crossJoinT
  simp only
  split
  · show List.ofFn (fun j => (A.cols _ _).row j) = _
    simp only [A.row_cols, S.row_cols, Cols.row_takeIx, Array.getElem_ofFn]
    have h := JoinFull.divmod_map df.nrows other.nrows fun i r => A.row (df.cols.rowOr i) (S.row (other.cols.rowOr r))
    unfold crossJoinList
    rw [toRows_rowOr df, toRows_rowOr other, List.flatMap_map]
    simp only [List.map_map]
    refine Eq.trans ?_ h
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj : j < df.nrows * other.nrows := by simpa using h1
      have h0 : 0 < other.nrows := Nat.pos_of_ne_zero fun h => by rw [h] at hj; omega
      simp [Cols.rowOr, (Nat.div_lt_iff_lt_mul h0).mpr hj, Nat.mod_lt _ h0]
  · rw [toRows_ofRows _ _ (by rw [length_crossJoinList]; exact hsize),
      show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id]

/-- Produto dos dois dataframes (`join(how="cross")` no polars): cada linha da esquerda com todas as da direita. -/
def crossJoin (df : DataFrame σ) (other : DataFrame τ) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
    (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ :=
  df.crossJoinT other 16

/-- **Especificação de `crossJoin`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_crossJoin (df : DataFrame σ) (other : DataFrame τ) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (hsize : df.nrows * other.nrows ≤ maxRows) :
    (df.crossJoin other hd).toRows = df.crossJoinList other :=
  toRows_crossJoinT df other 16 hsize

/-- O produto tem `n · m` linhas. -/
theorem nrows_crossJoin (df : DataFrame σ) (other : DataFrame τ) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (hsize : df.nrows * other.nrows ≤ maxRows) :
    (df.crossJoin other hd).nrows = df.nrows * other.nrows := by
  rw [← length_toRows, toRows_crossJoin _ _ hsize, length_crossJoinList]

end DataFrame
end Tabulean
