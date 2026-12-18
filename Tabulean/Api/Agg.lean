import Tabulean.Api.AggGroup
import Tabulean.Api.AggWhole
import Tabulean.Api.PickPar

/-! # `group_by`, `agg`, `unique`, `value_counts`, `describe`, `null_count`

`GroupBy.agg` escolhe o caminho e `toRows_agg` garante o mesmo resultado em todos:

* só agregações do kernel (`sum`, `min`, `max`, `mean` de `float64`, `count`, `null_count`, `len`):
  kernel paralelo `groupAgg`, pela coluna-chave, se for uma só e de largura fixa, ou pelo número de
  grupo de cada linha (`Parts.ofCols?` ou `Cols.gidCol`), se forem várias ou texto. Uma chave só, de textos de até 7 bytes,
  vira uma coluna de inteiros (`Column.shortKey?`);
  `first`, `last`, `n_unique`, `mean` de inteiros, `std`, `median` e `quantile` saem pelo mesmo caminho, cada uma com seu
  cálculo por grupo (`Api/AggGroup.lean`). Quando compensa (`numeraAntes`), os grupos são numerados uma vez só, e cada
  agregação soma na posição do grupo (`PartBase`, em `Api/PartTab.lean`);
* se houver alguma outra (`min` e `max` de texto, por exemplo): grupos por `Std.HashMap`, em série.

`DataFrame.agg`, sem `group_by`, reduz cada coluna em blocos (`Api/AggWhole.lean`).

`unique` acha a 1ª ocorrência de cada linha por tabela ou por hash, em paralelo (`firstRowsD`), e `toRows_unique`
continua valendo. `valueCounts` é um `group_by` com `len` (`toRows_valueCounts`). -/

namespace Tabulean

/-! ## group_by / agg no frame -/

/-- Um frame agrupado (`df.group_by(ks)`). -/
structure GroupBy (σ κ : Schema) where
  df : DataFrame σ
  key : Row σ → Row κ
  /-- A chave em colunas. -/
  keyCols : Cols κ df.nrows
  ok : ∀ i, keyCols.row i = key (df.row i)

namespace DataFrame
variable {σ : Schema}

/-- `group_by` por nomes de colunas (checados no tipo). -/
def groupBy {κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] : GroupBy σ κ :=
  ⟨df, P.row, P.cols df.cols, fun i => P.row_cols df.cols i⟩

/-- Agregação global (uma linha): `df.select(pl.col(..).sum(), ...)`. `threads` é o número de
tarefas; o resultado não depende dele (`toRows_agg'`). -/
def agg {α : Schema} (df : DataFrame σ) (as : Aggs σ α) (threads : Nat := 16) : DataFrame α :=
  if hn : df.nrows < 2 ^ 31 then
    -- abaixo disto, uma tarefa só
    ⟨1, (as.whole df hn (if df.nrows < 65536 then 1 else threads) []).1, Nat.lt_of_lt_of_le (by decide) USize.le_size⟩
  else ofRows α [as.eval df.toRows.zipIdx]

/-- **Especificação de `agg`**, com qualquer número de tarefas. -/
theorem toRows_agg' {α : Schema} (df : DataFrame σ) (as : Aggs σ α) (threads : Nat := 16) :
    (df.agg as threads).toRows = [(as.eval df.toRows.zipIdx).canon] := by
  unfold agg
  split
  · rename_i hn
    rw [Row.canon_id]
    exact congrArg (fun r => [r]) (as.whole df hn (if df.nrows < 65536 then 1 else threads) []).2
  · rw [toRows_ofRows _ _ (maxRows_of_small (n := [as.eval df.toRows.zipIdx].length) (by simp only [List.length_singleton]; frame_small))]
    rfl

end DataFrame

namespace GroupBy
variable {σ κ : Schema}

/-- Linhas do frame numeradas pela posição (a soma de `float64` em blocos usa a posição). -/
def rowsIdx (g : GroupBy σ κ) : List (Row σ × Nat) := g.df.toRows.zipIdx

/-- Linhas de saída (semântica): chave do grupo seguida dos agregados. -/
def aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : List (Row ρ) :=
  (groupList (g.key ·.1) g.rowsIdx).map fun kr => A.row kr.1 (as.eval kr.2)

theorem length_aggRows {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.aggRows as).length ≤ g.df.nrows := by
  simp only [aggRows, List.length_map]
  exact Nat.le_trans (length_groupList_le _ _) (by simp [rowsIdx, DataFrame.length_toRows])

/-- As linhas de saída pelos grupos de posições, sem falar de linhas materializadas. -/
theorem aggRows_eq {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    g.aggRows as = (grpK g.keyCols).map fun p =>
      A.row (g.keyCols.row p.1) (as.eval (p.2.map fun i => (g.df.row i, i.val))) := by
  have e : g.rowsIdx = (List.finRange g.df.nrows).map fun i => (g.df.row i, i.val) := by
    apply List.ext_getElem <;> simp [rowsIdx, DataFrame.toRows]
  unfold aggRows
  rw [e, groupList_map_val, show (fun i : Fin g.df.nrows => g.key (g.df.row i)) = fun i => g.keyCols.row (id i) from
    funext fun i => (g.ok i).symm,
    @groupList_map_key (Fin g.df.nrows) (Row κ) (Fin g.df.nrows) g.keyCols.rel _ g.keyCols.row (fun _ _ => rfl) id,
    List.map_map, List.map_map]
  rfl

/-- O que um caminho de `agg` precisa devolver. -/
def Output {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : Type :=
  { d : DataFrame ρ // d.toRows = g.aggRows as }

theorem small_le {m n : Nat} (h : m ≤ n) (hn : n * 8 < USize.size) : m * 8 < USize.size := by omega

/-- Caminho por hash: serve para qualquer chave e agregação. -/
def aggHash {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] : g.Output as :=
  let gs := (hashGroups g.keyCols).toArray
  have hg : gs.toList = grpK g.keyCols := by simp [gs, hashGroups_eq]
  have hm : gs.size * 8 < USize.size := small_le (by
    rw [← Array.length_toList, hg]
    have := @length_groupList_le (Fin g.df.nrows) (Fin g.df.nrows) g.keyCols.rel id (List.finRange g.df.nrows)
    rw [List.length_finRange] at this; exact this) g.df.small
  ⟨{ nrows := gs.size, small := hm
     cols := A.cols (g.keyCols.pick (fun j => gs[j].1) hm) (as.slowCols g.df gs hm) }, by
    rw [aggRows_eq, ← hg]
    show List.ofFn (fun j => (A.cols _ _).row j) = _
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn, A.row_cols, Cols.row_pick, Aggs.row_slowCols, List.getElem_map,
        Array.getElem_toList, Fin.getElem_fin]⟩

/-- Caminho pelo kernel, por uma coluna `c` que separa as linhas como as chaves do grupo. `numerada`: os números dos grupos já existem. -/
def aggKernel {t : DType} {α ρ : Schema} (g : GroupBy σ κ) (c : Column t g.df.nrows)
    (hc : ∀ i j, (c.get i == c.get j) = (g.keyCols.row i == g.keyCols.row j))
    (parts : Nat → Option { p : Parts g.df.nrows // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) })
    (as : Aggs σ α) [A : SAppend κ α ρ] (T : Nat) (numerada : Bool := false) : Option (g.Output as) :=
  if hn : KernelFits g.df.nrows then
    let T := if g.df.nrows < minParRows then 1 else T
    let ps : Thunk _ := ⟨fun _ => parts T⟩
    let bs : Thunk (Option (PartBase c)) := ⟨fun _ => if numerada || numeraAntes c g.df.small as.passadas then match ps.get with
      | none => none
      | some p => PartBase.of c p.1 p.2 g.df.small T
      else none⟩
    let X : GroupCtx c := {
      last := ⟨fun _ => match bs.get with
        | some B => some (B.lastTab hn g.df.small T)
        | none => lastTab c hn T⟩
      parts := ps
      base := bs }
    match as.fast g.df c hn X T [] with
    | none => none
    | some (tabs, r) =>
      let base : Option (Tab g.df c) := match tabs with
        | b :: _ => some b
        | [] => match bs.get with
          | some B => some ⟨_, none, ⟨_, _, B.build_of hn .count true (fun _ => true) (fun _ => 0) g.df.small T (fun _ => some 0) (fun _ => rfl) (fun _ _ => rfl)⟩,
              fun s hs => by cases hs⟩
          | none => match h : c.groupAggLen T with
            | none => none
            | some gt => some ⟨gt, none, ⟨_, _, groupAggLen_spec c hn T gt h⟩, fun s hs => by cases hs⟩
      match base with
      | none => none
      | some b =>
        have hb : b.g.ng = (grp c).length := by obtain ⟨⟨_, _, G⟩, _⟩ := b.ok; exact G.ng
        have hle : b.g.ng ≤ g.df.nrows := hb ▸ grp_len_le c
        have hm := small_le hle g.df.small
        have hfst : ∀ j (h : j < (grp c).length), (b.g.raw j 1).toNat = (grp c)[j].1.val := by
          intro j h
          obtain ⟨⟨_, _, G⟩, _⟩ := b.ok
          rw [G.first j h]
          have := (grp c)[j].1.isLt
          have := hn.2
          exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
        let ix : Fin b.g.ng → Fin g.df.nrows := fun j =>
          ⟨(b.g.raw j 1).toNat, by rw [hfst j (hb ▸ j.isLt)]; exact (grp c)[j.val].1.isLt⟩
        some ⟨{ nrows := b.g.ng, small := hm
                cols := A.cols (g.keyCols.pickT ix hm (Nat.lt_trans hn.2 (by decide)) T) (r.1 b b.g.ng hm) }, by
          rw [aggRows_eq]
          have hk : grpK g.keyCols = grp c := by
            have : g.keyCols.rel = ⟨fun i j => c.get i == c.get j⟩ := by
              unfold Cols.rel; congr 1; funext i j; exact (hc i j).symm
            unfold grpK grp; rw [this]
          show List.ofFn (fun j => (A.cols _ _).row j) = (grpK g.keyCols).map _
          rw [hk]
          apply List.ext_getElem
          · simp [hb]
          · intro j h1 h2
            have hj : j < (grp c).length := by simpa using h2
            have hj' : j < b.g.ng := by omega
            simp only [List.getElem_ofFn, A.row_cols, Cols.row_pickT, List.getElem_map]
            rw [r.2 b b.g.ng hm ⟨j, hj'⟩ hj, show ix ⟨j, hj'⟩ = (grp c)[j].1 from Fin.ext (hfst j hj)]
            rfl⟩
  else none

/-- Caminho pelo kernel para várias chaves ou texto: agrupa pelo número de grupo de cada linha. -/
def aggCoded {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] (T : Nat) : Option (g.Output as) :=
  if 512 ≤ g.df.nrows && as.allKern then  -- em tabelas menores, agrupar direto por hash não custa mais
    -- numerar com poucas linhas por tarefa custa mais do que com uma só
    let T' := if g.df.nrows < 4 * minParRows then 1 else T
    match Parts.ofCols? g.keyCols g.df.small T' with
    | some p =>
      let c : Column .int32 g.df.nrows := ⟨p.1.gid, none⟩
      have hg : ∀ i j, (c.get i == c.get j) = (p.1.g i == p.1.g j) := fun i j => by
        show ((p.1.gid.get i).toInt32 == (p.1.gid.get j).toInt32) = ((p.1.gid.get i).toNat == (p.1.gid.get j).toNat)
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e, fun e => by rw [UInt32.toNat_inj.mp e]⟩
      aggKernel g c (fun i j => (hg i j).trans (p.2 i j)) (fun _ => some ⟨p.1, fun i j => (hg i j).symm⟩) as T true
    | none => match g.keyCols.gidCol g.df.small T' with
      | some ⟨c, hc⟩ => aggKernel g c hc (Parts.ofCol c) as T true
      | none => none
  else none

/-- Escolhe o caminho. -/
def aggWith {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] (T : Nat) : g.Output as :=
  let direct : Option (g.Output as) := match κ, g, A with
    | [(nm, .utf8)], ⟨df, key, .cons _ c .nil, ok⟩, A =>
      -- textos curtos viram inteiros; os outros seguem em `aggCoded`
      if 512 ≤ df.nrows && as.allKern then
        match c.shortKey? df.small (if df.nrows < 4 * minParRows then 1 else T) with
        | none => none
        | some ⟨_, _, _, k, hk⟩ => aggKernel (κ := [(nm, .utf8)]) ⟨df, key, .cons nm c .nil, ok⟩ k (fun i j => by
            show _ = (c.get i == c.get j && true)
            rw [Bool.and_true, hk]) (partsOfCol k df.small) as (A := A) T
      else none
    | [(nm, t)], ⟨df, key, .cons _ c .nil, ok⟩, A => aggKernel (κ := [(nm, t)]) ⟨df, key, .cons nm c .nil, ok⟩ c (fun i j => by
        show _ = (c.get i == c.get j && true)
        rw [Bool.and_true]) (partsOfCol c df.small) as (A := A) T
    | _, _, _ => none
  match direct with
  | some d => d
  | none => match g.aggCoded as T with
    | some d => d
    | none => g.aggHash as

/-- `group_by(...).agg(...)`: grupos na ordem da 1ª ocorrência. `threads` é o número de tarefas
do kernel; o resultado não depende dele (`toRows_agg`). -/
def agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] (threads : Nat := 16) : DataFrame ρ :=
  (g.aggWith as threads).1

/-- **Especificação de `agg`**, qualquer que seja o caminho e o número de tarefas. -/
theorem toRows_agg {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] (threads : Nat := 16) :
    (g.agg as threads).toRows = (g.aggRows as).map Row.canon := by
  rw [show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id]
  exact (g.aggWith as threads).2

theorem nrows_agg_le {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).nrows ≤ g.df.nrows := by
  rw [← DataFrame.length_toRows, toRows_agg, List.length_map]
  exact length_aggRows g as

end GroupBy

/-! ## Teoremas no frame: contagem e soma conservadas pelo `group_by` -/

namespace GroupBy
variable {σ κ : Schema}

/-- A parte "agregados" das linhas de saída, depois de materializadas. -/
theorem toRows_agg_right {α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    (g.agg as).toRows.map A.right = (groupList (g.key ·.1) g.rowsIdx).map (fun kr => (as.eval kr.2).canon) := by
  rw [toRows_agg, aggRows, List.map_map, List.map_map]
  congr 1; funext kr
  simp [A.row_canon, A.right_row]

theorem length_rowsIdx (g : GroupBy σ κ) : g.rowsIdx.length = g.df.toRows.length := by
  simp [rowsIdx]

theorem map_eval_rowsIdx {t : DType} (g : GroupBy σ κ) (e : Expr σ t) :
    g.rowsIdx.map (e.eval ·.1) = g.df.toRows.map e.eval := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 g.df.toRows, List.map_map]
  rfl

/-- **`len` por grupo soma o número de linhas** (`df.group_by(ks).agg(n=pl.len())["n"].sum() == df.height`). -/
theorem agg_len_total {ρ : Schema} (g : GroupBy σ κ) (nm : String) [A : SAppend κ [(nm, .int64)] ρ] :
    ((g.agg (.cons nm len .nil)).toRows.map (fun r => (A.right r).first.getD 0)).foldr (· + ·) 0
      = Int64.ofNat g.df.nrows := by
  rw [show (fun r => (A.right r).first.getD 0) = (fun v => v.getD 0) ∘ Row.first ∘ A.right from rfl,
    ← List.map_map, ← List.map_map, toRows_agg_right, List.map_map, List.map_map,
    ← DataFrame.length_toRows, ← length_rowsIdx, ← sum_len_groupList (g.key ·.1) g.rowsIdx]
  generalize groupList (g.key ·.1) g.rowsIdx = gs
  induction gs with
  | nil => rfl
  | cons kr gs ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, Int64.ofNat_add, ih]
    congr 1; simp [len, AggExpr.eval, Aggs.eval, Row.canon, DType.canon]; rfl

/-- **`sum` por grupo soma o total** (inteiros, com aritmética `Int64` modular — exata, sem
erro de arredondamento): `df.group_by(ks).agg(s=pl.col(x).sum())["s"].sum() == df[x].sum()`. -/
theorem agg_sum_total {ρ : Schema} (g : GroupBy σ κ) (nm : String) (e : Expr σ .int64)
    [A : SAppend κ [(nm, .int64)] ρ] :
    ((g.agg (.cons nm e.sum .nil)).toRows.map (fun r => (A.right r).first.getD 0)).foldr (· + ·) 0
      = sumVals (t := .int64) (g.df.toRows.map e.eval) := by
  rw [show (fun r => (A.right r).first.getD 0) = (fun v => v.getD 0) ∘ Row.first ∘ A.right from rfl,
    ← List.map_map, ← List.map_map, toRows_agg_right, List.map_map, List.map_map,
    ← map_eval_rowsIdx, ← sum_sums_groupList (g.key ·.1) (e.eval ·.1) g.rowsIdx]
  congr 1; apply List.map_congr_left; intro kr _
  simp only [Function.comp, Aggs.eval, AggExpr.eval, Expr.sum, SumAgg.agg, sumPos, List.map_map]
  rfl

end GroupBy

/-! ## unique, value_counts, null_count, describe -/

namespace DataFrame
variable {σ : Schema}

theorem length_distinct_le {α : Type} [BEq α] (xs : List α) : (distinct xs).length ≤ xs.length := by
  suffices ∀ acc : List α, (xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).length
      ≤ acc.length + xs.length by simpa [distinct] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := ih acc; omega
    · have := ih (acc ++ [x]); simp at this; omega

/-- `unique` por hash com até `T` tarefas (com 2^32 linhas ou mais, a definição). -/
def uniqueT (df : DataFrame σ) (T : Nat) : DataFrame σ :=
  if h32 : df.nrows < 2 ^ 32 then
    let T := if df.nrows < GroupBy.minParRows then 1 else T
    let a := firstRowsD df.cols df.small T
    have ha : a.size ≤ df.nrows := by rw [show a = _ from (firstRowsD_eq df.cols df.small h32 T).trans (firstRows_eq df.cols df.small h32 T)]; exact selIdx_size_le _ _
    df.takeArr a (GroupBy.small_le ha df.small) T
  else ofRows σ (distinct df.toRows)

/-- **`unique` por hash é a definição**, com qualquer número de tarefas. -/
theorem toRows_uniqueT (df : DataFrame σ) (T : Nat) : (df.uniqueT T).toRows = distinct df.toRows := by
  unfold uniqueT
  split
  · rename_i h32
    simp only
    rw [toRows_takeArr, show df.row = df.cols.row from rfl, firstRowsD_eq _ _ h32, distinct_firstRows _ _ h32, toRows_eq_map]
    rfl
  · rw [toRows_ofRows _ _ (Nat.le_trans (length_distinct_le _) (by rw [length_toRows]; exact maxRows_of_small df.small)),
      show Row.canon (σ := σ) = id from funext Row.canon_id, List.map_id]

/-- `unique()`: remove linhas repetidas, mantendo a 1ª ocorrência e a ordem. Por hash, com até 16
tarefas (`uniqueT` escolhe outro número; o resultado é o mesmo). -/
def unique (df : DataFrame σ) : DataFrame σ := df.uniqueT 16

theorem toRows_unique (df : DataFrame σ) : df.unique.toRows = (distinct df.toRows).map Row.canon := by
  rw [unique, toRows_uniqueT, show Row.canon (σ := σ) = id from funext Row.canon_id, List.map_id]

/-- Valores distintos da coluna, na ordem da 1ª ocorrência, e quantas linhas cada um tem. -/
def countRows (df : DataFrame σ) (nm : String) {t : DType} [h : HasIdx σ nm t] : List (Row [(nm, t), ("count", .int64)]) :=
  (groupList id (df.toRows.map (·.getIdx h.idx))).map fun g => (g.1, some (Int64.ofNat g.2.length), ())

/-- Linhas de `value_counts` (semântica). -/
def valueCountsList (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t] (sort : Bool := false) :
    List (Row [(nm, t), ("count", .int64)]) :=
  if sort then (df.countRows nm).mergeSort (fun a b => (b.2.1.getD 0) ≤ (a.2.1.getD 0)) else df.countRows nm

/-- `countRows` como frame, pelo `group_by`, com até `T` tarefas. -/
def countFrame (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t] (T : Nat) : DataFrame [(nm, t), ("count", .int64)] :=
  (df.groupBy [nm]).agg (.cons "count" len .nil) T

theorem toRows_countFrame (df : DataFrame σ) (nm : String) {t : DType} [h : HasIdx σ nm t] (T : Nat) :
    (df.countFrame nm T).toRows = df.countRows nm := by
  rw [countFrame, GroupBy.toRows_agg (threads := T), show Row.canon (σ := [(nm, t), ("count", .int64)]) = id from funext Row.canon_id, List.map_id,
    GroupBy.aggRows, countRows]
  have e1 : df.toRows.map (·.getIdx h.idx) = (df.groupBy [nm]).rowsIdx.map (fun p => p.1.getIdx h.idx) := by
    rw [GroupBy.rowsIdx]
    show _ = df.toRows.zipIdx.map ((fun r => r.getIdx h.idx) ∘ Prod.fst)
    rw [← List.map_map, List.zipIdx_map_fst]
  have e2 : groupList (fun p : Row σ × Nat => (df.groupBy [nm]).key p.1) (df.groupBy [nm]).rowsIdx =
      (groupList (fun p : Row σ × Nat => p.1.getIdx h.idx) (df.groupBy [nm]).rowsIdx).map
        fun g => (((g.1, ()) : Row [(nm, t)]), g.2) :=
    groupList_map_key (K := Option t.Val) (L := Row [(nm, t)]) (fun k => (k, ())) (fun a b => by
      show _ = (a == b && true)
      rw [Bool.and_true]) (fun p : Row σ × Nat => p.1.getIdx h.idx) _
  rw [e1, groupList_map_val, e2]
  refine (List.map_map ..).trans (Eq.trans ?_ (List.map_map ..).symm)
  apply List.map_congr_left
  intro g _
  exact congrArg (fun k => (g.1, some (Int64.ofNat k), ())) ((List.length_map ..).trans (List.length_map ..).symm)

/-- `value_counts(col)`: valores distintos (na ordem da 1ª ocorrência) e suas contagens.
Com `sort := true`, ordena por contagem decrescente (estável). -/
def valueCounts (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t] (sort : Bool := false) :
    DataFrame [(nm, t), ("count", .int64)] :=
  let c := df.countFrame nm 16
  if sort then ofRows _ (c.toRows.mergeSort (fun a b => (b.2.1.getD 0) ≤ (a.2.1.getD 0))) else c

/-- **Especificação de `valueCounts`**. -/
theorem toRows_valueCounts (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t] (sort : Bool := false) :
    (df.valueCounts nm sort).toRows = df.valueCountsList nm sort := by
  unfold valueCounts valueCountsList
  cases sort with
  | false => exact df.toRows_countFrame nm 16
  | true =>
    simp only [ite_true]
    rw [toRows_ofRows _ _ (by rw [List.length_mergeSort, length_toRows]; exact maxRows_of_small (df.countFrame nm 16).small),
      show Row.canon (σ := [(nm, t), ("count", .int64)]) = id from funext Row.canon_id, List.map_id, toRows_countFrame]

/-- Contagem de nulos por coluna. -/
def nullCounts (df : DataFrame σ) : List (String × Nat) :=
  go df.cols
where
  go : {σ : Schema} → {n : Nat} → Cols σ n → List (String × Nat)
    | [], _, .nil => []
    | _ :: _, _, .cons nm c rest => (nm, c.nullCount) :: go rest

end DataFrame

/-- Conversão para estatísticas descritivas (tipos sem instância aparecem só com contagens). -/
class ToStat (t : DType) where
  toFloat? : t.Val → Option Float

instance (priority := low) ToStat.fallback {t : DType} : ToStat t := ⟨fun _ => none⟩
instance : ToStat .bool := ⟨fun b => some (if b then 1 else 0)⟩
instance : ToStat .int8 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .int16 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .uint8 := ⟨fun x => some (Float.ofInt x.toNat)⟩
instance : ToStat .uint16 := ⟨fun x => some (Float.ofInt x.toNat)⟩
instance : ToStat .uint32 := ⟨fun x => some (Float.ofInt x.toNat)⟩
instance : ToStat .uint64 := ⟨fun x => some (Float.ofInt x.toNat)⟩
instance : ToStat .int32 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .int64 := ⟨fun x => some (Float.ofInt x.toInt)⟩
instance : ToStat .float64 := ⟨some⟩

/-- Estatísticas de uma coluna, como no `describe()` do polars (quantis pelo método "nearest"). -/
structure ColStats where
  name : String
  count : Nat
  nullCount : Nat
  mean : Option Float
  std : Option Float
  min : Option Float
  q25 : Option Float
  median : Option Float
  q75 : Option Float
  max : Option Float

def ColStats.ofValues (name : String) (vs : List (Option Float)) (nulls : Nat) : ColStats :=
  let xs := (vs.filterMap id).toArray
  let n := xs.size
  let sorted := xs.qsort (· < ·)
  let q (p : Float) : Option Float :=
    if n = 0 then none else
      let i := (p * (n - 1).toFloat).round.toUInt64.toNat
      sorted[Nat.min i (n - 1)]?
  let mean := if n = 0 then none else some (xs.foldl (· + ·) 0 / n.toFloat)
  let std := match mean with
    | some m => if n < 2 then none else some (Float.sqrt (xs.foldl (fun a x => a + (x - m) * (x - m)) 0 / (n - 1).toFloat))
    | none => none
  { name, count := n, nullCount := nulls, mean, std, min := sorted[0]?, q25 := q 0.25, median := q 0.5,
    q75 := q 0.75, max := sorted[n - 1]? }

class DescribeAll (σ : Schema) where
  stats : {n : Nat} → Cols σ n → List ColStats

instance : DescribeAll [] := ⟨fun _ => []⟩
instance {nm : String} {t : DType} {σ : Schema} [ToStat t] [D : DescribeAll σ] : DescribeAll ((nm, t) :: σ) where
  stats := fun
    | .cons nm' c rest =>
      let vs := c.toList
      let fs := vs.map (·.bind ToStat.toFloat?)
      let nulls := (vs.filter Option.isNone).length
      let st := ColStats.ofValues nm' fs nulls
      -- colunas sem conversão numérica: só contagens
      let st := if (vs.filterMap id).length > 0 && (fs.filterMap id).isEmpty then
        { st with count := (vs.filterMap id).length } else st
      st :: D.stats rest

namespace DataFrame
variable {σ : Schema}

/-- Estatísticas descritivas por coluna. -/
def describeStats (df : DataFrame σ) [D : DescribeAll σ] : List ColStats := D.stats df.cols

private def fmtF (o : Option Float) : String :=
  match o with
  | some x => toString x
  | none => "null"

/-- `describe()`: tabela de texto (statistic × colunas). Quando existir `utf8` em `DType`
(frente "disco"), passa a devolver um `DataFrame`. -/
def describe (df : DataFrame σ) [DescribeAll σ] : String := Id.run do
  let st := df.describeStats
  let rows : List (String × (ColStats → String)) :=
    [("count", fun s => toString s.count), ("null_count", fun s => toString s.nullCount),
     ("mean", fun s => fmtF s.mean), ("std", fun s => fmtF s.std), ("min", fun s => fmtF s.min),
     ("25%", fun s => fmtF s.q25), ("50%", fun s => fmtF s.median), ("75%", fun s => fmtF s.q75),
     ("max", fun s => fmtF s.max)]
  let table := ("statistic" :: st.map (·.name)) :: rows.map (fun (lbl, f) => lbl :: st.map f)
  let ncol := st.length + 1
  let widths := (List.range ncol).map fun j => table.foldl (fun m r => Nat.max m ((r.getD j "").length)) 0
  let fmt (r : List String) : String :=
    "│ " ++ " │ ".intercalate ((List.range ncol).map fun j =>
      let s := r.getD j ""; s.pushn ' ' (widths.getD j 0 - s.length)) ++ " │"
  let mut out := fmt table.head! ++ "\n"
  for r in table.tail do out := out ++ fmt r ++ "\n"
  return out

end DataFrame
end Tabulean
