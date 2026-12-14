import Tabulean.Api.Concat
import Tabulean.Api.Join
import Tabulean.Api.Repeat

/-! # `unpivot`: de colunas para linhas

`df.unpivot ["b", "c"] (index := ["a"])` dá uma linha para cada linha de `df` e cada coluna de `on`: as colunas de `index`,
o nome da coluna e o valor. Primeiro todas as linhas da primeira coluna, depois as da segunda, como no polars. As colunas
de `on` precisam ter o mesmo tipo, e isso é conferido na compilação. -/

namespace Tabulean

/-- As colunas `on` de `σ`, todas do tipo `u`, com o nome de cada uma. -/
class UnpivotOn (σ : Schema) (on : List String) (u : outParam DType) where
  cols : {n : Nat} → Cols σ n → List (String × Column u n)
  row : Row σ → List (String × Option u.Val)
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).map (fun c => (c.1, c.2.get i)) = row (cs.row i)
  names : ∀ {n : Nat} (cs : Cols σ n), (cols cs).map (·.1) = on
  names_row : ∀ r, (row r).map (·.1) = on

instance UnpivotOn.one {σ : Schema} {k : String} {u : DType} [H : HasIdx σ k u] : UnpivotOn σ [k] u where
  cols cs := [(k, cs.getIdx H.idx)]
  row r := [(k, r.getIdx H.idx)]
  row_cols cs i := by simp [Cols.row_getIdx]
  names _ := rfl
  names_row _ := rfl

instance UnpivotOn.cons {σ : Schema} {k k' : String} {ks : List String} {u : DType} [H : HasIdx σ k u] [U : UnpivotOn σ (k' :: ks) u] :
    UnpivotOn σ (k :: k' :: ks) u where
  cols cs := (k, cs.getIdx H.idx) :: U.cols cs
  row r := (k, r.getIdx H.idx) :: U.row r
  row_cols cs i := by rw [List.map_cons, U.row_cols, Cols.row_getIdx]
  names cs := by rw [List.map_cons, U.names]
  names_row r := by rw [List.map_cons, U.names_row]

/-- O texto `s` em `n` linhas, copiado em bytes. -/
def Column.constText (s : String) (n : Nat) (h : n * 8 < USize.size) (T : Nat) : Column .utf8 n :=
  Nat.one_mul n ▸ (Column.ofFnDense (t := .utf8) 1 (fun _ => s) (by have := USize.le_size; omega)).repeatEach n (by rw [Nat.one_mul]; exact h) T

theorem Column.get_constText (s : String) (n : Nat) (h) (T : Nat) (i : Fin n) : (constText s n h T).get i = some s := by
  have key : ∀ (m : Nat) (e : m = n) (c : Column .utf8 m), (∀ j, c.get j = some s) → ∀ i, (e ▸ c : Column .utf8 n).get i = some s := by
    intro m e c hc; subst e; exact hc
  refine key _ (Nat.one_mul n) _ (fun j => ?_) i
  rw [Column.get_repeatEach, Column.get_ofFnDense, DType.canon_id]

/-- O texto `s` em `n` linhas, como peças de um modelo de até 1024 linhas: juntá-las (`Column.cat`) copia o modelo em bytes. -/
def Column.constPieces (s : String) (n : Nat) (h : n * 8 < USize.size) : Pieces (Column .utf8) :=
  let k := min 1024 n
  let b : (n : Nat) × Column .utf8 n := ⟨k, Column.constText s k (by omega) 1⟩
  List.replicate (n / k) b ++ [⟨n % k, Column.constText s (n % k) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mod_le n k)) h) 1⟩]

theorem Column.sum_constPieces (s : String) (n : Nat) (h) : ((constPieces s n h).map (·.1)).sum = n := by
  simp only [constPieces, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate_nat, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [Nat.mul_comm]; exact Nat.div_add_mod ..

theorem Column.toL_constText (s : String) (n : Nat) (h) (T : Nat) : (constText s n h T).toL = List.replicate n (some s : Option (DType.Val .utf8)) := by
  apply List.ext_getElem
  · rw [length_toL, List.length_replicate]
  · intro i _ _
    simp only [toL, List.getElem_ofFn, get_constText, List.getElem_replicate]

theorem Column.toL_constPieces (s : String) (n : Nat) (h) : (constPieces s n h).flatMap (fun p => p.2.toL) = List.replicate n (some s : Option (DType.Val .utf8)) := by
  simp only [constPieces, List.flatMap_append, List.flatMap_replicate, List.flatMap_cons, List.flatMap_nil, List.append_nil, toL_constText,
    List.flatten_replicate_replicate, List.replicate_append_replicate]
  rw [Nat.mul_comm, Nat.div_add_mod]

namespace Cols
variable {κ ρ : Schema} {u : DType} {n : Nat} {a b : String}

/-- As colunas de `unpivot`: cada uma é montada de uma vez no tamanho final. Com `par`, uma tarefa por coluna. -/
def unpivotCat [S : SAppend κ [(a, .utf8), (b, u)] ρ] (cs : List (String × Column u n)) (ix : Cols κ n) (hn : n * 8 < USize.size)
    (m : Nat) (h : m * 8 < USize.size) (par : Bool) : Cols ρ m :=
  if par then
    let nomes := Task.spawn fun _ => Column.cat (cs.flatMap fun c => Column.constPieces c.1 n hn) m h
    let vals := Task.spawn fun _ => Column.cat (cs.map fun c => ⟨n, c.2⟩) m h
    let ix := cat (cs.map fun _ => ⟨n, ix⟩) m h par
    S.cols ix (.cons a nomes.get (.cons b vals.get .nil))
  else
    S.cols (cat (cs.map fun _ => ⟨n, ix⟩) m h par)
      (.cons a (Column.cat (cs.flatMap fun c => Column.constPieces c.1 n hn) m h) (.cons b (Column.cat (cs.map fun c => ⟨n, c.2⟩) m h) .nil))

theorem rows_unpivotCat [S : SAppend κ [(a, .utf8), (b, u)] ρ] (cs : List (String × Column u n)) (ix : Cols κ n) (hn) (m : Nat) (h)
    (par : Bool) (hm : m ≤ cs.length * n) : List.ofFn (unpivotCat (S := S) cs ix hn m h par).row =
      (cs.flatMap fun c => List.ofFn fun i : Fin n => S.row (ix.row i) (some c.1, c.2.get i, ())).take m := by
  have e : unpivotCat (S := S) cs ix hn m h par = S.cols (cat (cs.map fun _ => ⟨n, ix⟩) m h par)
      (.cons a (Column.cat (cs.flatMap fun c => Column.constPieces c.1 n hn) m h) (.cons b (Column.cat (cs.map fun c => ⟨n, c.2⟩) m h) .nil)) := by
    unfold unpivotCat; split <;> rfl
  have z : ∀ (I : Cols κ m) (N : Column .utf8 m) (V : Column u m) (L : List (Option String)), N.toL = L →
      List.ofFn (S.cols I (.cons a N (.cons b V .nil))).row =
        List.zipWith (fun r (x : Option String × Option u.Val) => S.row r (x.1, x.2, ())) (List.ofFn I.row) (List.zipWith Prod.mk L V.toL) := by
    intro I N V L hL
    have hl : L.length = m := hL ▸ Column.length_toL N
    have hv := Column.length_toL V
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_zipWith, hl, hv, Nat.min_self]
    · intro i h1 _
      have hi : i < m := by simpa using h1
      have g : N.get ⟨i, hi⟩ = L[i] := by subst hL; exact (List.getElem_ofFn (f := N.get) (by simpa using hi)).symm
      simp only [List.getElem_ofFn, List.getElem_zipWith, Column.toL, S.row_cols, ← g]; rfl
  have c1 : (cs.map fun _ => n).sum = cs.length * n := by rw [List.map_const', List.sum_replicate_nat]
  have s1 : ((cs.flatMap fun c => Column.constPieces c.1 n hn).map (·.1)).sum = cs.length * n := by
    rw [← c1]; clear c1 hm z e
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, Column.sum_constPieces]; rfl
  have names : (Column.cat (cs.flatMap fun c => Column.constPieces c.1 n hn) m h).toL =
      (cs.flatMap fun c => List.replicate n (some c.1 : Option String)).take m := by
    rw [Column.toL_cat _ _ _ (Nat.le_trans hm (Nat.le_of_eq s1.symm)), List.flatMap_assoc]
    congr 2; funext c; exact Column.toL_constPieces ..
  rw [e, z _ _ _ _ names, rows_cat _ _ _ _ (by rw [List.map_map]; exact Nat.le_trans hm (Nat.le_of_eq c1.symm)),
    Column.toL_cat _ _ _ (by rw [List.map_map]; exact Nat.le_trans hm (Nat.le_of_eq c1.symm)), ← List.take_zipWith, ← List.take_zipWith,
    List.flatMap_map, List.flatMap_map, Cat.zipWith_flatMap _ _ _ _ (fun c => by simp), Cat.zipWith_flatMap _ _ _ _ (fun c => by simp)]
  congr 2; funext c
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_replicate, Column.toL]

end Cols

namespace DataFrame
variable {σ κ ρ : Schema} {u : DType}

/-- As linhas de `unpivot`: para cada nome de `on`, todas as linhas, com as colunas de `index`, o nome e o valor da coluna `j` de `on`. -/
def unpivotList (df : DataFrame σ) (on index : List String) (variableName valueName : String) [P : Project σ index κ] [U : UnpivotOn σ on u]
    [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ] : List (Row ρ) :=
  on.zipIdx.flatMap fun (nm, j) => df.toRows.map fun r => S.row (P.row r) (some nm, ((U.row r)[j]?.map (·.2)).join, ())

/-- `unpivot(on, index=, variable_name=, value_name=)`: uma linha para cada linha de `df` e cada coluna de `on`, com as colunas
de `index`, o nome da coluna e o valor. -/
def unpivot (df : DataFrame σ) (on : List String) (index : List String := []) (variableName : String := "variable") (valueName : String := "value")
    [P : Project σ index κ] [U : UnpivotOn σ on u] [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ]
    (_distinct : ρ.Distinct := by distinct_columns) : DataFrame ρ :=
  let ix := P.cols df.cols
  match U.cols df.cols with
  | [c] =>
    -- uma coluna só: as de `index` e os valores não são copiados
    { nrows := df.nrows, small := df.small
      cols := S.cols ix (.cons variableName (Column.cat (Column.constPieces c.1 df.nrows df.small) df.nrows df.small) (.cons valueName c.2 .nil)) }
  | cs =>
    let m := min (cs.length * df.nrows) maxRows
    have hm : m * 8 < USize.size := maxRows_spec (Nat.min_le_right _ _)
    { nrows := m, small := hm, cols := Cols.unpivotCat (S := S) cs ix df.small m hm (m ≥ 65536) }

/-- **Especificação de `unpivot`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_unpivot (df : DataFrame σ) (on index : List String) (variableName valueName : String)
    [P : Project σ index κ] [U : UnpivotOn σ on u] [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ] {hd : ρ.Distinct}
    (hsize : on.length * df.nrows ≤ maxRows) :
    (df.unpivot on index variableName valueName hd).toRows = df.unpivotList on index variableName valueName := by
  have hn := U.names df.cols
  have hl : (U.cols df.cols).length = on.length := by have := congrArg List.length hn; rwa [List.length_map] at this
  have key : (df.unpivot on index variableName valueName hd).toRows =
      (U.cols df.cols).flatMap fun c => List.ofFn fun i : Fin df.nrows => S.row ((P.cols df.cols).row i) (some c.1, c.2.get i, ()) := by
    unfold unpivot
    generalize U.cols df.cols = cs at hl
    simp only
    split
    · rename_i c
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold toRows row
      congr 1; funext i
      refine (S.row_cols _ _ i).trans (congrArg (fun x => S.row _ (x, _, ())) ?_)
      have := Column.toL_cat (Column.constPieces c.1 df.nrows df.small) df.nrows df.small (Nat.le_of_eq (Column.sum_constPieces ..).symm)
      rw [Column.toL_constPieces, List.take_of_length_le (by simp)] at this
      have := congrArg (·[i.val]?) this
      simpa [Column.toL] using this
    · refine (Cols.rows_unpivotCat _ _ _ _ _ _ (Nat.min_le_left _ _)).trans (List.take_of_length_le ?_)
      have : (cs.flatMap fun c => List.ofFn fun i : Fin df.nrows => S.row ((P.cols df.cols).row i) (some c.1, c.2.get i, ())).length =
          cs.length * df.nrows := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate_nat]
      rw [this, Nat.min_eq_left (by rw [hl]; exact hsize)]; exact Nat.le_refl _
  rw [key]
  unfold unpivotList
  have hz : on.zipIdx = (U.cols df.cols).zipIdx.map fun c => (c.1.1, c.2) := by
    conv => lhs; rw [← hn]
    rw [List.zipIdx_map]; rfl
  rw [hz, List.flatMap_map]
  conv => lhs; rw [← List.zipIdx_map_fst 0 (U.cols df.cols), List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro ⟨c, j⟩ hc
  have hj : (U.cols df.cols)[j]? = some c := by
    simpa using List.mem_zipIdx_iff_getElem?.mp hc
  simp only [toRows, List.map_ofFn, Function.comp_def]
  congr 1; funext i
  rw [P.row_cols]
  have : (U.row (df.row i))[j]? = some (c.1, c.2.get i) := by
    show (U.row (df.cols.row i))[j]? = _
    rw [← U.row_cols, List.getElem?_map, hj]; rfl
  rw [this]
  rfl

end DataFrame
end Tabulean
