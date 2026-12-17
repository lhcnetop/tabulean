import Tabulean.Api.WindowGroup

/-! # Janelas: `shift`, `cum_sum`, `over`

Uma `Expr` olha uma linha; uma janela olha a coluna (ou a partição) inteira. Por isso janelas
têm um tipo próprio, `WinExpr σ u`, e um verbo próprio, `withWindows`:

```lean
df.withWindows sel![
  anterior  := (col "x").shift 1,
  acumulado := (col "x").cumSum.over ["zona"],
  total     := (col "x").sum.over ["zona"]]
```

No polars tudo isso vai em `with_columns`; a diferença é só o nome do verbo. Misturar janelas
e aritmética pede dois passos: `withWindows` e depois `withColumns`.

**Semântica** (`WinExpr.evalAt`): as linhas de mesma chave que a linha `i`, na ordem do frame,
formam a partição; `f` transforma a coluna da partição, e a linha `i` recebe o valor na sua
posição dentro dela. Chaves nulas formam uma partição, como no polars.

**Padrão para acrescentar uma operação**: a função sobre listas, que devolve uma lista do mesmo
tamanho; um teorema `getElem?_…` que diz o valor na posição `i`; e a versão em `Expr`.

**Execução**: as partições são numeradas em buffers, com conferência (`Api/Partition.lean`). `shift`,
`cumSum` e as agregações com kernel (`WinExpr.kern`) não montam listas; as outras montam uma por
partição (`Api/WindowKern.lean`, `Api/WindowGroup.lean`). Se a conferência ou o kernel recusar, vale a versão daqui, com uma
tabela hash de listas (`evalArr`). O contrato é um só, `toRows_withWindows`. -/

namespace Tabulean

/-- Janela sobre os valores de `e`. Como em `AggExpr`, cada valor vem com sua linha de origem
(só a soma de `float64` usa). Construa com `shift`, `cumSum`, … e particione com `over`. -/
structure WinExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  /-- Transforma a coluna de uma partição; o resultado tem o mesmo tamanho. -/
  f : List (Option t.Val × Nat) → List (Option u.Val)
  {ks : List String}
  {κ : Schema}
  /-- Colunas que definem a partição (nenhuma: o frame todo). -/
  P : Project σ ks κ
  /-- Como calculá-la sem montar listas (`none`: `WinKern.lists`, uma lista por partição). -/
  kern : Option (WinKern f) := none

namespace WinExpr
variable {σ : Schema} {u : DType}

/-- `.over(ks)`: aplica a janela dentro de cada grupo de linhas com as mesmas chaves. Substitui
uma partição anterior. -/
def over (w : WinExpr σ u) (ks : List String) {κ : Schema} [P : Project σ ks κ] : WinExpr σ u :=
  { name := w.name, e := w.e, f := w.f, P, kern := w.kern }

/-- Linhas da partição de `r`, na ordem do frame. -/
def partOf (w : WinExpr σ u) (rows : List (Row σ × Nat)) (r : Row σ) : List (Row σ × Nat) :=
  rows.filter (fun x => w.P.row x.1 == w.P.row r)

/-- **Denotação**: valor da janela na linha `r`, que está na posição `i` de `rows` (as linhas
do frame, numeradas). -/
def evalAt (w : WinExpr σ u) (rows : List (Row σ × Nat)) (r : Row σ) (i : Nat) : Option u.Val :=
  ((w.f ((w.partOf rows r).map fun x => (w.e.eval x.1, x.2)))[(w.partOf (rows.take i) r).length]?).join

instance : ToString (WinExpr σ u) := ⟨fun w => s!"{w.e}.{w.name}()"⟩

end WinExpr

/-! ## Execução: uma passada, com as partições numa tabela hash -/

section
variable {α β L : Type} [BEq L] [Hashable L]

/-- Elementos de cada chave, na ordem. -/
def groupMap (key : α → L) (xs : List α) : Std.HashMap L (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem getD_groupMap [LawfulBEq L] (key : α → L) (xs : List α) (k : L) :
    (groupMap key xs).getD k [] = xs.filter (key · == k) := by
  induction xs with
  | nil => simp [groupMap]
  | cons x xs ih =>
    have e : groupMap key (x :: xs) = (groupMap key xs).insert (key x) (x :: (groupMap key xs).getD (key x) []) := rfl
    rw [e, Std.HashMap.getD_insert]
    by_cases h : key x = k
    · subst h; simp [ih]
    · simp [h, ih]

/-- O que falta do resultado da partição `k`. -/
@[inline] def winRest (res : L → List (Option β)) (st : Std.HashMap L (List (Option β))) (k : L) : List (Option β) :=
  match st[k]? with
  | some ys => ys
  | none => res k

/-- Distribui os resultados: cada elemento consome o próximo valor da sua partição. `res k` é
calculado uma vez por partição. -/
def winGo (key : α → L) (res : L → List (Option β)) :
    List α → Std.HashMap L (List (Option β)) → Array (Option β) → Array (Option β)
  | [], _, acc => acc
  | x :: xs, st, acc =>
    let k := key x
    let ys := winRest res st k
    winGo key res xs (st.insert k ys.tail) (acc.push ys.head?.join)

theorem toList_winGo [LawfulBEq L] (key : α → L) (res : L → List (Option β)) (pre xs : List α)
    (st : Std.HashMap L (List (Option β))) (acc : Array (Option β))
    (hst : ∀ k, winRest res st k = (res k).drop (pre.filter (key · == k)).length) :
    (winGo key res xs st acc).toList = acc.toList ++ (xs.zipIdx pre.length).map fun xi =>
      ((res (key xi.1))[(((pre ++ xs).take xi.2).filter (key · == key xi.1)).length]?).join := by
  induction xs generalizing pre st acc with
  | nil => simp [winGo]
  | cons x xs ih =>
    rw [winGo, ih (pre ++ [x])]
    · rw [List.zipIdx_cons, List.map_cons, Array.toList_push, List.append_assoc, hst,
        List.append_assoc, List.length_append]
      simp [List.take_append, List.head?_drop]
    · intro k
      unfold winRest
      rw [Std.HashMap.getElem?_insert]
      by_cases h : key x = k
      · subst h
        simp only [beq_self_eq_true, ite_true, List.filter_append, List.length_append]
        have hx := hst (key x)
        unfold winRest at hx
        rw [hx]; simp
      · simp only [beq_iff_eq, h, ite_false, List.filter_append, List.length_append]
        have := hst k
        unfold winRest at this
        rw [this]; simp [h]

end

/-- As linhas do frame, numeradas. -/
def DataFrame.rowsIdx {σ : Schema} (df : DataFrame σ) : List (Row σ × Nat) := df.toRows.zipIdx

theorem DataFrame.rowsIdx_eq {σ : Schema} (df : DataFrame σ) :
    df.rowsIdx = (List.finRange df.nrows).map fun i => (df.row i, i.val) := by
  apply List.ext_getElem <;> simp [rowsIdx, toRows]

namespace WinExpr
variable {σ : Schema} {u : DType}

attribute [local instance] DType.encHash

/-- Valores da janela em todas as linhas. -/
def evalArr (w : WinExpr σ u) (df : DataFrame σ) : Array (Option u.Val) :=
  let ev := w.e.evalFn df
  let key := (w.P.cols df.cols).enc
  let idx := List.finRange df.nrows
  let gs := groupMap key idx
  winGo key (fun k => w.f ((gs.getD k []).map fun i => (ev i, i.val))) idx ∅ #[]

theorem toList_evalArr (w : WinExpr σ u) (df : DataFrame σ) :
    (w.evalArr df).toList = (List.finRange df.nrows).map fun i => w.evalAt df.rowsIdx (df.row i) i.val := by
  have hk : ∀ i j, (w.P.row (df.row i) == w.P.row (df.row j))
      = ((w.P.cols df.cols).enc i == (w.P.cols df.cols).enc j) := fun i j => by
    rw [← Cols.enc_spec, w.P.row_cols, w.P.row_cols]; rfl
  unfold evalArr
  rw [toList_winGo _ _ [] _ _ _ (by intro k; simp [winRest])]
  simp only [List.length_nil, List.nil_append, getD_groupMap]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_finRange, Nat.zero_add]
    simp only [evalAt, partOf, DataFrame.rowsIdx_eq, ← List.map_take, List.filter_map, List.map_map, List.length_map]
    simp only [Function.comp_def, hk, Expr.evalFn_eq]
    rfl

end WinExpr

/-! ## Execução em buffers -/

namespace WinExpr
variable {σ : Schema} {u : DType}

/-- A janela sem `over`, pelo caminho do frame todo do kernel: não numera partições. Texto fica com o `run`. -/
def whole (w : WinExpr σ u) (df : DataFrame σ) (T : Nat) : Option (Column u df.nrows) :=
  if w.κ = [] ∧ u ≠ .utf8 then w.kern.bind fun K => K.one (fun _ => w.e.evalCol df) df.small T else none

theorem row_nil {κ : Schema} (hk : κ = []) (a b : Row κ) : (a == b) = true := by subst hk; rfl

theorem get_whole {w : WinExpr σ u} {df : DataFrame σ} {T : Nat} {c : Column u df.nrows} (e : w.whole df T = some c) (i : Fin df.nrows) :
    c.get i = w.evalAt df.rowsIdx (df.row i) i.val := by
  unfold whole at e
  split at e
  case isFalse => cases e
  rename_i hk
  obtain ⟨K, _, e⟩ := Option.bind_eq_some_iff.mp e
  rw [K.oneOk _ _ _ _ e i]
  have hl : min i.val df.nrows = i.val := by omega
  have ht : ∀ l : List (Fin df.nrows), l.filter (fun _ => true) = l := fun l => List.filter_eq_self.mpr fun _ _ => rfl
  simp only [evalAt, partOf, DataFrame.rowsIdx_eq, ← List.map_take, List.filter_map, List.map_map, List.length_map, evalCol_get, Function.comp_def,
    row_nil hk.1, ht, List.length_take, List.length_finRange, hl]

/-- A janela pelo kernel, com até `T` tarefas. `none` se a numeração das partições ou o kernel recusar. -/
def fast (w : WinExpr σ u) (df : DataFrame σ) (T : Nat) : Option (Column u df.nrows) :=
  match w.whole df T with
  | some c => some c
  | none => match partsOf (w.P.cols df.cols) df.small T with
    | none => none
    | some p => (w.kern.getD (.lists w.f)).run (fun _ => w.e.evalCol df) p df.small T

/-- **O kernel dá a denotação.** -/
theorem get_fast {w : WinExpr σ u} {df : DataFrame σ} {T : Nat} {c : Column u df.nrows} (e : w.fast df T = some c) (i : Fin df.nrows) :
    c.get i = w.evalAt df.rowsIdx (df.row i) i.val := by
  unfold fast at e
  split at e
  · rename_i hw; cases e; exact get_whole hw i
  split at e
  · cases e
  rename_i p hp
  have H : ∀ i j, (p.g i == p.g j) = (w.P.row (df.row i) == w.P.row (df.row j)) := fun i j => by
    rw [partsOf_spec hp i j, w.P.row_cols, w.P.row_cols]; rfl
  rw [(w.kern.getD (.lists w.f)).ok _ _ _ _ _ e i]
  simp only [evalAt, partOf, DataFrame.rowsIdx_eq, ← List.map_take, List.filter_map, List.map_map, List.length_map,
    Parts.rows, Parts.before, evalCol_get, Function.comp_def, H]

/-- A coluna da janela: pelo kernel, se der, ou pelas listas. -/
def evalColT (w : WinExpr σ u) (df : DataFrame σ) (T : Nat) : Column u df.nrows :=
  match w.fast df T with
  | some c => c
  | none => let a := w.evalArr df; Column.ofFn df.nrows (fun i => (a[i.val]?).join) df.small

theorem get_evalColT (w : WinExpr σ u) (df : DataFrame σ) (T : Nat) (i : Fin df.nrows) :
    (w.evalColT df T).get i = w.evalAt df.rowsIdx (df.row i) i.val := by
  unfold evalColT
  split
  · rename_i c e; exact get_fast e i
  · rw [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id]
    have : (w.evalArr df)[i.val]? = some (w.evalAt df.rowsIdx (df.row i) i.val) := by
      rw [← Array.getElem?_toList, w.toList_evalArr]; simp
    rw [this]; rfl

end WinExpr

/-! ## O verbo -/

/-- Janelas nomeadas (construa com `sel![…]`). -/
inductive Wins (σ : Schema) : Schema → Type where
  | nil : Wins σ []
  | cons (nm : String) {u : DType} {τ : Schema} (w : WinExpr σ u) (rest : Wins σ τ) : Wins σ ((nm, u) :: τ)

namespace Wins
variable {σ : Schema}

/-- Denotação: os valores das janelas na linha `r`, de posição `i`. -/
def evalAt : {τ : Schema} → Wins σ τ → List (Row σ × Nat) → Row σ → Nat → Row τ
  | [], .nil, _, _, _ => ()
  | _ :: _, .cons _ w rest, rows, r, i => (w.evalAt rows r i, rest.evalAt rows r i)

def evalCols : {τ : Schema} → Wins σ τ → (df : DataFrame σ) → Cols τ df.nrows
  | [], .nil, _ => .nil
  | _ :: _, .cons nm w rest, df =>
    .cons nm (w.evalColT df 16) (rest.evalCols df)

theorem row_evalCols {τ : Schema} (ws : Wins σ τ) (df : DataFrame σ) (i : Fin df.nrows) :
    (ws.evalCols df).row i = ws.evalAt df.rowsIdx (df.row i) i.val := by
  induction ws with
  | nil => rfl
  | @cons nm u τ w rest ih =>
    show ((w.evalColT df 16).get i, (rest.evalCols df).row i) = _
    rw [w.get_evalColT, ih]; rfl

end Wins

namespace DataFrame
variable {σ : Schema}

/-- `with_columns` com janelas: acrescenta (ou substitui) uma coluna por janela, todas
calculadas sobre o frame original. -/
def withWindows {τ ρ : Schema} (df : DataFrame σ) (ws : Wins σ τ) [U : Upsert σ τ ρ] : DataFrame ρ :=
  { nrows := df.nrows, cols := U.cols df.cols (ws.evalCols df), small := df.small }

/-- **Especificação de `withWindows`**: cada linha recebe o valor das janelas na sua posição;
número e ordem das linhas não mudam. -/
theorem toRows_withWindows {τ ρ : Schema} (df : DataFrame σ) (ws : Wins σ τ) [U : Upsert σ τ ρ] :
    (df.withWindows ws).toRows = df.rowsIdx.map fun ri => U.row ri.1 (ws.evalAt df.rowsIdx ri.1 ri.2) := by
  have e : ∀ i : Fin df.nrows, (U.cols df.cols (ws.evalCols df)).row i
      = U.row (df.row i) (ws.evalAt df.rowsIdx (df.row i) i.val) := fun i => by
    rw [U.row_cols, Wins.row_evalCols]; rfl
  show List.ofFn (fun i : Fin df.nrows => (U.cols df.cols (ws.evalCols df)).row i) = _
  conv => rhs; arg 2; rw [rowsIdx_eq]
  simp [e, List.finRange, List.map_ofFn, Function.comp_def]

end DataFrame

/-! ## Operações -/

namespace Expr
variable {σ : Schema} {t : DType}

/-- `.shift(n)`: a linha `i` recebe o valor da linha `i - n` (`n` negativo olha para a frente);
fora do frame (ou da partição), nulo. -/
def shift (e : Expr σ t) (n : Int := 1) : WinExpr σ t :=
  { name := s!"shift[{n}]", e, f := fun vs => shiftList n (vs.map (·.1)), P := .nil, kern := some (.shift n) }

/-- `.cum_sum()`: soma acumulada, sequencial. Inteiros de 8 e 16 bits somam em `int64`; os outros dão a volta no tipo, como no polars. -/
def cumSum {u : DType} [S : SumT t u] [NumT u] [C : CumT u] (e : Expr σ t) : WinExpr σ u :=
  { name := "cum_sum", e := S.wide e, f := fun vs => (cumGo NumT.add NumT.zero (vs.map (·.1)) #[]).toList, P := .nil, kern := C.kern }

end Expr

/-- `agg.over(ks)`: o agregado do grupo, repetido em cada linha (`pl.col(x).sum().over(ks)`).
`.over []` agrega o frame todo. -/
def AggExpr.over {σ : Schema} {u : DType} (a : AggExpr σ u) (ks : List String) {κ : Schema} [P : Project σ ks κ] :
    WinExpr σ u :=
  { name := a.name, e := a.e, f := fun vs => let v := a.f vs; List.replicate vs.length v, P, kern := a.winKern }

/-- A igualdade de linhas é reflexiva (nulo = nulo, `NaN` = `NaN`). -/
theorem Row.beq_self {σ : Schema} (r : Row σ) : (r == r) = true := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨nm, t⟩ := p
    show (r.1 == r.1 && (show Row σ from r.2) == r.2) = true
    rw [ih, Bool.and_true]
    cases r.1 with
    | none => rfl
    | some x => show (x == x) = true; rw [t.enc_spec]; exact beq_self_eq_true _

/-- **Agregação com `over`**: cada linha recebe exatamente o agregado que o `group_by` calcula
para o seu grupo (`AggExpr.eval`, inclusive a soma de `float64` em blocos). -/
theorem AggExpr.evalAt_over {σ : Schema} {u : DType} (a : AggExpr σ u) (ks : List String) {κ : Schema}
    [P : Project σ ks κ] (rows : List (Row σ × Nat)) (i : Nat) (hi : i < rows.length) :
    (a.over ks).evalAt rows rows[i].1 i = a.eval (rows.filter fun x => P.row x.1 == P.row rows[i].1) := by
  have hd := List.drop_eq_getElem_cons hi
  generalize rows[i] = r at hd ⊢
  have hlt : ((a.over ks).partOf (rows.take i) r.1).length < ((a.over ks).partOf rows r.1).length := by
    conv => rhs; rw [← List.take_append_drop i rows, hd]
    unfold WinExpr.partOf
    rw [List.filter_append, List.filter_cons, Row.beq_self]
    simp
  unfold WinExpr.evalAt
  simp only [over, List.length_map] at hlt ⊢
  rw [List.getElem?_replicate, ite_eq_left hlt]; rfl

end Tabulean
