import Tabulean.Api.Agg
import Tabulean.Api.GroupChain
import Tabulean.Compute.Join
import Tabulean.Api.Take
import Tabulean.Api.JoinKeys
import Tabulean.Api.JoinOne

/-! # Joins

`df.join other "id" (how := .left)`: o schema de saída é `σ ++ (τ sem "id")`, calculado por
instâncias (`DropCol`, `Suffixed`, `SAppend`). Uma coluna da direita cujo nome já existe à esquerda
ganha o sufixo `_right`, como no polars; se ainda assim sobrar nome repetido, o `join` não compila
(o polars dá `DuplicateError`). Chaves nulas não casam (polars: `nulls_equal=False`).
Ordem: linhas da esquerda na ordem original; para cada uma, os pares da direita na ordem
original (como `maintain_order="left_right"`).

`on` é um nome, `"id"`, ou uma lista, `["a", "b"]`. As chaves têm o mesmo nome e o mesmo tipo nos dois
lados. Com várias, uma linha com nulo em qualquer uma delas não casa.

`joinList` (uma chave) e `joinListOn` (qualquer `on`) são a definição, em listas. `joinT` calcula o mesmo por hash, com `T` tarefas: pares de
linhas (`joinPairsOf`) e depois a escolha das linhas, coluna a coluna (`Cols.takeIx`). Se cada linha da
esquerda sai uma vez, as colunas da esquerda saem sem cópia. `toRows_joinOn` diz que o resultado é
`joinListOn`, e `toRows_join`, que com uma chave é `joinList`; `semiJoin` e `antiJoin` têm os teoremas
`toRows_semiJoinOn`, `toRows_antiJoinOn`, `toRows_semiJoin` e `toRows_antiJoin`. Com 2^32 linhas ou mais à direita, roda a definição. -/

namespace Tabulean

inductive JoinHow where
  | inner | left
  deriving DecidableEq, Repr

section
variable {σ τ τ' ρ : Schema} {t : DType}

/-- Linhas da direita cuja chave é igual à da linha `l` (chave nula não casa). -/
def joinMatches (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (l : Row σ) (rs : List (Row τ)) :
    List (Row τ) :=
  match kl l with
  | none => []
  | some k => rs.filter (fun r => kr r == some k)

/-- Semântica do join em listas. -/
def joinRows (how : JoinHow) (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ)) : List (Row ρ) :=
  ls.flatMap fun l =>
    let ms := joinMatches kl kr l rs
    match how with
    | .inner => ms.map (fun r => app l (drop r))
    | .left => if ms.isEmpty then [app l (Row.nulls τ')] else ms.map (fun r => app l (drop r))

/-- **Left join com chave única à direita preserva o número de linhas.** -/
theorem length_joinRows_left (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ))
    (huniq : ∀ l ∈ ls, (joinMatches kl kr l rs).length ≤ 1) :
    (joinRows .left kl kr drop app ls rs).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [joinRows, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih (fun l' h => huniq l' (List.mem_cons_of_mem _ h))]
    have hl := huniq l List.mem_cons_self
    split
    · simp; omega
    · rename_i hne
      simp only [List.length_map]
      have : (joinMatches kl kr l rs).length ≠ 0 := by
        intro h0; apply hne; simp [List.length_eq_zero_iff.mp h0]
      omega

/-- Inner join com chave única à direita não aumenta o número de linhas. -/
theorem length_joinRows_inner_le (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ))
    (huniq : ∀ l ∈ ls, (joinMatches kl kr l rs).length ≤ 1) :
    (joinRows .inner kl kr drop app ls rs).length ≤ ls.length := by
  induction ls with
  | nil => simp [joinRows]
  | cons l ls ih =>
    simp only [joinRows, List.flatMap_cons, List.length_append, List.length_cons, List.length_map] at ih ⊢
    have := ih (fun l' h => huniq l' (List.mem_cons_of_mem _ h))
    have := huniq l List.mem_cons_self
    omega

/-- Cada linha do inner join vem de um par com chaves iguais (e não nulas). -/
theorem mem_joinRows_inner (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ)) (x : Row ρ)
    (hx : x ∈ joinRows .inner kl kr drop app ls rs) :
    ∃ l ∈ ls, ∃ r ∈ rs, ∃ k, kl l = some k ∧ (kr r == some k) = true ∧ x = app l (drop r) := by
  simp only [joinRows, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨l, hl, r, hr, rfl⟩ := hx
  unfold joinMatches at hr
  split at hr
  · simp at hr
  · rename_i k hk
    rw [List.mem_filter] at hr
    exact ⟨l, hl, r, hr.1, k, hk, hr.2, rfl⟩

end

namespace DataFrame
variable {σ τ : Schema}

/-- Abaixo disto (na soma dos dois lados), uma tarefa só. -/
def joinTasks (n T : Nat) : Nat := if n < GroupBy.minParRows then 1 else T

/-- Fecha `Schema.Distinct ρ` para schemas literais. -/
macro "distinct_names" : tactic => `(tactic| first
  | assumption
  | (unfold Schema.Distinct; decide +kernel)
  | fail "join: o resultado teria nomes de coluna repetidos, mesmo com o sufixo `_right`.\nUse `rename` antes do `join`.")

/-- Linhas do join (semântica). -/
def joinList {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow := .inner) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] : List (Row ρ) :=
  joinRows how (·.getIdx hl.idx) (·.getIdx hr.idx) (fun r => S.row (D.row r)) A.row df.toRows other.toRows

/-- Linhas do join para qualquer `on`: cada linha da esquerda com as da direita que casam (`JoinOn.rel`). -/
def joinListOn {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    (how : JoinHow := .inner) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ] : List (Row ρ) :=
  df.toRows.flatMap fun l =>
    let ms := other.toRows.filter (J.rel l)
    match how with
    | .inner => ms.map (fun r => A.row l (S.row (D.row r)))
    | .left => if ms.isEmpty then [A.row l (Row.nulls τ')] else ms.map (fun r => A.row l (S.row (D.row r)))

theorem _root_.Tabulean.joinMatches_eq_rel {t : DType} (ixl : Idx σ t) (ixr : Idx τ t) (l : Row σ) (rs : List (Row τ)) :
    joinMatches (·.getIdx ixl) (·.getIdx ixr) l rs = rs.filter (relOne ixl ixr l) := by
  unfold joinMatches relOne
  dsimp only
  cases l.getIdx ixl <;> simp

/-- Com uma chave, as duas definições são a mesma. -/
theorem joinListOn_eq {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] : df.joinListOn other on how = df.joinList other on how := by
  unfold joinListOn joinList joinRows
  simp only [joinMatches_eq_rel]
  rfl

/-- As linhas da direita que casam com a linha `i`, a partir das posições. -/
theorem filter_rel (df : DataFrame σ) (other : DataFrame τ) (rel : Row σ → Row τ → Bool) (i : Fin df.nrows) :
    other.toRows.filter (rel (df.row i)) =
      ((List.finRange other.nrows).filter fun r => rel (df.cols.row i) (other.cols.row r)).map other.row := by
  rw [toRows_eq_map, List.filter_map]; rfl

/-- Com os pares em dois arrays, as linhas saem na ordem deles. -/
theorem ofFn_pairs {m : Nat} {B C : Type} (x : Array (Fin m) × Array B) (l : List (Fin m × B)) (h : Chain.Rep x l)
    (hs : x.2.size = x.1.size) (f : Fin m → B → C) :
    List.ofFn (fun j : Fin x.1.size => f x.1[j.val] (x.2[j.val]'(by rw [hs]; exact j.isLt))) = l.map fun p => f p.1 p.2 := by
  have hl : x.1.size = l.length := by rw [← Array.length_toList, h.1, List.length_map]
  have hz : l = x.1.toList.zip x.2.toList := by rw [h.1, h.2, List.zip_map']; simp
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    subst hz
    simp

theorem rep_size {m : Nat} {B : Type} {x : Array (Fin m) × Array B} {l : List (Fin m × B)} (h : Chain.Rep x l) :
    x.2.size = x.1.size := by
  rw [← Array.length_toList, ← Array.length_toList, h.1, h.2, List.length_map, List.length_map]

/-- `join` por hash com até `T` tarefas. -/
def joinT {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    (how : JoinHow) (T : Nat) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] : DataFrame ρ :=
  let T := joinTasks (df.nrows + other.nrows) T
  if h32 : other.nrows < 2 ^ 32 then
    let right := S.cols (D.cols other.cols)
    -- direita bem menor: em geral cada linha da esquerda tem no máximo um par (`Api/JoinOne.lean`)
    match if other.nrows * 4 ≤ df.nrows ∧ other.nrows < 2 ^ 32 - 1 then J.one? df.cols other.cols df.small other.small (how == .inner) T else none with
    | some b => df.joinOne right b (how == .left) T
    | none =>
    match how with
    | .inner =>
      let p := J.inner df.cols other.cols df.small other.small T
      have hs : p.2.size = p.1.size := rep_size (J.inner_spec _ _ _ _ _ h32)
      if hm : p.1.size * 8 < USize.size then
        { nrows := p.1.size, small := hm
          cols := A.cols (df.cols.takeIx p.1 rfl hm T) (right.takeIx p.2 hs hm T) }
      else ofRows ρ (df.joinListOn other on .inner)
    | .left =>
      -- `nrows` marca a linha sem par: `takeOpt` devolve nulos
      let p := J.left df.cols other.cols df.small other.small T
      have hs : p.2.size = p.1.size := rep_size (J.left_spec _ _ _ _ _ h32)
      if hm : p.1.size * 8 < USize.size then
        { nrows := p.1.size, small := hm
          cols := A.cols (df.cols.takeIx p.1 rfl hm T) (right.takeOpt p.2 hs hm T) }
      else ofRows ρ (df.joinListOn other on .left)
  else ofRows ρ (df.joinListOn other on how)

/-- **O join por hash é a definição**, com qualquer `on` e qualquer número de tarefas. -/
theorem toRows_joinOnT {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    (how : JoinHow) (T : Nat) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] (hsize : (df.joinListOn other on how).length ≤ maxRows) :
    (df.joinT other on how T).toRows = df.joinListOn other on how := by
  have hc : ∀ l : List (Row ρ), l.map Row.canon = l := fun l => by
    rw [show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id]
  have href := (toRows_ofRows _ _ hsize).trans (hc _)
  have hrow : ∀ r, (S.cols (D.cols other.cols)).row r = S.row (D.row (other.row r)) := fun r => by
    rw [S.row_cols, D.row_cols]; rfl
  have hlist : df.joinListOn other on how = (List.finRange df.nrows).flatMap fun i =>
      let ms := ((List.finRange other.nrows).filter fun r => J.rel (df.cols.row i) (other.cols.row r)).map other.row
      match how with
      | .inner => ms.map (fun r => A.row (df.row i) (S.row (D.row r)))
      | .left => if ms.isEmpty then [A.row (df.row i) (Row.nulls τ')] else ms.map (fun r => A.row (df.row i) (S.row (D.row r))) := by
    unfold joinListOn
    rw [toRows_eq_map df, List.flatMap_map]
    simp only [filter_rel]
  unfold joinT
  simp only
  split
  · rename_i h32
    split
    · rename_i b hb
      split at hb
      · rename_i hn
        rw [toRows_joinOne, hlist]
        congr 1; funext i
        rw [J.one?_spec _ _ _ _ _ _ hn.2 hb i]
        unfold Chain.rowsOf
        cases how <;> by_cases hv : (b.get i - 1).toNat < other.nrows <;> simp [hv, hrow] <;> rfl
      · cases hb
    cases how with
    | inner =>
      simp only
      split
      · have R := J.inner_spec df.cols other.cols df.small other.small (joinTasks (df.nrows + other.nrows) T) h32
        have := ofFn_pairs _ _ R (rep_size R) (fun i r => A.row (df.row i) (S.row (D.row (other.row r))))
        show List.ofFn (fun j => (A.cols _ _).row j) = _
        simp only [A.row_cols, Cols.row_takeIx, hrow]
        refine this.trans ?_
        rw [hlist, List.map_flatMap]
        congr 1; funext i
        simp
      · exact href
    | left =>
      simp only
      split
      · have R := J.left_spec df.cols other.cols df.small other.small (joinTasks (df.nrows + other.nrows) T) h32
        have := ofFn_pairs _ _ R (rep_size R) (fun i r => A.row (df.row i)
          (if hv : r < other.nrows then S.row (D.row (other.row ⟨r, hv⟩)) else Row.nulls τ'))
        show List.ofFn (fun j => (A.cols _ _).row j) = _
        simp only [A.row_cols, Cols.row_takeIx, Cols.row_takeOpt, hrow]
        refine this.trans ?_
        rw [hlist, List.map_flatMap]
        congr 1; funext i
        cases (List.finRange other.nrows).filter fun r => J.rel (df.cols.row i) (other.cols.row r) <;> simp
      · exact href
  · exact href

/-- **O join por hash é a definição**, com qualquer número de tarefas. -/
theorem toRows_joinT {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow) (T : Nat) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] (hsize : (df.joinList other on how).length ≤ maxRows) :
    (df.joinT other on how T).toRows = df.joinList other on how := by
  rw [← joinListOn_eq] at hsize ⊢
  exact toRows_joinOnT df other on how T hsize

/-- `join` (inner/left) por uma chave, `on := "id"`, ou várias, `on := ["a", "b"]`, de mesmo nome e tipo
nos dois lados. Por hash, com até 16 tarefas (`joinT` escolhe outro número; o resultado é o mesmo). -/
def join {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    (how : JoinHow := .inner) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ :=
  df.joinT other on how 16

/-- **Especificação de `join`** para qualquer `on` (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_joinOn {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    (how : JoinHow) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (hsize : (df.joinListOn other on how).length ≤ maxRows) :
    (df.join other on how hd).toRows = df.joinListOn other on how :=
  toRows_joinOnT df other on how 16 hsize

/-- **Especificação de `join`** com uma chave (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_join {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (hsize : (df.joinList other on how).length ≤ maxRows) :
    (df.join other on how hd).toRows = (df.joinList other on how).map Row.canon :=
  (toRows_joinT df other on how 16 hsize).trans (by
    rw [show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id])

/-- A chave é única em `other`. -/
def KeyUnique {t : DType} (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] : Prop :=
  ∀ k : t.Val, (other.toRows.filter (fun r => r.getIdx hr.idx == some k)).length ≤ 1

/-- `KeyUnique` em termos da lista de chaves não nulas. -/
theorem keyUnique_iff_count {t : DType} (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] :
    other.KeyUnique on ↔ ∀ k : t.Val, (other.toRows.filterMap (·.getIdx hr.idx)).count k ≤ 1 := by
  unfold KeyUnique
  simp only [List.count_filterMap, List.countP_eq_length_filter]

/-- Com `BEq` legítimo (inteiros, bool; não `Float`), `KeyUnique` é decidível: basta olhar as
chaves que ocorrem. É o *checker* do nível 2 para joins. -/
instance {t : DType} [LawfulBEq t.Val] (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] :
    Decidable (other.KeyUnique on) :=
  let L := other.toRows.filterMap (·.getIdx hr.idx)
  decidable_of_iff (∀ k ∈ L, L.count k ≤ 1) (by
    rw [keyUnique_iff_count]
    constructor
    · intro h k
      by_cases hk : k ∈ L
      · exact h k hk
      · rw [List.count_eq_zero_of_not_mem hk]; omega
    · intro h k _; exact h k)

/-- **Left join com chave única à direita preserva o número de linhas** (no frame). -/
theorem nrows_join_left {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (huniq : other.KeyUnique on) :
    (df.join other on .left hd).nrows = df.nrows := by
  have hlen : (df.joinList other on .left).length = df.nrows := by
    rw [joinList, length_joinRows_left, length_toRows]
    intro l _
    unfold joinMatches
    split
    · simp
    · rename_i k _; exact huniq k
  rw [← length_toRows, toRows_join _ _ _ _ (by rw [hlen]; exact maxRows_of_small df.small),
    List.length_map, hlen]

/-- O mesmo para qualquer `on`: se nenhuma linha da esquerda casa com duas da direita, o left join preserva o
número de linhas. -/
theorem nrows_joinOn_left {τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
    [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (huniq : ∀ l ∈ df.toRows, (other.toRows.filter (J.rel l)).length ≤ 1) :
    (df.join other on .left hd).nrows = df.nrows := by
  have hlen : (df.joinListOn other on .left).length = df.nrows := by
    rw [← length_toRows]
    unfold joinListOn
    generalize df.toRows = ls at huniq
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.flatMap_cons, List.length_append, ih fun l h => huniq l (List.mem_cons_of_mem _ h), List.length_cons, Nat.add_comm]
      congr 1
      have := huniq l List.mem_cons_self
      cases h : other.toRows.filter (J.rel l) with
      | nil => rfl
      | cons x xs => rw [h] at this; simp at this ⊢; exact this
  rw [← length_toRows, toRows_joinOn _ _ _ _ (by rw [hlen]; exact maxRows_of_small df.small), hlen]

/-- As linhas `a` (distintas, em ordem) do frame, com até `T` tarefas. -/
def takeSel (df : DataFrame σ) (a : Array (Fin df.nrows)) (h : a.size ≤ df.nrows) (T : Nat) : DataFrame σ :=
  df.takeT (fun j : Fin a.size => a[j]) (by have := df.small; omega) T

theorem takeSel_selIdx (df : DataFrame σ) (p : Fin df.nrows → Bool) (a : Array (Fin df.nrows)) (ha : a = selIdx df.nrows p)
    (h : a.size ≤ df.nrows) (T : Nat) : df.takeSel a h T = df.filterIdx p := by
  subst ha; unfold takeSel filterIdx; rw [takeT_eq]

/-- Semi join (`keep = true`) ou anti join (`keep = false`), por hash, com até `T` tarefas. -/
def semiAntiT {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String) (keep : Bool) (T : Nat)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] : DataFrame σ :=
  if h32 : other.nrows < 2 ^ 32 then
    let T := joinTasks (df.nrows + other.nrows) T
    df.takeSel (matchIdx (df.cols.getIdx hl.idx) (other.cols.getIdx hr.idx) keep df.small other.small T)
      (by rw [matchIdx_eq _ _ _ _ _ h32]; exact selIdx_size_le _ _) T
  else
    let rs := other.toRows
    df.filter fun l => (!(joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l rs).isEmpty) == keep

/-- **O semi/anti join por hash é o filtro da definição.** -/
theorem semiAntiT_eq {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String) (keep : Bool) (T : Nat)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
    df.semiAntiT other on keep T =
      df.filter fun l => (!(joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l other.toRows).isEmpty) == keep := by
  unfold semiAntiT
  split
  · rename_i h32
    rw [takeSel_selIdx _ _ _ (matchIdx_eq _ _ _ _ _ h32 _), filter]
    congr 1; funext i
    rw [show (df.row i) = df.cols.row i from rfl, joinMatches_eq_rel, matchRows_eq_rel]
    rw [show df.cols.row i = df.row i from rfl, filter_rel, List.isEmpty_map]; rfl
  · rfl

/-- As linhas `a` do frame, com até `T` tarefas: como `takeSel`, com o texto copiado em bytes e sem cópia
nenhuma se forem todas. -/
def takeRows (df : DataFrame σ) (a : Array (Fin df.nrows)) (h : a.size ≤ df.nrows) (T : Nat) : DataFrame σ :=
  have h8 : a.size * 8 < USize.size := by have := df.small; omega
  { nrows := a.size, small := h8, cols := df.cols.takeIx a rfl h8 T }

theorem toRows_takeRows (df : DataFrame σ) (a : Array (Fin df.nrows)) (h : a.size ≤ df.nrows) (T : Nat) :
    (df.takeRows a h T).toRows = (df.takeSel a h T).toRows := by
  unfold takeRows takeSel
  rw [takeT_eq]
  show List.ofFn (fun j => (df.cols.takeIx a rfl _ T).row j) = List.ofFn (fun j => (df.cols.gather _ _).row j)
  congr 1; funext j
  rw [Cols.row_takeIx]; exact (Cols.row_gather ..).symm

end DataFrame

/-- A chave `on` com a regra de nulos: com `false`, a de `JoinOn`; a de `true` está em `Api/JoinSemi.lean`. -/
class JoinOnNulls (σ τ : Schema) {K : Type} (on : K) (nullsEqual : Bool) where
  toOn : JoinOn σ τ on

instance {σ τ : Schema} {K : Type} {on : K} [J : JoinOn σ τ on] : JoinOnNulls σ τ on false := ⟨J⟩

namespace DataFrame
variable {σ τ : Schema}

/-- Semi ou anti join por hash, para qualquer `on`: o que `semiJoin` e `antiJoin` executam. -/
def semiAntiRows {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (keep : Bool) (T : Nat)
    [J : JoinOn σ τ on] : DataFrame σ :=
  if h32 : other.nrows < 2 ^ 32 then
    let T := joinTasks (df.nrows + other.nrows) T
    df.takeRows (J.idx df.cols other.cols keep df.small other.small T)
      (by rw [J.idx_eq _ _ _ _ _ _ h32]; exact selIdx_size_le _ _) T
  else
    let rs := other.toRows
    df.filter fun l => (!(rs.filter (J.rel l)).isEmpty) == keep

theorem toRows_semiAntiRowsOn {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (keep : Bool) (T : Nat)
    [J : JoinOn σ τ on] :
    (df.semiAntiRows other on keep T).toRows = df.toRows.filter fun l => (!(other.toRows.filter (J.rel l)).isEmpty) == keep := by
  unfold semiAntiRows
  split
  · rename_i h32
    rw [toRows_takeRows, takeSel_selIdx _ _ _ (J.idx_eq _ _ _ _ _ _ h32), ← toRows_filter, filter]
    congr 2; funext i
    rw [filter_rel, List.isEmpty_map]
  · rw [toRows_filter]

theorem toRows_semiAntiRows {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String) (keep : Bool) (T : Nat)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
    (df.semiAntiRows other on keep T).toRows = (df.semiAntiT other on keep T).toRows := by
  rw [toRows_semiAntiRowsOn, semiAntiT_eq, toRows_filter]
  simp only [joinMatches_eq_rel]; rfl

/-- `semi` join: linhas da esquerda que têm par à direita. `on` é um nome, uma lista de nomes ou `leftRight`. Com
`(nullsEqual := true)`, nulo casa com nulo (`toRows_semiJoinNulls`). -/
def semiJoin {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (nullsEqual : Bool := false) [J : JoinOnNulls σ τ on nullsEqual] :
    DataFrame σ :=
  df.semiAntiRows other on true 16 (J := J.toOn)

/-- `anti` join: linhas da esquerda sem par à direita. `on` e `nullsEqual` como em `semiJoin`. -/
def antiJoin {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) (nullsEqual : Bool := false) [J : JoinOnNulls σ τ on nullsEqual] :
    DataFrame σ :=
  df.semiAntiRows other on false 16 (J := J.toOn)

/-- **Especificação de `semiJoin`** para qualquer `on`: as linhas com algum par. -/
theorem toRows_semiJoinOn {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinOn σ τ on] :
    (df.semiJoin other on).toRows = df.toRows.filter fun l => !(other.toRows.filter (J.rel l)).isEmpty := by
  rw [semiJoin, toRows_semiAntiRowsOn]; simp

/-- **Especificação de `antiJoin`** para qualquer `on`: as linhas sem nenhum par (inclusive as de chave nula). -/
theorem toRows_antiJoinOn {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K) [J : JoinOn σ τ on] :
    (df.antiJoin other on).toRows = df.toRows.filter fun l => (other.toRows.filter (J.rel l)).isEmpty := by
  rw [antiJoin, toRows_semiAntiRowsOn]; simp

/-- **Especificação de `semiJoin`**: as linhas com algum par. -/
theorem toRows_semiJoin {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
    (df.semiJoin other on).toRows =
      df.toRows.filter fun l => !(joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l other.toRows).isEmpty := by
  rw [semiJoin, toRows_semiAntiRows, semiAntiT_eq, toRows_filter]
  simp

/-- **Especificação de `antiJoin`**: as linhas sem nenhum par (inclusive as de chave nula). -/
theorem toRows_antiJoin {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
    (df.antiJoin other on).toRows =
      df.toRows.filter fun l => (joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l other.toRows).isEmpty := by
  rw [antiJoin, toRows_semiAntiRows, semiAntiT_eq, toRows_filter]
  simp

end DataFrame
end Tabulean
