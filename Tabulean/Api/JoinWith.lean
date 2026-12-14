import Tabulean.Api.JoinNulls

/-! # `joinWith`: o join com todas as opções

`df.joinWith other "id" (how := .right) (suffix := "_r") (nullsEqual := true) (coalesce := some false)`.
Os argumentos têm o nome e o padrão do `join` do polars:

* `how`: `.inner`, `.left`, `.right` ou `.full`.
* `suffix` (padrão `"_right"`): o que entra no fim do nome de uma coluna da direita que já existe à esquerda.
* `nullsEqual` (padrão `false`): nulo casa com nulo. Com várias chaves, a comparação é coluna a coluna.
* `coalesce`: `some true` deixa uma coluna por chave, e `some false`, as duas. O padrão, `none`, junta as chaves
  em `.inner`, `.left` e `.right`, e deixa as duas em `.full`.

Com as chaves juntas, `.right` fica com as colunas-chave da direita, no lugar delas, e os outros com as da
esquerda. Em `.full`, a chave vem da direita nas linhas que só existem lá.

É um verbo à parte porque o schema do resultado depende das opções (`JoinShape`). `join` continua como é.

Ordem das linhas: `.inner`, `.left` e `.full` seguem a esquerda (`maintain_order="left_right"`), e `.right`, a
direita (`"right_left"`). -/

namespace Tabulean

/-- O `how` de `joinWith`. -/
inductive JoinStrategy where
  | inner | left | right | full
  deriving DecidableEq, Repr

/-! ## As chaves -/

/-- As colunas-chave `on` dos dois lados, com os mesmos tipos. -/
class JoinCols (σ τ : Schema) {K : Type} (on : K) where
  k : String
  t : DType
  κ : Schema
  left : {n : Nat} → Cols σ n → Cols ((k, t) :: κ) n
  leftRow : Row σ → Row ((k, t) :: κ)
  left_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (left cs).row i = leftRow (cs.row i)
  right : {n : Nat} → Cols τ n → Cols ((k, t) :: κ) n
  rightRow : Row τ → Row ((k, t) :: κ)
  right_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (right cs).row i = rightRow (cs.row i)

/-- A linha `l` da esquerda casa com a `r` da direita? -/
def JoinCols.rel {σ τ : Schema} {K : Type} (on : K) [J : JoinCols σ τ on] (nullsEqual : Bool) (l : Row σ) (r : Row τ) : Bool :=
  JoinKeys.relN nullsEqual (J.leftRow l) (J.rightRow r)

@[reducible] def JoinCols.ofOne {σ τ : Schema} {K : Type} (on : K) {a b : String} {t : DType} (hl : HasIdx σ a t) (hr : HasIdx τ b t) :
    JoinCols σ τ on where
  k := a
  t := t
  κ := []
  left cs := .cons a (cs.getIdx hl.idx) .nil
  leftRow r := (r.getIdx hl.idx, ())
  left_cols cs i := by rw [Cols.row_getIdx]; rfl
  right cs := .cons a (cs.getIdx hr.idx) .nil
  rightRow r := (r.getIdx hr.idx, ())
  right_cols cs i := by rw [Cols.row_getIdx]; rfl

instance JoinCols.one {σ τ : Schema} {on : String} {t : DType} [hl : HasIdx σ on t] [hr : HasIdx τ on t] : JoinCols σ τ on :=
  .ofOne on hl hr
instance JoinCols.oneLR {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] :
    JoinCols σ τ (leftRight a b) := .ofOne _ hl hr

instance JoinCols.many {σ τ κ : Schema} {k : String} {ks : List String} {t : DType} [L : Project σ (k :: ks) ((k, t) :: κ)]
    [R : Project τ (k :: ks) ((k, t) :: κ)] : JoinCols σ τ (k :: ks) :=
  ⟨k, t, κ, L.cols, L.row, L.row_cols, R.cols, R.row, R.row_cols⟩

instance JoinCols.manyLR {σ τ κ κ' : Schema} {a : String} {as bs : List String} {t : DType} [L : Project σ (a :: as) ((a, t) :: κ)]
    [R : Project τ bs κ'] [S : SameTypes κ' ((a, t) :: κ)] : JoinCols σ τ (leftRight (a :: as) bs) :=
  ⟨a, t, κ, L.cols, L.row, L.row_cols, fun cs => S.cols (R.cols cs), fun r => S.row (R.row r),
    fun cs i => by rw [S.row_cols, R.row_cols]⟩

/-- As colunas de `σ` sem as chaves da esquerda. -/
class DropLeft (σ : Schema) {K : Type} (on : K) (σ₁ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols σ₁ n
  row : Row σ → Row σ₁
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropLeft.one {σ σ₁ : Schema} {on : String} [D : DropCol σ on σ₁] : DropLeft σ on σ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropLeft.many {σ σ₁ : Schema} {on : List String} [D : DropCols σ on σ₁] : DropLeft σ on σ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropLeft.leftRight {σ σ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [D : DropLeft σ a σ₁] : DropLeft σ (leftRight a b) σ₁ :=
  ⟨D.cols, D.row, D.row_cols⟩

/-! ## O sufixo -/

/-- `nm' = nm ++ suffix`, calculado em tempo de compilação. -/
class SuffixName (nm suffix : String) (nm' : outParam String) where
  eq : nm' = nm ++ suffix

instance SuffixName.mk' {nm suffix : String} {l s c : List Char} [h : StrEq nm (String.ofList l)] [h' : StrEq suffix (String.ofList s)]
    [a : CharsAppend l s c] : SuffixName nm suffix (String.ofList c) :=
  ⟨by rw [h.eq, h'.eq, ← a.eq, String.ofList_append]⟩

/-- As colunas de `τ`, com `suffix` no fim dos nomes que existem em `σ`. -/
class SuffixedBy (σ τ : Schema) (suffix : String) (τ' : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ' n
  row : Row τ → Row τ'
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance SuffixedBy.nil {σ : Schema} {suffix : String} : SuffixedBy σ [] suffix [] := ⟨id, id, fun _ _ => rfl⟩

instance (priority := high) SuffixedBy.clash {σ τ τ' : Schema} {nm nm' suffix : String} {t u : DType} [HasIdx σ nm u]
    [SuffixName nm suffix nm'] [S : SuffixedBy σ τ suffix τ'] : SuffixedBy σ ((nm, t) :: τ) suffix ((nm', t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm' c (S.cols rest)
  row r := (r.1, S.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i)

instance (priority := low) SuffixedBy.keep {σ τ τ' : Schema} {nm suffix : String} {t : DType} [S : SuffixedBy σ τ suffix τ'] :
    SuffixedBy σ ((nm, t) :: τ) suffix ((nm, t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm c (S.cols rest)
  row r := (r.1, S.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i)

/-! ## As chaves juntas do `.full` -/

/-- `a` onde tem valor, e `b` no resto. -/
def Column.orElse {t : DType} {n : Nat} (a b : Column t n) (h : n * 8 < USize.size) : Column t n :=
  match a.valid with
  | none => a
  | some v => pickCol h v a b

theorem Column.get_orElse {t : DType} {n : Nat} (a b : Column t n) (h) (i : Fin n) :
    (a.orElse b h).get i = (a.get i <|> b.get i) := by
  have hv : validOf a.valid i = a.validAt i := congrFun (validOf_eq a) i
  unfold Column.orElse
  rw [Column.get_eq_validAt a, ← hv]
  split
  · rename_i e; rw [Column.get_eq_validAt, ← hv, e]; simp [validOf]
  · rename_i v e
    rw [get_pickCol, Column.get_eq_validAt a, ← hv, e]
    show _ = ((if v.get i = true then _ else _) <|> _)
    cases h : v.get i <;> simp [validOf, h]

def Row.setIdx : {σ : Schema} → {t : DType} → Row σ → Idx σ t → Option t.Val → Row σ
  | _ :: _, _, r, .here, x => (x, r.2)
  | _ :: _, _, r, .there i, x => (r.1, Row.setIdx r.2 i x)

def Cols.setIdx : {σ : Schema} → {n : Nat} → {t : DType} → Cols σ n → Idx σ t → Column t n → Cols σ n
  | _ :: _, _, _, .cons nm _ rest, .here, x => .cons nm x rest
  | _ :: _, _, _, .cons nm c rest, .there i, x => .cons nm c (Cols.setIdx rest i x)

theorem Cols.row_setIdx {σ : Schema} {n : Nat} {t : DType} (cs : Cols σ n) (ix : Idx σ t) (c : Column t n) (i : Fin n) :
    (cs.setIdx ix c).row i = (cs.row i).setIdx ix (c.get i) := by
  induction ix with
  | here => cases cs; rfl
  | there ix ih => cases cs with | cons _ _ rest => exact congrArg (Prod.mk _) (ih rest c)

/-- As colunas da esquerda, em que cada chave nula passa a ser a da direita. -/
class CoalesceOn (σ τ : Schema) {K₁ K₂ : Type} (a : K₁) (b : K₂) where
  cols : {n : Nat} → Cols σ n → Cols τ n → n * 8 < USize.size → Cols σ n
  row : Row σ → Row τ → Row σ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (h) (i : Fin n), (cols cs ds h).row i = row (cs.row i) (ds.row i)

instance CoalesceOn.one {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] : CoalesceOn σ τ a b where
  cols cs ds h := cs.setIdx hl.idx ((cs.getIdx hl.idx).orElse (ds.getIdx hr.idx) h)
  row l r := l.setIdx hl.idx (l.getIdx hl.idx <|> r.getIdx hr.idx)
  row_cols cs ds h i := by rw [Cols.row_setIdx, Column.get_orElse, Cols.row_getIdx, Cols.row_getIdx]

instance CoalesceOn.nil {σ τ : Schema} : CoalesceOn σ τ ([] : List String) ([] : List String) := ⟨fun cs _ _ => cs, fun l _ => l, fun _ _ _ _ => rfl⟩
instance CoalesceOn.cons {σ τ : Schema} {a b : String} {as bs : List String} [C : CoalesceOn σ τ a b] [Cs : CoalesceOn σ τ as bs] :
    CoalesceOn σ τ (a :: as) (b :: bs) where
  cols cs ds h := Cs.cols (C.cols cs ds h) ds h
  row l r := Cs.row (C.row l r) r
  row_cols cs ds h i := by rw [Cs.row_cols, C.row_cols]

/-- `CoalesceOn` a partir de `on`. -/
class CoalesceKeys (σ τ : Schema) {K : Type} (on : K) where
  cols : {n : Nat} → Cols σ n → Cols τ n → n * 8 < USize.size → Cols σ n
  row : Row σ → Row τ → Row σ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (h) (i : Fin n), (cols cs ds h).row i = row (cs.row i) (ds.row i)

instance CoalesceKeys.one {σ τ : Schema} {on : String} [C : CoalesceOn σ τ on on] : CoalesceKeys σ τ on := ⟨C.cols, C.row, C.row_cols⟩
instance CoalesceKeys.many {σ τ : Schema} {on : List String} [C : CoalesceOn σ τ on on] : CoalesceKeys σ τ on := ⟨C.cols, C.row, C.row_cols⟩
instance CoalesceKeys.leftRight {σ τ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [C : CoalesceOn σ τ a b] : CoalesceKeys σ τ (leftRight a b) :=
  ⟨C.cols, C.row, C.row_cols⟩

/-! ## O schema do resultado -/

/-- As colunas do resultado de `joinWith`: o que fica de cada lado (`left`, `right`) e como se juntam (`cols`). -/
class JoinShape (σ τ : Schema) {K : Type} (on : K) (how : JoinStrategy) (coalesce : Option Bool) (suffix : String) (ρ : outParam Schema) where
  σ₁ : Schema
  τ₁ : Schema
  left : {n : Nat} → Cols σ n → Cols σ₁ n
  leftRow : Row σ → Row σ₁
  left_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (left cs).row i = leftRow (cs.row i)
  right : {n : Nat} → Cols τ n → Cols τ₁ n
  rightRow : Row τ → Row τ₁
  right_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (right cs).row i = rightRow (cs.row i)
  cols : {n : Nat} → Cols σ₁ n → Cols τ₁ n → n * 8 < USize.size → Cols ρ n
  row : Row σ₁ → Row τ₁ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ₁ n) (ds : Cols τ₁ n) (h) (i : Fin n), (cols cs ds h).row i = row (cs.row i) (ds.row i)

namespace JoinShape
variable {σ τ σ₁ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String}

/-- As duas colunas de cada chave. -/
@[reducible] def both (how : JoinStrategy) (co : Option Bool) [S : SuffixedBy σ τ suffix τ'] [A : SAppend σ τ' ρ] :
    JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ', id, id, fun _ _ => rfl, S.cols, S.row, S.row_cols, fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩

/-- Só as chaves da esquerda. -/
@[reducible] def keepLeft (how : JoinStrategy) (co : Option Bool) [D : DropOn τ on τ₁] [S : SuffixedBy σ τ₁ suffix τ'] [A : SAppend σ τ' ρ] :
    JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ', id, id, fun _ _ => rfl, fun cs => S.cols (D.cols cs), fun r => S.row (D.row r), fun cs i => by rw [S.row_cols, D.row_cols],
    fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩

/-- Só as chaves da direita. -/
@[reducible] def keepRight (how : JoinStrategy) (co : Option Bool) [D : DropLeft σ on σ₁] [S : SuffixedBy σ₁ τ suffix τ'] [A : SAppend σ₁ τ' ρ] :
    JoinShape σ τ on how co suffix ρ :=
  ⟨σ₁, τ', D.cols, D.row, D.row_cols, S.cols, S.row, S.row_cols, fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩

/-- Uma coluna por chave, com o valor de um lado ou do outro. -/
@[reducible] def merged (how : JoinStrategy) (co : Option Bool) [C : CoalesceKeys σ τ on] [D : DropOn τ on τ₁] [S : SuffixedBy σ τ₁ suffix τ']
    [A : SAppend σ τ' ρ] : JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ, id, id, fun _ _ => rfl, id, id, fun _ _ => rfl,
    fun cs ds h => A.cols (C.cols cs ds h) (S.cols (D.cols ds)), fun l r => A.row (C.row l r) (S.row (D.row r)),
    fun cs ds h i => by rw [A.row_cols, C.row_cols, S.row_cols, D.row_cols]⟩

instance both' {how : JoinStrategy} [SuffixedBy σ τ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on how (some false) suffix ρ := both ..
instance full [SuffixedBy σ τ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on .full none suffix ρ := both ..
instance inner [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on .inner none suffix ρ := keepLeft ..
instance inner' [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on .inner (some true) suffix ρ := keepLeft ..
instance left_ [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on .left none suffix ρ := keepLeft ..
instance left' [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on .left (some true) suffix ρ := keepLeft ..
instance right_ [DropLeft σ on σ₁] [SuffixedBy σ₁ τ suffix τ'] [SAppend σ₁ τ' ρ] : JoinShape σ τ on .right none suffix ρ := keepRight ..
instance right' [DropLeft σ on σ₁] [SuffixedBy σ₁ τ suffix τ'] [SAppend σ₁ τ' ρ] : JoinShape σ τ on .right (some true) suffix ρ := keepRight ..
instance full' [CoalesceKeys σ τ on] [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] :
    JoinShape σ τ on .full (some true) suffix ρ := merged ..

end JoinShape

/-! ## A definição -/

/-- Os pares de linhas do join. `none` é o lado que falta. -/
def joinStrategyPairs {A B : Type} (how : JoinStrategy) (rel : A → B → Bool) (ls : List A) (rs : List B) : List (Option A × Option B) :=
  let left := ls.flatMap fun l =>
    let ms := rs.filter (rel l)
    if ms.isEmpty then [(some l, none)] else ms.map fun r => (some l, some r)
  match how with
  | .inner => ls.flatMap fun l => (rs.filter (rel l)).map fun r => (some l, some r)
  | .left => left
  | .right => rs.flatMap fun r =>
    let ms := ls.filter (rel · r)
    if ms.isEmpty then [(none, some r)] else ms.map fun l => (some l, some r)
  | .full => left ++ (rs.filter fun r => !ls.any (rel · r)).map fun r => (none, some r)

/-- `f` da linha, ou a linha de nulos. -/
def Row.orNulls {σ σ₁ : Schema} (f : Row σ → Row σ₁) : Option (Row σ) → Row σ₁
  | some r => f r
  | none => Row.nulls σ₁

theorem joinStrategyPairs_map {A B A' B' : Type} (how : JoinStrategy) (f : A' → A) (g : B' → B) (rel : A → B → Bool) (ls : List A') (rs : List B') :
    joinStrategyPairs how rel (ls.map f) (rs.map g) =
      (joinStrategyPairs how (fun a b => rel (f a) (g b)) ls rs).map fun p => (p.1.map f, p.2.map g) := by
  have hl : ((ls.map f).flatMap fun l =>
      let ms := (rs.map g).filter (rel l)
      if ms.isEmpty then [(some l, none)] else ms.map fun r => (some l, some r)) =
      (ls.flatMap fun l =>
        let ms := rs.filter fun b => rel (f l) (g b)
        if ms.isEmpty then [(some l, none)] else ms.map fun r => (some l, some r)).map fun p => (p.1.map f, p.2.map g) := by
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext l
    simp only [List.filter_map, Function.comp_def]
    cases rs.filter fun b => rel (f l) (g b) <;> simp
  cases how with
  | inner =>
    show List.flatMap _ _ = List.map _ (List.flatMap _ _)
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext l
    simp [List.filter_map, Function.comp_def]
  | left => exact hl
  | right =>
    show List.flatMap _ _ = List.map _ (List.flatMap _ _)
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext r
    simp only [List.filter_map, Function.comp_def]
    cases ls.filter fun a => rel (f a) (g r) <;> simp
  | full =>
    show _ ++ _ = List.map _ (_ ++ _)
    rw [List.map_append, ← hl]
    congr 1
    simp [List.filter_map, Function.comp_def, List.any_map]

/-- Os pares do `.full` em índices: `JoinFull.index` sobre os pares do `.left`. -/
theorem JoinFull.index_pairs {nl nr : Nat} (rel : Fin nl → Fin nr → Bool) (p : Array (Fin nl) × Array Nat)
    (R : Chain.Rep p ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter (rel i)
      if ms.isEmpty then [(i, nr)] else ms.map fun r => (i, r.val))) (T : Nat) :
    (index (nr := nr) p T).1.toList = (joinStrategyPairs .full rel (List.finRange nl) (List.finRange nr)).map (fun x => (x.1.map (·.val)).getD nl) ∧
    (index (nr := nr) p T).2.toList = (joinStrategyPairs .full rel (List.finRange nl) (List.finRange nr)).map (fun x => (x.2.map (·.val)).getD nr) := by
  obtain ⟨z1, z2⟩ := zip_index (nr := nr) _ _ R T
  have hp : ∀ r : Fin nr, decide (r.val ∈ ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter (rel i)
      if ms.isEmpty then [(i, nr)] else ms.map fun r => (i, r.val)).map (·.2)) = (List.finRange nl).any (rel · r) := by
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
        exact ⟨i', (List.mem_filter.mp hr').2⟩
    · rintro ⟨i, hr⟩
      have hm : r ∈ (List.finRange nr).filter (rel i) := List.mem_filter.mpr ⟨List.mem_finRange _, hr⟩
      refine ⟨(i, r.val), ⟨i, ?_⟩, rfl⟩
      rw [ite_eq_right (by intro e; rw [List.isEmpty_iff] at e; rw [e] at hm; cases hm)]
      exact List.mem_map.mpr ⟨r, hm, rfl⟩
  simp only [hp] at z1 z2
  constructor
  · rw [z1]
    show _ = List.map _ (_ ++ _)
    rw [List.map_append]
    congr 1
    · rw [List.map_map, List.map_flatMap, List.map_flatMap]
      congr 1; funext i
      cases (List.finRange nr).filter (rel i) <;> simp
    · rw [List.map_map]; rfl
  · rw [z2]
    show _ = List.map _ (_ ++ _)
    rw [List.map_append]
    congr 1
    · rw [List.map_map, List.map_flatMap, List.map_flatMap]
      congr 1; funext i
      cases (List.finRange nr).filter (rel i) <;> simp
    · rw [List.map_map]; rfl

namespace DataFrame
variable {σ τ ρ : Schema} {K : Type}

/-- As linhas de `joinWith`: os pares (`joinStrategyPairs`) de linhas com chaves iguais (`JoinCols.rel`), cada um virando
uma linha (`JoinShape.row`). -/
def joinWithList (df : DataFrame σ) (other : DataFrame τ) (on : K) (how : JoinStrategy) (suffix : String) (nullsEqual : Bool)
    (coalesce : Option Bool) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ] : List (Row ρ) :=
  (joinStrategyPairs how (JoinCols.rel on nullsEqual) df.toRows other.toRows).map fun p =>
    O.row (Row.orNulls O.leftRow p.1) (Row.orNulls O.rightRow p.2)

/-- `joinWith` por hash, com até `T` tarefas. -/
def joinWithT (df : DataFrame σ) (other : DataFrame τ) (on : K) (how : JoinStrategy) (suffix : String) (nullsEqual : Bool)
    (coalesce : Option Bool) (T : Nat) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ] : DataFrame ρ :=
  let T := joinTasks (df.nrows + other.nrows) T
  let nl := df.nrows
  let nr := other.nrows
  let kl := J.left df.cols
  let kr := J.right other.cols
  let list := fun (_ : Unit) => ofRows ρ (df.joinWithList other on how suffix nullsEqual coalesce)
  if nl < 2 ^ 32 ∧ nr < 2 ^ 32 then
    match how with
    | .inner =>
      let p := JoinKeys.keyPairs nullsEqual kl kr (fun r => r) none df.small other.small T
      if h : p.2.size = p.1.size ∧ p.1.size * 8 < USize.size then
        ⟨p.1.size, O.cols ((O.left df.cols).takeIx p.1 rfl h.2 T) ((O.right other.cols).takeIx p.2 h.1 h.2 T) h.2, h.2⟩
      else list ()
    | .left =>
      let p := JoinKeys.keyPairs nullsEqual kl kr (fun r => r.val) (some nr) df.small other.small T
      if h : p.2.size = p.1.size ∧ p.1.size * 8 < USize.size then
        ⟨p.1.size, O.cols ((O.left df.cols).takeIx p.1 rfl h.2 T) ((O.right other.cols).takeOpt p.2 h.1 h.2 T) h.2, h.2⟩
      else list ()
    | .right =>
      let p := JoinKeys.keyPairs nullsEqual kr kl (fun l => l.val) (some nl) other.small df.small T
      if h : p.2.size = p.1.size ∧ p.1.size * 8 < USize.size then
        ⟨p.1.size, O.cols ((O.left df.cols).takeOpt p.2 h.1 h.2 T) ((O.right other.cols).takeIx p.1 rfl h.2 T) h.2, h.2⟩
      else list ()
    | .full =>
      let p := JoinKeys.keyPairs nullsEqual kl kr (fun r => r.val) (some nr) df.small other.small T
      let x := JoinFull.index (nr := nr) p T
      if h : x.2.size = x.1.size ∧ x.1.size * 8 < USize.size then
        ⟨x.1.size, O.cols ((O.left df.cols).takeOpt x.1 rfl h.2 T) ((O.right other.cols).takeOpt x.2 h.1 h.2 T) h.2, h.2⟩
      else list ()
  else list ()

/-- Linha `v` de `cs`, ou nulos: a forma que `takeOpt` devolve. -/
theorem rowOr_map {σ σ₁ : Schema} {n : Nat} (cs : Cols σ n) (f : Cols σ n → Cols σ₁ n) (g : Row σ → Row σ₁)
    (h : ∀ i, (f cs).row i = g (cs.row i)) (x : Option (Fin n)) :
    (f cs).rowOr ((x.map (·.val)).getD n) = Row.orNulls g (x.map cs.row) := by
  cases x with
  | none => simp [Cols.rowOr, Row.orNulls]
  | some i => simp [Cols.rowOr, Row.orNulls, h]

/-- **`joinWith` por hash é a definição**, com qualquer número de tarefas. -/
theorem toRows_joinWithT (df : DataFrame σ) (other : DataFrame τ) (on : K) (how : JoinStrategy) (suffix : String) (nullsEqual : Bool)
    (coalesce : Option Bool) (T : Nat) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ]
    (hsize : (df.joinWithList (ρ := ρ) other on how suffix nullsEqual coalesce).length ≤ maxRows) :
    (df.joinWithT (ρ := ρ) other on how suffix nullsEqual coalesce T).toRows =
      df.joinWithList other on how suffix nullsEqual coalesce := by
  have href := (toRows_ofRows _ _ hsize).trans (by
    rw [show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id])
  have hdef : df.joinWithList (ρ := ρ) other on how suffix nullsEqual coalesce =
      (joinStrategyPairs how (fun i r => JoinKeys.relN nullsEqual ((J.left df.cols).row i) ((J.right other.cols).row r))
        (List.finRange df.nrows) (List.finRange other.nrows)).map fun p =>
        O.row ((O.left df.cols).rowOr ((p.1.map (·.val)).getD df.nrows)) ((O.right other.cols).rowOr ((p.2.map (·.val)).getD other.nrows)) := by
    unfold joinWithList
    rw [toRows_eq_map df, toRows_eq_map other, joinStrategyPairs_map, List.map_map]
    simp only [J.left_cols, J.right_cols]
    apply List.map_congr_left
    intro p _
    rw [rowOr_map df.cols O.left O.leftRow (O.left_cols _), rowOr_map other.cols O.right O.rightRow (O.right_cols _)]
    rfl
  unfold joinWithT
  simp only
  split
  · rename_i h32
    cases how with
    | inner =>
      simp only
      split
      · rename_i h
        have R := JoinKeys.keyPairs_spec nullsEqual (J.left df.cols) (J.right other.cols) (fun r => r) none df.small other.small h32.2
          (joinTasks (df.nrows + other.nrows) T)
        simp only [flatMap_miss_none] at R
        have := ofFn_pairs _ _ R h.1 (fun i r => O.row ((O.left df.cols).row i) ((O.right other.cols).row r))
        show List.ofFn (fun j => (O.cols _ _ _).row j) = _
        simp only [O.row_cols, Cols.row_takeIx]
        refine this.trans ?_
        rw [hdef]
        show _ = List.map _ (List.flatMap _ _)
        rw [List.map_flatMap, List.map_flatMap]
        congr 1; funext i
        simp [Cols.rowOr]
      · exact href
    | left =>
      simp only
      split
      · rename_i h
        have R := JoinKeys.keyPairs_spec nullsEqual (J.left df.cols) (J.right other.cols) (fun r => r.val) (some other.nrows) df.small other.small h32.2
          (joinTasks (df.nrows + other.nrows) T)
        have := ofFn_pairs _ _ R h.1 (fun i r => O.row ((O.left df.cols).row i) ((O.right other.cols).rowOr r))
        show List.ofFn (fun j => (O.cols _ _ _).row j) = _
        simp only [O.row_cols, Cols.row_takeIx, Cols.row_takeOpt]
        refine this.trans ?_
        rw [hdef]
        show _ = List.map _ (List.flatMap _ _)
        rw [List.map_flatMap, List.map_flatMap]
        congr 1; funext i
        cases (List.finRange other.nrows).filter fun r => JoinKeys.relN nullsEqual ((J.left df.cols).row i) ((J.right other.cols).row r) <;>
          simp [Cols.rowOr]
      · exact href
    | right =>
      simp only
      split
      · rename_i h
        have R := JoinKeys.keyPairs_spec nullsEqual (J.right other.cols) (J.left df.cols) (fun r => r.val) (some df.nrows) other.small df.small h32.1
          (joinTasks (df.nrows + other.nrows) T)
        have := ofFn_pairs _ _ R h.1 (fun r i => O.row ((O.left df.cols).rowOr i) ((O.right other.cols).row r))
        show List.ofFn (fun j => (O.cols _ _ _).row j) = _
        simp only [O.row_cols, Cols.row_takeIx, Cols.row_takeOpt]
        refine this.trans ?_
        rw [hdef]
        show _ = List.map _ (List.flatMap _ _)
        rw [List.map_flatMap, List.map_flatMap]
        congr 1; funext r
        simp only [JoinKeys.relN_comm nullsEqual ((J.right other.cols).row r)]
        cases (List.finRange df.nrows).filter fun i => JoinKeys.relN nullsEqual ((J.left df.cols).row i) ((J.right other.cols).row r) <;>
          simp [Cols.rowOr]
      · exact href
    | full =>
      simp only
      split
      · rename_i h
        have R := JoinKeys.keyPairs_spec nullsEqual (J.left df.cols) (J.right other.cols) (fun r => r.val) (some other.nrows) df.small other.small h32.2
          (joinTasks (df.nrows + other.nrows) T)
        obtain ⟨z1, z2⟩ := JoinFull.index_pairs
          (fun i r => JoinKeys.relN nullsEqual ((J.left df.cols).row i) ((J.right other.cols).row r)) _ R (joinTasks (df.nrows + other.nrows) T)
        show List.ofFn (fun j => (O.cols _ _ _).row j) = _
        simp only [O.row_cols, Cols.row_takeOpt]
        refine (JoinFull.ofFn_two _ _ h.1 fun a b => O.row ((O.left df.cols).rowOr a) ((O.right other.cols).rowOr b)).trans ?_
        rw [z1, z2, List.zip_map', List.map_map, hdef]
        rfl
      · exact href
  · exact href

/-- O join com as opções do polars: `how` (`.inner`, `.left`, `.right`, `.full`), `suffix`, `nullsEqual` e `coalesce`.
`on` é um nome, uma lista de nomes, ou `leftRight`. Por hash, com até 16 tarefas. -/
def joinWith (df : DataFrame σ) (other : DataFrame τ) (on : K) (how : JoinStrategy := .inner) (suffix : String := "_right")
    (nullsEqual : Bool := false) (coalesce : Option Bool := none) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ]
    (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ :=
  df.joinWithT other on how suffix nullsEqual coalesce 16

/-- **Especificação de `joinWith`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_joinWith (df : DataFrame σ) (other : DataFrame τ) (on : K) (how : JoinStrategy) (suffix : String) (nullsEqual : Bool)
    (coalesce : Option Bool) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ] {hd : ρ.Distinct}
    (hsize : (df.joinWithList (ρ := ρ) other on how suffix nullsEqual coalesce).length ≤ maxRows) :
    (df.joinWith other on how suffix nullsEqual coalesce hd).toRows = df.joinWithList other on how suffix nullsEqual coalesce :=
  toRows_joinWithT df other on how suffix nullsEqual coalesce 16 hsize

end DataFrame
end Tabulean
