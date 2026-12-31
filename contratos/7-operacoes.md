# Nível 7: operações


Cada operação de tabela tem um teorema da mesma forma: as linhas do resultado (`toRows`), escritas com funções de lista (`map`, `filter`, `take`…) sobre as linhas da entrada.

**O que promete**: o resultado exato, inclusive a ordem das linhas, a menos que o enunciado diga outra coisa. Uma hipótese no enunciado, como `h : … ≤ maxRows`, é um caso em que a promessa não vale.

**Só testado**: `describe` e `nullCounts`, e as funções antigas `head`, `sortBy`, `withColumn` e `withArray`. Veja [sem-contrato.md](sem-contrato.md).

## Escolher linhas

`filter` por expressão (nulo conta como falso). Calcula a máscara por coluna (`Expr.evalColT`) e
depois copia as linhas escolhidas. `threads` é o número de tarefas; não muda o resultado.

```lean
def DataFrame.filterE {σ : Schema} (df : DataFrame σ) (e : Expr σ DType.bool) (threads : Nat := 16) :
  DataFrame σ
```

**Especificação de `filterE`**.

```lean
theorem DataFrame.toRows_filterE {σ : Schema} (df : DataFrame σ) (e : Expr σ DType.bool)
  (threads : Nat := 16) : (df.filterE e threads).toRows = List.filter e.holds df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Fusão de filtros (para o otimizador e para raciocinar).

```lean
theorem DataFrame.toRows_filterE_filterE {σ : Schema} (df : DataFrame σ) (a b : Expr σ DType.bool) :
  ((df.filterE a).filterE b).toRows = (df.filterE (a &&& b)).toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`slice(offset, length)`. Fora da tabela, não há linhas.

```lean
def DataFrame.slice {σ : Schema} (df : DataFrame σ) (offset len : Nat) : DataFrame σ

theorem DataFrame.toRows_slice {σ : Schema} (df : DataFrame σ) (offset len : Nat) :
  (df.slice offset len).toRows = List.take len (List.drop offset df.toRows)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Primeiras `k` linhas (`head`).

```lean
def DataFrame.head' {σ : Schema} (df : DataFrame σ) (k : Nat := 5) : DataFrame σ

theorem DataFrame.toRows_head' {σ : Schema} (df : DataFrame σ) (k : Nat) :
  (df.head' k).toRows = List.take k df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Últimas `k` linhas (`tail`).

```lean
def DataFrame.tail {σ : Schema} (df : DataFrame σ) (k : Nat := 5) : DataFrame σ

theorem DataFrame.toRows_tail {σ : Schema} (df : DataFrame σ) (k : Nat) :
  (df.tail k).toRows = List.drop (df.nrows - k) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`drop_nulls()`: só as linhas sem nenhum nulo (`NaN` não é nulo).

```lean
def DataFrame.dropNulls {σ : Schema} (df : DataFrame σ) : DataFrame σ
```

**Especificação de `dropNulls`**.

```lean
theorem DataFrame.toRows_dropNulls {σ : Schema} (df : DataFrame σ) :
  df.dropNulls.toRows = List.filter Row.noNulls df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`drop_nulls(subset=ks)`: só as linhas sem nulo nas colunas `ks`.

```lean
def DataFrame.dropNullsIn {σ κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] :
  DataFrame σ
```

**Especificação de `dropNullsIn`**.

```lean
theorem DataFrame.toRows_dropNullsIn {σ κ : Schema} (df : DataFrame σ) (ks : List String)
  [P : Project σ ks κ] :
  (df.dropNullsIn ks).toRows = List.filter (fun r => (Project.row ks r).noNulls) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Escolher e criar colunas

Expressões nomeadas; o schema de saída `τ` é calculado no tipo.

```lean
inductive Exprs (σ : Schema) : Schema → Type where
  | nil : Exprs σ []
  | cons (nm : String) {t : DType} {τ : Schema} (e : Expr σ t) (rest : Exprs σ τ) : Exprs σ ((nm, t) :: τ)
```

Denotação: a linha de saída (com a materialização de `evalM`).

```lean
def Exprs.evalRow {σ τ : Schema} : Exprs σ τ → Row σ → Row τ
  | [], .nil, _ => ()
  | _ :: _, .cons _ e rest, r => (e.evalM r, rest.evalRow r)
```

`select`: as colunas de saída são as expressões (vetorizado; colunas passam sem cópia). `threads` é o
número de tarefas; não muda o resultado.

```lean
def DataFrame.select {σ τ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) :
  DataFrame τ

theorem DataFrame.toRows_select {σ τ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16) :
  (df.select es threads).toRows = List.map es.evalRow df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`with_columns`: substitui colunas de mesmo nome e acrescenta as novas ao fim
(todas as expressões são avaliadas sobre o frame *original*, como no polars).

```lean
def DataFrame.withColumns {σ τ ρ : Schema} (df : DataFrame σ) (es : Exprs σ τ) (threads : Nat := 16)
  [U : Upsert σ τ ρ] : DataFrame ρ

theorem DataFrame.toRows_withColumns {σ τ ρ : Schema} (df : DataFrame σ) (es : Exprs σ τ)
  (threads : Nat := 16) [U : Upsert σ τ ρ] :
  (df.withColumns es threads).toRows = List.map (fun r => Upsert.row r (es.evalRow r)) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`select` por nomes (sem cópia).

```lean
def DataFrame.selectCols {σ κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] :
  DataFrame κ

theorem DataFrame.toRows_selectCols {σ κ : Schema} (df : DataFrame σ) (ks : List String)
  [P : Project σ ks κ] : (df.selectCols ks).toRows = List.map (Project.row ks) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound

def DataFrame.drop {σ ρ : Schema} (df : DataFrame σ) (nm : String) [D : DropCol σ nm ρ] : DataFrame ρ

theorem DataFrame.toRows_drop {σ ρ : Schema} (df : DataFrame σ) (nm : String) [D : DropCol σ nm ρ] :
  (df.drop nm).toRows = List.map (DropCol.row nm) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound

def DataFrame.dropMany {σ ρ : Schema} (df : DataFrame σ) (nms : List String) [D : DropCols σ nms ρ] :
  DataFrame ρ

theorem DataFrame.toRows_dropMany {σ ρ : Schema} (df : DataFrame σ) (nms : List String)
  [D : DropCols σ nms ρ] : (df.dropMany nms).toRows = List.map (DropCols.row nms) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound

def DataFrame.rename {σ ρ : Schema} (df : DataFrame σ) (old new : String) [R : Rename σ old new ρ] :
  DataFrame ρ

theorem DataFrame.toRows_rename {σ ρ : Schema} (df : DataFrame σ) (old new : String)
  [R : Rename σ old new ρ] : (df.rename old new).toRows = List.map (Rename.row old new) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`with_row_index(name, offset)`: numera as linhas numa coluna nova, a primeira. É `int64`
(no polars é `UInt32`, tipo que não temos). Nome já existente não compila (polars: `DuplicateError`).

```lean
def DataFrame.withRowIndex {σ : Schema} (df : DataFrame σ) (name : String := "index") (offset : Nat := 0)
  (_distinct : Schema.Distinct ((name, DType.int64) :: σ) := by distinct_columns) :
  DataFrame ((name, DType.int64) :: σ)
```

**Especificação de `withRowIndex`**: a linha de posição `i` ganha `offset + i` na frente.

```lean
theorem DataFrame.toRows_withRowIndex {σ : Schema} (df : DataFrame σ) (name : String) (offset : Nat)
  (h : Schema.Distinct ((name, DType.int64) :: σ)) :
  (df.withRowIndex name offset h).toRows =
    List.map (fun ri => (some (Int64.ofNat ri.snd), ri.fst)) (df.toRows.zipIdx offset)
  -- axiomas: propext, Classical.choice, Quot.sound
```

A coluna `name` com o tipo `u`, se nenhum valor muda; senão um erro que diz quantos mudam e mostra o primeiro. `cast` é a conversão que
arredonda.

```lean
def DataFrame.castExact {σ : Schema} {t : DType} {ρ : Schema} (df : DataFrame σ) (name : String)
  (u : DType) [HasIdx σ name t] [CastT t u] [CastT u t] [Upsert σ [(name, u)] ρ] : Except String (DataFrame ρ)
```

**`castExact` só dá certo se nenhum valor muda, e o resultado é o de `cast`.**

```lean
theorem DataFrame.castExact_ok {σ : Schema} {t : DType} {ρ : Schema} (df : DataFrame σ) (name : String)
  (u : DType) [HasIdx σ name t] [CastT t u] [CastT u t] [Upsert σ [(name, u)] ρ] (df' : DataFrame ρ) :
  df.castExact name u = Except.ok df' ↔
    (∀ (r : Row σ), r ∈ df.toRows → ∀ (x : t.Val), (col name).eval r = some x → CastT.Exact t u x) ∧
      df' = df.withColumns (Exprs.cons name ((col name).cast u) Exprs.nil) 16
  -- axiomas: propext, Classical.choice, Quot.sound
```

As linhas em que `cast u` muda o valor. Nulos não contam.

```lean
def Expr.castLoses {σ : Schema} {t : DType} (e : Expr σ t) (u : DType) [CastT t u] [CastT u t] :
  Expr σ DType.bool

theorem Expr.holds_castLoses {σ : Schema} {t : DType} (e : Expr σ t) (u : DType) [CastT t u] [CastT u t]
  (r : Row σ) : (e.castLoses u).holds r = true ↔ ∃ x, e.eval r = some x ∧ ¬CastT.Exact t u x
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Ordenar

Chave de ordenação: expressão, direção e posição dos nulos (polars: nulos primeiro).

```lean
structure SortKey (σ : Schema) where
  {t : DType}
  e : Expr σ t
  [ord : OrdT t]
  descending : Bool := false
  nullsLast : Bool := false
```

Ordem ascendente por `e`.

```lean
def DataFrame.asc {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (nullsLast : Bool := false) :
  DataFrame.SortKey σ :=
  { e, descending := false, nullsLast }
```

Ordem descendente por `e`.

```lean
def DataFrame.desc {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (nullsLast : Bool := false) :
  DataFrame.SortKey σ :=
  { e, descending := true, nullsLast }
```

`r ≤ s` na ordem das chaves.

```lean
def DataFrame.SortKey.leRows {σ : Schema} (ks : List (DataFrame.SortKey σ)) (r s : Row σ) : Bool := cmpRows ks r s != .gt
```

`sort`: ordenação estável por várias chaves, com um radix sort provado (`Api/SortPerm.lean`). Se as linhas já
estão em ordem, devolve a própria tabela, sem copiar (`Api/SortSkip.lean`). Texto com bytes fora de
UTF-8 é ordenado por uma cópia decodificada. Se `sortPerm` não serve, por exemplo com 2³² linhas ou mais, usa o merge
sort. `threads` é o número de tarefas; o resultado não depende dele (`toRows_sort`).

```lean
def DataFrame.sort {σ : Schema} (df : DataFrame σ) (ks : List (DataFrame.SortKey σ))
  (threads : Nat := 16) : DataFrame σ
```

**Especificação de `sort`**: é o `mergeSort` (estável) das linhas pela ordem das chaves.

```lean
theorem DataFrame.toRows_sort {σ : Schema} (df : DataFrame σ) (ks : List (DataFrame.SortKey σ))
  (threads : Nat := 16) : (df.sort ks threads).toRows = df.toRows.mergeSort (DataFrame.SortKey.leRows ks)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`sort` só muda a ordem das linhas.

```lean
theorem DataFrame.sort_perm {σ : Schema} (df : DataFrame σ) (ks : List (DataFrame.SortKey σ)) :
  (df.sort ks).toRows.Perm df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**O resultado de `sort` está ordenado**: cada linha é `≤` todas as seguintes, com qualquer lista
de chaves, inclusive em floats com `NaN`.

```lean
theorem DataFrame.sort_pairwise {σ : Schema} (df : DataFrame σ) (ks : List (DataFrame.SortKey σ)) :
  List.Pairwise (fun r s => DataFrame.SortKey.leRows ks r s = true) (df.sort ks).toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Chave de `topK` e `bottomK`: com `reverse`, procura do outro lado (`top_k(reverse=...)`).

```lean
structure TopKey (σ : Schema) where
  {t : DType}
  e : Expr σ t
  [ord : OrdT t]
  reverse : Bool := false
```

A chave `e` de `topK` e `bottomK`.

```lean
def DataFrame.key {σ : Schema} {t : DType} [OrdT t] (e : Expr σ t) (reverse : Bool := false) :
  DataFrame.TopKey σ := { e, reverse }
```

`top_k(k, by=ks)`: as `k` linhas com os maiores valores, do maior para o menor. Nulos só entram se faltarem valores.
No empate, vêm primeiro as linhas que estavam antes.

```lean
def DataFrame.topK {σ : Schema} (df : DataFrame σ) (k : Nat) (ks : List (DataFrame.TopKey σ))
  (threads : Nat := 16) : DataFrame σ
```

**Especificação de `topK`**: ordenar tudo e ficar com as `k` primeiras linhas.

```lean
theorem DataFrame.toRows_topK {σ : Schema} (df : DataFrame σ) (k : Nat) (ks : List (DataFrame.TopKey σ))
  (threads : Nat := 16) :
  (df.topK k ks threads).toRows =
    List.take k
      (df.toRows.mergeSort
        (DataFrame.SortKey.leRows (List.map (fun x => DataFrame.TopKey.sortKey true x) ks)))
  -- axiomas: propext, Classical.choice, Quot.sound
```

`bottom_k(k, by=ks)`: as `k` linhas com os menores valores, do menor para o maior.

```lean
def DataFrame.bottomK {σ : Schema} (df : DataFrame σ) (k : Nat) (ks : List (DataFrame.TopKey σ))
  (threads : Nat := 16) : DataFrame σ
```

**Especificação de `bottomK`**.

```lean
theorem DataFrame.toRows_bottomK {σ : Schema} (df : DataFrame σ) (k : Nat) (ks : List (DataFrame.TopKey σ))
  (threads : Nat := 16) :
  (df.bottomK k ks threads).toRows =
    List.take k
      (df.toRows.mergeSort
        (DataFrame.SortKey.leRows (List.map (fun x => DataFrame.TopKey.sortKey false x) ks)))
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Agrupar

Um frame agrupado (`df.group_by(ks)`).

```lean
structure GroupBy (σ κ : Schema) where
  df : DataFrame σ
  key : Row σ → Row κ
  /-- A chave em colunas. -/
  keyCols : Cols κ df.nrows
  ok : ∀ i, keyCols.row i = key (df.row i)
```

Agregações nomeadas; schema de saída no tipo. Construa com `aggs![…]`.

```lean
inductive Aggs (σ : Schema) : Schema → Type where
  | nil : Aggs σ []
  | cons (nm : String) {u : DType} {α : Schema} (a : AggExpr σ u) (rest : Aggs σ α) : Aggs σ ((nm, u) :: α)
```

Denotação: a linha de agregados de um grupo.

```lean
def Aggs.eval {σ α : Schema} : Aggs σ α → List (Row σ × Nat) → Row α
  | [], .nil, _ => ()
  | _ :: _, .cons _ a rest, rows => (a.eval rows, rest.eval rows)
```

`group_by` por nomes de colunas (checados no tipo).

```lean
def DataFrame.groupBy {σ κ : Schema} (df : DataFrame σ) (ks : List String) [P : Project σ ks κ] :
  GroupBy σ κ :=
  ⟨df, P.row, P.cols df.cols, fun i => P.row_cols df.cols i⟩
```

`group_by(...).agg(...)`: grupos na ordem da 1ª ocorrência. `threads` é o número de tarefas
do kernel; o resultado não depende dele (`toRows_agg`).

```lean
def GroupBy.agg {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ]
  (threads : Nat := 16) : DataFrame ρ
```

**Especificação de `agg`**, qualquer que seja o caminho e o número de tarefas.

```lean
theorem GroupBy.toRows_agg {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ]
  (threads : Nat := 16) : (g.agg as threads).toRows = List.map Row.canon (g.aggRows as)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem GroupBy.nrows_agg_le {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
  (g.agg as).nrows ≤ g.df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`len` por grupo soma o número de linhas** (`df.group_by(ks).agg(n=pl.len())["n"].sum() == df.height`).

```lean
theorem GroupBy.agg_len_total {σ κ ρ : Schema} (g : GroupBy σ κ) (nm : String)
  [A : SAppend κ [(nm, DType.int64)] ρ] :
  List.foldr (fun x1 x2 => x1 + x2) 0
      (List.map (fun r => (SAppend.right κ r).first.getD 0) (g.agg (Aggs.cons nm len Aggs.nil)).toRows) =
    Int64.ofNat g.df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`sum` por grupo soma o total** (inteiros, com aritmética `Int64` modular — exata, sem
erro de arredondamento): `df.group_by(ks).agg(s=pl.col(x).sum())["s"].sum() == df[x].sum()`.

```lean
theorem GroupBy.agg_sum_total {σ κ ρ : Schema} (g : GroupBy σ κ) (nm : String) (e : Expr σ DType.int64)
  [A : SAppend κ [(nm, DType.int64)] ρ] :
  List.foldr (fun x1 x2 => x1 + x2) 0
      (List.map (fun r => (SAppend.right κ r).first.getD 0) (g.agg (Aggs.cons nm e.sum Aggs.nil)).toRows) =
    sumVals (List.map e.eval g.df.toRows)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Agregação global (uma linha): `df.select(pl.col(..).sum(), ...)`. `threads` é o número de
tarefas; o resultado não depende dele (`toRows_agg'`).

```lean
def DataFrame.agg {σ α : Schema} (df : DataFrame σ) (as : Aggs σ α) (threads : Nat := 16) : DataFrame α
```

**Especificação de `agg`**, com qualquer número de tarefas.

```lean
theorem DataFrame.toRows_agg' {σ α : Schema} (df : DataFrame σ) (as : Aggs σ α) (threads : Nat := 16) :
  (df.agg as threads).toRows = [(as.eval df.toRows.zipIdx).canon]
  -- axiomas: propext, Classical.choice, Quot.sound
```

`group_by` por expressões.

```lean
def DataFrame.groupByE {σ κ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) : GroupBy σ κ

theorem DataFrame.toRows_groupByE {σ κ α ρ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) (as : Aggs σ α)
  [A : SAppend κ α ρ] : ((df.groupByE ks).agg as).toRows = groupRows ks.evalRow as A df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`unique()`: remove linhas repetidas, mantendo a 1ª ocorrência e a ordem. Por hash, com até 16
tarefas (`uniqueT` escolhe outro número; o resultado é o mesmo).

```lean
def DataFrame.unique {σ : Schema} (df : DataFrame σ) : DataFrame σ

theorem DataFrame.toRows_unique {σ : Schema} (df : DataFrame σ) :
  df.unique.toRows = List.map Row.canon (distinct df.toRows)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`value_counts(col)`: valores distintos (na ordem da 1ª ocorrência) e suas contagens.
Com `sort := true`, ordena por contagem decrescente (estável).

```lean
def DataFrame.valueCounts {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t]
  (sort : Bool := false) : DataFrame [(nm, t), ("count", DType.int64)]
```

**Especificação de `valueCounts`**.

```lean
theorem DataFrame.toRows_valueCounts {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType}
  [HasIdx σ nm t] (sort : Bool := false) : (df.valueCounts nm sort).toRows = df.valueCountsList nm sort
  -- axiomas: propext, Classical.choice, Quot.sound
```

`countRows` como frame, pelo `group_by`, com até `T` tarefas.

```lean
def DataFrame.countFrame {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t]
  (T : Nat) : DataFrame [(nm, t), ("count", DType.int64)]

theorem DataFrame.toRows_countFrame {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType}
  [h : HasIdx σ nm t] (T : Nat) : (df.countFrame nm T).toRows = df.countRows nm
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Juntar tabelas

Chave nula não casa, a não ser quando se pede.

```lean
inductive JoinHow where
  | inner | left
  deriving DecidableEq, Repr
```

`on` é uma chave de join entre `σ` e `τ`: um nome, uma lista de nomes, ou `leftRight`.

```lean
class JoinOn (σ τ : Schema) {K : Type} (on : K) where
  /-- As duas linhas casam? -/
  rel : Row σ → Row τ → Bool
  /-- Pares de linhas, e o inner join. -/
  inner : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl) × Array (Fin nr)
  inner_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (T : Nat), nr < 2 ^ 32 →
    Chain.Rep (inner cl cr hl hr T) ((List.finRange nl).flatMap fun i =>
      ((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)).map fun r => (i, r))
  /-- Como `inner`, e a linha sem par sai com `nr`. -/
  left : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl) × Array Nat
  left_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (T : Nat), nr < 2 ^ 32 →
    Chain.Rep (left cl cr hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)
      if ms.isEmpty then [(i, nr)] else ms.map fun r => (i, r.val))
  /-- O par de cada linha da esquerda (`Compute/ChainOne.lean`), se nenhuma tiver mais de um. -/
  one? : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Option (Buf UInt32 nl) :=
    fun _ _ _ _ _ => none
  one?_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (T : Nat), nr < 2 ^ 32 - 1 → ∀ {b}, one? cl cr hl hr T = some b →
    ∀ i, ((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)) = Chain.rowsOf nr (b.get i) := by
      intros; contradiction
  /-- Linhas da esquerda com par (`true`) ou sem. -/
  idx : {nl nr : Nat} → Cols σ nl → Cols τ nr → Bool → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl)
  idx_eq : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (keep : Bool) (hl hr) (T : Nat), nr < 2 ^ 32 →
    idx cl cr keep hl hr T = DataFrame.selIdx nl fun i =>
      (!((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)).isEmpty) == keep
```

Linhas do join para qualquer `on`: cada linha da esquerda com as da direita que casam (`JoinOn.rel`).

```lean
def DataFrame.joinListOn {σ τ τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) (how : JoinHow := JoinHow.inner) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
  [A : SAppend σ τ' ρ] : List (Row ρ) :=
  df.toRows.flatMap fun l =>
    let ms := other.toRows.filter (J.rel l)
    match how with
    | .inner => ms.map (fun r => A.row l (S.row (D.row r)))
    | .left => if ms.isEmpty then [A.row l (Row.nulls τ')] else ms.map (fun r => A.row l (S.row (D.row r)))
```

`join` (inner/left) por uma chave, `on := "id"`, ou várias, `on := ["a", "b"]`, de mesmo nome e tipo
nos dois lados. Por hash, com até 16 tarefas (`joinT` escolhe outro número; o resultado é o mesmo).

```lean
def DataFrame.join {σ τ τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  (how : JoinHow := JoinHow.inner) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
  [A : SAppend σ τ' ρ] (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ
```

**Especificação de `join`** para qualquer `on` (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_joinOn {σ τ τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) (how : JoinHow) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
  [A : SAppend σ τ' ρ] {hd : ρ.Distinct} (hsize : (df.joinListOn other on how).length ≤ DataFrame.maxRows) :
  (df.join other on how hd).toRows = df.joinListOn other on how
  -- axiomas: propext, Classical.choice, Quot.sound
```

O mesmo para qualquer `on`: se nenhuma linha da esquerda casa com duas da direita, o left join preserva o
número de linhas.

```lean
theorem DataFrame.nrows_joinOn_left {σ τ τ₁ τ' ρ : Schema} {K : Type} (df : DataFrame σ)
  (other : DataFrame τ) (on : K) [J : JoinOn σ τ on] [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ']
  [A : SAppend σ τ' ρ] {hd : ρ.Distinct}
  (huniq : ∀ (l : Row σ), l ∈ df.toRows → (List.filter (JoinOn.rel on l) other.toRows).length ≤ 1) :
  (df.join other on JoinHow.left hd).nrows = df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Left join com chave única à direita preserva o número de linhas** (no frame).

```lean
theorem DataFrame.nrows_join_left {σ τ τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ)
  (on : String) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
  [A : SAppend σ τ' ρ] {hd : ρ.Distinct} (huniq : other.KeyUnique on) :
  (df.join other on JoinHow.left hd).nrows = df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Consequência de um contrato**: se a chave da esquerda não tem nulos (`notNull`) e está toda
na direita (`subset`), e a da direita é única (`unique`), o inner join preserva o número de linhas.

```lean
theorem DataFrame.nrows_join_inner {σ τ τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ)
  (other : DataFrame τ) (on : String) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁]
  [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ] {hd : ρ.Distinct} (hn : (Rule.notNull on).Holds df)
  (hs : (Rule.subset on other on).Holds df) (hu : (Rule.unique on).Holds other) :
  (df.join other on JoinHow.inner hd).nrows = df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`semi` join: linhas da esquerda que têm par à direita. `on` é um nome, uma lista de nomes ou `leftRight`. Com
`(nullsEqual := true)`, nulo casa com nulo (`toRows_semiJoinNulls`).

```lean
def DataFrame.semiJoin {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  (nullsEqual : Bool := false) [J : JoinOnNulls σ τ on nullsEqual] : DataFrame σ
```

**Especificação de `semiJoin`** para qualquer `on`: as linhas com algum par.

```lean
theorem DataFrame.toRows_semiJoinOn {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinOn σ τ on] :
  (df.semiJoin other on false).toRows =
    List.filter (fun l => !(List.filter (JoinOn.rel on l) other.toRows).isEmpty) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Especificação de `semiJoin` com `nullsEqual`**: as linhas com algum par, em que nulo é igual a nulo.

```lean
theorem DataFrame.toRows_semiJoinNulls {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinCols σ τ on] :
  (df.semiJoin other on true).toRows =
    List.filter (fun l => !(List.filter (JoinCols.rel on true l) other.toRows).isEmpty) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`anti` join: linhas da esquerda sem par à direita. `on` e `nullsEqual` como em `semiJoin`.

```lean
def DataFrame.antiJoin {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  (nullsEqual : Bool := false) [J : JoinOnNulls σ τ on nullsEqual] : DataFrame σ
```

**Especificação de `antiJoin`** para qualquer `on`: as linhas sem nenhum par (inclusive as de chave nula).

```lean
theorem DataFrame.toRows_antiJoinOn {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinOn σ τ on] :
  (df.antiJoin other on false).toRows =
    List.filter (fun l => (List.filter (JoinOn.rel on l) other.toRows).isEmpty) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Especificação de `antiJoin` com `nullsEqual`**: as linhas sem nenhum par, em que nulo é igual a nulo.

```lean
theorem DataFrame.toRows_antiJoinNulls {σ τ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinCols σ τ on] :
  (df.antiJoin other on true).toRows =
    List.filter (fun l => (List.filter (JoinCols.rel on true l) other.toRows).isEmpty) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

As linhas do full join: as do left join, e depois as da direita sem par.

```lean
def DataFrame.fullJoinList {σ τ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinOn σ τ on] [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : List (Row ρ) :=
  (df.toRows.flatMap fun l =>
    let ms := other.toRows.filter (J.rel l)
    if ms.isEmpty then [A.row l (S.row (Row.nulls τ))] else ms.map fun r => A.row l (S.row r)) ++
  (other.toRows.filter fun r => !df.toRows.any fun l => J.rel l r).map fun r => A.row (Row.nulls σ) (S.row r)
```

As linhas do produto: cada uma da esquerda com todas as da direita.

```lean
def DataFrame.crossJoinList {σ τ τ' ρ : Schema} (df : DataFrame σ) (other : DataFrame τ)
  [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] : List (Row ρ) :=
  df.toRows.flatMap fun l => other.toRows.map fun r => A.row l (S.row r)
```

O `how` de `joinWith`.

```lean
inductive JoinStrategy where
  | inner | left | right | full
  deriving DecidableEq, Repr
```

As linhas de `joinWith`: os pares (`joinStrategyPairs`) de linhas com chaves iguais (`JoinCols.rel`), cada um virando
uma linha (`JoinShape.row`).

```lean
def DataFrame.joinWithList {σ τ ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  (how : JoinStrategy) (suffix : String) (nullsEqual : Bool) (coalesce : Option Bool) [J : JoinCols σ τ on]
  [O : JoinShape σ τ on how coalesce suffix ρ] : List (Row ρ) :=
  (joinStrategyPairs how (JoinCols.rel on nullsEqual) df.toRows other.toRows).map fun p =>
    O.row (Row.orNulls O.leftRow p.1) (Row.orNulls O.rightRow p.2)
```

Full join (`join(how="full")` no polars, com o padrão de lá para as chaves: as duas colunas ficam, `id` e
`id_right`). `on` é um nome, uma lista de nomes, ou `leftRight`.

```lean
def DataFrame.fullJoin {σ τ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  [J : JoinOn σ τ on] [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
  (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ
```

**Especificação de `fullJoin`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_fullJoin {σ τ τ' ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) [J : JoinOn σ τ on] [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] {hd : ρ.Distinct}
  (hsize : (df.fullJoinList other on).length ≤ DataFrame.maxRows) :
  (df.fullJoin other on hd).toRows = df.fullJoinList other on
  -- axiomas: propext, Classical.choice, Quot.sound
```

Produto dos dois dataframes (`join(how="cross")` no polars): cada linha da esquerda com todas as da direita.

```lean
def DataFrame.crossJoin {σ τ τ' ρ : Schema} (df : DataFrame σ) (other : DataFrame τ)
  [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ
```

**Especificação de `crossJoin`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_crossJoin {σ τ τ' ρ : Schema} (df : DataFrame σ) (other : DataFrame τ)
  [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] {hd : ρ.Distinct}
  (hsize : df.nrows * other.nrows ≤ DataFrame.maxRows) :
  (df.crossJoin other hd).toRows = df.crossJoinList other
  -- axiomas: propext, Classical.choice, Quot.sound
```

O produto tem `n · m` linhas.

```lean
theorem DataFrame.nrows_crossJoin {σ τ τ' ρ : Schema} (df : DataFrame σ) (other : DataFrame τ)
  [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] {hd : ρ.Distinct}
  (hsize : df.nrows * other.nrows ≤ DataFrame.maxRows) :
  (df.crossJoin other hd).nrows = df.nrows * other.nrows
  -- axiomas: propext, Classical.choice, Quot.sound
```

O join com as opções do polars: `how` (`.inner`, `.left`, `.right`, `.full`), `suffix`, `nullsEqual` e `coalesce`.
`on` é um nome, uma lista de nomes, ou `leftRight`. Por hash, com até 16 tarefas.

```lean
def DataFrame.joinWith {σ τ ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ) (on : K)
  (how : JoinStrategy := JoinStrategy.inner) (suffix : String := "_right") (nullsEqual : Bool := false)
  (coalesce : Option Bool := none) [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ]
  (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ
```

**Especificação de `joinWith`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_joinWith {σ τ ρ : Schema} {K : Type} (df : DataFrame σ) (other : DataFrame τ)
  (on : K) (how : JoinStrategy) (suffix : String) (nullsEqual : Bool) (coalesce : Option Bool)
  [J : JoinCols σ τ on] [O : JoinShape σ τ on how coalesce suffix ρ] {hd : ρ.Distinct}
  (hsize : (df.joinWithList other on how suffix nullsEqual coalesce).length ≤ DataFrame.maxRows) :
  (df.joinWith other on how suffix nullsEqual coalesce hd).toRows =
    df.joinWithList other on how suffix nullsEqual coalesce
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Empilhar e virar

`df.vstack(other)`: as linhas de `a` e depois as de `b`.

```lean
def DataFrame.vstack {σ : Schema} (a b : DataFrame σ) : DataFrame σ
```

**Especificação de `vstack`** (vale sempre que o resultado cabe).

```lean
theorem DataFrame.toRows_vstack {σ : Schema} (a b : DataFrame σ)
  (h : a.nrows + b.nrows ≤ DataFrame.maxRows) : (a.vstack b).toRows = a.toRows ++ b.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

`pl.concat(dfs)` (vertical): as linhas de todos os frames, na ordem da lista.

```lean
def DataFrame.concat {σ : Schema} (dfs : List (DataFrame σ)) : DataFrame σ
```

**Especificação de `concat`**: concatenar frames é concatenar as listas de linhas (vale
sempre que o total cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_concat {σ : Schema} (dfs : List (DataFrame σ))
  (h : (List.map DataFrame.nrows dfs).sum ≤ DataFrame.maxRows) :
  (DataFrame.concat dfs).toRows = List.flatMap DataFrame.toRows dfs
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Especificação de `concat`**, sem hipóteses.

```lean
theorem DataFrame.toRows_concat' {σ : Schema} (dfs : List (DataFrame σ)) :
  (DataFrame.concat dfs).toRows = List.take DataFrame.maxRows (List.flatMap DataFrame.toRows dfs)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`unpivot(on, index=, variable_name=, value_name=)`: uma linha para cada linha de `df` e cada coluna de `on`, com as colunas
de `index`, o nome da coluna e o valor.

```lean
def DataFrame.unpivot {σ κ ρ : Schema} {u : DType} (df : DataFrame σ) (on : List String)
  (index : List String := []) (variableName : String := "variable") (valueName : String := "value")
  [P : Project σ index κ] [U : UnpivotOn σ on u]
  [S : SAppend κ [(variableName, DType.utf8), (valueName, u)] ρ]
  (_distinct : ρ.Distinct := by distinct_columns) : DataFrame ρ
```

**Especificação de `unpivot`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits).

```lean
theorem DataFrame.toRows_unpivot {σ κ ρ : Schema} {u : DType} (df : DataFrame σ) (on index : List String)
  (variableName valueName : String) [P : Project σ index κ] [U : UnpivotOn σ on u]
  [S : SAppend κ [(variableName, DType.utf8), (valueName, u)] ρ] {hd : ρ.Distinct}
  (hsize : on.length * df.nrows ≤ DataFrame.maxRows) :
  (df.unpivot on index variableName valueName hd).toRows = df.unpivotList on index variableName valueName
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Janelas

Janelas nomeadas (construa com `sel![…]`).

```lean
inductive Wins (σ : Schema) : Schema → Type where
  | nil : Wins σ []
  | cons (nm : String) {u : DType} {τ : Schema} (w : WinExpr σ u) (rest : Wins σ τ) : Wins σ ((nm, u) :: τ)
```

Denotação: os valores das janelas na linha `r`, de posição `i`.

```lean
def Wins.evalAt {σ τ : Schema} : Wins σ τ → List (Row σ × Nat) → Row σ → Nat → Row τ
  | [], .nil, _, _, _ => ()
  | _ :: _, .cons _ w rest, rows, r, i => (w.evalAt rows r i, rest.evalAt rows r i)
```

`with_columns` com janelas: acrescenta (ou substitui) uma coluna por janela, todas
calculadas sobre o frame original.

```lean
def DataFrame.withWindows {σ τ ρ : Schema} (df : DataFrame σ) (ws : Wins σ τ) [U : Upsert σ τ ρ] :
  DataFrame ρ
```

**Especificação de `withWindows`**: cada linha recebe o valor das janelas na sua posição;
número e ordem das linhas não mudam.

```lean
theorem DataFrame.toRows_withWindows {σ τ ρ : Schema} (df : DataFrame σ) (ws : Wins σ τ) [U : Upsert σ τ ρ] :
  (df.withWindows ws).toRows =
    List.map (fun ri => Upsert.row ri.fst (ws.evalAt df.rowsIdx ri.fst ri.snd)) df.rowsIdx
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Regras sobre os dados

Uma tabela conferida uma vez carrega a prova: `Checked σ P` é um frame com a prova de `P`.

Um dataframe com a evidência de uma propriedade.

```lean
abbrev Checked (σ : Schema) (P : DataFrame σ → Prop) : Type := {df : DataFrame σ // P df}
```

Toda linha satisfaz `q`.

```lean
def AllRows {σ : Schema} (df : DataFrame σ) (q : Row σ → Bool) : Prop := ∀ r ∈ df.toRows, q r = true
```

Checa `AllRows df q` em runtime; sucesso carrega a prova.

```lean
def Checked.allRows? {σ : Schema} (df : DataFrame σ) (q : Row σ → Bool) :
  Option (Checked σ fun x => AllRows x q) :=
  if h : AllRows df q then some ⟨df, h⟩ else none
```

Checa uma expressão booleana em todas as linhas (nulo conta como falso).

```lean
def Checked.expr? {σ : Schema} (df : DataFrame σ) (e : Expr σ DType.bool) :
  Option (Checked σ fun x => AllRows x e.holds) :=
  allRows? df e.holds
```

Checa em runtime que `on` é chave única (para `nrows_join_left`).

```lean
def Checked.keyUnique? {σ : Schema} {t : DType} [LawfulBEq t.Val] (df : DataFrame σ) (on : String)
  [HasIdx σ on t] : Option (Checked σ fun x => x.KeyUnique on) :=
  if h : df.KeyUnique on then some ⟨df, h⟩ else none

def Checked.filterE {σ : Schema} {q : Row σ → Bool} (c : Checked σ fun x => AllRows x q)
  (e : Expr σ DType.bool) : Checked σ fun x => AllRows x q :=
  ⟨c.1.filterE e, c.2.filterE e⟩

def Checked.sort {σ : Schema} {q : Row σ → Bool} (c : Checked σ fun x => AllRows x q)
  (ks : List (DataFrame.SortKey σ)) : Checked σ fun x => AllRows x q :=
  ⟨c.1.sort ks, c.2.sort ks⟩

def Checked.head' {σ : Schema} {q : Row σ → Bool} (c : Checked σ fun x => AllRows x q) (k : Nat) :
  Checked σ fun x => AllRows x q :=
  ⟨c.1.head' k, c.2.head' k⟩
```

**O filtro preserva** qualquer propriedade de todas as linhas.

```lean
theorem AllRows.filterE {σ : Schema} {df : DataFrame σ} {q : Row σ → Bool} (h : AllRows df q)
  (e : Expr σ DType.bool) : AllRows (df.filterE e) q
  -- axiomas: propext, Classical.choice, Quot.sound

theorem AllRows.sort {σ : Schema} {df : DataFrame σ} {q : Row σ → Bool} (h : AllRows df q)
  (ks : List (DataFrame.SortKey σ)) : AllRows (df.sort ks) q
  -- axiomas: propext, Classical.choice, Quot.sound

theorem AllRows.slice {σ : Schema} {df : DataFrame σ} {q : Row σ → Bool} (h : AllRows df q) (o n : Nat) :
  AllRows (df.slice o n) q
  -- axiomas: propext, Classical.choice, Quot.sound

theorem AllRows.tail {σ : Schema} {df : DataFrame σ} {q : Row σ → Bool} (h : AllRows df q) (k : Nat) :
  AllRows (df.tail k) q
  -- axiomas: propext, Classical.choice, Quot.sound
```

**O filtro estabelece o predicado**: depois de `filterE e`, toda linha satisfaz `e`.

```lean
theorem allRows_filterE {σ : Schema} (df : DataFrame σ) (e : Expr σ DType.bool) :
  AllRows (df.filterE e) e.holds
  -- axiomas: propext, Classical.choice, Quot.sound
```

Uma regra sobre um frame, com verificador correto.

```lean
structure Rule (σ : Schema) where
  name : String
  /-- O que a regra garante. -/
  Holds : DataFrame σ → Prop
  /-- Posições (a partir de 0) das linhas que violam a regra, em ordem. -/
  bad : DataFrame σ → List Nat
  bad_iff : ∀ df, bad df = [] ↔ Holds df
```

Toda linha satisfaz `e` (nulo conta como falso), para uma regra qualquer.

```lean
def Rule.expr {σ : Schema} (name : String) (e : Expr σ DType.bool) : Rule σ where
  name
  Holds df := AllRows df e.holds
  bad df := let ev := e.evalFn df; badIdx df.nrows fun i => ev i == some true
  -- de fora, provas e versões rápidas: bad_iff
```

A coluna `nm` não tem nulos.

```lean
def Rule.notNull {σ : Schema} {t : DType} (nm : String) [h : HasIdx σ nm t] : Rule σ where
  name := s!"not_null({nm})"
  Holds df := AllRows df fun r => (r.getIdx h.idx).isSome
  bad df := let c := df.cols.getIdx h.idx; badIdx df.nrows c.validAt
  -- de fora, provas e versões rápidas: bad_iff
```

Os valores não nulos de `nm` estão em `[lo, hi]`.

```lean
def Rule.between {σ : Schema} {t : DType} (nm : String) [h : HasIdx σ nm t] [OrdT t] (lo hi : t.Val) :
  Rule σ where
  name := s!"between({nm}, {lo}, {hi})"
  Holds df := AllRows df fun r => inRange lo hi (r.getIdx h.idx)
  bad df := let c := df.cols.getIdx h.idx; badIdx df.nrows fun i => inRange lo hi (c.get i)
  -- de fora, provas e versões rápidas: bad_iff
```

Os valores não nulos de `nm` não se repetem. As violações são **todas** as linhas com valor
repetido (como `is_duplicated` do polars), não só da segunda em diante.

```lean
def Rule.unique {σ : Schema} {t : DType} (nm : String) [h : HasIdx σ nm t] : Rule σ where
  name := s!"unique({nm})"
  Holds df := df.KeyUnique nm
  bad df :=
    let c := df.cols.getIdx h.idx
    let gs := groupMap (fun i => encO (c.get i)) (List.finRange df.nrows)
    badIdx df.nrows fun i => !c.validAt i || (gs.getD (encO (c.get i)) []).length ≤ 1
  -- de fora, provas e versões rápidas: bad_iff
```

Todo valor não nulo de `nm` aparece na coluna `nm'` de `other` (chave estrangeira).

```lean
def Rule.subset {σ τ : Schema} {t : DType} (nm : String) [h : HasIdx σ nm t] (other : DataFrame τ)
  (nm' : String) [h' : HasIdx τ nm' t] : Rule σ where
  name := s!"subset({nm}, {nm'})"
  Holds df := ∀ r ∈ df.toRows, ∀ x, r.getIdx h.idx = some x → ∃ s ∈ other.toRows, (s.getIdx h'.idx == some x) = true
  bad df :=
    let c := df.cols.getIdx h.idx
    let c' := other.cols.getIdx h'.idx
    let set := Std.HashSet.ofList ((List.finRange other.nrows).map fun j => encO (c'.get j))
    badIdx df.nrows fun i => !c.validAt i || set.contains (encO (c.get i))
  -- de fora, provas e versões rápidas: bad_iff
```

A chave é única em `other`.

```lean
def DataFrame.KeyUnique {τ : Schema} {t : DType} (other : DataFrame τ) (on : String)
  [hr : HasIdx τ on t] : Prop :=
  ∀ k : t.Val, (other.toRows.filter (fun r => r.getIdx hr.idx == some k)).length ≤ 1
```

Um contrato é uma lista de regras.

```lean
abbrev Contract (σ : Schema) : Type := List (Rule σ)
```

Todas as regras valem. É uma conjunção: `h.1` é a primeira regra, `h.2.1` a segunda, …

```lean
def Contract.Holds {σ : Schema} : Contract σ → DataFrame σ → Prop
  | [], _ => True
  | r :: rs, df => r.Holds df ∧ Holds rs df
```

Uma regra violada, com contraexemplos.

```lean
structure Violation (σ : Schema) where
  rule : String
  /-- Quantas linhas violam. -/
  count : Nat
  /-- As primeiras linhas que violam, com a posição (a partir de 0). -/
  examples : List (Nat × Row σ)
```

As regras violadas, com até `k` contraexemplos cada.

```lean
def Contract.violations {σ : Schema} (c : Contract σ) (df : DataFrame σ) (k : Nat := 5) :
  List (Violation σ)
```

**O verificador é correto e completo.**

```lean
theorem Contract.violations_eq_nil {σ : Schema} (c : Contract σ) (df : DataFrame σ) (k : Nat) :
  c.violations df k = [] ↔ c.Holds df
  -- axiomas: propext, Classical.choice, Quot.sound
```

Checa o contrato. Sucesso devolve o mesmo frame com a prova; falha, as violações.

```lean
def Contract.check {σ : Schema} (c : Contract σ) (df : DataFrame σ) (k : Nat := 5) :
  Except (List (Violation σ)) (Checked σ c.Holds)
```

`check` aprova exatamente os frames que cumprem o contrato.

```lean
theorem Contract.check_isOk {σ : Schema} (c : Contract σ) (df : DataFrame σ) (k : Nat) :
  (c.check df k).isOk = true ↔ c.Holds df
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Definições de apoio

Comparação de dois valores (possivelmente nulos) segundo a chave.

```lean
def DataFrame.SortKey.cmpVals {σ : Schema} (k : DataFrame.SortKey σ) (x y : Option k.t.Val) : Ordering :=
  let _ := k.ord
  match x, y with
  | none, none => .eq
  | none, some _ => if k.nullsLast then .gt else .lt
  | some _, none => if k.nullsLast then .lt else .gt
  | some a, some b =>
    let c := if OrdT.lt a b then Ordering.lt else if OrdT.lt b a then .gt else .eq
    if k.descending then c.swap else c
```

Comparação lexicográfica de linhas.

```lean
def DataFrame.SortKey.cmpRows {σ : Schema} (ks : List (DataFrame.SortKey σ)) (r s : Row σ) : Ordering :=
  ks.foldr (fun k acc => (k.cmpVals (k.e.eval r) (k.e.eval s)).then acc) .eq
```

A linha não tem nulos.

```lean
def Row.noNulls {σ : Schema} : Row σ → Bool
  | [], _ => true
  | _ :: _, r => r.1.isSome && Row.noNulls r.2
```

A chave de `sort`: `topK` é decrescente, `bottomK` é crescente, e os nulos ficam no fim nos dois.

```lean
def DataFrame.TopKey.sortKey {σ : Schema} (top : Bool) (k : DataFrame.TopKey σ) : DataFrame.SortKey σ :=
  let _ := k.ord
  { e := k.e, descending := top != k.reverse, nullsLast := true }
```

Número da partição de cada linha, de `0` a `ng - 1`.

```lean
structure Parts (n : Nat) where
  ng : Nat
  small : ng * 8 < USize.size
  gid : Buf UInt32 n
  lt : ∀ i, (gid.get i).toNat < ng
```

Linhas do frame numeradas pela posição (a soma de `float64` em blocos usa a posição).

```lean
def GroupBy.rowsIdx {σ κ : Schema} (g : GroupBy σ κ) : List (Row σ × Nat) := g.df.toRows.zipIdx
```

Linhas de saída (semântica): chave do grupo seguida dos agregados.

```lean
def GroupBy.aggRows {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
  List (Row ρ) :=
  (groupList (g.key ·.1) g.rowsIdx).map fun kr => A.row kr.1 (as.eval kr.2)
```

Valores distintos da coluna, na ordem da 1ª ocorrência, e quantas linhas cada um tem.

```lean
def DataFrame.countRows {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [h : HasIdx σ nm t] :
  List (Row [(nm, t), ("count", DType.int64)]) :=
  (groupList id (df.toRows.map (·.getIdx h.idx))).map fun g => (g.1, some (Int64.ofNat g.2.length), ())
```

Linhas de `value_counts` (semântica).

```lean
def DataFrame.valueCountsList {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t]
  (sort : Bool := false) : List (Row [(nm, t), ("count", DType.int64)]) :=
  if sort then (df.countRows nm).mergeSort (fun a b => (b.2.1.getD 0) ≤ (a.2.1.getD 0)) else df.countRows nm
```

As linhas `r` e `l` casam: chaves iguais e nenhuma nula.

```lean
def JoinKeys.rel {κ : Schema} (l r : Row κ) : Bool := l.noNulls && (r == l)
```

Chaves com nomes diferentes nos dois lados, o `left_on`/`right_on` do polars:
`df.join other (leftRight (leftOn := "a") (rightOn := "k"))`. Os dois são nomes, ou duas listas de mesmo tamanho.

```lean
structure LeftRight (K₁ K₂ : Type) where
  leftRight ::
  leftOn : K₁
  rightOn : K₂
```

Uma chave casa se os dois valores são iguais e não nulos.

```lean
def relOne {σ τ : Schema} {t : DType} (ixl : Idx σ t) (ixr : Idx τ t) (l : Row σ) (r : Row τ) : Bool :=
  match l.getIdx ixl with
  | none => false
  | some k => r.getIdx ixr == some k
```

A execução com uma chave: a coluna `a` da esquerda e a `b` da direita.

```lean
def JoinOn.ofOne {σ τ : Schema} {K : Type} (on : K) {a b : String} {t : DType} (hl : HasIdx σ a t)
  (hr : HasIdx τ b t) : JoinOn σ τ on where
  rel := relOne hl.idx hr.idx
  -- de fora, provas e versões rápidas: inner, inner_spec, left, left_spec, one?, one?_spec, idx, idx_eq

instance JoinOn.one {σ τ : Schema} {on : String} {t : DType} [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
  JoinOn σ τ on :=
  .ofOne on hl hr

instance JoinOn.oneLR {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] :
  JoinOn σ τ { leftOn := a, rightOn := b } := .ofOne _ hl hr
```

A execução com várias chaves: as colunas `as` da esquerda e `bs` da direita.

```lean
def JoinOn.ofMany {σ τ κ : Schema} {K : Type} (on : K) {as bs : List String} {k : String} {t : DType}
  (L : Project σ as ((k, t) :: κ)) (R : Project τ bs ((k, t) :: κ)) : JoinOn σ τ on where
  rel l r := JoinKeys.rel (L.row l) (R.row r)
  -- de fora, provas e versões rápidas: inner, inner_spec, left, left_spec, one?, one?_spec, idx, idx_eq

instance JoinOn.many {σ τ κ : Schema} {k : String} {ks : List String} {t : DType}
  [L : Project σ (k :: ks) ((k, t) :: κ)] [R : Project τ (k :: ks) ((k, t) :: κ)] : JoinOn σ τ (k :: ks) := .ofMany _ L R
```

`κ` e `κ'` têm os mesmos tipos, na mesma ordem; os nomes podem mudar.

```lean
class SameTypes (κ κ' : Schema) where
  cols : {n : Nat} → Cols κ n → Cols κ' n
  row : Row κ → Row κ'
  row_cols : ∀ {n : Nat} (cs : Cols κ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance SameTypes.nil : SameTypes [] [] := ⟨id, id, fun _ _ => rfl⟩
instance SameTypes.cons {a b : String} {t : DType} {κ κ' : Schema} [S : SameTypes κ κ'] :
  SameTypes ((a, t) :: κ) ((b, t) :: κ') where
  cols := fun | .cons _ c rest => .cons b c (S.cols rest)
  row r := (r.1, S.row r.2)
  -- de fora, provas e versões rápidas: row_cols

instance JoinOn.manyLR {σ τ κ κ' : Schema} {a : String} {as bs : List String} {t : DType}
  [L : Project σ (a :: as) ((a, t) :: κ)] [R : Project τ bs κ'] [S : SameTypes κ' ((a, t) :: κ)] :
  JoinOn σ τ { leftOn := a :: as, rightOn := bs } :=
  .ofMany (bs := bs) _ L ⟨fun cs => S.cols (R.cols cs), fun r => S.row (R.row r), fun cs i => ‹prova›⟩
```

As colunas de `τ` sem as chaves `on`.

```lean
class DropOn (τ : Schema) {K : Type} (on : K) (τ₁ : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ₁ n
  row : Row τ → Row τ₁
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropOn.one {τ τ₁ : Schema} {on : String} [D : DropCol τ on τ₁] : DropOn τ on τ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropOn.many {τ τ₁ : Schema} {on : List String} [D : DropCols τ on τ₁] : DropOn τ on τ₁ := ⟨D.cols, D.row, D.row_cols⟩
```

Saem as chaves da direita; as da esquerda ficam, com o nome delas.

```lean
instance DropOn.leftRight {τ τ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [D : DropOn τ b τ₁] :
  DropOn τ { leftOn := a, rightOn := b } τ₁ :=
  ⟨D.cols, D.row, D.row_cols⟩
```

Com `BEq` legítimo (inteiros, bool; não `Float`), `KeyUnique` é decidível: basta olhar as
chaves que ocorrem. É o *checker* do nível 2 para joins.

```lean
instance DataFrame.instDecidableKeyUniqueOfLawfulBEqVal {τ : Schema} {t : DType} [LawfulBEq t.Val]
  (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] : Decidable (other.KeyUnique on) :=
  let L := other.toRows.filterMap (·.getIdx hr.idx)
  decidable_of_iff (∀ k ∈ L, L.count k ≤ 1) (‹prova›)
```

A chave `on` com a regra de nulos: com `false`, a de `JoinOn`; a de `true` está em `Api/JoinSemi.lean`.

```lean
class JoinOnNulls (σ τ : Schema) {K : Type} (on : K) (nullsEqual : Bool) where
  toOn : JoinOn σ τ on

instance instJoinOnNullsFalseOfJoinOn {σ τ : Schema} {K : Type} {on : K} [J : JoinOn σ τ on] :
  JoinOnNulls σ τ on false := ⟨J⟩
```

As linhas casam? Com `nullsEqual`, nulo é igual a nulo; sem, uma chave com nulo não casa.

```lean
def JoinKeys.relN {κ : Schema} (nullsEqual : Bool) (l r : Row κ) : Bool := if nullsEqual then l == r else l.noNulls && l == r
```

As colunas-chave `on` dos dois lados, com os mesmos tipos.

```lean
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
```

A linha `l` da esquerda casa com a `r` da direita?

```lean
def JoinCols.rel {σ τ : Schema} {K : Type} (on : K) [J : JoinCols σ τ on] (nullsEqual : Bool) (l : Row σ)
  (r : Row τ) : Bool :=
  JoinKeys.relN nullsEqual (J.leftRow l) (J.rightRow r)

def JoinCols.ofOne {σ τ : Schema} {K : Type} (on : K) {a b : String} {t : DType} (hl : HasIdx σ a t)
  (hr : HasIdx τ b t) : JoinCols σ τ on where
  k := a
  t := t
  κ := []
  left cs := .cons a (cs.getIdx hl.idx) .nil
  leftRow r := (r.getIdx hl.idx, ())
  right cs := .cons a (cs.getIdx hr.idx) .nil
  rightRow r := (r.getIdx hr.idx, ())
  -- de fora, provas e versões rápidas: left_cols, right_cols

instance JoinCols.one {σ τ : Schema} {on : String} {t : DType} [hl : HasIdx σ on t] [hr : HasIdx τ on t] :
  JoinCols σ τ on :=
  .ofOne on hl hr

instance JoinCols.oneLR {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] :
  JoinCols σ τ { leftOn := a, rightOn := b } := .ofOne _ hl hr

instance JoinCols.many {σ τ κ : Schema} {k : String} {ks : List String} {t : DType}
  [L : Project σ (k :: ks) ((k, t) :: κ)] [R : Project τ (k :: ks) ((k, t) :: κ)] : JoinCols σ τ (k :: ks) :=
  ⟨k, t, κ, L.cols, L.row, L.row_cols, R.cols, R.row, R.row_cols⟩

instance JoinCols.manyLR {σ τ κ κ' : Schema} {a : String} {as bs : List String} {t : DType}
  [L : Project σ (a :: as) ((a, t) :: κ)] [R : Project τ bs κ'] [S : SameTypes κ' ((a, t) :: κ)] :
  JoinCols σ τ { leftOn := a :: as, rightOn := bs } :=
  ⟨a, t, κ, L.cols, L.row, L.row_cols, fun cs => S.cols (R.cols cs), fun r => S.row (R.row r),
    fun cs i => ‹prova›⟩
```

As colunas de `σ` sem as chaves da esquerda.

```lean
class DropLeft (σ : Schema) {K : Type} (on : K) (σ₁ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols σ₁ n
  row : Row σ → Row σ₁
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropLeft.one {σ σ₁ : Schema} {on : String} [D : DropCol σ on σ₁] : DropLeft σ on σ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropLeft.many {σ σ₁ : Schema} {on : List String} [D : DropCols σ on σ₁] : DropLeft σ on σ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropLeft.leftRight {σ σ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [D : DropLeft σ a σ₁] :
  DropLeft σ { leftOn := a, rightOn := b } σ₁ :=
  ⟨D.cols, D.row, D.row_cols⟩
```

`nm' = nm ++ suffix`, calculado em tempo de compilação.

```lean
class SuffixName (nm suffix : String) (nm' : outParam String) where
  eq : nm' = nm ++ suffix
```

As colunas de `τ`, com `suffix` no fim dos nomes que existem em `σ`.

```lean
class SuffixedBy (σ τ : Schema) (suffix : String) (τ' : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ' n
  row : Row τ → Row τ'
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance SuffixedBy.nil {σ : Schema} {suffix : String} : SuffixedBy σ [] suffix [] := ⟨id, id, fun _ _ => rfl⟩
instance SuffixedBy.clash {σ τ τ' : Schema} {nm nm' suffix : String} {t u : DType} [HasIdx σ nm u]
  [SuffixName nm suffix nm'] [S : SuffixedBy σ τ suffix τ'] :
  SuffixedBy σ ((nm, t) :: τ) suffix ((nm', t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm' c (S.cols rest)
  row r := (r.1, S.row r.2)
  -- de fora, provas e versões rápidas: row_cols

instance SuffixedBy.keep {σ τ τ' : Schema} {nm suffix : String} {t : DType} [S : SuffixedBy σ τ suffix τ'] :
  SuffixedBy σ ((nm, t) :: τ) suffix ((nm, t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm c (S.cols rest)
  row r := (r.1, S.row r.2)
  -- de fora, provas e versões rápidas: row_cols
```

`a` onde tem valor, e `b` no resto.

```lean
def Column.orElse {t : DType} {n : Nat} (a b : Column t n) (h : n * 8 < USize.size) : Column t n :=
  match a.valid with
  | none => a
  | some v => pickCol h v a b

def Row.setIdx {σ : Schema} {t : DType} : Row σ → Idx σ t → Option t.Val → Row σ
  | _ :: _, _, r, .here, x => (x, r.2)
  | _ :: _, _, r, .there i, x => (r.1, Row.setIdx r.2 i x)

def Cols.setIdx {σ : Schema} {n : Nat} {t : DType} : Cols σ n → Idx σ t → Column t n → Cols σ n
  | _ :: _, _, _, .cons nm _ rest, .here, x => .cons nm x rest
  | _ :: _, _, _, .cons nm c rest, .there i, x => .cons nm c (Cols.setIdx rest i x)
```

As colunas da esquerda, em que cada chave nula passa a ser a da direita.

```lean
class CoalesceOn (σ τ : Schema) {K₁ K₂ : Type} (a : K₁) (b : K₂) where
  cols : {n : Nat} → Cols σ n → Cols τ n → n * 8 < USize.size → Cols σ n
  row : Row σ → Row τ → Row σ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (h) (i : Fin n), (cols cs ds h).row i = row (cs.row i) (ds.row i)

instance CoalesceOn.one {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] :
  CoalesceOn σ τ a b where
  cols cs ds h := cs.setIdx hl.idx ((cs.getIdx hl.idx).orElse (ds.getIdx hr.idx) h)
  row l r := l.setIdx hl.idx (l.getIdx hl.idx <|> r.getIdx hr.idx)
  -- de fora, provas e versões rápidas: row_cols

instance CoalesceOn.nil {σ τ : Schema} : CoalesceOn σ τ [] [] := ⟨fun cs _ _ => cs, fun l _ => l, fun _ _ _ _ => rfl⟩
instance CoalesceOn.cons {σ τ : Schema} {a b : String} {as bs : List String} [C : CoalesceOn σ τ a b]
  [Cs : CoalesceOn σ τ as bs] : CoalesceOn σ τ (a :: as) (b :: bs) where
  cols cs ds h := Cs.cols (C.cols cs ds h) ds h
  row l r := Cs.row (C.row l r) r
  -- de fora, provas e versões rápidas: row_cols
```

`CoalesceOn` a partir de `on`.

```lean
class CoalesceKeys (σ τ : Schema) {K : Type} (on : K) where
  cols : {n : Nat} → Cols σ n → Cols τ n → n * 8 < USize.size → Cols σ n
  row : Row σ → Row τ → Row σ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (h) (i : Fin n), (cols cs ds h).row i = row (cs.row i) (ds.row i)

instance CoalesceKeys.one {σ τ : Schema} {on : String} [C : CoalesceOn σ τ on on] : CoalesceKeys σ τ on := ⟨C.cols, C.row, C.row_cols⟩
instance CoalesceKeys.many {σ τ : Schema} {on : List String} [C : CoalesceOn σ τ on on] : CoalesceKeys σ τ on := ⟨C.cols, C.row, C.row_cols⟩
instance CoalesceKeys.leftRight {σ τ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [C : CoalesceOn σ τ a b] :
  CoalesceKeys σ τ { leftOn := a, rightOn := b } :=
  ⟨C.cols, C.row, C.row_cols⟩
```

As colunas do resultado de `joinWith`: o que fica de cada lado (`left`, `right`) e como se juntam (`cols`).

```lean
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
```

As duas colunas de cada chave.

```lean
def JoinShape.both {σ τ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} (how : JoinStrategy)
  (co : Option Bool) [S : SuffixedBy σ τ suffix τ'] [A : SAppend σ τ' ρ] : JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ', id, id, fun _ _ => rfl, S.cols, S.row, S.row_cols, fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩
```

Só as chaves da esquerda.

```lean
def JoinShape.keepLeft {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} (how : JoinStrategy)
  (co : Option Bool) [D : DropOn τ on τ₁] [S : SuffixedBy σ τ₁ suffix τ'] [A : SAppend σ τ' ρ] :
  JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ', id, id, fun _ _ => rfl, fun cs => S.cols (D.cols cs), fun r => S.row (D.row r), fun cs i => ‹prova›,
    fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩
```

Só as chaves da direita.

```lean
def JoinShape.keepRight {σ τ σ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} (how : JoinStrategy)
  (co : Option Bool) [D : DropLeft σ on σ₁] [S : SuffixedBy σ₁ τ suffix τ'] [A : SAppend σ₁ τ' ρ] :
  JoinShape σ τ on how co suffix ρ :=
  ⟨σ₁, τ', D.cols, D.row, D.row_cols, S.cols, S.row, S.row_cols, fun cs ds _ => A.cols cs ds, A.row, fun cs ds _ => A.row_cols cs ds⟩
```

Uma coluna por chave, com o valor de um lado ou do outro.

```lean
def JoinShape.merged {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} (how : JoinStrategy)
  (co : Option Bool) [C : CoalesceKeys σ τ on] [D : DropOn τ on τ₁] [S : SuffixedBy σ τ₁ suffix τ']
  [A : SAppend σ τ' ρ] : JoinShape σ τ on how co suffix ρ :=
  ⟨σ, τ, id, id, fun _ _ => rfl, id, id, fun _ _ => rfl,
    fun cs ds h => A.cols (C.cols cs ds h) (S.cols (D.cols ds)), fun l r => A.row (C.row l r) (S.row (D.row r)),
    fun cs ds h i => ‹prova›⟩

instance JoinShape.both' {σ τ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} {how : JoinStrategy}
  [SuffixedBy σ τ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on how (some false) suffix ρ := both ..

instance JoinShape.full {σ τ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [SuffixedBy σ τ suffix τ']
  [SAppend σ τ' ρ] : JoinShape σ τ on JoinStrategy.full none suffix ρ := both ..

instance JoinShape.inner {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropOn τ on τ₁]
  [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on JoinStrategy.inner none suffix ρ := keepLeft ..

instance JoinShape.inner' {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropOn τ on τ₁]
  [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on JoinStrategy.inner (some true) suffix ρ := keepLeft ..

instance JoinShape.left_ {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropOn τ on τ₁]
  [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on JoinStrategy.left none suffix ρ := keepLeft ..

instance JoinShape.left' {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropOn τ on τ₁]
  [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] : JoinShape σ τ on JoinStrategy.left (some true) suffix ρ := keepLeft ..

instance JoinShape.right_ {σ τ σ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropLeft σ on σ₁]
  [SuffixedBy σ₁ τ suffix τ'] [SAppend σ₁ τ' ρ] : JoinShape σ τ on JoinStrategy.right none suffix ρ := keepRight ..

instance JoinShape.right' {σ τ σ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [DropLeft σ on σ₁]
  [SuffixedBy σ₁ τ suffix τ'] [SAppend σ₁ τ' ρ] : JoinShape σ τ on JoinStrategy.right (some true) suffix ρ := keepRight ..

instance JoinShape.full' {σ τ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} [CoalesceKeys σ τ on]
  [DropOn τ on τ₁] [SuffixedBy σ τ₁ suffix τ'] [SAppend σ τ' ρ] :
  JoinShape σ τ on JoinStrategy.full (some true) suffix ρ := merged ..
```

Os pares de linhas do join. `none` é o lado que falta.

```lean
def joinStrategyPairs {A B : Type} (how : JoinStrategy) (rel : A → B → Bool) (ls : List A)
  (rs : List B) : List (Option A × Option B) :=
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
```

`f` da linha, ou a linha de nulos.

```lean
def Row.orNulls {σ σ₁ : Schema} (f : Row σ → Row σ₁) : Option (Row σ) → Row σ₁
  | some r => f r
  | none => Row.nulls σ₁
```

As chaves `on` com a regra de nulos de `joinWith`.

```lean
def JoinOn.ofCols {σ τ : Schema} {K : Type} (on : K) (nullsEqual : Bool) [J : JoinCols σ τ on] :
  JoinOn σ τ on where
  rel := JoinCols.rel on nullsEqual
  -- de fora, provas e versões rápidas: inner, inner_spec, left, left_spec, idx, idx_eq

instance instJoinOnNullsTrueOfJoinCols {σ τ : Schema} {K : Type} {on : K} [JoinCols σ τ on] :
  JoinOnNulls σ τ on true := ⟨JoinOn.ofCols on true⟩
```

As linhas de `group_by(key).agg(as)`: uma por grupo, na ordem da 1ª ocorrência. Cada linha leva a posição dela,
de que a soma de `float64` em blocos depende.

```lean
def groupRows {σ κ α ρ : Schema} (key : Row σ → Row κ) (as : Aggs σ α) (A : SAppend κ α ρ)
  (rows : List (Row σ)) : List (Row ρ) :=
  (groupList (key ·.1) rows.zipIdx).map fun g => A.row g.1 (as.eval g.2)

instance instDecidableAllRows {σ : Schema} (df : DataFrame σ) (q : Row σ → Bool) : Decidable (AllRows df q) :=
  decidable_of_iff (df.toRows.all q = true) (‹prova›)
```

As colunas `on` de `σ`, todas do tipo `u`, com o nome de cada uma.

```lean
class UnpivotOn (σ : Schema) (on : List String) (u : outParam DType) where
  cols : {n : Nat} → Cols σ n → List (String × Column u n)
  row : Row σ → List (String × Option u.Val)
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).map (fun c => (c.1, c.2.get i)) = row (cs.row i)
  names : ∀ {n : Nat} (cs : Cols σ n), (cols cs).map (·.1) = on
  names_row : ∀ r, (row r).map (·.1) = on

instance UnpivotOn.one {σ : Schema} {k : String} {u : DType} [H : HasIdx σ k u] : UnpivotOn σ [k] u where
  cols cs := [(k, cs.getIdx H.idx)]
  row r := [(k, r.getIdx H.idx)]
  -- de fora, provas e versões rápidas: row_cols, names, names_row

instance UnpivotOn.cons {σ : Schema} {k k' : String} {ks : List String} {u : DType} [H : HasIdx σ k u]
  [U : UnpivotOn σ (k' :: ks) u] : UnpivotOn σ (k :: k' :: ks) u where
  cols cs := (k, cs.getIdx H.idx) :: U.cols cs
  row r := (k, r.getIdx H.idx) :: U.row r
  -- de fora, provas e versões rápidas: row_cols, names, names_row
```

As linhas de `unpivot`: para cada nome de `on`, todas as linhas, com as colunas de `index`, o nome e o valor da coluna `j` de `on`.

```lean
def DataFrame.unpivotList {σ κ ρ : Schema} {u : DType} (df : DataFrame σ) (on index : List String)
  (variableName valueName : String) [P : Project σ index κ] [U : UnpivotOn σ on u]
  [S : SAppend κ [(variableName, DType.utf8), (valueName, u)] ρ] : List (Row ρ) :=
  on.zipIdx.flatMap fun (nm, j) => df.toRows.map fun r => S.row (P.row r) (some nm, ((U.row r)[j]?.map (·.2)).join, ())
```

A ida e a volta dão o mesmo valor, na igualdade da API.

```lean
def CastT.Exact (t u : DType) [CastT t u] [CastT u t] (x : t.Val) : Prop :=
  ((CastT.cast x : Option u.Val).bind CastT.cast).any (· == x) = true
```

Desloca `n` posições (negativo: para trás), completando com `none`.

```lean
def shiftList {α : Type} (n : Int) (xs : List (Option α)) : List (Option α) :=
  if 0 ≤ n then (List.replicate n.toNat none ++ xs).take xs.length
  else xs.drop (-n).toNat ++ List.replicate (min (-n).toNat xs.length) none
```

Soma acumulada a partir de `acc`; nulo fica nulo e não interrompe a soma.

```lean
def cumGo {α : Type} (add : α → α → α) : α → List (Option α) → Array (Option α) → Array (Option α)
  | _, [], out => out
  | acc, none :: xs, out => cumGo add acc xs (out.push none)
  | acc, some x :: xs, out => let a := add acc x; cumGo add a xs (out.push (some a))
```

A soma acumulada sobre listas, como em `Expr.cumSum`.

```lean
abbrev WinKern.cumF (t : DType) [NumT t] (vs : List (Option t.Val × Nat)) : List (Option t.Val) :=
  (cumGo NumT.add NumT.zero (vs.map (·.1)) #[]).toList
```

Tipos cuja soma acumulada tem kernel. Todo tipo numérico tem a instância; a de prioridade baixa diz
que não há kernel, e a soma segue pelas listas.

```lean
class CumT (t : DType) [NumT t] where
  kern : Option (WinKern (WinKern.cumF t))

instance instCumT {t : DType} [NumT t] : CumT t := ⟨none⟩
instance instCumTFloat64 : CumT DType.float64 := ⟨some WinKern.cumF64K⟩
instance instCumTInt64 : CumT DType.int64 := ⟨some WinKern.cumI64K⟩
instance instCumTInt32 : CumT DType.int32 := ⟨some WinKern.cumI32K⟩
instance instCumTUint32 : CumT DType.uint32 := ⟨some WinKern.cumU32K⟩
instance instCumTUint64 : CumT DType.uint64 := ⟨some WinKern.cumU64K⟩
```

Posições em que `q` falha.

```lean
def badIdx (n : Nat) (q : Fin n → Bool) : List Nat := ((List.finRange n).filter (fun i => !q i)).map Fin.val
```

O valor, se não for nulo, está em `[lo, hi]`.

```lean
def Rule.inRange {t : DType} [OrdT t] (lo hi : t.Val) : Option t.Val → Bool
  | none => true
  | some x => OrdT.le lo x && OrdT.le x hi
```

Chave de hash de um valor possivelmente nulo.

```lean
def Rule.encO {t : DType} (o : Option t.Val) : Option (UInt64 ⊕ String) := o.map t.enc
```

