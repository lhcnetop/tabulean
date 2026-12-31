# Nível 5: tabela


Um `DataFrame σ` são colunas com o mesmo número de linhas. O esquema `σ`, com nomes e tipos, faz parte do tipo: pedir uma coluna que não existe não compila.

**O que significa**: `df.toRows`, a lista das linhas. Todos os contratos de operação do [nível 7](7-operacoes.md) são igualdades entre listas de linhas.

**Garantido pelo tipo**: nomes e tipos das colunas; todas com `nrows` linhas; o número de linhas cabe na memória (`small`).

**Não garantido pelo tipo**: nomes diferentes. `Schema.Distinct` é exigido só onde faz falta, como ao gravar.

## O que é

```lean
abbrev Schema : Type := List (String × DType)
```

Nomes de coluna todos diferentes.

```lean
def Schema.Distinct (σ : Schema) : Prop := (σ.map Prod.fst).Nodup
```

Linha: tupla heterogênea de valores possivelmente nulos.

```lean
def Row : Schema → Type
  | [] => Unit
  | (_, t) :: σ => Option t.Val × Row σ
```

Colunas de um schema, todas com `n` linhas.

```lean
inductive Cols : Schema → Nat → Type where
  | nil {n : Nat} : Cols [] n
  | cons {n : Nat} {σ : Schema} (name : String) {t : DType} (c : Column t n) (rest : Cols σ n) :
      Cols ((name, t) :: σ) n

structure DataFrame (σ : Schema) where
  nrows : Nat
  cols : Cols σ nrows
  small : nrows * 8 < USize.size
```


## O que significa

```lean
def Cols.row {σ : Schema} {n : Nat} : Cols σ n → Fin n → Row σ
  | [], _, .nil, _ => ()
  | _ :: _, _, .cons _ c rest, i => (c.get i, rest.row i)
```

Linha `i` (denotação).

```lean
def DataFrame.row {σ : Schema} (df : DataFrame σ) (i : Fin df.nrows) : Row σ := df.cols.row i
```

Semântica de um dataframe: a lista de suas linhas.

```lean
def DataFrame.toRows {σ : Schema} (df : DataFrame σ) : List (Row σ) := List.ofFn df.row
```

Coluna por nome; nome checado e tipo inferido em tempo de compilação.

```lean
def DataFrame.col {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [h : HasCol σ nm t] :
  Column t df.nrows :=
  h.col df.cols

theorem DataFrame.length_toRows {σ : Schema} (df : DataFrame σ) : df.toRows.length = df.nrows
  -- axiomas: propext, Classical.choice, Quot.sound

theorem DataFrame.row_get {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t]
  (i : Fin df.nrows) : (df.row i).get nm = (df.col nm).get i
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Criar a partir de linhas

Limite de linhas de um dataframe (`n * 8 < USize.size`).

```lean
def DataFrame.maxRows : Nat := (USize.size - 1) / 8
```

Forma canônica (após ida e volta pelos buffers). Identidade em runtime.

```lean
def Row.canon {σ : Schema} : Row σ → Row σ
  | [], r => r
  | (_, t) :: _, r => (r.1.map t.canon, canon r.2)
```

Dataframe a partir de uma função de linhas.

```lean
def DataFrame.ofRowFn (σ : Schema) (n : Nat) (f : Fin n → Row σ) (h : n * 8 < USize.size) : DataFrame σ

theorem DataFrame.toRows_ofRowFn (σ : Schema) (n : Nat) (f : Fin n → Row σ) (h : n * 8 < USize.size) :
  (DataFrame.ofRowFn σ n f h).toRows = List.map Row.canon (List.ofFn f)
  -- axiomas: propext, Classical.choice, Quot.sound
```

Dataframe a partir de uma lista de linhas. Linhas além de `maxRows` (≥ 2^29) são descartadas;
o teorema `toRows_ofRows` vale sempre que a lista cabe.

```lean
def DataFrame.ofRows (σ : Schema) (rs : List (Row σ)) : DataFrame σ

theorem DataFrame.toRows_ofRows (σ : Schema) (rs : List (Row σ)) (h : rs.length ≤ DataFrame.maxRows) :
  (DataFrame.ofRows σ rs).toRows = List.map Row.canon rs
  -- axiomas: propext, Classical.choice, Quot.sound
```

Troca o schema por um igual por definição — normaliza p.ex. `[] ++ [a] ++ [b]` (vindo de
`withColumn`/`withArray`) para `[a, b]`, que as instâncias de schema sabem percorrer.

```lean
def DataFrame.as {σ : Schema} (τ : Schema) (df : DataFrame σ) (h : σ = τ := by rfl) : DataFrame τ := h ▸ df

def DataFrame.empty (n : Nat) (h : n * 8 < USize.size := by frame_small) : DataFrame [] := { nrows := n, cols := .nil,  }
  -- de fora, provas e versões rápidas: small
```

`(linhas, colunas)`.

```lean
def DataFrame.shape {σ : Schema} (df : DataFrame σ) : Nat × Nat := (df.nrows, σ.length)

def DataFrame.columnNames {σ : Schema} (df : DataFrame σ) : List String := σ.map (·.1)
```

Avalia uma expressão como coluna (como `df.select(e).to_series()`).

```lean
def DataFrame.eval {σ : Schema} {t : DType} (df : DataFrame σ) (e : Expr σ t) : Column t df.nrows := e.evalCol df
```


## Escolher linhas

Reordena/seleciona linhas por índices (o `take` do Arrow).

```lean
def DataFrame.take {σ : Schema} (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows)
  (h : m * 8 < USize.size) : DataFrame σ

theorem DataFrame.row_take {σ : Schema} (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows)
  (h : m * 8 < USize.size) (j : Fin m) : (df.take idx h).row j = df.row (idx j)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem DataFrame.toRows_take {σ : Schema} (df : DataFrame σ) {m : Nat} (idx : Fin m → Fin df.nrows)
  (h : m * 8 < USize.size) : (df.take idx h).toRows = List.ofFn fun j => df.row (idx j)
  -- axiomas: propext, Classical.choice, Quot.sound

def DataFrame.filter {σ : Schema} (df : DataFrame σ) (p : Row σ → Bool) : DataFrame σ
```

**Especificação de `filter`**: filtrar o dataframe é filtrar a lista de linhas.

```lean
theorem DataFrame.toRows_filter {σ : Schema} (df : DataFrame σ) (p : Row σ → Bool) :
  (df.filter p).toRows = List.filter p df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Filtra por uma máscara booleana (nulo conta como falso, como no polars).

```lean
def DataFrame.filterMask {σ : Schema} (df : DataFrame σ) (mask : Column DType.bool df.nrows) :
  DataFrame σ
```

O que `filterMask` significa: mantém as linhas onde a máscara é `some true`.

```lean
theorem DataFrame.filterMask_spec {σ : Schema} (df : DataFrame σ) (mask : Column DType.bool df.nrows) :
  df.filterMask mask = df.filterIdx fun i => mask.get i == some true
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Achar uma coluna pelo nome

Posição tipada de uma coluna num schema.

```lean
inductive Idx : Schema → DType → Type where
  | here {nm : String} {t : DType} {σ : Schema} : Idx ((nm, t) :: σ) t
  | there {p : String × DType} {σ : Schema} {t : DType} : Idx σ t → Idx (p :: σ) t
```

Valor de uma coluna numa linha, por posição.

```lean
def Row.getIdx {σ : Schema} {t : DType} : Row σ → Idx σ t → Option t.Val
  | _ :: _, _, r, .here => r.1
  | _ :: _, _, r, .there i => Row.getIdx r.2 i
```

Coluna por posição.

```lean
def Cols.getIdx {σ : Schema} {n : Nat} {t : DType} : Cols σ n → Idx σ t → Column t n
  | _ :: _, _, _, .cons _ c _, .here => c
  | _ :: _, _, _, .cons _ _ rest, .there i => Cols.getIdx rest i
```

Evidência, em tempo de compilação, de que `σ` tem a coluna `nm` de tipo `t` (inferido).
Como `HasCol`, mas devolve uma *posição* (`Idx`).

```lean
class HasIdx (σ : Schema) (nm : String) (t : outParam DType) where
  idx : Idx σ t
```

Evidência, resolvida em tempo de compilação, de que `σ` tem a coluna `nm` de tipo `t`.
Nome inexistente = erro de compilação; o tipo `t` é inferido.

```lean
class HasCol (σ : Schema) (nm : String) (t : outParam DType) where
  col : {n : Nat} → Cols σ n → Column t n
  rowGet : Row σ → Option t.Val
  rowGet_row : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), rowGet (cs.row i) = (col cs).get i
```


## Igualdade de linhas

Nulo é igual a nulo, `NaN` é igual a `NaN`, e `-0.0` é igual a `0.0`. Agrupamentos e `unique` usam esta igualdade.

Igualdade de linhas campo a campo (`BEq` de cada tipo; nulo = nulo).

```lean
def Row.beq {σ : Schema} : Row σ → Row σ → Bool
  | [], _, _ => true
  | _ :: _, a, b => a.1 == b.1 && beq a.2 b.2
```


## Definições de apoio

```lean
instance hasColHead {nm : String} {t : DType} {σ : Schema} : HasCol ((nm, t) :: σ) nm t where
  col := fun | .cons _ c _ => c
  rowGet r := r.1
  -- de fora, provas e versões rápidas: rowGet_row

instance hasColTail {nm k : String} {t u : DType} {σ : Schema} [h : HasCol σ nm t] : HasCol ((k, u) :: σ) nm t where
  col := fun | .cons _ _ rest => h.col rest
  rowGet r := h.rowGet r.2
  -- de fora, provas e versões rápidas: rowGet_row

def Cols.splitL (σ : Schema) {τ : Schema} {n : Nat} : Cols (σ ++ τ) n → Cols σ n
  | [], _, _, _ => .nil
  | _ :: σ, _, _, .cons nm c rest => .cons nm c (splitL σ rest)

def Cols.splitR (σ : Schema) {τ : Schema} {n : Nat} : Cols (σ ++ τ) n → Cols τ n
  | [], _, _, cs => cs
  | _ :: σ, _, _, .cons _ _ rest => splitR σ rest

def Row.splitL (σ : Schema) {τ : Schema} : Row (σ ++ τ) → Row σ
  | [], _, _ => ()
  | _ :: σ, _, r => (r.1, Row.splitL σ r.2)

def Row.splitR (σ : Schema) {τ : Schema} : Row (σ ++ τ) → Row τ
  | [], _, r => r
  | _ :: σ, _, r => Row.splitR σ r.2
```

Esquemas construídos por `withColumn` (`σ ++ [(nm, t)]`): procura à direita primeiro.

```lean
instance hasColAppR {σ τ : Schema} {nm : String} {t : DType} [h : HasCol τ nm t] : HasCol (σ ++ τ) nm t where
  col cs := h.col (Cols.splitR σ cs)
  rowGet r := h.rowGet (Row.splitR σ r)
  -- de fora, provas e versões rápidas: rowGet_row

instance hasColAppL {σ τ : Schema} {nm : String} {t : DType} [h : HasCol σ nm t] : HasCol (σ ++ τ) nm t where
  col cs := h.col (Cols.splitL σ cs)
  rowGet r := h.rowGet (Row.splitL σ r)
  -- de fora, provas e versões rápidas: rowGet_row
```

Valor de uma coluna (por nome) numa linha.

```lean
def Row.get {σ : Schema} (r : Row σ) (nm : String) {t : DType} [h : HasCol σ nm t] : Option t.Val :=
  h.rowGet r
```

Índices das linhas que satisfazem `p`, em ordem.

```lean
def DataFrame.selIdx (n : Nat) (p : Fin n → Bool) : Array (Fin n) := (Array.finRange n).filter p
```

Filtra linhas por um predicado (semântico) sobre a linha.

```lean
def DataFrame.filterIdx {σ : Schema} (df : DataFrame σ) (p : Fin df.nrows → Bool) : DataFrame σ :=
  df.take (fun j : Fin (selIdx df.nrows p).size => (selIdx df.nrows p)[j])
    (‹prova›)
```

Nome da coluna apontada.

```lean
def Idx.name {σ : Schema} {t : DType} : Idx σ t → String
  | (nm, _) :: _, _, .here => nm
  | _ :: _, _, .there i => i.name
```

Índice numa concatenação, à direita.

```lean
def Idx.appR (σ : Schema) {τ : Schema} {t : DType} : Idx τ t → Idx (σ ++ τ) t
  | [], _, _, i => i
  | _ :: σ, _, _, i => .there (appR σ i)
```

Índice numa concatenação, à esquerda.

```lean
def Idx.appL {σ : Schema} (τ : Schema) {t : DType} : Idx σ t → Idx (σ ++ τ) t
  | _ :: _, _, _, .here => .here
  | _ :: _, τ, _, .there i => .there (appL τ i)

instance HasIdx.head {nm : String} {t : DType} {σ : Schema} : HasIdx ((nm, t) :: σ) nm t := ⟨.here⟩
instance HasIdx.tail {nm k : String} {t u : DType} {σ : Schema} [h : HasIdx σ nm t] :
  HasIdx ((k, u) :: σ) nm t := ⟨.there h.idx⟩
```

Schemas `σ ++ τ` (vindos de `DataFrame.withColumn`): procura à direita primeiro.

```lean
instance HasIdx.appR {σ τ : Schema} {nm : String} {t : DType} [h : HasIdx τ nm t] : HasIdx (σ ++ τ) nm t := ⟨Idx.appR σ h.idx⟩
instance HasIdx.appL {σ τ : Schema} {nm : String} {t : DType} [h : HasIdx σ nm t] : HasIdx (σ ++ τ) nm t := ⟨Idx.appL τ h.idx⟩
```

Primeiro campo.

```lean
def Row.first {nm : String} {t : DType} {σ : Schema} (r : Row ((nm, t) :: σ)) : Option t.Val := r.1
```

Linha toda nula (lado direito de um left join sem par).

```lean
def Row.nulls (σ : Schema) : Row σ
  | [] => ()
  | _ :: σ => (none, nulls σ)

instance Row.instBEq {σ : Schema} : BEq (Row σ) := ⟨beq⟩

class Upsert1 (σ : Schema) (nm : String) (t : DType) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Column t n → Cols ρ n
  row : Row σ → Option t.Val → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (c : Column t n) (i : Fin n), (cols cs c).row i = row (cs.row i) (c.get i)
  /-- Colunas de `ρ` que vêm intactas de `σ`. -/
  back : {u : DType} → Idx ρ u → Option (Idx σ u)
  back_spec : ∀ {u : DType} (ix : Idx ρ u) (jx : Idx σ u), back ix = some jx →
    ∀ (r : Row σ) (v : Option t.Val), (row r v).getIdx ix = r.getIdx jx
  /-- De onde vem cada coluna de `ρ`: de `σ`, ou é a nova. -/
  src : {u : DType} → Idx ρ u → Idx σ u ⊕ Idx [(nm, t)] u
  src_spec : ∀ {u : DType} (ix : Idx ρ u) (r : Row σ) (v : Option t.Val), (row r v).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => Row.getIdx (σ := [(nm, t)]) (v, ()) kx

instance Upsert1.replace {nm : String} {t u : DType} {σ : Schema} : Upsert1 ((nm, u) :: σ) nm t ((nm, t) :: σ) where
  cols := fun | .cons _ _ rest, c => .cons nm c rest
  row r v := (v, r.2)
  back := fun | .here => none | .there ix => some (.there ix)
  src := fun | .here => .inr .here | .there ix => .inl (.there ix)
  -- de fora, provas e versões rápidas: row_cols, back_spec, src_spec

instance Upsert1.skip {nm k : String} {t u : DType} {σ ρ : Schema} [U : Upsert1 σ nm t ρ] :
  Upsert1 ((k, u) :: σ) nm t ((k, u) :: ρ) where
  cols := fun | .cons _ c0 rest, c => .cons k c0 (U.cols rest c)
  row r v := (r.1, U.row r.2 v)
  back := fun | .here => some .here | .there ix => (U.back ix).map .there
  src := fun | .here => .inl .here | .there ix => (U.src ix).map .there id
  -- de fora, provas e versões rápidas: row_cols, back_spec, src_spec

instance Upsert1.nil {nm : String} {t : DType} : Upsert1 [] nm t [(nm, t)] where
  cols := fun | .nil, c => .cons nm c .nil
  row _ v := (v, ())
  back := fun _ => none
  src := .inr
  -- de fora, provas e versões rápidas: row_cols, back_spec, src_spec

instance Upsert1.replace10 {nm✝ k0 k1 k2 k3 k4 k5 k6 k7 k8 : String}
  {t✝ u✝ u0 u1 u2 u3 u4 u5 u6 u7 u8 : DType} {σ✝ : Schema} :
  Upsert1
    ((k0, u0) ::
      (k1, u1) ::
        (k2, u2) :: (k3, u3) :: (k4, u4) :: (k5, u5) :: (k6, u6) :: (k7, u7) :: (k8, u8) :: (nm✝, u✝) :: σ✝)
    nm✝ t✝
    ((k0, u0) ::
      (k1, u1) ::
        (k2, u2) :: (k3, u3) :: (k4, u4) :: (k5, u5) :: (k6, u6) :: (k7, u7) :: (k8, u8) :: (nm✝, t✝) :: σ✝)
  -- criada por `upsert1_passos 16`

class Upsert (σ τ : Schema) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols τ n → Cols ρ n
  row : Row σ → Row τ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (i : Fin n), (cols cs ds).row i = row (cs.row i) (ds.row i)
  back : {u : DType} → Idx ρ u → Option (Idx σ u)
  back_spec : ∀ {u : DType} (ix : Idx ρ u) (jx : Idx σ u), back ix = some jx →
    ∀ (r : Row σ) (s : Row τ), (row r s).getIdx ix = r.getIdx jx
  /-- De onde vem cada coluna de `ρ`: de `σ` ou de `τ`. -/
  src : {u : DType} → Idx ρ u → Idx σ u ⊕ Idx τ u
  src_spec : ∀ {u : DType} (ix : Idx ρ u) (r : Row σ) (s : Row τ), (row r s).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => s.getIdx kx

instance Upsert.nil {σ : Schema} : Upsert σ [] σ where
  cols cs _ := cs
  row r _ := r
  back ix := some ix
  src := .inl
  -- de fora, provas e versões rápidas: row_cols, back_spec, src_spec

instance Upsert.cons {σ σ₁ τ ρ : Schema} {nm : String} {t : DType} [U₁ : Upsert1 σ nm t σ₁]
  [U : Upsert σ₁ τ ρ] : Upsert σ ((nm, t) :: τ) ρ where
  cols cs ds := match ds with | .cons _ c ds => U.cols (U₁.cols cs c) ds
  row r s := U.row (U₁.row r s.1) s.2
  back ix := (U.back ix).bind U₁.back
  src ix := match U.src ix with
    | .inr kx => .inr (.there kx)
    | .inl kx => match U₁.src kx with
      | .inl jx => .inl jx
      | .inr .here => .inr .here
  -- de fora, provas e versões rápidas: row_cols, back_spec, src_spec

class Rename (σ : Schema) (old new : String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance Rename.head {old new : String} {t : DType} {σ : Schema} :
  Rename ((old, t) :: σ) old new ((new, t) :: σ) where
  cols := fun | .cons _ c rest => .cons new c rest
  row r := r
  -- de fora, provas e versões rápidas: row_cols

instance Rename.tail {old new k : String} {u : DType} {σ ρ : Schema} [R : Rename σ old new ρ] :
  Rename ((k, u) :: σ) old new ((k, u) :: ρ) where
  cols := fun | .cons _ c rest => .cons k c (R.cols rest)
  row r := (r.1, R.row r.2)
  -- de fora, provas e versões rápidas: row_cols

class DropCol (σ : Schema) (nm : String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropCol.head {nm : String} {t : DType} {σ : Schema} : DropCol ((nm, t) :: σ) nm σ where
  cols := fun | .cons _ _ rest => rest
  row r := r.2
  -- de fora, provas e versões rápidas: row_cols

instance DropCol.tail {nm k : String} {u : DType} {σ ρ : Schema} [D : DropCol σ nm ρ] :
  DropCol ((k, u) :: σ) nm ((k, u) :: ρ) where
  cols := fun | .cons _ c rest => .cons k c (D.cols rest)
  row r := (r.1, D.row r.2)
  -- de fora, provas e versões rápidas: row_cols
```

Várias colunas: `DropCols σ ["a", "b"] ρ`.

```lean
class DropCols (σ : Schema) (nms : List String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropCols.nil {σ : Schema} : DropCols σ [] σ := ⟨id, id, fun _ _ => rfl⟩
instance DropCols.cons {σ σ₁ ρ : Schema} {nm : String} {nms : List String} [D : DropCol σ nm σ₁]
  [Ds : DropCols σ₁ nms ρ] : DropCols σ (nm :: nms) ρ where
  cols cs := Ds.cols (D.cols cs)
  row r := Ds.row (D.row r)
  -- de fora, provas e versões rápidas: row_cols

class Project (σ : Schema) (ks : List String) (κ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols κ n
  row : Row σ → Row κ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance Project.nil {σ : Schema} : Project σ [] [] := ⟨fun _ => .nil, fun _ => (), fun _ _ => rfl⟩
instance Project.cons {σ κ : Schema} {k : String} {ks : List String} {t : DType} [h : HasIdx σ k t]
  [P : Project σ ks κ] : Project σ (k :: ks) ((k, t) :: κ) where
  cols cs := .cons k (cs.getIdx h.idx) (P.cols cs)
  row r := (r.getIdx h.idx, P.row r)
  -- de fora, provas e versões rápidas: row_cols

class SAppend (σ τ : Schema) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols τ n → Cols ρ n
  row : Row σ → Row τ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (i : Fin n), (cols cs ds).row i = row (cs.row i) (ds.row i)
  /-- `row` comuta com a forma canônica. -/
  row_canon : ∀ (r : Row σ) (s : Row τ), (row r s).canon = row r.canon s.canon
  /-- Parte direita. -/
  right : Row ρ → Row τ
  right_row : ∀ (r : Row σ) (s : Row τ), right (row r s) = s
  /-- De onde vem cada coluna de `ρ`. -/
  src : {t : DType} → Idx ρ t → Idx σ t ⊕ Idx τ t
  src_spec : ∀ {t : DType} (ix : Idx ρ t) (r : Row σ) (s : Row τ), (row r s).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => s.getIdx kx

instance SAppend.nil {τ : Schema} : SAppend [] τ τ where
  cols _ ds := ds
  row _ s := s
  right r := r
  src := .inr
  -- de fora, provas e versões rápidas: row_cols, row_canon, right_row, src_spec
```

De onde vem cada coluna, com uma coluna a mais à esquerda.

```lean
def SAppend.srcCons {p : String × DType} {σ τ ρ : Schema} (f : {t : DType} → Idx ρ t → Idx σ t ⊕ Idx τ t)
  {t : DType} : Idx (p :: ρ) t → Idx (p :: σ) t ⊕ Idx τ t
  | _, .here => .inl .here
  | _, .there ix => (f ix).map .there id

instance SAppend.cons {p : String × DType} {σ τ ρ : Schema} [A : SAppend σ τ ρ] : SAppend (p :: σ) τ (p :: ρ) where
  cols := fun | .cons nm c rest, ds => .cons nm c (A.cols rest ds)
  row r s := (r.1, A.row r.2 s)
  right r := A.right r.2
  src := SAppend.srcCons A.src
  -- de fora, provas e versões rápidas: row_cols, row_canon, right_row, src_spec

class StrEq (a : String) (b : semiOutParam String) where
  eq : a = b

class CharsAppend (a b : List Char) (c : outParam (List Char)) where
  eq : a ++ b = c
```

`nm' = nm ++ "_right"`, com `nm'` calculado em tempo de compilação.

```lean
class RightName (nm : String) (nm' : outParam String) where
  eq : nm' = nm ++ "_right"

class Suffixed (σ τ : Schema) (τ' : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ' n
  row : Row τ → Row τ'
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance Suffixed.nil {σ : Schema} : Suffixed σ [] [] := ⟨id, id, fun _ _ => rfl⟩
instance Suffixed.clash {σ τ τ' : Schema} {nm nm' : String} {t u : DType} [HasIdx σ nm u] [RightName nm nm']
  [S : Suffixed σ τ τ'] : Suffixed σ ((nm, t) :: τ) ((nm', t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm' c (S.cols rest)
  row r := (r.1, S.row r.2)
  -- de fora, provas e versões rápidas: row_cols

instance Suffixed.keep {σ τ τ' : Schema} {nm : String} {t : DType} [S : Suffixed σ τ τ'] :
  Suffixed σ ((nm, t) :: τ) ((nm, t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm c (S.cols rest)
  row r := (r.1, S.row r.2)
  -- de fora, provas e versões rápidas: row_cols
```

