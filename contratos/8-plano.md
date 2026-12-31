# Nível 8: plano lazy


Um plano é uma árvore de operações que ainda não rodou. `denote` diz as linhas que ele deve dar, com as mesmas definições do [nível 7](7-operacoes.md).

**O que promete**: rodar o plano, otimizado ou não, dá exatamente as linhas de `denote`.

**Com uma hipótese**: num plano que lê Parquet, pular blocos pelas estatísticas só é certo se as estatísticas do arquivo são verdadeiras (`StatsCorrect`). A biblioteca não confere as de um arquivo alheio.

**Só testado**: `collectIO` (abre os arquivos e chama `exec`), a leitura em blocos dentro dele e o texto de `explain`.

## O que é

Plano lógico sobre uma origem de dados `S`.

```lean
inductive PlanOf (S : Schema → Type) : Schema → Type where
  | scan {σ : Schema} (src : S σ) : PlanOf S σ
  | filter {σ : Schema} (p : PlanOf S σ) (e : Expr σ .bool) : PlanOf S σ
  | select {σ τ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) : PlanOf S τ
  | withCols {σ τ ρ : Schema} (p : PlanOf S σ) (es : Exprs σ τ) (U : Upsert σ τ ρ) : PlanOf S ρ
  | sort {σ : Schema} (p : PlanOf S σ) (ks : List (DataFrame.SortKey σ)) : PlanOf S σ
  | slice {σ : Schema} (p : PlanOf S σ) (offset len : Nat) : PlanOf S σ
  | groupAgg {σ κ α ρ : Schema} (p : PlanOf S σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : PlanOf S ρ
  /-- `agg` da tabela toda: uma linha. -/
  | agg {σ α : Schema} (p : PlanOf S σ) (as : Aggs σ α) : PlanOf S α
```

Plano lógico sobre dados na memória.

```lean
abbrev Plan : Schema → Type := PlanOf DataFrame
```

Um plano agrupado (`lf.group_by(ks)`), à espera de `agg`.

```lean
structure Grouped (S : Schema → Type) (σ κ : Schema) where
  plan : PlanOf S σ
  keys : Exprs σ κ
```


## O que significa

**Denotação** do plano.

```lean
def PlanOf.denote {σ : Schema} : Plan σ → List (Row σ)
  | _, .scan df => df.toRows
  | _, .filter p e => (denote p).filter e.holds
  | _, .select p es => (denote p).map es.evalRow
  | _, .withCols p es U => (denote p).map (fun r => U.row r (es.evalRow r))
  | _, .sort p ks => (denote p).mergeSort (DataFrame.SortKey.leRows ks)
  | _, .slice p o n => ((denote p).drop o).take n
  | _, .groupAgg p ks as A => groupRows ks.evalRow as A (denote p)
  | _, .agg p as => [as.eval (denote p).zipIdx]
```


## O que promete

Execução. Um filtro entrega à operação seguinte a tabela de origem e um bit por linha (`picked`), e as linhas são copiadas só no
fim.

```lean
def PlanOf.collect {σ : Schema} : Plan σ → DataFrame σ
```

**Executar = denotar.**

```lean
theorem PlanOf.toRows_collect {σ : Schema} (p : Plan σ) : (PlanOf.collect p).toRows = PlanOf.denote p
  -- axiomas: propext, Classical.choice, Quot.sound
```

`collect()`; otimiza por padrão (`optimize := false` executa o plano como escrito).

```lean
def PlanOf.run {σ : Schema} (p : Plan σ) (opt : Bool := true) : DataFrame σ

theorem PlanOf.toRows_run {σ : Schema} (p : Plan σ) (opt : Bool) :
  (PlanOf.run p opt).toRows = PlanOf.denote p
  -- axiomas: propext, Classical.choice, Quot.sound
```

Otimizador: aplica `pushFilter` em todo filtro, de baixo para cima.

```lean
def PlanOf.optimize {S : Schema → Type} {σ : Schema} : PlanOf S σ → PlanOf S σ
```

**O otimizador preserva a semântica.**

```lean
theorem PlanOf.denote_optimize {σ : Schema} (p : Plan σ) : (PlanOf.optimize p).denote = PlanOf.denote p
  -- axiomas: propext, Classical.choice, Quot.sound
```

Executar o plano otimizado dá as mesmas linhas.

```lean
theorem PlanOf.collect_optimize {σ : Schema} (p : Plan σ) :
  (PlanOf.optimize p).collect.toRows = (PlanOf.collect p).toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Empurra um filtro para o mais fundo possível (funde filtros no caminho). Não passa por `group_by`, nem quando só olha as
chaves: filtrar antes mudaria a posição das linhas, e com ela o arredondamento das somas de `float64`.

```lean
def PlanOf.pushFilter {S : Schema → Type} {σ : Schema} : PlanOf S σ → Expr σ DType.bool → PlanOf S σ
```

Regra 2: **empurrar filtros** (por `with_columns` e `select`) e fundi-los preserva a semântica.

```lean
theorem PlanOf.denote_pushFilter {σ : Schema} (p : Plan σ) (e : Expr σ DType.bool) :
  (PlanOf.pushFilter p e).denote = List.filter e.holds (PlanOf.denote p)
  -- axiomas: propext, Classical.choice, Quot.sound
```

O resultado do plano para uma operação que lê os bits: `filter`, `select`, `withCols`, `groupAgg` ou `agg`.

```lean
def PlanOf.picked {σ : Schema} : Plan σ → Picked σ
```

**A tabela escolhida que `picked` entrega tem as linhas da denotação.**

```lean
theorem PlanOf.toRows_picked {σ : Schema} (p : Plan σ) : (PlanOf.picked p).toRows = PlanOf.denote p
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Montar um plano

`df.lazy()`.

```lean
def DataFrame.lazy {σ : Schema} (df : DataFrame σ) : Plan σ := .scan df

def PlanOf.withColumns {S : Schema → Type} {σ τ ρ : Schema} (p : PlanOf S σ) (es : Exprs σ τ)
  [U : Upsert σ τ ρ] : PlanOf S ρ := .withCols p es U

def PlanOf.head {S : Schema → Type} {σ : Schema} (p : PlanOf S σ) (k : Nat := 5) : PlanOf S σ := .slice p 0 k
```

`lf.group_by(ks).agg(…)`: um grupo por linha, na ordem da 1ª ocorrência (`denote_groupBy`).

```lean
def PlanOf.Grouped.agg {S : Schema → Type} {σ κ α ρ : Schema} (g : PlanOf.Grouped S σ κ) (as : Aggs σ α)
  [A : SAppend κ α ρ] : PlanOf S ρ := .groupAgg g.plan g.keys as A
```

`lf.group_by(ks)` por nomes de colunas, conferidos no tipo.

```lean
def PlanOf.groupBy {S : Schema → Type} {σ κ : Schema} (p : PlanOf S σ) (ks : List String)
  [P : Project σ ks κ] [Q : ProjectSrc P] : PlanOf.Grouped S σ κ
```

**Especificação de `group_by` no plano**: as linhas são as da definição por listas, a mesma de `DataFrame.groupBy`.

```lean
theorem PlanOf.denote_groupBy {σ κ α ρ : Schema} (p : Plan σ) (ks : List String) [P : Project σ ks κ]
  [Q : ProjectSrc P] (as : Aggs σ α) [A : SAppend κ α ρ] :
  ((PlanOf.groupBy p ks).agg as).denote = groupRows (Project.row ks) as A (PlanOf.denote p)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Especificação de `agg` no plano**: a linha de `DataFrame.agg` sobre uma tabela com as linhas do plano.

```lean
theorem PlanOf.denote_agg {σ α : Schema} (p : Plan σ) (as : Aggs σ α) (df : DataFrame σ)
  (h : df.toRows = PlanOf.denote p) : (PlanOf.agg p as).denote = (df.agg as).toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Planos que leem Parquet

`Files` faz o papel do disco: de um caminho, os bytes. `denote` lê os arquivos inteiros e aplica o plano.

Plano lógico sobre um arquivo Parquet.

```lean
abbrev ScanPlan : Schema → Type := PlanOf ParquetFile
```

`pl.scan_parquet(path)`: começa um plano lazy; nada é lido até `collectIO`.

```lean
def scanParquet (σ : Schema) (path : System.FilePath) (useStatistics : Bool := true) : ScanPlan σ :=
  .scan { path, useStatistics }
```

Conteúdo dos arquivos no momento da leitura.

```lean
abbrev Files : Type := System.FilePath → Except String ByteArray
```

**Denotação**: ler tudo e depois aplicar o plano. Erro se o arquivo não puder ser lido.

```lean
def ScanPlan.denote {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (List (Row σ)) :=
  (load files p).map PlanOf.denote
```

**Contrato da leitura física**: sempre que ler tudo funciona, `exec` também funciona e dá as
mesmas linhas, na mesma ordem. Quando ler tudo falha, `exec` é livre: pode responder sem notar
o defeito, se ele estiver numa parte que não precisou ler.

```lean
def ScanPlan.Implements (exec : {σ : Schema} → Files → ScanPlan σ → Except String (DataFrame σ)) : Prop :=
  ∀ {σ : Schema} (files : Files) (p : ScanPlan σ) (rows : List (Row σ)),
    denote files p = .ok rows → ∃ df, exec files p = .ok df ∧ df.toRows = rows
```


O que se executa: lê só as colunas usadas e pula os blocos que o filtro exclui.

A execução de `collectIO`: lê só as colunas usadas e, se `useStatistics`, pula row groups.

```lean
def ScanPlan.exec {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ)
```

**A execução dá as linhas da denotação**: sempre que ler tudo funciona, as mesmas, na mesma ordem. Só
com `useStatistics` é preciso supor que as estatísticas dos arquivos estão corretas.

```lean
theorem ScanPlan.exec_spec (files : Files) {σ : Schema} (p : ScanPlan σ)
  (hs :
    p.source.snd.useStatistics = true →
      ∀ (path : System.FilePath) (bs : ByteArray), files path = Except.ok bs → Parquet.StatsCorrect bs)
  (rows : List (Row σ)) (h : ScanPlan.denote files p = Except.ok rows) :
  ∃ df, ScanPlan.exec files p = Except.ok df ∧ df.toRows = rows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Execução de referência: lê tudo e roda o plano na memória.

```lean
def ScanPlan.runWith {σ : Schema} (files : Files) (p : ScanPlan σ) (opt : Bool := true) :
  Except String (DataFrame σ)
```

A execução de referência cumpre o contrato.

```lean
theorem ScanPlan.runWith_implements (opt : Bool) :
  ScanPlan.Implements fun {σ} files p => ScanPlan.runWith files p opt
  -- axiomas: propext, Classical.choice, Quot.sound
```

Execução que otimiza o plano e lê só as colunas usadas. Antes, confere o schema declarado
contra o rodapé do arquivo.

```lean
def ScanPlan.runCols {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ)
```

**`runCols` cumpre o contrato da leitura**: sempre que ler tudo funciona, dá as mesmas linhas, na
mesma ordem. Sem hipótese sobre o arquivo.

```lean
theorem ScanPlan.runCols_implements : ScanPlan.Implements fun {σ} => ScanPlan.runCols
  -- axiomas: propext, Classical.choice, Quot.sound
```

O mesmo plano, lendo do arquivo só as colunas usadas.

```lean
def ScanPlan.prune {σ : Schema} (p : ScanPlan σ) : ScanPlan σ
```

**Ler só as colunas usadas não muda as linhas.**

```lean
theorem ScanPlan.denote_prune (files : Files) {σ : Schema} (p : ScanPlan σ) (rows : List (Row σ))
  (h : ScanPlan.denote files p = Except.ok rows) : ScanPlan.denote files p.prune = Except.ok rows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Execução que otimiza o plano, lê só as colunas usadas e pula os row groups que o filtro descarta. O
schema declarado é conferido antes contra o rodapé.

```lean
def ScanPlan.runSkip {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ)
```

**Pular colunas e row groups não muda o resultado**: se as estatísticas dos arquivos estão corretas,
sempre que ler tudo funciona, `runSkip` dá as mesmas linhas, na mesma ordem.

```lean
theorem ScanPlan.runSkip_spec (files : Files)
  (hs : ∀ (path : System.FilePath) (bs : ByteArray), files path = Except.ok bs → Parquet.StatsCorrect bs)
  {σ : Schema} (p : ScanPlan σ) (rows : List (Row σ)) (h : ScanPlan.denote files p = Except.ok rows) :
  ∃ df, ScanPlan.runSkip files p = Except.ok df ∧ df.toRows = rows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Alguma linha do row group pode passar no filtro? `false` é certeza de que não.

```lean
def Expr.mayPass {σ : Schema} {t : DType} : Expr σ t → Parquet.GroupStats σ → Bool
```

**A decisão é segura**: um row group pulado não tem linha que passe no filtro, se as estatísticas dele
estão corretas. Vale para qualquer expressão.

```lean
theorem Expr.safe_mayPass {σ : Schema} (e : Expr σ DType.bool) : Parquet.Safe e.mayPass e.holds
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Definições de apoio

`τ` são algumas das colunas de `σ`, na mesma ordem.

```lean
inductive Sub : Schema → Schema → Type where
  | nil : Sub [] []
  | keep {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub (p :: τ) (p :: σ)
  | drop {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub τ (p :: σ)

def Sub.row {τ σ : Schema} : Sub τ σ → Row σ → Row τ
  | _, _, .nil, _ => ()
  | _, _, .keep s, r => (r.1, s.row r.2)
  | _, _, .drop s, r => s.row r.2
```

Quais das `n` linhas ficam, na ordem da tabela.

```lean
inductive Sel (n : Nat) where
  | all
  | mask (m : Bitmap n)
```

As linhas escolhidas.

```lean
def Sel.rows {n : Nat} : Sel n → List (Fin n)
  | .all => List.finRange n
  | .mask m => (List.finRange n).filter m.get
```

Uma tabela de origem e as linhas dela que ficam.

```lean
structure Picked (σ : Schema) where
  base : DataFrame σ
  sel : Sel base.nrows
```

As linhas que a tabela escolhida representa.

```lean
def Picked.toRows {σ : Schema} (v : Picked σ) : List (Row σ) := v.sel.rows.map v.base.row
```

De onde vem cada coluna de `P`, para escrever as chaves de `group_by` como expressões.

```lean
class ProjectSrc {σ : Schema} {ks : List String} {κ : Schema} (P : Project σ ks κ) where
  src : {t : DType} → Idx κ t → Idx σ t
  src_spec : ∀ {t : DType} (ix : Idx κ t) (r : Row σ), (P.row r).getIdx ix = r.getIdx (src ix)

instance ProjectSrc.nil {σ : Schema} : ProjectSrc Project.nil where
  src ix := nomatch ix
  -- de fora, provas e versões rápidas: src_spec
```

`ProjectSrc.src` com uma coluna a mais à esquerda.

```lean
def ProjectSrc.srcCons {σ κ : Schema} {k : String} {t : DType} (h : Idx σ t)
  (f : {u : DType} → Idx κ u → Idx σ u) {u : DType} : Idx ((k, t) :: κ) u → Idx σ u
  | _, .here => h
  | _, .there ix => f ix

instance ProjectSrc.cons {σ κ : Schema} {k : String} {ks : List String} {t : DType} [h : HasIdx σ k t]
  [P : Project σ ks κ] [Q : ProjectSrc P] : ProjectSrc Project.cons where
  src := srcCons h.idx Q.src
  -- de fora, provas e versões rápidas: src_spec
```

Arquivo Parquet de schema `σ`, ainda não lido.

```lean
structure ParquetFile (σ : Schema) where
  path : System.FilePath
  /-- Pode pular row groups confiando no mínimo e no máximo do rodapé? -/
  useStatistics : Bool := true
```

Troca a origem do plano, por uma função que pode falhar.

```lean
def PlanOf.mapSrc {S S' : Schema → Type} (f : {σ : Schema} → S σ → Except String (S' σ)) {σ : Schema} :
  PlanOf S σ → Except String (PlanOf S' σ)
  | _, .scan src => (f src).map .scan
  | _, .filter p e => (mapSrc f p).map (.filter · e)
  | _, .select p es => (mapSrc f p).map (.select · es)
  | _, .withCols p es U => (mapSrc f p).map (.withCols · es U)
  | _, .sort p ks => (mapSrc f p).map (.sort · ks)
  | _, .slice p o n => (mapSrc f p).map (.slice · o n)
  | _, .groupAgg p ks as A => (mapSrc f p).map (.groupAgg · ks as A)
  | _, .agg p as => (mapSrc f p).map (.agg · as)
```

Lê o arquivo inteiro e devolve o mesmo plano sobre os dados na memória.

```lean
def ScanPlan.load {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (Plan σ) :=
  p.mapSrc fun {τ} src => do Parquet.readBytes τ (← files src.path)
```

O arquivo de origem, com o schema declarado em `scanParquet`.

```lean
def ScanPlan.source {σ : Schema} : ScanPlan σ → (τ : Schema) × ParquetFile τ
  | σ, .scan src => ⟨σ, src⟩
  | _, .filter p _ | _, .select p _ | _, .withCols p _ _ | _, .sort p _ | _, .slice p _ _ | _, .groupAgg p _ _ _ | _, .agg p _ => source p
```

