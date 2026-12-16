# Decisão de API: pandas × polars × modelo próprio

10/dez/2026. Frente "API de dataframes".

## Recomendação

Seguimos **um modelo próprio, inspirado no polars**. Ele copia os nomes e a semântica do polars: expressões, `select`/`with_columns`/`filter`/`group_by().agg()`, nulos de verdade, lazy com otimizador. O sotaque é de Lean:

- o schema fica no tipo;
- as expressões são uma árvore tipada com denotação;
- não há índice nem mutação.

**Compatibilidade com pandas não é objetivo.** Damos um mapa de nomes pandas → nossa lib (abaixo) para ajudar na migração.

Não buscamos compatibilidade *literal* com o polars por três razões:
1. o Python é dinâmico e o Lean não é: `pl.col("x")` não tem tipo, `col "x"` tem;
2. alguns operadores do polars não existem em Lean (`>` produz `Prop`, por isso usamos `>.`; `&`/`|` viram `&&&`/`|||`);
3. queremos liberdade para dar garantias que o polars não dá, como as regras do otimizador provadas.

## Critérios

| Critério | pandas | polars | Modelo escolhido (polars-like, tipado) |
|---|---|---|---|
| (a) Encaixe com Lean | Ruim. Índice (rótulos, `loc`/`iloc`, alinhamento implícito por índice), mutação in-place (`inplace=True`, `df["x"] = …`), `SettingWithCopy`, dtype `object`, tipos que mudam conforme os dados (int vira float ao aparecer NaN). Nada disso tem tipo estático razoável. | Bom. Expressões puras e componíveis, sem índice, sem mutação; o schema é conhecido antes da execução (o lazy já calcula o schema de saída). | Ótimo. `DataFrame σ` com σ no tipo; `Expr σ t` é uma árvore pura e total; o schema de saída de `with_columns`/`agg`/`join` é calculado pelo Lean em tempo de compilação. |
| (b) Lazy, otimizador, paralelismo | Só eager. Não há plano de consulta. | `LazyFrame` com otimizador (predicate/projection pushdown, CSE, slice pushdown) e execução paralela/streaming. | `Plan σ` com `denote`; regras de reescrita com teorema `denote (rule p) = denote p`, já com fusão e pushdown de filtro provados. O modelo de expressões do polars é exatamente o que um otimizador precisa: colunas usadas são sintáticas. |
| (c) Nulos | Mistura `NaN` (float), `None` (object), `NaT` e `pd.NA` (nullable dtypes, opt-in). Inteiros com nulo viram float por padrão. A semântica de comparação com nulo varia por dtype. | Nulo de verdade, separado de `NaN`, com bitmap de validade (o do Arrow). Propagação uniforme e lógica de Kleene em `&`/`|`. | Igual ao polars: `Option t.Val` na denotação e bitmap Arrow na física. `NaN` é um valor `Float` comum. Testado contra o polars (q2, q9). |
| (d) Usuários e tendência | Dominante: ~780 M downloads/mês no PyPI e ~49 k estrelas no GitHub (ago/2026). É o "inglês" dos dataframes, mas a API é grande e irregular. | ~63–77 M downloads/mês e ~39 k estrelas (ago/2026), crescendo mais rápido. A API de expressões está sendo copiada (DuckDB relational API, Narwhals, pandas `pd.col` em 3.x). | Quem conhece polars lê o código de cara (os nomes batem). Quem vem do pandas aprende o modelo de expressões, que é a direção do ecossistema, com o mapa de nomes abaixo. |
| (e) Arrow | Arrow é opcional (`ArrowDtype`, backend pyarrow). O modelo de memória padrão é numpy. | Nativo: colunas são arrays Arrow, tipos ≈ tipos Arrow, e o nulo é o bitmap Arrow. | Nativo: `Column t n` é buffer + bitmap Arrow, e `DType` segue os tipos Arrow. O mapeamento é 1:1 com o polars. |
| (f) Teoremas | Difícil: a semântica depende do índice, de efeitos e do dtype em tempo de execução, e não há denotação composicional. | Boa: a expressão é uma árvore com significado linha a linha ou por grupo. | Ótima: `Expr.eval : Expr σ t → Row σ → Option t.Val`, e cada verbo tem `toRows_op` em termos de listas. Teoremas sobre pipelines viram teoremas sobre `List.filter`/`map`/`mergeSort`. |

Fontes dos números: [tech-insider: polars vs pandas 2026](https://tech-insider.org/polars-vs-pandas-2026/), [pepy.tech/polars](https://pepy.tech/projects/polars), [Wikipedia: Polars](https://en.wikipedia.org/wiki/Polars_(software)). São snapshots e variam conforme a fonte e a janela de medição.

## O que se ganha e o que se perde

**Ganha-se:**
- Erros de schema viram erros de compilação, com mensagem útil:
  `coluna "fair" não existe no schema. Colunas disponíveis: [fare, pc, ok]. Você quis dizer "fare"?`
- Uma semântica denotacional simples (listas de linhas), sobre a qual se provam pipelines, regras do otimizador e propriedades de dados.
- Nulos consistentes e compatibilidade direta com Arrow/Parquet/polars.
- Um caminho natural para lazy, paralelismo e pushdown, que já é o desenho do polars.

**Perde-se:**
- **Familiaridade imediata para usuários de pandas.** Não há índice, `loc`/`iloc`, `df["x"] = …` nem `apply` arbitrário linha a linha (existe `Expr.map` com função Lean, mas é opaco ao otimizador). Mitigação: o mapa de nomes abaixo.
- **Dinamismo.** Colunas cujo nome só se conhece em runtime exigem o `DynFrame` do roadmap (`DynFrame.typed σ` com verificação).
- **Operadores Python.** Usamos `>.`, `==.`, `&&&`, `|||` e `~~~` no lugar de `>`, `==`, `&`, `|` e `~`.
- **Promoção implícita de tipos.** O polars faz `int + float → float` sozinho. Aqui é preciso `cast` explícito (literais Lean se adaptam ao tipo da coluna).
- **Ordem do `group_by`.** O polars não garante a ordem dos grupos sem `maintain_order=True`. Nós sempre usamos a ordem da 1ª ocorrência, que é determinística e mais fácil de provar.

## Mapa de nomes (as ~40 operações mais usadas)

Notação: `e`, `e₁`… são `Expr`. `df` é `DataFrame σ`. Itens com † ainda não foram implementados.

| # | pandas | polars | nossa lib |
|---|---|---|---|
| 1 | `pd.read_parquet(p)` | `pl.read_parquet(p)` | `Parquet.read σ p` |
| 2 | `df.head(n)` | `df.head(n)` | `df.head' n` (o `head` existente também serve) |
| 3 | `df.tail(n)` | `df.tail(n)` | `df.tail n` |
| 4 | `df.iloc[a:a+n]` | `df.slice(a, n)` | `df.slice a n` |
| 5 | `df.shape` | `df.shape` | `df.shape` |
| 6 | `df.columns` | `df.columns` | `df.columnNames` |
| 7 | `df[["a","b"]]` | `df.select("a","b")` | `df.selectCols ["a","b"]` |
| 8 | `df["a"]` | `df["a"]` / `pl.col("a")` | `df.col "a"` (coluna) / `col "a"` (expressão) |
| 9 | `df.assign(c=df.a*2)` | `df.with_columns(c=pl.col("a")*2)` | `df.withColumns sel![c := col "a" * 2]` |
| 10 | `df[["a"]].assign(...)` | `df.select(pl.col("a"), c=…)` | `df.select sel![col "a", c := …]` |
| 11 | `df[df.a > 0]` / `df.query("a>0")` | `df.filter(pl.col("a") > 0)` | `df.filterE (col "a" >. 0)`; lazy: `.filter` |
| 12 | `(df.a>0) & (df.b<1)` | `(pl.col("a")>0) & (pl.col("b")<1)` | `col "a" >. 0 &&& col "b" <. 1` |
| 13 | `\|`, `~` | `\|`, `~` | `\|\|\|`, `~~~` |
| 14 | `df.a.between(x,y)` | `pl.col("a").is_between(x,y)` | `(col "a").isBetween x y` |
| 15 | `df.a.isin([..])` | `pl.col("a").is_in([..])` | `(col "a").isIn [..]` |
| 16 | `df.a.isna()` | `pl.col("a").is_null()` | `(col "a").isNull` |
| 17 | `df.a.notna()` | `pl.col("a").is_not_null()` | `(col "a").isNotNull` |
| 18 | `df.a.fillna(v)` | `pl.col("a").fill_null(v)` | `(col "a").fillNull v` |
| 19 | `df.dropna()` | `df.drop_nulls()` | `df.filterE (col "a").isNotNull` † (falta a versão sobre todas as colunas) |
| 20 | `df.a.astype("float64")` | `pl.col("a").cast(pl.Float64)` | `(col "a").cast .float64` |
| 21 | `np.where(c, x, y)` | `pl.when(c).then(x).otherwise(y)` | `when c then x otherwise y` |
| 22 | `df.sort_values(["a","b"], ascending=[False,True])` | `df.sort(["a","b"], descending=[True,False])` | `df.sort [desc (col "a"), asc (col "b")]` |
| 23 | `df.rename(columns={"a":"b"})` | `df.rename({"a":"b"})` | `df.rename "a" "b"` |
| 24 | `df.drop(columns=["a"])` | `df.drop("a")` | `df.drop "a"` / `df.dropMany ["a","b"]` |
| 25 | `df.groupby("k").agg(s=("x","sum"))` | `df.group_by("k").agg(s=pl.col("x").sum())` | `(df.groupBy ["k"]).agg aggs![s := (col "x").sum]` |
| 26 | `.sum()` `.mean()` `.min()` `.max()` | idem | `.sum` `.mean` `.min` `.max` |
| 27 | `.count()` (não nulos) | `.count()` | `.count` |
| 28 | `.size()` | `pl.len()` | `len` |
| 29 | `.nunique()` | `.n_unique()` | `.nUnique` |
| 30 | `.std()` | `.std()` | `.std` (ddof = 1) |
| 31 | `.first()` / `.last()` | idem | `.first` / `.last` |
| 32 | `df.agg(...)` / `df.sum()` | `df.select(pl.col(..).sum())` | `df.agg aggs![…]` |
| 33 | `df.merge(o, on="k")` | `df.join(o, on="k")` | `df.join o "k"` |
| 34 | `df.merge(o, on="k", how="left")` | `df.join(o, on="k", how="left")` | `df.join o "k" (how := .left)` |
| 35 | `df[df.k.isin(o.k)]` | `df.join(o, on="k", how="semi")` | `df.semiJoin o "k"` |
| 36 | `df[~df.k.isin(o.k)]` | `how="anti"` | `df.antiJoin o "k"` |
| 37 | `df.drop_duplicates()` | `df.unique(maintain_order=True)` | `df.unique` |
| 38 | `df.a.value_counts()` | `df["a"].value_counts()` | `df.valueCounts "a"` |
| 39 | `df.describe()` | `df.describe()` | `df.describe` (texto; vira `DataFrame` quando houver `utf8`) |
| 40 | `df.isna().sum()` | `df.null_count()` | `df.nullCounts` |
| 41 | — | `df.lazy()` … `.collect()` | `df.lazy` … `.run` (otimiza) / `.run (opt := false)` |
| 42 | — | `lf.explain()` | `plan.explain` |
| 43 | `df.a.abs()`, `.clip(l,h)`, `.round()` | idem | `.abs`, `.clip l h`, `.round` |
| 44 | `a / b`, `a // b`, `a % b` | idem | `/` (sempre float64), `.floorDiv`, `.floorMod`; `.tdiv` e `%` truncam, como no Lean |
| 45 | `pd.concat([a,b])` | `pl.concat([a,b])` | † |
| 46 | `df.pivot`, `df.melt` | `pivot`, `unpivot` | † |
| 47 | `.rolling(..)`, `.cumsum()`, `.shift()` | idem / `.over(..)` | † (janelas) |
| 48 | `.str.*`, `.dt.*` | `.str.*`, `.dt.*` | † (depende de `utf8`/datas da frente "disco") |
