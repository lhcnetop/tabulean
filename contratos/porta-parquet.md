# Porta: Parquet


**O que promete**: gravar um frame e ler os bytes de volta dá as mesmas linhas, com qualquer tipo de coluna, qualquer compressão e com ou sem dicionário. Precisa dos limites de tamanho de `WriteLimits` e de textos que cabem (`ColOK`).

**Provado à parte**: que os frames da biblioteca cumprem a parte dos textos (`DfWF`). Há um teorema por operação.

**Só testado**: que outros programas leem o que gravamos e que lemos o que eles gravam; `read`, `write` e as outras funções que tocam o disco, que só abrem o arquivo e chamam as versões sobre bytes.

A ida e volta tem uma guarda própria e mais rígida: `scripts/IdaEVolta.lean`.

## O que se pede do frame

```lean
structure WriteOpts where
  codec : Codec := .snappy
  rowGroupRows : Nat := 1048576
  /-- Linhas por página (arredondado para múltiplo de 8). -/
  pageRows : Nat := 131072
  dictionary : Bool := true
  maxDictBytes : Nat := 1048576
  pageV2 : Bool := false
  crc : Bool := true
  parallel : Bool := true
```

O que a ida e volta supõe das opções, dos nomes e dos tamanhos, para qualquer tipo. As opções padrão cumprem os três
primeiros limites (2¹⁷ linhas por página, 2²⁰ por row group e 2²⁰ bytes de dicionário). O arquivo é limitado em bits porque
as posições dos booleanos são contadas em bits; em 64 bits, `total` já garante `file`.

```lean
structure WriteLimits {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  pageRows : o.pageRows ≤ 2 ^ 27
  rowGroupRows : o.rowGroupRows ≤ 2 ^ 31
  dictBytes : o.maxDictBytes ≤ 2 ^ 28
  names : σ.Distinct
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  rows : df.nrows * 8 + 64 < USize.size
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o * 8 < USize.size
  total : fileSize df o < 2 ^ 58
```


Os dois tamanhos são os do arquivo que o escritor de fato produz. Por isso dependem de todo o escritor, e o corpo deles não é mostrado nem congelado: uma compressão melhor muda o número, não a promessa.

Tamanho do rodapé, em bytes.

```lean
def Parquet.footerSize {σ : Schema} (df : DataFrame σ) (o : Parquet.WriteOpts) : Nat
  -- só a assinatura: o corpo não é congelado
```

Tamanho do arquivo, em bytes: "PAR1", chunks, rodapé, tamanho do rodapé e "PAR1".

```lean
def Parquet.fileSize {σ : Schema} (df : DataFrame σ) (o : Parquet.WriteOpts) : Nat
  -- só a assinatura: o corpo não é congelado
```


`P` vale em todas as colunas.

```lean
def Parquet.EachCol (P : (t : DType) → (n : Nat) → Column t n → Prop) {σ : Schema} {n : Nat} :
  Cols σ n → Prop
  | [], _, .nil => True
  | (_, t) :: _, n, .cons _ c rest => P t n c ∧ EachCol P rest
```

O que se supõe de cada coluna: nada, exceto nas de texto.

```lean
def Parquet.ColOK (o : Parquet.WriteOpts) (t : DType) (n : Nat) : Column t n → Prop
  | .utf8, _, c => TextOK o c
  | _, _, _ => True
```

**Guarda da ida e volta:** fora do texto, `ColOK` não supõe nada, e assim `read_write_all` vale para toda coluna de todo
outro tipo. A prova lista os construtores de `DType` um a um, sem caso genérico: um tipo novo não compila sem entrar aqui, e uma
exclusão em `ColOK` (como `| .novo .. => False`) torna este teorema falso. O enunciado está em `scripts/ida-e-volta.txt`.

```lean
theorem Parquet.ColOK_of_ne_utf8 (o : Parquet.WriteOpts) {t : DType} {n : Nat} (c : Column t n)
  (ht : t ≠ DType.utf8) : Parquet.ColOK o t n c
  -- axiomas: propext, Classical.choice, Quot.sound
```

Até 512 MiB de texto em cada coluna de texto.

```lean
def Parquet.TextFits (t : DType) (n : Nat) : Column t n → Prop
  | .utf8, _, c => textSize c ≤ 2 ^ 29
  | _, _, _ => True
```

As colunas de texto do dataframe são bem formadas.

```lean
abbrev Parquet.DfWF {σ : Schema} (df : DataFrame σ) : Prop := EachCol ColWF df.cols
```


## Ida e volta

Serializa `df`. Nomes de coluna repetidos são erro: o leitor acha colunas pelo nome, e a
segunda se perderia (o polars também não aceita).

```lean
def Parquet.writeBytes {σ : Schema} (df : DataFrame σ) (o : Parquet.WriteOpts := { }) :
  Except String ByteArray

def Parquet.readBytes (σ : Schema) (bs : ByteArray) (parallel : Bool := true) :
  Except String (DataFrame σ)
```

**Ida e volta de todos os tipos:** gravar um dataframe, com ou sem nulos, com ou sem dicionário, com ou sem Snappy, em
páginas V1 ou V2, e ler o resultado, com ou sem paralelismo, devolve as mesmas linhas, na mesma ordem.

```lean
theorem Parquet.read_write_all {σ : Schema} (df : DataFrame σ) (o : Parquet.WriteOpts)
  (h : Parquet.WriteLimits df o) (htext : Parquet.EachCol (Parquet.ColOK o) df.cols)
  (parallel : Bool := true) :
  ∃ bs df',
    Parquet.writeBytes df o = Except.ok bs ∧
      Parquet.readBytes σ bs parallel = Except.ok df' ∧ df'.toRows = df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Ida e volta, para as colunas que a API cria:** `read_write_all` sem supor nada dos offsets nem do UTF-8. Das colunas de
texto só se pede o limite de tamanho.

```lean
theorem Parquet.read_write_wf {σ : Schema} (df : DataFrame σ) (o : Parquet.WriteOpts)
  (h : Parquet.WriteLimits df o) (hw : Parquet.EachCol Parquet.ColWF df.cols)
  (ht : Parquet.EachCol Parquet.TextFits df.cols) (parallel : Bool := true) :
  ∃ bs df',
    Parquet.writeBytes df o = Except.ok bs ∧
      Parquet.readBytes σ bs parallel = Except.ok df' ∧ df'.toRows = df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Ler, gravar e ler de novo:** o que veio de um arquivo, gravado com quaisquer opções, volta com as mesmas linhas. Só se
pedem os limites de tamanho.

```lean
theorem Parquet.read_write_read {σ : Schema} {bs0 : ByteArray} {par0 : Bool} {df : DataFrame σ}
  (h0 : Parquet.readBytes σ bs0 par0 = Except.ok df) (o : Parquet.WriteOpts) (h : Parquet.WriteLimits df o)
  (ht : Parquet.EachCol Parquet.TextFits df.cols) (parallel : Bool := true) :
  ∃ bs df',
    Parquet.writeBytes df o = Except.ok bs ∧
      Parquet.readBytes σ bs parallel = Except.ok df' ∧ df'.toRows = df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Bytes do arquivo Parquet.

```lean
def DataFrame.toParquetBytes {σ : Schema} (df : DataFrame σ) (opts : Parquet.WriteOpts := { })
  (_distinct : σ.Distinct := by distinct_columns) : ByteArray
```

**A serialização não falha**: com nomes distintos, o escritor devolve exatamente estes bytes.

```lean
theorem DataFrame.writeBytes_eq {σ : Schema} (df : DataFrame σ) (opts : Parquet.WriteOpts) (h : σ.Distinct) :
  Parquet.writeBytes df opts = Except.ok (df.toParquetBytes opts h)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**Contrato da gravação**: ler o que foi gravado dá as mesmas linhas.

```lean
def Parquet.RoundTrips {σ : Schema} (df : DataFrame σ) (opts : Parquet.WriteOpts) : Prop :=
  ∃ bs d, Parquet.writeBytes df opts = .ok bs ∧ Parquet.readBytes σ bs = .ok d ∧ d.toRows = df.toRows
```


## O que se lê é bem formado

**O que se lê de qualquer arquivo tem as colunas de texto bem formadas.**

```lean
theorem Parquet.readBytes_wf {σ : Schema} {bs : ByteArray} {par : Bool} {df : DataFrame σ}
  (h : Parquet.readBytes σ bs par = Except.ok df) : Parquet.DfWF df
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Ler parte do arquivo

Só algumas colunas:

**Ler um subconjunto das colunas é ler tudo e projetar**, sempre que ler tudo funciona.

```lean
theorem Parquet.readBytes_sub {τ σ : Schema} (s : Sub τ σ) (bs : ByteArray) (par : Bool) (df : DataFrame σ)
  (h : Parquet.readBytes σ bs par = Except.ok df) :
  ∃ df', Parquet.readBytes τ bs par = Except.ok df' ∧ df'.toRows = List.map s.row df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```


Só os blocos que podem interessar a um filtro. A hipótese `StatsCorrect` é sobre o arquivo: as estatísticas dele são verdadeiras. Ela fala do rodapé como o leitor o entende:

**Hipótese sobre o arquivo**: para qualquer escolha de colunas que o leitor aceite, as estatísticas do
rodapé descrevem as linhas de cada row group. Verdadeira se quem gravou o arquivo as calculou direito.

```lean
def Parquet.StatsCorrect (bs : ByteArray) : Prop :=
  ∀ (σ : Schema) (dfs : Array (DataFrame σ)), readChunksBytes σ bs = .ok dfs → StatsSound σ bs dfs

def Parquet.readFooter (bs : ByteArray) : Except String Parquet.FileMeta
  -- só a assinatura: o corpo não é congelado
```


Como `readBytes` (um `DataFrame` contíguo), mas só os row groups em que `keep` é `true`.

```lean
def Parquet.readWhereBytes (σ : Schema) (bs : ByteArray) (keep : Parquet.GroupStats σ → Bool)
  (parallel : Bool := true) : Except String (DataFrame σ)
```

Ler só os blocos que `keep` aceita e filtrar é ler tudo e filtrar.

```lean
theorem Parquet.readWhereBytes_filter {σ : Schema} {bs : ByteArray} (hs : Parquet.StatsCorrect bs)
  {keep : Parquet.GroupStats σ → Bool} {p : Row σ → Bool} (hk : Parquet.Safe keep p) {df : DataFrame σ}
  (h : Parquet.readBytes σ bs = Except.ok df) :
  ∃ df', Parquet.readWhereBytes σ bs keep = Except.ok df' ∧ List.filter p df'.toRows = List.filter p df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Um `DataFrame` por row group, sem concatenar (como o `ChunkedArray` do Arrow).
O paralelismo não fica limitado pelo número de colunas, e cada buffer tem o tamanho de um row
group. Para pular row groups: `readChunksWhereBytes` (`Tabulean.IO.ParquetScan`).

```lean
def Parquet.readChunksBytes (σ : Schema) (bs : ByteArray) (parallel : Bool := true) :
  Except String (Array (DataFrame σ))
```

**A leitura completa é a concatenação dos pedaços.** Se `readBytes` lê o arquivo, `readChunksBytes` também lê, e as linhas
são as mesmas, na mesma ordem. `par` e `par'` dizem se cada leitura usa várias threads.

```lean
theorem Parquet.readBytes_chunks (σ : Schema) (bs : ByteArray) (par par' : Bool) (df : DataFrame σ)
  (h : Parquet.readBytes σ bs par = Except.ok df) :
  ∃ dfs, Parquet.readChunksBytes σ bs par' = Except.ok dfs ∧ Parquet.chunkRows dfs = df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```

Como `readChunksBytes`, mas só os row groups em que `keep` é `true`. Os outros não são
varridos, descomprimidos nem decodificados.

```lean
def Parquet.readChunksWhereBytes (σ : Schema) (bs : ByteArray) (keep : Parquet.GroupStats σ → Bool)
  (parallel : Bool := true) : Except String (Array (DataFrame σ))
```

**A leitura seletiva contígua é a concatenação da seletiva em pedaços.** Se `readBytes` lê o arquivo inteiro, as duas dão
certo para qualquer `keep`, com as mesmas linhas.

```lean
theorem Parquet.readWhereBytes_chunks (σ : Schema) (bs : ByteArray) (keep : Parquet.GroupStats σ → Bool)
  (par par' par'' : Bool) (df : DataFrame σ) (h : Parquet.readBytes σ bs par = Except.ok df) :
  ∃ df' dfs,
    Parquet.readWhereBytes σ bs keep par' = Except.ok df' ∧
      Parquet.readChunksWhereBytes σ bs keep par'' = Except.ok dfs ∧ Parquet.chunkRows dfs = df'.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```


## As operações conservam os textos bem formados

```lean
theorem Parquet.dfWF_ofRows {σ : Schema} (rs : List (Row σ)) : Parquet.DfWF (DataFrame.ofRows σ rs)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_select {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) {τ : Schema}
  {es : Exprs σ τ} (h : Parquet.ExprsWF es) (threads : Nat := 16) : Parquet.DfWF (df.select es threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_withColumns {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) {τ ρ : Schema}
  {es : Exprs σ τ} (h : Parquet.ExprsWF es) (threads : Nat := 16) [U : Upsert σ τ ρ]
  [W : Parquet.UpsertWF U] : Parquet.DfWF (df.withColumns es threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_filterE {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (e : Expr σ DType.bool)
  (threads : Nat) : Parquet.DfWF (df.filterE e threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_slice {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (offset len : Nat) :
  Parquet.DfWF (df.slice offset len)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_head' {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (k : Nat) :
  Parquet.DfWF (df.head' k)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_tail {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (k : Nat) :
  Parquet.DfWF (df.tail k)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_dropNulls {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) :
  Parquet.DfWF df.dropNulls
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_dropNullsIn {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (ks : List String)
  {κ : Schema} [P : Project σ ks κ] : Parquet.DfWF (df.dropNullsIn ks)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_sort {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df)
  (ks : List (DataFrame.SortKey σ)) (threads : Nat) : Parquet.DfWF (df.sort ks threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_topK {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (k : Nat)
  (ks : List (DataFrame.TopKey σ)) (threads : Nat) : Parquet.DfWF (df.topK k ks threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_bottomK {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (k : Nat)
  (ks : List (DataFrame.TopKey σ)) (threads : Nat) : Parquet.DfWF (df.bottomK k ks threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_rename {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (old new : String)
  {ρ : Schema} [R : Rename σ old new ρ] [W : Parquet.RenameWF R] : Parquet.DfWF (df.rename old new)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_drop {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (nm : String) {ρ : Schema}
  [D : DropCol σ nm ρ] [W : Parquet.DropColWF D] : Parquet.DfWF (df.drop nm)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_dropMany {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (nms : List String)
  {ρ : Schema} [D : DropCols σ nms ρ] [W : Parquet.DropColsWF D] : Parquet.DfWF (df.dropMany nms)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_selectCols {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (ks : List String)
  {κ : Schema} [P : Project σ ks κ] [W : Parquet.ProjectWF P] : Parquet.DfWF (df.selectCols ks)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_withRowIndex {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) (name : String)
  (offset : Nat) (h : Schema.Distinct ((name, DType.int64) :: σ)) :
  Parquet.DfWF (df.withRowIndex name offset h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_unique {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) : Parquet.DfWF df.unique
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_unpivot {σ κ ρ : Schema} {u : DType} {df : DataFrame σ} (hd : Parquet.DfWF df)
  (on index : List String) (variableName valueName : String) [P : Project σ index κ] [U : UnpivotOn σ on u]
  [S : SAppend κ [(variableName, DType.utf8), (valueName, u)] ρ] [WP : Parquet.ProjectWF P]
  [WU : Parquet.UnpivotOnWF U] [WS : Parquet.SAppendWF S] (h : ρ.Distinct) :
  Parquet.DfWF (df.unpivot on index variableName valueName h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_vstack {σ : Schema} {a b : DataFrame σ} (ha : Parquet.DfWF a) (hb : Parquet.DfWF b) :
  Parquet.DfWF (a.vstack b)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`concat` de dataframes bem formados é bem formado.**

```lean
theorem Parquet.dfWF_concat {σ : Schema} {dfs : List (DataFrame σ)}
  (h : ∀ (d : DataFrame σ), d ∈ dfs → Parquet.DfWF d) : Parquet.DfWF (DataFrame.concat dfs)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_join {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ} (hd : Parquet.DfWF df)
  (ho : Parquet.DfWF other) {τ₁ τ' ρ : Schema} {K : Type} (on : K) (how : JoinHow) [J : JoinOn σ τ on]
  [D : DropOn τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ] [WD : Parquet.DropOnWF D]
  [WS : Parquet.SuffixedWF S] [WA : Parquet.SAppendWF A] (h : ρ.Distinct) :
  Parquet.DfWF (df.join other on how h)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`joinWith`**, com qualquer combinação de opções.

```lean
theorem Parquet.dfWF_joinWith {σ τ ρ : Schema} {K : Type} {df : DataFrame σ} {other : DataFrame τ}
  (hd : Parquet.DfWF df) (ho : Parquet.DfWF other) (on : K) (how : JoinStrategy) (suffix : String)
  (nullsEqual : Bool) (co : Option Bool) [J : JoinCols σ τ on] [O : JoinShape σ τ on how co suffix ρ]
  [W : Parquet.JoinShapeWF O] (h : ρ.Distinct) :
  Parquet.DfWF (df.joinWith other on how suffix nullsEqual co h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_fullJoin {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ} (hd : Parquet.DfWF df)
  (ho : Parquet.DfWF other) {τ' ρ : Schema} {K : Type} (on : K) [J : JoinOn σ τ on] [S : Suffixed σ τ τ']
  [A : SAppend σ τ' ρ] [WS : Parquet.SuffixedWF S] [WA : Parquet.SAppendWF A] (h : ρ.Distinct) :
  Parquet.DfWF (df.fullJoin other on h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_crossJoin {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ} (hd : Parquet.DfWF df)
  (ho : Parquet.DfWF other) {τ' ρ : Schema} [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ]
  [WS : Parquet.SuffixedWF S] [WA : Parquet.SAppendWF A] (h : ρ.Distinct) :
  Parquet.DfWF (df.crossJoin other h)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_semiJoin {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ} (hd : Parquet.DfWF df)
  {K : Type} (on : K) (nullsEqual : Bool) [J : JoinOnNulls σ τ on nullsEqual] :
  Parquet.DfWF (df.semiJoin other on nullsEqual)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_antiJoin {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ} (hd : Parquet.DfWF df)
  {K : Type} (on : K) (nullsEqual : Bool) [J : JoinOnNulls σ τ on nullsEqual] :
  Parquet.DfWF (df.antiJoin other on nullsEqual)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`group_by(…).agg(…)`**: chaves e agregados são colunas novas.

```lean
theorem Parquet.dfWF_agg {σ κ α ρ : Schema} [A : SAppend κ α ρ] [W : Parquet.SAppendWF A] (g : GroupBy σ κ)
  (as : Aggs σ α) (threads : Nat) : Parquet.DfWF (g.agg as threads)
  -- axiomas: propext, Classical.choice, Quot.sound
```

`df.select(pl.col(..).sum(), …)`: uma linha.

```lean
theorem Parquet.dfWF_aggAll {σ α : Schema} (df : DataFrame σ) (as : Aggs σ α) (threads : Nat) :
  Parquet.DfWF (df.agg as threads)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_valueCounts {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t]
  (sort : Bool) : Parquet.DfWF (df.valueCounts nm sort)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_withWindows {σ : Schema} {df : DataFrame σ} (hd : Parquet.DfWF df) {τ ρ : Schema}
  {ws : Wins σ τ} (h : Parquet.WinsWF ws) [U : Upsert σ τ ρ] [W : Parquet.UpsertWF U] :
  Parquet.DfWF (df.withWindows ws)
  -- axiomas: propext, Classical.choice, Quot.sound

theorem Parquet.dfWF_collect {σ : Schema} (p : Plan σ) (h : Parquet.PlanWF p) :
  Parquet.DfWF (PlanOf.collect p)
  -- axiomas: propext, Classical.choice, Quot.sound
```

**`collect` de um plano** sobre dataframes bem formados, com ou sem otimizador.

```lean
theorem Parquet.dfWF_run {σ : Schema} (p : Plan σ) (h : Parquet.PlanWF p) (opt : Bool) :
  Parquet.DfWF (PlanOf.run p opt)
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Definições de apoio

`a < b`, com `NaN` maior que tudo.

```lean
def DType.floatLt (a b : Float) : Bool := a == a && !(b ≤ a : Bool)
```

`a ≤ b`, com `NaN` maior que tudo e `NaN ≤ NaN`.

```lean
def DType.floatLe (a b : Float) : Bool := !(b == b) || (a ≤ b : Bool)

def DType.float32Lt (a b : Float32) : Bool := a == a && !(b ≤ a : Bool)

def DType.float32Le (a b : Float32) : Bool := !(b == b) || (a ≤ b : Bool)
```

Byte `i`, ou 0 além do fim.

```lean
def IO.gb (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
```

8 bytes LE a partir do byte `i`; além do fim completa com zeros (byte a byte, caminho lento).

```lean
def IO.rd64 (a : ByteArray) (i : Nat) : UInt64 :=
  let u := USize.ofNat i
  if h : u.toNat + 8 ≤ a.size ∧ u.toNat = i then a.ugetUInt64LE u h.1
  else
    (gb a i).toUInt64 ||| ((gb a (i+1)).toUInt64 <<< 8) ||| ((gb a (i+2)).toUInt64 <<< 16) |||
    ((gb a (i+3)).toUInt64 <<< 24) ||| ((gb a (i+4)).toUInt64 <<< 32) ||| ((gb a (i+5)).toUInt64 <<< 40) |||
    ((gb a (i+6)).toUInt64 <<< 48) ||| ((gb a (i+7)).toUInt64 <<< 56)
```

4 bytes LE a partir do byte `i` (zeros além do fim).

```lean
def IO.rd32 (a : ByteArray) (i : Nat) : UInt32 :=
  let u := USize.ofNat i
  if h : u.toNat + 4 ≤ a.size ∧ u.toNat = i then a.ugetUInt32LE u h.1
  else
    (gb a i).toUInt32 ||| ((gb a (i+1)).toUInt32 <<< 8) ||| ((gb a (i+2)).toUInt32 <<< 16) |||
    ((gb a (i+3)).toUInt32 <<< 24)
```

Um valor de 8 bits na palavra de 32 bits do Parquet, com a extensão de sinal se o tipo tem sinal.

```lean
def IO.wide8 (signed : Bool) (x : UInt8) : UInt32 := if signed then x.toInt8.toInt32.toUInt32 else x.toUInt32

def IO.wide16 (signed : Bool) (x : UInt16) : UInt32 := if signed then x.toInt16.toInt32.toUInt32 else x.toUInt32

def IO.wr32 (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  let u := USize.ofNat i
  if h : u.toNat + 4 ≤ a.size ∧ u.toNat = i then a.usetUInt32LE u v h.1 else a
```

Caminhos lentos (perto do fim do buffer) fora de linha: embutidos, inchavam os laços
quentes com a leitura byte a byte.

```lean
def IO.rd64Slow (a : ByteArray) (i : USize) : UInt64 := rd64 a i.toNat

def IO.rd32Slow (a : ByteArray) (i : USize) : UInt32 := rd32 a i.toNat

def IO.gbu (a : ByteArray) (i : USize) : UInt8 := if h : i < a.usize then a.uget i (fits1 a i h) else 0

def IO.wru8 (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < a.usize then a.uset i v (fits1 a i h) else a

def IO.rdu64 (a : ByteArray) (i : USize) : UInt64 :=
  if h : i + 8 ≤ a.usize ∧ i ≤ i + 8 then a.ugetUInt64LE i (fitsN a i 8 (‹prova›) h.1 h.2) else rd64Slow a i

def IO.rdu32 (a : ByteArray) (i : USize) : UInt32 :=
  if h : i + 4 ≤ a.usize ∧ i ≤ i + 4 then a.ugetUInt32LE i (fitsN a i 4 (‹prova›) h.1 h.2) else rd32Slow a i

def IO.wru64 (a : ByteArray) (i : USize) (v : UInt64) : ByteArray :=
  if h : i + 8 ≤ a.usize ∧ i ≤ i + 8 then a.usetUInt64LE i v (fitsN a i 8 (‹prova›) h.1 h.2) else a

inductive Val where
  | bool (b : Bool)
  | int (v : Int)          -- i8/i16/i32/i64
  | dbl (bits : UInt64)
  | bin (b : ByteArray)
  | list (xs : Array Val)
  | map (kvs : Array (Val × Val))
  | struct (fields : Array (Nat × Val))
  deriving Inhabited

def Thrift.Val.field (v : Thrift.Val) (id : Nat) : Option Thrift.Val :=
  match v with
  | .struct fs => (fs.find? (·.1 == id)).map (·.2)
  | _ => none

def Thrift.Val.int? : Thrift.Val → Option Int
  | .int v => some v | _ => none

def Thrift.Val.bool? : Thrift.Val → Option Bool
  | .bool b => some b | _ => none

def Thrift.Val.getInt (v : Thrift.Val) (id : Nat) : Option Int := (v.field id).bind int?

def Thrift.Val.getNat (v : Thrift.Val) (id : Nat) : Option Nat := (v.getInt id).map Int.toNat
```

Os 8 bytes de `x` na ordem contrária.

```lean
def IO.K.swapBytes (x : UInt64) : UInt64 :=
  let x := ((x >>> 8) &&& (0x00FF00FF00FF00FF : UInt64)) ||| ((x &&& (0x00FF00FF00FF00FF : UInt64)) <<< 8)
  let x := ((x >>> 16) &&& (0x0000FFFF0000FFFF : UInt64)) ||| ((x &&& (0x0000FFFF0000FFFF : UInt64)) <<< 16)
  (x >>> 32) ||| (x <<< 32)
```

Deslocamento à direita que repete o bit de sinal.

```lean
def IO.K.sar (x n : UInt64) : UInt64 := (x.toInt64 >>> n.toInt64).toUInt64

def IO.K.widen4Loop (b : ByteArray) (p o : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => widen4Loop b (p + 4) (o + 8) (wru64 out o (rdu32 b p).toInt32.toInt64.toUInt64) f
```

`n` inteiros de 4 bytes de `b`, a partir de `s`, em 8 bytes cada.

```lean
def IO.K.widen4 (b : ByteArray) (s n : Nat) : ByteArray := widen4Loop b s.toUSize 0 (ByteArray.replicate (n * 8) 0) n
```

Valores de até 8 bytes: lidos 8 bytes e trocada a ordem, o valor está em cima, e `drop` bits abaixo dele sobram.

```lean
def IO.K.big8Loop (b : ByteArray) (k : USize) (drop : UInt64) (p o : USize) (out : ByteArray) :
  Nat → ByteArray
  | 0 => out
  | f + 1 => big8Loop b k drop (p + k) (o + 8) (wru64 out o (sar (swapBytes (rdu64 b p)) drop)) f
```

Valores de 9 a 16 bytes. `bad` acumula os bits em que a parte alta difere da extensão do sinal: se não for 0, algum valor não cabe em 8
bytes.

```lean
def IO.K.big16Loop (b : ByteArray) (k : USize) (drop : UInt64) (p o : USize) (bad : UInt64)
  (out : ByteArray) : Nat → UInt64 × ByteArray
  | 0 => (bad, out)
  | f + 1 =>
    let lo := swapBytes (rdu64 b (p + k - 8))
    let hi := sar (swapBytes (rdu64 b p)) drop
    big16Loop b k drop (p + k) (o + 8) (bad ||| (hi ^^^ sar lo 63)) (wru64 out o lo) f
```

`n` inteiros *big-endian* de `k` bytes de `b`, a partir de `s`, em 8 bytes cada.

```lean
def IO.K.bigEndian (b : ByteArray) (s n k : Nat) : Except String ByteArray :=
  let out := ByteArray.replicate (n * 8) 0
  if k = 0 ∨ 16 < k then .error s!"DECIMAL em {k} bytes não suportado"
  else if k ≤ 8 then .ok (big8Loop b k.toUSize (64 - 8 * k.toUInt64) s.toUSize 0 out n)
  else
    let (bad, out) := big16Loop b k.toUSize (128 - 8 * k.toUInt64) s.toUSize 0 0 out n
    if bad == 0 then .ok out else .error "DECIMAL com mais de 18 dígitos"
```

`unsplit` para valores de `k` bytes, qualquer `k`.

```lean
def IO.K.unsplitAny (b : ByteArray) (s n k : Nat) : ByteArray :=
  Nat.fold k (fun j _ out => col (s + j * n).toUSize j.toUSize out n) (ByteArray.replicate (n * k) 0)
where
  col (p o : USize) (out : ByteArray) : Nat → ByteArray
    | 0 => out
    | f + 1 => col (p + 1) (o + k.toUSize) (wru8 out o (gbu b p)) f
```

O offset `i`.

```lean
def Parquet.offAt (b : ByteArray) (i : Nat) : Nat := (rd32 b (4 * i)).toNat

structure Leaf where
  name : String
  phys : Nat
  rep : Nat               -- 0 required, 1 optional, 2 repeated
  conv : Option Nat
  logical : Option Val
  nested : Bool
  /-- Precisão e escala da anotação antiga de DECIMAL. -/
  prec : Nat := 0
  scale : Nat := 0
  /-- O rodapé declara a ordem do tipo (`column_orders` = `TypeDefinedOrder`): só assim
  `min_value`/`max_value` têm significado definido. -/
  typeOrder : Bool := false

def Parquet.physName : Nat → String
  | 0 => "BOOLEAN" | 1 => "INT32" | 2 => "INT64" | 3 => "INT96" | 4 => "FLOAT" | 5 => "DOUBLE"
  | 6 => "BYTE_ARRAY" | 7 => "FIXED_LEN_BYTE_ARRAY" | _ => "?"
```

O que a anotação de uma coluna diz que os valores físicos são.

```lean
inductive Annot where
  | none
  /-- Texto: STRING, ENUM ou JSON. -/
  | text
  | int (bits : Nat) (signed : Bool)
  | tsMillis | tsMicros | tsNanos
  | timeMicros | timeNanos
  /-- Dias desde 1970-01-01. -/
  | date
  /-- `p` dígitos, `s` deles depois da vírgula. -/
  | decimal (p s : Nat)
  /-- Coluna só de nulos, sem tipo. -/
  | unknown
  /-- Tipo que a biblioteca não representa, com o nome para a mensagem de erro. -/
  | other (name : String)
  deriving BEq, Repr
```

Anotação antiga (`ConvertedType`).

```lean
def Parquet.convAnnot : Nat → Parquet.Annot
  | 0 | 4 | 19 => .text
  | 9 => .tsMillis | 10 => .tsMicros
  | 11 => .int 8 false | 12 => .int 16 false | 13 => .int 32 false | 14 => .int 64 false
  | 15 => .int 8 true | 16 => .int 16 true | 17 => .int 32 true | 18 => .int 64 true
  | 1 | 2 => .other "MAP" | 3 => .other "LIST" | 5 => .other "DECIMAL" | 6 => .date
  | 7 => .other "TIME em milissegundos" | 8 => .timeMicros
  | 20 => .other "BSON" | 21 => .other "INTERVAL"
  | k => .other s!"anotação desconhecida ({k})"
```

Unidade de um TIME que o leitor recusa, como aparece na mensagem.

```lean
def Parquet.unitName (v : Thrift.Val) : String :=
  match v.field 2 with
  | some u => if (u.field 1).isSome then "milissegundos" else "unidade desconhecida"
  | none => "unidade desconhecida"
```

Anotação nova (`LogicalType`, uma união: só um campo presente).

```lean
def Parquet.logicalAnnot (v : Thrift.Val) : Parquet.Annot :=
  let has (k : Nat) : Bool := (v.field k).isSome
  if has 1 || has 4 || has 12 then .text
  else if let some t := v.field 8 then
    let unit (k : Nat) : Bool := ((t.field 2).bind (·.field k)).isSome
    if unit 2 then .tsMicros else if unit 1 then .tsMillis else if unit 3 then .tsNanos else .other "TIMESTAMP em unidade desconhecida"
  else if let some i := v.field 10 then
    match i.getNat 1, (i.field 2).bind Val.bool? with
    | some b, some s => .int b s
    | _, _ => .other "INTEGER incompleto"
  else if has 11 then .unknown
  else if let some d := v.field 5 then .decimal ((d.getNat 2).getD 0) ((d.getNat 1).getD 0)
  else if has 6 then .date
  else if let some t := v.field 7 then
    let unit (k : Nat) : Bool := ((t.field 2).bind (·.field k)).isSome
    if unit 2 then .timeMicros else if unit 3 then .timeNanos else .other s!"TIME em {unitName t}"
  else if has 2 then .other "MAP" else if has 3 then .other "LIST" else if has 13 then .other "BSON"
  else if has 14 then .other "UUID" else if has 15 then .other "FLOAT16"
  else .other "anotação desconhecida"
```

A anotação que vale: a nova, se houver; senão a antiga.

```lean
def Parquet.Leaf.annot (l : Parquet.Leaf) : Parquet.Annot :=
  match l.logical with
  | some v => logicalAnnot v
  | none => match l.conv with
    | some 5 => .decimal l.prec l.scale
    | some c => convAnnot c
    | none => .none
```

Tipo com que a coluna é lida. Lista de permissão: só os pares (tipo físico, anotação) em que o
valor lido é o valor gravado; em TIME de microssegundos, o mesmo valor em nanossegundos (`toNanos`). O resto
(DECIMAL de mais de 18 dígitos, TIME em milissegundos, …) é `none`, e o leitor recusa a
coluna em vez de devolver o número cru.

```lean
def Parquet.Leaf.dtype? (l : Parquet.Leaf) : Option DType :=
  match l.phys, l.annot with
  | 1, .decimal p s => if h : Decimal.Ok p s ∧ p ≤ 9 then some (.decimal p s h.1) else none
  | 2, .decimal p s | 7, .decimal p s => if h : Decimal.Ok p s then some (.decimal p s h) else none
  | 0, .none | 0, .unknown => some .bool
  | 1, .none | 1, .unknown => some .int32
  | 1, .int b s =>
    if b == 8 then some (if s then .int8 else .uint8)
    else if b == 16 then some (if s then .int16 else .uint16)
    else if s || b < 32 then some .int32 else if b == 32 then some .uint32 else none
  | 1, .date => some .date
  | 2, .none | 2, .unknown => some .int64
  | 2, .int b s => if s || b < 64 then some .int64 else if b == 64 then some .uint64 else none
  | 2, .tsMicros => some .timestamp
  | 2, .tsMillis => some .timestampMs
  | 2, .tsNanos => some .timestampNs
  | 2, .timeMicros | 2, .timeNanos => some .time
  | 4, .none | 4, .unknown => some .float32
  | 5, .none | 5, .unknown => some .float64
  | 6, .none | 6, .text | 6, .unknown => some .utf8
  | _, _ => none
```

O leitor sabe ler com o tipo `t` uma coluna de tipo `ft`? Inteiros de 8 e 16 bits também se leem como `int32`, sem perda.

```lean
def Parquet.readsAs (ft t : DType) : Bool := ft == t || (t == .int32 && ft matches .int8 | .int16 | .uint8 | .uint16)
```

Tipo da coluna no arquivo, para mensagens: `INT64 com DECIMAL(10, 2)`.

```lean
def Parquet.Leaf.typeName (l : Parquet.Leaf) : String :=
  physName l.phys ++ match l.annot with
    | .none => ""
    | .text => " com texto"
    | .int b s => s!" com inteiro {if s then "com" else "sem"} sinal de {b} bits"
    | .tsMillis => " com TIMESTAMP em milissegundos"
    | .tsMicros => " com TIMESTAMP em microssegundos"
    | .tsNanos => " com TIMESTAMP em nanossegundos"
    | .timeMicros => " com TIME em microssegundos"
    | .timeNanos => " com TIME em nanossegundos"
    | .date => " com DATE"
    | .decimal p s => s!" com DECIMAL({p}, {s})"
    | .unknown => " com tipo nulo"
    | .other n => s!" com {n}"
```

Estatísticas de um column chunk como estão no rodapé. Os campos antigos (`min`/`max`, 1 e 2)
são ignorados de propósito: a ordem deles não era definida. Interpretação por tipo em
`Tabulean.IO.ParquetScan`.

```lean
structure RawStats where
  nullCount : Option Int := none
  min : Option ByteArray := none     -- min_value (6)
  max : Option ByteArray := none     -- max_value (5)
  deriving Inhabited

structure ColMeta where
  name : String
  physType : Nat
  codec : Nat
  numValues : Nat
  dataPageOffset : Nat
  dictPageOffset : Option Nat
  totalCompressed : Nat
  stats : RawStats := {}

structure FileMeta where
  numRows : Nat
  leaves : Array Leaf
  rowGroups : Array (Nat × Array ColMeta)
```

Encoding que o leitor dá às páginas PLAIN de FIXED_LEN_BYTE_ARRAY: inteiros *big-endian*. Não cabe num cabeçalho de página, e por isso
não se confunde com a de um arquivo.

```lean
def Parquet.encBig : Nat := 2 ^ 64
```

O mesmo para BYTE_STREAM_SPLIT.

```lean
def Parquet.encBigSplit : Nat := 2 ^ 64 + 1
```

A encoding de uma página de dados, para o leitor.

```lean
def Parquet.pageEnc (phys enc : Nat) : Nat := if phys = 7 then (if enc = 0 then encBig else if enc = 9 then encBigSplit else enc) else enc
```

Os `n` valores de `b[s, e)` em 8 bytes, se `t` é decimal e o arquivo os guarda em 4 bytes (INT32) ou *big-endian*; senão, como vieram.
O tamanho diz se são 4 ou 8 bytes.

```lean
def Parquet.fullWidth (t : DType) (enc n : Nat) (b : ByteArray) (s e : Nat) :
  Except String (Nat × ByteArray × Nat × Nat) :=
  if enc < encBig then
    if t matches .decimal .. then
      if e - s < n * 8 ∧ e - s = n * 4 ∧ e ≤ b.size ∧ b.size < USize.size then .ok (0, IO.K.widen4 b s n, 0, n * 8) else .ok (enc, b, s, e)
    else .ok (enc, b, s, e)
  else if n = 0 then .ok (0, .empty, 0, 0)
  else
    let k := (e - s) / n
    if !(t matches .decimal ..) ∨ e - s ≠ n * k ∨ e > b.size ∨ b.size ≥ USize.size then .error "página DECIMAL com tamanho errado"
    else (if enc = encBig then IO.K.bigEndian b s n k else IO.K.bigEndian (IO.K.unsplitAny b s n k) 0 n k).map fun v => (0, v, 0, v.size)
```

Como um tipo de data e hora se escreve num schema.

```lean
def Parquet.stampName? : DType → Option String
  | .timestamp => some ".timestamp"
  | .timestampMs => some ".timestampMs"
  | .timestampNs => some ".timestampNs"
  | _ => none
```

O arquivo tem o tipo `ft` e o schema pede `t`. A leitura não converte: entre unidades de tempo, a mensagem diz que tipo usar.

```lean
def Parquet.wrongType (nm : String) (ft t : DType) : String :=
  match stampName? ft, stampName? t with
  | some f, some s => s!"column '{nm}': the file has {f} and the schema asks for {s}; use {f} in the schema, and cast after reading to change the unit"
  | _, _ => s!"coluna '{nm}': arquivo tem {repr ft}, schema pede {repr t}"
```

A coluna `nm : t` existe no arquivo, uma só vez, e o leitor sabe lê-la com o tipo `t`.

```lean
def Parquet.checkColumn (fm : Parquet.FileMeta) (nm : String) (t : DType) : Except String Parquet.Leaf := do
  let some leaf := fm.leaves.find? (·.name == nm) | throw s!"coluna '{nm}' não existe no arquivo"
  if fm.leaves.countP (·.name == nm) > 1 then throw s!"coluna '{nm}' aparece mais de uma vez no arquivo"
  if leaf.nested then throw s!"coluna '{nm}': colunas aninhadas não suportadas"
  if leaf.rep == 2 then throw s!"coluna '{nm}': REPEATED não suportado"
  let some ft := leaf.dtype? | throw s!"coluna '{nm}': tipo do arquivo ainda não suportado: {leaf.typeName}"
  if !readsAs ft t then throw (wrongType nm ft t)
  pure leaf
```

Microssegundos em nanossegundos. Um número que não é hora do dia continua a não ser: os que não cabem viram o maior ou o menor `Int64`.

```lean
def Parquet.microsToNanos (x : Int64) : Int64 :=
  if x < -9223372036854775 then Int64.minValue else if 9223372036854775 < x then Int64.maxValue else x * 1000
```

A coluna `nm` do arquivo é TIME em microssegundos?

```lean
def Parquet.isMicros (fm : Parquet.FileMeta) (nm : String) : Bool := (fm.leaves.find? (·.name == nm)).any (·.annot == .timeMicros)
```

Um valor lido, na unidade do tipo. Só muda `time`, e só se o arquivo o guarda em microssegundos.

```lean
def Parquet.nanosVal (micros : Bool) (t : DType) : t.Val → t.Val
  | .time, x => if micros then (⟨microsToNanos (Time.nanos x)⟩ : Time) else x
  | _, x => x
```

Dois vetores que guardam uma lista de pares.

```lean
def Chain.Rep {E : Type} {nl : Nat} (x : Array (Fin nl) × Array E) (l : List (Fin nl × E)) : Prop :=
  x.1.toList = l.map (·.1) ∧ x.2.toList = l.map (·.2)
```

Codecs que o escritor sabe usar (o leitor aceita também GZIP).

```lean
inductive Codec where
  | uncompressed | snappy | zstd
  deriving DecidableEq, Repr
```

Textos fora do layout Arrow (raro) viram offsets + bytes.

```lean
def Parquet.boxedToArrow (a : Array String) : ByteArray × ByteArray := Id.run do
  let mut offs := ByteArray.replicate (4 * (a.size + 1)) 0
  let mut data := ByteArray.empty
  for h : i in [0:a.size] do
    data := data ++ a[i].toUTF8
    offs := wr32 offs (4 * (i + 1)) data.size.toUInt32
  return (offs, data)
```

Concatenação dos pedaços.

```lean
def Parquet.joined : List ByteArray → ByteArray
  | [] => .empty
  | p :: ps => p ++ joined ps
```

`a ≤ b` na ordem das estatísticas (ver `statLt`).

```lean
def DType.statLe (t : DType) (a b : t.Val) : Bool := !t.ordLt b a
```

É NaN? (só floats)

```lean
def DType.isNaNV (t : DType) : t.Val → Bool
  | .float64, x => x.isNaN
  | .float32, x => x.isNaN
  | _, _ => false
```

O que se sabe de uma coluna num row group. `none` = desconhecido. `lo` e `hi` são limites dos
valores não nulos e não NaN; não precisam ocorrer na coluna.

```lean
structure ColStats (t : DType) where
  nulls : Option Nat := none
  lo : Option t.Val := none
  hi : Option t.Val := none
```

Estatísticas de todas as colunas de um schema.

```lean
def Parquet.StatsRow : Schema → Type
  | [] => Unit
  | (_, t) :: σ => ColStats t × StatsRow σ
```

Um row group visto pelo rodapé: número de linhas e estatísticas por coluna.

```lean
structure GroupStats (σ : Schema) where
  rows : Nat
  cols : StatsRow σ
```

Valor PLAIN de uma estatística; `none` se não tem exatamente a forma do tipo.

```lean
def Parquet.decodeStat (t : DType) (b : ByteArray) : Option t.Val := (raw t.layout).map t.ofRaw
where
  raw : (l : Layout) → Option l.Raw
  | .bit => if b.size == 1 then (match b.get! 0 with | 0 => some false | 1 => some true | _ => none) else none
  | .w8 => let x := rd32 b 0; if b.size == 4 && Tabulean.IO.wide8 t.prim.signed x.toUInt8 == x then some x.toUInt8 else none
  | .w16 => let x := rd32 b 0; if b.size == 4 && Tabulean.IO.wide16 t.prim.signed x.toUInt16 == x then some x.toUInt16 else none
  | .w32 => if b.size == 4 then some (rd32 b 0) else none
  | .w64 => if b.size == 8 then some (rd64 b 0) else none
  | .str => String.fromUTF8? b
```

A ordem em que o min/max da coluna foi calculado é a de `DType.statLe`? Lista de permissão:
anotação desconhecida conta como não.

```lean
def Parquet.Leaf.signedOrder (l : Parquet.Leaf) : Bool :=
  l.typeOrder && match l.phys with
  | 1 | 2 =>  -- INT32/INT64: DECIMAL, DATE, TIME_*, TIMESTAMP_*, INT_* e UINT_*: `dtype?` dá a cada um o tipo com a sua ordem
    (match l.conv with | none => true | some c => 5 ≤ c && c ≤ 18) &&
    (match l.logical with
      | none => true
      | some v => (v.field 5).isSome || (v.field 6).isSome || (v.field 7).isSome || (v.field 8).isSome ||
          (v.field 10).isSome)
  | 6 =>      -- BYTE_ARRAY: UTF8/STRING, ENUM, JSON, BSON
    (match l.conv with | none => true | some c => c == 0 || c == 4 || c == 19 || c == 20) &&
    (match l.logical with
      | none => true
      | some v => (v.field 1).isSome || (v.field 4).isSome || (v.field 12).isSome || (v.field 13).isSome)
  | 7 => (l.annot matches .decimal ..)   -- inteiros com sinal, também em FIXED_LEN_BYTE_ARRAY
  | 0 | 4 | 5 => l.conv.isNone && l.logical.isNone
  | _ => false
```

Min e max decodificados, ou nada se algum deles for suspeito.

```lean
def Parquet.statBounds (t : DType) (r : Parquet.RawStats) : Option t.Val × Option t.Val :=
  let lo := r.min.bind (decodeStat t)
  let hi := r.max.bind (decodeStat t)
  let bad (raw : Option ByteArray) (v : Option t.Val) : Bool := (raw.isSome && v.isNone) || v.any t.isNaNV
  let crossed := match lo, hi with
    | some a, some b => !t.statLe a b
    | _, _ => false
  if bad r.min lo || bad r.max hi || crossed then (none, none) else (lo, hi)
```

Os limites de um decimal em 8 bytes (`fullWidth`); os dos outros tipos, como estão no arquivo. O que não se entende vira um valor vazio, que
`statBounds` recusa.

```lean
def Parquet.fullStats (t : DType) (phys : Nat) (r : Parquet.RawStats) : Parquet.RawStats :=
  let full (b : ByteArray) : ByteArray := match fullWidth t (pageEnc phys 0) 1 b 0 b.size with
    | .ok (_, v, _, _) => v
    | .error _ => .empty
  if t matches .decimal .. then { r with min := r.min.map full, max := r.max.map full } else r
```

Estatísticas da coluna `nm : t` num row group; tudo `none` se a coluna não bate com o arquivo.

```lean
def Parquet.colStats (fm : Parquet.FileMeta) (rg : Nat × Array Parquet.ColMeta) (nm : String)
  (t : DType) : Parquet.ColStats t :=
  match checkColumn fm nm t, rg.2.find? (·.name == nm) with
  | .ok leaf, some cm =>
    let nulls := if leaf.rep == 0 then some 0 else
      cm.stats.nullCount.bind fun k => if 0 ≤ k && k ≤ rg.1 then some k.toNat else none
    let (lo, hi) := if leaf.signedOrder then statBounds t (fullStats t cm.physType cm.stats) else (none, none)
    let nanos := nanosVal (isMicros fm nm) t
    { nulls, lo := lo.map nanos, hi := hi.map nanos }
  | _, _ => {}

def Parquet.statsRow (fm : Parquet.FileMeta) (rg : Nat × Array Parquet.ColMeta) (σ : Schema) :
  Parquet.StatsRow σ
  | [] => ()
  | (nm, t) :: σ => (colStats fm rg nm t, statsRow fm rg σ)
```

`s` descreve a coluna `vs`: a contagem de nulos, se conhecida, é exata, e os valores que não são
NaN ficam dentro dos limites conhecidos.

```lean
structure ColStats.Sound {t : DType} (s : ColStats t) (vs : List (Option t.Val)) : Prop where
  nulls : ∀ k, s.nulls = some k → vs.countP (·.isNone) = k
  lo : ∀ l, s.lo = some l → ∀ v, some v ∈ vs → t.isNaNV v = false → t.statLe l v = true
  hi : ∀ h, s.hi = some h → ∀ v, some v ∈ vs → t.isNaNV v = false → t.statLe v h = true
```

As estatísticas de todas as colunas descrevem as linhas `rows`.

```lean
def Parquet.StatsRow.Sound {σ : Schema} : Parquet.StatsRow σ → List (Row σ) → Prop
  | [], _, _ => True
  | _ :: _, s, rows => ColStats.Sound s.1 (rows.map (·.1)) ∧ StatsRow.Sound s.2 (rows.map (·.2))
```

`keep` só manda pular blocos em que **nenhuma** linha satisfaz `p`, seja qual for o bloco
compatível com as estatísticas. É uma propriedade de `keep` e `p`, sem arquivo nenhum.

```lean
def Parquet.Safe {σ : Schema} (keep : Parquet.GroupStats σ → Bool) (p : Row σ → Bool) : Prop :=
  ∀ (g : GroupStats σ) (rows : List (Row σ)), g.rows = rows.length → g.cols.Sound rows → keep g = false →
    ∀ r ∈ rows, p r = false
```

Linhas de uma leitura em pedaços, em ordem.

```lean
def Parquet.chunkRows {σ : Schema} (dfs : Array (DataFrame σ)) : List (Row σ) := dfs.toList.flatMap (·.toRows)
```

**Hipótese sobre o arquivo**: as estatísticas do rodapé de cada row group descrevem as linhas
que o leitor obtém dele (`dfs`, da leitura completa). Verdadeira se quem gravou o arquivo calculou
as estatísticas direito; conferível com `statsCheck`.

```lean
def Parquet.StatsSound (σ : Schema) (bs : ByteArray) (dfs : Array (DataFrame σ)) : Prop :=
  ∀ fm, readFooter bs = .ok fm → ∀ x ∈ fm.rowGroups.toList.zip dfs.toList,
    (statsRow fm x.1 σ).Sound x.2.toRows
```

As linhas de uma página têm no máximo 512 MiB de texto.

```lean
def Parquet.PageText (o : Parquet.WriteOpts) (offs : ByteArray) (n : Nat) : Prop :=
  ∀ s e, s ≤ e → e ≤ n → e ≤ s + max 8 (o.pageRows / 8 * 8) → offAt offs e - offAt offs s ≤ 2 ^ 29
```

Offsets e bytes gravados de uma coluna de texto.

```lean
def Parquet.textBufs {n : Nat} (s : StrBuf n) : ByteArray × ByteArray :=
  match s.text? with
  | some b => (b.offsets.bytes, b.data)
  | none => boxedToArrow (Array.ofFn s.load)
```

O que a ida e volta supõe de uma coluna de texto: offsets em ordem e dentro dos dados, UTF-8 válido nas linhas não nulas,
menos de 2 GiB de texto na coluna e no máximo 512 MiB em cada página de linhas. Fora do layout Arrow (`boxed`), os offsets são do escritor.

```lean
structure TextOK (o : WriteOpts) {n : Nat} (c : Column .utf8 n) : Prop where
  arrow : ∀ b, StrBuf.text? c.data = some b → (∀ i < n, offAt b.offsets.bytes i ≤ offAt b.offsets.bytes (i + 1)) ∧
    offAt b.offsets.bytes n ≤ b.data.size ∧ b.data.size < USize.size ∧ offAt b.offsets.bytes n < 2 ^ 31 ∧
    ∀ i : Fin n, c.validAt i = true → (b.data.extract (b.start i) (b.stop i)).IsValidUTF8
  boxed : StrBuf.text? c.data = none → (joined ((List.ofFn (StrBuf.load c.data)).map (·.toUTF8))).size < 2 ^ 31
  page : PageText o (textBufs c.data).1 n

class Upsert1WF {σ : Schema} {nm : String} {t : DType} {ρ : Schema} (U : Upsert1 σ nm t ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {c : Column t n}, EachCol ColWF cs → ColWF t n c → EachCol ColWF (U.cols cs c)

class UpsertWF {σ τ ρ : Schema} (U : Upsert σ τ ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n}, EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (U.cols cs ds)

class RenameWF {σ : Schema} {old new : String} {ρ : Schema} (R : Rename σ old new ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (R.cols cs)

class DropColWF {σ : Schema} {nm : String} {ρ : Schema} (D : DropCol σ nm ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

class DropColsWF {σ : Schema} {nms : List String} {ρ : Schema} (D : DropCols σ nms ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

class DropOnWF {τ : Schema} {K : Type} {on : K} {τ₁ : Schema} (D : DropOn τ on τ₁) : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

class ProjectWF {σ : Schema} {ks : List String} {κ : Schema} (P : Project σ ks κ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (P.cols cs)

class SAppendWF {σ τ ρ : Schema} (A : SAppend σ τ ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n}, EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (A.cols cs ds)

class SuffixedWF {σ τ τ' : Schema} (S : Suffixed σ τ τ') : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (S.cols cs)

class UnpivotOnWF {σ : Schema} {on : List String} {u : DType} (U : UnpivotOn σ on u) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → ∀ c ∈ U.cols cs, ColWF u n c.2

class DropLeftWF {σ : Schema} {K : Type} {on : K} {σ₁ : Schema} (D : DropLeft σ on σ₁) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

class SuffixedByWF {σ τ : Schema} {suffix : String} {τ' : Schema} (S : SuffixedBy σ τ suffix τ') : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (S.cols cs)

class CoalesceOnWF {σ τ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} (C : CoalesceOn σ τ a b) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n} (h), EachCol ColWF cs → EachCol ColWF (C.cols cs ds h)

class CoalesceKeysWF {σ τ : Schema} {K : Type} {on : K} (C : CoalesceKeys σ τ on) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n} (h), EachCol ColWF cs → EachCol ColWF (C.cols cs ds h)

class JoinShapeWF {σ τ : Schema} {K : Type} {on : K} {how : JoinStrategy} {co : Option Bool} {suffix : String} {ρ : Schema}
    (O : JoinShape σ τ on how co suffix ρ) : Prop where
  left : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (O.left cs)
  right : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (O.right cs)
  cols : ∀ {n : Nat} {cs : Cols O.σ₁ n} {ds : Cols O.τ₁ n} (h), EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (O.cols cs ds h)
```

O kernel da janela, se houver um, dá colunas bem formadas. Vale para as janelas da API (`winWF_shift`, `winWF_over`,
`winWF_other`).

```lean
def Parquet.WinWF {σ : Schema} {u : DType} (w : WinExpr σ u) : Prop :=
  ∀ K, w.kern = some K → ∀ {n : Nat} (c : Unit → Column w.t n) p h T out, ColWF w.t n (c ()) → K.run c p h T = some out → ColWF u n out
```

`WinWF` para uma lista de janelas.

```lean
def Parquet.WinsWF {σ τ : Schema} : Wins σ τ → Prop
  | [], .nil => True
  | _ :: _, .cons _ w ws => WinWF w ∧ ExprWF w.e ∧ WinsWF ws
```

Toda origem do plano é bem formada, e as expressões são da API.

```lean
def Parquet.PlanWF {σ : Schema} : Plan σ → Prop
  | _, .scan df => DfWF df
  | _, .filter p _ | _, .sort p _ | _, .slice p _ _ => PlanWF p
  | _, .select p es => PlanWF p ∧ ExprsWF es
  | _, .withCols p es U => PlanWF p ∧ ExprsWF es ∧ UpsertWF U
  | _, .groupAgg p _ _ A => PlanWF p ∧ SAppendWF A
  | _, .agg p _ => PlanWF p
```

