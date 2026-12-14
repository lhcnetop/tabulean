# API: o que enriquecer além do polars

10/dez/2026, com o estado atualizado em 14/dez/2026. A decisão de seguir o modelo do polars está em [API-decisao.md](API-decisao.md). Este documento lista o que falta e o que vale acrescentar, em ordem de prioridade.

## 1. Ligar a API aos kernels rápidos (prioridade alta)

A API começou como **especificação executável**. Já foram ligados a caminhos rápidos, cada um com a prova de que o resultado não muda:
- `group_by(k).agg(...)` com qualquer número de chaves e só `len`, `count`, `null_count`, `sum`, `min`, `max` e `mean` de `float64`: kernel paralelo `groupAgg` (`toRows_agg`). Uma chave de textos de até 7 bytes vira inteiro;
- no mesmo `agg` e como janela, `first`, `last`, `n_unique`, `std`, `median`, `quantile`, `mean` de inteiros, e `min` e `max` de texto e `float32`: um cálculo por grupo, sem listas (`PerGroup.run`);
- `agg` no frame todo: redução por blocos de cada coluna (`toRows_agg'`);
- `join`, `joinWith`, `fullJoin`, `semiJoin` e `antiJoin`: tabela hash (`toRows_join` e os outros);
- `sort`: radix em paralelo, com a permutação conferida (`toRows_sort`);
- `unique` e `valueCounts`: hash em paralelo (`toRows_unique`, `toRows_valueCounts`);
- `concat`, `vstack` e `unpivot`: cópia dos buffers em bloco (`toRows_concat`, `toRows_vstack`, `toRows_unpivot`);
- `topK` e `bottomK`: só ordenam as linhas que passam por um corte tirado de uma amostra (`toRows_topK`).

`filterE`, `select` e `withColumns` avaliam cada expressão por coluna, em blocos paralelos (`get_evalColT`), que leem as colunas de entrada sem copiá-las. `isIn`, `abs`, `clip` e `round` também têm um laço por tipo. As funções de `.str` leem os bytes, e as de `.dt` usam inteiros de 64 bits.

**O que falta**, do mais lento para o menos em relação ao polars. É a medição final da v0.1, com 3 milhões de linhas e 16 threads ([tabela](desempenho.md)). `rank` com `over`, filtro por igualdade de texto, contas de inteiros e `sort` melhoraram depois dela; falta medir tudo junto:
- `shift` e `diff` sem `over`: 13 e 17 ms, contra 1 ms ou menos (46 e 17 vezes). O `diff` copia a coluna deslocada antes da conta (#99);
- `rollingMax` com janelas grandes: 24 vezes com 100 linhas e seis com 7, porque cada linha percorre a janela dela (#102). `rollingSum` empata com 7 linhas e leva cinco vezes com 100. `rollingMin` não foi medido;
- `min` e `max` de `float32` no frame todo: nove vezes (1,7 ms contra 0,2). O de texto, cinco vezes e meia (#104);
- `semiJoin` por texto com `nullsEqual`: oito vezes (#103). `antiJoin` não foi medido;
- `rank` com `over`, filtro por igualdade de texto e `unpivot`: de cinco a seis vezes;
- `rank` sem `over`, `abs`, `ceil`, `forwardFill`, `cumMax`, `str.head` com acentos, `group_by` e `sort` por texto, `quantile` no `agg`, e as janelas `shift`, `nUnique` e `median` com `over`: de três a quatro vezes e meia;
- `withColumns` com uma conta, `nUnique` no `agg`, `group_by` de duas chaves e `unique`: de duas a três vezes;
- leitura de Parquet, `filterE` com números, `agg` no frame todo, `clip`, `sort` por número, `crossJoin` e `join` com a tabela de zonas: de 1,2 a duas vezes.

**Com uma thread** a distância costuma ser maior: 191 vezes em `rollingMax` de 100 linhas, 38 em `rollingSum` de 100, 29 em `rollingMax` de 7, e de dez a dezessete em contas simples, `abs`, `ceil`, filtro por texto, `rank` com `over`, e `quantile` e `median` por grupo.

**O que piorou com uma thread** (`LEAN_NUM_THREADS=1` e `threads` no padrão):
- Até o PR #90, a conta simples de `withColumns` ficou 25% mais lenta, pelo custo de cortar e juntar os blocos (#80). Depois, o #96 e o #101 reduziram as perdas. Pelos números deles, a conta ainda leva de 5% a 15% mais que numa passada só, e o `filterE` e a permutação do `sort` empatam. Não repetimos a comparação com o caminho em série.
- Do PR #90 até a v0.1, em cinco rodadas intercaladas, só o `group_by` de uma chave `int64` piorou além da variação: de 25,7 para 28,0 ms (9%). A causa não foi investigada.

Dois atalhos possíveis no plano lazy: `filter(p).agg(sum/count/mean)` pelo kernel `cntSumWhere`, e `sort(e).head(k)` pelo `sortHead` do `topK`, já provado (`toRows_sortHead`).

**Questão de semântica a decidir.** Para trocar a referência pelo kernel com `@[csimp]`, é preciso uma prova `rápido = referência`. Em `Int64` e nas contagens isso é viável. Já a soma de `Float` do kernel é feita **em blocos** (como no polars, que também não soma em ordem sequencial), enquanto a especificação da API soma sequencialmente. Há três caminhos:
1. A especificação da API passa a usar a soma em blocos (`sumF64Spec`), que é determinística e independente do número de threads. Os teoremas de `Int64` não mudam. **Adotado em 10/dez** (`blockSumF` em `Tabulean/Api/Agg.lean`; `mem-check` confere API = `groupAgg`/`sumF64` bit a bit). `groupAgg = spec` está provado (`build_spec`) e a troca foi feita sem `@[csimp]`: `agg` escolhe o caminho e `toRows_agg` garante as mesmas linhas.
2. Manter a especificação sequencial e oferecer o kernel como `aggFast`, só com teste diferencial.
3. Somas exatas de `Float` (acumulador de Kahan/Neumaier ou soma exata): mais lentas e ainda sem igualdade bit a bit com o polars.

## 2. Leitura preguiçosa com pushdown (prioridade alta)

**Feito:** `scanParquet σ path` começa um plano num arquivo. `collectIO` lê só as colunas usadas e pula row groups pelas estatísticas, com prova (`ScanPlan.exec_spec`). Falta a leitura em pedaços dentro do plano.

A proposta era esta, com reescritas provadas sobre `denote`:
- **projeção:** ler só as colunas usadas, o que já ganha Q0 → Q0s no benchmark (3×);
- **filtro com estatísticas:** pular row groups cujo min/max não satisfaz o filtro. O leitor já faz isso quando chamado direto;
- **leitura em pedaços** (já feita, `readChunks`), alimentando os kernels por row group sem concatenar.

A regra do otimizador fica provada contra a semântica de `scanParquet` = "ler tudo e depois filtrar".

## 3. Diferenciais que só o Lean dá (prioridade média-alta)

1. **Schema lido do arquivo em tempo de compilação.** Por exemplo, `abbrev Taxi := parquet_schema% "data/taxi.parquet"`. O elaborador lê o footer e produz o `Schema`. **Feito** (`Tabulean/ParquetSchema.lean`).
2. **Contratos de dados como tipos.** Por exemplo, `Contract σ := [notNull "fare", between "fare" 0 1000, unique "id", subset "zone" zones "id"]`. `check` roda uma vez e devolve `Checked df contract`, e a evidência entra nos teoremas: "o left join preserva o número de linhas" já exige `KeyUnique`. É o pandera/great_expectations do Python, mas com consequência lógica. `AllRows`/`Checked` já são a base.
3. **Hipóteses sobre os dados, em dois sentidos:**
   - *lógicas*: uma proposição decidível sobre as linhas, checada em runtime, vira evidência. Ex.: "toda corrida com `fare > 0` tem `trip_distance ≥ 0`". Isso já é possível com `Checked.expr?`; falta um açúcar `hypothesis!` com relatório de contraexemplos (primeiras k linhas que violam);
   - *estatísticas*: teste t, qui-quadrado, KS e intervalos bootstrap sobre colunas ou grupos. O polars não tem; no Python isso fica no scipy. Aqui a numérica é documentada e os testes são diferenciais contra o scipy.
4. **`explain` com justificativa.** O plano otimizado diz qual regra foi aplicada, e cada regra tem um teorema com nome.

## 4. Lacunas de paridade com o polars (prioridade média)

**Feito:** `.str` (`lenChars`, `lenBytes`, `contains`, `startsWith`, `endsWith`, `slice`, `head`, `tail`, `stripChars` e afins, `replace`, `replaceAll`, `toLowercase`, `toUppercase`); `.dt` (de `year` a `microsecond`, `quarter`, `ordinalDay`, `weekday`, `truncate`); `dropNulls`, `withRowIndex`, `isIn`, `isBetween` com `closed`, `fillNull` e `fillNan`; `round`, `ceil`, `sign` e afins; `concat` e `unpivot`; `topK` e `bottomK`; `shift`, `diff`, `pctChange`, `cumSum`, `cumMax`, `cumMin`, `cumCount`, `forwardFill`, `backwardFill`, as janelas rolantes, `rank` e `over`; `median` e `quantile`; os joins `right`, `full` e `cross`, por uma ou várias chaves; `writeParquet`.

Falta:
- expressões regulares, `split` e a conversão entre texto e data;
- `var`, `unique` por algumas colunas, `sample`;
- join `asof`; `pivot`;
- leitura e escrita de CSV.

A lista completa, com prioridades, está em [interfaces.md](interfaces.md#o-que-falta-do-polars).

## Ordem sugerida

1. O que falta nos itens 1 e 2: a API se aproxima do desempenho dos kernels.
2. Item 3.2.
3. O que falta no item 4: `var`, `unique` por algumas colunas e CSV primeiro.
4. Testes estatísticos (3.3).
