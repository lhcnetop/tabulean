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

**O que falta**, do mais lento para o menos em relação ao polars. É a medição da `main` em 14/12/2026, com 3 milhões de linhas e 16 threads ([tabela](desempenho.md)):
- `shift` sem `over`: 13 vezes, mas são 2,9 ms contra 0,2;
- `unpivot`, `min` e `max` de texto no frame todo, `abs` e `ceil`: de quatro vezes e meia a seis;
- `group_by` por texto, `forwardFill`, `cumMax`, `diff`, `rank`, `quantile` no `agg`, `str.head` com acentos, e `shift`, `nUnique` e `median` com `over`: de três a quatro vezes;
- `sort` e filtro por texto, `group_by` de duas chaves, `nUnique` no `agg`, `rollingMax` de 7 linhas e `withColumns` com uma conta: de duas a três vezes.

**Com uma thread** a distância costuma ser maior: 26 vezes em `shift` sem `over`, e de dez a dezessete em contas simples, `ceil`, `rollingMax` de 7 linhas, e `quantile` e `median` por grupo.

**O que piorou com uma thread** (`LEAN_NUM_THREADS=1` e `threads` no padrão):
- A conta simples de `withColumns` leva de 5% a 15% mais que numa passada só, pelo custo de cortar e juntar os blocos (#80, reduzido no #96 e no #101).
- Desde a v0.1, `sort` por `float64` piorou de 7% a 13% e `filterE` com `isIn`, de 5% a 6%, porque as linhas de cada coluna são copiadas em blocos (#119). `rank` piorou de 3% a 6%, sem causa confirmada.
- A piora de 9% do `group_by` de uma chave `int64`, medida na v0.1, vem do lugar do código no executável, e não da biblioteca: com os laços alinhados em 64 bytes, as versões empatam.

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
