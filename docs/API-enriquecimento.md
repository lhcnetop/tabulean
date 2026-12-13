# API: o que enriquecer além do polars

10/dez/2026. A decisão de seguir o modelo do polars está em [API-decisao.md](API-decisao.md). Este documento lista o que falta e o que vale acrescentar, em ordem de prioridade.

## 1. Ligar a API aos kernels rápidos (prioridade alta)

Hoje a API (`Tabulean/Api`) é a **especificação executável**. `filterE`, `select` e `withColumns` já são vetorizados. `group_by().agg()` passou a usar o kernel provado em 13/dez/2026 (`Tabulean/Api/AggFast.lean`). Mas `join` e `unique` ainda montam listas de linhas. No benchmark, os kernels de `Tabulean/Compute` (`groupAgg`, `cntSumWhere`, `topKF64`, hash join) ficam no nível do duckdb. Falta a ponte.

**Proposta.** A API escolhe o kernel rápido quando a forma da consulta permite e cai na referência no resto:
- **feito:** `group_by(k).agg(len, count, null_count, sum e mean de float64)` com uma chave de largura fixa vai para `groupAgg`; o resto vai para grupos por hash. Falta levar ao kernel `sum` de inteiros, `min`, `max`, várias chaves e `utf8`;
- `filter(p).agg(sum/count/mean)` vai para `cntSumWhere`;
- `sort(e).head(k)` vai para `topK`.

**Questão de semântica a decidir.** Para trocar a referência pelo kernel com `@[csimp]`, é preciso uma prova `rápido = referência`. Em `Int64` e nas contagens isso é viável. Já a soma de `Float` do kernel é feita **em blocos** (como no polars, que também não soma em ordem sequencial), enquanto a especificação da API soma sequencialmente. Há três caminhos:
1. A especificação da API passa a usar a soma em blocos (`sumF64Spec`), que é determinística e independente do número de threads. Os teoremas de `Int64` não mudam. **Adotado em 10/dez** (`blockSumF` em `Tabulean/Api/Agg.lean`; `mem-check` confere API = `groupAgg`/`sumF64` bit a bit). `groupAgg = spec` está provado (`build_spec`) e a troca foi feita sem `@[csimp]`: `agg` escolhe o caminho e `toRows_agg` garante as mesmas linhas.
2. Manter a especificação sequencial e oferecer o kernel como `aggFast`, só com teste diferencial.
3. Somas exatas de `Float` (acumulador de Kahan/Neumaier ou soma exata): mais lentas e ainda sem igualdade bit a bit com o polars.

## 2. Leitura preguiçosa com pushdown (prioridade alta)

Hoje o `Plan σ` começa de um `DataFrame` já em memória. A proposta é acrescentar uma origem `scanParquet σ path` ao plano, com reescritas provadas sobre `denote`:
- **projeção:** ler só as colunas usadas, o que já ganha Q0 → Q0s no benchmark (3×);
- **filtro com estatísticas:** pular row groups cujo min/max não satisfaz o filtro. O leitor já tem as estatísticas que o escritor grava; falta lê-las no footer;
- **leitura em pedaços** (já feita, `readChunks`), alimentando os kernels por row group sem concatenar.

A regra do otimizador fica provada contra a semântica de `scanParquet` = "ler tudo e depois filtrar".

## 3. Diferenciais que só o Lean dá (prioridade média-alta)

1. **Schema lido do arquivo em tempo de compilação.** Por exemplo, `abbrev Taxi := parquet_schema% "data/taxi.parquet"`. O elaborador lê o footer e produz o `Schema`. Hoje é preciso escrever as 19 colunas à mão (ou copiar de `Parquet.schemaOf`). Custo baixo.
2. **Contratos de dados como tipos.** Por exemplo, `Contract σ := [notNull "fare", between "fare" 0 1000, unique "id", subset "zone" zones "id"]`. `check` roda uma vez e devolve `Checked df contract`, e a evidência entra nos teoremas: "o left join preserva o número de linhas" já exige `KeyUnique`. É o pandera/great_expectations do Python, mas com consequência lógica. `AllRows`/`Checked` já são a base.
3. **Hipóteses sobre os dados, em dois sentidos:**
   - *lógicas*: uma proposição decidível sobre as linhas, checada em runtime, vira evidência. Ex.: "toda corrida com `fare > 0` tem `trip_distance ≥ 0`". Isso já é possível com `Checked.expr?`; falta um açúcar `hypothesis!` com relatório de contraexemplos (primeiras k linhas que violam);
   - *estatísticas*: teste t, qui-quadrado, KS e intervalos bootstrap sobre colunas ou grupos. O polars não tem; no Python isso fica no scipy. Aqui a numérica é documentada e os testes são diferenciais contra o scipy.
4. **`explain` com justificativa.** O plano otimizado diz qual regra foi aplicada, e cada regra tem um teorema com nome.

## 4. Lacunas de paridade com o polars (prioridade média)

Estas são as lacunas do mapa de nomes, agora destravadas porque `utf8` e `timestamp` já existem no leitor:
- `.str.*`: `len_bytes`, `contains`, `starts_with`, `to_lowercase`, `slice`;
- `.dt.*`: `year`, `month`, `day`, `hour`, `weekday`, `truncate`;
- `is_in`, `fill_null`, `drop_nulls` em todas as colunas, `with_row_index`;
- `concat` vertical. É a mesma operação de juntar os pedaços de `readChunks`, com o teorema `toRows (concat a b) = toRows a ++ toRows b`;
- janelas: `over`, `cum_sum`, `shift`, `rank`;
- `quantile`/`median`, `top_k`/`bottom_k` (o kernel já existe), `sample`;
- joins `outer`, `cross` e `asof`; `pivot`/`unpivot`;
- `write_parquet` exposto na API (o escritor já existe).

## Ordem sugerida

1. Item 1 (com a decisão 1.1) e o item 2: a API fica no desempenho do benchmark.
2. Itens 3.1 e 3.2: baratos e únicos.
3. `.str`/`.dt`, `concat` e janelas.
4. Testes estatísticos (3.3).
