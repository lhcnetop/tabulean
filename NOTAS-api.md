# Notas da frente "API de dataframes" (branch `api`)

10/dez/2026. A decisão de modelo está em [docs/API-decisao.md](docs/API-decisao.md) e os nomes propostos em [docs/nomes.md](docs/nomes.md).

**Resumo:** seguimos um modelo **polars-like tipado**. Ele tem:
- expressões `Expr σ t` com denotação;
- verbos eager com especificação em listas;
- um `LazyFrame` mínimo com otimizador provado;
- dados checados com propagação de evidência.

Status:
- Sem `sorry`.
- `#print axioms` dos teoremas principais dá só `propext`, `Classical.choice` e `Quot.sound` (veja a saída de `lake build api-teoremas`).
- Teste diferencial: **20/20 consultas iguais ao polars 2.2.0**.

```
lake build                                   # lib (inclui Tabulean.Api)
python -I scripts/gen_taxi.py                # testdata/taxi.parquet, zones.parquet
lake build api-tests && .lake/build/bin/api-tests testdata/taxi.parquet testdata/zones.parquet > out.txt
python -I scripts/api_diff.py out.txt        # compara com o polars
lake build api-teoremas && .lake/build/bin/api-teoremas testdata/taxi.parquet testdata/zones.parquet
.lake/build/bin/api-tests --bench            # tempos das versões de referência
```

## Arquivos (todos novos; nada das outras frentes foi editado)

| Arquivo | Conteúdo |
|---|---|
| `Tabulean/Api/Core.lean` | Define `Idx σ t` (posição tipada de coluna), `HasIdx` (nome → posição, em compilação), `Row.canon/nulls/beq/append`, `Cols.ofRowFn`, `DataFrame.ofRowFn/ofRows` (materializa linhas) e `DataFrame.as` (normaliza schema). |
| `Tabulean/Api/Expr.lean` | Classes `NumT`, `IntT`, `OrdT`, `CastT`, `LitT`; a árvore `Expr`; `eval`, `evalFn` (uma linha, lida das colunas), `evalCol` (a coluna inteira, um laço por operação, com `Compute/VecOps.lean` e, para comparar textos, `Compute/TextCmp.lean`); `lower` (transporte entre schemas); construtores e operadores; `Exprs` (saídas nomeadas). |
| `Tabulean/Api/Syntax.lean` | Elaborador de `col "x"`, que adia até o schema ser conhecido e dá erro com sugestão; `inSchema%`/`binSchema%`; comparações `==. !=. <. <=. >. >=.`; `when … then … otherwise`; `sel![…]`/`aggs![…]`. |
| `Tabulean/Api/Schema.lean` | Schemas de saída calculados por instâncias: `Upsert1`/`Upsert` (with_columns), `Rename`, `DropCol(s)`, `Project` (select por nomes, chaves), `SAppend`. |
| `Tabulean/Api/Verbs.lean` | `select`, `withColumns`, `filterE`, `slice`/`head'`/`tail`, `sort` multi-chave, `rename`, `drop(Many)`, `selectCols`, `shape`, `eval`. |
| `Tabulean/Api/Agg.lean` | `AggExpr` (sum, mean, std, min, max, count, null_count, n_unique, first, last, median, quantile, `len`), `Aggs`, `groupList`, `GroupBy.agg`, `DataFrame.agg`, `unique`, `valueCounts`, `nullCounts`, `describe`/`describeStats`. |
| `Tabulean/Api/JoinKeys.lean` | `JoinOn` e `DropOn`: as chaves de um join, `"id"`, `["a", "b"]` ou `leftRight "a" "k"`, com a execução de cada caso e sua prova. |
| `Tabulean/Api/Join.lean` | `join` inner/left, `semiJoin`, `antiJoin`, `KeyUnique` (decidível com `LawfulBEq`). |
| `Tabulean/Api/JoinFull.lean` | `fullJoin` e `crossJoin`. |
| `Tabulean/Api/JoinWith.lean` | `joinWith`: `how` (inclusive `.right` e `.full`), `suffix`, `nullsEqual` e `coalesce`. `Api/JoinNulls.lean` tem os pares em que nulo casa com nulo. |
| `Tabulean/Api/JoinSemi.lean` | `semiJoin` e `antiJoin` com `(nullsEqual := true)`. |
| `Tabulean/Api/JoinOne.lean` | O caminho do `join` em que cada linha da esquerda tem no máximo um par: sem lista de pares, e a esquerda sai sem cópia (`toRows_joinOne`). |
| `Tabulean/Api/TopK.lean` | `topK` e `bottomK`, com `key (col "x") (reverse := true)`. |
| `Tabulean/Api/Unpivot.lean` | `unpivot`: colunas do mesmo tipo viram linhas. |
| `Tabulean/Api/ExprNum.lean` | `ceil`, `truncate`, `sign`, `cbrt`, `isFinite`, `isInfinite`, `isNotNan`, `fillNan`. `round` e os seus modos estão em `Compute/Round.lean`. |
| `Tabulean/Api/StrCut.lean`, `StrReplace.lean`, `Upper.lean` | O resto de `.str`: `stripChars` e afins, `head`, `tail`, `replace`, `replaceAll` e as tabelas de `toUppercase`. |
| `Tabulean/Api/DtParts.lean` | `.dt.minute`, `second`, `millisecond`, `microsecond`, `quarter` e `ordinalDay`. |
| `Tabulean/Api/WindowScan.lean`, `WindowRoll.lean` | As janelas `diff`, `pctChange`, `cumMax`, `cumMin`, `cumCount`, `forwardFill`, `backwardFill` e as rolantes. |
| `Tabulean/Api/Lazy.lean` | `Plan σ`, `denote`, `collect`, `pushFilter`, `optimize`, `run`, `explain`. |
| `Tabulean/Api/Checked.lean` | `AllRows`, `Checked`, `Checked.allRows?/expr?/keyUnique?`, lemas de propagação. |
| `Tests/Api.lean` | Exe `api-tests`: 20 consultas no formato canônico e `--bench`. |
| `Tests/ApiTeoremas.lean` | Exe `api-teoremas`: teoremas sobre um pipeline NY-taxi e um dado checado de ponta a ponta. |
| `scripts/gen_taxi.py`, `scripts/api_diff.py` | Geração de dados e comparação com o polars. |

Fora dos arquivos novos, mudei só `Tabulean.lean` (`import Tabulean.Api`) e `lakefile.lean` (dois `lean_exe`).

## Como fica o código

```lean
let d := df.withColumns sel![
    total := col "fare_amount" + col "tip_amount",
    tip_pct := col "tip_amount" / col "fare_amount",
    cat := when col "fare_amount" >. 50.0 then lit (2 : Int64) otherwise lit (0 : Int64)]
  |>.filterE (col "passenger_count" >=. 2 &&& (col "store_and_fwd").isNotNull)
  |>.sort [desc (col "total"), asc (col "VendorID")]
let porZona := (df.groupBy ["PULocationID"]).agg aggs![
    s := (col "fare_amount").sum, n := len, nv := (col "VendorID").nUnique]
let j := df.join zones "PULocationID" (how := .left)
let plano := df.lazy |>.withColumns sel![…] |>.filter (col "fare_amount" >. 30.0) |>.head 10
plano.run          -- otimizado; plano.explain mostra o plano
```

Um nome de coluna errado não compila, e a mensagem sugere o nome certo:

```
coluna "fair" não existe no schema.
Colunas disponíveis: [fare, pc, ok]
Você quis dizer "fare"?
```

## Decisões de projeto

1. **Expressões guardam posições (`Idx`), não nomes.** O nome é resolvido em compilação por `HasIdx`. As reescritas do otimizador movem expressões entre schemas, e as provas delas são induções simples sobre `Idx` que não exigem nomes únicos. Com instâncias de `HasCol` isso não daria: duas instâncias para o mesmo nome não são intercambiáveis.
2. **Schemas de saída calculados por resolução de instâncias.** Essas classes (`Upsert`, `Rename`, `DropCol`, `Project`, `SAppend`) carregam a operação física, a operação em linhas e o lema que as liga. A resolução de instâncias não reduz funções recursivas sobre `String`, mas unifica literais. O resultado é sempre uma lista literal, e `col "x"` continua funcionando depois da operação. Limitação: schemas da forma `σ ++ τ`, vindos do `withColumn` antigo, só funcionam com `HasIdx`, não com `Upsert`/`Rename`… Use `df.as [...]` para normalizar (prova por `rfl`).
3. **Denotação e materialização (`canon`).** Quando a API foi escrita, `Float.ofBits ∘ Float.toBits` não era provadamente a identidade no Lean. Então toda coluna *calculada* tem a semântica `(eval e r).map DType.canon`. Com o modelo lógico de `Float` da nightly atual, `DType.canon_id` (`Tabulean/Proof/FloatKey.lean`) prova que `canon` é a identidade em todos os tipos; ele ainda aparece nos enunciados, mas pode ser reescrito. `evalM` formaliza isso. Colunas que só passam adiante (`col`) não são copiadas e não sofrem `canon`, e é isso que permite provar o pushdown através de `select`. Em `int`/`bool`, `canon` é `rfl`.
4. **Avaliação por coluna.** `evalCol` calcula a árvore da folha para a raiz, uma coluna por nó, e `evalColT` faz isso em blocos de linhas paralelos: é o que `select`, `withColumns` e `filterE` usam. `mapK`, `zipK` e `cmp` levam a versão por coluna da função, com prova (`Kern1`, `Kern2`); `map` e `zip` aceitam qualquer função Lean e a aplicam valor a valor. `evalFn` compõe funções `Fin n → Option t.Val` e serve para ler poucas linhas. `group_by().agg()` usa o kernel paralelo `groupAgg` ou, no resto dos casos, grupos por `Std.HashMap`; `toRows_agg` vale nos dois caminhos. `join` e `unique` rodam sobre a tabela hash de `Compute/Chain.lean`.
5. **Semântica polars**, verificada por teste diferencial:
   - nulos propagam, e `&&&`/`|||` são de Kleene;
   - `filter` descarta nulo;
   - `sort` estável com nulos primeiro;
   - `/` sempre dá float64;
   - `count` conta não nulos, `len` conta todos, `n_unique` conta o nulo;
   - soma vazia dá 0, e mean/min/max vazios dão nulo;
   - `std` com ddof = 1;
   - `round` arredonda o meio para o par (`2.5` dá `2`), e `abs` de `-0.0` dá `0.0`;
   - no join, chaves nulas não casam.

   Diferenças conscientes:
   - os grupos saem na ordem da 1ª ocorrência (= `maintain_order=True`);
   - não há promoção implícita int/float (é preciso `cast`; literais Lean se adaptam);
   - `cast` é não estrito (falha vira nulo).
6. **Elaboração no estilo polars.**
   - Problema: `+`/`*` usam `binop%`, que elabora as folhas sem tipo esperado, e aí `col "x"` não saberia o schema.
   - Solução 1: um elaborador para a aplicação `col "lit"`, que adia até o tipo esperado aparecer.
   - Solução 2: `inSchema%`/`binSchema%` reescrevem `col` para o schema do contexto e elaboram primeiro o lado com coluna, para fixar `t`. Isso vale nas comparações, em `when` e nos itens de `sel!`/`aggs!`.
   - Também há instâncias heterogêneas para literais (`Expr + Float`, `Expr * Nat`).
   - Limitação: numa saída de `sel!` sem coluna e sem tipo conhecido, `when … then 1 otherwise 0` precisa de `lit (1 : Int64)`.
   - Aritmética em tipo errado (p.ex. `col "ok" * col "ok"` em bool) é rejeitada, mas a mensagem é ruim ("typeclass instance problem is stuck").
7. **Nada de `match` exaustivo sobre `DType`** no código da API. Tudo é por classes (`NumT`, `OrdT`, `CastT`, `LitT`, `ToStat`), então novos construtores (utf8, float32, timestamp…) não quebram a API. Eles só precisam de instâncias para ganhar aritmética, ordem etc. (`ToStat` tem instância genérica de fallback.)

## Teoremas provados (principais)

**Expressões:**
- `Expr.evalFn_eq`: o vetorizado é igual à denotação linha a linha.
- `Expr.get_evalCol`: a coluna materializada é `evalM` (o contrato dos kernels).
- `Expr.eval_lower`: correção do transporte de expressões entre schemas.

**Verbos:**
- `toRows_select`, `toRows_withColumns`, `toRows_filterE`.
- `filterE_eq_filter`: as mesmas linhas do `filter` por predicado da frente "memória" (os buffers podem diferir).
- `toRows_filterE_filterE`: fusão.
- `toRows_slice`, `toRows_head'`, `toRows_tail`.
- `toRows_sort`: é o `mergeSort` estável das linhas pela ordem lexicográfica das chaves.
- `toRows_topK`, `toRows_bottomK`: as `k` primeiras linhas da ordenação completa.
- `toRows_unpivot`.
- `toRows_rename`, `toRows_drop`, `toRows_dropMany`, `toRows_selectCols`.

**Agregação:**
- `groupList_perm`: os grupos particionam as linhas.
- `sum_len_groupList`: a soma dos tamanhos é o número de linhas.
- `sum_sums_groupList`: em `Int64` (exato, modular), a soma das somas é a soma total.
- `length_groupList_le`, `toRows_agg`, `toRows_agg'`, `nrows_agg_le`.
- No frame: `GroupBy.agg_len_total` (`Σ len = nrows`) e `GroupBy.agg_sum_total` (`Σ sum = sum total`).
- `toRows_unique`.

**Join:**
- `length_joinRows_left` e, no frame, `nrows_join_left`: left join com chave única à direita preserva o número de linhas.
- `length_joinRows_inner_le`.
- `mem_joinRows_inner`: toda linha vem de um par com chaves iguais e não nulas.
- `toRows_joinOn` (qualquer `on`) e `toRows_join` (uma chave).
- `toRows_fullJoin`, `toRows_crossJoin` e `nrows_crossJoin`.
- `toRows_joinWith`, para qualquer combinação de opções.
- `toRows_semiJoinNulls`, `toRows_antiJoinNulls`.
- `keyUnique_iff_count` + `Decidable (KeyUnique …)`.

**Lazy:**
- `toRows_collect`: executar é igual a denotar.
- `denote_fuse`: fusão de filtros.
- `denote_pushFilter`: empurrar o filtro por `with_columns`/`select` quando ele não usa coluna nova/calculada, fundindo no caminho.
- `denote_optimize`, `collect_optimize`, `toRows_run`.

**Dados checados:**
- `AllRows.filterE/sort/slice/head'/tail/and/mono`: preservação.
- `allRows_filterE`: o filtro estabelece o predicado.

**Exemplos (`Tests/ApiTeoremas.lean`, NY-taxi):**
- `topCorridas_preserva`: o pipeline preserva tarifa ≥ 0.
- `topCorridas_passageiro`: o pipeline estabelece "tem passageiro".
- `topCorridas_spec` e `topCorridas_nrows`.
- `passageiros_conservados` e `corridas_por_zona`: conservação no group_by.
- `join_zonas_preserva`.
- `planoTaxi_otimizado`.
- Um `example` que confere por `rfl` que o otimizador empurrou e fundiu os filtros.

O `main` desse arquivo faz o ciclo completo nos dados reais:
1. checa um fato em runtime (`Checked.expr?`);
2. propaga a evidência por `filterE`/`sort` sem rechecar;
3. obtém "tarifa ≥ 0" por construção;
4. checa a unicidade da chave das zonas com prova e usa essa evidência no teorema do join.

## Pontos de ligação com os kernels rápidos (frente "memória")

Cada contrato é um teorema `toRows_*` ou `get_*`. Um kernel rápido entra substituindo a definição, de preferência via `@[csimp]` com prova de igualdade ou provando diretamente o mesmo teorema.

| Função de referência | Contrato | Kernel esperado |
|---|---|---|
| `Expr.evalCol` / `Expr.evalFn` | `get_evalCol`, `evalFn_eq` | avaliação de expressões por buffer (`Buf`), sem `Option` por elemento quando não há nulos |
| `DataFrame.filterE` | `filterE_eq_filter` → `toRows_filter` | seleção de `selIdxT` e cópia de `Cols.takeIx` (`Api/TakeFrame.lean`) |
| `DataFrame.sort` | `toRows_sort` | radix/argsort estável multi-chave |
| `GroupBy.agg` | `toRows_agg` | group-by por hash (grupos na ordem da 1ª ocorrência, ou provar que a ordem não importa para a propriedade em questão) |
| `DataFrame.join` | `toRows_joinOn`, `toRows_join` | hash join |
| `DataFrame.unique`, `valueCounts` | `toRows_unique` | hash |
| `DataFrame.ofRows` | `toRows_ofRows` | (só para referência; kernels devem construir colunas direto) |

Tempos das versões de referência em 1M linhas (`api-tests --bench`, nesta máquina):

| operação | tempo |
|---|---|
| `filterE (col "k" % 2 ==. 0)` (1M → 500k) | 67 ms (o `filterMask` equivalente da frente "memória": 57 ms) |
| `withColumns sel![y := col "x" * 2.0 + 1.0]` | 97 ms |
| `sort [asc (col "k")]` | 1331 ms (o `sortBy` existente: 585 ms; o nosso compara via fechamentos `evalFn` multi-chave) |
| `groupBy ["g"]` (50 grupos) + sum/mean, **100k** linhas | 1232 ms. Referência O(n·g + Σ tamanho²) por causa de `xs ++ [x]`; em 1M linhas, minutos. **É o primeiro candidato a kernel rápido.** |

## Riscos de merge

- **`DataFrame.filter`** já existe (filtro por predicado, na frente "memória"). O nosso se chama `filterE`. Sugestão: renomear o deles para `filterRow` e o nosso para `filter`, porque o polars usa `df.filter(expr)`. No lazy já é `.filter`.
- **`head`** existe no código deles com a mesma semântica. Criamos `head'` (via `slice`) só para ter o lema `toRows_head'`. Na integração, prove `head = head'` e unifique.
- **`DType` ganhando construtores** (frente "disco"): a API não faz `match` exaustivo, então não quebra. Mas `Column.lean`/`Ops.lean` (BEq, ToString, `DType.le`) precisam das novas instâncias, e `NumT`/`OrdT`/`CastT`/`LitT`/`ToStat` precisam de instâncias para float32/utf8/datas. O `describe` passa a devolver `DataFrame` quando houver `utf8`.
- **Se `Column.get`, `Column.ofFn`, `Cols`, `Row`, `DataFrame.take`, `toRows_take`, `toRows_filter`, `filterIdx` ou `ofFn_getElem_map` mudarem de nome ou de forma** (frente "memória"), as provas daqui precisam ser ajustadas. Elas dependem só desses lemas de especificação, não de detalhes de buffer.
- **`DType.canon`:** se a frente "memória" mudar a representação de `float64` de modo que `canon` deixe de existir ou vire `rfl`, as provas ficam mais simples (`evalM` = `eval`).
- **Elaborador `@[term_elab app]` para `col "…"`:** ele intercepta só aplicações cuja cabeça é o identificador `col` com um literal de string. Mesmo assim, qualquer outro `col` aplicado a string literal no mesmo escopo (p.ex. uma função `col` de outra lib) passa por ele; se o tipo esperado não for `Expr σ _`, ele cai no elaborador padrão. `DataFrame.col`/`df.col "x"` (notação de ponto) não é afetado.
- `Tabulean.lean` passa a importar `Lean` (por causa de `Tabulean.Api.Syntax`), o que aumenta o tempo de compilação de quem importa `Tabulean`. Se incomodar, separe `Tabulean.Api.Syntax` num módulo opcional.

## Limitações e próximos passos

As interfaces das operações que faltam (assinatura, teorema e estado) estão em [docs/interfaces.md](docs/interfaces.md).

- `how="right"`, `coalesce`, `suffix` e `nulls_equal` estão em `joinWith`, não em `join`. Faltam `validate` e `maintain_order`. Colunas homônimas da direita ganham o sufixo `_right`, como no polars; se ainda sobrar nome repetido, o join não compila.
- Faltam `pivot`, `var`, `unique` por algumas colunas, CSV, expressões regulares e a conversão entre texto e data. `fill_null` por estratégia existe só como janela (`forwardFill`, `backwardFill`). A lista com prioridades está em [docs/interfaces.md](docs/interfaces.md#o-que-falta-do-polars).
- Só aceitam valores fixos, não expressões: os argumentos de `.str`, `fillNan`, `clip` e `isIn`.
- `topK` e `unpivot` não existem no plano lazy.
- `withColumns` e `withWindows` com muitas colunas novas numa tabela larga não compilam: a busca da instância `Upsert` passa do limite do Lean (`synthInstance.maxSize`, 128). Numa tabela de 19 colunas passam até 23 novas; numa de 60, 16; numa de 100, 10. Acima disso, o certo é dividir em duas chamadas: `set_option synthInstance.maxSize 1000` resolve 19 + 30, mas não 60 + 20.
- Agregações valem em `agg` e, como janela, em `withWindows`, com ou sem `over`. Não há broadcast de agregados dentro de expressões (`col "x" - (col "x").mean()`): é preciso um `withWindows` e depois um `withColumns`.
- Lazy: o plano não tem `group_by` nem `join`, e o filtro não atravessa `sort`.
- O teorema de soma por grupo cobre `int64`. Para `float64`, a conservação só vale com aritmética intervalar ou racional (pacote `Tabulean.Mathlib`).
- Dados checados: `KeyUnique` tem checker com prova (`LawfulBEq`; não serve para `Float`). Outros checkers (monotonicidade, intervalos com nulos…) ainda precisam ser escritos.
