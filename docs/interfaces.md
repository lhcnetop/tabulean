# Interfaces das operações da API

13/dez/2026, atualizado em 14/dez/2026. Cada linha fixa a **assinatura** e o **enunciado do teorema**. A implementação pode ser trocada por uma mais rápida sem mudar nenhum dos dois: o teorema é o contrato. A semântica foi conferida com o polars 2.2.0.

Estados:
- **esqueleto**: só a assinatura e o enunciado, ainda sem código;
- **simples**: implementada, com o teorema provado e os testes em `Tests/Interfaces.lean`, mas sem otimização;
- **rápida**: implementação otimizada com o mesmo teorema.

Todos os enunciados dispensam `Row.canon`, porque `DType.canon_id` prova que ele é a identidade.

## Linhas e arquivos

| polars | Lean | Teorema | Estado | Arquivo |
|---|---|---|---|---|
| `pl.concat(dfs)` | `DataFrame.concat (dfs : List (DataFrame σ)) : DataFrame σ` | `toRows_concat`: se o total cabe, `(concat dfs).toRows = dfs.flatMap toRows`. `toRows_concat'`: sem hipótese, cortado em `maxRows` | rápida | `Api/Concat.lean`, `Compute/Concat.lean` |
| `df.vstack(b)` | `DataFrame.vstack (a b : DataFrame σ)` | `toRows_vstack`: `a.toRows ++ b.toRows` | rápida | `Api/Concat.lean`, `Compute/Concat.lean` |
| `df.write_parquet(p)` | `DataFrame.writeParquet df p (opts := {}) : IO Unit` | `writeBytes_eq`: com nomes distintos (exigidos na compilação), a serialização não falha. `read_write_all`: ler de volta dá as mesmas linhas, dentro dos limites de tamanho, com qualquer codec: `{ codec := .zstd }`, `.snappy` (o padrão) ou `.uncompressed` | simples | `Api/Write.lean` |
| `df.drop_nulls()` | `DataFrame.dropNulls df` | `toRows_dropNulls`: `df.toRows.filter Row.noNulls` | rápida | `Api/Verbs.lean` |
| `df.drop_nulls(subset=ks)` | `DataFrame.dropNullsIn df ks` | `toRows_dropNullsIn`: `df.toRows.filter (fun r => (P.row r).noNulls)` | rápida | `Api/Verbs.lean` |
| `df.with_row_index(nm, offset)` | `DataFrame.withRowIndex df (name := "index") (offset := 0)` | `toRows_withRowIndex`: a linha `i` ganha `offset + i` na frente | simples | `Api/Verbs.lean` |
| `df.top_k(k, by=x, reverse=r)`, `df.bottom_k(...)` | `df.topK k [key (col "x") (reverse := r)]`, `df.bottomK ...` | `toRows_topK`, `toRows_bottomK`: as `k` primeiras linhas da ordenação completa. No empate vêm as linhas que estavam antes; o polars não promete ordem | rápida | `Api/TopK.lean` |
| `df.unpivot(on, index=ix, variable_name=, value_name=)` | `df.unpivot ["b", "c"] (index := ["a"]) (variableName := "variable") (valueName := "value")` | `toRows_unpivot`: se o total cabe, para cada coluna de `on`, todas as linhas de `df`, em ordem. As colunas de `on` precisam ter o mesmo tipo, senão não compila; `on` é obrigatório | rápida | `Api/Unpivot.lean` |

## Joins, em `Api/Join.lean`, `Api/JoinFull.lean` e `Api/JoinWith.lean`

Em todos, chave nula não casa (a não ser com `nullsEqual`), `NaN` casa com `NaN`, e a ordem é a de `maintain_order="left_right"`.

| polars | Lean | Teorema | Estado |
|---|---|---|---|
| `df.join(o, on="id", how="inner")`, `how="left"` | `df.join o "id" (how := .left)` | `toRows_joinOn`: `df.joinListOn o on how` | rápida |
| `on=["a", "b"]` | `["a", "b"]` no lugar de `"id"` | o mesmo, para qualquer `on` | rápida |
| `left_on="a", right_on="k"` | `leftRight (leftOn := "a") (rightOn := "k")` no lugar de `"id"`, com dois nomes ou duas listas | o mesmo | rápida |
| `how="semi"`, `how="anti"` | `df.semiJoin o on`, `df.antiJoin o on` | `toRows_semiJoinOn`, `toRows_antiJoinOn` | rápida |
| `how="semi"`, `how="anti"`, com `nulls_equal=True` | `df.semiJoin o on (nullsEqual := true)`, `df.antiJoin o on (nullsEqual := true)` | `toRows_semiJoinNulls`, `toRows_antiJoinNulls`: nulo casa com nulo. O valor precisa ser `true` ou `false` escrito na chamada | rápida |
| `how="full"` | `df.fullJoin o on` | `toRows_fullJoin`: as linhas do left join e, no fim, as da direita sem par | rápida |
| `how="cross"` | `df.crossJoin o` | `toRows_crossJoin`: cada linha da esquerda com todas as da direita | rápida |
| `how="right"`, `suffix`, `nulls_equal`, `coalesce` | `df.joinWith o on (how := .right) (suffix := "_r") (nullsEqual := true) (coalesce := true)` | `toRows_joinWith`: `df.joinWithList o on …`, para qualquer combinação | rápida |

Em `inner` e `left`, as chaves da direita saem. Em `fullJoin` elas ficam, como no padrão do polars (`id` e `id_right`).

`joinWith` tem as opções `how` (`.inner`, `.left`, `.right` ou `.full`), `suffix`, `nullsEqual` e `coalesce`, com os padrões do polars; sem opções, dá o mesmo que `join`. `coalesce` é `true` (uma coluna por chave), `false` (as duas) ou `none` (as duas só em `.full`). Com `.right`, saem as chaves da esquerda. Um sufixo que leva a nomes repetidos não compila. Faltam `validate` e `maintain_order`: a ordem é a da direita em `.right` e a da esquerda nos outros.

## Expressões numéricas, em `Api/Expr.lean` e `Api/ExprNum.lean`

Elemento a elemento; nulo dá nulo. Todas têm versão por coluna, com a prova de que dá o mesmo.

| polars | Lean | Teorema ou definição |
|---|---|---|
| `.is_between(lo, hi, closed=)` | `a.isBetween lo hi (closed := .both)` | `eval_isBetween`. `.left`, `.right` ou `.none` tira um limite ou os dois. `scanParquet` pula blocos com as quatro formas |
| `.round(decimals, mode=)` | `a.round (decimals := 0) (mode := .halfToEven)` | `eval_round`. O meio vai para o par, como no polars: `2.5` dá `2`. `.halfAwayFromZero` dá `3` |
| `a // b` | `a.floorDiv b` | `eval_floorDiv`: `Int.fdiv`, arredonda para baixo: `-7` por `2` dá `-4` |
| `a % b` | `a.floorMod b` | `eval_floorMod`: `Int.fmod`, com o sinal do divisor: `-7` por `2` dá `1` |
| (não tem) | `a.tdiv b` | `eval_tdiv`: `Int.tdiv`, trunca na direção do zero: `-7` por `2` dá `-3` |
| (não tem) | `a % b` | `eval_mod`: `Int.tmod`, com o sinal do dividendo: `-7 % 2` dá `-1` |
| `.abs()` | `a.abs` | `abs` de `-0.0` é `0.0`, como no polars |
| `.clip(lo, hi)` | `a.clip lo hi` | pede os dois limites; no polars cada um é opcional |
| `.is_in([...])` | `a.isIn [1, 2]` | `vs.contains x` |
| `.ceil()`, `.truncate()`, `.sign()`, `.cbrt()` | `a.ceil`, `a.truncate`, `a.sign`, `a.cbrt` | `eval_ceil`, `eval_truncate`, `eval_sign`, `eval_cbrt`. `sign` vale também para inteiros; as outras, só para `float64` |
| `.is_finite()`, `.is_infinite()`, `.is_not_nan()` | `a.isFinite`, `a.isInfinite`, `a.isNotNan` | `eval_isFinite`, `eval_isInfinite`, `eval_isNotNan` |
| `.fill_nan(v)` | `a.fillNan v` | `eval_fillNan`: troca `NaN` por um número; o nulo continua nulo |

As duas divisões inteiras e os dois restos valem para todos os inteiros. Divisor zero dá nulo. `minValue` por `-1` não cabe no tipo e dá `minValue` nas duas divisões, como no polars (`floorDivI64_minValue`); nos outros casos o resultado é exatamente o de `Int` (`toInt_floorDivI64`, `toInt_floorModI64` e os de `I32`; para todos, `eval_floorDiv` e `eval_floorMod`). `Expr.floordiv` é o nome antigo de `tdiv` e está obsoleto.

Com 23 ou 126 casas decimais, o último bit de `round` pode diferir do polars no Windows, que usa uma potência de 10 com erro de arredondamento.

### Inteiros de 8 e 16 bits e sem sinal

`int8`, `int16`, `uint8` e `uint16` ocupam 1 e 2 bytes por valor na memória; `uint32` e `uint64`, 4 e 8.

- **`+`, `-`, `*`** ficam no próprio tipo e dão a volta, como no polars. Está provado em `Api/SmallInts.lean`: o resultado é o inteiro exato, reduzido ao tipo (`Expr.add_int8`, `Expr.mul_uint16` e os outros).
- **`sum`, `cum_sum` e `rolling_sum`** somam em `int64`. Até 2⁴⁶ linhas, `sum` é a soma exata (`sum_int8`, `sum_int16`, `sum_uint8`, `sum_uint16`). `mean`, `std`, `median` e `quantile` partem dos mesmos valores. Em `uint32` e `uint64` as somas ficam no próprio tipo, como no polars: o resultado é a soma exata módulo 2³² ou 2⁶⁴ (`sum_uint32`, `sum_uint64`).
- **Tipos misturados** pedem `cast` em Lean: `(col "a").cast .int32 + col "b"`. Para um tipo onde o valor pode não caber, o `cast` dá nulo nas linhas em que não cabe.
- **No Parquet** os de 8 e 16 bits ocupam palavras de 32 bits, com a anotação do tipo; `uint32` e `uint64` têm a sua largura, e o mínimo e o máximo de cada bloco seguem a ordem sem sinal. A ida e volta está provada.

## Texto (`.str`), em `Api/Str.lean`, `Api/StrCut.lean` e `Api/StrReplace.lean`

Todas são elemento a elemento, e nulo dá nulo. As funções leem os bytes da coluna, sem criar uma `String` por linha, a não ser em linhas com bytes inválidos. O teorema tem sempre a forma `eval_*`: `(e.str.op …).eval r = (e.eval r).map f`, com `f` descrita em termos de `String.toList` (a lista de caracteres).

| polars | Lean | `f` no teorema | Estado |
|---|---|---|---|
| `.str.len_chars()` | `e.str.lenChars : Expr σ .int64` | `Int64.ofNat s.toList.length` | rápida (`eval_lenChars`) |
| `.str.contains(p, literal=True)` | `e.str.contains p : Expr σ .bool` | `decide (p.toList <:+: s.toList)` | rápida (`eval_contains`) |
| `.str.len_bytes()` | `e.str.lenBytes : Expr σ .int64` | `Int64.ofNat s.utf8ByteSize` | rápida (`eval_lenBytes`) |
| `.str.starts_with(p)` | `e.str.startsWith p : Expr σ .bool` | `decide (p.toList <+: s.toList)` | rápida (`eval_startsWith`) |
| `.str.ends_with(p)` | `e.str.endsWith p : Expr σ .bool` | `decide (p.toList <:+ s.toList)` | rápida (`eval_endsWith`) |
| `.str.to_lowercase()` | `e.str.toLowercase : Expr σ .utf8` | `String.ofList (s.toList.map lowerSpec)`, com `lowerSpec` a minúscula simples do Unicode 17, em `Api/Lower.lean` | rápida (`eval_toLowercase`) |
| `.str.slice(o, n)` | `e.str.slice (offset : Int) (length : Option Nat := none) : Expr σ .utf8` | caracteres de `[i, i + n)`, com `i = o` ou, se `o < 0`, `i = len + o`. O trecho antes do início é cortado, mas conta em `n`: `"abc".slice(-10, 8) = "a"` | rápida (`eval_slice`) |
| `.str.to_uppercase()` | `e.str.toUppercase : Expr σ .utf8` | `String.ofList (s.toList.flatMap upperSpec)`, a maiúscula completa do Unicode 17: um caractere pode virar dois ou três (`ß` vira `SS`). Dá o mesmo que o polars (testado), em `Api/Upper.lean` | rápida (`eval_toUppercase`) |
| `.str.strip_chars(cs)`, `.strip_chars_start(cs)`, `.strip_chars_end(cs)` | `e.str.stripChars cs`, `e.str.stripCharsStart cs`, `e.str.stripCharsEnd cs` | `stripList`; sem argumento, tira os espaços em branco do Unicode. `stripList_spec` diz o que sai e o que fica | rápida (`eval_stripChars`, …) |
| `.str.strip_prefix(p)`, `.strip_suffix(p)` | `e.str.stripPrefix p`, `e.str.stripSuffix p` | `stripPrefixList`, `stripSuffixList` | rápida (`eval_stripPrefix`, `eval_stripSuffix`) |
| `.str.head(n)`, `.str.tail(n)` | `e.str.head n`, `e.str.tail n` | `headList`, `tailList`; `head (-2)` tira os dois últimos caracteres | rápida (`eval_head`, `eval_tail`) |
| `.str.replace(p, v, literal=True, n=1)`, `.str.replace_all(p, v, literal=True)` | `e.str.replace p v n`, `e.str.replaceAll p v` | `replaceList`: o padrão é sempre literal, e as trocas vão da esquerda para a direita (`replaceList_first`) | rápida (`eval_replace`, `eval_replaceAll`) |

Os argumentos são valores fixos, não expressões.

### Deixar o texto uniforme, em `Api/StrNormalize.lean`

| Lean | O que faz | Estado |
|---|---|---|
| `e.str.stripAccents : Expr σ .utf8` | tira os acentos (`unaccentList`) | rápida (`eval_stripAccents`) |
| `e.str.collapseSpaces : Expr σ .utf8` | tira os espaços das pontas e troca cada sequência de espaços por um só (`collapseList`) | rápida (`eval_collapseSpaces`) |
| `e.str.normalize : Expr σ .utf8` | `stripAccents`, `toLowercase` e `collapseSpaces`, nesta ordem, numa passada | rápida (`eval_normalize`) |

`" São  Paulo"` e `"SAO PAULO"` viram `"sao paulo"`. Repetir `normalize` não muda nada (`normalize_normalize`).

**Acentos compostos e decompostos dão o mesmo texto** (`unaccent_decomposed`): `é` num code point só e `e` seguido de U+0301 viram `e`. As regras são três:

- Os acentos soltos, de U+0300 a U+036F, somem, estejam onde estiverem. Outros sinais de combinação ficam, como os do hebraico, do árabe e das línguas da Índia.
- Uma letra que o Unicode decompõe em uma letra seguida só desses acentos vira a letra. São 789, em vários alfabetos: `ç` vira `c`, `ñ` vira `n`, `й` vira `и`, `ά` vira `α`. A tabela é a do Unicode 15.0.
- O resto fica como está: `ø`, `ł`, `ß`, `æ`, as ligaduras, os símbolos (`≠`) e o coreano.

Espaços são os `White_Space` do Unicode, com tabulação, quebra de linha e o espaço inseparável (U+00A0), mas sem o de largura zero (U+200B).

### Comparar dois textos, em `Api/StrDist.lean`

O outro lado é uma expressão: `(col "a").str.levenshtein (col "b")` ou `(col "a").str.levenshtein (lit "ana")`. O polars não tem estas funções. Um caractere é um code point do Unicode: `é` num code point só e `e` com o acento separado são textos diferentes, a 2 edições um do outro.

| Lean | `f` no teorema | Estado |
|---|---|---|
| `e.str.levenshtein o : Expr σ .int64` | `Text.lev`, a definição recursiva sobre as listas de caracteres | rápida (`eval_levenshtein`) |
| `e.str.levenshteinAtMost o k : Expr σ .bool` | `decide (Text.lev x.toList y.toList ≤ k)`. Em textos longos, o custo depende de `k`, não do comprimento; prefira a `levenshtein o ≤ k` | rápida (`eval_levenshteinAtMost`) |
| `e.str.cosine o : Expr σ .float64` | `Text.cosValue`: `dot a b / √(dot a a · dot b b)` sobre as contagens de trigramas | rápida (`eval_cosine`) |
| `e.str.cosineAtLeast o p q : Expr σ .bool` | `Text.cosGe p q`: cosseno ≥ `p / q`, só com inteiros | rápida (`eval_cosineAtLeast`) |
| `e.str.jaccard o : Expr σ .float64` | `Text.jaccValue`: trigramas distintos em comum, divididos pelos que estão em algum dos dois | rápida (`eval_jaccard`) |
| `e.str.jaccardAtLeast o p q : Expr σ .bool` | `Text.jaccGe p q`: Jaccard ≥ `p / q`, só com inteiros | rápida (`eval_jaccardAtLeast`) |
| `e.str.jaroWinkler o : Expr σ .float64` | `Text.jaroWinklerList`, com o bônus de 0,1 por caractere do começo em comum (até 4), só quando o Jaro passa de 0,7 | rápida (`eval_jaroWinkler`) |
| `e.str.hamming o : Expr σ .int64` | `Text.hammingList`: posições diferentes; nulo se os comprimentos diferem | rápida (`eval_hamming`) |
| `e.str.commonPrefixLen o : Expr σ .int64` | `Text.prefixLen`: caracteres iguais no começo | rápida (`eval_commonPrefixLen`) |
| `e.str.lcsLen o : Expr σ .int64` | `Text.lcs`: o comprimento da maior subsequência comum, com caracteres seguidos ou não | rápida (`eval_lcsLen`) |

Os trigramas de um texto são os seus trechos de três caracteres seguidos. **Com menos de 3 caracteres em um dos textos, o resultado é nulo.** Para comparar com um limite, prefira `cosineAtLeast` e `jaccardAtLeast`: `cosine` e `jaccard` dão `Float`, que arredonda. As medidas são simétricas (`cos_comm`, `jacc_comm`), nunca passam de 1 (`cos_le_one`, `jacc_le_one`) e dão 1 para textos iguais com 3 ou mais caracteres (`cos_self`, `jacc_self`). Um cosseno 1 não quer dizer textos iguais: `"aaaa"` e `"aaaaa"` têm o mesmo trigrama. Os trigramas são contados em tempo linear, num rascunho que passa de uma linha para a outra; os textos com mais de 4096 bytes vão por ordenação.

`Text.lcs` é de fato a maior: existe uma subsequência comum com esse comprimento (`lcs_sublist`), e nenhuma é mais longa (`lcs_max`). O mesmo vale para o começo em comum (`prefixLen_take`, `prefixLen_max`). Dois textos vazios têm Jaro-Winkler 1; se só um é vazio, 0. `jaroWinkler` leva tempo linear em textos de até 4096 bytes com caracteres de código menor que 4096 (latinos, gregos, cirílicos, árabes, devanágari). Nos outros (chinês, japonês, emoji), compara cada caractere com os vizinhos do outro texto, um a um.

Fora das expressões, `Text.levenshtein` e `Text.levenshteinAtMost` recebem duas `String` (`levenshtein_spec`, `levenshteinAtMost_spec`). `Text.lev` é uma distância: `lev_eq_zero`, `lev_comm`, `lev_triangle`, e os limites `lev_lower` e `lev_upper`. São mais lentos os textos com caracteres de código 256 ou mais (cirílico, chinês, emoji): cada um é procurado no outro texto, 64 por vez. Com um buffer de texto de 1 GiB ou mais por bloco, cada linha é lida como `String`.

Contra um texto fixo à direita ou à esquerda, estas funções (menos `hamming`, `commonPrefixLen` e `levenshteinAtMost` com `k` até 3) calculam uma vez por texto distinto do bloco quando a coluna repete bastante (`Kern2.once`). Uma amostra decide se vale a pena; ela muda o tempo, nunca o resultado (`Column.get_once`). Com muitos textos distintos, o cálculo é linha a linha, como antes.

Uma expressão que lê mais de 128 KiB de texto é dividida entre as tarefas pela quantidade de bytes, não de linhas (`Column.blocksAt`). O resultado não depende do número de tarefas (`get_evalColT`).

## Data (`.dt`), em `Api/Dt.lean` e `Api/DtParts.lean`

Colunas `timestamp` (microssegundos, sem fuso). Também elemento a elemento, com teoremas `eval_*`.

| polars | Lean | Significado | Estado |
|---|---|---|---|
| `.dt.year()` | `e.dt.year : Expr σ .int32` | `Timestamp.year`, por `civil`. O calendário está provado em `Api/Calendar.lean`: `civil_spec` e `civil_daysOf`, para qualquer ano | rápida (`eval_year`) |
| `.dt.hour()` | `e.dt.hour : Expr σ .int32` | `Timestamp.hour_spec`: instante = dia + hora + resto menor que 1 h, com hora de 0 a 23 | rápida (`eval_hour`) |
| `.dt.truncate("1h")` | `e.dt.truncate (.h 1) : Expr σ .timestamp` | `Timestamp.truncate_fixed`: o múltiplo da duração com `t' ≤ t < t' + len`. Vale de `us` a `w`; em `mo`, `q` e `y`, só **testado** | rápida (`eval_truncate`) |
| `.dt.month()`, `.dt.day()` | `e.dt.month`, `e.dt.day : Expr σ .int32` | `(civil t.days).2.1`, `(civil t.days).2.2`; a data existe (`month_day_spec`) | rápida (`eval_month`, `eval_day`) |
| `.dt.weekday()` | `e.dt.weekday : Expr σ .int32` | 1 = segunda … 7 = domingo: `(t.days + 3) % 7 + 1`; veja `weekday_spec` | rápida (`eval_weekday`) |
| `.dt.minute()`, `.dt.second()`, `.dt.millisecond()`, `.dt.microsecond()`, `.dt.nanosecond()` | `e.dt.minute`, `e.dt.second`, `e.dt.millisecond`, `e.dt.microsecond`, `e.dt.nanosecond : Expr σ .int32` | `Timestamp.time_spec`: dia, hora, minuto, segundo e microssegundo somam o instante. Os três últimos contam desde o começo do segundo | rápida (`eval_minute`, …) |
| `.dt.quarter()`, `.dt.ordinal_day()` | `e.dt.quarter`, `e.dt.ordinalDay : Expr σ .int32` | definidos pelo calendário provado (`civil`, `daysOf`) | rápida (`eval_quarter`, `eval_ordinalDay`) |

**Colunas `date`**, em `Api/DtDate.lean`: dias desde 1970-01-01, o `Date` do polars e o `DATE` do Parquet. `.dt` tem `year`, `month`, `day`, `weekday`, `quarter`, `ordinalDay` e `truncate`, que devolve `date`; pedir `.dt.hour` de uma `date` não compila.

| polars | Lean | Significado | Estado |
|---|---|---|---|
| `.dt.date()`, `.cast(pl.Date)` | `e.dt.date`, `e.cast .date : Expr σ .date` | `Timestamp.date`: o dia do instante. As partes do dia são as do instante (`Timestamp.date_parts`) | rápida (`eval_date`) |
| `.cast(pl.Datetime("us"))` | `e.cast .timestamp` | a meia-noite (`Date.date_toTimestamp`); nulo além do ano ±290 000, que não cabe em `timestamp` | valor a valor |
| `pl.date(2023, 1, 31)` | `lit (Date.ymd 2023 1 31)` | `Date.toInt_ymd`: exata. Uma data que não existe não compila | |

**Colunas `timestampMs` e `timestampNs`**, em `Api/DtUnits.lean`: milissegundos e nanossegundos, o `Datetime("ms")` e o `Datetime("ns")` do polars. `timestamp` conta microssegundos e continua sendo o tipo de sempre; os outros dois são para dados que já vêm nessas unidades. `.dt` tem as mesmas funções. A leitura não converte: o schema diz a unidade do arquivo, e a mensagem de erro diz qual é.

| polars | Lean | Significado | Estado |
|---|---|---|---|
| `.cast(pl.Datetime("ms"))` de `us` ou `ns`, `.cast(pl.Datetime("us"))` de `ns` | `e.cast .timestampMs`, `e.cast .timestamp` | arredonda para baixo, também antes de 1970: `Stamp.conv_floor`, `y * k ≤ x < (y + 1) * k` | rápida |
| `.cast(…)` para uma unidade mais precisa | `e.cast .timestampNs` | exata (`Stamp.conv_exact`); nulo só se não couber (`Stamp.conv_none`). `timestampNs` vai de 1677 a 2262 | rápida |
| não há | `df.castExact "t" .timestamp : Except String …` | converte só se nenhum valor muda (`DataFrame.castExact_ok`); senão, o erro conta os que mudam e mostra o primeiro. Serve para todo par de tipos com `cast` nos dois sentidos | rápida |
| as partes de `.dt` | `e.dt.year`, …, `e.dt.nanosecond` | `Instant.time_spec` e `Instant.subsecond_spec` | rápida |
| `.dt.truncate("1h")` | `e.dt.truncate (.h 1)` | `Instant.truncate_fixed`. A duração se conta na unidade da coluna: `"1500us"` em `ms` vale 1 ms, como no polars | rápida |
| `(a - b).dt.total_days()` | `(a - b).dt.totalDays` | `Instant.toInt_totalDays` | rápida |

**Colunas `time`**, em `Api/DtTime.lean`: a hora do dia, em nanossegundos desde a meia-noite, o `Time` do polars e o `TIME` do Parquet. Um arquivo com TIME em microssegundos (pyarrow e pandas) é lido sem perda (`Parquet.microsToNanos_exact`); em milissegundos, é recusado. Ordena, agrupa, junta, e tem mínimo e máximo. Somar, subtrair e `truncate` não compilam.

| polars | Lean | Significado | Estado |
|---|---|---|---|
| `pl.time(9, 30)` | `lit (Time.hms 9 30 0)` | `Time.toInt_hms`: exata. Uma hora que não existe não compila | |
| `.dt.hour()`, …, `.dt.nanosecond()` | `e.dt.hour`, …, `e.dt.nanosecond` | `Time.parts_spec`: decompõem a hora sem sobra | rápida |
| `.dt.time()`, `.cast(pl.Time)` | `e.dt.time`, `e.cast .time` | `Stamp.time_spec`: exata, também antes de 1970 | rápida |
| `.dt.combine(t, "us")` | `d.dt.combine t .timestamp` | a unidade é explícita: arredonda para baixo (`Stamp.combine_floor`), e em `timestampNs` é exata (`Stamp.combine_exact`). Desfaz `.dt.date` e `.dt.time` (`Stamp.combine_split`) | valor a valor |
| `.cast(pl.Int64)` e de volta | `e.cast .int64`, `e.cast .time` | um número fora do dia dá nulo (`Time.ofInt?_eq_some`) | rápida |

**Colunas `decimal p s`**, em `Tabulean/Decimal.lean`: números exatos com `p` dígitos, até 18, `s` deles depois do ponto, o `Decimal(p, s)` do polars e o `DECIMAL` do Parquet. Ocupam 8 bytes por valor. O leitor aceita as três formas do Parquet, em `INT32`, `INT64` e `FIXED_LEN_BYTE_ARRAY` (a do pyarrow), e o escritor usa `INT64`. Têm filtros, ordenação, chaves de grupo e de `join`, `min` e `max`.

**Colunas `decimal128 p s`**, com `p` de 19 a 38: o `Decimal(38, s)` do polars, 16 bytes por valor (`Int128.lean`, `Buf128.lean`). São o resultado das contas: `+`, `-` e `*` entre decimais de qualquer tamanho dão `Dec38 s` (`decimal128 38 s`), com `s` a maior das escalas, e `sum` dá `Dec38 s` com a escala da coluna. O `*` também fica com a maior escala, não com a soma delas: o produto exato é arredondado, com o meio indo para o par (`mul_round`, `DecArith.roundDiv_spec`). Quando uma das escalas é 0 o produto é exato (`mul_exact`). `+`, `-` e `sum` são exatos (`add_exact`, `sub_exact`, `sum_exact`). Um resultado com mais de 38 dígitos dá nulo; no pacote Python, erro (`ComputeError`), como no polars. `cast` vai entre decimais (`cast_up` é exato, `cast_down` arredonda para o par), de inteiros e floats para decimais e de decimais para inteiros (truncando) e floats; o que não cabe dá nulo. Comparações entre escalas diferentes: `ltD`, `eqD` e os demais. Chaves de 38 dígitos funcionam em grupos, `join`, `unique` e ordenação pelo caminho geral, mais lento. No Parquet, colunas de mais de 18 dígitos vão em `FIXED_LEN_BYTE_ARRAY` de 16 bytes, gravadas e lidas, e `read_write_all` cobre a ida e volta.

| polars | Lean | Significado | Estado |
|---|---|---|---|
| `pl.lit(Decimal("12.34"))` | `lit (Decimal.of 10 2 12.34)` | `Decimal.of_spec`: o valor é o número escrito. Um que não cabe exatamente, como `Decimal.of 10 2 0.005`, não compila | |
| não há | `Decimal.ofUnits? 10 2 n` | para valores de execução, em unidades de 10⁻ˢ: `none` se `n` tem mais de `p` dígitos (`Decimal.ofUnits?_eq_some`) | |

`==.` e `<.` entre decimais de precisão ou escala diferentes não compilam: use `eqD`, `ltD` e os demais, de `Api/DecimalOps.lean`.

Contas, comparações e `join` entre unidades diferentes não compilam: converta um dos lados. No polars, a comparação converte os dois lados para a unidade menos precisa sem avisar. Literais: `TimestampMs.datetime 2023 1 31` e `TimestampNs.datetime 2023 1 31`.

`Timestamp.datetime 2023 1 31` faz o papel de `pl.datetime` em literais: `col "t" >=. lit (Timestamp.datetime 2023 1 31)`. Uma data ou hora que não existe (`datetime 2023 13 1`) não compila. Para valores de execução, `if h : Timestamp.ValidDatetime y m d 0 0 0 0 then … else …` dá a prova que `datetime` pede. O resultado é um `Timestamp`, sem `Option`.

## Janelas, em `Api/Window.lean`, `Api/WindowScan.lean` e `Api/WindowRoll.lean`

Uma janela olha a coluna inteira, então não é uma `Expr` (que olha uma linha). É um `WinExpr σ u`, usado com o verbo `withWindows`.

| polars | Lean | Teorema | Estado |
|---|---|---|---|
| `df.with_columns(...)` com janelas | `df.withWindows sel![prev := (col "x").shift 1]` | `toRows_withWindows`: a linha `i` recebe `ws.evalAt df.rowsIdx r i` | rápida |
| `.over("g")` | `w.over ["g"]` | `WinExpr.evalAt`: aplica a janela às linhas de mesma chave, na ordem do frame | rápida |
| `pl.col(x).sum().over("g")` | `(col "x").sum.over ["g"]`, e o mesmo para qualquer `AggExpr` | `AggExpr.evalAt_over`: o valor é `AggExpr.eval` do grupo, o mesmo do `group_by` | rápida |
| `.shift(n)` | `(col "x").shift (n : Int := 1)` | `getElem?_shiftList`: a posição `i` recebe a `i - n`, ou nulo | rápida |
| `.cum_sum()` | `(col "x").cumSum` | `getElem?_cumGo`: nulo onde a entrada é nula; senão, soma dos não nulos até `i` | rápida |
| `.rank(method, descending)` | `(col "x").rank (method : RankMethod) (descending := false) : WinExpr σ .int64` | `rank_f`, com `rankSpec`: nulo fica nulo; `.min` é 1 + quantos não nulos são menores, `.max` é quantos são menores ou iguais, `.dense` é 1 + quantos valores distintos são menores, `.ordinal` desempata pela posição | rápida, em `Api/Rank.lean` |
| `.diff(n)`, `.pct_change(n)` | `(col "x").diff (n := 1)`, `(col "x").pctChange (n := 1) : WinExpr σ .float64` | `getElem?_diffList`: a conta entre o valor da linha e o de `n` linhas antes; nula se faltar um dos dois | rápida |
| `.cum_max()`, `.cum_min()` | `(col "x").cumMax (reverse := false)`, `(col "x").cumMin` | `cumMax_spec`, `cumMin_spec`: um dos valores até a linha, e nenhum deles é maior (ou menor). A linha nula fica nula | rápida |
| `.cum_count()` | `(col "x").cumCount (reverse := false) : WinExpr σ .int64` | `getElem?_countList`: quantos não nulos até a linha | rápida |
| `.forward_fill()`, `.backward_fill()` | `(col "x").forwardFill`, `(col "x").backwardFill` | `getElem?_fill`: o último valor não nulo até a linha. Sem `limit` | rápida |
| `.rolling_sum(w, min_samples=k)`, `.rolling_mean`, `.rolling_min`, `.rolling_max` | `(col "x").rollingSum w (minSamples := k)`, `rollingMean`, `rollingMin`, `rollingMax` | `getElem?_rollList`: a conta sobre os não nulos das últimas `w` linhas da partição; nula se forem menos que `k` (o padrão é `w`) | simples: o tempo cresce com `w` |

Todas valem com e sem `over`. As rolantes são só para números, sem `center` nem `weights`. `minSamples` maior que a janela dá tudo nulo; no polars é erro.

No polars, `rank` com `average` (o padrão) dá `float64`, e inteiro com os outros métodos. Aqui a média fica em `rankAverage (descending := false) : WinExpr σ .float64`, para o tipo de saída não depender do argumento. `rankAverage_f`: é a média entre os postos `.min` e `.max`. O método `random` do polars não existe aqui.

## Quantis no `agg`, em `Api/AggCore.lean` e `Compute/Quantile.lean`

| polars | Lean | Teorema | Estado |
|---|---|---|---|
| `.quantile(q, interpolation="nearest")` | `(col "x").quantile (q : Float) (interpolation : QuantileMethod := .nearest) : AggExpr σ .float64` | `toRows_agg`, com `Quant.quantL`: ordena os não nulos e lê uma ou duas posições | rápida |
| `.median()` | `(col "x").median : AggExpr σ .float64` | o mesmo, com `q = 0.5` e `.linear`: a média dos dois do meio | rápida |

`QuantileMethod` tem os seis métodos do polars: `.nearest`, `.lower`, `.higher`, `.midpoint`, `.linear` e `.equiprobable`. As contas são as de lá, na mesma ordem, e o resultado saiu igual bit a bit nos testes. Como lá, nulos ficam de fora, `NaN` é o maior valor e grupo sem valores dá nulo. Diferenças:
- `q` fora de `[0, 1]` ou `NaN` dá nulo; no polars é erro. Um `agg` aqui não tem como falhar.
- `q` é um número só; lá também pode ser uma lista ou uma expressão.
- Só colunas de inteiros e `float64`, como em `mean` e `std`. No polars `bool`, `float32` e datas também valem.
- `-0.0` vem antes de `0.0`. No polars a ordem entre os dois não é definida.

## Leitura preguiçosa, em `Api/Scan.lean`, `Api/ScanCols.lean` e `Api/ScanSkip.lean`

| polars | Lean | Teorema | Estado |
|---|---|---|---|
| `pl.scan_parquet(p, use_statistics=True)` | `scanParquet σ p (useStatistics := true) : ScanPlan σ` | `ScanPlan.denote files p`: ler tudo e depois aplicar o plano | simples |
| `.collect()` | `plano.collectIO : IO (DataFrame σ)` | `ScanPlan.exec_spec`: sempre que ler tudo funciona, dá as mesmas linhas, na mesma ordem. Com `useStatistics`, supõe que as estatísticas do arquivo estão corretas | rápida: só as colunas e os row groups necessários |
| `.collect()` sem otimizar | `plano.collectIO (opt := false)` | `toRows_runWith`: lê tudo, dá as linhas da denotação e falha só quando ela falha | simples |
| `lf.group_by(ks).agg(...)` | `(plano.groupBy ["k"]).agg aggs![…]` | `PlanOf.denote_groupBy`: as linhas de `DataFrame.groupBy` | lê só as colunas das chaves e das agregações; com as agregações do kernel (`sum`, `min`, `max`, `mean` de `float64`, `count`, `nullCount`, `len`), agrupa durante a leitura, cerca de 2 milhões de linhas por vez, sem montar a tabela (`AggStream.streamAgg_spec`) |
| otimizador | `plano.optimize` | `ScanPlan.denote_optimize`: não muda a denotação | simples |

`Plan σ` virou o caso `S = DataFrame` de `PlanOf S σ`, em que `S` é a origem dos dados. A notação com ponto (`p.filter`, `p.run`) e os teoremas (`Plan.denote_optimize`, …) são os mesmos; o nome completo das funções passou de `Plan.run` a `PlanOf.run`.

**Só as colunas usadas.** `ScanPlan.prune` reescreve o plano para um schema menor, com as colunas de que algum filtro, chave de ordenação ou coluna de saída precisa (`denote_prune`). O leitor só descomprime e decodifica as colunas do schema pedido (`Parquet.readBytes_sub`: ler um subconjunto é ler tudo e projetar). O schema declarado em `scanParquet` é conferido inteiro contra o rodapé. Um defeito nas páginas de uma coluna que o plano não usa não é notado.

**Só os row groups necessários.** `Expr.mayPass` lê o filtro e decide, pelo mínimo, máximo e número de nulos do rodapé, que row groups podem ter linhas que passam. Os outros não são descomprimidos. `Expr.safe_mayPass` prova que a decisão é segura para qualquer filtro: o que ela não entende vira "pode ter".
- Pulam: `==`, `<`, `<=`, `>` e `>=` entre uma coluna e um literal, nos dois lados, `isBetween`, `isNull`, e essas formas combinadas com `&&&` e `|||`.
- Não pulam: `!=`, negação, contas sobre a coluna, comparação entre colunas, texto e data calculados. Em floats, `>` e `>=` também não, porque `NaN` é maior que todos os valores e o rodapé não diz se há `NaN`.
- O filtro precisa chegar à origem. O otimizador o leva para baixo de `select`, mas não através de `sort`, `head` nem `groupBy`.
- **Hipótese:** `Parquet.StatsCorrect`, isto é, quem gravou o arquivo calculou as estatísticas direito. Com um arquivo errado, linhas podem faltar sem aviso, como em qualquer leitor que pula blocos. `useStatistics := false` dispensa a hipótese e lê todos os row groups.

**Contrato para outro executor:** uma função
`exec : {σ : Schema} → Files → ScanPlan σ → Except String (DataFrame σ)` e a prova de `ScanPlan.Implements exec`. Isto é: sempre que ler tudo funciona, `exec` funciona e dá as mesmas linhas, na mesma ordem. Se ler tudo falha, `exec` é livre. `ScanPlan.runCols`, que lê só as colunas, cumpre esse contrato sem outra hipótese.

## Contratos de dados, em `Api/Contract.lean`

Uma `Rule σ` junta a propriedade (`Holds`), o verificador (`bad`, as posições das linhas que violam) e a prova `bad_iff` de que "nenhuma violação" equivale à propriedade. `Contract σ` é uma lista de regras.

| Regra | Lean | Propriedade | Estado |
|---|---|---|---|
| não nulo | `.notNull "x"` | toda linha tem `x` não nulo | simples |
| intervalo | `.between "x" lo hi` | todo `x` não nulo está em `[lo, hi]` | simples |
| único | `.unique "id"` | `KeyUnique`, a hipótese de `nrows_join_left` | simples |
| subconjunto | `.subset "zona" zonas "id"` | todo `zona` não nulo aparece em `zonas.id` | simples |
| qualquer expressão | `.expr "nome" e` | `AllRows df e.holds` (nulo conta como falso) | simples |
| verificar | `c.check df : Except (List (Violation σ)) (Checked σ c.Holds)`; `c.checkIO df` | `violations_eq_nil`, `check_isOk`: o verificador aprova exatamente os frames que cumprem o contrato | simples |

Consequência já provada: `nrows_join_inner`. Com `notNull` e `subset` na esquerda e `unique` na direita, o inner join preserva o número de linhas.

## O que falta do polars

Lista de 14/dez/2026, com os nomes do polars 2.2.0. A prioridade é uma estimativa de quão comum é a operação em análises de tabela, não uma medição de uso. Nada aqui tem código ainda. As operações marcadas como esqueleto nas tabelas acima não se repetem.

**Alta: aparecem em quase toda análise**

| polars | O que faz | Como fazer hoje, ou o que pesa na decisão |
|---|---|---|
| `.var()` | variância | `std` no `agg`, e o quadrado depois |
| `df.unique(subset, keep)` | distintos por algumas colunas | `unique` olha a linha toda |
| `.str.to_datetime(fmt)`, `.str.to_integer()` | texto para data ou número | falta decidir texto inválido: erro (o padrão de lá) ou nulo |
| `pl.read_csv`, `df.write_csv` | arquivos CSV | só Parquet |

**Média: comuns, mas com alternativa ou uso mais específico**

| polars | O que faz | Como fazer hoje, ou o que pesa na decisão |
|---|---|---|
| `.str.replace`, `.str.contains` com expressão regular | trocar e procurar por padrão | só há a forma literal |
| `df.pivot(...)` | de linhas para colunas | as colunas dependem dos dados, e o schema precisa estar no tipo |
| `pl.any_horizontal`, `pl.sum_horizontal` | combinar colunas na mesma linha | `|||` e `+`; `sum_horizontal` ignora nulos, `+` não |
| `pl.concat_str(...)`, `.str.split(p)` | juntar e separar textos | `split` devolve lista, que não existe em `DType` |
| `.replace(mapa)` | trocar valores por um dicionário | `when … then … otherwise` |
| `.dt.strftime(fmt)` | data para texto | falta decidir os formatos |
| `.is_duplicated()`, `.is_first_distinct()` | marcar repetidos | `len` com `over` dá o tamanho do grupo |
| `.filter(cond)` dentro do `agg` | agregar só parte do grupo | `when cond then x otherwise` nulo, antes de agregar |

**Baixa: raras, ou dependem de um tipo que não temos**

| polars | O que faz | O que pesa na decisão |
|---|---|---|
| `df.join_asof(...)` | junção pelo valor mais próximo | exige os dois lados ordenados |
| `df.group_by_dynamic(...)` | grupos por janela de tempo | `truncate` e `group_by` cobrem janelas sem sobreposição |
| `df.sample(n, seed=)` | amostra | o sorteio não seria o mesmo do polars |
| `.bin_intervals(...)`, `.bin_quantiles(...)` (antes `cut` e `qcut`) | faixas de valores | devolvem categorias, que não existem em `DType` |
| `.pow(n)`, `.log10()` | contas elemento a elemento | simples de acrescentar |
| `df.explode(...)`, `.implode()`, `pl.struct(...)` | listas e estruturas | exigem tipos aninhados |
| `.dt.convert_time_zone(...)` | fusos | `timestamp` não guarda fuso |

## Decisões tomadas aqui

1. **`concat []` é um frame vazio.** No polars é erro, porque lá não se sabe o schema; aqui ele está no tipo.
2. **Contagens e índices são `int64`.** O polars usa `UInt32`, que dá a volta em diferenças negativas. Partes de data são `int32` (no polars, `year` é `Int32` e o resto é `Int8`).
3. **`dropNullsIn` é um nome à parte** de `dropNulls`, porque o schema das colunas escolhidas é calculado no tipo.
4. **Nulos nos contratos:** só `notNull` reclama deles, como no SQL (`CHECK`, `UNIQUE` e chave estrangeira).
5. **`str.contains` é sempre literal.** No polars o padrão é expressão regular (`literal=False`), que não temos.
6. **`truncate` recebe um valor (`.h 1`)**, não um texto (`"1h"`): uma unidade errada não compila.

Aprovadas pelo usuário em 13/dez/2026:

7. **`withWindows` é um verbo separado** de `withColumns`. No polars, janelas vão em `with_columns`.
8. **`Plan σ` é `PlanOf DataFrame σ`.** `Plan.run p` deixa de existir e vira `PlanOf.run p`; `p.run` continua igual. Vale para todas as funções de `Plan`.
9. **`toLowercase` segue o Unicode simples**, com uma tabela em Lean: cada caractere vira um caractere. Ficam de fora os casos que dependem do contexto (`Σ` no fim da palavra) ou mudam o tamanho (`İ`); neles, o resultado difere do polars.
10. **`rank` devolve `int64`, e `rankAverage` devolve `float64`.** No polars é uma função só, e o tipo depende do método.
11. **Data inválida não compila.** `Timestamp.datetime` exige `ValidDatetime` e devolve `Timestamp`, sem `Option`; não há `datetime?`.

Escolhidas sem consulta, em 14/dez/2026:

12. **`min` e `max` entre `0.0` e `-0.0` ficam com o primeiro.** Os dois são iguais (`==`), e o polars não fixa qual sai: para `[0.0, -0.0]` em `float64`, o motor comum devolve `-0.0` e o de streaming, `0.0`.
13. **`fullJoin` e `crossJoin` são verbos próprios**, como `semiJoin` e `antiJoin`. No polars são valores de `how`, mas aqui o schema do resultado está no tipo e muda com eles.
14. **`left_on` e `right_on` viram um valor, `leftRight a b`**, passado no lugar de `on`. Assim os dois vêm sempre juntos, sem `on`, e servem a todos os joins. No polars, esquecer um deles ou misturar com `on` é erro ao executar.
15. **`joinWith` é um verbo à parte de `join`.** O schema do resultado depende das opções, e pôr isso em `join` mudaria a assinatura dele e os enunciados de `toRows_join…`.

16. **A direção de cada chave de `topK` é `key e (reverse := true)`**, não `asc` e `desc`: em `top_k` ela já vem do verbo.
17. **`round` arredonda o meio para o par, e `abs` de `-0.0` dá `0.0`**, como no polars. Antes, `2.5` dava `3` e `-0.0` ficava como estava.

Aprovada pelo usuário em 15/dez/2026:

18. **`%` e `tdiv` seguem o Lean e truncam; `floorDiv` e `floorMod` arredondam para baixo.** No pacote Python, `//` e `%` são `floorDiv` e `floorMod`, como no Python e no polars.

## Limites conhecidos

1. **Muitas colunas novas de uma vez não compilam numa tabela larga.** `withColumns` e `withWindows` falham na instância `Upsert`. Numa tabela de 19 colunas passam até 23 novas; numa de 60, 16; numa de 100, 10. Acima disso, divida em duas chamadas.
2. **O fuso de uma coluna `timestamp` do Parquet se perde.** Uma coluna marcada como UTC (`isAdjustedToUTC = true`) é lida como `timestamp` sem fuso, sem aviso. O instante fica certo, mas a marca some, e o arquivo regravado sai com `isAdjustedToUTC = false`.
