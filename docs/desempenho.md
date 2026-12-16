# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

**São tempos da `main` em 14/12/2026, não de uma versão publicada:** os PRs até o #132, mais `semiJoin` de texto, `abs` e `clip` nos bits. A última coluna tem os tempos do Tabulean na v0.1.0, com 1 e 16 threads, medidos no mesmo computador e do mesmo jeito. Três rodadas de cada combinação, com o computador livre.

**O que mudou desde a v0.1.** Para comparar, as duas versões também rodaram intercaladas, cinco rodadas de cada:
- Melhorou com 16 threads: `rolling_max` e `rolling_sum` de 100 linhas (17 e 11 vezes mais rápido) e de 7 linhas (2 vezes), `min` e `max` de `float32` (8 vezes), `shift` e `diff` sem `over` (5 vezes), `join` semi por texto com `nulls_equal` (4 a 5 vezes), `rank` com `over` (3 vezes), `filter` por texto (2 vezes), `sort` por `float64` (32% menos tempo), `rank` (17%) e `to_lowercase` com acentos (15%).
- Melhorou com 1 thread: as mesmas janelas (2 a 24 vezes), `min` e `max` de `float32` (6 vezes), `join` semi por texto (4 vezes), `shift`, `diff` e `filter` por texto (3 vezes), `rank` com `over` (2 vezes), `abs` e `clip` (cerca de 40% menos tempo) e `to_lowercase` com acentos (19%).
- Depois dessa comparação melhoraram mais cinco linhas, medidas de novo contra o polars: `min` e `max` de texto no frame todo (8 vezes mais rápido com 16 threads e 5 com 1), `cum_max` e `forward_fill` sem `over` (4 vezes com 16 threads, e cerca de 35% e 45% menos tempo com 1), `unpivot` (3 vezes) e `group_by` por texto (2 vezes).
- Também melhoraram, nas contas por grupo e com `over` por zona: `n_unique` de inteiros de faixa pequena (7 a 8 vezes com 1 thread, e 4 a 5 com 16), `quantile` (5 a 6 vezes e 3 vezes), `median` (6 e 3 vezes) e, com `over`, `cum_sum` (um terço menos tempo), `shift` (um quarto e um quinto menos) e `rank` (5% e 13% menos).
- `unique` de colunas inteiras de faixa pequena ficou 6 vezes mais rápido com 1 thread e 2 vezes com 16, e `std` por grupo, 2,5 vezes com 1 thread e cerca de um quarto menos tempo com 16.
- `rank` ficou 4 vezes mais rápido com 1 thread e 3,5 vezes com 16, e `rank` com `over`, quase 2 vezes com 1 thread e um terço menos tempo com 16. `group_by` de duas chaves inteiras de faixa pequena leva um terço menos tempo com 1 thread e cerca de 40% menos com 16, e `unique` de colunas assim, 20% menos com 1 thread.
- `sort` passou a conferir a ordem pelos valores lidos uma vez por linha. Por uma coluna `float64` leva 12% menos tempo que na v0.1 com 1 thread (antes levava 7% a 11% mais) e 37% menos com 16; por duas chaves, cerca de 40% menos com 1 e com 16 threads. `shift` com `over` ficou 2 vezes mais rápido com 1 thread e 3 vezes com 16, e `diff` com `over` leva 46% e 62% menos tempo.
- `slice`, `head` e `tail` passaram a copiar o texto em bytes, em vez de remontar cada valor: 1 milhão de linhas com texto levam 4,7 ms em vez de 180. As linhas de `sort` por texto e de cinco funções `.str` conferem o resultado com `head`, e é daí que vem o ganho delas: `sort` por texto leva 43% menos tempo com 1 thread e 74% menos com 16, e as funções `.str`, 15% a 33% e 45% a 65% menos.
- Piorou com 1 thread: `filter` com `is_in` (5% a 6%), desde que as linhas de cada coluna são copiadas em blocos paralelos (PR #119). Com 16 threads, ficou mais rápido.
- `value_counts` com 1 thread foi de 4,9 para 5,3 ms, mas isso vem do lugar do código no executável: com os laços alinhados em 64 bytes, as duas versões levam 5,3 ms. O mesmo efeito move outros laços curtos de 6% a 13%.

**Onde ainda estamos longe do polars com 16 threads:** `shift` sem `over` (13 vezes), `abs` e `ceil` (5).

O arquivo lido é o mês regravado em Snappy, com 4 grupos de linhas, como na medição da v0.1. O original da TLC é GZIP num grupo só, e com ele a leitura leva mais tempo nos dois lados: 199 ms contra 107 com 1 thread, e 33 contra 37 com 16.

**14/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

Medidas de novo em 14/12/2026: `group_by` de uma chave de texto: `len`, `sum`; `min` e `max` de texto no frame todo; `unpivot` de 3 colunas `float64`; `cum_max` sem `over`; `forward_fill` sem `over`.

Medidas de novo em 14/12/2026: `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64`; `group_by` de uma chave `int64`: `quantile(0.9)` de `float64`; `n_unique().over(...)` de uma coluna `int64`, por zona; `median().over(...)` de uma coluna `float64`, por zona; `cum_sum().over(...)` por zona; `shift(1).over(...)` por zona; `rank` (`min`) com `over(...)` por zona.

Medidas de novo em 14/12/2026: `unique` de duas colunas `int64`; `group_by` de uma chave `int64`: `std` de `float64`.

Medidas de novo em 14/12/2026: `group_by` de duas chaves `int64`: `len`, `sum`; `unique` de duas colunas `int64`; `rank` (`min`) de uma coluna `float64`; `rank` (`min`) com `over(...)` por zona.

Medidas de novo em 14/12/2026: `sort` decrescente por uma coluna `float64`; `sort` por uma coluna de texto (3 colunas); `top_k` de 1000 linhas por uma coluna `float64`; `shift(1).over(...)` por zona.

Medidas de novo em 14/12/2026: `sort` por uma coluna de texto (3 colunas); `filter` por igualdade de texto (3 colunas); `str.to_uppercase` em texto ASCII; `str.to_uppercase` em texto com acentos; `str.replace_all` (literal) em texto ASCII; `str.strip_chars` com 2 caracteres; `str.head` em texto com acentos.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão | Tabulean na v0.1 (1 e 16) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 58 | 36 | 1.6× | 25 | 15 | 1.7× | 58 e 25 |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 297 | 223 | 1.3× | 62 | 87 | 0.7× | 298 e 61 |
| `filter` com duas condições | 33 | 8.7 | 3.8× | 11 | 7.7 | 1.5× | 33 e 13 |
| `with_columns` com uma expressão aritmética | 18 | 1.7 | 10.3× | 4.3 | 1.9 | 2.3× | 20 e 4.6 |
| `sum` e `mean` no frame todo | 5.7 | 0.7 | 7.6× | 0.9 | 0.6 | 1.5× | 5.7 e 0.9 |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 24 | 21 | 1.1× | 3.9 | 10 | 0.4× | 28 e 4.1 |
| `group_by` de uma chave `int64`: `min`, `max` | 29 | 13 | 2.2× | 4.7 | 7.8 | 0.6× | 30 e 4.7 |
| `group_by` de duas chaves `int64`: `len`, `sum` | 51 | 34 | 1.5× | 20 | 13 | 1.5× | 76 e 34 |
| `group_by` de uma chave de texto: `len`, `sum` | 15 | 8.1 | 1.9× | 2.6 | 1.7 | 1.6× | 33 e 6.8 |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 24 | 20 | 1.2× | 7.2 | 10 | 0.7× | 173 e 25 |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 32 | 14 | 2.4× | 8.3 | 8.8 | 0.9× | 181 e 28 |
| `group_by` de uma chave `int64`: `std` de `float64` | 67 | 21 | 3.1× | 14 | 8.4 | 1.7× | - |
| `group_by` de uma chave `int64`: `min`, `max` de texto | 149 | 81 | 1.8× | 30 | 15 | 2.0× | 154 e 30 |
| `min` e `max` de texto no frame todo | 14 | 24 | 0.6× | 2.1 | 3.1 | 0.7× | 65 e 16 |
| `join` à esquerda com 265 zonas | 38 | 18 | 2.2× | 7.7 | 6.0 | 1.3× | 40 e 7.6 |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 56 | 19 | 3.0× | 13 | 7.4 | 1.8× | 58 e 13 |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 64 | 33 | 2.0× | 11 | 15 | 0.7× | 66 e 11 |
| `join` cruzado com uma tabela de 3 linhas | 185 | 72 | 2.6× | 95 | 56 | 1.7× | 198 e 95 |
| `unique` de duas colunas `int64` | 21 | 23 | 0.9× | 9.6 | 11 | 0.9× | 161 e 24 |
| `value_counts` de uma coluna `int64` | 5.3 | 6.0 | 0.9× | 0.7 | 7.1 | 0.1× | 4.9 e 0.7 |
| `sort` decrescente por uma coluna `float64` | 299 | 105 | 2.8× | 66 | 69 | 0.9× | 334 e 108 |
| `sort` por uma coluna de texto (3 colunas) | 249 | 418 | 0.6× | 62 | 81 | 0.8× | 417 e 266 |
| `filter` por igualdade de texto (3 colunas) | 19 | 3.8 | 5.1× | 5.3 | 2.0 | 2.6× | 61 e 11 |
| `concat` do frame com ele mesmo | 49 | 23 | 2.1× | 21 | 22 | 1.0× | 50 e 22 |
| `str.len_chars` | 14 | 5.4 | 2.6× | 4.4 | 5.3 | 0.8× | 15 e 4.4 |
| `str.contains` (literal) em texto ASCII | 53 | 31 | 1.7× | 8.0 | 31 | 0.3× | 53 e 8.0 |
| `str.to_lowercase` em texto com acentos | 144 | 82 | 1.8× | 28 | 82 | 0.3× | 180 e 34 |
| `dt.hour` | 11 | 27 | 0.4× | 3.7 | 27 | 0.1× | 12 e 3.8 |
| `dt.truncate` de uma hora | 20 | 4.3 | 4.7× | 4.4 | 4.5 | 1.0× | 22 e 4.7 |
| `cum_sum().over(...)` por zona | 20 | 30 | 0.7× | 12 | 23 | 0.5× | 31 e 18 |
| `shift(1).over(...)` por zona | 42 | 30 | 1.4× | 22 | 26 | 0.9× | 109 e 93 |
| `n_unique().over(...)` de uma coluna `int64`, por zona | 23 | 23 | 1.0× | 8.9 | 12 | 0.7× | 187 e 43 |
| `median().over(...)` de uma coluna `float64`, por zona | 40 | 18 | 2.3× | 13 | 11 | 1.2× | 236 e 38 |
| `rank` (`min`) de uma coluna `float64` | 99 | 59 | 1.7× | 39 | 39 | 1.0× | 380 e 169 |
| `rank` (`min`) com `over(...)` por zona | 137 | 54 | 2.6× | 35 | 34 | 1.0× | 559 e 207 |
| `round` com uma casa decimal | 23 | 3.2 | 7.3× | 4.3 | 3.2 | 1.4× | 23 e 4.4 |
| `abs` de `float64` | 6.2 | 0.8 | 7.6× | 3.7 | 0.8 | 4.7× | 11 e 3.6 |
| `clip` de `float64`, com os dois limites | 7.3 | 2.0 | 3.6× | 3.5 | 2.2 | 1.6× | 13 e 4.0 |
| `ceil` de `float64` | 13 | 0.8 | 16.5× | 3.6 | 0.8 | 4.6× | 14 e 3.9 |
| `filter` com `is_in` de 6 valores `int64` | 45 | 9.8 | 4.7× | 13 | 8.6 | 1.5× | 43 e 14 |
| `min` e `max` de `float32` no frame todo | 1.3 | 0.3 | 4.1× | 0.2 | 0.2 | 1.2× | 7.5 e 1.7 |
| `top_k` de 1000 linhas por uma coluna `float64` | 13 | 8.3 | 1.6× | 7.0 | 8.5 | 0.8× | 14 e 7.4 |
| `unpivot` de 3 colunas `float64` | 40 | 14 | 2.8× | 23 | 14 | 1.6× | 120 e 76 |
| `join` semi com 6 zonas | 46 | 22 | 2.1× | 18 | 9.3 | 1.9× | 47 e 17 |
| `join` semi por texto, com `nulls_equal` | 26 | 12 | 2.1× | 8.3 | 5.5 | 1.5× | 110 e 45 |
| `str.to_uppercase` em texto ASCII | 36 | 46 | 0.8× | 9.5 | 46 | 0.2× | 57 e 29 |
| `str.to_uppercase` em texto com acentos | 109 | 87 | 1.2× | 22 | 85 | 0.3× | 126 e 42 |
| `str.replace_all` (literal) em texto ASCII | 71 | 49 | 1.5× | 15 | 49 | 0.3× | 91 e 33 |
| `str.strip_chars` com 2 caracteres | 59 | 37 | 1.6× | 14 | 36 | 0.4× | 79 e 33 |
| `str.head` em texto com acentos | 78 | 11 | 7.1× | 18 | 11 | 1.6× | 96 e 34 |
| `dt.second` | 11 | 27 | 0.4× | 3.9 | 27 | 0.1× | 13 e 3.8 |
| `dt.ordinal_day` | 35 | 24 | 1.5× | 6.0 | 23 | 0.3× | 36 e 6.0 |
| `shift(1)` sem `over` | 5.5 | 0.2 | 26.5× | 2.9 | 0.2 | 12.9× | 16 e 13 |
| `diff` de `int64` sem `over` | 5.4 | 0.9 | 6.3× | 2.9 | 0.9 | 3.4× | 19 e 17 |
| `cum_max` sem `over` | 18 | 7.3 | 2.4× | 5.6 | 7.2 | 0.8× | 28 e 24 |
| `forward_fill` sem `over` | 13 | 5.6 | 2.3× | 5.5 | 5.6 | 1.0× | 25 e 22 |
| `rolling_sum` com janela de 7 linhas | 15 | 14 | 1.1× | 4.3 | 14 | 0.3× | 60 e 11 |
| `rolling_sum` com janela de 100 linhas | 31 | 14 | 2.2× | 5.9 | 14 | 0.4× | 529 e 69 |
| `rolling_max` com janela de 7 linhas | 33 | 2.3 | 14.4× | 5.4 | 2.3 | 2.4× | 66 e 13 |
| `rolling_max` com janela de 100 linhas | 25 | 3.2 | 7.7× | 5.0 | 3.2 | 1.6× | 617 e 79 |

## Como foi medido

- Só a API pública dos dois lados, no modo imediato (sem plano lazy). Cada tempo inclui somar uma coluna do resultado, para forçar o cálculo.
- O Tabulean limita as threads com `LEAN_NUM_THREADS` e o polars com `POLARS_MAX_THREADS`. Cada combinação roda num processo próprio.
- Todos os resultados conferem com os do polars: número de linhas e soma de uma coluna, com tolerância relativa de 1e-9. É uma conferência leve; a igualdade linha a linha está nos testes da API.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta.

## Como medir

Cada consulta tem um conjunto de dados e etiquetas: `io`, `filtro`, `aritmetica`, `agregacao`, `group_by`, `join`, `unique`, `ordenacao`, `remodelar`, `str`, `dt`, `janela`, `texto`, `duas-colunas` e `nulos`. `python -I scripts/bench.py listar` mostra todas.

A cada PR que mexe em desempenho, basta o conjunto rápido, com ao menos uma consulta de cada família, mais as etiquetas que o PR toca:

```bash
lake build api-bench
python -I scripts/bench.py run taxi_2023_01_snappy.parquet --conjunto rapido --etiqueta str --antes docs/desempenho.md --versao main
```

O conjunto rápido leva cerca de 25 segundos, com 1 e com 16 threads, e o completo, cerca de 45 segundos. O resultado sai na tela; a última coluna traz os tempos desta página. Para comparar de verdade, meça as duas versões no mesmo dia, com o computador livre.

- `--saida docs/desempenho.md` troca na tabela só as linhas medidas.
- `--so rank rank_over` mede só essas consultas. `--so`, `--conjunto` e `--etiqueta` se somam.
- `--conjunto completo`, ou nenhuma dessas opções, mede tudo e, com `--saida`, reescreve esta página inteira, inclusive os textos. É para antes de uma versão.
- `--rodadas 3` mede três vezes, fica com o melhor tempo e avisa o que variou.
- `--dados h2o` mede as consultas do H2O db-benchmark: a tabela e os comandos estão em [desempenho-h2o.md](desempenho-h2o.md).
- `--dados parquet` mede a leitura e a gravação de arquivos sintéticos: veja [desempenho-parquet.md](desempenho-parquet.md).
- `--dados tpch` mede 20 das 22 consultas do TPC-H: veja [desempenho-tpch.md](desempenho-tpch.md).
- `--memoria` mede a memória em vez do tempo, com as mesmas opções: veja [desempenho-memoria.md](desempenho-memoria.md).
