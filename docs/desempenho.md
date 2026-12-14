# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

Medição final da v0.1, com o computador livre. Três rodadas de cada combinação.

**O que mudou desde o PR #90.** Os dois códigos rodaram intercalados, cinco rodadas de cada, nas 34 operações que já estavam na tabela:
- Melhorou com 16 threads: `join` (4 a 6 vezes mais rápido), `to_lowercase` com acentos (6 vezes), `min` e `max` de texto no frame todo (4 vezes), `with_columns` (19% menos tempo) e `dt.truncate` (15%).
- Melhorou com 1 thread: `to_lowercase` com acentos (7 vezes), `join` (23% a 40% menos tempo), `sort` por `float64` (17%) e leitura de Parquet (11%).
- Piorou: `group_by` de uma chave `int64` com 1 thread, de 25,7 para 28,0 ms (9%). `rank`, `cum_sum().over(...)` e `min` e `max` de texto por grupo ficaram até 5% mais lentos, perto da variação entre rodadas.

**Onde ainda estamos longe do polars com 16 threads:** `shift` sem `over` (46 vezes), `rolling_max` de 100 linhas (24), `diff` (17), `min` e `max` de `float32` no frame todo (9) e `join` semi por texto com `nulls_equal` (8).

**14/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 58 | 36 | 1.6× | 25 | 15 | 1.7× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 298 | 223 | 1.3× | 61 | 88 | 0.7× |
| `filter` com duas condições | 33 | 8.7 | 3.8× | 13 | 8.0 | 1.7× |
| `with_columns` com uma expressão aritmética | 20 | 1.5 | 13.4× | 4.6 | 1.7 | 2.7× |
| `sum` e `mean` no frame todo | 5.7 | 0.8 | 7.6× | 0.9 | 0.5 | 1.8× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 28 | 22 | 1.3× | 4.1 | 10 | 0.4× |
| `group_by` de uma chave `int64`: `min`, `max` | 30 | 13 | 2.2× | 4.7 | 7.9 | 0.6× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 76 | 35 | 2.2× | 34 | 14 | 2.5× |
| `group_by` de uma chave de texto: `len`, `sum` | 33 | 8.0 | 4.1× | 6.8 | 1.8 | 3.8× |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 173 | 20 | 8.6× | 25 | 10 | 2.5× |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 181 | 14 | 13.1× | 28 | 8.9 | 3.1× |
| `group_by` de uma chave `int64`: `min`, `max` de texto | 154 | 80 | 1.9× | 30 | 15 | 2.0× |
| `min` e `max` de texto no frame todo | 65 | 25 | 2.6× | 16 | 2.9 | 5.5× |
| `join` à esquerda com 265 zonas | 40 | 18 | 2.2× | 7.6 | 6.1 | 1.2× |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 58 | 19 | 3.1× | 13 | 7.2 | 1.9× |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 66 | 32 | 2.0× | 11 | 15 | 0.7× |
| `join` cruzado com uma tabela de 3 linhas | 198 | 73 | 2.7× | 95 | 56 | 1.7× |
| `unique` de duas colunas `int64` | 161 | 23 | 6.9× | 24 | 11 | 2.1× |
| `value_counts` de uma coluna `int64` | 4.9 | 6.1 | 0.8× | 0.7 | 6.2 | 0.1× |
| `sort` decrescente por uma coluna `float64` | 334 | 106 | 3.2× | 108 | 69 | 1.6× |
| `sort` por uma coluna de texto (3 colunas) | 417 | 419 | 1.0× | 266 | 81 | 3.3× |
| `filter` por igualdade de texto (3 colunas) | 61 | 3.6 | 17.0× | 11 | 2.0 | 5.7× |
| `concat` do frame com ele mesmo | 50 | 23 | 2.2× | 22 | 22 | 1.0× |
| `str.len_chars` | 15 | 5.4 | 2.7× | 4.4 | 5.4 | 0.8× |
| `str.contains` (literal) em texto ASCII | 53 | 31 | 1.7× | 8.0 | 31 | 0.3× |
| `str.to_lowercase` em texto com acentos | 180 | 82 | 2.2× | 34 | 83 | 0.4× |
| `dt.hour` | 12 | 27 | 0.5× | 3.8 | 27 | 0.1× |
| `dt.truncate` de uma hora | 22 | 4.4 | 4.9× | 4.7 | 4.4 | 1.1× |
| `cum_sum().over(...)` por zona | 31 | 30 | 1.1× | 18 | 24 | 0.8× |
| `shift(1).over(...)` por zona | 109 | 27 | 4.0× | 93 | 28 | 3.3× |
| `n_unique().over(...)` de uma coluna `int64`, por zona | 187 | 23 | 8.1× | 43 | 12 | 3.5× |
| `median().over(...)` de uma coluna `float64`, por zona | 236 | 17 | 13.6× | 38 | 10 | 3.8× |
| `rank` (`min`) de uma coluna `float64` | 380 | 58 | 6.6× | 169 | 40 | 4.2× |
| `rank` (`min`) com `over(...)` por zona | 559 | 54 | 10.4× | 207 | 35 | 5.9× |
| `round` com uma casa decimal | 23 | 3.3 | 7.1× | 4.4 | 3.2 | 1.4× |
| `abs` de `float64` | 11 | 0.9 | 12.9× | 3.6 | 0.9 | 3.9× |
| `clip` de `float64`, com os dois limites | 13 | 2.1 | 6.1× | 4.0 | 2.2 | 1.8× |
| `ceil` de `float64` | 14 | 0.8 | 16.1× | 3.9 | 0.9 | 4.4× |
| `filter` com `is_in` de 6 valores `int64` | 43 | 9.8 | 4.4× | 14 | 8.5 | 1.7× |
| `min` e `max` de `float32` no frame todo | 7.5 | 0.3 | 23.8× | 1.7 | 0.2 | 8.6× |
| `top_k` de 1000 linhas por uma coluna `float64` | 14 | 8.6 | 1.6× | 7.4 | 8.5 | 0.9× |
| `unpivot` de 3 colunas `float64` | 120 | 14 | 8.4× | 76 | 14 | 5.4× |
| `join` semi com 6 zonas | 47 | 22 | 2.1× | 17 | 9.4 | 1.8× |
| `join` semi por texto, com `nulls_equal` | 110 | 12 | 8.9× | 45 | 5.6 | 8.0× |
| `str.to_uppercase` em texto ASCII | 57 | 46 | 1.2× | 29 | 47 | 0.6× |
| `str.to_uppercase` em texto com acentos | 126 | 87 | 1.4× | 42 | 86 | 0.5× |
| `str.replace_all` (literal) em texto ASCII | 91 | 49 | 1.9× | 33 | 49 | 0.7× |
| `str.strip_chars` com 2 caracteres | 79 | 36 | 2.2× | 33 | 37 | 0.9× |
| `str.head` em texto com acentos | 96 | 11 | 8.9× | 34 | 11 | 3.1× |
| `dt.second` | 13 | 27 | 0.5× | 3.8 | 27 | 0.1× |
| `dt.ordinal_day` | 36 | 24 | 1.5× | 6.0 | 24 | 0.2× |
| `shift(1)` sem `over` | 16 | 0.2 | 87.8× | 13 | 0.3 | 46.2× |
| `diff` de `int64` sem `over` | 19 | 0.8 | 22.7× | 17 | 1.0 | 16.8× |
| `cum_max` sem `over` | 28 | 7.1 | 3.9× | 24 | 7.2 | 3.4× |
| `forward_fill` sem `over` | 25 | 5.5 | 4.5× | 22 | 5.6 | 3.9× |
| `rolling_sum` com janela de 7 linhas | 60 | 14 | 4.3× | 11 | 14 | 0.8× |
| `rolling_sum` com janela de 100 linhas | 529 | 14 | 37.8× | 69 | 14 | 4.9× |
| `rolling_max` com janela de 7 linhas | 66 | 2.3 | 29.4× | 13 | 2.2 | 5.6× |
| `rolling_max` com janela de 100 linhas | 617 | 3.2 | 190.8× | 79 | 3.2 | 24.4× |

## Como foi medido

- Só a API pública dos dois lados, no modo imediato (sem plano lazy). Cada tempo inclui somar uma coluna do resultado, para forçar o cálculo.
- O Tabulean limita as threads com `LEAN_NUM_THREADS` e o polars com `POLARS_MAX_THREADS`. Cada combinação roda num processo próprio.
- Todos os resultados conferem com os do polars: número de linhas e soma de uma coluna, com tolerância relativa de 1e-9. É uma conferência leve; a igualdade linha a linha está nos testes da API.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta.

Para repetir:

```bash
lake build api-bench
python -I scripts/bench.py run yellow_tripdata_2023-01.parquet --saida docs/desempenho.md
```

Com `--rodadas 3`, mede tudo três vezes e fica com o melhor tempo. Com `--so rank rank_over`, mede só essas linhas e troca só elas na tabela.
