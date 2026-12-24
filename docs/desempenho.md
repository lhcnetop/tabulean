# Desempenho da API contra o melhor polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

**23/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. Cada lado roda a consulta em todos os seus modos, e o mais rápido vem na frente, em **negrito**. A razão é o nosso mais rápido ÷ o mais rápido do polars: abaixo de 1, o Tabulean foi mais rápido.

- **Tabulean:** `eager` são os verbos do `DataFrame`; `lazy`, o plano (`df.lazy … run`, ou `scanParquet`); `readWhere`, a leitura que pula grupos de linhas pelas estatísticas. Onde só há `eager`, falta esse nó no plano: ele não tem `join`, janelas, `unique`, `unpivot`, `concat`, `topK` nem `agg` do frame todo.
- **polars:** `eager`; `lazy`, o motor em memória; e `streaming`.
- **Teto:** o tempo de um kernel interno do Tabulean que já faz a consulta numa passada. Quem usa a API não o alcança: **não conta como tempo nosso**, só mostra quanto falta ligar.

**Até 23/12/2026, esta página comparava só com o eager**, e isso exagerava as nossas vitórias. Os números antigos não se comparam com estes.

Medidas de novo em 23/12/2026: `filter` com duas condições, depois `len` e `sum`; `group_by` de duas chaves `int64`: `len`, `sum`; `min` e `max` de texto no frame todo; `join` à esquerda com 265 zonas; `unique` de duas colunas `int64`; `min` e `max` de `float32` no frame todo; `join` semi por texto, com `nulls_equal`.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19× | 7 de 78 | 2.19× | 1.99× | 10 de 78 |
| 16 | 1.59× | 14 de 78 | 1.59× | 0.97× | 40 de 78 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto |
|---|---|---|---:|---:|---|---|---:|---:|
| Ler 10 colunas de Parquet (da memória) | **eager 54.2**, lazy 54.7 | **lazy 35.3**, eager 35.4, streaming 35.4 | 1.53× | - | **eager 22.8**, lazy 22.8 | **streaming 13.6**, eager 13.7, lazy 13.9 | 1.67× | - |
| Gravar 10 colunas em Parquet, Snappy (na memória) | **eager 293** | **eager 222**, streaming 222, lazy 225 | 1.32× | - | **eager 63.7** | **lazy 85.3**, eager 85.4, streaming 86.9 | 0.75× | - |
| `filter` com duas condições | **eager 34.8**, lazy 34.9 | **eager 8.56**, lazy 8.71, streaming 8.84 | 4.06× | - | **eager 10.5**, lazy 10.7 | **lazy 7.74**, eager 7.74, streaming 7.76 | 1.36× | - |
| Do arquivo (na memória): `filter`, 3 das colunas | **readWhere 18.7**, eager 18.8, lazy 19.0 | **streaming 4.41**, lazy 4.68, eager 8.14 | 4.25× | - | **eager 9.88**, readWhere 10.2, lazy 10.4 | **streaming 1.73**, lazy 1.97, eager 4.79 | 5.73× | - |
| Do arquivo (na memória): `group_by` de uma chave `int64`: `len`, `sum`, `mean` | **eager 37.6**, lazy 66.6 | **streaming 19.6**, eager 31.7, lazy 31.9 | 1.92× | - | **eager 12.1**, lazy 24.4 | **streaming 6.26**, eager 16.4, lazy 17.9 | 1.94× | - |
| `filter` com duas condições, depois `len` e `sum` | **eager 20.3**, lazy 20.4 | **streaming 1.71**, lazy 2.67, eager 2.73 | 11.87× | 14.8 | **lazy 5.07**, eager 5.22 | **streaming 1.60**, lazy 2.44, eager 2.62 | 3.16× | 3.27 |
| `filter`, depois `mean` de `a / b` | **lazy 40.2**, eager 40.5 | **streaming 2.87**, lazy 4.86, eager 5.17 | 14.01× | 9.82 | **lazy 17.6**, eager 17.9 | **streaming 3.73**, lazy 5.15, eager 5.80 | 4.73× | 2.82 |
| `filter`, depois `group_by` de uma chave `int64`: `len`, `sum` | **lazy 19.3**, eager 19.4 | **streaming 4.23**, lazy 4.46, eager 4.85 | 4.58× | 17.4 | **lazy 5.36**, eager 5.37 | **streaming 2.71**, lazy 5.09, eager 5.60 | 1.98× | 2.29 |
| `group_by` de uma chave `int64` e os 10 maiores totais | **eager 14.7**, lazy 14.8 | **streaming 11.9**, lazy 14.8, eager 15.4 | 1.24× | 14.4 | **eager 2.22**, lazy 2.25 | **streaming 2.86**, lazy 8.08, eager 8.40 | 0.78× | 1.93 |
| `with_columns` com uma expressão aritmética | **lazy 14.3**, eager 14.3 | **lazy 1.88**, streaming 2.48, eager 2.62 | 7.64× | - | **eager 3.05**, lazy 3.21 | **lazy 1.93**, streaming 2.39, eager 2.54 | 1.58× | - |
| `sum` e `mean` no frame todo | **eager 6.92** | **eager 0.69**, lazy 0.70, streaming 0.84 | 10.02× | - | **eager 0.93** | **eager 0.51**, lazy 0.53, streaming 0.59 | 1.82× | - |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | **eager 26.8**, lazy 27.0 | **streaming 13.6**, lazy 21.5, eager 22.0 | 1.97× | - | **eager 4.24**, lazy 4.24 | **streaming 2.96**, lazy 10.9, eager 11.1 | 1.43× | - |
| `group_by` de uma chave `int64`: `min`, `max` | **lazy 30.2**, eager 30.3 | **lazy 13.2**, eager 13.4, streaming 14.4 | 2.29× | - | **eager 4.87**, lazy 5.04 | **streaming 2.81**, lazy 8.26, eager 8.31 | 1.73× | - |
| `group_by` de duas chaves `int64`: `len`, `sum` | **lazy 66.5**, eager 66.7 | **streaming 19.9**, eager 34.8, lazy 35.0 | 3.34× | - | **eager 16.9**, lazy 17.0 | **streaming 7.64**, lazy 12.8, eager 13.0 | 2.21× | - |
| `group_by` de uma chave de texto: `len`, `sum` | **lazy 15.6**, eager 15.7 | **streaming 8.01**, lazy 8.07, eager 8.09 | 1.95× | - | **lazy 2.39**, eager 2.39 | **streaming 1.54**, lazy 1.73, eager 1.74 | 1.55× | - |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | **eager 26.8**, lazy 27.1 | **streaming 18.5**, lazy 20.1, eager 20.5 | 1.45× | - | **eager 8.01**, lazy 8.02 | **streaming 3.52**, lazy 10.4, eager 10.5 | 2.28× | - |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | **lazy 33.1**, eager 33.5 | **lazy 14.0**, eager 14.1, streaming 17.0 | 2.37× | - | **eager 8.33**, lazy 8.52 | **eager 9.02**, lazy 9.02, streaming 11.8 | 0.92× | - |
| `group_by` de uma chave `int64`: `std` de `float64` | **eager 71.6**, lazy 71.9 | **streaming 11.8**, eager 19.5, lazy 19.7 | 6.08× | - | **lazy 15.0**, eager 15.0 | **streaming 2.31**, lazy 8.14, eager 8.48 | 6.47× | - |
| `group_by` de uma chave `int64`: `min`, `max` de texto | **eager 143**, lazy 144 | **streaming 22.2**, eager 80.2, lazy 81.6 | 6.43× | - | **eager 23.0**, lazy 23.2 | **streaming 3.77**, lazy 15.3, eager 15.7 | 6.10× | - |
| `min` e `max` de texto no frame todo | **eager 8.26** | **eager 24.1**, lazy 24.3, streaming 24.6 | 0.34× | - | **eager 1.14** | **eager 2.94**, streaming 3.06, lazy 3.36 | 0.39× | - |
| `join` à esquerda com 265 zonas | **eager 37.4** | **eager 17.0**, lazy 17.0, streaming 28.4 | 2.20× | - | **eager 6.85** | **streaming 5.30**, eager 5.32, lazy 5.56 | 1.29× | - |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | **eager 54.6** | **eager 18.5**, lazy 18.5, streaming 30.2 | 2.96× | - | **eager 12.1** | **eager 6.69**, lazy 6.82, streaming 7.73 | 1.82× | - |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | **eager 61.4** | **lazy 32.1**, eager 32.2, streaming 35.9 | 1.91× | - | **eager 9.49** | **streaming 10.2**, eager 14.9, lazy 14.9 | 0.93× | - |
| `join` cruzado com uma tabela de 3 linhas | **eager 190** | **streaming 40.3**, lazy 72.2, eager 73.3 | 4.71× | - | **eager 93.1** | **streaming 38.2**, lazy 53.4, eager 58.0 | 2.44× | - |
| `unique` de duas colunas `int64` | **eager 20.6** | **streaming 15.9**, lazy 23.7, eager 24.6 | 1.30× | - | **eager 9.30** | **streaming 5.85**, lazy 11.2, eager 11.9 | 1.59× | - |
| `value_counts` de uma coluna `int64` | **lazy 5.11**, eager 5.18 | **lazy 6.44**, eager 6.82, streaming 9.78 | 0.79× | 4.88 | **eager 0.89**, lazy 0.90 | **streaming 2.05**, lazy 6.59, eager 6.86 | 0.43× | 0.69 |
| `sort` decrescente por uma coluna `float64` | **eager 326**, lazy 330 | **eager 106**, lazy 107, streaming 112 | 3.07× | - | **lazy 67.0**, eager 67.3 | **lazy 69.6**, eager 71.0, streaming 82.7 | 0.96× | - |
| `sort` por uma coluna de texto (3 colunas) | **lazy 260**, eager 261 | **streaming 204**, eager 425, lazy 429 | 1.27× | - | **lazy 56.7**, eager 57.2 | **streaming 39.3**, lazy 80.4, eager 81.5 | 1.44× | - |
| `filter` por igualdade de texto (3 colunas) | **lazy 19.2**, eager 19.4 | **eager 3.62**, lazy 3.65, streaming 3.80 | 5.30× | - | **lazy 4.98**, eager 5.30 | **eager 1.99**, lazy 1.99, streaming 2.02 | 2.51× | - |
| `concat` do frame com ele mesmo | **eager 40.8** | **eager 0.03**, lazy 0.05, streaming 0.21 | 1632.86× | - | **eager 20.2** | **eager 0.04**, lazy 0.05, streaming 0.24 | 563.98× | - |
| `str.len_chars` | **eager 9.45**, lazy 9.52 | **eager 4.32**, lazy 4.41, streaming 4.68 | 2.19× | - | **eager 3.00**, lazy 3.02 | **streaming 1.79**, eager 4.34, lazy 4.39 | 1.67× | - |
| `str.contains` (literal) em texto ASCII | **eager 41.0**, lazy 41.0 | **eager 29.4**, lazy 29.6, streaming 29.8 | 1.39× | - | **lazy 4.91**, eager 5.01 | **streaming 4.38**, lazy 29.5, eager 29.6 | 1.12× | - |
| `str.to_lowercase` em texto com acentos | **lazy 82.3**, eager 82.9 | **eager 80.9**, lazy 81.2, streaming 81.7 | 1.02× | - | **eager 18.1**, lazy 18.2 | **streaming 10.8**, lazy 80.8, eager 81.0 | 1.68× | - |
| `dt.hour` | **eager 9.12**, lazy 9.27 | **lazy 26.0**, eager 26.0, streaming 26.4 | 0.35× | - | **eager 1.93**, lazy 1.99 | **streaming 3.87**, eager 25.9, lazy 26.0 | 0.50× | - |
| `dt.truncate` de uma hora | **lazy 15.4**, eager 15.6 | **eager 4.10**, lazy 4.11, streaming 4.40 | 3.75× | - | **lazy 2.85**, eager 2.98 | **streaming 1.69**, eager 4.16, lazy 4.18 | 1.69× | - |
| `cum_sum().over(...)` por zona | **eager 17.4** | **lazy 28.9**, eager 29.1, streaming 51.0 | 0.60× | - | **eager 11.1** | **lazy 21.6**, eager 21.8, streaming 23.9 | 0.51× | - |
| `shift(1).over(...)` por zona | **eager 38.3** | **eager 27.4**, lazy 27.5, streaming 49.8 | 1.40× | - | **eager 22.1** | **streaming 21.3**, lazy 25.5, eager 26.0 | 1.04× | - |
| `n_unique().over(...)` de uma coluna `int64`, por zona | **eager 24.3** | **eager 21.9**, lazy 22.0, streaming 33.6 | 1.11× | - | **eager 8.87** | **streaming 10.4**, lazy 10.9, eager 11.1 | 0.85× | - |
| `median().over(...)` de uma coluna `float64`, por zona | **eager 39.6** | **lazy 17.2**, eager 17.6, streaming 18.0 | 2.30× | - | **eager 11.3** | **eager 9.91**, lazy 10.0, streaming 11.6 | 1.14× | - |
| `rank` (`min`) de uma coluna `float64` | **eager 102** | **eager 58.0**, lazy 58.2, streaming 81.5 | 1.76× | - | **eager 38.5** | **eager 38.1**, lazy 39.1, streaming 63.7 | 1.01× | - |
| `rank` (`min`) com `over(...)` por zona | **eager 142** | **lazy 53.3**, eager 54.0, streaming 74.8 | 2.66× | - | **eager 33.9** | **streaming 33.3**, lazy 34.0, eager 34.3 | 1.02× | - |
| `round` com uma casa decimal | **eager 19.6**, lazy 19.7 | **lazy 2.97**, eager 2.98, streaming 4.17 | 6.60× | - | **lazy 3.15**, eager 3.24 | **streaming 1.56**, eager 2.96, lazy 2.99 | 2.01× | - |
| `abs` de `float64` | **lazy 2.76**, eager 2.81 | **lazy 0.89**, eager 0.99, streaming 1.23 | 3.12× | - | **eager 2.45**, lazy 2.46 | **lazy 1.03**, eager 1.25, streaming 1.38 | 2.38× | - |
| `clip` de `float64`, com os dois limites | **eager 3.78**, lazy 3.84 | **lazy 1.86**, eager 1.92, streaming 2.51 | 2.03× | - | **eager 2.44**, lazy 2.49 | **streaming 1.55**, lazy 1.85, eager 2.03 | 1.57× | - |
| `ceil` de `float64` | **lazy 10.2**, eager 10.2 | **lazy 0.82**, eager 0.94, streaming 1.23 | 12.36× | - | **eager 2.48**, lazy 2.54 | **lazy 1.04**, eager 1.27, streaming 1.46 | 2.38× | - |
| `filter` com `is_in` de 6 valores `int64` | **eager 47.7**, lazy 48.1 | **eager 9.63**, lazy 9.81, streaming 10.6 | 4.96× | - | **lazy 12.7**, eager 12.8 | **lazy 8.12**, streaming 8.12, eager 8.18 | 1.57× | - |
| `min` e `max` de `float32` no frame todo | **eager 1.28** | **eager 0.31**, lazy 0.31, streaming 0.36 | 4.16× | - | **eager 0.22** | **streaming 0.15**, eager 0.19, lazy 0.19 | 1.50× | - |
| `top_k` de 1000 linhas por uma coluna `float64` | **eager 13.5**, lazy 331 | **streaming 8.99**, eager 9.45, lazy 9.50 | 1.50× | - | **eager 7.24**, lazy 66.3 | **streaming 4.20**, eager 7.94, lazy 8.12 | 1.72× | - |
| `unpivot` de 3 colunas `float64` | **eager 25.0** | **eager 12.4**, lazy 12.9, streaming 13.4 | 2.01× | - | **eager 18.2** | **lazy 12.7**, eager 12.8, streaming 13.6 | 1.43× | - |
| `join` semi com 6 zonas | **eager 50.8** | **eager 22.4**, lazy 22.4, streaming 24.2 | 2.27× | - | **eager 17.9** | **streaming 9.08**, lazy 9.29, eager 9.41 | 1.97× | - |
| `join` semi por texto, com `nulls_equal` | **eager 27.5** | **streaming 10.9**, lazy 12.4, eager 13.3 | 2.52× | - | **eager 8.17** | **streaming 3.83**, lazy 5.70, eager 6.04 | 2.13× | - |
| `str.to_uppercase` em texto ASCII | **eager 32.3**, lazy 32.4 | **eager 46.5**, lazy 46.6, streaming 46.8 | 0.69× | - | **lazy 7.99**, eager 8.12 | **streaming 6.28**, lazy 46.3, eager 46.6 | 1.27× | - |
| `str.to_uppercase` em texto com acentos | **eager 91.2**, lazy 91.5 | **eager 86.3**, streaming 86.4, lazy 86.7 | 1.06× | - | **eager 19.0**, lazy 19.7 | **streaming 11.5**, lazy 85.5, eager 86.1 | 1.64× | - |
| `str.replace_all` (literal) em texto ASCII | **lazy 70.4**, eager 70.9 | **eager 48.8**, lazy 48.9, streaming 49.2 | 1.44× | - | **lazy 13.7**, eager 13.7 | **streaming 7.72**, lazy 48.9, eager 49.1 | 1.78× | - |
| `str.strip_chars` com 2 caracteres | **lazy 65.7**, eager 66.4 | **lazy 36.8**, eager 37.0, streaming 37.4 | 1.78× | - | **lazy 13.5**, eager 13.5 | **streaming 4.86**, lazy 37.0, eager 37.1 | 2.77× | - |
| `str.head` em texto com acentos | **lazy 69.6**, eager 69.7 | **lazy 10.8**, eager 10.8, streaming 12.0 | 6.44× | - | **eager 14.1**, lazy 14.3 | **streaming 3.70**, lazy 11.0, eager 11.1 | 3.81× | - |
| `dt.second` | **lazy 9.08**, eager 9.11 | **eager 26.3**, lazy 26.5, streaming 26.7 | 0.34× | - | **lazy 1.92**, eager 1.95 | **streaming 3.84**, lazy 26.1, eager 26.2 | 0.50× | - |
| `dt.ordinal_day` | **lazy 33.0**, eager 33.1 | **eager 22.8**, lazy 22.9, streaming 23.1 | 1.45× | - | **lazy 4.57**, eager 4.58 | **streaming 3.48**, eager 22.6, lazy 22.8 | 1.31× | - |
| `shift(1)` sem `over` | **eager 1.17** | **lazy 0.04**, eager 0.05, streaming 0.56 | 26.77× | - | **eager 1.16** | **lazy 0.08**, eager 0.08, streaming 0.87 | 15.11× | - |
| `diff` de `int64` sem `over` | **eager 1.78** | **lazy 0.82**, eager 1.14, streaming 2.28 | 2.16× | - | **eager 1.80** | **lazy 0.93**, eager 1.26, streaming 2.05 | 1.94× | - |
| `cum_max` sem `over` | **eager 15.0** | **eager 6.99**, lazy 7.03, streaming 14.5 | 2.14× | - | **eager 4.68** | **streaming 3.15**, eager 6.98, lazy 7.00 | 1.49× | - |
| `forward_fill` sem `over` | **eager 11.2** | **streaming 0.80**, eager 5.35, lazy 5.38 | 14.04× | - | **eager 4.45** | **streaming 0.85**, eager 5.36, lazy 5.47 | 5.21× | - |
| `rolling_sum` com janela de 7 linhas | **eager 10.5** | **eager 13.7**, lazy 13.8, streaming 15.2 | 0.76× | - | **eager 2.80** | **streaming 2.90**, eager 13.7, lazy 13.7 | 0.96× | - |
| `rolling_sum` com janela de 100 linhas | **eager 27.0** | **eager 13.7**, lazy 13.8, streaming 15.2 | 1.96× | - | **eager 4.06** | **streaming 2.75**, eager 13.6, lazy 13.7 | 1.48× | - |
| `rolling_max` com janela de 7 linhas | **eager 28.5** | **lazy 1.87**, eager 1.94, streaming 3.19 | 15.29× | - | **eager 3.55** | **lazy 1.92**, eager 1.97, streaming 2.13 | 1.85× | - |
| `rolling_max` com janela de 100 linhas | **eager 21.6** | **lazy 2.85**, eager 2.89, streaming 4.17 | 7.57× | - | **eager 3.24** | **streaming 2.10**, lazy 2.88, eager 2.90 | 1.54× | - |
| `a - b` entre duas colunas `int64` | **eager 1.86**, lazy 1.93 | **lazy 1.29**, eager 1.35, streaming 1.85 | 1.44× | - | **lazy 2.97**, eager 2.97 | **lazy 1.63**, eager 1.76, streaming 1.97 | 1.82× | - |
| `a % b` entre duas colunas `int64` | **eager 5.53**, lazy 5.61 | **eager 3.83**, lazy 3.84, streaming 4.28 | 1.45× | - | **lazy 3.14**, eager 3.21 | **streaming 2.30**, eager 3.93, lazy 4.03 | 1.37× | - |
| `a // b` entre duas colunas `int64` | **lazy 5.71**, eager 5.74 | **lazy 4.07**, eager 4.11, streaming 4.58 | 1.40× | - | **eager 3.19**, lazy 3.21 | **streaming 2.18**, eager 4.17, lazy 4.27 | 1.47× | - |
| `a % 7` de uma coluna `int64` | **lazy 5.69**, eager 5.71 | **eager 5.40**, lazy 5.50, streaming 5.91 | 1.05× | - | **lazy 2.60**, eager 2.62 | **streaming 1.69**, eager 5.44, lazy 5.47 | 1.54× | - |
| `a // 7` de uma coluna `int64` | **eager 4.84**, lazy 4.90 | **lazy 1.78**, eager 1.87, streaming 2.15 | 2.72× | - | **eager 2.52**, lazy 2.56 | **streaming 1.58**, eager 1.84, lazy 1.86 | 1.60× | - |
| `a < b` entre duas colunas `int64` | **lazy 3.03**, eager 3.12 | **lazy 0.58**, eager 0.61, streaming 0.76 | 5.19× | - | **eager 1.06**, lazy 1.06 | **eager 0.61**, lazy 0.67, streaming 0.69 | 1.73× | - |
| `a < b` entre duas colunas `float64` | **eager 6.95**, lazy 6.95 | **lazy 0.62**, eager 0.62, streaming 0.81 | 11.19× | - | **eager 1.42**, lazy 1.44 | **eager 0.63**, lazy 0.66, streaming 0.68 | 2.24× | - |
| `a < b` entre duas colunas de data e hora | **lazy 3.10**, eager 3.14 | **eager 0.64**, lazy 0.65, streaming 0.83 | 4.82× | - | **eager 1.05**, lazy 1.06 | **eager 0.62**, streaming 0.65, lazy 0.70 | 1.70× | - |
| `a == b` entre duas colunas de texto | **lazy 11.2**, eager 11.3 | **lazy 2.37**, eager 2.37, streaming 2.55 | 4.73× | - | **lazy 1.90**, eager 1.94 | **streaming 1.76**, eager 2.42, lazy 2.44 | 1.08× | - |
| `abs(a - b) <= 30` entre duas colunas `int64` | **eager 4.71**, lazy 4.76 | **streaming 1.86**, lazy 2.90, eager 2.95 | 2.53× | - | **eager 1.18**, lazy 1.20 | **streaming 2.40**, lazy 3.24, eager 3.86 | 0.49× | - |
| `min_horizontal` de duas colunas `int64` | **lazy 2.17**, eager 2.38 | **lazy 1.42**, eager 1.53, streaming 1.91 | 1.52× | - | **eager 2.57**, lazy 3.08 | **lazy 1.62**, eager 1.75, streaming 1.95 | 1.59× | - |
| `(a - b).dt.total_days` entre duas colunas de data e hora | **lazy 4.62**, eager 4.67 | **streaming 2.97**, lazy 3.20, eager 3.24 | 1.56× | - | **eager 2.60**, lazy 2.66 | **streaming 2.74**, lazy 3.34, eager 3.53 | 0.95× | - |

## Como foi medido

- Só a API pública dos dois lados, com os dados já na memória; a coluna do teto é a única exceção. Cada consulta do polars é escrita uma vez e roda como `DataFrame` (eager), num só plano com `collect(engine="in-memory")` (lazy) e com `collect(engine="streaming")`, que é o que `collect()` escolhe sozinho nesta versão. A leitura usa `read_parquet` e `scan_parquet`; a gravação, `write_parquet` e `sink_parquet`.
- O tempo vai até o resultado inteiro estar pronto, com todas as linhas e colunas. A soma que o confere fica fora do tempo, dos dois lados, e fora do plano: dentro dele, o otimizador tiraria o `sort` e as colunas que a soma não usa.
- O resultado do polars fica como ele o entrega. `shift` e `concat` não copiam nada: devolvem pedaços que apontam para os dados de entrada, e por isso levam centésimos de milissegundo.
- Tempos abaixo de 1 ms dizem pouco: ali pesa o custo fixo de montar a consulta.
- O Tabulean limita as threads com `LEAN_NUM_THREADS` e o polars com `POLARS_MAX_THREADS`. Cada combinação roda num processo próprio.
- Todos os resultados conferem entre si, os de todos os modos do Tabulean e do polars: número de linhas e soma de uma coluna, com tolerância relativa de 1e-9. É uma conferência leve; a igualdade linha a linha está nos testes da API.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta.

## Como medir

Cada consulta tem um conjunto de dados e etiquetas: `io`, `filtro`, `aritmetica`, `agregacao`, `group_by`, `join`, `unique`, `ordenacao`, `remodelar`, `str`, `dt`, `janela`, `texto`, `duas-colunas` e `nulos`. `python -I scripts/bench.py listar` mostra todas.

A cada PR que mexe em desempenho, basta o conjunto rápido, com ao menos uma consulta de cada família, mais as etiquetas que o PR toca:

```bash
lake build api-bench
python -I scripts/bench.py run taxi_2023_01_snappy.parquet --conjunto rapido --etiqueta str --antes docs/desempenho.md --versao main
```

O conjunto rápido leva cerca de 45 segundos, com 1 e com 16 threads, e o completo, um minuto e meio. O resultado sai na tela; a última coluna traz os tempos desta página. Para comparar de verdade, meça as duas versões no mesmo dia, com o computador livre.

- `--saida docs/desempenho.md` troca na tabela só as linhas medidas.
- `--so rank rank_over` mede só essas consultas. `--so`, `--conjunto` e `--etiqueta` se somam.
- `--conjunto completo`, ou nenhuma dessas opções, mede tudo e, com `--saida`, reescreve esta página inteira, inclusive os textos. É para antes de uma versão.
- `explica`, no lugar de `run`, mostra o plano do polars: confira o de toda consulta nova. As regras para escrever uma estão em `scripts/bench_modos.py`.
- `--rodadas 3` mede três vezes, fica com o melhor tempo e avisa o que variou.
- `--dados h2o` mede as consultas do H2O db-benchmark: a tabela e os comandos estão em [desempenho-h2o.md](desempenho-h2o.md).
- `--dados parquet` mede a leitura e a gravação de arquivos sintéticos: veja [desempenho-parquet.md](desempenho-parquet.md).
- `--dados tpch` mede 20 das 22 consultas do TPC-H: veja [desempenho-tpch.md](desempenho-tpch.md).
- `--memoria` mede a memória em vez do tempo, com as mesmas opções: veja [desempenho-memoria.md](desempenho-memoria.md).
