# Desempenho da API contra o melhor polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. Cada lado roda a consulta em todos os seus modos, e o mais rápido vem na frente, em **negrito**. A razão é o nosso mais rápido ÷ o mais rápido do polars: abaixo de 1, o Tabulean foi mais rápido.

- **Tabulean:** `eager` são os verbos do `DataFrame`; `lazy`, o plano (`df.lazy … run`, ou `scanParquet`); `readWhere`, a leitura que pula grupos de linhas pelas estatísticas. Onde só há `eager`, falta esse nó no plano: ele não tem `join`, janelas, `unique`, `unpivot`, `concat` nem `topK`.
- **polars:** `eager`; `lazy`, o motor em memória; e `streaming`.
- **Com qualquer número de threads:** a última coluna compara o melhor tempo de cada lado, seja com 1 ou com 16 threads; entre parênteses, com quantas threads o Tabulean e o polars conseguiram o deles. Há consultas em que um lado é mais rápido com 1 thread: ganhar dele só com 16 não é ganhar.
- **Teto:** o tempo de um kernel interno do Tabulean que já faz a consulta numa passada. Quem usa a API não o alcança: **não conta como tempo nosso**, só mostra quanto falta ligar. Onde a API já é mais rápida que ele, o kernel ficou para trás e não falta ligar nada.

**Até 23/12/2026, esta página comparava só com o eager**, e isso exagerava as nossas vitórias. Os números antigos não se comparam com estes.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.07× | 10 de 89 | 2.13× | 1.81× | 18 de 89 |
| 16 | 1.44× | 25 de 89 | 1.53× | 0.78× | 57 de 89 |
| o melhor de 1 e 16 | 1.45× | 24 de 89 | 1.53× | 0.78× | 57 de 89 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto | razão, com qualquer número de threads |
|---|---|---|---:|---:|---|---|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | **eager 54.8**, lazy 55.0 | **eager 35.4**, streaming 35.5, lazy 35.5 | 1.55× | - | **lazy 23.0**, eager 23.2 | **streaming 13.1**, lazy 13.2, eager 14.0 | 1.75× | - | 1.75× (16 e 16) |
| Gravar 10 colunas em Parquet, Snappy (na memória) | **eager 288** | **streaming 221**, eager 221, lazy 222 | 1.30× | - | **eager 61.5** | **lazy 85.9**, eager 87.6, streaming 88.0 | 0.72× | - | 0.72× (16 e 16) |
| `filter` com duas condições | **eager 21.3**, lazy 21.5 | **lazy 8.65**, eager 8.73, streaming 8.88 | 2.46× | - | **eager 8.42**, lazy 8.47 | **lazy 7.61**, streaming 7.63, eager 7.75 | 1.11× | - | 1.11× (16 e 16) |
| Do arquivo (na memória): `filter`, 3 das colunas | **readWhere 13.0**, eager 13.1, lazy 13.4 | **streaming 4.30**, lazy 4.63, eager 7.91 | 3.03× | - | **eager 8.78**, readWhere 8.87, lazy 9.00 | **streaming 1.87**, lazy 2.02, eager 5.04 | 4.70× | - | 4.70× (16 e 16) |
| Do arquivo (na memória): `group_by` de uma chave `int64`: `len`, `sum`, `mean` | **eager 38.7**, lazy 63.1 | **streaming 19.5**, lazy 31.9, eager 32.5 | 1.99× | - | **eager 12.6**, lazy 25.0 | **streaming 6.38**, lazy 17.0, eager 17.3 | 1.97× | - | 1.97× (16 e 16) |
| `filter` com duas condições, depois `len` e `sum` | **lazy 4.57**, eager 8.99 | **streaming 1.83**, lazy 2.64, eager 2.82 | 2.51× | 14.8 | **lazy 1.43**, eager 3.28 | **streaming 1.60**, lazy 2.52, eager 2.58 | 0.89× | 3.45 | 0.89× (16 e 16) |
| `filter` em que passam 1% das linhas, depois `len` e `sum` | **lazy 2.04**, eager 2.57 | **streaming 1.27**, lazy 1.58, eager 6.48 | 1.61× | - | **eager 0.68**, lazy 0.76 | **streaming 0.77**, lazy 1.04, eager 3.21 | 0.88× | - | 0.88× (16 e 16) |
| `filter` em que passam 99% das linhas, depois `len` e `sum` | **lazy 5.33**, eager 18.1 | **streaming 1.68**, lazy 3.69, eager 16.5 | 3.17× | - | **lazy 1.29**, eager 9.40 | **streaming 1.77**, lazy 3.89, eager 16.8 | 0.73× | - | 0.76× (16 e 1) |
| `filter`, depois `mean` de `a / b` | **lazy 14.1**, eager 23.4 | **streaming 2.63**, lazy 4.85, eager 5.22 | 5.34× | 8.95 | **lazy 4.08**, eager 10.7 | **streaming 3.69**, lazy 5.68, eager 5.83 | 1.11× | 2.33 | 1.55× (16 e 1) |
| `filter` em que passam 1% das linhas, depois `select` de 3 colunas, uma calculada | **lazy 2.62**, eager 3.25 | **streaming 2.56**, lazy 2.78, eager 3.52 | 1.02× | - | **lazy 0.76**, eager 0.83 | **streaming 1.64**, lazy 1.79, eager 2.34 | 0.46× | - | 0.46× (16 e 16) |
| `filter` em que passam 17% das linhas, depois `select` de 3 colunas, uma calculada | **lazy 9.12**, eager 11.4 | **streaming 2.90**, lazy 3.28, eager 4.07 | 3.15× | - | **lazy 3.65**, eager 4.53 | **streaming 2.70**, lazy 3.03, eager 3.93 | 1.35× | - | 1.35× (16 e 16) |
| `filter` em que passam 99% das linhas, depois `select` de 3 colunas, uma calculada | **lazy 29.5**, eager 37.8 | **streaming 5.95**, lazy 8.33, eager 10.0 | 4.96× | - | **lazy 12.5**, eager 17.3 | **streaming 6.20**, lazy 8.65, eager 10.3 | 2.02× | - | 2.11× (16 e 1) |
| `filter` em que passam 1% das linhas, `with_columns` e `filter` pela coluna nova | **eager 5.55**, lazy 5.89 | **lazy 6.43**, streaming 6.82, eager 6.85 | 0.86× | - | **eager 1.79**, lazy 1.84 | **streaming 3.41**, lazy 3.61, eager 3.84 | 0.53× | - | 0.53× (16 e 16) |
| `filter` em que passam 99% das linhas, `with_columns` e `filter` pela coluna nova | **lazy 50.5**, eager 124 | **streaming 15.4**, lazy 29.1, eager 30.6 | 3.28× | - | **lazy 20.6**, eager 51.7 | **streaming 28.8**, lazy 29.4, eager 29.6 | 0.71× | - | 1.34× (16 e 1) |
| `filter` em que passam 99% das linhas, depois `with_columns` | **eager 84.4**, lazy 84.5 | **lazy 18.0**, streaming 18.1, eager 18.1 | 4.69× | - | **lazy 34.0**, eager 34.7 | **streaming 17.9**, lazy 18.0, eager 18.2 | 1.90× | - | 1.90× (16 e 16) |
| `filter`, depois `group_by` de uma chave `int64`: `len`, `sum` | **lazy 7.67**, eager 9.34 | **streaming 4.36**, lazy 4.73, eager 4.80 | 1.76× | 17.3 | **lazy 2.79**, eager 3.50 | **streaming 2.61**, lazy 5.04, eager 5.66 | 1.07× | 2.41 | 1.07× (16 e 16) |
| `filter` em que passam 1% das linhas, depois `group_by` de uma chave `int64`: `len`, `sum` | **lazy 2.68**, eager 2.85 | **streaming 2.32**, lazy 2.39, eager 6.78 | 1.15× | - | **lazy 0.89**, eager 0.92 | **streaming 1.55**, lazy 1.85, eager 3.85 | 0.57× | - | 0.57× (16 e 16) |
| `filter` em que passam 99% das linhas, depois `group_by` de uma chave `int64`: `len`, `sum` | **lazy 21.5**, eager 33.7 | **streaming 13.2**, lazy 19.8, eager 31.7 | 1.63× | - | **lazy 7.44**, eager 14.2 | **streaming 4.88**, lazy 14.9, eager 37.1 | 1.52× | - | 1.52× (16 e 16) |
| `filter` em que passam 99% das linhas, depois `group_by` de duas chaves `int64`: `len`, `sum` | **lazy 78.9**, eager 141 | **streaming 21.9**, lazy 40.7, eager 53.2 | 3.60× | - | **lazy 25.1**, eager 49.9 | **streaming 12.3**, lazy 23.7, eager 43.1 | 2.04× | - | 2.04× (16 e 16) |
| `group_by` de uma chave `int64` e os 10 maiores totais | **eager 15.1**, lazy 15.2 | **streaming 11.7**, lazy 14.4, eager 15.3 | 1.29× | 14.9 | **eager 2.44**, lazy 2.48 | **streaming 2.92**, lazy 8.01, eager 8.52 | 0.84× | 2.16 | 0.84× (16 e 16) |
| `with_columns` com uma expressão aritmética | **lazy 13.8**, eager 13.9 | **lazy 1.70**, streaming 2.38, eager 2.57 | 8.15× | - | **lazy 2.68**, eager 2.72 | **lazy 1.81**, eager 2.55, streaming 2.72 | 1.49× | - | 1.58× (16 e 1) |
| `sum` e `mean` no frame todo | **eager 5.66** | **lazy 0.66**, eager 0.67, streaming 0.81 | 8.60× | - | **eager 0.75** | **eager 0.52**, lazy 0.54, streaming 0.67 | 1.44× | - | 1.44× (16 e 16) |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | **eager 28.7**, lazy 29.1 | **streaming 13.4**, eager 21.1, lazy 21.2 | 2.14× | - | **lazy 4.61**, eager 4.72 | **streaming 2.91**, eager 11.0, lazy 11.3 | 1.58× | - | 1.58× (16 e 16) |
| `group_by` de uma chave `int64`: `min`, `max` | **lazy 29.6**, eager 29.7 | **lazy 13.0**, eager 13.6, streaming 14.4 | 2.27× | - | **lazy 4.67**, eager 4.83 | **streaming 2.87**, lazy 8.17, eager 8.18 | 1.63× | - | 1.63× (16 e 16) |
| `group_by` de duas chaves `int64`: `len`, `sum` | **lazy 66.1**, eager 66.2 | **streaming 20.1**, lazy 34.9, eager 35.4 | 3.29× | - | **eager 17.5**, lazy 17.6 | **streaming 7.66**, lazy 14.0, eager 14.6 | 2.29× | - | 2.29× (16 e 16) |
| `group_by` de uma chave de texto: `len`, `sum` | **eager 15.0**, lazy 15.1 | **streaming 8.07**, eager 8.08, lazy 8.19 | 1.86× | - | **lazy 2.32**, eager 2.33 | **streaming 1.61**, eager 1.74, lazy 1.76 | 1.44× | - | 1.44× (16 e 16) |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | **lazy 24.4**, eager 24.5 | **streaming 18.2**, lazy 19.7, eager 19.8 | 1.35× | - | **eager 7.88**, lazy 7.92 | **streaming 3.61**, eager 10.1, lazy 10.4 | 2.18× | - | 2.18× (16 e 16) |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | **eager 29.0**, lazy 29.2 | **eager 13.4**, lazy 13.6, streaming 15.9 | 2.16× | - | **eager 8.21**, lazy 8.38 | **eager 9.08**, lazy 9.28, streaming 11.6 | 0.91× | - | 0.91× (16 e 16) |
| `group_by` de uma chave `int64`: `std` de `float64` | **eager 67.0**, lazy 67.0 | **streaming 11.7**, lazy 19.1, eager 19.5 | 5.73× | - | **lazy 13.4**, eager 13.4 | **streaming 2.31**, eager 8.21, lazy 8.60 | 5.78× | - | 5.78× (16 e 16) |
| `group_by` de uma chave `int64`: `min`, `max` de texto | **lazy 137**, eager 137 | **streaming 22.2**, lazy 81.6, eager 81.6 | 6.17× | - | **lazy 21.9**, eager 22.5 | **streaming 3.79**, lazy 15.1, eager 16.1 | 5.77× | - | 5.77× (16 e 16) |
| `min` e `max` de texto no frame todo | **eager 8.32** | **lazy 24.4**, eager 24.5, streaming 24.9 | 0.34× | - | **eager 1.48** | **streaming 2.87**, eager 3.08, lazy 3.19 | 0.52× | - | 0.52× (16 e 16) |
| `join` à esquerda com 265 zonas | **eager 36.8** | **eager 17.3**, lazy 17.4, streaming 28.1 | 2.13× | - | **eager 6.94** | **eager 5.38**, streaming 5.53, lazy 5.67 | 1.29× | - | 1.29× (16 e 16) |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | **eager 52.9** | **lazy 18.2**, eager 18.2, streaming 29.9 | 2.90× | - | **eager 11.6** | **eager 6.55**, lazy 6.73, streaming 7.95 | 1.77× | - | 1.77× (16 e 16) |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | **eager 60.7** | **lazy 31.5**, eager 31.7, streaming 34.9 | 1.93× | - | **eager 9.57** | **streaming 10.6**, eager 14.5, lazy 14.6 | 0.90× | - | 0.90× (16 e 16) |
| `join` cruzado com uma tabela de 3 linhas | **eager 168** | **streaming 40.3**, lazy 71.6, eager 72.2 | 4.17× | - | **eager 91.5** | **streaming 38.6**, eager 54.4, lazy 54.8 | 2.37× | - | 2.37× (16 e 16) |
| `unique` de duas colunas `int64` | **eager 21.5** | **streaming 16.2**, lazy 24.3, eager 24.5 | 1.33× | - | **eager 9.58** | **streaming 6.24**, lazy 11.4, eager 12.3 | 1.53× | - | 1.53× (16 e 16) |
| `value_counts` de uma coluna `int64` | **eager 5.50**, lazy 5.51 | **lazy 6.45**, eager 6.76, streaming 9.65 | 0.85× | 5.26 | **eager 0.90**, lazy 0.91 | **streaming 2.04**, lazy 6.44, eager 6.66 | 0.44× | 0.72 | 0.44× (16 e 16) |
| `sort` decrescente por uma coluna `float64` | **lazy 307**, eager 308 | **eager 104**, lazy 106, streaming 110 | 2.94× | - | **lazy 66.9**, eager 67.9 | **lazy 70.3**, eager 71.7, streaming 83.9 | 0.95× | - | 0.95× (16 e 16) |
| `sort` por uma coluna de texto (3 colunas) | **eager 264**, lazy 264 | **streaming 201**, eager 417, lazy 433 | 1.31× | - | **lazy 56.0**, eager 56.0 | **streaming 38.7**, lazy 81.9, eager 82.7 | 1.45× | - | 1.45× (16 e 16) |
| `filter` por igualdade de texto (3 colunas) | **eager 14.6**, lazy 14.7 | **eager 3.69**, streaming 3.71, lazy 3.71 | 3.97× | - | **eager 3.62**, lazy 3.82 | **eager 2.02**, lazy 2.02, streaming 2.04 | 1.79× | - | 1.79× (16 e 16) |
| `concat` do frame com ele mesmo | **eager 38.8** | **eager 0.02**, lazy 0.04, streaming 0.23 | 1608.93× | - | **eager 19.9** | **eager 0.03**, lazy 0.06, streaming 0.28 | 589.43× | - | 824.23× (16 e 1) |
| `str.len_chars` | **lazy 9.18**, eager 9.22 | **eager 4.27**, lazy 4.31, streaming 4.57 | 2.15× | - | **lazy 2.93**, eager 3.02 | **streaming 1.67**, eager 4.32, lazy 4.32 | 1.75× | - | 1.75× (16 e 16) |
| `str.contains` (literal) em texto ASCII | **lazy 41.4**, eager 41.4 | **lazy 29.0**, eager 29.1, streaming 29.3 | 1.42× | - | **eager 5.13**, lazy 5.18 | **streaming 4.40**, lazy 29.2, eager 29.5 | 1.17× | - | 1.17× (16 e 16) |
| `str.to_lowercase` em texto com acentos | **lazy 83.5**, eager 83.9 | **eager 79.9**, lazy 80.0, streaming 80.1 | 1.04× | - | **eager 18.4**, lazy 18.4 | **streaming 11.0**, eager 79.9, lazy 80.0 | 1.68× | - | 1.68× (16 e 16) |
| `dt.hour` | **eager 8.71**, lazy 8.94 | **eager 25.7**, lazy 25.7, streaming 26.0 | 0.34× | - | **eager 1.78**, lazy 1.94 | **streaming 3.89**, eager 25.7, lazy 25.7 | 0.46× | - | 0.46× (16 e 16) |
| `dt.truncate` de uma hora | **lazy 15.3**, eager 15.4 | **lazy 4.10**, eager 4.11, streaming 4.37 | 3.73× | - | **lazy 3.01**, eager 3.06 | **streaming 1.63**, eager 4.15, lazy 4.19 | 1.85× | - | 1.85× (16 e 16) |
| `cum_sum().over(...)` por zona | **eager 16.5** | **eager 28.4**, lazy 28.9, streaming 49.5 | 0.58× | - | **eager 10.8** | **eager 20.5**, lazy 21.2, streaming 22.6 | 0.52× | - | 0.52× (16 e 16) |
| `shift(1).over(...)` por zona | **eager 35.6** | **eager 26.3**, lazy 27.0, streaming 49.0 | 1.35× | - | **eager 20.2** | **streaming 21.3**, lazy 25.6, eager 26.0 | 0.95× | - | 0.95× (16 e 16) |
| `n_unique().over(...)` de uma coluna `int64`, por zona | **eager 21.1** | **lazy 21.8**, eager 21.9, streaming 32.8 | 0.97× | - | **eager 8.03** | **streaming 10.5**, eager 10.8, lazy 10.9 | 0.77× | - | 0.77× (16 e 16) |
| `median().over(...)` de uma coluna `float64`, por zona | **eager 35.5** | **eager 17.2**, lazy 17.6, streaming 18.0 | 2.07× | - | **eager 10.8** | **lazy 9.97**, eager 10.0, streaming 11.2 | 1.08× | - | 1.08× (16 e 16) |
| `rank` (`min`) de uma coluna `float64` | **eager 104** | **lazy 57.2**, eager 57.5, streaming 82.8 | 1.82× | - | **eager 37.5** | **eager 37.7**, lazy 38.9, streaming 64.1 | 0.99× | - | 0.99× (16 e 16) |
| `rank` (`min`) com `over(...)` por zona | **eager 139** | **eager 54.1**, lazy 54.1, streaming 73.3 | 2.57× | - | **eager 34.0** | **lazy 33.8**, eager 34.2, streaming 34.5 | 1.01× | - | 1.01× (16 e 16) |
| `round` com uma casa decimal | **lazy 17.3**, eager 17.4 | **eager 2.95**, lazy 2.99, streaming 3.39 | 5.87× | - | **lazy 2.93**, eager 3.14 | **streaming 1.43**, lazy 2.97, eager 3.00 | 2.06× | - | 2.06× (16 e 16) |
| `abs` de `float64` | **lazy 2.63**, eager 2.72 | **lazy 0.82**, eager 1.08, streaming 1.34 | 3.21× | - | **eager 2.50**, lazy 2.53 | **lazy 0.96**, eager 1.17, streaming 1.36 | 2.60× | - | 3.06× (16 e 1) |
| `clip` de `float64`, com os dois limites | **lazy 3.53**, eager 3.67 | **lazy 1.88**, eager 1.92, streaming 2.42 | 1.88× | - | **lazy 2.57**, eager 2.66 | **streaming 1.43**, lazy 1.89, eager 1.94 | 1.80× | - | 1.80× (16 e 16) |
| `ceil` de `float64` | **lazy 9.87**, eager 10.1 | **lazy 0.80**, eager 0.88, streaming 1.32 | 12.34× | - | **lazy 2.70**, eager 2.71 | **lazy 0.96**, eager 1.19, streaming 1.38 | 2.80× | - | 3.37× (16 e 1) |
| `filter` com `is_in` de 6 valores `int64` | **eager 34.9**, lazy 35.1 | **eager 9.57**, lazy 9.62, streaming 10.6 | 3.64× | - | **lazy 11.3**, eager 11.5 | **streaming 8.19**, lazy 8.19, eager 8.19 | 1.38× | - | 1.38× (16 e 16) |
| `min` e `max` de `float32` no frame todo | **eager 1.28** | **eager 0.31**, lazy 0.31, streaming 0.37 | 4.14× | - | **eager 0.23** | **streaming 0.15**, eager 0.19, lazy 0.19 | 1.51× | - | 1.51× (16 e 16) |
| `top_k` de 1000 linhas por uma coluna `float64` | **eager 8.17**, lazy 305 | **streaming 8.90**, lazy 9.00, eager 9.45 | 0.92× | - | **eager 5.94**, lazy 66.4 | **streaming 4.16**, eager 7.98, lazy 8.27 | 1.43× | - | 1.43× (16 e 16) |
| `unpivot` de 3 colunas `float64` | **eager 25.1** | **lazy 12.1**, eager 12.2, streaming 13.4 | 2.08× | - | **eager 17.8** | **eager 12.0**, lazy 12.1, streaming 13.4 | 1.48× | - | 1.48× (16 e 16) |
| `join` semi com 6 zonas | **eager 49.0** | **lazy 22.1**, eager 22.1, streaming 23.8 | 2.22× | - | **eager 17.2** | **streaming 9.13**, lazy 9.32, eager 9.45 | 1.88× | - | 1.88× (16 e 16) |
| `join` semi por texto, com `nulls_equal` | **eager 27.7** | **streaming 11.1**, lazy 12.5, eager 13.5 | 2.50× | - | **eager 8.65** | **streaming 4.07**, lazy 5.86, eager 5.97 | 2.13× | - | 2.13× (16 e 16) |
| `str.to_uppercase` em texto ASCII | **lazy 32.0**, eager 32.1 | **lazy 46.0**, eager 46.1, streaming 46.5 | 0.70× | - | **eager 8.04**, lazy 8.08 | **streaming 6.21**, lazy 46.1, eager 46.4 | 1.29× | - | 1.29× (16 e 16) |
| `str.to_uppercase` em texto com acentos | **eager 90.7**, lazy 91.3 | **streaming 85.3**, eager 85.5, lazy 85.6 | 1.06× | - | **eager 18.6**, lazy 19.7 | **streaming 11.5**, lazy 84.9, eager 85.3 | 1.62× | - | 1.62× (16 e 16) |
| `str.replace_all` (literal) em texto ASCII | **lazy 67.7**, eager 68.1 | **eager 48.0**, lazy 48.0, streaming 48.6 | 1.41× | - | **lazy 13.6**, eager 13.6 | **streaming 7.47**, eager 48.4, lazy 48.6 | 1.82× | - | 1.82× (16 e 16) |
| `str.strip_chars` com 2 caracteres | **eager 64.8**, lazy 64.9 | **lazy 36.3**, eager 36.3, streaming 36.7 | 1.79× | - | **eager 13.4**, lazy 13.5 | **streaming 4.87**, lazy 36.6, eager 36.9 | 2.76× | - | 2.76× (16 e 16) |
| `str.head` em texto com acentos | **lazy 69.6**, eager 69.8 | **lazy 10.7**, eager 10.7, streaming 11.8 | 6.50× | - | **eager 14.2**, lazy 14.4 | **streaming 3.66**, lazy 10.9, eager 11.0 | 3.87× | - | 3.87× (16 e 16) |
| `dt.second` | **lazy 8.80**, eager 8.88 | **eager 26.1**, lazy 26.1, streaming 26.3 | 0.34× | - | **lazy 1.93**, eager 1.99 | **streaming 3.99**, eager 26.2, lazy 26.2 | 0.48× | - | 0.48× (16 e 16) |
| `dt.ordinal_day` | **lazy 32.2**, eager 32.2 | **eager 22.5**, lazy 22.5, streaming 22.8 | 1.43× | - | **eager 4.54**, lazy 4.57 | **streaming 3.23**, eager 22.5, lazy 22.6 | 1.41× | - | 1.41× (16 e 16) |
| `shift(1)` sem `over` | **eager 1.17** | **lazy 0.04**, eager 0.04, streaming 0.58 | 30.75× | - | **eager 1.15** | **lazy 0.07**, eager 0.08, streaming 0.86 | 16.14× | - | 30.29× (16 e 1) |
| `diff` de `int64` sem `over` | **eager 1.59** | **lazy 0.83**, eager 1.16, streaming 2.35 | 1.92× | - | **eager 1.64** | **lazy 1.00**, eager 1.26, streaming 1.84 | 1.64× | - | 1.92× (1 e 1) |
| `cum_max` sem `over` | **eager 14.4** | **eager 6.90**, lazy 6.94, streaming 14.3 | 2.09× | - | **eager 4.42** | **streaming 3.11**, eager 6.97, lazy 7.00 | 1.42× | - | 1.42× (16 e 16) |
| `forward_fill` sem `over` | **eager 9.66** | **streaming 0.85**, eager 5.30, lazy 5.34 | 11.31× | - | **eager 4.43** | **streaming 0.84**, lazy 5.38, eager 5.38 | 5.25× | - | 5.25× (16 e 16) |
| `rolling_sum` com janela de 7 linhas | **eager 10.6** | **lazy 13.5**, eager 13.6, streaming 14.9 | 0.78× | - | **eager 2.90** | **streaming 2.84**, lazy 13.6, eager 13.6 | 1.02× | - | 1.02× (16 e 16) |
| `rolling_sum` com janela de 100 linhas | **eager 26.9** | **lazy 13.6**, eager 13.6, streaming 14.9 | 1.98× | - | **eager 4.09** | **streaming 2.77**, lazy 13.7, eager 13.7 | 1.48× | - | 1.48× (16 e 16) |
| `rolling_max` com janela de 7 linhas | **eager 13.8** | **lazy 1.87**, eager 1.97, streaming 3.18 | 7.39× | - | **eager 2.84** | **lazy 1.86**, eager 2.02, streaming 2.07 | 1.52× | - | 1.52× (16 e 16) |
| `rolling_max` com janela de 100 linhas | **eager 12.2** | **lazy 2.83**, eager 2.85, streaming 4.10 | 4.32× | - | **eager 2.83** | **streaming 2.14**, lazy 2.82, eager 2.86 | 1.32× | - | 1.32× (16 e 16) |
| `a - b` entre duas colunas `int64` | **eager 2.26**, lazy 2.36 | **lazy 1.38**, eager 1.46, streaming 1.91 | 1.64× | - | **lazy 2.89**, eager 2.98 | **lazy 1.53**, eager 1.61, streaming 1.87 | 1.89× | - | 1.64× (1 e 1) |
| `a % b` entre duas colunas `int64` | **lazy 5.75**, eager 5.93 | **lazy 3.80**, eager 3.82, streaming 4.24 | 1.51× | - | **eager 3.15**, lazy 3.22 | **streaming 2.27**, lazy 3.95, eager 3.97 | 1.39× | - | 1.39× (16 e 16) |
| `a // b` entre duas colunas `int64` | **lazy 5.52**, eager 5.80 | **lazy 4.04**, eager 4.05, streaming 4.47 | 1.37× | - | **eager 3.07**, lazy 3.11 | **streaming 2.21**, eager 4.21, lazy 4.30 | 1.39× | - | 1.39× (16 e 16) |
| `a % 7` de uma coluna `int64` | **lazy 5.62**, eager 5.68 | **eager 5.35**, lazy 5.40, streaming 5.68 | 1.05× | - | **lazy 2.57**, eager 2.62 | **streaming 1.55**, eager 5.36, lazy 5.46 | 1.66× | - | 1.66× (16 e 16) |
| `a // 7` de uma coluna `int64` | **eager 4.75**, lazy 4.77 | **lazy 1.80**, eager 1.89, streaming 2.05 | 2.64× | - | **eager 2.52**, lazy 2.63 | **streaming 1.49**, eager 1.84, lazy 1.85 | 1.69× | - | 1.69× (16 e 16) |
| `a < b` entre duas colunas `int64` | **lazy 1.13**, eager 1.20 | **lazy 0.58**, eager 0.58, streaming 0.80 | 1.97× | - | **eager 0.46**, lazy 0.46 | **eager 0.61**, lazy 0.66, streaming 0.67 | 0.75× | - | 0.79× (16 e 1) |
| `a < b` entre duas colunas `float64` | **lazy 2.37**, eager 2.37 | **lazy 0.62**, eager 0.64, streaming 0.83 | 3.82× | - | **eager 0.48**, lazy 0.48 | **eager 0.62**, lazy 0.66, streaming 0.66 | 0.77× | - | 0.77× (16 e 16) |
| `a < b` entre duas colunas de data e hora | **lazy 1.14**, eager 1.14 | **lazy 0.62**, eager 0.63, streaming 0.79 | 1.85× | - | **eager 0.44**, lazy 0.45 | **streaming 0.64**, eager 0.64, lazy 0.65 | 0.70× | - | 0.72× (16 e 1) |
| `a == b` entre duas colunas de texto | **eager 10.9**, lazy 10.9 | **eager 2.16**, lazy 2.23, streaming 2.38 | 5.04× | - | **lazy 1.90**, eager 1.96 | **streaming 1.71**, eager 2.17, lazy 2.22 | 1.11× | - | 1.11× (16 e 16) |
| `abs(a - b) <= 30` entre duas colunas `int64` | **eager 4.18**, lazy 4.20 | **streaming 1.86**, lazy 2.81, eager 3.01 | 2.25× | - | **lazy 1.10**, eager 1.10 | **streaming 2.41**, lazy 3.11, eager 3.85 | 0.46× | - | 0.59× (16 e 1) |
| `min_horizontal` de duas colunas `int64` | **eager 2.19**, lazy 2.25 | **lazy 1.33**, eager 1.43, streaming 1.85 | 1.65× | - | **lazy 2.26**, eager 2.44 | **lazy 1.56**, eager 1.65, streaming 1.96 | 1.45× | - | 1.65× (1 e 1) |
| `(a - b).dt.total_days` entre duas colunas de data e hora | **eager 4.77**, lazy 4.87 | **streaming 3.02**, eager 3.17, lazy 3.17 | 1.58× | - | **eager 2.32**, lazy 2.41 | **streaming 2.83**, lazy 3.19, eager 3.49 | 0.82× | - | 0.82× (16 e 16) |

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
- `python -I scripts/bench_perfil.py`, só no Windows, mostra em que funções uma consulta gasta o tempo.
