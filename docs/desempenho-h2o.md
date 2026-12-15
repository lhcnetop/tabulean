# H2O db-benchmark: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

As consultas do [db-benchmark](https://github.com/duckdblabs/db-benchmark), com dados gerados aqui: dez de `group_by` e cinco de `join`. **Os tempos são provisórios**: uma rodada só.

- Tempos em milissegundos, o melhor de até 5 execuções (até 3 com 100 milhões de linhas), parando quando a soma passa de 4 segundos. "Razão" é Tabulean ÷ polars.
- Só a API pública, no modo imediato, com os dados já na memória. Cada tempo inclui somar uma coluna do resultado. O db-benchmark original mede outra coisa, com o polars em modo streaming e as chaves de texto como categorias: estes números não se comparam com os de lá.
- K é o número de valores de `id1`, `id2`, `id4` e `id5`. `id3` e `id6` têm N/K valores.

**Onde o polars está mais longe:**
- Agrupar por várias chaves quando quase toda linha é um grupo (q10, e q2, q6 e q9 com K=10 mil): de 4 a 80 vezes o tempo do polars com 16 threads, e de 1 para 16 threads o ganho é pouco ou nenhum. A causa não foi investigada.
- `mean` de três colunas por uma chave `int32` (q4): 13 a 22 vezes com 16 threads. As colunas são `int32`; as medições com dados de táxi só usam `int64` e `float64`.
- `join` interno: com a tabela média, leva mais de 3 vezes o tempo do `join` à esquerda com 16 threads (q2 e q3).

## 10 milhões de linhas

<!-- tabela h2o 1e7 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | 93 | 53 | 1.8× | 33 | 11 | 3.0× |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | 319 | 181 | 1.8× | 137 | 84 | 1.6× |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 1320 | 346 | 3.8× | 399 | 121 | 3.3× |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 377 | 50 | 7.6× | 143 | 8.3 | 17.3× |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 1351 | 203 | 6.7× | 324 | 59 | 5.5× |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | 484 | 157 | 3.1× | 139 | 48 | 2.9× |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | 1306 | 309 | 4.2× | 403 | 93 | 4.3× |
| K=100, q8: os dois maiores `v3` de cada `id6` | 878 | 216 | 4.1× | 260 | 193 | 1.3× |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1219 | 233 | 5.2× | 462 | 127 | 3.6× |
| K=100, q10: `sum` de `v3` e `len` pelas seis chaves | 32579 | 1077 | 30.3× | 31663 | 397 | 79.8× |
| K=10 mil, q1: `sum` de `v1` por `id1` | 206 | 146 | 1.4× | 61 | 80 | 0.8× |
| K=10 mil, q2: `sum` de `v1` por `id1` e `id2` | 18033 | 1066 | 16.9× | 17267 | 309 | 55.8× |
| K=10 mil, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 313 | 159 | 2.0× | 82 | 78 | 1.0× |
| K=10 mil, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 460 | 187 | 2.5× | 165 | 54 | 3.1× |
| K=10 mil, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 157 | 122 | 1.3× | 43 | 53 | 0.8× |
| K=10 mil, q6: `median` e `std` de `v3` por `id4` e `id5` | 10609 | 998 | 10.6× | 7308 | 224 | 32.6× |
| K=10 mil, q7: `max` de `v1` menos `min` de `v2` por `id3` | 324 | 133 | 2.4× | 83 | 58 | 1.4× |
| K=10 mil, q8: os dois maiores `v3` de cada `id6` | 845 | 83 | 10.2× | 255 | 101 | 2.5× |
| K=10 mil, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 24318 | 4875 | 5.0× | 17852 | 4031 | 4.4× |
| K=10 mil, q10: `sum` de `v3` e `len` pelas seis chaves | 33541 | 1144 | 29.3× | 32267 | 410 | 78.7× |
| K=100, 5% de nulos, q1: `sum` de `v1` por `id1` | 114 | 70 | 1.6× | 35 | 12 | 3.0× |
| K=100, 5% de nulos, q2: `sum` de `v1` por `id1` e `id2` | 353 | 238 | 1.5× | 142 | 99 | 1.4× |
| K=100, 5% de nulos, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 1383 | 390 | 3.5× | 401 | 101 | 4.0× |
| K=100, 5% de nulos, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 492 | 75 | 6.5× | 154 | 12 | 13.3× |
| K=100, 5% de nulos, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 1431 | 317 | 4.5× | 325 | 90 | 3.6× |
| K=100, 5% de nulos, q6: `median` e `std` de `v3` por `id4` e `id5` | 603 | 267 | 2.3× | 148 | 66 | 2.3× |
| K=100, 5% de nulos, q7: `max` de `v1` menos `min` de `v2` por `id3` | 1355 | 339 | 4.0× | 400 | 88 | 4.5× |
| K=100, 5% de nulos, q8: os dois maiores `v3` de cada `id6` | 1498 | 298 | 5.0× | 427 | 253 | 1.7× |
| K=100, 5% de nulos, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1339 | 278 | 4.8× | 444 | 176 | 2.5× |
| K=100, 5% de nulos, q10: `sum` de `v3` e `len` pelas seis chaves | 39634 | 1447 | 27.4× | 37843 | 532 | 71.2× |
| join, q1: `join` com a tabela pequena, por `id1` | 604 | 108 | 5.6× | 381 | 62 | 6.1× |
| join, q2: `join` com a média, por `id2` | 716 | 131 | 5.5× | 409 | 72 | 5.7× |
| join, q3: `join` à esquerda com a média, por `id2` | 501 | 131 | 3.8× | 111 | 41 | 2.7× |
| join, q4: `join` com a média, por `id5`, de texto | 1430 | 178 | 8.0× | 465 | 91 | 5.1× |
| join, q5: `join` com a grande, por `id3` | 3462 | 1633 | 2.1× | 1292 | 314 | 4.1× |

<!-- fim -->

## 100 milhões de linhas

<!-- tabela h2o 1e8 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | 1056 | 663 | 1.6× | 382 | 81 | 4.7× |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | 3117 | 2589 | 1.2× | 1110 | 1236 | 0.9× |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 27194 | 11784 | 2.3× | 8414 | 2257 | 3.7× |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 4018 | 491 | 8.2× | 1557 | 71 | 22.0× |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 25815 | 4388 | 5.9× | 7381 | 1254 | 5.9× |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | 5082 | 1854 | 2.7× | 1476 | 570 | 2.6× |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | 28015 | 11429 | 2.5× | 8108 | 2220 | 3.7× |
| K=100, q8: os dois maiores `v3` de cada `id6` | 10695 | 4124 | 2.6× | 2866 | 2657 | 1.1× |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 12670 | 2931 | 4.3× | 4055 | 1858 | 2.2× |
| join, q1: `join` com a tabela pequena, por `id1` | 6798 | 1113 | 6.1× | 3600 | 678 | 5.3× |
| join, q2: `join` com a média, por `id2` | 7950 | 2733 | 2.9× | 4140 | 894 | 4.6× |
| join, q3: `join` à esquerda com a média, por `id2` | 5959 | 1718 | 3.5× | 1216 | 437 | 2.8× |
| join, q4: `join` com a média, por `id5`, de texto | 18363 | 3266 | 5.6× | 5032 | 1005 | 5.0× |

<!-- fim -->

Ficaram de fora com 100 milhões de linhas: as variantes com K=10 mil e com nulos, para não alongar a medição; a q10, que já leva 30 segundos com 10 milhões; e a q5 de `join`, que pela conta passaria de 30 GB e não deixaria folga. Nas outras, o maior uso de memória que vimos foi de 16,5 GB, nas cinco consultas que observamos com o Tabulean.

## O que a API ainda não expressa direto

As quinze consultas rodam. Três usam um desvio, porque falta alguma coisa na API:

| Consulta | No polars | Como está aqui | O que falta |
|---|---|---|---|
| q8 | `.agg(col("v3").top_k(2)).explode("v3")` | `rank` ordinal com `over`, e `filterE` | `top_k` ou `head` por grupo, devolvendo várias linhas por grupo |
| q9 | `.agg(corr("v1", "v2") ** 2)` | seis somas no `agg` e a fórmula em dois `select` | `corr` como agregação de duas expressões |
| q7 | `.agg(col("v1").max() - col("v2").min())` | duas agregações no `agg` e um `select` | contas entre agregações dentro do `agg` (serviria também à q9) |

## Conferência

Na medição, só se confere o número de linhas e a soma de uma coluna, com tolerância relativa de 1e-9. Com 10 milhões de linhas, `bench.py confere` também comparou os 35 resultados inteiros com os do polars, linha a linha, com 1 e com 16 threads: são iguais, com a mesma tolerância nos `float64`. Com 100 milhões, só a conferência leve.

## Como repetir

```bash
python -I scripts/gen_h2o.py PASTA                # 10 milhões de linhas, 15 segundos
python -I scripts/gen_h2o.py PASTA --linhas 1e8 --so k100 join
lake build api-bench
python -I scripts/bench.py confere PASTA --dados h2o
python -I scripts/bench.py run PASTA --dados h2o --saida docs/desempenho-h2o.md
python -I scripts/bench.py run PASTA --dados h2o --conjunto rapido
python -I scripts/bench.py run PASTA --dados h2o --tamanho 1e8 --reps 3 --so k100_q1 k100_q2 join_q1 --saida docs/desempenho-h2o.md
```

Tudo com 10 milhões de linhas leva 9 minutos, e o conjunto rápido (oito consultas), cerca de 1 minuto. O gerador usa numpy e a semente 108. Segue as distribuições do db-benchmark, mas os valores sorteados são outros, porque lá o sorteio é o do R. Os arquivos são Parquet Snappy com 1 milhão de linhas por grupo, e ficam fora do git:

| Arquivo | Linhas | Bytes |
|---|---:|---:|
| `G1_1e7_1e2_0_0.parquet` (K=100) | 10.000.000 | 212.895.188 |
| `G1_1e7_1e4_0_0.parquet` (K=10 mil) | 10.000.000 | 188.761.467 |
| `G1_1e7_1e2_5_0.parquet` (K=100, 5% de nulos) | 10.000.000 | 210.503.022 |
| `J1_1e7_NA_0_0.parquet` (esquerda do `join`) | 10.000.000 | 246.728.154 |
| `J1_1e7_1e1_0_0.parquet` (pequena) | 10 | 1.132 |
| `J1_1e7_1e4_0_0.parquet` (média) | 10.000 | 231.106 |
| `J1_1e7_1e7_0_0.parquet` (grande) | 10.000.000 | 246.720.003 |
| `G1_1e8_1e2_0_0.parquet` (K=100) | 100.000.000 | 2.400.075.432 |
| `J1_1e8_NA_0_0.parquet` (esquerda do `join`) | 100.000.000 | 3.032.587.793 |
| `J1_1e8_1e2_0_0.parquet` (pequena) | 100 | 2.839 |
| `J1_1e8_1e5_0_0.parquet` (média) | 100.000 | 2.535.920 |
| `J1_1e8_1e8_0_0.parquet` (grande) | 100.000.000 | 3.032.691.692 |
