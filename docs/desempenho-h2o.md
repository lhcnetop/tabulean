# H2O db-benchmark: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

As consultas do [db-benchmark](https://github.com/duckdblabs/db-benchmark), com dados gerados aqui: dez de `group_by` e cinco de `join`. **Com 10 milhões de linhas, o polars ganha todas as 35**: o Tabulean leva, na mediana, 3,6 vezes o tempo dele com 1 thread e 2,8 com 16.

**Até 23/12/2026, esta página comparava só com o polars em eager.** Os números antigos não se comparam com estes: além da referência, mudou o que entra no tempo, e a biblioteca também.

- Tempos em milissegundos, o melhor de 2 rodadas de até 5 execuções cada, parando quando a soma de uma rodada passa de 4 segundos.
- **A razão é o nosso melhor modo público ÷ o melhor modo do polars**: abaixo de 1, o Tabulean foi mais rápido. Os tempos de todos os modos estão na tabela, com o mais rápido na frente, em negrito. O que é cada modo, e o teto, está em [desempenho.md](desempenho.md).
- O plano do Tabulean não tem `join` nem janela: a q8 e os `join` só têm o modo `eager`.
- Só a API pública, com os dados já na memória. Conferir o resultado fica fora do tempo. O db-benchmark original usa chaves de texto como categorias: estes números não se comparam com os de lá.
- K é o número de valores de `id1`, `id2`, `id4` e `id5`. `id3` e `id6` têm N/K valores.

**Onde o polars está mais longe:**
- A correlação (q9): de 6 a 12 vezes com 1 thread e de 7 a 10 com 16. Ele tem `corr` no `agg`; aqui ela sai de seis somas.
- Os dois maiores por grupo com K=10 mil (q8), com 1 thread: 10 vezes. Falta `top_k` por grupo.
- `join` por texto (q4): 11 vezes com 1 thread e 4 com 16. Os outros: de 4 a 7 com 1, e de 3 a 4 com 16.
- `group_by` com K=10 mil e 16 threads (q3, q5, q6 e q7): de 4 a 5 vezes. O nosso melhor tempo empata ou ganha do eager do polars na q3, na q5 e na q7; quem abre a distância é o streaming.

**O nosso plano não ajuda aqui.** Nas 27 consultas em que ele existe, fica a menos de 10% do eager: na memória, ele chama os mesmos verbos, um por vez.

## 10 milhões de linhas

<!-- tabela h2o 1e7 -->
**23/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.57× | 0 de 35 | 3.57× | 2.12× | 2 de 35 |
| 16 | 2.82× | 0 de 35 | 2.82× | 1.99× | 6 de 35 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto |
|---|---|---|---:|---:|---|---|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | **lazy 87.9**, eager 88.1 | **streaming 51.7**, eager 52.3, lazy 52.4 | 1.70× | - | **eager 26.8**, lazy 27.2 | **streaming 8.94**, eager 9.24, lazy 9.41 | 3.00× | - |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | **eager 265**, lazy 265 | **streaming 63.5**, eager 182, lazy 183 | 4.18× | - | **lazy 94.9**, eager 95.3 | **streaming 37.8**, lazy 67.4, eager 70.0 | 2.51× | - |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 637**, eager 638 | **streaming 136**, eager 307, lazy 311 | 4.68× | - | **lazy 162**, eager 162 | **eager 88.3**, lazy 93.3, streaming 97.7 | 1.83× | - |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **lazy 112**, eager 113 | **eager 47.1**, streaming 47.2, lazy 47.3 | 2.38× | - | **lazy 37.6**, eager 38.6 | **eager 7.53**, streaming 7.64, lazy 7.95 | 5.00× | - |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **eager 271**, lazy 272 | **streaming 101**, eager 197, lazy 198 | 2.68× | - | **lazy 75.5**, eager 75.6 | **eager 52.5**, lazy 54.9, streaming 57.1 | 1.44× | - |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | **eager 418**, lazy 420 | **lazy 152**, eager 153, streaming 166 | 2.75× | - | **lazy 119**, eager 120 | **eager 41.6**, lazy 42.1, streaming 54.5 | 2.87× | - |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | **eager 480**, lazy 483 | **streaming 136**, eager 275, lazy 277 | 3.52× | - | **eager 137**, lazy 138 | **eager 85.4**, streaming 90.7, lazy 92.5 | 1.60× | - |
| K=100, q8: os dois maiores `v3` de cada `id6` | **eager 875** | **eager 203**, streaming 462, lazy 477 | 4.32× | - | **eager 249** | **streaming 108**, eager 148, lazy 178 | 2.31× | - |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **eager 789**, lazy 796 | **streaming 71.5**, lazy 208, eager 214 | 11.04× | - | **eager 318**, lazy 318 | **streaming 41.1**, eager 119, lazy 122 | 7.74× | - |
| K=100, q10: `sum` de `v3` e `len` pelas seis chaves | **lazy 2706**, eager 2711 | **streaming 859**, lazy 1146, eager 1152 | 3.15× | - | **eager 905**, lazy 914 | **eager 364**, lazy 367, streaming 373 | 2.49× | - |
| K=10 mil, q1: `sum` de `v1` por `id1` | **lazy 200**, eager 200 | **streaming 68.6**, lazy 143, eager 143 | 2.92× | - | **eager 51.1**, lazy 51.7 | **streaming 25.5**, lazy 52.0, eager 52.8 | 2.00× | - |
| K=10 mil, q2: `sum` de `v1` por `id1` e `id2` | **lazy 2014**, eager 2035 | **streaming 491**, lazy 1004, eager 1136 | 4.10× | - | **lazy 606**, eager 609 | **streaming 212**, lazy 292, eager 296 | 2.86× | - |
| K=10 mil, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 322**, eager 322 | **streaming 61.4**, lazy 157, eager 158 | 5.24× | - | **eager 61.1**, lazy 63.4 | **streaming 11.7**, eager 61.2, lazy 63.0 | 5.22× | - |
| K=10 mil, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **lazy 125**, eager 125 | **streaming 58.6**, lazy 181, eager 184 | 2.14× | - | **eager 45.4**, lazy 45.5 | **streaming 17.4**, eager 49.5, lazy 51.6 | 2.61× | - |
| K=10 mil, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **eager 92.7**, lazy 93.0 | **streaming 45.8**, lazy 118, eager 120 | 2.03× | - | **eager 34.4**, lazy 34.4 | **streaming 8.08**, eager 44.5, lazy 44.6 | 4.25× | - |
| K=10 mil, q6: `median` e `std` de `v3` por `id4` e `id5` | **eager 3249**, lazy 3266 | **lazy 809**, eager 890, streaming 1303 | 4.02× | - | **eager 1073**, lazy 1078 | **eager 207**, lazy 215, streaming 536 | 5.18× | - |
| K=10 mil, q7: `max` de `v1` menos `min` de `v2` por `id3` | **eager 300**, lazy 302 | **streaming 66.3**, eager 128, lazy 129 | 4.53× | - | **eager 58.8**, lazy 59.9 | **streaming 12.0**, lazy 59.0, eager 60.4 | 4.90× | - |
| K=10 mil, q8: os dois maiores `v3` de cada `id6` | **eager 835** | **eager 79.7**, streaming 428, lazy 433 | 10.47× | - | **eager 241** | **eager 62.6**, streaming 96.6, lazy 173 | 3.86× | - |
| K=10 mil, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **eager 6368**, lazy 6410 | **streaming 534**, lazy 4633, eager 4717 | 11.92× | - | **lazy 2072**, eager 2101 | **streaming 218**, lazy 3882, eager 3890 | 9.51× | - |
| K=10 mil, q10: `sum` de `v3` e `len` pelas seis chaves | **lazy 2737**, eager 2754 | **streaming 836**, lazy 1053, eager 1159 | 3.27× | - | **eager 925**, lazy 926 | **streaming 368**, lazy 392, eager 394 | 2.52× | - |
| K=100, 5% de nulos, q1: `sum` de `v1` por `id1` | **lazy 106**, eager 106 | **streaming 66.9**, lazy 67.1, eager 67.7 | 1.58× | - | **lazy 28.2**, eager 28.3 | **streaming 11.1**, lazy 11.2, eager 11.2 | 2.54× | - |
| K=100, 5% de nulos, q2: `sum` de `v1` por `id1` e `id2` | **lazy 307**, eager 308 | **streaming 109**, lazy 224, eager 227 | 2.83× | - | **eager 97.7**, lazy 98.1 | **streaming 39.8**, lazy 77.5, eager 83.3 | 2.46× | - |
| K=100, 5% de nulos, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 688**, eager 691 | **streaming 162**, eager 333, lazy 343 | 4.25× | - | **eager 178**, lazy 179 | **eager 89.8**, lazy 91.6, streaming 97.5 | 1.99× | - |
| K=100, 5% de nulos, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **eager 209**, lazy 210 | **streaming 72.3**, lazy 72.9, eager 73.1 | 2.90× | - | **eager 47.9**, lazy 48.5 | **streaming 10.7**, eager 11.3, lazy 11.4 | 4.46× | - |
| K=100, 5% de nulos, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **eager 375**, lazy 377 | **streaming 128**, eager 300, lazy 302 | 2.93× | - | **lazy 94.8**, eager 97.1 | **streaming 61.0**, eager 85.4, lazy 86.6 | 1.55× | - |
| K=100, 5% de nulos, q6: `median` e `std` de `v3` por `id4` e `id5` | **lazy 532**, eager 532 | **eager 254**, lazy 257, streaming 281 | 2.10× | - | **lazy 124**, eager 127 | **lazy 61.1**, eager 61.8, streaming 76.2 | 2.03× | - |
| K=100, 5% de nulos, q7: `max` de `v1` menos `min` de `v2` por `id3` | **lazy 526**, eager 530 | **streaming 166**, eager 320, lazy 320 | 3.18× | - | **eager 146**, lazy 146 | **eager 88.2**, lazy 91.2, streaming 97.5 | 1.65× | - |
| K=100, 5% de nulos, q8: os dois maiores `v3` de cada `id6` | **eager 929** | **eager 288**, streaming 537, lazy 584 | 3.23× | - | **eager 258** | **streaming 139**, eager 187, lazy 211 | 1.86× | - |
| K=100, 5% de nulos, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **lazy 854**, eager 856 | **streaming 151**, lazy 267, eager 272 | 5.64× | - | **eager 324**, lazy 325 | **streaming 45.1**, eager 163, lazy 173 | 7.18× | - |
| K=100, 5% de nulos, q10: `sum` de `v3` e `len` pelas seis chaves | **eager 3031**, lazy 3044 | **streaming 849**, lazy 1365, eager 1427 | 3.57× | - | **eager 970**, lazy 971 | **streaming 376**, lazy 478, eager 502 | 2.58× | - |
| join, q1: `join` com a tabela pequena, por `id1` | **eager 572** | **streaming 87.2**, lazy 104, eager 104 | 6.56× | - | **eager 177** | **streaming 56.4**, lazy 58.7, eager 59.7 | 3.13× | - |
| join, q2: `join` com a média, por `id2` | **eager 717** | **streaming 109**, lazy 126, eager 132 | 6.60× | - | **eager 208** | **streaming 65.8**, eager 67.8, lazy 70.3 | 3.16× | - |
| join, q3: `join` à esquerda com a média, por `id2` | **eager 467** | **eager 122**, lazy 123, streaming 153 | 3.82× | - | **eager 107** | **lazy 37.9**, eager 38.2, streaming 53.2 | 2.81× | - |
| join, q4: `join` com a média, por `id5`, de texto | **eager 1403** | **streaming 131**, lazy 174, eager 174 | 10.73× | - | **eager 291** | **streaming 69.9**, lazy 83.4, eager 83.5 | 4.17× | - |
| join, q5: `join` com a grande, por `id3` | **eager 3351** | **streaming 781**, eager 1532, lazy 1565 | 4.29× | - | **eager 1202** | **lazy 292**, eager 308, streaming 422 | 4.11× | - |

<!-- fim -->

## 100 milhões de linhas

**Medição antiga, de 15/12/2026, e só contra o polars em eager.** Não foi refeita: nenhum número daqui vale contra o melhor modo dele, e o Tabulean também mudou desde então.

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

Na medição, só se confere o número de linhas e a soma de uma coluna, com tolerância relativa de 1e-9. Com 10 milhões de linhas, `bench.py confere` também comparou os 35 resultados inteiros, linha a linha, com 1 e com 16 threads: os de todos os nossos modos são iguais aos dos três modos do polars, com a mesma tolerância nos `float64`. Com 100 milhões, só a conferência leve.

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

Com 10 milhões de linhas, cada rodada leva 9 minutos. O conjunto rápido tem oito consultas. O gerador usa numpy e a semente 108. Segue as distribuições do db-benchmark, mas os valores sorteados são outros, porque lá o sorteio é o do R. Os arquivos são Parquet Snappy com 1 milhão de linhas por grupo, e ficam fora do git:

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
