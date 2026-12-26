# H2O db-benchmark: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

As consultas do [db-benchmark](https://github.com/duckdblabs/db-benchmark), com dados gerados aqui: dez de `group_by` e cinco de `join`. **Com 10 milhões de linhas, o polars ganha todas as 35**: o Tabulean leva, na mediana, 3,4 vezes o tempo dele com 1 thread e 2,7 com 16. Com o melhor número de threads de cada lado, também 2,7: os dois são mais rápidos com 16 em todas.

**Até 23/12/2026, esta página comparava só com o polars em eager.** Os números antigos não se comparam com estes: além da referência, mudou o que entra no tempo, e a biblioteca também.

- Tempos em milissegundos, o melhor de 2 rodadas de até 5 execuções cada, parando quando a soma de uma rodada passa de 4 segundos.
- **A razão é o nosso melhor modo público ÷ o melhor modo do polars**: abaixo de 1, o Tabulean foi mais rápido. Os tempos de todos os modos estão na tabela, com o mais rápido na frente, em negrito. O que é cada modo, e o teto, está em [desempenho.md](desempenho.md).
- O plano do Tabulean não tem `join` nem janela: a q8 e os `join` só têm o modo `eager`.
- Só a API pública, com os dados já na memória. Conferir o resultado fica fora do tempo. O db-benchmark original usa chaves de texto como categorias: estes números não se comparam com os de lá.
- K é o número de valores de `id1`, `id2`, `id4` e `id5`. `id3` e `id6` têm N/K valores.

**Onde o polars está mais longe:**
- A correlação (q9): de 5 a 11 vezes com 1 thread e de 7 a 10 com 16. Ele tem `corr` no `agg`; aqui ela sai de seis somas.
- Os dois maiores por grupo com K=10 mil (q8), com 1 thread: 9 vezes. Falta `top_k` por grupo.
- `join` por texto (q4): 10 vezes com 1 thread e 4 com 16. Os outros: de 4 a 6 com 1, e de 3 a 4 com 16.
- `group_by` com 16 threads: de 4 a 5 vezes na q3, q5, q6 e q7 com K=10 mil, e na q4 com K=100. Com K=10 mil, o nosso melhor tempo empata ou ganha do eager do polars na q3, na q5 e na q7; quem abre a distância é o streaming.

**O nosso plano não ajuda aqui.** Nas 27 consultas em que ele existe, fica a menos de 3% do eager: na memória, ele chama os mesmos verbos, um por vez.

## 10 milhões de linhas

<!-- tabela h2o 1e7 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.38× | 0 de 35 | 3.38× | 2.00× | 2 de 35 |
| 16 | 2.72× | 0 de 35 | 2.72× | 1.88× | 5 de 35 |
| o melhor de 1 e 16 | 2.72× | 0 de 35 | 2.72× | 1.88× | 5 de 35 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto | razão, com qualquer número de threads |
|---|---|---|---:|---:|---|---|---:|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | **eager 87.3**, lazy 87.3 | **streaming 52.2**, lazy 52.2, eager 52.3 | 1.67× | - | **lazy 27.1**, eager 27.3 | **streaming 9.13**, lazy 9.46, eager 9.60 | 2.96× | - | 2.96× (16 e 16) |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | **lazy 265**, eager 265 | **streaming 63.2**, eager 182, lazy 183 | 4.20× | - | **eager 95.9**, lazy 97.4 | **streaming 37.9**, lazy 69.1, eager 74.0 | 2.53× | - | 2.53× (16 e 16) |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 623**, eager 626 | **streaming 133**, eager 317, lazy 328 | 4.69× | - | **eager 161**, lazy 163 | **eager 94.0**, lazy 99.9, streaming 99.9 | 1.71× | - | 1.71× (16 e 16) |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **eager 105**, lazy 105 | **streaming 47.2**, eager 47.2, lazy 47.5 | 2.23× | - | **eager 37.7**, lazy 37.8 | **streaming 7.58**, eager 7.81, lazy 7.99 | 4.97× | - | 4.97× (16 e 16) |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **lazy 258**, eager 258 | **streaming 101**, eager 201, lazy 202 | 2.56× | - | **eager 72.0**, lazy 73.4 | **eager 54.0**, streaming 57.2, lazy 57.6 | 1.33× | - | 1.33× (16 e 16) |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | **eager 402**, lazy 402 | **lazy 155**, eager 155, streaming 171 | 2.59× | - | **eager 115**, lazy 117 | **lazy 42.3**, eager 42.5, streaming 58.0 | 2.71× | - | 2.71× (16 e 16) |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | **eager 470**, lazy 470 | **streaming 139**, eager 282, lazy 290 | 3.39× | - | **eager 137**, lazy 138 | **eager 89.6**, streaming 91.7, lazy 97.0 | 1.53× | - | 1.53× (16 e 16) |
| K=100, q8: os dois maiores `v3` de cada `id6` | **eager 732** | **eager 203**, streaming 464, lazy 484 | 3.61× | - | **eager 183** | **streaming 109**, eager 150, lazy 184 | 1.68× | - | 1.68× (16 e 16) |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **eager 768**, lazy 769 | **streaming 71.5**, eager 211, lazy 211 | 10.74× | - | **lazy 325**, eager 325 | **streaming 42.1**, lazy 122, eager 125 | 7.71× | - | 7.71× (16 e 16) |
| K=100, q10: `sum` de `v3` e `len` pelas seis chaves | **eager 2603**, lazy 2625 | **streaming 863**, eager 1133, lazy 1182 | 3.02× | - | **eager 926**, lazy 928 | **eager 375**, streaming 379, lazy 381 | 2.47× | - | 2.47× (16 e 16) |
| K=10 mil, q1: `sum` de `v1` por `id1` | **eager 196**, lazy 197 | **streaming 67.2**, lazy 140, eager 145 | 2.92× | - | **eager 52.0**, lazy 52.9 | **streaming 26.7**, eager 52.9, lazy 78.7 | 1.95× | - | 1.95× (16 e 16) |
| K=10 mil, q2: `sum` de `v1` por `id1` e `id2` | **lazy 1975**, eager 2010 | **streaming 525**, lazy 1039, eager 1162 | 3.76× | - | **lazy 625**, eager 631 | **streaming 216**, eager 302, lazy 304 | 2.89× | - | 2.89× (16 e 16) |
| K=10 mil, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 312**, eager 314 | **streaming 61.3**, lazy 158, eager 159 | 5.09× | - | **lazy 59.8**, eager 61.3 | **streaming 12.0**, eager 63.8, lazy 70.5 | 4.97× | - | 4.97× (16 e 16) |
| K=10 mil, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **lazy 114**, eager 115 | **streaming 58.8**, eager 183, lazy 183 | 1.94× | - | **lazy 44.4**, eager 44.5 | **streaming 18.0**, lazy 53.5, eager 54.1 | 2.47× | - | 2.47× (16 e 16) |
| K=10 mil, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **lazy 85.3**, eager 85.7 | **streaming 45.8**, lazy 119, eager 120 | 1.86× | - | **lazy 33.7**, eager 34.7 | **streaming 8.14**, eager 47.1, lazy 47.8 | 4.14× | - | 4.14× (16 e 16) |
| K=10 mil, q6: `median` e `std` de `v3` por `id4` e `id5` | **lazy 3193**, eager 3226 | **lazy 807**, eager 903, streaming 1252 | 3.96× | - | **lazy 1089**, eager 1111 | **lazy 216**, eager 216, streaming 430 | 5.04× | - | 5.04× (16 e 16) |
| K=10 mil, q7: `max` de `v1` menos `min` de `v2` por `id3` | **lazy 290**, eager 291 | **streaming 66.4**, lazy 129, eager 130 | 4.36× | - | **eager 60.6**, lazy 60.7 | **streaming 12.3**, eager 60.0, lazy 61.4 | 4.93× | - | 4.93× (16 e 16) |
| K=10 mil, q8: os dois maiores `v3` de cada `id6` | **eager 696** | **eager 80.7**, streaming 427, lazy 436 | 8.63× | - | **eager 175** | **eager 62.2**, streaming 97.7, lazy 174 | 2.81× | - | 2.81× (16 e 16) |
| K=10 mil, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **lazy 6135**, eager 6183 | **streaming 555**, lazy 4664, eager 4770 | 11.05× | - | **eager 2113**, lazy 2125 | **streaming 223**, eager 3832, lazy 3879 | 9.45× | - | 9.45× (16 e 16) |
| K=10 mil, q10: `sum` de `v3` e `len` pelas seis chaves | **eager 2637**, lazy 2647 | **streaming 881**, lazy 1101, eager 1136 | 2.99× | - | **eager 942**, lazy 942 | **streaming 378**, lazy 395, eager 402 | 2.49× | - | 2.49× (16 e 16) |
| K=100, 5% de nulos, q1: `sum` de `v1` por `id1` | **lazy 102**, eager 103 | **streaming 66.7**, lazy 66.8, eager 67.2 | 1.53× | - | **lazy 29.0**, eager 29.7 | **streaming 11.7**, lazy 11.9, eager 12.1 | 2.49× | - | 2.49× (16 e 16) |
| K=100, 5% de nulos, q2: `sum` de `v1` por `id1` e `id2` | **eager 293**, lazy 294 | **streaming 106**, lazy 226, eager 229 | 2.78× | - | **lazy 97.6**, eager 99.2 | **streaming 39.8**, lazy 78.3, eager 90.3 | 2.45× | - | 2.45× (16 e 16) |
| K=100, 5% de nulos, q3: `sum` de `v1` e `mean` de `v3` por `id3` | **lazy 668**, eager 674 | **streaming 162**, lazy 346, eager 346 | 4.14× | - | **lazy 175**, eager 176 | **lazy 93.3**, eager 98.0, streaming 108 | 1.88× | - | 1.88× (16 e 16) |
| K=100, 5% de nulos, q4: `mean` de `v1`, `v2` e `v3` por `id4` | **lazy 213**, eager 214 | **lazy 72.0**, streaming 72.0, eager 72.8 | 2.96× | - | **eager 49.3**, lazy 50.1 | **eager 10.9**, lazy 11.3, streaming 11.4 | 4.50× | - | 4.50× (16 e 16) |
| K=100, 5% de nulos, q5: `sum` de `v1`, `v2` e `v3` por `id6` | **lazy 358**, eager 363 | **streaming 126**, lazy 301, eager 304 | 2.84× | - | **lazy 90.9**, eager 92.5 | **streaming 58.0**, eager 87.9, lazy 88.5 | 1.57× | - | 1.57× (16 e 16) |
| K=100, 5% de nulos, q6: `median` e `std` de `v3` por `id4` e `id5` | **eager 519**, lazy 520 | **lazy 256**, eager 259, streaming 280 | 2.02× | - | **lazy 121**, eager 124 | **lazy 63.7**, eager 64.5, streaming 79.2 | 1.91× | - | 1.91× (16 e 16) |
| K=100, 5% de nulos, q7: `max` de `v1` menos `min` de `v2` por `id3` | **lazy 518**, eager 522 | **streaming 161**, eager 322, lazy 338 | 3.22× | - | **lazy 144**, eager 146 | **streaming 90.6**, eager 93.2, lazy 96.9 | 1.59× | - | 1.59× (16 e 16) |
| K=100, 5% de nulos, q8: os dois maiores `v3` de cada `id6` | **eager 858** | **eager 287**, streaming 542, lazy 591 | 2.99× | - | **eager 253** | **streaming 135**, eager 181, lazy 212 | 1.87× | - | 1.87× (16 e 16) |
| K=100, 5% de nulos, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | **eager 826**, lazy 828 | **streaming 150**, lazy 275, eager 275 | 5.49× | - | **eager 323**, lazy 325 | **streaming 46.5**, lazy 170, eager 175 | 6.95× | - | 6.95× (16 e 16) |
| K=100, 5% de nulos, q10: `sum` de `v3` e `len` pelas seis chaves | **eager 2944**, lazy 2963 | **streaming 932**, lazy 1378, eager 1474 | 3.16× | - | **eager 972**, lazy 981 | **streaming 374**, lazy 464, eager 466 | 2.60× | - | 2.60× (16 e 16) |
| join, q1: `join` com a tabela pequena, por `id1` | **eager 505** | **streaming 87.3**, lazy 104, eager 105 | 5.78× | - | **eager 172** | **streaming 57.3**, lazy 62.4, eager 62.6 | 3.00× | - | 3.00× (16 e 16) |
| join, q2: `join` com a média, por `id2` | **eager 642** | **streaming 109**, lazy 127, eager 131 | 5.89× | - | **eager 209** | **streaming 66.8**, eager 73.1, lazy 73.9 | 3.14× | - | 3.14× (16 e 16) |
| join, q3: `join` à esquerda com a média, por `id2` | **eager 456** | **lazy 121**, eager 124, streaming 153 | 3.75× | - | **eager 106** | **lazy 35.8**, eager 37.7, streaming 54.7 | 2.97× | - | 2.97× (16 e 16) |
| join, q4: `join` com a média, por `id5`, de texto | **eager 1337** | **streaming 134**, lazy 175, eager 187 | 10.01× | - | **eager 285** | **streaming 70.2**, lazy 84.4, eager 88.1 | 4.06× | - | 4.06× (16 e 16) |
| join, q5: `join` com a grande, por `id3` | **eager 3396** | **streaming 776**, lazy 1577, eager 1607 | 4.38× | - | **eager 1207** | **eager 290**, lazy 310, streaming 414 | 4.16× | - | 4.16× (16 e 16) |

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
