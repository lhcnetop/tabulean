# Parquet sintético: Tabulean e polars

<!-- A tabela é gerada por scripts/bench.py; o texto é escrito à mão. -->

Leitura, gravação e consultas sobre arquivos feitos para exercitar o leitor: muitas colunas, textos longos, muitos nulos, com e sem dicionário, muitos grupos de linhas e três codecs. **O polars ganha quase todas**: o Tabulean é mais rápido em 1 de 18 com 1 thread e em 4 com 16, e leva, na mediana, 2,6 e 2,0 vezes o tempo dele.

**Até 23/12/2026, esta página comparava só com o polars em eager.** Os números antigos não se comparam com estes: além da referência, mudou o que entra no tempo, e a biblioteca também.

- Tempos em milissegundos, o melhor de 3 rodadas de até 5 execuções cada.
- **A razão é o nosso melhor modo público ÷ o melhor modo do polars**: abaixo de 1, o Tabulean foi mais rápido. Os tempos de todos os modos estão na tabela, com o mais rápido na frente, em negrito. O que é cada modo, e o teto, está em [desempenho.md](desempenho.md).
- Os arquivos são lidos e gravados na memória: o disco não entra na conta. Conferir o resultado fica fora do tempo.
- Cada lado grava com as suas opções padrão, fora o codec e, na linha dos 300 grupos, o tamanho do grupo. Os padrões não são iguais: com 3 milhões de linhas, o Tabulean grava 3 grupos de linhas, e o polars, 24. O nível do ZSTD também é o padrão de cada um.

**O que chama a atenção:**
- As consultas que começam no arquivo de 300 grupos são as mais distantes com 16 threads: de 5 a 9 vezes.
- Pular grupos de linhas vale a pena: com o filtro de um mês, `readWhere` leva de um terço a um quarto do eager. O plano de `scanParquet` também pula, mas demora mais que `readWhere`, principalmente quando agrupa.
- Sem filtro, agrupar enquanto lê sai mais caro que ler tudo e agrupar: 4 vezes com 1 thread e 2 com 16. A causa não foi investigada; o arquivo tem 300 grupos de 10 mil linhas.
- Ler ZSTD leva 5,6 vezes o tempo do polars com 1 thread e 3,4 com 16.
- Gravar textos longos leva 3,4 vezes com 16 threads.
- Ganhamos ao gravar sem compressão, em Snappy e com 90% de nulos, e ao ler textos longos, com 16 threads. Com 1, só ao gravar com 90% de nulos.

<!-- tabela parquet - -->
**23/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.58× | 1 de 18 | 2.58× | 2.35× | 3 de 18 |
| 16 | 1.95× | 4 de 18 | 1.97× | 1.69× | 5 de 18 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto |
|---|---|---|---:|---:|---|---|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | **eager 148**, lazy 149 | **streaming 51.3**, lazy 51.4, eager 51.4 | 2.89× | - | **lazy 36.9**, eager 37.5 | **streaming 18.1**, lazy 18.1, eager 18.2 | 2.04× | - |
| Ler: a mesma tabela, ZSTD | **lazy 396**, eager 397 | **streaming 70.9**, eager 71.0, lazy 71.1 | 5.58× | - | **eager 59.3**, lazy 60.6 | **eager 17.5**, streaming 17.8, lazy 18.5 | 3.38× | - |
| Ler: a mesma tabela, GZIP | **eager 459**, lazy 460 | **streaming 150**, eager 151, lazy 151 | 3.06× | - | **eager 72.4**, lazy 72.6 | **eager 24.1**, lazy 24.1, streaming 24.7 | 3.00× | - |
| Ler: a mesma tabela, Snappy, sem dicionário | **eager 222**, lazy 222 | **lazy 84.3**, streaming 84.4, eager 84.6 | 2.63× | - | **lazy 47.9**, eager 48.3 | **lazy 16.7**, eager 16.8, streaming 16.9 | 2.87× | - |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | **eager 212**, lazy 216 | **lazy 75.2**, eager 75.5, streaming 75.7 | 2.82× | - | **eager 62.3**, lazy 68.7 | **eager 16.6**, streaming 17.5, lazy 17.5 | 3.75× | - |
| Ler: 240 colunas e 100 mil linhas, Snappy | **eager 136**, lazy 138 | **eager 57.8**, lazy 58.0, streaming 58.0 | 2.35× | - | **eager 34.4**, lazy 36.2 | **eager 18.4**, lazy 18.6, streaming 18.6 | 1.87× | - |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | **lazy 377**, eager 377 | **streaming 83.7**, eager 84.0, lazy 84.0 | 4.50× | - | **lazy 70.2**, eager 71.1 | **lazy 83.4**, eager 83.6, streaming 83.9 | 0.84× | - |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | **lazy 98.9**, eager 99.5 | **streaming 47.3**, eager 47.3, lazy 47.4 | 2.09× | - | **lazy 22.0**, eager 22.1 | **eager 13.6**, lazy 13.6, streaming 13.7 | 1.63× | - |
| Gravar: 3 milhões de linhas e 7 colunas, Snappy | **eager 412** | **streaming 226**, lazy 227, eager 228 | 1.82× | - | **eager 107** | **lazy 132**, eager 134, streaming 139 | 0.81× | - |
| Gravar: a mesma tabela, ZSTD | **eager 921** | **streaming 360**, eager 361, lazy 363 | 2.56× | - | **eager 207** | **streaming 117**, eager 117, lazy 119 | 1.77× | - |
| Gravar: a mesma tabela, sem compressão | **eager 254** | **streaming 191**, lazy 192, eager 192 | 1.33× | - | **eager 74.9** | **lazy 181**, eager 181, streaming 182 | 0.41× | - |
| Gravar: a mesma tabela, Snappy, 300 grupos de linhas | **eager 676** | **lazy 288**, eager 289, streaming 289 | 2.35× | - | **eager 207** | **streaming 132**, eager 132, lazy 133 | 1.57× | - |
| Gravar: 240 colunas e 100 mil linhas, Snappy | **eager 533** | **streaming 369**, eager 370, lazy 371 | 1.44× | - | **eager 107** | **lazy 107**, eager 108, streaming 109 | 1.00× | - |
| Gravar: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | **eager 524** | **eager 202**, lazy 203, streaming 203 | 2.59× | - | **eager 515** | **eager 150**, lazy 150, streaming 151 | 3.43× | - |
| Gravar: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | **eager 128** | **streaming 210**, eager 210, lazy 211 | 0.61× | - | **eager 31.6** | **streaming 33.8**, eager 34.0, lazy 34.6 | 0.93× | - |
| Do arquivo: `filter` de um mês, 300 grupos de linhas em ordem de data | **readWhere 18.1**, lazy 22.3, eager 85.4 | **streaming 3.66**, lazy 4.01, eager 33.8 | 4.95× | - | **readWhere 12.4**, lazy 18.3, eager 37.2 | **streaming 1.30**, lazy 1.60, eager 8.12 | 9.48× | - |
| Do arquivo: `filter` de um mês e `group_by`, 300 grupos de linhas em ordem de data | **readWhere 16.4**, lazy 27.0, eager 61.5 | **streaming 5.01**, lazy 5.69, eager 35.0 | 3.28× | - | **readWhere 12.1**, lazy 24.1, eager 31.5 | **streaming 2.05**, lazy 2.39, eager 7.81 | 5.89× | - |
| Do arquivo: `group_by` de uma chave `int64`: `len`, `sum`, 300 grupos de linhas | **eager 42.5**, lazy 177 | **streaming 27.0**, eager 38.8, lazy 39.1 | 1.58× | - | **eager 24.2**, lazy 57.2 | **streaming 4.84**, eager 13.1, lazy 13.2 | 5.00× | - |

<!-- fim -->

## Tamanho do que foi gravado

| Tabela | Tabulean, bytes | polars, bytes |
|---|---:|---:|
| 3 milhões de linhas e 7 colunas, Snappy | 103.241.813 | 110.021.649 |
| A mesma, ZSTD | 82.449.638 | 85.376.589 |
| A mesma, sem compressão | 141.299.793 | 160.081.401 |
| A mesma, Snappy, 300 grupos de linhas | 135.974.135 | 111.969.319 |
| 240 colunas e 100 mil linhas, Snappy | 88.433.489 | 74.902.562 |
| Textos de 50 a 2000 bytes, Snappy | 86.453.650 | 61.404.622 |
| 90% de nulos, Snappy | 14.901.598 | 18.291.891 |

## O que não foi medido

- Gravar em GZIP: o Tabulean só lê esse codec.
- Gravar sem dicionário: o Tabulean tem a opção (`dictionary := false`), mas o `write_parquet` do polars não.

## Conferência

Na medição, só se confere o número de linhas e, na leitura, a soma de uma coluna. À parte, `bench.py confere` comparou os 18 resultados inteiros, linha a linha, com 1 e com 16 threads: os de todos os nossos modos são iguais aos dos três modos do polars. Fora os `group_by`, na mesma ordem. Na gravação, quem lê o arquivo do Tabulean é o polars.

## Como repetir

```bash
python -I scripts/gen_parquet.py PASTA
lake build api-bench
python -I scripts/bench.py confere PASTA --dados parquet
python -I scripts/bench.py run PASTA --dados parquet --saida docs/desempenho-parquet.md
python -I scripts/bench.py run PASTA --dados parquet --conjunto rapido
```

Cada rodada leva cerca de 2 minutos. O conjunto rápido tem 10 consultas. Os arquivos vêm de uma semente fixa, gravados pelo pyarrow, e ficam fora do git:

| Arquivo | Linhas | Colunas | Bytes |
|---|---:|---:|---:|
| `snappy.parquet` | 3.000.000 | 7 | 103.377.912 |
| `zstd.parquet` | 3.000.000 | 7 | 85.456.581 |
| `gzip.parquet` | 3.000.000 | 7 | 84.999.416 |
| `sem_dic.parquet` | 3.000.000 | 7 | 120.524.442 |
| `grupos.parquet` | 3.000.000 | 7 | 131.675.828 |
| `largo.parquet` | 100.000 | 240 | 83.433.486 |
| `longos.parquet` | 200.000 | 3 | 62.068.678 |
| `nulos.parquet` | 3.000.000 | 9 | 15.263.192 |
