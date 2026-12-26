# Parquet sintético: Tabulean e polars

<!-- A tabela é gerada por scripts/bench.py; o texto é escrito à mão. -->

Leitura, gravação e consultas sobre arquivos feitos para exercitar o leitor: muitas colunas, textos longos, muitos nulos, com e sem dicionário, muitos grupos de linhas e três codecs. **O polars ganha quase todas**: o Tabulean é mais rápido em 1 de 18 com 1 thread e em 4 com 16, e leva, na mediana, 2,6 e 2,0 vezes o tempo dele.

**Até 23/12/2026, esta página comparava só com o polars em eager.** Os números antigos não se comparam com estes: além da referência, mudou o que entra no tempo, e a biblioteca também.

- Tempos em milissegundos, o melhor de 3 rodadas de até 5 execuções cada.
- **A razão é o nosso melhor modo público ÷ o melhor modo do polars**: abaixo de 1, o Tabulean foi mais rápido. Os tempos de todos os modos estão na tabela, com o mais rápido na frente, em negrito. O que é cada modo, e o teto, está em [desempenho.md](desempenho.md).
- Os arquivos são lidos e gravados na memória: o disco não entra na conta. Conferir o resultado fica fora do tempo.
- Cada lado grava com as suas opções padrão, fora o codec e, na linha dos 300 grupos, o tamanho do grupo. Os padrões não são iguais: com 3 milhões de linhas, o Tabulean grava 3 grupos de linhas, e o polars, 24. O nível do ZSTD também é o padrão de cada um.

**O que chama a atenção:**
- As consultas que começam no arquivo de 300 grupos são as mais distantes com 16 threads: de 4,9 a 8,9 vezes.
- Pular grupos de linhas vale a pena: com o filtro de um mês, `readWhere` leva de um quinto a dois quintos do eager. O plano de `scanParquet` também pula, mas demora mais que `readWhere`, principalmente quando agrupa.
- Sem filtro, agrupar enquanto lê sai mais caro que ler tudo e agrupar: 4 vezes com 1 thread e 2 com 16. A causa não foi investigada; o arquivo tem 300 grupos de 10 mil linhas.
- Ler ZSTD leva 5,4 vezes o tempo do polars com 1 thread e 3,3 com 16.
- Gravar textos longos leva 3,6 vezes com 16 threads: o nosso tempo quase não muda, de 522 para 510 ms.
- Ganhamos ao gravar sem compressão, em Snappy e com 90% de nulos, e ao ler textos longos, com 16 threads. Com 1, só ao gravar com 90% de nulos.

<!-- tabela parquet - -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.60× | 1 de 18 | 2.61× | 2.28× | 3 de 18 |
| 16 | 1.95× | 4 de 18 | 1.95× | 1.67× | 4 de 18 |
| o melhor de 1 e 16 | 1.95× | 4 de 18 | 1.95× | 1.67× | 4 de 18 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto | razão, com qualquer número de threads |
|---|---|---|---:|---:|---|---|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | **lazy 147**, eager 148 | **lazy 51.6**, eager 51.7, streaming 51.7 | 2.85× | - | **eager 37.4**, lazy 37.4 | **eager 18.1**, streaming 18.5, lazy 19.0 | 2.07× | - | 2.07× (16 e 16) |
| Ler: a mesma tabela, ZSTD | **lazy 386**, eager 387 | **streaming 71.0**, eager 71.0, lazy 71.3 | 5.44× | - | **lazy 60.2**, eager 60.4 | **lazy 18.4**, streaming 19.0, eager 19.3 | 3.27× | - | 3.27× (16 e 16) |
| Ler: a mesma tabela, GZIP | **lazy 448**, eager 449 | **streaming 150**, lazy 150, eager 151 | 2.98× | - | **lazy 74.0**, eager 74.8 | **lazy 24.2**, eager 24.8, streaming 25.4 | 3.06× | - | 3.06× (16 e 16) |
| Ler: a mesma tabela, Snappy, sem dicionário | **lazy 215**, eager 217 | **eager 83.7**, lazy 84.2, streaming 84.4 | 2.57× | - | **eager 49.7**, lazy 50.0 | **eager 16.7**, lazy 16.9, streaming 17.1 | 2.98× | - | 2.98× (16 e 16) |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | **eager 197**, lazy 203 | **eager 73.6**, streaming 73.8, lazy 74.0 | 2.67× | - | **eager 59.1**, lazy 64.7 | **eager 16.7**, streaming 17.5, lazy 17.7 | 3.54× | - | 3.54× (16 e 16) |
| Ler: 240 colunas e 100 mil linhas, Snappy | **eager 127**, lazy 130 | **eager 57.5**, streaming 57.6, lazy 57.8 | 2.21× | - | **eager 34.0**, lazy 36.5 | **streaming 18.5**, eager 18.5, lazy 18.6 | 1.84× | - | 1.84× (16 e 16) |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | **eager 371**, lazy 372 | **eager 83.3**, lazy 83.4, streaming 83.7 | 4.45× | - | **lazy 70.4**, eager 70.8 | **lazy 83.5**, eager 83.6, streaming 84.0 | 0.84× | - | 0.85× (16 e 1) |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | **eager 95.3**, lazy 95.5 | **lazy 46.8**, eager 46.8, streaming 47.1 | 2.04× | - | **lazy 22.4**, eager 22.7 | **streaming 13.6**, lazy 13.7, eager 13.8 | 1.64× | - | 1.64× (16 e 16) |
| Gravar: 3 milhões de linhas e 7 colunas, Snappy | **eager 407** | **eager 200**, lazy 201, streaming 201 | 2.04× | - | **eager 108** | **lazy 131**, eager 132, streaming 137 | 0.82× | - | 0.82× (16 e 16) |
| Gravar: a mesma tabela, ZSTD | **eager 919** | **lazy 330**, eager 331, streaming 331 | 2.79× | - | **eager 210** | **eager 123**, streaming 124, lazy 126 | 1.70× | - | 1.70× (16 e 16) |
| Gravar: a mesma tabela, sem compressão | **eager 252** | **lazy 183**, streaming 185, eager 186 | 1.37× | - | **eager 75.0** | **eager 182**, lazy 182, streaming 183 | 0.41× | - | 0.41× (16 e 16) |
| Gravar: a mesma tabela, Snappy, 300 grupos de linhas | **eager 647** | **streaming 274**, lazy 275, eager 276 | 2.36× | - | **eager 208** | **streaming 133**, lazy 133, eager 134 | 1.56× | - | 1.56× (16 e 16) |
| Gravar: 240 colunas e 100 mil linhas, Snappy | **eager 517** | **lazy 365**, streaming 366, eager 369 | 1.42× | - | **eager 108** | **streaming 106**, lazy 108, eager 108 | 1.01× | - | 1.01× (16 e 16) |
| Gravar: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | **eager 522** | **streaming 199**, eager 199, lazy 200 | 2.63× | - | **eager 510** | **eager 141**, streaming 142, lazy 142 | 3.60× | - | 3.60× (16 e 16) |
| Gravar: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | **eager 124** | **streaming 205**, eager 205, lazy 205 | 0.61× | - | **eager 28.4** | **lazy 35.1**, eager 35.2, streaming 35.6 | 0.81× | - | 0.81× (16 e 16) |
| Do arquivo: `filter` de um mês, 300 grupos de linhas em ordem de data | **readWhere 14.4**, lazy 19.9, eager 73.8 | **streaming 3.53**, lazy 3.97, eager 32.8 | 4.09× | - | **readWhere 10.7**, lazy 16.4, eager 34.3 | **streaming 1.21**, lazy 1.62, eager 8.47 | 8.85× | - | 8.85× (16 e 16) |
| Do arquivo: `filter` de um mês e `group_by`, 300 grupos de linhas em ordem de data | **readWhere 14.0**, lazy 24.5, eager 51.0 | **streaming 4.98**, lazy 5.52, eager 34.2 | 2.81× | - | **readWhere 11.0**, lazy 22.3, eager 27.6 | **streaming 2.06**, lazy 2.50, eager 7.83 | 5.36× | - | 5.36× (16 e 16) |
| Do arquivo: `group_by` de uma chave `int64`: `len`, `sum`, 300 grupos de linhas | **eager 40.0**, lazy 169 | **streaming 26.4**, eager 38.8, lazy 39.1 | 1.52× | - | **eager 23.1**, lazy 52.0 | **streaming 4.71**, eager 12.9, lazy 13.1 | 4.90× | - | 4.90× (16 e 16) |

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
