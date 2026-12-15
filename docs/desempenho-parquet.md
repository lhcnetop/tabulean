# Parquet sintético: Tabulean e polars

<!-- A tabela é gerada por scripts/bench.py; o texto é escrito à mão. -->

Leitura e gravação de arquivos feitos para exercitar o leitor: muitas colunas, textos longos, muitos nulos, com e sem dicionário, muitos grupos de linhas e três codecs. **Os tempos são provisórios**: uma rodada só.

- Tempos em milissegundos, o melhor de até 5 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta. O tempo de leitura inclui somar a primeira coluna.
- Cada lado grava com as suas opções padrão, fora o codec e, na linha dos 300 grupos, o tamanho do grupo. Os padrões não são iguais: com 3 milhões de linhas, o Tabulean grava 3 grupos de linhas, e o polars, 24. O nível do ZSTD também é o padrão de cada um.

**O que chama a atenção:**
- Gravar textos longos não ganha nada com 16 threads (528 e 519 ms). O arquivo tem um grupo de linhas e quase todo o texto numa coluna só. A causa não foi investigada.
- Ler ZSTD leva de 3 a 5 vezes o tempo do polars, a maior distância na leitura.
- Com 90% de nulos, e sem compressão com 16 threads, gravar é mais rápido que no polars.

<!-- tabela parquet - -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | 147 | 53 | 2.8× | 39 | 20 | 1.9× |
| Ler: a mesma tabela, ZSTD | 395 | 72 | 5.5× | 63 | 19 | 3.3× |
| Ler: a mesma tabela, GZIP | 457 | 151 | 3.0× | 75 | 27 | 2.8× |
| Ler: a mesma tabela, Snappy, sem dicionário | 214 | 86 | 2.5× | 50 | 18 | 2.8× |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | 196 | 74 | 2.6× | 60 | 19 | 3.2× |
| Ler: 240 colunas e 100 mil linhas, Snappy | 128 | 58 | 2.2× | 38 | 19 | 2.0× |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 372 | 83 | 4.5× | 71 | 85 | 0.8× |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 99 | 47 | 2.1× | 25 | 15 | 1.7× |
| Gravar: 3 milhões de linhas e 7 colunas, Snappy | 435 | 202 | 2.2× | 118 | 135 | 0.9× |
| Gravar: a mesma tabela, ZSTD | 940 | 332 | 2.8× | 214 | 128 | 1.7× |
| Gravar: a mesma tabela, sem compressão | 274 | 181 | 1.5× | 81 | 188 | 0.4× |
| Gravar: a mesma tabela, Snappy, 300 grupos de linhas | 671 | 279 | 2.4× | 205 | 135 | 1.5× |
| Gravar: 240 colunas e 100 mil linhas, Snappy | 518 | 369 | 1.4× | 107 | 111 | 1.0× |
| Gravar: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 528 | 200 | 2.6× | 519 | 146 | 3.6× |
| Gravar: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 128 | 209 | 0.6× | 32 | 41 | 0.8× |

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

Na medição, só se confere o número de linhas e, na leitura, a soma de uma coluna. À parte, `bench.py confere` comparou os 15 resultados inteiros com os do polars, linha a linha e na ordem, com 1 e com 16 threads: são iguais. Na gravação, quem lê o arquivo do Tabulean é o polars.

## Como repetir

```bash
python -I scripts/gen_parquet.py PASTA
lake build api-bench
python -I scripts/bench.py confere PASTA --dados parquet
python -I scripts/bench.py run PASTA --dados parquet --saida docs/desempenho-parquet.md
python -I scripts/bench.py run PASTA --dados parquet --conjunto rapido
```

A medição inteira leva 1 minuto, e o conjunto rápido (9 consultas), 35 segundos. Os arquivos vêm de uma semente fixa, gravados pelo pyarrow, e ficam fora do git:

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
