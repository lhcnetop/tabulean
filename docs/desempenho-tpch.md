# TPC-H: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

O TPC-H em SF1 e SF10, com 20 das 22 consultas. Faltam a q13 e a q16, que pedem um filtro de texto que a API não tem (veja [as lacunas](#o-que-a-api-expressa)). A `scan_q1` e a `scan_q6` são a q1 e a q6 a partir do arquivo. Não é um resultado oficial do TPC-H: serve só para comparar os dois lados.

**O polars ganha todas.** O Tabulean leva, na mediana, 3,7 vezes o tempo dele em SF1 e 3,9 em SF10 com 1 thread; com 16, 3,0 e 3,5.

**Até 23/12/2026, esta página comparava só com o polars em eager.** Os números antigos não se comparam com estes: além da referência, mudou o que entra no tempo, e a biblioteca também.

- Tempos em milissegundos, o melhor de 3 rodadas em SF1 e de 2 em SF10, com até 5 execuções cada, parando quando a soma de uma rodada passa de 4 segundos.
- **A razão é o nosso melhor modo público ÷ o melhor modo do polars**: abaixo de 1, o Tabulean foi mais rápido. Os tempos de todos os modos estão na tabela, com o mais rápido na frente, em negrito. O que é cada modo, e o teto, está em [desempenho.md](desempenho.md).
- Só a q1 e a q6 têm plano no Tabulean: as outras usam `join`, que o plano não tem.
- Os dois lados escolhem as colunas, filtram e juntam, com a ordem dos `join` escrita à mão: a mais rápida que achamos para cada um. O otimizador do polars não troca essa ordem; onde outra foi melhor nos modos lazy e streaming, eles usam a outra.
- As tabelas já estão na memória, menos nas `scan`, que leem o arquivo da memória. DECIMAL virou `float64`, e DATE virou `timestamp`.

**Onde o polars está mais longe, com 16 threads (SF1 e SF10):** q1 (8 vezes nos dois), `scan_q1` (7 e 8), q4 (5 e 7), q10 (5 e 3), q18 (5 e 4), q11 (5 e 3) e q21 (3 e 5).

**O nosso plano e o teto:**
- Na `scan_q1`, com 16 threads, o plano é 1,6 vez mais rápido que o eager, porque agrupa enquanto lê. Com 1 thread, é cerca de 15% mais lento. Na q1 e na q6, na memória, dá no mesmo.
- Na q6, um kernel que já existe filtra e soma numa passada. Em SF10, com 16 threads, leva 32 ms, contra 75 da API e 41 do polars. Com 1 thread, 264, contra 460 e 65: ali ligar o kernel não basta.

## SF1 (6 milhões de linhas em `lineitem`)

<!-- tabela tpch sf1 -->
**23/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

Medidas de novo em 23/12/2026: q17: receita de pedidos pequenos.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.69× | 0 de 22 | 3.69× | 2.67× | 0 de 22 |
| 16 | 3.01× | 0 de 22 | 3.01× | 2.24× | 0 de 22 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto |
|---|---|---|---:|---:|---|---|---:|---:|
| q1: resumo de preços por situação | **eager 461**, lazy 466 | **streaming 63.2**, eager 83.2, lazy 85.2 | 7.29× | - | **eager 230**, lazy 231 | **streaming 29.5**, eager 36.3, lazy 41.4 | 7.82× | - |
| q2: fornecedor de menor custo | **eager 5.49** | **lazy 3.14**, eager 3.28, streaming 3.57 | 1.75× | - | **eager 2.16** | **lazy 1.56**, eager 2.14, streaming 3.09 | 1.38× | - |
| q3: pedidos de maior valor a entregar | **eager 112** | **streaming 24.5**, lazy 27.1, eager 28.3 | 4.58× | - | **eager 37.1** | **lazy 15.0**, streaming 15.1, eager 16.4 | 2.47× | - |
| q4: pedidos por prioridade, com atraso | **eager 91.6** | **streaming 20.4**, eager 48.6, lazy 49.3 | 4.49× | - | **eager 38.5** | **streaming 7.83**, lazy 16.7, eager 17.4 | 4.91× | - |
| q5: receita por país, na Ásia | **eager 77.8** | **streaming 20.5**, lazy 25.0, eager 26.5 | 3.79× | - | **eager 23.9** | **lazy 6.40**, streaming 6.68, eager 7.78 | 3.73× | - |
| q6: receita com desconto | **eager 45.9**, lazy 45.9 | **streaming 7.37**, lazy 10.7, eager 11.1 | 6.22× | 27.8 | **eager 8.91**, lazy 8.97 | **streaming 4.65**, lazy 7.88, eager 8.07 | 1.92× | 4.95 |
| q7: volume entre dois países | **eager 111** | **streaming 26.8**, eager 36.8, lazy 36.8 | 4.15× | - | **eager 34.7** | **streaming 14.0**, lazy 15.0, eager 16.9 | 2.48× | - |
| q8: participação no mercado | **eager 80.1** | **streaming 22.1**, lazy 27.3, eager 31.2 | 3.63× | - | **eager 20.1** | **lazy 5.55**, streaming 7.79, eager 7.79 | 3.62× | - |
| q9: lucro por país e ano | **eager 152** | **streaming 61.2**, eager 83.8, lazy 88.3 | 2.49× | - | **eager 44.8** | **streaming 21.6**, eager 25.1, lazy 27.6 | 2.07× | - |
| q10: clientes com mais devoluções | **eager 170** | **streaming 30.3**, lazy 42.6, eager 44.8 | 5.60× | - | **eager 85.0** | **streaming 15.7**, lazy 22.6, eager 25.4 | 5.40× | - |
| q11: peças de maior valor em estoque | **eager 12.2** | **lazy 3.34**, eager 3.54, streaming 5.58 | 3.66× | - | **eager 6.11** | **lazy 1.30**, eager 1.62, streaming 2.38 | 4.69× | - |
| q12: pedidos por modo de envio | **eager 97.3** | **streaming 45.0**, lazy 48.0, eager 49.5 | 2.16× | - | **eager 24.2** | **streaming 8.69**, lazy 12.1, eager 13.0 | 2.79× | - |
| q14: efeito de promoções | **eager 27.8** | **streaming 9.36**, lazy 11.5, eager 11.9 | 2.97× | - | **eager 9.39** | **streaming 4.81**, lazy 5.91, eager 6.62 | 1.95× | - |
| q15: maior fornecedor | **eager 29.3** | **streaming 9.43**, lazy 10.3, eager 11.0 | 3.11× | - | **eager 9.58** | **streaming 6.40**, lazy 7.35, eager 7.79 | 1.50× | - |
| q17: receita de pedidos pequenos | **eager 56.0** | **eager 12.5**, streaming 14.1, lazy 18.7 | 4.47× | - | **eager 7.60** | **eager 2.93**, streaming 2.98, lazy 3.94 | 2.59× | - |
| q18: clientes de pedidos grandes | **eager 223** | **streaming 80.2**, eager 191, lazy 205 | 2.79× | - | **eager 79.9** | **streaming 17.4**, lazy 37.1, eager 37.2 | 4.60× | - |
| q19: receita com muitas condições | **eager 154** | **streaming 58.9**, lazy 61.3, eager 66.0 | 2.62× | - | **eager 36.5** | **streaming 10.8**, eager 14.1, lazy 14.9 | 3.39× | - |
| q20: possíveis promoções | **eager 162** | **streaming 43.4**, lazy 62.5, eager 64.1 | 3.75× | - | **eager 46.0** | **streaming 16.7**, lazy 27.6, eager 29.0 | 2.76× | - |
| q21: fornecedores que atrasaram | **eager 1011** | **streaming 234**, lazy 711, eager 745 | 4.33× | - | **eager 327** | **lazy 105**, streaming 105, eager 120 | 3.13× | - |
| q22: clientes sem pedidos | **eager 21.6** | **lazy 7.35**, eager 7.51, streaming 12.7 | 2.94× | - | **eager 10.5** | **streaming 3.18**, lazy 4.06, eager 4.38 | 3.32× | - |
| scan_q1: a q1 a partir do arquivo de `lineitem` | **eager 629**, readWhere 640, lazy 716 | **streaming 141**, eager 146, lazy 153 | 4.47× | - | **lazy 184**, eager 288, readWhere 289 | **streaming 25.9**, lazy 42.3, eager 61.8 | 7.11× | - |
| scan_q6: a q6 a partir do arquivo de `lineitem` | **eager 121**, readWhere 122, lazy 123 | **eager 45.1**, streaming 45.2, lazy 45.3 | 2.69× | - | **eager 41.6**, lazy 42.1, readWhere 42.8 | **lazy 14.3**, streaming 14.4, eager 20.1 | 2.91× | - |

<!-- fim -->

## SF10 (60 milhões de linhas em `lineitem`)

<!-- tabela tpch sf10 -->
**23/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.92× | 0 de 22 | 3.92× | 2.14× | 1 de 22 |
| 16 | 3.49× | 0 de 22 | 3.49× | 1.91× | 2 de 22 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto |
|---|---|---|---:|---:|---|---|---:|---:|
| q1: resumo de preços por situação | **eager 4829**, lazy 4949 | **streaming 674**, lazy 882, eager 882 | 7.16× | - | **eager 2240**, lazy 2336 | **streaming 274**, eager 350, lazy 396 | 8.18× | - |
| q2: fornecedor de menor custo | **eager 56.5** | **eager 25.7**, lazy 25.7, streaming 28.5 | 2.20× | - | **eager 28.1** | **lazy 6.64**, eager 7.05, streaming 8.79 | 4.23× | - |
| q3: pedidos de maior valor a entregar | **eager 1341** | **streaming 280**, lazy 382, eager 443 | 4.79× | - | **eager 470** | **streaming 126**, lazy 151, eager 155 | 3.73× | - |
| q4: pedidos por prioridade, com atraso | **eager 930** | **streaming 220**, lazy 855, eager 882 | 4.23× | - | **eager 392** | **streaming 56.1**, lazy 223, eager 236 | 6.99× | - |
| q5: receita por país, na Ásia | **eager 935** | **streaming 238**, lazy 437, eager 450 | 3.93× | - | **eager 158** | **lazy 68.7**, eager 74.0, streaming 89.1 | 2.30× | - |
| q6: receita com desconto | **lazy 460**, eager 461 | **streaming 65.4**, lazy 113, eager 113 | 7.04× | 264 | **eager 74.6**, lazy 74.9 | **streaming 41.0**, eager 82.8, lazy 82.8 | 1.82× | 31.9 |
| q7: volume entre dois países | **eager 1222** | **streaming 267**, eager 316, lazy 323 | 4.58× | - | **eager 366** | **streaming 123**, lazy 146, eager 151 | 2.98× | - |
| q8: participação no mercado | **eager 873** | **streaming 213**, eager 505, lazy 546 | 4.11× | - | **eager 152** | **streaming 49.7**, lazy 53.5, eager 78.2 | 3.06× | - |
| q9: lucro por país e ano | **eager 2175** | **streaming 922**, lazy 1780, eager 1839 | 2.36× | - | **eager 381** | **streaming 315**, lazy 374, eager 404 | 1.21× | - |
| q10: clientes com mais devoluções | **eager 1719** | **streaming 346**, lazy 492, eager 526 | 4.97× | - | **eager 497** | **streaming 148**, lazy 265, eager 284 | 3.36× | - |
| q11: peças de maior valor em estoque | **eager 139** | **lazy 36.9**, eager 37.9, streaming 51.7 | 3.77× | - | **eager 35.5** | **lazy 10.2**, streaming 10.7, eager 11.5 | 3.47× | - |
| q12: pedidos por modo de envio | **eager 952** | **streaming 449**, eager 497, lazy 500 | 2.12× | - | **eager 182** | **streaming 73.8**, eager 117, lazy 119 | 2.47× | - |
| q14: efeito de promoções | **eager 277** | **streaming 95.1**, lazy 134, eager 139 | 2.92× | - | **eager 64.1** | **streaming 40.0**, lazy 56.7, eager 58.1 | 1.60× | - |
| q15: maior fornecedor | **eager 341** | **streaming 87.0**, lazy 114, eager 121 | 3.91× | - | **eager 74.5** | **streaming 46.2**, lazy 68.2, eager 69.3 | 1.61× | - |
| q17: receita de pedidos pequenos | **eager 585** | **lazy 135**, streaming 142, eager 145 | 4.32× | - | **eager 68.6** | **lazy 18.3**, eager 20.7, streaming 21.7 | 3.74× | - |
| q18: clientes de pedidos grandes | **eager 2979** | **streaming 942**, eager 3119, lazy 3549 | 3.16× | - | **eager 972** | **streaming 255**, eager 554, lazy 621 | 3.81× | - |
| q19: receita com muitas condições | **eager 1686** | **streaming 591**, lazy 621, eager 829 | 2.85× | - | **eager 309** | **streaming 87.4**, lazy 159, eager 164 | 3.53× | - |
| q20: possíveis promoções | **eager 2336** | **streaming 846**, eager 986, lazy 1828 | 2.76× | - | **eager 658** | **streaming 282**, eager 384, lazy 527 | 2.34× | - |
| q21: fornecedores que atrasaram | **eager 13946** | **streaming 2701**, lazy 10176, eager 10508 | 5.16× | - | **eager 4564** | **streaming 1011**, lazy 1498, eager 1686 | 4.51× | - |
| q22: clientes sem pedidos | **eager 207** | **lazy 96.1**, streaming 103, eager 112 | 2.15× | - | **eager 76.5** | **streaming 21.9**, lazy 37.8, eager 40.8 | 3.49× | - |
| scan_q1: a q1 a partir do arquivo de `lineitem` | **eager 6283**, readWhere 6360, lazy 7304 | **streaming 1579**, lazy 1650, eager 1918 | 3.98× | - | **lazy 1737**, eager 2819, readWhere 2870 | **streaming 211**, lazy 381, eager 590 | 8.23× | - |
| scan_q6: a q6 a partir do arquivo de `lineitem` | **readWhere 1198**, eager 1200, lazy 1218 | **streaming 443**, lazy 443, eager 600 | 2.71× | - | **eager 389**, lazy 391, readWhere 396 | **streaming 69.5**, lazy 71.5, eager 179 | 5.60× | - |

<!-- fim -->

## O que a API expressa

Com DECIMAL e DATE já convertidos, a API expressa 20 das 22. Direto dos arquivos do gerador, nenhuma roda: 20 usam uma coluna DECIMAL ou DATE, e as outras duas são a q13 e a q16.

**O que falta, pelo número de consultas que destrava:**

| Falta | Consultas | Como é hoje |
|---|---|---|
| Ler DECIMAL e DATE do Parquet | 20: todas, menos q13 e q16. DECIMAL entra em 17 e DATE em 15. Só DECIMAL já bastaria para 5 (q2, q11, q17, q19, q22), só DATE para 3 (q4, q12, q21), e 12 precisam dos dois | `gen_tpch.py` converte os arquivos |
| Texto que contém um pedaço e, depois dele, outro: `LIKE '%a%b%'` ou `str.contains` com expressão regular | 2: q13 (`special` e depois `requests`) e q16 (`Customer` e depois `Complaints`) | não há como: `str.contains` só procura um texto literal, e não há função que dê a posição dele |

**O que tem jeito, mas com desvio:**

| Falta | Consultas | Como é hoje |
|---|---|---|
| Contas entre agregações dentro do `agg` | 3: q8, q14 e q17 | um `select` depois do `agg` |
| Tirar um número de um frame de uma linha, para usar num filtro | 3: q11, q15 e q22 | `toRows` e um `match`, na função `escalar` do código de medição |

**Uma por uma:**

| Consulta | A API expressa? | O que falta |
|---|---|---|
| q1, q3, q5, q6, q7, q9, q10, q18, q20 | sim | ler DECIMAL e DATE |
| q2, q19 | sim | ler DECIMAL |
| q4, q12, q21 | sim | ler DATE |
| q8, q14 | sim, com desvio | ler DECIMAL e DATE; contas entre agregações |
| q11, q22 | sim, com desvio | ler DECIMAL; número de um frame |
| q15 | sim, com desvio | ler DECIMAL e DATE; número de um frame |
| q17 | sim, com desvio | ler DECIMAL; contas entre agregações |
| q13, q16 | não | `LIKE '%a%b%'`; o resto delas compila |

## Conferência

Na medição, só se confere o número de linhas e a soma de uma coluna, com tolerância relativa de 1e-9. À parte, `bench.py confere` comparou os 22 resultados inteiros, linha a linha, de todos os nossos modos com os dos três modos do polars: em SF1 com 1 e com 16 threads, e em SF10 com 16. São iguais, com a mesma tolerância nos `float64`. A ordem das linhas do `sort` final não entra nessa comparação.

## Como repetir

```bash
python -m venv ONDE
ONDE/Scripts/python -m pip install tpchgen-cli==4.0.0      # no Linux, ONDE/bin
python -I scripts/gen_tpch.py PASTA --escala 1 --tpchgen ONDE/Scripts/tpchgen-cli
lake build api-bench
python -I scripts/bench.py confere PASTA --dados tpch
python -I scripts/bench.py run PASTA --dados tpch --saida docs/desempenho-tpch.md
python -I scripts/bench.py run PASTA --dados tpch --conjunto rapido
python -I scripts/bench.py run PASTA --dados tpch --tamanho sf10 --saida docs/desempenho-tpch.md
```

Cada rodada leva cerca de 1 minuto e 15 segundos em SF1 e de 7 minutos e meio em SF10. Arquivos que as medições leem, em Parquet Snappy e fora do git:

| Tabela | Linhas, SF1 | Bytes, SF1 | Linhas, SF10 | Bytes, SF10 |
|---|---:|---:|---:|---:|
| `region` | 5 | 1.622 | 5 | 1.622 |
| `nation` | 25 | 3.134 | 25 | 3.134 |
| `supplier` | 10.000 | 904.962 | 100.000 | 8.629.814 |
| `customer` | 150.000 | 13.241.181 | 1.500.000 | 125.884.767 |
| `part` | 200.000 | 6.644.287 | 2.000.000 | 63.177.715 |
| `partsupp` | 800.000 | 40.824.456 | 8.000.000 | 411.600.527 |
| `orders` | 1.500.000 | 54.722.547 | 15.000.000 | 589.477.064 |
| `lineitem` | 6.001.215 | 211.250.065 | 59.986.052 | 2.186.338.057 |
