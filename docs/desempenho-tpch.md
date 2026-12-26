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

**Onde o polars está mais longe, com 16 threads (SF1 e SF10):** `scan_q1` (7 e 8 vezes), q4 (4 e 6), q10 (5 e 3), `scan_q6` (3 e 5), q21 (3 e 5), q18 (5 e 4), q17 (3 e 4) e q11 (4 e 3). Na q6, com 16 threads, quase empata.

**O nosso plano e o teto:**
- Na q1, na memória, o plano agrupa sem copiar as linhas filtradas: é 1,4 vez mais rápido que o eager com 1 thread, e de 2,2 a 2,8 vezes com 16. Na q6, ganha até 10%.
- Na `scan_q1`, com 16 threads, o plano é 1,7 vez mais rápido que o eager, porque agrupa enquanto lê. Com 1 thread, é de 10 a 17% mais lento.
- Na q6, um kernel que já existe filtra e soma numa passada. Em SF10, com 16 threads, leva 34 ms, contra 41 da API e 41 do polars. Com 1 thread, a API já é mais rápida que ele: 184 ms contra 261, e o polars leva 68.

## SF1 (6 milhões de linhas em `lineitem`)

<!-- tabela tpch sf1 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.00× | 0 de 22 | 3.00× | 2.25× | 1 de 22 |
| 16 | 2.70× | 0 de 22 | 2.71× | 1.89× | 3 de 22 |
| o melhor de 1 e 16 | 2.70× | 0 de 22 | 2.71× | 1.89× | 3 de 22 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto | razão, com qualquer número de threads |
|---|---|---|---:|---:|---|---|---:|---:|---:|
| q1: resumo de preços por situação | **lazy 298**, eager 432 | **streaming 63.6**, eager 82.9, lazy 86.2 | 4.69× | - | **lazy 84.3**, eager 232 | **streaming 30.1**, eager 36.7, lazy 41.9 | 2.81× | - | 2.81× (16 e 16) |
| q2: fornecedor de menor custo | **eager 4.58** | **lazy 3.22**, eager 3.34, streaming 3.79 | 1.42× | - | **eager 2.06** | **lazy 1.64**, eager 2.19, streaming 3.22 | 1.26× | - | 1.26× (16 e 16) |
| q3: pedidos de maior valor a entregar | **eager 71.5** | **streaming 24.6**, lazy 26.8, eager 28.6 | 2.91× | - | **eager 33.1** | **streaming 15.2**, lazy 16.0, eager 17.4 | 2.18× | - | 2.18× (16 e 16) |
| q4: pedidos por prioridade, com atraso | **eager 46.0** | **streaming 20.6**, eager 48.2, lazy 48.8 | 2.23× | - | **eager 32.7** | **streaming 8.03**, lazy 17.6, eager 18.1 | 4.07× | - | 4.07× (16 e 16) |
| q5: receita por país, na Ásia | **eager 67.6** | **streaming 19.6**, lazy 24.4, eager 26.0 | 3.44× | - | **eager 19.7** | **lazy 6.50**, streaming 6.78, eager 8.15 | 3.03× | - | 3.03× (16 e 16) |
| q6: receita com desconto | **lazy 18.0**, eager 19.5 | **streaming 7.19**, lazy 10.8, eager 11.2 | 2.50× | 27.3 | **lazy 5.09**, eager 5.10 | **streaming 4.71**, lazy 7.86, eager 8.11 | 1.08× | 4.84 | 1.08× (16 e 16) |
| q7: volume entre dois países | **eager 81.0** | **streaming 26.1**, lazy 35.6, eager 36.7 | 3.10× | - | **eager 29.2** | **streaming 14.1**, lazy 15.1, eager 17.1 | 2.06× | - | 2.06× (16 e 16) |
| q8: participação no mercado | **eager 71.8** | **streaming 21.5**, lazy 25.4, eager 29.9 | 3.35× | - | **eager 17.9** | **lazy 5.69**, eager 8.03, streaming 8.30 | 3.14× | - | 3.14× (16 e 16) |
| q9: lucro por país e ano | **eager 148** | **streaming 59.7**, eager 81.6, lazy 86.7 | 2.49× | - | **eager 42.2** | **streaming 22.3**, eager 25.0, lazy 28.1 | 1.89× | - | 1.89× (16 e 16) |
| q10: clientes com mais devoluções | **eager 140** | **streaming 29.4**, lazy 43.2, eager 44.5 | 4.76× | - | **eager 78.8** | **streaming 16.1**, lazy 22.9, eager 27.8 | 4.90× | - | 4.90× (16 e 16) |
| q11: peças de maior valor em estoque | **eager 12.1** | **lazy 3.35**, eager 3.49, streaming 5.53 | 3.62× | - | **eager 6.23** | **lazy 1.62**, eager 2.30, streaming 3.05 | 3.85× | - | 3.85× (16 e 16) |
| q12: pedidos por modo de envio | **eager 77.7** | **streaming 44.4**, lazy 47.5, eager 48.3 | 1.75× | - | **eager 20.1** | **streaming 8.67**, lazy 13.0, eager 13.2 | 2.32× | - | 2.32× (16 e 16) |
| q14: efeito de promoções | **eager 15.7** | **streaming 9.22**, lazy 11.4, eager 11.8 | 1.70× | - | **eager 7.09** | **streaming 4.73**, lazy 6.02, eager 6.58 | 1.50× | - | 1.50× (16 e 16) |
| q15: maior fornecedor | **eager 16.8** | **streaming 9.49**, lazy 10.8, eager 11.1 | 1.77× | - | **eager 6.97** | **streaming 6.24**, lazy 7.50, eager 8.17 | 1.12× | - | 1.12× (16 e 16) |
| q17: receita de pedidos pequenos | **eager 58.0** | **eager 12.5**, streaming 14.1, lazy 20.3 | 4.63× | - | **eager 8.39** | **eager 3.01**, lazy 3.22, streaming 3.36 | 2.79× | - | 2.79× (16 e 16) |
| q18: clientes de pedidos grandes | **eager 217** | **streaming 68.3**, eager 188, lazy 194 | 3.17× | - | **eager 78.9** | **streaming 17.4**, lazy 35.2, eager 39.5 | 4.53× | - | 4.53× (16 e 16) |
| q19: receita com muitas condições | **eager 145** | **streaming 58.6**, lazy 60.8, eager 63.1 | 2.47× | - | **eager 35.5** | **streaming 10.6**, lazy 14.8, eager 15.5 | 3.34× | - | 3.34× (16 e 16) |
| q20: possíveis promoções | **eager 143** | **streaming 42.1**, lazy 61.1, eager 61.9 | 3.39× | - | **eager 43.0** | **streaming 18.0**, lazy 26.5, eager 28.4 | 2.39× | - | 2.39× (16 e 16) |
| q21: fornecedores que atrasaram | **eager 962** | **streaming 224**, lazy 718, eager 719 | 4.30× | - | **eager 323** | **lazy 108**, streaming 109, eager 116 | 2.98× | - | 2.98× (16 e 16) |
| q22: clientes sem pedidos | **eager 18.2** | **lazy 7.29**, eager 7.54, streaming 12.6 | 2.49× | - | **eager 7.34** | **streaming 3.22**, lazy 3.92, eager 4.28 | 2.28× | - | 2.28× (16 e 16) |
| scan_q1: a q1 a partir do arquivo de `lineitem` | **readWhere 577**, eager 581, lazy 637 | **streaming 136**, eager 144, lazy 148 | 4.24× | - | **lazy 173**, readWhere 285, eager 286 | **streaming 25.6**, lazy 42.2, eager 63.3 | 6.75× | - | 6.75× (16 e 16) |
| scan_q6: a q6 a partir do arquivo de `lineitem` | **lazy 89.8**, readWhere 92.1, eager 92.1 | **eager 43.7**, streaming 44.0, lazy 44.3 | 2.06× | - | **readWhere 38.1**, eager 38.3, lazy 39.9 | **streaming 14.6**, lazy 15.1, eager 20.3 | 2.61× | - | 2.61× (16 e 16) |

<!-- fim -->

## SF10 (60 milhões de linhas em `lineitem`)

<!-- tabela tpch sf10 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Threads | Nosso melhor ÷ melhor polars | Mais rápido em | Nosso eager ÷ melhor polars | Nosso melhor ÷ polars eager | Mais rápido em |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.15× | 0 de 22 | 3.22× | 1.79× | 2 de 22 |
| 16 | 3.04× | 0 de 22 | 3.04× | 1.83× | 4 de 22 |
| o melhor de 1 e 16 | 3.04× | 0 de 22 | 3.04× | 1.83× | 4 de 22 |

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | teto | Tabulean, 16 threads | polars, 16 threads | razão | teto | razão, com qualquer número de threads |
|---|---|---|---:|---:|---|---|---:|---:|---:|
| q1: resumo de preços por situação | **lazy 2997**, eager 4311 | **streaming 692**, lazy 894, eager 906 | 4.33× | - | **lazy 1002**, eager 2247 | **streaming 278**, eager 361, lazy 411 | 3.61× | - | 3.61× (16 e 16) |
| q2: fornecedor de menor custo | **eager 53.4** | **eager 25.5**, lazy 25.6, streaming 28.7 | 2.10× | - | **eager 27.4** | **lazy 7.77**, eager 8.67, streaming 9.09 | 3.52× | - | 3.52× (16 e 16) |
| q3: pedidos de maior valor a entregar | **eager 1026** | **streaming 281**, lazy 388, eager 448 | 3.65× | - | **eager 430** | **streaming 130**, lazy 158, eager 160 | 3.30× | - | 3.30× (16 e 16) |
| q4: pedidos por prioridade, com atraso | **eager 487** | **streaming 218**, eager 953, lazy 962 | 2.23× | - | **eager 353** | **streaming 59.2**, lazy 242, eager 249 | 5.95× | - | 5.95× (16 e 16) |
| q5: receita por país, na Ásia | **eager 847** | **streaming 231**, lazy 461, eager 476 | 3.67× | - | **eager 154** | **lazy 70.6**, eager 76.7, streaming 90.2 | 2.19× | - | 2.19× (16 e 16) |
| q6: receita com desconto | **lazy 184**, eager 205 | **streaming 68.4**, eager 117, lazy 118 | 2.68× | 261 | **lazy 41.3**, eager 44.8 | **streaming 40.9**, lazy 86.4, eager 86.4 | 1.01× | 33.9 | 1.01× (16 e 16) |
| q7: volume entre dois países | **eager 950** | **streaming 276**, lazy 309, eager 315 | 3.44× | - | **eager 349** | **streaming 125**, lazy 152, eager 155 | 2.78× | - | 2.78× (16 e 16) |
| q8: participação no mercado | **eager 810** | **streaming 223**, lazy 516, eager 532 | 3.64× | - | **eager 150** | **streaming 50.2**, lazy 53.5, eager 79.9 | 2.99× | - | 2.99× (16 e 16) |
| q9: lucro por país e ano | **eager 2234** | **streaming 944**, eager 1887, lazy 1888 | 2.37× | - | **eager 393** | **streaming 327**, lazy 372, eager 449 | 1.20× | - | 1.20× (16 e 16) |
| q10: clientes com mais devoluções | **eager 1461** | **streaming 363**, lazy 494, eager 543 | 4.03× | - | **eager 473** | **streaming 153**, lazy 270, eager 276 | 3.10× | - | 3.10× (16 e 16) |
| q11: peças de maior valor em estoque | **eager 141** | **lazy 37.4**, eager 37.6, streaming 52.0 | 3.76× | - | **eager 31.2** | **streaming 10.5**, lazy 10.6, eager 11.7 | 2.96× | - | 2.96× (16 e 16) |
| q12: pedidos por modo de envio | **eager 787** | **streaming 453**, eager 511, lazy 513 | 1.74× | - | **eager 148** | **streaming 75.6**, lazy 122, eager 125 | 1.96× | - | 1.96× (16 e 16) |
| q14: efeito de promoções | **eager 170** | **streaming 98.6**, lazy 151, eager 159 | 1.72× | - | **eager 48.5** | **streaming 41.6**, lazy 58.3, eager 59.3 | 1.16× | - | 1.16× (16 e 16) |
| q15: maior fornecedor | **eager 215** | **streaming 87.5**, eager 120, lazy 125 | 2.46× | - | **eager 58.1** | **streaming 48.2**, lazy 71.3, eager 72.0 | 1.20× | - | 1.20× (16 e 16) |
| q17: receita de pedidos pequenos | **eager 608** | **lazy 133**, streaming 144, eager 147 | 4.56× | - | **eager 73.3** | **lazy 19.2**, eager 21.2, streaming 21.9 | 3.82× | - | 3.82× (16 e 16) |
| q18: clientes de pedidos grandes | **eager 3020** | **streaming 827**, eager 3227, lazy 3421 | 3.65× | - | **eager 1010** | **streaming 273**, lazy 607, eager 620 | 3.70× | - | 3.70× (16 e 16) |
| q19: receita com muitas condições | **eager 1673** | **streaming 587**, lazy 613, eager 841 | 2.85× | - | **eager 307** | **streaming 88.0**, lazy 165, eager 182 | 3.49× | - | 3.49× (16 e 16) |
| q20: possíveis promoções | **eager 2256** | **streaming 898**, eager 977, lazy 1774 | 2.51× | - | **eager 642** | **streaming 306**, eager 362, lazy 519 | 2.10× | - | 2.10× (16 e 16) |
| q21: fornecedores que atrasaram | **eager 13733** | **streaming 2696**, lazy 10242, eager 10323 | 5.09× | - | **eager 4600** | **streaming 1018**, lazy 1590, eager 1701 | 4.52× | - | 4.52× (16 e 16) |
| q22: clientes sem pedidos | **eager 192** | **streaming 101**, lazy 115, eager 120 | 1.89× | - | **eager 68.9** | **streaming 24.1**, lazy 37.4, eager 40.2 | 2.86× | - | 2.86× (16 e 16) |
| scan_q1: a q1 a partir do arquivo de `lineitem` | **eager 5830**, readWhere 5958, lazy 6799 | **streaming 1558**, lazy 1702, eager 1954 | 3.74× | - | **lazy 1657**, eager 2807, readWhere 2867 | **streaming 217**, lazy 397, eager 612 | 7.63× | - | 7.63× (16 e 16) |
| scan_q6: a q6 a partir do arquivo de `lineitem` | **lazy 920**, eager 932, readWhere 952 | **streaming 439**, lazy 441, eager 549 | 2.10× | - | **eager 340**, readWhere 340, lazy 350 | **lazy 71.3**, streaming 71.4, eager 181 | 4.77× | - | 4.77× (16 e 16) |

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
