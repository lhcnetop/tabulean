# TPC-H: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

O TPC-H em SF1 e SF10, com 20 das 22 consultas. Faltam a q13 e a q16, que pedem um filtro de texto que a API não tem (veja [as lacunas](#o-que-a-api-expressa)). **Os tempos são provisórios**: uma rodada só. Não é um resultado oficial do TPC-H: serve só para comparar os dois lados.

- Tempos em milissegundos, o melhor de até 5 execuções, parando quando a soma passa de 4 segundos. "Razão" é Tabulean ÷ polars.
- Os dois lados fazem os mesmos passos, escritos à mão e na mesma ordem, no modo imediato: escolher colunas, filtrar e juntar. O modo lazy do polars, com o otimizador, não foi medido.
- As tabelas já estão na memória: ler os arquivos não entra na conta. DECIMAL virou `float64`, e DATE virou `timestamp`, porque o Tabulean não lê os dois tipos.

**Onde o polars está mais longe, com 16 threads (SF1 e SF10):** q10 (8 e 10 vezes), q20 (8 e 10), q21 (7 e 6), q1 (5 nos dois), q2 (2 e 13) e q11 (2,5 e 5). As q10, q18, q20 e q21 agrupam por chaves com muitos grupos, como as consultas lentas do [H2O](desempenho-h2o.md). A causa não foi investigada.

## SF1 (6 milhões de linhas em `lineitem`)

<!-- tabela tpch sf1 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 695 | 110 | 6.3× | 331 | 69 | 4.8× |
| q2: fornecedor de menor custo | 8.5 | 3.4 | 2.5× | 6.8 | 2.9 | 2.3× |
| q3: pedidos de maior valor a entregar | 100 | 32 | 3.1× | 43 | 21 | 2.1× |
| q4: pedidos por prioridade, com atraso | 99 | 56 | 1.8× | 58 | 24 | 2.4× |
| q5: receita por país, na Ásia | 57 | 26 | 2.2× | 23 | 12 | 1.9× |
| q6: receita com desconto | 44 | 11 | 3.9× | 9.6 | 9.3 | 1.0× |
| q7: volume entre dois países | 95 | 39 | 2.5× | 36 | 21 | 1.7× |
| q8: participação no mercado | 73 | 31 | 2.3× | 20 | 11 | 1.8× |
| q9: lucro por país e ano | 143 | 88 | 1.6× | 61 | 37 | 1.7× |
| q10: clientes com mais devoluções | 346 | 48 | 7.3× | 271 | 33 | 8.1× |
| q11: peças de maior valor em estoque | 12 | 3.5 | 3.6× | 7.2 | 2.8 | 2.5× |
| q12: pedidos por modo de envio | 99 | 50 | 2.0× | 34 | 16 | 2.1× |
| q14: efeito de promoções | 27 | 12 | 2.3× | 12 | 7.3 | 1.6× |
| q15: maior fornecedor | 29 | 11 | 2.7× | 9.9 | 8.9 | 1.1× |
| q17: receita de pedidos pequenos | 51 | 12 | 4.1× | 8.9 | 4.4 | 2.0× |
| q18: clientes de pedidos grandes | 326 | 215 | 1.5× | 225 | 56 | 4.1× |
| q19: receita com muitas condições | 156 | 65 | 2.4× | 51 | 20 | 2.5× |
| q20: possíveis promoções | 355 | 66 | 5.4× | 279 | 35 | 7.9× |
| q21: fornecedores que atrasaram | 1765 | 767 | 2.3× | 990 | 145 | 6.8× |
| q22: clientes sem pedidos | 18 | 7.6 | 2.4× | 18 | 6.6 | 2.7× |

<!-- fim -->

## SF10 (60 milhões de linhas em `lineitem`)

<!-- tabela tpch sf10 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 7774 | 1119 | 6.9× | 3257 | 657 | 5.0× |
| q2: fornecedor de menor custo | 123 | 26 | 4.7× | 101 | 7.7 | 13.2× |
| q3: pedidos de maior valor a entregar | 1429 | 394 | 3.6× | 512 | 170 | 3.0× |
| q4: pedidos por prioridade, com atraso | 1378 | 899 | 1.5× | 890 | 243 | 3.7× |
| q5: receita por país, na Ásia | 698 | 472 | 1.5× | 164 | 90 | 1.8× |
| q6: receita com desconto | 455 | 114 | 4.0× | 79 | 91 | 0.9× |
| q7: volume entre dois países | 1104 | 321 | 3.4× | 369 | 163 | 2.3× |
| q8: participação no mercado | 812 | 541 | 1.5× | 141 | 86 | 1.6× |
| q9: lucro por país e ano | 2397 | 1938 | 1.2× | 744 | 416 | 1.8× |
| q10: clientes com mais devoluções | 4228 | 575 | 7.4× | 2928 | 293 | 10.0× |
| q11: peças de maior valor em estoque | 145 | 38 | 3.8× | 58 | 11 | 5.2× |
| q12: pedidos por modo de envio | 1208 | 509 | 2.4× | 404 | 123 | 3.3× |
| q14: efeito de promoções | 323 | 143 | 2.3× | 74 | 61 | 1.2× |
| q15: maior fornecedor | 404 | 130 | 3.1× | 91 | 74 | 1.2× |
| q17: receita de pedidos pequenos | 543 | 152 | 3.6× | 59 | 21 | 2.8× |
| q18: clientes de pedidos grandes | 4168 | 3348 | 1.2× | 2544 | 574 | 4.4× |
| q19: receita com muitas condições | 1870 | 853 | 2.2× | 327 | 176 | 1.9× |
| q20: possíveis promoções | 5435 | 994 | 5.5× | 3555 | 367 | 9.7× |
| q21: fornecedores que atrasaram | 30336 | 10993 | 2.8× | 10163 | 1777 | 5.7× |
| q22: clientes sem pedidos | 329 | 112 | 2.9× | 245 | 52 | 4.7× |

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

Na medição, só se confere o número de linhas e a soma de uma coluna, com tolerância relativa de 1e-9. À parte, `bench.py confere` comparou os 20 resultados inteiros com os do polars, linha a linha: em SF1 com 1 e com 16 threads, e em SF10 com 16. São iguais, com a mesma tolerância nos `float64`. A ordem das linhas do `sort` final não entra nessa comparação.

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

Em SF1, tudo leva cerca de 45 segundos, e o conjunto rápido (6 consultas), 35. Em SF10, tudo leva 4 minutos e meio. Arquivos que as medições leem, em Parquet Snappy e fora do git:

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
