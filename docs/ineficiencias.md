# De onde vem a diferença para o polars

Este documento separa por **causa**, e não por consulta, o tempo que o Tabulean gasta a mais que o polars no H2O e no TPC-H.

**Resumo.** Três causas explicam a maior parte:

1. **O `group_by` agrupa de novo o que já estava agrupado.** Cada agregação refaz a tabela de grupos inteira.
2. **`n_unique` por grupo** é quase todo o tempo da q21 do TPC-H.
3. **A cópia das linhas escolhidas** por um filtro ou `join` é lenta, e a de texto mais ainda.

Com 16 threads há uma quarta: no `join`, a tabela do lado direito é montada por uma tarefa só, mesmo quando o lado direito é o maior.

As duas primeiras e a quarta se resolvem em Lean puro. Nada aqui exige C com certeza; a cópia é a única em que C pode vir a ser discutido.

## Causas, da maior para a menor

Tempos em milissegundos, "1 / 16" = com 1 e com 16 threads. Os ganhos são **estimativas**, não medições. H2O com 10 milhões de linhas, TPC-H em SF10 (60 milhões de linhas em `lineitem`).

| # | Causa | Consultas afetadas | Quanto custa | O que resolveria | Ganho estimado | Esforço |
|---|---|---|---|---|---|---|
| 1 | Cada agregação refaz a tabela de grupos | H2O q2, q3, q5, q6, q7, q9, q10; TPC-H q1 | H2O q9, K=10 mil: 8600 / 4200. TPC-H q1: 2600 / 1200. H2O q5, K=100: 890 / 210 | Numerar os grupos uma vez e somar direto pela posição | q5 de K=100: de 1340 para 200 a 400 com 1 thread. Com milhões de grupos, incerto | Médio a grande; Lean |
| 2 | `n_unique` por grupo com muitos grupos | TPC-H q21 | 21300 + 10700 / 4800 + 3700; o polars leva 5500 + 3900 / 680 + 650 | Juntar as linhas de cada grupo e contar os distintos dentro dele | Metade do tempo da q21, ou mais | Médio; Lean |
| 3 | Cópia das linhas que passam no filtro | TPC-H q1, q4, q10, q21; H2O q1 a q3 de `join` | q1: 3400 / 1800, contra 670 / 870. Filtro da q21: 1000 / 370, contra 110 / 110 | Copiar trechos seguidos de uma vez, quando quase tudo passa | De 2 a 4 vezes nesse passo | Médio; Lean primeiro |
| 4 | Tabela do `join` montada numa tarefa só, sempre com o lado direito | TPC-H q2, q4, q21, q22; H2O q5 de `join` | Com 16 threads: q4 cerca de 670, q22 260, q21 270, q2 76, H2O q5 210 | Montar com o lado menor; dividir a tabela em partes | q2 e q22: a maior parte do tempo. q4: cerca de metade | Médio; Lean |
| 5 | Cópia de texto em ordem aleatória | H2O q5 de `join` | 1900 / 1160, contra 240 / 230 | Copiar só uma referência ao texto, ou dicionário | Até 5 vezes nesse passo | Grande; muda a coluna de texto |
| 6 | Uma `String` por linha na busca por texto | H2O q4 de `join` | 910 / 160 | Comparar e espalhar os bytes, como o `semi` já faz | Cerca de 600 / 60 | Pequeno; Lean |
| 7 | H2O q8: ordenar tudo para ficar com dois | H2O q8 | K=10 mil: 680 / 230, contra 80 / 120 do `top_k` por grupo | Um `top_k` por grupo | De 3 a 5 vezes | Médio; Lean |
| 8 | `drop_nulls` copia a tabela mesmo sem nulos | H2O q8 | 128 / 78, contra 0,2 | Devolver a própria tabela quando não há nulo | Quase todo esse passo | Pequeno; Lean |
| 9 | Contas entre colunas | TPC-H q1; H2O q9 | q1: 280 / 100, contra 56 / 62. H2O q9: 146 / 35, contra 8 / 8 | A investigar | Desconhecido | A investigar |
| 10 | Devolução de memória ao sistema | Quase todas, com 16 threads | De 3% a 24% com 16 threads; de 0% a 11% com 1 | Um ajuste de ambiente do alocador, sem mudar código | O mesmo | Pequeno, mas é decisão de quem usa |

## Como cada causa foi confirmada

**1. Agrupar de novo.** Três medidas no H2O, K=100, 1 thread:

- Uma soma leva 445 ms, duas 886 e três 1338. Cada soma custa uma passada completa. No polars: 107, 140 e 200.
- Com a numeração dos grupos pronta, que leva 51 ms, somar uma coluna inteira leva **8 ms** e uma de `float64`, 188 ms.
- Com chave de texto (q3), numerar leva 407 ms, mas o `len` leva 858. Os 450 ms que sobram são o agrupamento de uma coluna que **já era o número do grupo**.

A soma de `float64` ganha menos porque o resultado é definido por blocos de linhas, e isso não pode mudar. Com cerca de 10 milhões de grupos, a numeração sozinha já leva 1650 ms com 1 thread, mais que os 1090 do polars para o `len` inteiro: ali a causa 1 é só parte do problema.

**2. `n_unique`.** Na q21, o mesmo `group_by` só com `len` leva 3300 / 930 ms; com `n_unique`, 21300 / 4800. Os outros passos da consulta somam cerca de 2700 / 1300. O caminho atual guarda todos os pares (chave, valor) numa tabela só, do tamanho das 60 milhões de linhas. Que o custo seja espera de memória é **suposição**.

**3. Cópia das linhas.** Na q1, 59 dos 60 milhões de linhas passam. Filtrar com uma coluna numérica leva 560 / 330 ms, contra 70 / 66. No `join` q1, copiar uma coluna `int32` com os índices prontos leva de 10 a 14 ms contra 2,4, e uma de texto, de 83 a 137 contra 9. A falta de instruções SIMD no laço é **suposição**. Que o polars não copie os bytes do texto também é, embora seja o desenho conhecido do formato dele.

**4. Tabela do `join`.** A montagem, medida sozinha, leva o mesmo tempo com 1 e com 16 threads: q4 1000 / 830, q22 310 / 330, q21 320 / 310. Com 16 threads ela é quase todo o passo. Na q2, a tabela é montada com 8 milhões de linhas para procurar 7854.

**5. Texto em ordem aleatória.** Com os mesmos índices, a coluna `int32` empata com o polars (51 ms os dois). As de texto levam 540 e 583 ms contra 64 e 48.

**6. `String` por linha.** A busca atual leva 914 / 157 ms. A busca do `semi` nas mesmas colunas, que já compara bytes, leva 293 / 93. As duas não fazem exatamente o mesmo trabalho, então a diferença é uma aproximação.

**7 e 8. H2O q8.** Os passos foram medidos separados. Com a mesma receita da nossa consulta, o polars também gasta mais (300 ms no `rank`): parte da diferença é de algoritmo.

**10. Memória.** As mesmas medidas, com `MIMALLOC_PURGE_DELAY=-1`: o `join` q1 vai de 206 para 156 ms com 16 threads e de 555 para 526 com 1. Páginas grandes (`MIMALLOC_ALLOW_LARGE_OS_PAGES=1`) não mudaram nada de forma consistente.

## E a memória

Medida à parte, em [desempenho-memoria.md](desempenho-memoria.md). No pico total, o Tabulean costuma ocupar menos que o polars (0,8 vez em SF10). O que a consulta gasta **além dos dados** é que passa, e os piores casos são os das causas 1 e 2:

| Consulta | Causa | Tabulean | polars |
|---|---|---:|---:|
| H2O q6, K=10 mil | 1 | 2,1 GB | 0,8 a 0,9 GB |
| H2O q5, K=100 | 1 | 400 a 450 MB | 70 a 80 MB |
| TPC-H q21, SF10 | 2 | 3,3 a 3,5 GB | 2,1 a 2,8 GB |

Que a causa do gasto de memória seja a mesma do tempo é **hipótese**, ainda não testada.

O ajuste da causa 10 tem um preço: o processo deixa de devolver a memória solta. Quanto isso aumenta o pico não foi medido.

## As cinco pistas sobre o `join`

| Pista | Veredito |
|---|---|
| A tabela do lado direito é montada numa tarefa só | **Confirmada** (causa 4) |
| Chaves `int32` são copiadas para 64 bits | **Confirmada, mas não compensa**: 9 ms em 10 milhões de linhas |
| Cada chave de texto vira uma `String` | **Confirmada** (causa 6) |
| O caminho de muitos pares junta os blocos em `Array` | **Não separada.** O passo inteiro leva 1240 / 520 ms. Com 1 thread, o `join` inteiro do polars leva 1600, então só importa com 16 (210 no polars) |
| Espera de memória na busca | **Indício.** A mesma quantidade de buscas leva 111 ms numa tabela de poucas linhas e 1240 numa de 10 milhões, mas o segundo passo também monta os pares. O polars tem o mesmo custo com 1 thread |

## A perda de 15% a 25% com 1 thread no `group_by` novo

**Explicada só em parte.** O `group_by` por texto passou a numerar os grupos em passadas separadas: montar a tabela, achar o número de cada linha e conferir os bytes.

- Com 100 mil grupos, a tabela é montada por 16 tarefas, e cada uma lê todas as linhas. Com uma thread só, isso custa 113 ms em vez de 73. São 40 ms, cerca de 3% da q3.
- Com mil grupos (q3 e q7 com K=10 mil), montar com 16 tarefas ou uma dá no mesmo: 61 ms. Ali a suspeita são as passadas de achar e conferir, 162 ms. A versão antiga não foi medida por etapa, então isso é **suposição**.

A correção da causa 1 recupera mais do que essa perda.

## O que não compensa atacar agora

- **Cópia das chaves `int32`**: 9 ms.
- **Páginas grandes**: sem efeito.
- **Ordem dos passos nas consultas**: é a mesma nos dois lados, e não achamos diferença aí.
- **Parar de ganhar depois de 4 a 8 threads**: a soma por grupo vai de 416 ms (1) para 212, 127, 105 e 101 (2, 4, 8 e 16). A máquina tem 8 núcleos físicos, e o polars também só ganha 2,3 vezes nessa operação. Limite de memória é a suposição mais provável.

**Um ponto sem explicação:** a média de uma coluna `int32` para em 33 ms de 4 threads em diante, e a de `float64` chega a 6,6. Uns 27 ms não se dividem entre as tarefas.

## A comparação não é de todo igual

O Tabulean garante a ordem dos grupos e das linhas do `join`. Os benchmarks rodam o polars **sem** pedir a ordem. Com 1 thread, pedir a ordem não custa quase nada a ele, e às vezes ajuda. Com 16 threads e milhões de grupos, custa de 1,4 a 2,3 vezes:

| Com 16 threads | polars | polars, com ordem | Tabulean |
|---|---:|---:|---:|
| H2O q10, K=100: `len` | 344 | 637 | 1188 |
| H2O q2, K=10 mil: `len` | 338 | 595 | 1051 |
| TPC-H q21: `n_unique` por pedido | 678 | 1072 | 4793 |

## Como foi medido

- Em 15/12/2026, sobre o commit `8a8cdce`. Melhor de 3 execuções de cada etapa, com os dados já na memória, uma rodada só: os números são provisórios.
- As etapas foram medidas sozinhas. A soma delas não fecha exatamente com a consulta: na q21 passa do tempo da consulta inteira (27800 ms com 1 thread).
- "1 thread" é `LEAN_NUM_THREADS=1`: o trabalho ainda é dividido em 16 tarefas, que rodam uma depois da outra.
- **A máquina não estava livre.** Outros programas pesados rodaram nela na mesma noite, parte deles em horários que não foram anotados. Todos os tempos absolutos são suspeitos e vão ser repetidos.
- O TPC-H foi medido duas vezes, e a tabela usa a segunda. Entre as duas, as etapas de mais de 200 ms mudaram até 46% com 1 thread e até 25% com 16. O `n_unique` maior da q21, por exemplo, deu 16200 e depois 21300 ms com 1 thread, e 4700 e 4800 com 16.
- As três primeiras causas são diferenças de 2 a 10 vezes, maiores que essa variação. A ordem entre causas próximas na tabela pode mudar.
