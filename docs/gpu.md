# Vale a pena usar a GPU?

**Recomendação: não fazer agora.** A GPU ordena muito mais rápido que a CPU (10 milhões de chaves de 64 bits em 15 ms, com as cópias, contra 116 ms com 16 tarefas). Mas ela só pode substituir uma parte do `sort`, e a operação inteira ficaria 1,1 a 1,3 vez mais rápida. Antes disso há ganhos parecidos na CPU, sem C e sem placa de vídeo. Depois deles, só `sort` e `join` grandes, com chave numérica, justificam reabrir a questão, num pacote separado e opcional. Nada deste estudo entra na biblioteca: o modelo de custo e os programas de medida ficam em `Tests/` e `scripts/gpu/`.

Medidas de 14/12/2026: RTX 5080 em PCIe 5.0 x16 (driver 616.92), Ryzen 7 9700X (8 núcleos, 16 threads), DDR5-4800, Windows 11. **São provisórias**: outras compilações rodavam na mesma máquina. Com 1 tarefa, a mesma medida variou mais de cinco vezes entre execuções; com 16 tarefas, bem menos. As tabelas trazem o melhor tempo, em milissegundos.

| | O que é |
|---|---|
| **Provado** | O modelo de custo (`Tests/GpuCusto.lean`, fora da biblioteca): dadas as taxas, a partir de quantas linhas a GPU ganha, quando nenhuma GPU ganha e o teto do ganho. Já estava provado que uma permutação aceita por `checkPerm` (hoje em `Tests/Conferencia.lean`: o `sort` da biblioteca já não confere a ordem, porque ela está provada) dá o resultado certo, venha de onde vier. |
| **Medido** | As cópias, os kernels e as etapas da CPU. Permutações calculadas na GPU foram conferidas pelo Lean, com 3, 10 e 100 milhões de linhas: aceitas, iguais ao `sort` da biblioteca, e recusadas depois de trocar duas posições. |
| **Suposto** | Que as taxas valem em outra máquina. Que as etapas, medidas em programas separados, se somam quando estiverem no mesmo programa. O trabalho estimado no fim. |

## A regra que decide

A biblioteca não confia na GPU: o resultado tem de ser conferido na CPU. Então só serve uma operação cuja conferência custa bem menos que o cálculo.

- **Serve**: `sort` e o que se apoia numa ordenação (`rank`, quantis, `n_unique`), e os pares do `join`.
- **Não serve**: filtro, expressões e somas. Conferir é refazer a conta. Com `Float` nem isso basta: a ordem das somas muda o resultado, e a GPU e o numpy diferiram no último dígito em algumas medidas.

## Candidatas

Tempos de CPU da v0.1, de [`docs/desempenho.md`](https://github.com/lhcnetop/tabulean/blob/v0.1.0/docs/desempenho.md) (3,07 milhões de linhas), menos o `join` grande, medido aqui com 3 milhões de linhas de cada lado. A cópia é calculada com as taxas medidas: 19 GB/s de ida e 8 GB/s de volta, para memória recém-alocada.

| Operação | 1 thread | 16 threads | Ida (MB) | Volta (MB) | Cópias (ms) | Conferência barata? | Veredito |
|---|---:|---:|---:|---:|---:|---|---|
| `sort` por `float64`, 10 colunas | 448 | 139 | 25 | 12 | 2,8 | sim, já existe | possível, ganho pequeno |
| `rank` de `float64` | 630 | 197 | 25 | 12 | 2,8 | sim, já existe | primeiro a CPU (abaixo) |
| `join` com a direita do mesmo tamanho | 223 | 81 | 48 | 24 | 5,6 | sim, falta provar | a melhor candidata |
| `join` com 265 zonas | 89 | 49 | 25 | 12 | 2,8 | sim, falta provar | não: a busca numa tabela pequena já é barata |
| `group_by` com `quantile` ou `n_unique` | 250 | 32 a 34 | 49 | 12 | 4,1 | sim, falta provar | não agora |
| `group_by` com `len`, `sum`, `mean` | 27 | 4,5 | 74 | 0 | 3,9 | não | não |
| `filter` com duas condições | 34 | 14 | 49 | 0,4 | 2,6 | não | não |
| `with_columns` aritmético | 21 | 6,2 | 49 | 25 | 5,6 | não | não |
| `sum` e `mean` | 5,8 | 1,2 | 49 | 0 | 2,6 | não | não: a cópia já perde |
| Descomprimir Parquet, 10 colunas | 67 (leitura toda) | 26 (leitura toda) | 63 | 221 | 31 | não | não: a cópia já perde |

## Cópias

| Cópia de 8 bytes por linha | 1 milhão | 10 milhões | 100 milhões | Taxa |
|---|---:|---:|---:|---:|
| Ida, memória comum | 0,36 | 4,4 | 47 | 17 a 22 GB/s |
| Volta, memória comum já usada | 0,50 | 4,6 | 48 | 16 a 18 GB/s |
| Volta, memória recém-alocada | 1,0 | 9,8 | 115 | 7 a 8 GB/s |
| Ida ou volta, memória presa do driver | 0,15 | 1,4 | 14 a 15 | 51 a 57 GB/s |
| `memcpy` para a memória presa, 1 thread | 0,30 | 3,4 | 36 | 22 a 27 GB/s |

Os `ByteArray` do Lean ficam em memória comum, então valem as três primeiras linhas. Lançar um kernel vazio e esperar por ele leva 0,01 ms.

## Kernels

| | 1 milhão | 3 milhões | 10 milhões | 100 milhões |
|---|---:|---:|---:|---:|
| Soma de `int64`, dados já na GPU | 0,31 | 0,34 | 0,36 | 1,3 |
| Soma de `int64`, com a cópia | 0,71 | 1,7 | 5,1 | 51 |
| **Soma de `int64`, CPU, 16 tarefas** | **0,33** | **0,81** | **1,6** | **17** |
| `a - b * 0.5`, dados já na GPU | 0,01 | 0,05 | 0,29 | 2,9 |
| `a - b * 0.5`, com as três cópias | 1,2 | 3,8 | 14 | 148 |
| Radix de 64 bits com índice, dados já na GPU | 1,5 | 3,9 | 7,9 | 82 |
| Radix, com as cópias | 2,1 | 6,0 | 15 | 153 |
| **Radix, CPU, 16 tarefas** | **5,7** | **21** | **116** | **1265** |
| `join` por ordenação e busca, com as cópias | 2,9 | 9,0 | 24 | não medido |

O radix é simples (8 passadas de 8 bits, com índice), e há melhores. Com 10 milhões de linhas, metade do tempo já é cópia, então um kernel melhor baixaria o total de 15 para no mínimo 7 ms.

O ponto de virada do radix, medido com as cópias, fica entre 100 mil linhas (CPU 0,51; GPU 0,98) e 300 mil (CPU 1,35; GPU 1,17).

## O `sort` inteiro

16 tarefas. A tabela sintética tem 4 colunas `int64`; a de táxi, 10 colunas.

| | 1 milhão | 3 milhões | 10 milhões | 100 milhões | táxi, 3,07 milhões |
|---|---:|---:|---:|---:|---:|
| Hoje | 17 | 80 | 484 | 4337 | 137 |
| — chaves e radix | 5,7 | 21 | 116 | 1265 | 21 |
| — conferir | 2,1 | 6,4 | 75 | 1016 | 15 |
| — escolher as linhas | 9,3 | 49 | 212 | 2040 | 109 |
| Com a GPU no radix (calculado) | 14 | 65 | 383 | 3225 | 122 |
| Ganho | 1,3× | 1,2× | 1,3× | 1,3× | 1,1× |
| Teto, com uma GPU de tempo zero | 1,5× | 1,4× | 1,3× | 1,4× | 1,2× |

As etapas foram medidas em separado e não somam exatamente o total. O teto é o teorema `teto`: o que não vai para a GPU limita o ganho.

**O maior custo é escolher as linhas**, e ele tem conserto na CPU. Hoje cada coluna é uma tarefa só (`Cols.takeFn`). Cortando cada coluna em blocos com `Buf.ofFnT`, que a biblioteca já tem e já está provado, as 4 colunas saem assim:

| Escolher as linhas de 4 colunas | 1 milhão | 3 milhões | 10 milhões | 100 milhões |
|---|---:|---:|---:|---:|
| Como hoje | 6,1 | 49 | 195 | 2280 |
| Em blocos | 3,4 | 17 | 120 | 1387 |
| Economia em blocos, na CPU | 2,7 | 32 | 75 | 892 |
| Economia com o radix na GPU | 3,3 | 17 | 104 | 1196 |

Com 3 milhões de linhas, o conserto na CPU economiza o dobro da GPU. Com 10 milhões ou mais, a GPU economiza um pouco mais. As duas coisas se somam: com 10 milhões de linhas, o `sort` iria de cerca de 388 ms para 313 com os blocos e 209 com os dois (calculado).

## O `join`

A GPU ordenaria a direita e acharia, para cada linha da esquerda, a primeira posição com chave maior ou igual. A CPU confere a ordem da direita e os dois vizinhos de cada posição; isso determina também as linhas **sem** par e as chaves repetidas.

| 16 tarefas, uma chave `int64`, uma linha por chave | 1 milhão | 3 milhões | 10 milhões |
|---|---:|---:|---:|
| `join` de hoje, todo | 27 | 81 | 471 |
| GPU, com as cópias | 2,9 | 9,0 | 24 |
| Conferir na CPU | 2,4 | 14 | 128 |
| Escolher a coluna da direita, como hoje | 1,3 | 18 | 131 |
| Total com a GPU (calculado) | 6,6 | 41 | 283 |
| Ganho | 4× | 2× | 1,7× |

É o maior ganho encontrado, com três ressalvas: o total é uma soma de partes; a conferência foi só medida, e falta o teorema que a liga a `joinList`; e não medi um `join` por ordenação na CPU, que pode reduzir a diferença.

## O que o modelo prova

`Tests/GpuCusto.lean`, sem Mathlib e fora da biblioteca. `scripts/check.sh` o compila, e a compilação falha se uma prova usar um axioma além de `propext`, `Classical.choice` e `Quot.sound`. Tempo da GPU = lançamento + linhas × (cópia + kernel + conferência), com as taxas como hipótese.

- `ganha_iff`: contra uma CPU que gasta `w` por linha, a GPU ganha **exatamente** quando o número de linhas passa de `lançamento / (w - custo por linha)`.
- `ganha_de_cotas`: o mesmo com tempos que não são retas; bastam uma cota inferior para a CPU e uma superior para a GPU.
- `radix_ganha`: com as cotas medidas (CPU de 4,49 ns por linha ou mais; GPU até 0,9 ms mais 1,8 ns por linha), a GPU ganha no radix a partir de **334.573 linhas**. As cotas têm folga, e por isso o número fica acima do ponto de virada medido.
- `nenhuma_gpu_ganha`: se a cópia mais a conferência custam o que a CPU gasta, nenhuma GPU ganha, nem com um kernel de tempo zero.
- `soma_nao_ganha`: é o caso da soma de `int64`. A cópia custa 350 ps por linha ou mais, e a CPU soma em até 329 ps com 1 milhão de linhas ou mais.
- `teto` e `sort_teto`: com 3 milhões de linhas e 4 colunas, trocar só o radix nunca deixa o `sort` 1,4 vez mais rápido.

**Onde o modelo erra.** O custo por linha da CPU não é constante: o radix vai de 4,5 ns por linha (300 mil) a 12,6 (100 milhões), quando os dados deixam de caber no cache. O erro é a favor da CPU, e o ponto de virada continua válido porque usa cotas. O modelo também não trata da disputa pela placa, da memória da GPU (16 GB; 100 milhões de linhas usaram uns 3 GB) nem da primeira compilação dos kernels (0,2 s, depois em cache).

A soma só perde porque os dados estão na memória comum. Com memória presa a cópia de 100 milhões de linhas leva 15 ms, contra 17 da soma na CPU, mas os dados teriam de nascer lá.

## O que fazer, em ordem

1. **Cortar as colunas em blocos ao escolher as linhas** (`Cols.takeFn`). Na biblioteca, só o `sort` passa por ali.
2. **Passar o número de tarefas ao radix do `rank`**. Feito: `RankKern.ordered` passa esse número a `sortPerm`.
3. **Medir de novo.** Se `sort` e `join` com dezenas de milhões de linhas forem um uso real, um pacote opcional faz sentido.

Esse pacote teria:

| Parte | Trabalho (estimativa, não medida) |
|---|---|
| Na biblioteca: um `sort` que recebe uma permutação de fora e a confere. Sem `extern`; a prova já existe. | 1 dia |
| No pacote: C para abrir a `OpenCL.dll`, os kernels daqui e a volta para a CPU se algo falhar | 3 a 5 dias |
| Na biblioteca: a conferência do `join` e o seu teorema | 1 a 2 semanas |

O pacote usaria `extern`. Um erro no C pode derrubar o programa ou corromper a memória, e isso a conferência não cobre; ela só garante que uma permutação errada é recusada.

## Não medido

- Ordenação e `join` por texto, e `join` com muitas chaves repetidas.
- CUDA. O `nvcuda.dll` está na máquina, mas escrever kernels em C para ele pede o CUDA Toolkit (developer.nvidia.com, alguns GB). Não faz falta para a conclusão: o teto do `sort` vale para qualquer kernel.
- Outras placas e outros sistemas.

## Como repetir

Só com o driver de vídeo, o Python com numpy e o Lean:

```bash
lake build gpu-custo   # as provas do modelo de custo
python -I scripts/gpu/medir.py --n 1e6,3e6,1e7,1e8
lake build gpu-perfil
.lake/build/bin/gpu-perfil sort 3000000
.lake/build/bin/gpu-perfil join 3000000
.lake/build/bin/gpu-perfil taxi yellow_tripdata_2023-01.parquet
```

A ida e volta, com a conferência do Lean sobre o resultado da GPU:

```bash
.lake/build/bin/gpu-perfil grava 3000000 k.bin
python -I scripts/gpu/medir.py --ordena k.bin p.bin
.lake/build/bin/gpu-perfil confere 3000000 p.bin
```
