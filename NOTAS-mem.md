# Frente "desempenho em memória" (branch `mem`)

Kernels rápidos para operações em memória (filter, take, sort, agregações, groupBy, join,
map/zipWith), com paralelismo por `Task`, comparados com polars e pyarrow.compute.
Filosofia mantida: **a especificação simples continua sendo a definição**; a versão rápida é
trocada pelo compilador via `@[csimp]` (teorema de igualdade) ou é uma função separada com
teorema de igualdade/denotação. Onde a prova ficou cara demais, a função rápida é separada,
tem teste diferencial e a dívida está listada abaixo. Sem `sorry`, sem `implemented_by`,
sem `unsafe`, sem `partial`. Os teoremas principais dependem só de
`propext`, `Classical.choice` e `Quot.sound` (conferido com `#print axioms`).

## Como reproduzir

```
lake build mem-bench mem-check tabulean-tests
.lake/build/bin/mem-check                     # testes diferenciais (deve imprimir "ok")
python -I scripts/mem_bench_ref.py run --n 1000000 --reps 7 --threads 8
python -I scripts/mem_bench_ref.py run --n 10000000 --reps 3 --threads 8
```

O orquestrador roda `mem-bench` (Lean), polars (`POLARS_MAX_THREADS=1` e `=8`, processos
separados) e pyarrow (`pa.set_cpu_count(1)` e `8`), **com os mesmos dados sintéticos**
(fórmulas idênticas nos dois lados, ver `mkMain` em `Tests/MemBench.lean` e `gen` no script),
e confere os checksums de cada operação:

* `cs_int`: Σ (i+1)·bits(vᵢ) mod 2⁶⁴ das colunas inteiras (nulo ↦ constante), combinado
  entre colunas — **sensível à posição** (linha trocada muda o checksum);
* `cs_fbits`: o mesmo para os bits IEEE das colunas float (exato);
* `fsum`: Σ (i+1)·vᵢ das colunas float, comparado com tolerância relativa 1e-9 só nas
  agregações de float (soma em outra ordem difere no último bit).

Resultados de groupBy são ordenados pela chave e os de join por (id, r) antes do checksum
(fora da medição). A coluna "checksum" da tabela diz `ok` quando Lean 1t, Lean Nt, polars
1t/Nt e pyarrow 1t/Nt dão o mesmo resultado.

## O que mudou

### Núcleo (provado, trocado pelo compilador)

| peça | o quê | ligação com a especificação |
|---|---|---|
| `Word.uread`/`uwrite` (`Tabulean/Word.lean`, `Tabulean/Bitmap.lean`) | leitura/escrita com índice `USize` e limites provados (sem teste em runtime) | campos novos da classe `Word` com leis `uread_eq`/`uwrite_eq`; instâncias W8/W32/W64 provadas |
| `Buf.ufill`/`ofFnU`/`getU` (`Tabulean/Buf.lean`) | laço de construção com contador `USize`; `get` sem teste de limites | `@[csimp] ofFn_eq_ofFnU`, `@[csimp] get_eq_getU` (mesmas escritas, na mesma ordem: indução direta) |
| `foldR` (`Tabulean/Compute/Loop.lean`) | laço de dobra sobre `[lo, hi)` — vira `goto` com `USize` | `@[csimp] foldR_eq_foldRF`; lemas `foldR_split`, `foldR_full` (= `List.foldl` sobre `List.finRange`) |
| `parCombine` (`Tabulean/Compute/Par.lean`) | blocos ("morsels") de `blockSize = 65536` linhas, `T` tarefas `Task.spawn`, combinação em ordem | `parCombine_eq`: **o resultado não depende de `T`** (vale até para `comb` não associativo); `foldR_blocks` + `foldR_hom`: em blocos = sequencial para operações associativas |
| `selIdx` (`Tabulean/DataFrame.lean`) | seleção por um laço com `push` (antes: `Array.finRange` + `filter`) | `@[csimp] selIdx_eq_selIdxF` |
| `Column.map`/`zipWith` (`Tabulean/Ops.lean`) | sem `Option` por elemento; validade testada fora do laço (um ramo por combinação de bitmaps) | `@[csimp] map_eq_mapF`, `@[csimp] zipWith_eq_zipWithF` |
| `filterMask` | predicado `maskAt` sem `Option` | `filterMask_spec : df.filterMask m = df.filterIdx (fun i => m.get i == some true)` |
| `sortBy` | comparador sem `Option` | `@[csimp] sortBy_eq_sortByF` |
| `Cols.gather`, `Column.gather`, `take`, `filterIdx` | `@[specialize]`/`@[inline]`: o índice é especializado dentro do laço | — (mesma função) |

### Funções novas com teorema de igualdade (paralelas)

| função | teorema |
|---|---|
| `Column.sumI64 c T` | `sumI64_eq : c.sumI64 T = c.sumI64Spec` (soma sequencial dos não nulos, para todo `T`) |
| `Column.sumF64 c T` | `sumF64_eq : c.sumF64 T = c.sumF64Spec` — **semântica da soma de `Float` fixada em blocos de 65536 linhas** (determinística, independente de `T`) |
| `Column.count c T` | `count_eq : c.count T = c.countSpec` (`countP isSome` sobre a lista) |
| `Column.meanF64/meanI64/minI64/maxI64/minF64/maxF64` | definidas a partir das anteriores / de `parCombine` (independência de `T` por `parCombine_eq`) |
| `Cols.gatherT`, `DataFrame.takeT` | `gatherT_eq`, `takeT_eq` (uma tarefa por coluna) |
| `DataFrame.selIdxT`, `filterIdxT`, `filterMaskT` | `selIdxT_eq`, `filterIdxT_eq`, `filterMaskT_eq : df.filterMaskT m T = df.filterMask m` |
| `DataFrame.filterBy df nm f T` | `filterBy_eq : df.filterBy nm f T = df.filter (fun r => (r.get nm).any f)` (filtro por valor sem materializar máscara) |
| `Column.gatherOpt` | `get_gatherOpt` (denotação: `if ok j then c.get (idx j) else none`) |

### Outras funções novas

* `Tabulean/Compute/Join.lean` — `Column.gatherOpt`: escolha de linhas em que uma linha sem par sai nula, para os joins da API.
* `Tabulean/Compute/Raw.lean` — `rd64/wr64/rd32/wr32` com teste de limites barato
  (`i < a.usize / w`); fora da faixa lê 0/não escreve (nunca acesso inválido).

## Decisões (e porquês)

* **csimp onde as escritas são as mesmas.** A igualdade de `ByteArray`s só é barata de
  provar quando a versão rápida faz exatamente as mesmas escritas na mesma ordem (troca de
  contador `Nat` → `USize`, teste de limites → prova). Por isso `ufill`/`foldR` são csimp e
  quase todo o resto é construído com `Buf.ofFn`/`foldR`: os lemas `get_ofFn` continuam
  valendo e o caminho rápido vem de graça.
* **Paralelismo sem mudar a semântica.** `parCombine` fixa a ordem de combinação dos
  blocos; o número de tarefas só muda *quem* calcula cada bloco. Isso dá prova de
  igualdade para qualquer `T` — inclusive para `Float`, desde que a semântica seja "em
  blocos de 65536" (diferença para a soma sequencial: só arredondamento). Inteiros: provado
  igual à soma sequencial (associatividade de `Int64`).
* **`T` explícito** (parâmetro `T : Nat := 1`) em vez de configuração global: funções
  puras, o benchmark mede 1 thread e N threads com o mesmo binário, e a prova cobre todo `T`.
* **Nada de closures que devolvem escalares no laço quente.** `UInt64`/`Float` devolvidos
  por closure são encaixotados (alocação por elemento). Corrigir isso no groupBy levou a
  fase 1 de 13 ms → 1,7 ms (1M) e o paralelo de 73 ms → 1,2 ms. Por isso os kernels têm
  um ramo por (tipo, validade) com a função-chave inline.
* **Literais `Float` em laços** viram `Float.ofScientific` em runtime (≈ 50 ns cada); no
  benchmark as constantes são `def`s de topo (`c50`, `c11`, `c30`). Vale para usuários da lib.
* **`@[csimp]` só afeta código compilado depois do teorema**: as versões rápidas ficam
  antes das funções que as usam no mesmo arquivo (ex.: `ufill` antes de `Buf.gather`).
* **Ordem de grupos = ordem de 1ª aparição** (determinística, igual em 1 e N threads; polars
  `maintain_order=False` não garante ordem — o benchmark ordena os dois lados pela chave).
* **Join**: chaves nulas não casam (polars `nulls_equal=False`), a não ser com `nullsEqual := true` em `joinWith`;
  colunas repetidas da direita ganham o sufixo `_right`.
* **Sort de float com NaN**: `sortBy` usa `≤` de `Float` (não é ordem total com NaN); o `sort` da API põe todo
  NaN depois de +∞, como o polars. Sem NaN, e com os nulos no fim, os dois coincidem (testado).

## Benchmarks

Máquina com 16 threads lógicas; as outras duas frentes rodavam ao mesmo tempo (números
ruidosos; melhor de N). Tempos em ms. "Lean 8t" = parâmetro `T = 8`.

Operações: `filter_gt` = `filterMaskT (x > 50)` (≈ 50% das linhas, 7 colunas);
`filter_eq` = `g == 11` (≈ 0,4%); `take` = permutação aleatória de todas as linhas;
`sort_k` (int64, sem nulos), `sort_x_desc` (float64 desc), `sort_y` (float64 com nulos)
= `sort`; `sum/mean/min/max/count` = agregações de coluna; `groupby_g` (≈ 265
grupos, int64) e `groupby_p` (int32 com nulos, poucos grupos) = `groupBy` + soma/média/
contagem; `join_inner`/`join_left` = chave int64, direita com n/8 linhas; `map_x`/`zip_xy`
= `Column.map`/`zipWith` (sem versão paralela: "-"). As tabelas abaixo são de antes de o `mem-bench`
medir `sort_*`, `groupby_*` e `join_*` pela API (`sort`, `groupBy`, `joinWith`); os kernels medidos nesses casos foram removidos.

### 1M linhas

| op | Lean 1t | Lean 8t | polars 1t | polars 8t | pyarrow 1t | pyarrow 8t | checksum |
|---|---|---|---|---|---|---|---|
| filter_gt | 8.87 | 9.34 | 2.23 | 2.14 | 4.36 | 4.08 | ok |
| filter_eq | 2.33 | 1.78 | 0.76 | 0.31 | 0.27 | 0.27 | ok |
| take | 26.21 | 7.86 | 16.70 | 8.15 | 21.29 | 21.64 | ok |
| sort_k | 50.96 | 24.47 | 34.20 | 9.46 | 38.69 | 38.41 | ok |
| sort_x_desc | 37.68 | 28.97 | 29.80 | 14.47 | 33.75 | 34.35 | ok |
| sort_y | 36.91 | 32.07 | 30.43 | 14.97 | 36.82 | 38.96 | ok |
| sum_k | 0.55 | 0.35 | 0.06 | 0.06 | 0.19 | 0.19 | ok |
| sum_x | 1.12 | 0.48 | 0.06 | 0.06 | 0.20 | 0.20 | ok |
| mean_y | 2.56 | 0.98 | 0.13 | 0.13 | 1.14 | 1.14 | ok |
| min_k | 0.56 | 0.32 | 0.09 | 0.09 | 1.27 | 1.10 | ok |
| max_x | 1.20 | 0.45 | 0.09 | 0.09 | 2.84 | 2.92 | ok |
| count_y | 1.11 | 0.28 | 0.00 | 0.00 | 0.01 | 0.01 | ok |
| groupby_g | 7.68 | 2.77 | 5.45 | 1.79 | 5.43 | 5.53 | ok |
| groupby_p | 8.02 | 3.53 | 5.94 | 5.25 | 7.53 | 7.53 | ok |
| join_inner | 33.00 | 13.50 | 11.74 | 5.00 | 23.07 | 6.00 | ok |
| join_left | 48.20 | 22.39 | 17.63 | 9.05 | 27.65 | 7.23 | ok |
| map_x | 2.23 | - | 0.45 | 0.40 | 0.45 | 0.45 | ok |
| zip_xy | 4.86 | - | 0.34 | 0.27 | 0.32 | 0.30 | ok |

### 10M linhas

| op | Lean 1t | Lean 8t | polars 1t | polars 8t | pyarrow 1t | pyarrow 8t | checksum |
|---|---|---|---|---|---|---|---|
| filter_gt | 115.98 | 95.77 | 24.45 | 24.45 | 47.03 | 55.25 | ok |
| filter_eq | 24.31 | 16.78 | 11.08 | 6.04 | 5.02 | 9.10 | ok |
| take | 315.10 | 89.12 | 196.27 | 79.57 | 247.76 | 249.95 | ok |
| sort_k | 734.80 | 360.36 | 507.78 | 223.56 | 1007.37 | 951.00 | ok |
| sort_x_desc | 704.18 | 350.88 | 486.95 | 253.41 | 816.46 | 894.81 | ok |
| sort_y | 716.15 | 350.25 | 516.17 | 263.32 | 864.68 | 846.26 | ok |
| sum_k | 3.91 | 1.86 | 1.81 | 1.40 | 1.96 | 1.95 | ok |
| sum_x | 9.59 | 2.67 | 1.81 | 2.02 | 2.21 | 2.19 | ok |
| mean_y | 22.30 | 5.94 | 2.26 | 2.42 | 11.61 | 11.48 | ok |
| min_k | 3.91 | 1.70 | 1.55 | 1.62 | 11.16 | 9.17 | ok |
| max_x | 11.58 | 2.71 | 1.60 | 1.78 | 27.72 | 27.88 | ok |
| count_y | 9.93 | 2.47 | 0.00 | 0.00 | 0.04 | 0.03 | ok |
| groupby_g | 81.79 | 32.92 | 144.45 | 53.05 | 55.25 | 12.89 | ok |
| groupby_p | 83.96 | 40.34 | 77.18 | 68.41 | 75.59 | 16.93 | ok |
| join_inner | 389.05 | 161.75 | 457.86 | 96.83 | 320.63 | 69.03 | ok |
| join_left | 641.82 | 293.26 | 552.26 | 183.15 | 560.58 | 84.22 | ok |
| map_x | 26.13 | - | 17.02 | 9.32 | 11.21 | 9.65 | ok |
| zip_xy | 50.76 | - | 6.53 | 6.45 | 7.68 | 6.68 | ok |

Leitura rápida (contra o polars no modo eager; o lazy e o streaming não foram medidos aqui): em 10M, groupBy 1t já é mais rápido que polars 1t (82 vs 144 ms) e join
inner 1t empata (389 vs 458 ms); sort radix fica entre polars e pyarrow (1,4× polars);
agregações escalares paralelas ficam a 1–2× de polars (exceto `count`, que é bit a bit;
polars usa a contagem de nulos guardada). Pontos fracos: filtro (4–5× polars; o gather de 7
colunas não escala porque é limitado por memória e cada coluna é uma tarefa), `map`/`zipWith`
(sem paralelismo; `Bitmap.ofFn` bit a bit) e `count`.

Speedup 1→8 threads (10M): take 3,5×, sort 2,0×, sum_x 3,6×, mean_y 3,8×, max_x 4,3×,
count 4,0×, groupby 2,1–2,5×, join 1,8–2,4×, filtro 1,2–1,4×.

### Antes/depois (1M linhas, mesmo dia)

| op | antes | depois (1t) | depois (8t) |
|---|---|---|---|
| filter (k par, `tabulean-tests`) | 48 ms | 11 ms | — |
| sortBy (spec, `tabulean-tests`) | 461 ms | 399 (comparador sem `Option`, `sortBy_eq_sortByF`) ms | — |
| sort (radix, kernel removido) | — | ver tabela | ver tabela |

## Join da API por hash (provado)

`df.join`, `semiJoin` e `antiJoin` usam a tabela encadeada de `Compute/Chain.lean`, com prova
(`toRows_join`, `toRows_semiJoin`, `toRows_antiJoin`), para todo tipo de chave. Os
kernels antigos, só testados, foram removidos.

* A cadeia do balde percorre as linhas da direita em ordem crescente (são inseridas de trás para a
  frente), que é a ordem de saída. Uma entrada só aponta para uma menor, então a busca termina sem
  contador de passos.
* Tipos de largura fixa comparam um código `u64` que decide a igualdade da API; `utf8` compara o
  hash e depois a string.
* Com 2^32 linhas ou mais à direita, ou resultado que não cabe num frame, roda a definição.
* Nos laços paralelos, nada de closures compartilhadas: a contagem atômica de referências deixava
  16 tarefas mais lentas que uma.

Medição **provisória** (13/dez/2026, outras compilações na mesma máquina; melhor de 7;
`.lake/build/bin/execucao --bench`). Chave e uma ou duas colunas numéricas em cada lado, ms:

| caso | linhas | definição | 1 thread | 16 threads |
|---|---|---:|---:|---:|
| inner, `int64` | 4 mil × 500 | 47 | 0,08 | 0,08 |
| left, `int64` | 4 mil × 500 | 47 | 0,11 | 0,11 |
| semi, `int64` | 4 mil × 500 | 120 | 0,04 | 0,04 |
| inner, `utf8` | 4 mil × 500 | 52 | 2,0 | 2,0 |
| inner, `int64` | 1 milhão × 125 mil | — | 29 | 24 |
| left, `int64` | 1 milhão × 125 mil | — | 34 | 30 |
| semi, `int64` | 1 milhão × 125 mil | — | 14 | 9 |
| inner, `utf8` | 1 milhão × 125 mil | — | 366 | 263 |
| left, `utf8` | 1 milhão × 125 mil | — | 434 | 345 |
| semi, `utf8` | 1 milhão × 125 mil | — | 277 | 186 |

Abaixo de 65536 linhas (soma dos dois lados) roda uma tarefa só. A definição é quadrática: não foi
medida com 1 milhão de linhas. Copiar uma coluna `utf8` custa ~200 ms por milhão de linhas
(`StrBuf.build`, do núcleo: decodifica e confere cada string) e domina os casos de texto.

**Limite conhecido:** uma chave muito repetida à direita que divida o balde com outra chave
alonga a busca dessa outra. O resultado não muda, só o tempo.

## unique e valueCounts da API por hash (provado)

`df.unique` guarda as linhas que são a 1ª ocorrência de seu valor (`Chain.firsts`, `firsts_spec`),
para qualquer schema (`toRows_unique`, `toRows_uniqueT`). Com várias tarefas, cada uma cuida de uma
parte do espaço de hashes, então as tabelas não precisam ser fundidas. `df.valueCounts` é um
`group_by` com `len` (`toRows_valueCounts`): kernel `groupAgg` nas chaves de largura fixa,
`Std.HashMap` em série em `utf8`.

Mesma medição provisória da seção anterior, em ms:

| caso | linhas | valores | definição | 1 thread | 16 threads |
|---|---|---|---:|---:|---:|
| unique, `int64` | 10 mil | mil | 36 | 0,07 | 0,07 |
| unique, `utf8` | 10 mil | mil | 175 | 1,3 | 1,2 |
| valueCounts, `int64` | 10 mil | mil | 45 | 0,12 | 0,12 |
| valueCounts, `utf8` | 10 mil | mil | 61 | 1,5 | 1,5 |
| unique, `int64` | 1 milhão | 265 | — | 6,5 | 7,2 |
| unique, `int64` | 1 milhão | 250 mil | — | 26 | 11 |
| unique, duas `int64` | 1 milhão | 501 mil pares | — | 46 | 18 |
| unique, `utf8` | 1 milhão | 265 | — | 106 | 56 |
| unique, `utf8` | 1 milhão | 250 mil | — | 185 | 114 |
| valueCounts, `int64` | 1 milhão | 265 | — | 3,8 | 0,6 |
| valueCounts, `int64` | 1 milhão | 250 mil | — | 61 | 54 |
| valueCounts, `utf8` | 1 milhão | 265 | — | 114 | 112 |
| valueCounts, `utf8` | 1 milhão | 250 mil | — | 814 | 939 |

`valueCounts` com muitos valores distintos escala pouco: é o `groupAgg` com muitos grupos (ver
"Muitos grupos no `groupAgg`"). A suspeita anterior, os bits baixos de `Hash.mix`, não se confirmou:
com a segunda multiplicação o tempo não muda além do ruído.

## Soma de inteiros no `groupAgg` (provado)

O kernel acumula em cada grupo um par de palavras, e `Op` (`Compute/GroupOp.lean`) diz como um valor
entra no par e como se fundem os pares de dois blocos. A prova do kernel (`build_spec`) vale para
qualquer `Op`; cada agregação só prova o que o par significa (`sumF_pair`, `sum64_pair`,
`sum32_pair` em `Api/AggCore.lean`). `int32` é somado em 64 bits e truncado no fim.

Medição **provisória** (13/dez/2026, outras compilações na mesma máquina; melhor de 7;
`.lake/build/bin/execucao --bench-agg`). 1 milhão de linhas, chave `int64`, uma agregação, ms.
"Antes" é o agrupamento por `Std.HashMap`, sempre em série:

| agregação | grupos | antes | 1 thread | 16 threads |
|---|---:|---:|---:|---:|
| `sum` de `int64` | 265 | 85 | 6,1 | 0,9 |
| `sum` de `int32` (com nulos) | 265 | 82 | 6,9 | 1,0 |
| `sum` de `int64` | 125 mil | 210 | 51 | 34 |
| `sum` de `int32` (com nulos) | 125 mil | 230 | 50 | 33 |
| `sum` de `float64` (com nulos) | 265 | 7,6 | 7,7 | 1,1 |

`Float.toBits` e `Float.ofBits` são, as duas, chamadas de função no C gerado (`LEAN_EXPORT` em
`lean.h`). A `ofBits` custa uns 2 ciclos por valor e a `toBits`, que troca todo `NaN` pelo canônico, uns 5;
as duas impedem o compilador de juntar valores. Por isso a soma de `float64` recebe os bits do buffer e só
os lê com `ofBits`; com a ida e volta ela custava 25% a mais. Comparações, máximo e mínimo não chamam
nenhuma das duas: comparam a chave inteira `okey` (`Proof/Float64Key.lean`, `Compute/BitTest.lean`).

## Expressões por coluna (provado)

`Expr.evalCol` avaliava a função da linha, com `Option` e valor em caixa por elemento. Agora cada nó
da árvore tem um laço próprio (`Compute/VecOps.lean`), e `get_evalCol` continua com o mesmo enunciado.

* Um literal fica literal (`Opd.lit`): `x * 0.5` não monta uma coluna de `0.5`.
* Os nulos são tratados à parte, um byte do bitmap por vez. `&&`, `||`, `not` e `isNull` só mexem em bits.
* Sem nulos na entrada, a saída também não tem bitmap de validade.
* Um literal `Float` escrito dentro do laço é recalculado a cada linha (8 µs). Os limites do `cast` de
  `float64` para `int64` são constantes com nome por isso.
* Uma função recebida como argumento e usada duas vezes no laço não é aberta: cada linha a chama com os argumentos
  em caixa (45 vezes mais lento). Passe-a como instância de classe (`KeyRd`, em `Compute/BitTest.lean`).
* A instância precisa dizer o tipo (`Kern2.total (t := .float64) …`), senão o laço não é especializado.

**Em blocos.** `Expr.evalColT` corta as colunas usadas em blocos de 65536 linhas, avalia cada bloco numa
tarefa com os mesmos laços e junta os resultados (`Compute/Blocks.lean`, provado). Cortar e juntar são
cópias de bytes: o começo do bloco é múltiplo de 8, e o bitmap também sai por bytes. O texto é cortado com
os próprios bytes; com os do buffer inteiro, cada bloco validaria o UTF-8 de todos. Com uma thread só, a
cópia custa até 20% (`withColumns` de uma conta simples); `threads := 1` volta ao laço único.

**Índices do filtro.** Com mais de uma tarefa, `filterSel` guarda as linhas escolhidas num `Buf UInt32`
(`Compute/SelBuf.lean`, provado igual a `selIdx`), não num `Array (Fin n)`. Um `Array` entregue a uma tarefa é
percorrido inteiro para marcar cada elemento como compartilhado; um `ByteArray` não. O que não deu certo:
copiar as linhas de cada bloco em separado e juntar depois. Com 47 blocos de 10 colunas, a cópia de 97% das
linhas foi de 29 para 207 ms com 16 threads, pelo custo de alocar tantos buffers ao mesmo tempo.

3 milhões de linhas, 1 thread, em ms (provisório). Antes é a função da linha, medida no mesmo binário.

| expressão | antes | agora | com nulos, antes | com nulos, agora |
|---|---:|---:|---:|---:|
| `f - g * 0.5` | 309 | 13 | 539 | 19 |
| `i + i` | 213 | 1,8 | 347 | 2,4 |
| `f < g` | 182 | 5,3 | 270 | 6,3 |
| `f < g && i > 1000` | 347 | 7,7 | 727 | 9,0 |
| `when f < g then f else g` | 370 | 13 | 425 | 15 |
| `s == "chave-7"` | 596 | 143 | 556 | 115 |
| `filterE` com duas condições, 2 colunas | 323 | 15 | 300 | 19 |

### Comparação de textos pelos bytes (provado)

`==`, `<` e os outros quatro comparam as linhas no próprio buffer (`Compute/TextCmp.lean`), sem criar uma
`String` por linha. A ordem de `String` é a dos bytes, mas o valor de uma linha só são os bytes dela se eles
forem UTF-8 válido. Por isso:

* O buffer é validado uma vez. Primeiro se testa se é todo ASCII, 8 bytes por vez; só se não for, vale
  `validateUTF8`. Num buffer inválido, a coluna toda segue pelo caminho antigo.
* Cada linha confere que começa e termina entre dois caracteres. A que não confere é comparada como texto.
* A comparação pula 8 bytes por vez enquanto são iguais e termina byte a byte.

3 milhões de linhas, melhor de 3 execuções, em ms (provisório; 1 e 16 threads dão o mesmo, o laço é sequencial).

| expressão | antes | agora | com nulos, antes | com nulos, agora |
|---|---:|---:|---:|---:|
| `s == "chave-7"` | 102 | 54 | 99 | 51 |
| `s < "chave-7"` | 112 | 53 | 107 | 51 |
| `s < s` | 201 | 77 | 192 | 72 |

Falta: paralelismo na avaliação (só a seleção e a cópia do `filterE` usam tarefas).

## `min` e `max` no `groupAgg` (provado)

`bool`, `int32`, `int64` e `float64`. As leis estão em `Proof/GroupOp.lean` (`extU_spec`, `extF_spec`).

* Inteiros: o valor com `2^63` somado fica na ordem sem sinal, e o kernel guarda o maior. O mínimo
  guarda os bits invertidos, então o par zero serve de vazio nos dois casos.
* `float64`: a ordem é a do polars (`Proof/FloatOrder.lean`), com `NaN` pior que qualquer valor tanto
  no `min` quanto no `max`; entre `-0.0` e `0.0` fica o primeiro. É uma ordem fraca, então escolher o
  melhor é associativo (`pickF_assoc`). O par guarda os bits invertidos: o zero inicial é um `NaN`,
  que perde de todos, e a 2ª palavra conta os não nulos como nas outras operações.

Mesma medição provisória da seção anterior, em ms:

| agregação | grupos | antes | 1 thread | 16 threads |
|---|---:|---:|---:|---:|
| `max` de `int64` | 265 | 88 | 6,4 | 0,9 |
| `max` de `float64` (com nulos) | 265 | 113 | 8,0 | 1,0 |
| `max` de `int64` | 125 mil | 263 | 41 | 30 |
| `max` de `float64` (com nulos) | 125 mil | 242 | 49 | 33 |

### Texto, `float32` e `timestamp` (provado)

* `timestamp` é o `int64` dos microssegundos: usa a mesma tabela do kernel (`KernIn.extT`).
* Texto não cabe na palavra do kernel, e em `float32` os iguais `0.0` e `-0.0` têm bits diferentes (vale o
  primeiro). `Api/GroupBest.lean` guarda a **linha** do melhor valor de cada grupo, com `Parts.foldP`, e lê o
  valor no fim (`bestVal_foldl`). O texto é comparado pelos bytes.
* No frame todo, um laço em série faz o mesmo (`Column.bestRow`).
* Cada ramo precisa do seu laço: `withBest` chama uma definição `@[specialize]`. Com uma função local, o
  compilador juntava os ramos num laço com closures (477 ms em vez de 29). `DType.ordLt` em `float32` cria
  uma caixa por valor: 76 ms em vez de 19.

3 milhões de linhas do táxi, `min` e `max` da mesma coluna, em ms, provisório:

| coluna | 257 grupos: antes | 1 thread | 16 threads | frame todo: antes | 1 thread | 16 threads |
|---|---:|---:|---:|---:|---:|---:|
| `timestamp` | 535 | 22 | 3,8 | 260 | 3,5 | 0,4 |
| texto | 627 | 144 | 29 | 445 | 39 | 39 |
| `float32` | 430 | 145 | 27 | 255 | 19 | 19 |

## `sort` da API: radix provado

`DataFrame.sort` (`Api/Verbs.lean`, `Api/SortPerm.lean`) ordena da última chave para a primeira com o radix
de `Compute/Sort.lean`. A permutação não é conferida: `sortPerm_spec` prova que ela é a do `mergeSort`. Cada
passada é estável (`Proof/Stable.lean`), e isso vale para o radix em série, em paralelo e para o de texto
(`Proof/RadixSeq.lean`, `RadixPar.lean`, `RadixText.lean`). Até dezembro de 2026 uma passada linear conferia a
ordem; os tempos de "conferência" abaixo são dessa época. O enunciado de `toRows_sort` não mudou.

Só em textos há uma pergunta antes de ordenar: os bytes são UTF-8 válido, e cada linha é um trecho deles
(`TextBuf.sortable`)? Se não, a ordem dos bytes não é a dos valores, e o radix ordena por uma cópia decodificada do texto
(`SortCol.decoded`).

1 milhão de linhas, em ms, provisório. "Antes" é o merge sort, que só usa uma tarefa:

| chaves | antes | 1 tarefa | 16 tarefas | polars, 1 thread | polars, 16 |
|---|---|---|---|---|---|
| `float64` com nulos e NaN | 1134 | 31 | 15 | 25 | 7 |
| `int64` | 1181 | 38 | 23 | 26 | 6 |
| `int64` (265 valores), `float64` desc | 3490 | 88 | 36 | 128 | 18 |
| `utf8` (250 mil textos, com nulos) | 2596 | 257 | 85 | 161 | 19 |

Só a conferência e a cópia das colunas são paralelas; o radix é em série.

**Texto** (`Compute/SortText.lean`). A ordem de `String` é a dos bytes UTF-8, então cada 8 bytes viram uma
chave de 64 bits. As linhas são postas em ordem de comprimento e o radix vai do último pedaço para o
primeiro, só com as linhas que chegam a ele. Em 1 milhão de linhas, com 265 ou 250 mil textos, em ms:

| parte | tempo |
|---|---:|
| permutação, em série | 29 a 34 |
| conferência, 1 tarefa | 117 a 192 |
| conferência, 16 tarefas | 16 a 23 |
| cópia do frame (uma coluna de texto e uma `int64`), uma `String` por linha | 295 a 315 |

A cópia agora é em bytes e em blocos (`Api/TakeFrame.lean`, sobre o `StrBuf.take` do `join`). O `sort` lê os
índices direto da permutação: passar por um `Array (Fin n)` custava 15 ms por milhão de linhas.

**Em paralelo** (`Compute/SortPar.lean`). Com mais de uma tarefa e 65536 linhas, uma amostra das chaves dá 31
cortes; cada tarefa separa um trecho nas 32 faixas, e cada faixa é ordenada pelo radix em série. Se a faixa de
valores cabe numa passada (2048 valores), uma passada só é mais barata e o radix continua em série. A prova
(`Proof/RadixPar.lean`) vale para quaisquer cortes e qualquer número de tarefas.

3 milhões de linhas do táxi, dez colunas, em ms, provisório:

| parte | antes, 16 tarefas | agora, 16 tarefas |
|---|---:|---:|
| permutação por `float64` | 45 | 20 |
| conferência por texto | 44 | 5 |
| cópia do frame, por `float64` | 121 | 84 |

O que sobra é a cópia, que lê dez colunas em ordem aleatória: 84 ms contra 52 do polars. Nove colunas
diferentes levam 118 ms em série; a mesma coluna nove vezes, 45. O limite ali é a memória, não o laço.

## `group_by` com várias chaves e com texto

O kernel `groupAgg` agrupa por uma coluna de largura fixa. Para o resto, `Cols.gidCol`
(`Api/GroupCode.lean`) dá a cada linha o número do seu grupo, e o kernel agrupa por esse número.

* Os números saem de uma palavra de 64 bits por linha e de `GroupFind.build`. Está provado que a tabela acha toda chave e que números iguais têm
  palavras iguais (`GroupFind.build_spec`, em `Proof/FindTab.lean` e `Proof/FindJoin.lean`), com qualquer número de tarefas.
* Se as chaves cabem em 64 bits (`KeyView.exact?`), a palavra decide a igualdade das linhas e **nada é conferido**. É o caso de uma coluna de números
  sem nulos, e de várias, com ou sem nulos, quando as faixas multiplicadas não chegam a 2⁶⁴. Que a faixa cobre todas as linhas está em `KeyTab.range_spec`.
* Senão a palavra é um hash, e duas chaves diferentes podem ter o mesmo. Cada linha é comparada uma vez com a primeira do seu grupo
  (`KeyView.check`): não é uma conferência do algoritmo, é parte dele. A primeira linha de cada grupo não é comparada consigo mesma.
* Textos são comparados pelos bytes, sem alocar. As representantes precisam ser UTF-8 válido, porque
  bytes inválidos diferentes podem dar o mesmo texto (U+FFFD). Quando a coluna já traz esse fato, nenhuma é decodificada.
* Se duas chaves têm o mesmo hash, tenta-se outra semente e, por fim, o caminho de antes (`aggHash`).
* Com menos de 512 linhas não compensa, e com menos de 262.144 a numeração usa uma tarefa só.

1 milhão de linhas, soma de `float64` com nulos, em ms, provisório. "Antes" é em série:

| chaves | grupos | antes | 1 tarefa | 16 tarefas | polars, 1 thread | polars, 16 |
|---|---|---|---|---|---|---|
| `int64`, `int64` | 1.855 | 120 | 16 | 7 | 11 | 3,5 |
| `int64`, `utf8` | 1.060 | 146 | 33 | 14 | 18 | 7 |
| `utf8` | 266 | 121 | 30 | 13 | 9 | 4 |
| `utf8` | 125 mil | 340 a 420 | 159 | 160 | 21 | 11 |
| `int64`, `int64` | 499 mil | 770 | 189 | 230 | 37 | 25 |

Com muitos grupos não escala: 16 tarefas empatam com uma ou perdem dela.

**Textos curtos (provado).** Um texto de até 7 bytes cabe num `UInt64` com o tamanho (`Compute/TextCode.lean`).
Se todos os textos válidos cabem, a chave é essa coluna de inteiros: não há hash, numeração nem comparação
de bytes, e textos de um caractere caem na tabela direta do kernel. A prova (`codeNat_inj` e `code_load`) pede UTF-8 válido,
porque dois textos inválidos diferentes podem decodificar para o mesmo. As 64 primeiras linhas são vistas antes,
para uma coluna de textos longos não pagar a passada. O hash das outras chaves agora é calculado em blocos
paralelos (`Buf.ofFnT`).

| chave, 3 milhões de linhas (ms, provisório) | 1 thread, antes | agora | 16 threads, antes | agora |
|---|---:|---:|---:|---:|
| `store_and_fwd_flag` do táxi (1 byte) | 57 | 34 | 24 | 8,4 |
| 265 textos, um de 300 bytes | 116 | 117 | 36 | 24 |
| inteiro e texto | 98 | 99 | 38 | 29 |

## Muitos grupos no `groupAgg` (provado)

Com muitos grupos, o que não escalava era fundir em série as tabelas dos blocos. Agora, quando elas
somam pelo menos 65536 grupos e há mais de uma tarefa, `mergeParts` divide as chaves: a tarefa `t`
percorre todos os blocos, em ordem, e funde só as chaves da parte `t`. Os blocos e a ordem deles não
mudam, então as somas de `float64` saem com os mesmos bits.

No fim as partes são reunidas na ordem da 1ª linha de cada grupo. Essa ordem é calculada por um
código sem prova (`order`), e `gather` confere que as primeiras linhas crescem. Basta
(`mergeParts_spec`, em `Proof/PartMerge.lean`): são tantos grupos quantos os da especificação, todos
dela, em ordem estrita. Se a conferência falhasse, valeria a fusão em série. `build_spec` não mudou
de enunciado.

Medição **provisória** (13/dez/2026, outras compilações na mesma máquina; melhor de 7; `execucao
--bench-agg`). 1 milhão de linhas, chave `int64`, `sum` de `float64` com nulos, em ms:

| grupos | 1 thread, antes | 1 thread | 16 threads, antes | 16 threads |
|---:|---:|---:|---:|---:|
| 265 | 8,3 | 8,4 | 1,1 | 1,2 |
| 20 mil | 20 | 20 | 8,3 | 7,7 |
| 125 mil | 46 | 46 | 32 | 22 |
| 499 mil | 107 | 101 | 92 | 67 |

Com 125 mil grupos e 16 threads, o kernel leva cerca de 13 ms no protótipo. O resto é montar as
colunas de saída, ainda em série. Só pôr essa montagem em tarefas piora (499 mil grupos: de 68 para
117 ms): o leitor de cada agregação é uma closure, e as tarefas disputam a contagem de referências
dela. Para ganhar ali, o laço precisa ser especializado por agregação e ler o acumulador direto.

Dividir as linhas (cada tarefa relê tudo e agrupa só a sua parte) foi testado e rejeitado: com 265
grupos passa de 9 para 21 ms.
## `agg` no frame todo (provado)

`DataFrame.agg` montava a lista de linhas. Agora cada coluna é reduzida direto no buffer
(`Compute/WholeAgg.lean`, `Api/AggWhole.lean`), e `toRows_agg'` continua com o mesmo enunciado.

* `GAgg.whole` é o `groupAgg` com um grupo só e sem tabela: uma palavra por bloco de 65536 linhas,
  fundidas em ordem. `whole_eq` liga a `Op.blocks`, a mesma especificação do `group_by`, então a soma
  de `float64` é igual bit a bit para qualquer número de tarefas.
* Cada operação tem seu laço, com o acumulador fora de caixa. Na soma ele é um `Float`: guardar os
  bits, como o `groupAgg` faz, custaria uma chamada de função por linha (`toBits`).
* O último bloco termina em `n`, não em `(b + 1) * 65536`: com limite acima de `n`, `foldR` cai na
  versão lenta, com contador `Nat`.
* Os não nulos vêm do bitmap, um byte por vez (`Bitmap.ones_eq`).
* `mean` de inteiros e `std` somam em sequência pela definição: um laço só, sem paralelismo.
  `f64OfI64` converte sem passar por `Int` quando `|x| < 2^53` (`f64OfI64_eq`).
* `first` e `last` leem uma linha; `nUnique` conta as 1ªs ocorrências achadas por `firstRows` (`PerGroup.whole`).

3 milhões de linhas, em ms (provisório). Antes: cerca de 700 em qualquer caso, só pela definição.

| agregação | 1 thread | 16 threads | com nulos, 1 | com nulos, 16 |
|---|---:|---:|---:|---:|
| `sum` e `mean` de `float64` | 2,7 | 0,4 | 4,6 | 1,0 |
| `sum` de `int64` | 0,8 | 0,2 | 3,3 | 0,8 |
| `max` de `int64` | 1,6 | 0,2 | 3,5 | 0,8 |
| `max` de `float64` | 6,1 | 0,7 | 7,3 | 1,4 |
| `count` | 0 | 0 | 0,2 | 0,2 |
| `mean` de `int64` | 30 | 30 | 34 | 51 |
| `std` de `float64` | 6,3 | 6,3 | 16 | 16 |

## `first`, `last`, `n_unique`, `mean` de inteiros e `std` por grupo

Não cabem no par de palavras do `groupAgg`. `AggExpr.group` diz qual é a agregação e
`PerGroup.run` (`Api/AggGroup.lean`) a calcula, com prova de que é a definição nas linhas do grupo.

* `first`: a primeira linha do grupo já está na tabela. `last`: `groupAgg` com `maxU` do número da linha.
* `n_unique`: `firstRows` de (chave, valor) e uma contagem por grupo das linhas achadas.
* `mean` de inteiros e `std`: a soma da definição é em sequência, então não se divide por blocos de
  linhas. `Parts` numera os grupos e `Parts.foldP` divide o trabalho por grupo (`2^k` tarefas; cada uma
  lê todas as linhas e trata só os grupos dela). Com poucas tarefas ou muitos grupos o ganho é pequeno.
* `last` e a numeração dos grupos são `Thunk`: calculadas uma vez por `agg`, e só se alguém pedir.
* O resultado de `momentsCol` é uma coluna. Como função de `Fin p.ng`, o compilador juntava o argumento
  às somas e refazia tudo a cada grupo (medido: 4800 ms em vez de 18).

1 milhão de linhas, em ms (provisório). Antes: listas por grupo, em série.

| agregação | 265 grupos: antes | 1 thread | 16 threads | 125 mil grupos: antes | 1 thread | 16 threads |
|---|---:|---:|---:|---:|---:|---:|
| `first` | 87 | 3,8 | 0,7 | 197 | 41 | 20 |
| `last` | 80 | 9,2 | 1,3 | 198 | 76 | 31 |
| `nUnique` de `int64` | 1153 | 29 | 10 | 201 | 101 | 44 |
| `nUnique` de `utf8` | 145 | 108 | 52 | 244 | 181 | 86 |
| `mean` de `int64` | 137 | 24 | 17 | 244 | 82 | 81 |
| `std` de `float64` | 123 | 18 | 9,0 | 251 | 79 | 76 |

## `median` e `quantile`

A definição (`Quant.quantL`) ordena os valores e lê uma ou duas posições. O kernel não ordena:

1. cada tarefa copia as chaves dos seus grupos para fatias seguidas e acha o valor com `quickselect`
   (pivô de 3 ou 9 amostras, partição sem desvios). Nada disso tem prova;
2. uma passada conta, por grupo, os valores menores que o candidato e os iguais a ele, numa palavra só;
3. `menores ≤ k < menores + iguais` obriga o candidato a ser o `k`-ésimo (`sorted_of_counts`).

A chave (`Quant.key`) é uma ordem total em que chave igual quer dizer bits iguais; por isso o resultado não
depende de como se ordena. Se a conferência falhasse, o `agg` iria pelo caminho das listas.

1 milhão de linhas, em ms (provisório):

| agregação | listas | 1 thread | 16 threads |
|---|---:|---:|---:|
| `median` de `float64`, frame todo | 372 | 9,4 | 9,6 |
| `median` de `float64`, 265 grupos | 195 | 20 | 10 |
| `median` de `float64`, 125 mil grupos | 254 | 99 | 91 |
| `quantile` de `int64`, frame todo | 462 | 16 | 16 |
| `quantile` de `int64`, 265 grupos | 256 | 27 | 19 |
| `quantile` de `int64`, 125 mil grupos | 308 | 104 | 96 |

## Acrescentado em 14/dez/2026

Tempos e limites de cada item estão na descrição do PR. Os enunciados `toRows_*` não mudaram.

* **Blocos das expressões** (#96). A aritmética lê o trecho direto da coluna (`Opd`, forma `win`), e quem junta solta cada bloco depois de copiá-lo (`Compute/Lanes.lean`). As comparações ainda copiam o trecho. `Bitmap.ofFnB` (`Compute/BitLoop.lean`) testa o limite uma vez por byte. Provas: `lanes_get`, `catT?_eq`, `Bitmap.ofFnB_eq`.
* **Faixas do radix sem desvio** (#101). `bucketOf` (`Compute/SortPar.lean`) acha a faixa com quatro comparações. Quando entrou, a permutação era conferida; hoje `Proof/RadixPar.lean` prova a divisão em faixas.
* **`min` e `max` do frame todo em paralelo** (#104). `Column.bestRow` junta a melhor linha de cada bloco (`bestMerge_foldl`). `float32` é comparado por uma chave inteira, na mesma ordem (`okey_lt`, `okey_gt`, `Proof/Float32Key.lean`).
* **`join` com no máximo um par** (#109). A busca grava um `u32` por linha (`Chain.look?_spec`, `Compute/ChainOne.lean`) e desiste se alguma linha tiver dois pares. Só é tentada quando a direita tem até um quarto das linhas da esquerda e uma amostra de 1024 linhas não a descarta. Quando desiste, a tabela de hash é montada duas vezes.
* **`join`, `semiJoin` e `antiJoin` por posição** (`Compute/KeyTab.lean`). Se os códigos da direita cabem numa faixa pequena, a posição da chave é `código - menor`: um bit por valor no semi e no anti (`temBit_eq`), um `u32` por valor no `join` (`linhaEm_spec`). `faixa?` confere que toda chave está na faixa, e a subtração de 64 bits dá a volta sem erro, então negativos e extremos não são casos à parte. A tabela do `join` é tentada também com a direita grande; `repete` olha 16 mil linhas para desistir cedo se há chaves repetidas.
* **Linhas sem par saem antes da cadeia** (`Compute/ChainFilter.lean`). Com chaves espalhadas, um mapa de bits dos hashes da direita descarta quase todas as linhas sem par, se uma amostra de 1024 mostra que são mais de três quartos (`matchesOf_pode`). O custo da cadeia estava no desvio que o processador erra em baldes meio cheios (39 dos 48 ms numa busca de 6 milhões de linhas em 200), e não no hash nem na memória.
* **Um laço especializado não pode usar a mesma função duas vezes.** `valid` de `Chain.pairsGo` recebe o hash já calculado. Na primeira versão ele o calculava de novo, e o compilador criava um objeto por linha: com 16 threads, a contagem de referências desse objeto deixou a consulta 9 do TPC-H 70% mais lenta. A medição do laço isolado não mostrou isso, só a da API.
* **Chaves de texto longas no `group_by`** (#110). A conferência compara 8 bytes por vez (`StrBuf.eqBytes`). Está provado que "iguais" quer dizer iguais (`eqBytes_spec`); que textos iguais nunca são recusados só foi testado, e nesse caso o resultado viria do caminho lento.
* **`isIn`, `abs` e `clip` por coluna** (#113). `isIn` compara com a lista se ela é curta e usa uma tabela de hash se é longa (`Compute/IsIn.lean`). Com floats, sempre a lista.
* **`toLowercase` e `toUppercase` nos bytes** (#106, #108). O laço de `Compute/TextCase.lean` recebe a troca de caracteres como parâmetro (`load_case?`).

## Dívidas de prova

1. `minI64/maxI64/minF64/maxF64`, `meanF64/meanI64`: só a independência de `T` está provada
   (`parCombine_eq`); falta ligar a uma especificação por listas (min/max de `Int64` precisam
   de lemas de associatividade de `min` que o core não tem).

Elas têm teste diferencial em `Tests/MemCheck.lean` (40 sementes × T ∈ {1, 3},
tamanhos 1–300, com nulos/repetidos/negativos; e casos de 200 003 linhas com T ∈ {1, 4}
exercitando os caminhos paralelos), além dos checksums contra polars/pyarrow no benchmark.

## Próximos passos

* Filter: a máscara e a seleção ainda custam ~3,5 ms/1M em 1 thread; um "compress" por
  coluna direto da máscara (sem array de índices) e `popcount` por byte.
* `count` por `popcount` de bytes (hoje bit a bit) — precisa de lema byte↔bits (decidível
  sobre 256 valores).
* `ofFn` paralelo com lema `read_append` na classe `Word` (concatenação de blocos): daria
  `map`/`zipWith`/gather de uma coluna em paralelo com prova por denotação.

## Riscos de merge

* `Word` ganhou campos (`width_pos`, `uread`, `uwrite`, `uread_eq`, `uwrite_eq`): qualquer
  instância nova de `Word` (ex.: float32 da frente de disco) precisa deles — copiar o
  padrão de `W32` (são ~15 linhas).
* `Column.validAt`/`maskAt` foram para `Tabulean/Column.lean`; `DataFrame.lean` importa
  `Tabulean.Compute.Loop`.
* `match t with` exaustivos (precisam de um ramo por construtor novo de `DType`):
  `DType.sortKey`, `SortCol.step` e `valBits` no benchmark. Para tipos sem chave de 64 bits
  (utf8), `sortKey` deve devolver `none`.
* `filterMask` mudou de definição (agora via `maskAt`), com `filterMask_spec` provando o
  significado antigo. `toRows_filter` intacto.
