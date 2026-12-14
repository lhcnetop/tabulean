# Concorrência: o que está provado

A biblioteca divide o trabalho com `Task`, do Lean. Três perguntas, com a resposta curta:

| Pergunta | Resposta | Onde |
|---|---|---|
| Pode haver condição de corrida? | Não, em nenhum escalonador. Provado num modelo com memória compartilhada; o runtime do Lean é confiado. | `Conc.Graph.not_race` |
| O resultado é o mesmo de uma thread? | Sim, em nenhuma ordem de execução ele muda. Duas funções antigas, fora da API, não têm o teorema. | `Conc.Graph.spec`, `Conc.parCombine_yields` e as outras formas |
| Usar várias threads é mesmo mais rápido? | Sim, com processadores livres e blocos grandes o bastante. A condição e o ganho mínimo estão provados num modelo de custo; a memória fica fora dele. | `Conc.faster`, `Conc.gain`, `Conc.speedup` |

## Por que um modelo

Nas provas do Lean, `Task.spawn f` é o valor `f ()`. Por isso os teoremas `toRows_*` já valem para qualquer número de tarefas, mas
eles não falam de ordem de execução, de memória nem de tempo. `Proof/ConcMachine.lean` define esses três:

- uma tarefa é uma sequência de passos: ler uma posição, escrever numa posição, esperar outra tarefa;
- o escalonador é uma lista qualquer, que diz quem anda a cada passo;
- há corrida quando duas tarefas têm, ao mesmo tempo, o próximo passo na mesma posição, e um deles é escrita.

Neste modelo a corrida existe. `Conc.Demo.lost_update` mostra duas tarefas que somam 1 à mesma posição e terminam com 2 ou com 1,
conforme a ordem.

## 1. Sem condição de corrida

As tarefas da biblioteca têm uma forma só: leem a entrada, que ninguém altera; escrevem só no próprio resultado; e leem o resultado
de outra tarefa só depois de esperar por ela. `Conc.Graph` descreve programas com essa forma, e `Conc.Graph.not_race` prova que
nenhum estado alcançável tem corrida, para qualquer grafo, entrada e escalonador.

## 2. O mesmo resultado em qualquer ordem

`Conc.Graph.spec` prova que, se as esperas não formam ciclo, existe um único estado final. Toda execução, parada em qualquer ponto,
pode ser completada e chega a ele. Ninguém trava, e ninguém roda para sempre.

`Proof/ConcShapes.lean` descreve as formas paralelas da biblioteca como grafos e prova que o estado final é o valor da função:

| Forma | Teorema | Onde aparece |
|---|---|---|
| Blocos em `T` tarefas, combinados em ordem | `parCombine_yields` | agregações, filtro, `join`, `group_by`, top-k |
| `T` filas, em que um bloco espera o anterior da fila | `lanes_yields` | expressões e colunas novas |
| Uma tarefa por coluna | `eachCol_yields`, `gatherT_yields` | escolha de linhas, `concat` |
| `n` tarefas e junção em ordem | `forkJoin_yields` | partições, `unique`, gravação de Parquet |
| Duas levas, a segunda com o resultado da primeira | `twoPhase_yields` | `sort`, numeração de grupos |
| Dicionário, página, fragmento e coluna | `pages_yields` | leitura de Parquet |

Cada função que cria tarefas está em `scripts/Tarefas.lean`, com a sua forma e o teorema que liga o resultado ao de uma thread. São 24:

- 17 têm um teorema que diz o resultado sem falar no número de tarefas;
- 5 só dão um palpite (a ordenação, a conferência dela, a numeração de grupos, o quantil e a divisão das janelas em pedaços). Quem chama confere o palpite, e o teorema é o da operação;
- 2 não têm teorema: `Join.pairs` e `GroupIdx.accumulate`, do motor antigo, usado só pelos testes. Para um número fixo de tarefas o
  resultado é sempre o mesmo. Mas a soma de `Float` de `GroupIdx.sumF64` junta somas parciais, e o último dígito muda com o número de tarefas.

`scripts/check.sh` roda esse inventário e falha se aparecer um uso fora da lista, ou outra forma de concorrência (`IO.asTask`,
`IO.Promise`, `IO.mkRef`).

## 3. Quando compensa

`Proof/ConcCost.lean` dá um custo a cada tarefa do grafo. Com `W` o trabalho total, `S` o maior caminho de esperas e `p`
processadores, o tempo `t` satisfaz:

- `W ≤ p·t` e `S ≤ t`, para qualquer escalonador (`work_le`, `chain_le`);
- `p·t ≤ W + (p − 1)·S`, e portanto `t ≤ W/p + S`, para um escalonador guloso, que não deixa processador parado com tarefa pronta
  (`greedy_le`, `greedy_le_div`).

`Proof/ConcGain.lean` aplica isso a `parCombine` com `T` tarefas. Os custos são: `s` para criar uma tarefa, `e` para ela começar, `w`
para esperar por ela, o de cada bloco e o de cada combinação. Se há um processador para cada tarefa e um para a thread principal:

> tempo ≤ `T·s + e + M + T·w + J`

`M` são os blocos da tarefa mais carregada, e `J`, as combinações, feitas em série. Com uma thread, o tempo é `B + J`, e `B` são todos
os blocos. Daí saem:

- **é estritamente mais rápido** se `T·s + e + M + T·w < B` (`faster`). Com blocos de custo `k`, se `T·(s + w) + e + (nb/T + 1)·k < nb·k` (`faster_const`);
- **o ganho mínimo** é `B − (T·s + e + M + T·w)` unidades de tempo (`gain`), ou `n` vezes, se `n` vezes o limite acima couber em `B + J` (`speedup`);
- **os limites**: o tempo nunca é menor que `T·s + T·w + J` (`serial_le`), e `p` processadores não dão mais que `p` vezes (`speedup_le`).

### O modelo contra o relógio

> **Números provisórios.** Outros programas compilavam na mesma máquina. Ryzen 7 9700X, com 8 núcleos e 16 threads; melhor de 100 execuções,
> 14/12/2026. Para repetir: `lake exe conc-bench 100`.

Ganho de `parCombine` sobre uma thread, medido e previsto pelo modelo, com o custo das tarefas medido em tarefas vazias:

| Trabalho | 1 thread | 2 tarefas | 4 tarefas | 8 tarefas | 16 tarefas |
|---|---:|---:|---:|---:|---:|
| Só CPU, 18,9 ms | 1× | 1,98× (1,99×) | 3,86× (3,99×) | 7,42× (7,98×) | 8,71× (15,88×) |
| Só CPU, 184 µs | 1× | 1,69× (1,98×) | 3,02× (3,88×) | 4,35× (6,86×) | 4,41× (9,20×) |
| Só CPU, 15,5 µs | 1× | 0,76× (1,83×) | 0,90× (2,93×) | 0,99× (2,70×) | 0,93× (1,63×) |
| Soma de 50 milhões de `int64`, 48 ms | 1× | 1,86× (1,99×) | 2,90× (3,99×) | 3,73× (7,94×) | 4,63× (15,85×) |
| Soma de 1 milhão de `int64`, 1 ms | 1× | 1,18× (1,99×) | 1,11× (3,97×) | 1,40× (7,76×) | 1,80× (14,06×) |

O modelo acerta com trabalho só de CPU, longo, e até 8 tarefas, o número de núcleos. Ele erra em quatro casos, sempre para mais:

- **16 tarefas em 8 núcleos.** Duas threads no mesmo núcleo dividem as unidades de cálculo. O modelo supõe processadores iguais.
- **Trabalho de poucos microssegundos.** Acordar uma thread parada custa mais do que o teste de tarefas vazias mostra. Com 15 µs de trabalho, as tarefas não ajudaram.
- **Dados maiores que o cache.** Os núcleos dividem a vazão da memória, que não está no modelo.
- **Soma de 1 milhão.** O ganho é bem menor que o da soma de 50 milhões. A causa não foi investigada; uma hipótese é os dados estarem no cache de outro núcleo.

A hipótese "processadores livres" também falha quando outros programas usam a máquina. Nesse caso vale `time_le_div`, com os `p` que sobram.

## O que é confiado, e não provado

- **A ponte entre o código e o grafo.** Para as provas, um programa que cria tarefas e outro que não cria são o mesmo valor. Que o grafo tem
  a mesma divisão de trabalho e as mesmas esperas do código é uma leitura, forma por forma. O inventário impede que um uso novo passe sem essa leitura.
- **O runtime do Lean.** Que `Task.get`, `map` e `bind` esperam de fato a tarefa, que a fila de tarefas não perde nenhuma, e que a memória
  de um objeto só é alterada no lugar quando ninguém mais o usa. Os contadores de referência são compartilhados entre threads, com operações
  atômicas; eles não aparecem no modelo.
- **O compilador do Lean, o de C e o processador.** O modelo executa um passo por vez. A linguagem C promete esse comportamento aos programas sem corrida.
- **Valores calculados sob demanda.** `agg` guarda alguns num `Thunk`, que o runtime preenche no primeiro uso. O modelo não trata `Thunk`.
- **Objetos por inteiro.** Uma posição do modelo é o resultado inteiro de uma tarefa, com tudo o que ele aponta.
- **Os custos.** Constantes, inteiros e iguais em todos os processadores, sem cache nem vazão de memória.
