# Onde estamos em relação aos projetos próximos

13/dez/2026. Li o código e os READMEs dos repositórios abaixo, mas não compilei nem medi nenhum deles. As contagens são de `grep` (teoremas = declarações `theorem`/`lemma`).

| Projeto | O que entrega | Teoremas | Onde está à nossa frente | Onde estamos à frente |
|---|---|---|---|---|
| [lean-columnar](https://github.com/tripp-smith/lean-columnar) | Parquet (leitura e escrita), leitura de Avro, ORC e Arrow IPC | 2 | `DELTA_*`, `BYTE_STREAM_SPLIT`, CRC de página, criptografia, mmap, CI | Dataframe e API; codecs em Lean (lá são C opcional); provas |
| [lean-arrow](https://github.com/co-dh/lean-arrow) | Tabelas Arrow por cima de C++ | 0 | Usa a biblioteca Arrow | 100% Lean; tipos no schema; provas |
| [arrow-lean](https://github.com/proofinity-it/arrow-lean) | Arrow em C para Lean; escreve Parquet, não lê | 0 | IPC e troca sem cópia com outras linguagens | Leitura de Parquet; kernels; provas |
| [lean-zip](https://github.com/kim-em/lean-zip), [lean-zstd](https://github.com/kim-em/lean-zstd) | DEFLATE e ZSTD com prova | 1.939 e 462 | Codecs **provados**; os nossos são só testados | Não competem: são codecs, não dataframes |
| [sqlemma](https://github.com/lgingerich/sqlemma) | Leis de álgebra relacional SQL e normalizador provado | 1.155 | Muito mais regras de otimizador, com nulos, joins e subconsultas | Execução rápida sobre colunas e arquivos |

## O que é só nosso

Nenhum dos outros liga um **kernel rápido e paralelo** a uma especificação por teorema. Desde hoje, `build_spec` (`Tabulean/Proof/MergeAgg.lean`) faz isso para o `groupAgg`: tabela hash, endereçamento direto, crescimento da tabela e fusão paralela dão os mesmos grupos, na mesma ordem, com as mesmas somas bit a bit, para qualquer número de tarefas.

Duas coisas **não** são exclusividade nossa e não devem ser anunciadas como tal: "Parquet em Lean" (lean-columnar) e "otimizador provado" (sqlemma).

## O que falta para ficar à frente

Em ordem de prioridade. "Novo" = não estava no plano.

1. **API usando o kernel provado.** **Feito em 13/dez/2026** para uma chave de largura fixa com `len`, `count`, `null_count` e `sum`/`mean` de `float64`; os outros casos usam grupos por hash, também provados. Falta levar ao kernel `sum` de inteiros, `min`/`max`, várias chaves e `utf8`.
2. **Teorema de ida e volta do Parquet** (novo): `read (write df) = .ok df`, começando por PLAIN sem compressão. O plano só prevê testes de ida e volta. lean-columnar tem apenas um exemplo com um `int32`. É o resultado mais fácil de explicar a quem não conhece Lean. **Em andamento:** a ida e volta dos metadados Thrift está provada (`Tabulean/Proof/ParquetHeaders.lean`); faltam o formato do arquivo e os dados das colunas.
3. **CI público.** **Feito em 13/dez/2026**: a cada PR, o GitHub Actions compila, roda os testes, confere axiomas e construções proibidas (`scripts/Axiomas.lean`), segue o README num projeto vazio e reconfere as provas em outro processo com `lake check`.
4. **Ser instalável** (novo): dependemos de uma nightly. Faltam versão com tag, Lean estável (precisamos da 4.38; a última estável é a 4.36.0) e presença no Reservoir.
5. **Leitura preguiçosa** (`scanParquet`) com projeção e filtro por estatísticas. Já no plano (M6).
6. **Arrow IPC.** Já no plano (M3); ganha peso porque dois projetos próximos têm.
7. **Cobertura do Parquet:** `DELTA_*`, `BYTE_STREAM_SPLIT`, CRC e os arquivos do `parquet-testing`. Parcialmente no plano (M2 e M9).
8. **Codecs provados** (novo): avaliar reaproveitar a especificação do lean-zip (Apache-2.0) em vez de provar o nosso inflate do zero. Há obstáculos: ele usa outra versão do Lean e traz pequenas primitivas em C, o que conflita com a regra de 100% Lean.
9. **Provas que faltam nos outros kernels:** radix sort e top-k. O join por hash da API está provado desde 13/dez/2026 (`toRows_join`).

Criptografia, Avro e ORC ficam de fora: custam caro e não reforçam o que nos diferencia.
