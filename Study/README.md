# Estudo: `float64` sem conversão por valor

Branch de estudo, sobre `perf/float-nos-bits`. **Não é para a `main`**: `bits.h` é C, e `StorageBench.lean` usa um axioma para dispensar limites.

- `CeilBits.lean`: `ceil`, `floor` e `truncate` feitos com inteiros, com o significado provado (`ceilB_spec`, `floorB_spec`) e ligado ao modelo de `Float` do Lean (`fix_unpack`). Pode ir para a `main` se a proposta for aceita.
- `CeilBench.lean` (`lake build ceil-bits`): os mesmos bits que `Float.ceil` e `Float.floor` em 3 milhões de valores, e o tempo.
- `StorageBench.lean` (`lake build storage-bench`): a coluna em `FloatArray` ou em bytes.
- `bits.h` e `com_c.py`: refazem o `api-bench` com as conversões embutidas por C. `--so-lib` imita quem usa a biblioteca como dependência.
