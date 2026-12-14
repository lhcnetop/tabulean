# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

> **Números provisórios.** A máquina compilava outros projetos durante a medição, então os tempos variam entre execuções. Valem pela ordem de grandeza.

**14/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 69 | 36 | 1.9× | 25 | 15 | 1.7× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 306 | 231 | 1.3× | 63 | 88 | 0.7× |
| `filter` com duas condições | 33 | 8.8 | 3.7× | 20 | 7.9 | 2.5× |
| `with_columns` com uma expressão aritmética | 17 | 1.7 | 10.2× | 15 | 1.8 | 8.3× |
| `sum` e `mean` no frame todo | 5.7 | 0.7 | 8.2× | 0.9 | 0.5 | 1.7× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 28 | 23 | 1.2× | 4.4 | 9.8 | 0.4× |
| `group_by` de uma chave `int64`: `min`, `max` | 32 | 14 | 2.3× | 5.4 | 7.9 | 0.7× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 79 | 39 | 2.0× | 35 | 14 | 2.5× |
| `group_by` de uma chave de texto: `len`, `sum` | 78 | 8.2 | 9.5× | 23 | 1.6 | 14.4× |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 231 | 22 | 10.4× | 27 | 10 | 2.7× |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 200 | 15 | 13.5× | 29 | 8.9 | 3.3× |
| `join` à esquerda com 265 zonas | 73 | 18 | 3.9× | 43 | 6.0 | 7.2× |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 122 | 19 | 6.3× | 59 | 7.2 | 8.2× |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 112 | 32 | 3.5× | 49 | 15 | 3.3× |
| `unique` de duas colunas `int64` | 238 | 26 | 9.1× | 29 | 11 | 2.7× |
| `value_counts` de uma coluna `int64` | 5.5 | 7.7 | 0.7× | 1.0 | 6.2 | 0.2× |
| `sort` decrescente por uma coluna `float64` | 508 | 127 | 4.0× | 163 | 70 | 2.3× |
| `sort` por uma coluna de texto (3 colunas) | 854 | 508 | 1.7× | 319 | 81 | 3.9× |
| `filter` por igualdade de texto (3 colunas) | 59 | 3.7 | 15.7× | 52 | 2.0 | 25.6× |
| `concat` do frame com ele mesmo | 50 | 23 | 2.2× | 22 | 22 | 1.0× |
| `str.len_chars` | 211 | 5.5 | 38.3× | 204 | 5.4 | 37.7× |
| `dt.hour` | 410 | 28 | 14.9× | 414 | 27 | 15.3× |
| `cum_sum().over(...)` por zona | 32 | 30 | 1.1× | 19 | 22 | 0.9× |
| `shift(1).over(...)` por zona | 110 | 28 | 4.0× | 93 | 26 | 3.6× |
| `rank` (`min`) de uma coluna `float64` | 458 | 60 | 7.6× | 171 | 40 | 4.3× |
| `rank` (`min`) com `over(...)` por zona | 603 | 57 | 10.5× | 210 | 36 | 5.9× |

## Como foi medido

- Só a API pública dos dois lados, no modo imediato (sem plano lazy). Cada tempo inclui somar uma coluna do resultado, para forçar o cálculo.
- O Tabulean limita as threads com `LEAN_NUM_THREADS` e o polars com `POLARS_MAX_THREADS`. Cada combinação roda num processo próprio.
- Todos os resultados conferem com os do polars: número de linhas e soma de uma coluna, com tolerância relativa de 1e-9. É uma conferência leve; a igualdade linha a linha está nos testes da API.
- Os arquivos são lidos e gravados na memória: o disco não entra na conta.

Para repetir:

```bash
lake build api-bench
python -I scripts/bench.py run yellow_tripdata_2023-01.parquet --saida docs/desempenho.md
```

Com `--rodadas 3`, mede tudo três vezes e fica com o melhor tempo. Com `--so rank rank_over`, mede só essas linhas e troca só elas na tabela.
