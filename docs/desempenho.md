# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

> **Números provisórios.** A máquina compilava outros projetos durante a medição, então os tempos variam entre execuções. Valem pela ordem de grandeza.

**14/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 86 | 36 | 2.4× | 32 | 14 | 2.2× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 298 | 223 | 1.3× | 64 | 90 | 0.7× |
| `filter` com duas condições | 108 | 8.7 | 12.4× | 96 | 7.8 | 12.3× |
| `with_columns` com uma expressão aritmética | 17 | 1.6 | 10.6× | 14 | 2.1 | 7.0× |
| `sum` e `mean` no frame todo | 5.7 | 0.7 | 8.1× | 0.8 | 0.6 | 1.5× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 29 | 22 | 1.3× | 4.4 | 11 | 0.4× |
| `group_by` de uma chave `int64`: `min`, `max` | 31 | 14 | 2.2× | 4.7 | 8.4 | 0.6× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 74 | 38 | 2.0× | 35 | 14 | 2.6× |
| `group_by` de uma chave de texto: `len`, `sum` | 55 | 7.9 | 6.9× | 24 | 1.7 | 13.7× |
| `join` à esquerda com 265 zonas | 72 | 18 | 4.0× | 48 | 5.9 | 8.1× |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 96 | 19 | 5.1× | 58 | 7.4 | 7.9× |
| `unique` de duas colunas `int64` | 170 | 25 | 6.8× | 25 | 11 | 2.2× |
| `value_counts` de uma coluna `int64` | 5.0 | 6.2 | 0.8× | 0.9 | 6.4 | 0.1× |
| `sort` decrescente por uma coluna `float64` | 1335 | 121 | 11.0× | 810 | 70 | 11.5× |
| `sort` por uma coluna de texto (3 colunas) | 2218 | 444 | 5.0× | 1496 | 84 | 17.7× |
| `filter` por igualdade de texto (3 colunas) | 148 | 3.7 | 40.3× | 136 | 2.3 | 58.9× |
| `concat` do frame com ele mesmo | 51 | 24 | 2.1× | 21 | 23 | 0.9× |
| `str.len_chars` | 216 | 5.5 | 39.3× | 210 | 5.8 | 36.3× |
| `dt.hour` | 419 | 27 | 15.5× | 396 | 28 | 14.1× |
| `cum_sum().over(...)` por zona | 30 | 30 | 1.0× | 19 | 26 | 0.7× |
| `shift(1).over(...)` por zona | 109 | 29 | 3.8× | 92 | 29 | 3.1× |
| `rank` (`min`) de uma coluna `float64` | 5379 | 61 | 87.6× | 4401 | 43 | 103.1× |
| `rank` (`min`) com `over(...)` por zona | 2582 | 56 | 45.7× | 2537 | 37 | 68.8× |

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
