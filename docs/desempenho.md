# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

> **Números provisórios.** A máquina compilava outros projetos durante a medição, então os tempos variam entre execuções. Valem pela ordem de grandeza.

**14/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 15 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

Medidas de novo em 14/12/2026: `sort` por uma coluna de texto (3 colunas).

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 67 | 39 | 1.7× | 26 | 15 | 1.8× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 309 | 241 | 1.3× | 65 | 92 | 0.7× |
| `filter` com duas condições | 34 | 9.6 | 3.6× | 14 | 8.1 | 1.7× |
| `with_columns` com uma expressão aritmética | 21 | 1.8 | 11.4× | 6.2 | 1.9 | 3.3× |
| `sum` e `mean` no frame todo | 5.8 | 0.8 | 7.0× | 1.2 | 0.6 | 2.2× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 27 | 25 | 1.1× | 4.5 | 11 | 0.4× |
| `group_by` de uma chave `int64`: `min`, `max` | 32 | 15 | 2.2× | 5.4 | 8.5 | 0.6× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 99 | 41 | 2.4× | 37 | 18 | 2.1× |
| `group_by` de uma chave de texto: `len`, `sum` | 41 | 8.5 | 4.8× | 8.2 | 2.3 | 3.6× |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 250 | 26 | 9.7× | 32 | 11 | 2.9× |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 256 | 18 | 14.0× | 34 | 9.2 | 3.7× |
| `group_by` de uma chave `int64`: `min`, `max` de texto | 199 | 123 | 1.6× | 31 | 16 | 1.9× |
| `min` e `max` de texto no frame todo | 86 | 27 | 3.2× | 64 | 3.3 | 19.2× |
| `join` à esquerda com 265 zonas | 89 | 21 | 4.3× | 49 | 7.4 | 6.7× |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 107 | 28 | 3.8× | 59 | 8.1 | 7.3× |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 111 | 34 | 3.2× | 51 | 16 | 3.1× |
| `join` cruzado com uma tabela de 3 linhas | 255 | 78 | 3.3× | 121 | 57 | 2.1× |
| `unique` de duas colunas `int64` | 232 | 36 | 6.3× | 29 | 17 | 1.8× |
| `value_counts` de uma coluna `int64` | 5.9 | 10 | 0.6× | 0.9 | 7.0 | 0.1× |
| `sort` decrescente por uma coluna `float64` | 448 | 157 | 2.9× | 139 | 73 | 1.9× |
| `sort` por uma coluna de texto (3 colunas) | 574 | 497 | 1.2× | 279 | 88 | 3.2× |
| `filter` por igualdade de texto (3 colunas) | 64 | 3.9 | 16.3× | 12 | 2.1 | 5.8× |
| `concat` do frame com ele mesmo | 58 | 26 | 2.3× | 23 | 22 | 1.0× |
| `str.len_chars` | 19 | 6.5 | 3.0× | 5.2 | 6.9 | 0.8× |
| `str.contains` (literal) em texto ASCII | 71 | 50 | 1.4× | 11 | 46 | 0.2× |
| `str.to_lowercase` em texto com acentos | 2186 | 130 | 16.9× | 219 | 129 | 1.7× |
| `dt.hour` | 15 | 40 | 0.4× | 4.4 | 42 | 0.1× |
| `dt.truncate` de uma hora | 34 | 4.8 | 7.1× | 5.4 | 5.0 | 1.1× |
| `cum_sum().over(...)` por zona | 35 | 43 | 0.8× | 21 | 26 | 0.8× |
| `shift(1).over(...)` por zona | 134 | 39 | 3.5× | 118 | 30 | 4.0× |
| `n_unique().over(...)` de uma coluna `int64`, por zona | 260 | 40 | 6.6× | 51 | 13 | 4.0× |
| `median().over(...)` de uma coluna `float64`, por zona | 337 | 31 | 10.9× | 46 | 11 | 4.3× |
| `rank` (`min`) de uma coluna `float64` | 630 | 74 | 8.6× | 197 | 42 | 4.6× |
| `rank` (`min`) com `over(...)` por zona | 973 | 79 | 12.3× | 254 | 38 | 6.6× |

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
