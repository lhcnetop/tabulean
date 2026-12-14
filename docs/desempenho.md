# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

> **Números provisórios.** A máquina compilava outros projetos durante a medição, então os tempos variam entre execuções. Valem pela ordem de grandeza.

**13/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 5 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 95 | 37 | 2.6× | 35 | 16 | 2.2× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 327 | 231 | 1.4× | 68 | 93 | 0.7× |
| `filter` com duas condições | 285 | 9.2 | 31.1× | 254 | 8.4 | 30.1× |
| `with_columns` com uma expressão aritmética | 570 | 1.8 | 310.3× | 384 | 2.2 | 175.4× |
| `sum` e `mean` no frame todo | 2421 | 0.8 | 3119.9× | 2238 | 0.9 | 2602.6× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 41 | 23 | 1.7× | 6.5 | 11 | 0.6× |
| `group_by` de uma chave `int64`: `min`, `max` | 852 | 17 | 51.2× | 938 | 8.2 | 114.7× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 935 | 37 | 25.6× | 995 | 15 | 68.2× |
| `group_by` de uma chave de texto: `len`, `sum` | 483 | 8.4 | 57.6× | 510 | 1.9 | 269.4× |
| `join` à esquerda com 265 zonas | 796 | 18 | 43.9× | 829 | 6.9 | 119.4× |
| `unique` de duas colunas `int64` | 214 | 25 | 8.6× | 34 | 15 | 2.3× |
| `value_counts` de uma coluna `int64` | 7.0 | 6.5 | 1.1× | 0.9 | 7.2 | 0.1× |
| `sort` decrescente por uma coluna `float64` | 10921 | 124 | 88.0× | 12107 | 75 | 162.2× |
| `concat` do frame com ele mesmo | 6128 | 24 | 257.2× | 7558 | 23 | 324.7× |
| `str.len_chars` | 519 | 5.4 | 95.9× | 588 | 5.4 | 109.2× |
| `dt.hour` | 884 | 34 | 26.3× | 806 | 28 | 28.9× |
| `cum_sum().over(...)` por zona | 1923 | 46 | 41.5× | 1796 | 26 | 70.3× |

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
