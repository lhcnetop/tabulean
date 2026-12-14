# Desempenho da API contra o polars

<!-- Gerado por scripts/bench.py; não edite à mão. -->

> **Números provisórios.** A máquina compilava outros projetos durante a medição, então os tempos variam entre execuções. Valem pela ordem de grandeza.

**13/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0. Dados: um mês de viagens de táxi da NYC TLC (3.066.766 linhas, 10 colunas).

Tempos em milissegundos, o melhor de até 5 execuções. "Razão" é Tabulean ÷ polars: abaixo de 1, o Tabulean foi mais rápido.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 94 | 37 | 2.5× | 35 | 15 | 2.4× |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 310 | 230 | 1.3× | 69 | 95 | 0.7× |
| `filter` com duas condições | 325 | 9.3 | 34.8× | 261 | 8.0 | 32.8× |
| `with_columns` com uma expressão aritmética | 394 | 1.9 | 209.0× | 390 | 1.9 | 200.3× |
| `sum` e `mean` no frame todo | 2218 | 0.8 | 2723.9× | 2204 | 0.6 | 4003.1× |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 35 | 26 | 1.4× | 5.5 | 12 | 0.5× |
| `group_by` de uma chave `int64`: `min`, `max` | 53 | 16 | 3.2× | 6.4 | 8.6 | 0.7× |
| `group_by` de duas chaves `int64`: `len`, `sum` | 1837 | 42 | 44.2× | 1009 | 18 | 56.0× |
| `group_by` de uma chave de texto: `len`, `sum` | 578 | 8.5 | 67.8× | 516 | 2.2 | 230.2× |
| `join` à esquerda com 265 zonas | 822 | 19 | 44.1× | 748 | 7.9 | 94.7× |
| `unique` de duas colunas `int64` | 226 | 27 | 8.5× | 33 | 16 | 2.1× |
| `value_counts` de uma coluna `int64` | 8.8 | 7.2 | 1.2× | 1.0 | 6.6 | 0.2× |
| `sort` decrescente por uma coluna `float64` | 12569 | 163 | 76.9× | 12927 | 74 | 173.8× |
| `concat` do frame com ele mesmo | 8414 | 27 | 315.8× | 7452 | 24 | 315.0× |
| `str.len_chars` | 564 | 5.7 | 99.8× | 468 | 5.5 | 85.3× |
| `dt.hour` | 864 | 34 | 25.5× | 588 | 28 | 21.1× |
| `cum_sum().over(...)` por zona | 1827 | 47 | 38.6× | 1795 | 25 | 71.3× |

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
