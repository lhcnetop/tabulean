# frame: dataframes 100% Lean com layout Arrow (protótipo M1)

Toolchain: `leanprover/lean4-nightly:nightly-2026-12-09`. A lib usa `ByteArray.ugetUInt32LE`/… da 4.38.
Arquitetura e roadmap: [../arquitetura-dataframes.md](../arquitetura-dataframes.md).

```
lake build && lake build frame-tests && .lake/build/bin/frame-tests
```

## Módulos

| Módulo | Conteúdo | Lemas-chave (sem `sorry`, axiomas padrão) |
|---|---|---|
| `Frame.Word` | leitura e escrita LE de palavras de 32/64 bits em `ByteArray` | `read_write_self`, `read_write_ne`, `reassemble_UInt32/64` |
| `Frame.Buf` | buffer de `n` palavras (values buffer); `ofFn`, `gather` | `get_ofFn`, `get_gather` |
| `Frame.Bitmap` | bitmap LSB (validade Arrow / bool) | `get_ofFn`, `get_gather` |
| `Frame.Column` | `DType`, `Column t n` (dados + validade); denotação `get : Fin n → Option t.Val` | `get_gather`, `get_ofFn`, `load_build` |
| `Frame.DataFrame` | `DataFrame σ` (schema no tipo), `Row σ`, `HasCol` (nome checado na compilação), `take`, `filter` | **`toRows_filter`**, `row_take`, `row_get` |
| `Frame.Thrift` | Thrift compact protocol genérico e total (footer e cabeçalhos de página) | — |
| `Frame.Parquet` | leitor Parquet: PLAIN/dicionário/RLE-bool, páginas V1/V2, nulos (maxDef ≤ 1), snappy em Lean puro, uma `Task` por coluna; `Parquet.read σ path` valida nomes e tipos contra `σ` | — (decodificação total, sem `partial`; erros viram `Except`) |
| `Frame.IO.*`, `Frame.Utf8`, `Frame.Timestamp` | I/O: GZIP/ZSTD/snappy em Lean puro, leitor e **escritor** Parquet, tipos utf8/float32/timestamp — ver [NOTAS-io.md](NOTAS-io.md) | `StrBuf.load_build`, `Bytes.fits` |
| `Frame.Ops` | `empty`, `withColumn`, `withArray`, `head`, `sortBy` (estável, nulos por último), `map`, `zipWith`, `show'` | `get_map` |

## API (frente "API", `Frame.Api`)

Usamos um modelo polars-like tipado, com expressões `Expr σ t` com denotação; `select`/`withColumns`/`filterE`/`sort`/`groupBy().agg`/`join`; um LazyFrame (`Plan`) com otimizador provado; e dados checados (`Checked`, `AllRows`).
Decisão: [docs/API-decisao.md](docs/API-decisao.md). Notas, teoremas e pontos de ligação: [NOTAS-api.md](NOTAS-api.md). Nomes: [docs/nomes.md](docs/nomes.md).

```lean
(df.filterE (col "fare_amount" >. 10.0 &&& col "passenger_count" >=. 2)).sort [desc (col "fare_amount")]
(df.groupBy ["PULocationID"]).agg aggs![s := (col "fare_amount").sum, n := len]
```

## Estado e próximos passos

- [x] M1 núcleo: tipos, buffers, colunas, dataframe tipado, filtro com especificação provada.
- [ ] Desempenho M1: `filter` 48 ms e `sortBy` 481 ms em 1M linhas. Ainda é ingênuo (`Option` por elemento, `List.mergeSort`). O plano:
  - versões rápidas com contadores `USize`, ligadas às versões de especificação por `@[csimp]` (troca provada, sem `implemented_by`);
  - radix sort para inteiros.
- [x] M2 (parcial) Parquet leitura: 5 variantes geradas pelo pyarrow (sem compressão/snappy, V1/V2, PLAIN/dicionário, vários row groups, 4 tipos com nulos) dão **checksums idênticos** aos do pyarrow, incluindo uma soma ponderada pela posição que detecta linhas trocadas. Para rodar: `lake build parquet-check && .lake/build/bin/parquet-check testdata/*.parquet` e compare com `scripts/ref_stats.py`.
  - Desempenho, 200k linhas × 4 colunas (melhor de 5 a 7 execuções):

    | arquivo | Lean 1 thread | Lean paralelo | pyarrow 1 thread | pyarrow multi-thread |
    |---|---|---|---|---|
    | plain, sem compressão, V1 | 3,7 ms | **1,4 ms** | 2,3 ms | 1,1 ms |
    | plain, snappy, V2 | 10,5 ms | 4,3 ms | 3,6 ms | 1,4 ms |
    | dicionário, sem compressão, V1 | 6,7 ms | 6,6 ms | 2,7 ms | 1,2 ms |
    | dicionário, snappy, V1 | 10,3 ms | 10,2 ms | 3,7 ms | 1,4 ms |
    | dicionário, snappy, V2, 7 row groups | 12,5 ms | 5,7 ms | ~1–4 ms | 1,0 ms |

  - Por coluna, em `plain_none`: `id` int64 sem nulos leva **89 µs**, contra 327 µs no pyarrow, porque é só memcpy. Colunas com 5–10% de nulos ficam ~2,5× atrás (scatter linha a linha).
  - O snappy roda a ~470 MB/s, ~3× atrás do C, com aritmética `Nat` por token.
  - Pendências:
    - Por que o paralelo não ganha nos arquivos de dicionário V1? Investigar.
    - Paralelizar por row group.
    - Usar contadores `USize` no snappy e no scatter.
    - Portar o kernel provado do spike para o gather de dicionário.
- [ ] M2 restante: utf8/BYTE_ARRAY, FLOAT, INT96/timestamps, DELTA_*, gzip/zstd, colunas aninhadas, pushdown por estatísticas.
- [ ] `utf8`, `select`, `groupBy`/`agg`, `join`.
