# Rascunho das notas da v0.1

> Rascunho de 14/dez/2026. Não publicar: a tag e a versão dependem do OK do usuário e dos itens da lista abaixo.

## Antes de publicar

### Código

- [x] `join`, `unique` e `valueCounts` por hash na API, com prova (#18, #22)
- [x] `concat` e gravação na API (#9)
- [x] Exemplo completo com dados de táxi (#25)
- [x] NaN na ordem, como no polars, em `sort`, `min`, `max` e comparações (#36)
- [x] Recusa, com erro, dos tipos do Parquet que viravam inteiros errados em silêncio: decimal, `uint32`, `uint64`, data, hora e timestamp que não é em microssegundos (#39)
- [x] Ida e volta do Parquet provada para todos os tipos de coluna e todas as opções de gravação (#60)
- [ ] Decidir se a v0.1 espera operações mais rápidas. Com 16 threads, as medidas em `docs/desempenho.md` vão de mais rápidas que o polars a 7 vezes o tempo dele, e uma chega a quase 20; com 1 thread, várias ficam entre 10 e 20. O README já diz isso

### Texto, depois do código

- [ ] Tirar do README os limites que os itens acima resolverem
- [ ] Conferir cada afirmação do README e do texto abaixo contra o código da tag
- [ ] Medir o desempenho de novo com a máquina livre, se houver um quadro publicado

### Publicação, com o OK do usuário

1. Num PR só:
   - mover o "Unreleased" do `CHANGELOG.md` para `0.1.0`, com a data;
   - trocar `rev = "main"` por `rev = "v0.1.0"` no README;
   - fazer `scripts/ci_dependencia.sh` aceitar a tag: ele procura `rev = "main"` para testar o commit do PR e, sem a mudança, buscaria uma tag que ainda não existe.
2. Com esse PR na `main` e o CI verde, criar a tag `v0.1.0` nesse commit. Até lá, o começo rápido do README aponta para uma tag inexistente: criar a tag logo em seguida.
3. Seguir o README numa pasta vazia, já com a tag.
4. Criar a release com o texto abaixo.

## Texto

**Tabulean 0.1: dataframes for Lean 4 that you can check.**

Tabulean is a dataframe library written entirely in Lean 4: typed schemas, Arrow-layout columns, a Parquet reader and writer, and an API in the style of polars.

What sets it apart is that fast code is tied to its meaning by theorems. `groupBy(...).agg(...)` runs a parallel hash kernel, and a machine-checked proof says it returns exactly the rows of a simple row-by-row definition, for any number of threads. The same holds for `unique`, `valueCounts` and, as long as the result fits in a dataframe, `join`.

You do not have to take our word for it:

```bash
git clone https://github.com/lhcnetop/tabulean && cd tabulean
lake build
lake env lean scripts/Axiomas.lean
```

The second command checks every proof. The third confirms that they rest only on Lean's three standard axioms.

Parquet is covered too: writing a dataframe and reading it back is proved to give the same rows, for every column type, with or without nulls, and for every write option, the defaults included (`read_write_all`). The theorem has size limits. Text must be valid UTF-8, with less than 2 GiB per column and at most 512 MiB per page of rows.

**Not proved yet.** The Parquet theorem is about files written by Tabulean. Reading files from other tools, and other tools reading ours, is only tested. So are GZIP and ZSTD decompression, Snappy data compressed by other tools, and the low-level radix sort and top-k kernels. The API's `sort` does not depend on that: it checks the order it gets, and its result is proved. The tests compare with pyarrow, polars, duckdb and simple list specifications.

**Limits.** The API will change. Tabulean needs a specific Lean nightly, many operations are still slower than in polars, and nested columns, some encodings and some column types are not supported. The full list is in the README.
