# Rascunho das notas da v0.1

> Rascunho de 13/dez/2026. Não publicar: a tag e a versão dependem do OK do usuário e dos itens da lista abaixo.

## Antes de publicar

- [ ] CI verde no commit da tag
- [x] `join` rápido na API, com prova (#18)
- [x] `unique` e `valueCounts` rápidos na API, com prova (#22)
- [x] `concat` e gravação na API (#9)
- [x] Exemplo completo com dados de táxi (#25)
- [ ] NaN na ordem como no polars: hoje `sort` de uma coluna com NaN sai fora de ordem (defeito, frente Execução)
- [ ] Recusar no Parquet os tipos que viram inteiros errados em silêncio: decimal, sem sinal e timestamp em ms ou ns (defeito, frente Parquet)
- [ ] Tirar do README os limites que esses dois itens resolverem
- [ ] Conferir cada afirmação do texto contra o código da tag e trocar `rev = "main"` pela tag no README. O CI (`scripts/ci_dependencia.sh`) substitui `rev = "main"` pelo commit testado e precisa mudar junto
- [ ] Mover o "Unreleased" do `CHANGELOG.md` para `0.1.0`, com a data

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

**Not proved yet.** Writing a dataframe to Parquet and reading it back is proved to give the same dataframe only for fixed-width columns without nulls, written with no dictionary and no compression. The default options, nulls, strings and files from other tools are only tested. So are the codecs, radix sort and top-k. The tests compare them with pyarrow, polars, duckdb and simple list specifications.

**Limits.** The API will change. Tabulean needs a specific Lean nightly, reading Parquet is slower than polars, and nested columns, some encodings and some column types are not supported. The full list is in the README.
