# Rascunho das notas da v0.1

> Rascunho de 13/dez/2026. Não publicar: a tag e a versão dependem do OK do usuário e dos itens da lista abaixo.

## Antes de publicar

### Código

- [x] `join`, `unique` e `valueCounts` por hash na API, com prova (#18, #22)
- [x] `concat` e gravação na API (#9)
- [x] Exemplo completo com dados de táxi (#25)
- [ ] **NaN na ordem, como no polars.** Hoje `sort` de uma coluna com NaN sai fora de ordem, e `min` e `max` dependem da ordem das linhas
- [ ] **Recusar no Parquet os tipos que viram inteiros errados em silêncio:** decimal, sem sinal grande e timestamp em ms ou ns
- [ ] Decidir se a v0.1 espera operações mais rápidas. A maioria é de dezenas a milhares de vezes mais lenta que no polars; o README precisa dizer isso se a v0.1 sair assim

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

**Not proved yet.** Writing a dataframe to Parquet and reading it back is proved to give the same dataframe only for fixed-width columns without nulls, written with no dictionary and no compression. The default options, nulls, strings and files from other tools are only tested. So are the codecs, radix sort and top-k. The tests compare them with pyarrow, polars, duckdb and simple list specifications.

**Limits.** The API will change. Tabulean needs a specific Lean nightly, most operations are still much slower than in polars, and nested columns, some encodings and some column types are not supported. The full list is in the README.
