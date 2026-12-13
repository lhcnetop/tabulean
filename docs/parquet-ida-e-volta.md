# Teorema de ida e volta do Parquet: avaliação

13/dez/2026. **Conclusão: viável, por etapas, e não depende de formalizar a spec do Parquet.** O que ele garante é mais estreito do que "somos compatíveis com o Parquet", e o texto público precisa dizer isso.

## São três afirmações diferentes

| | Afirmação | Precisa da spec? | Situação |
|---|---|---|---|
| A | **Ida e volta:** o que nós escrevemos, nós lemos de volta igual | Não. Fala de duas funções Lean, `writeBytes` e `readBytes` | Viável; é a proposta aqui |
| B | **Conformidade do escritor:** os nossos arquivos são Parquet válido | Sim | Fica em teste: pyarrow, polars e duckdb leem o que escrevemos |
| C | **Correção do leitor:** lemos certo qualquer arquivo válido, de qualquer ferramenta | Sim | Só para um subconjunto, mais tarde |

A sozinha não implica B: um escritor e um leitor com o *mesmo* engano passariam no teorema. Por isso os testes contra outras ferramentas continuam necessários. Na outra direção, A pega o que os testes não pegam: casos que ninguém pensou em testar.

B e C esbarram na spec. Ela é um texto em prosa com um arquivo Thrift, não uma semântica executável, e as implementações convivem com legado (`ConvertedType` e `LogicalType`, `BIT_PACKED` obsoleto, ordem de NaN nas estatísticas). Dá para formalizar um subconjunto (páginas V1/V2, PLAIN, dicionário, RLE) como uma relação "estes bytes codificam estas linhas". Essa formalização seria a nossa leitura da spec, não a spec.

## Enunciado

```
theorem read_write (df : DataFrame σ) (o : WriteOpts) (h : Writable df o) :
    ∃ df', readBytes σ (writeBytes df o) = .ok df' ∧ df'.toRows = df.toRows
```

A igualdade é de **linhas** (`toRows`), não de buffers. Um bitmap sem nenhum nulo volta como "sem bitmap", por exemplo, e isso não muda os dados.

`Writable` é indispensável: sem hipóteses o teorema é **falso**. Executei os casos-limite com quatro configurações do escritor (padrão, sem compressão, sem dicionário e páginas V2):

| Caso | Resultado | Consequência |
|---|---|---|
| Nomes de coluna repetidos | **Volta diferente, sem erro** | Defeito real, ver abaixo |
| `codec` fora de 0 e 1 | Grava um arquivo que não abre, sem avisar | Defeito real no escritor |
| Strings com offsets além dos dados | Volta diferente | Só com buffers montados à mão; hipótese |
| Strings com offsets decrescentes ou UTF-8 inválido | Erro na leitura | Idem |
| 2 GiB ou mais de texto numa coluna | Erro na leitura (pelo código; não executado) | Hipótese de tamanho |
| Zero linhas, zero colunas, nome vazio, nome com ponto | Igual | |
| NaN com payload e `-0.0` (só na configuração padrão) | Igual | |

### Defeitos que a avaliação achou

1. **Perda silenciosa de dados com nomes repetidos.** O leitor procura a coluna pelo nome e fica com a primeira. A API produz esse caso: um `join` entre tabelas com uma coluna `v` em cada lado gera duas colunas `v`. Depois de gravar e reler, a da direita volta com os valores da esquerda. O polars evita isso com o sufixo `_right`.
2. **`codec` inválido.** `WriteOpts.codec` é um `Nat`; com 2, por exemplo, os dados vão sem compressão e o rodapé diz GZIP. Um tipo enumerado elimina o caso.

## O que facilita e o que pesa

**A favor**
- Escritor e leitor são funções totais: nenhum `partial`, nenhum FFI.
- O paralelismo é transparente: `(Task.spawn f).get = f ()` vale por `rfl`.
- As leis de leitura e escrita de bytes já existem, e as técnicas do `groupAgg` se aplicam.
- **Piloto feito:** `varint_roundtrip` e `zigzag_roundtrip` (`Frame/Proof/ThriftVarint.lean`), no meio de um arquivo qualquer, só com os axiomas padrão. É a peça usada em todo cabeçalho e no rodapé.

**Contra**
- O leitor usa laços `for` com estado e saída antecipada. O piloto mostrou que dá para provar, mas o casamento de termos é trabalhoso; em alguns pontos compensa reescrever em recursão, como foi feito na fusão do `groupAgg`.
- Offsets: o escritor calcula posições, e o leitor tem de cair exatamente nelas.
- Dicionário e Snappy são os trechos mais caros (tabela hash, híbrido RLE, compressor).

## Etapas

Cada etapa já dá um teorema publicável. O tamanho é estimativa minha; como referência, o `groupAgg` inteiro levou cerca de 2 mil linhas de prova.

1. **Thrift:** `readStruct (encode w) = w` para os valores que o escritor usa. Pequena a média. O piloto cobre a base.
2. **Largura fixa, sem nulos, PLAIN, sem compressão:** primeiro `read_write` de ponta a ponta. Grande, porque inclui rodapé, offsets e montagem.
3. **Nulos, bool e strings.** Média.
4. **Dicionário e híbrido RLE.** Grande.
5. **Snappy:** `decompress (compress b) = b`. Média, e independente das outras. Depois dela o teorema cobre a configuração padrão.

### Garantia por arquivo, antes do teorema

`writeChecked`: grava, relê na memória, compara com o original e só devolve os bytes se forem iguais, junto com a prova disso para aquele arquivo. Cobre todas as opções desde o primeiro dia, inclusive Snappy e dicionário, ao custo de uma leitura a mais. Não substitui o teorema, porque garante este arquivo e não todos.
