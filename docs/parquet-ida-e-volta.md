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
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs = .ok df' ∧ df'.toRows = df.toRows
```

A igualdade é de **linhas** (`toRows`), não de buffers. Um bitmap sem nenhum nulo volta como "sem bitmap", por exemplo, e isso não muda os dados.

`Writable` é indispensável: sem hipóteses o teorema é **falso**. Executei os casos-limite com quatro configurações do escritor (padrão, sem compressão, sem dicionário e páginas V2):

| Caso | Resultado | Consequência |
|---|---|---|
| Nomes de coluna repetidos | **Voltava diferente, sem erro** | Defeito real, corrigido (ver abaixo) |
| `codec` fora de 0 e 1 | Gravava um arquivo que não abre, sem avisar | Defeito real, corrigido |
| Strings com offsets além dos dados | Volta diferente | Só com buffers montados à mão; hipótese |
| Strings com offsets decrescentes ou UTF-8 inválido | Erro na leitura | Idem |
| 2 GiB ou mais de texto numa coluna | Erro na leitura (pelo código; não executado) | Hipótese de tamanho |
| Zero linhas, zero colunas, nome vazio, nome com ponto | Igual | |
| NaN com payload e `-0.0` (só na configuração padrão) | Igual | |

### Defeitos que a avaliação achou (corrigidos em 13/dez/2026)

1. **Perda silenciosa de dados com nomes repetidos.** O leitor procura a coluna pelo nome e ficava com a primeira. Um `join` entre tabelas com uma coluna `v` em cada lado gerava duas colunas `v`; depois de gravar e reler, a da direita voltava com os valores da esquerda. Agora:
   - o `join` acrescenta `_right` à coluna da direita, calculado na compilação, e não compila se ainda sobrar nome repetido;
   - `writeBytes` devolve erro para nomes repetidos, que uma operação de baixo nível (`withColumn`) ainda pode produzir;
   - o leitor recusa um arquivo em que a coluna pedida aparece mais de uma vez.
2. **`codec` inválido.** `WriteOpts.codec` era um `Nat`; com 2, por exemplo, os dados iam sem compressão e o rodapé dizia GZIP. Agora é o tipo `Codec`, só com os que o escritor sabe usar.

Os casos de borda acharam um terceiro, também corrigido: o leitor recusava arquivos válidos com dicionário de strings sem compressão (validava como UTF-8 alguns bytes depois do dicionário).

Com isso, as duas primeiras condições saem de `Writable`: uma virou erro e a outra não pode ser escrita. Restam a boa formação das strings e os limites de tamanho.

## O que facilita e o que pesa

**A favor**
- Escritor e leitor são funções totais: nenhum `partial`, nenhum FFI.
- O paralelismo é transparente: `(Task.spawn f).get = f ()` vale por `rfl`.
- As leis de leitura e escrita de bytes já existem, e as técnicas do `groupAgg` se aplicam.
- **Piloto feito:** `varint_roundtrip` e `zigzag_roundtrip` (`Tabulean/Proof/ThriftVarint.lean`), no meio de um arquivo qualquer, só com os axiomas padrão. É a peça usada em todo cabeçalho e no rodapé.

**Contra**
- O leitor usa laços `for` com estado e saída antecipada. O piloto mostrou que dá para provar, mas o casamento de termos é trabalhoso; em alguns pontos compensa reescrever em recursão, como foi feito na fusão do `groupAgg`.
- Offsets: o escritor calcula posições, e o leitor tem de cair exatamente nelas.
- Dicionário e Snappy são os trechos mais caros (tabela hash, híbrido RLE, compressor).

## Etapas

Cada etapa já dá um teorema publicável. O tamanho é estimativa minha; como referência, o `groupAgg` inteiro levou cerca de 2 mil linhas de prova.

1. **Thrift: feita em 13/dez/2026.** `readStruct (encode w) = w`, em qualquer posição de um arquivo, com a leitura parando logo depois.
   - `Tabulean/Proof/ParquetThrift.lean`: `W.readStruct_encode`, para qualquer struct que caiba no formato (`W.WF`: inteiros, tamanhos e números de campo em até 10 bytes de varint, e listas homogêneas). "Igual" quer dizer `W.toVal w`: o leitor não distingue i32 de i64.
   - `Tabulean/Proof/ParquetHeaders.lean`: `pageHeader_roundtrip` e `fileMeta_roundtrip`, os mesmos valores que `page` e `writeRaw` gravam, com hipóteses só de tamanho (menos de 2⁶⁴).
   - Não foi preciso reescrever os laços do leitor.
2. **Largura fixa, sem nulos, PLAIN, sem compressão: feito.** Primeiro `read_write` de ponta a ponta, por grupos de lemas, cada um num PR. As opções padrão do escritor, com dicionário e Snappy, vieram nas etapas 4 e 5.
   - **Feito: formato do arquivo e rodapé.** `writeRaw_eq` (`Tabulean/Proof/ParquetFooter.lean`) diz quais são os bytes do arquivo; `readFooter_writeRaw` diz que o leitor tira dele as linhas, as colunas (nome e tipo), a posição exata e as estatísticas de cada chunk, como foram gravadas. Valem para todos os tipos e todas as opções, com limites de tamanho como hipótese (`FooterFits`). Dela, `ChunkOK` é fato sobre o codificador: provado sem dicionário (`chunkOK_plain`), dadas as estatísticas.
   - **Feito: varredura das páginas.** `scanChunk_pages` (`Tabulean/Proof/ParquetScan.lean`): de uma sequência de páginas gravadas (V1, V2 ou dicionário), em qualquer posição do arquivo, o leitor tira a posição, o tamanho, a contagem e a primeira linha de cada uma. `scanChunk_encodeChunk` aplica isso aos chunks gravados sem dicionário, de qualquer tipo e codec, e `pageBounds_spec` diz que as páginas cobrem todas as linhas.
   - **Feito: decodificação de uma página.** `decodePage_plain` (`Tabulean/Proof/ParquetDecode.lean`): o leitor copia para as linhas certas exatamente os bytes da coluna original e não conta nenhum nulo, em páginas V1 e V2. `defLevels_dense` (`ParquetLevels.lean`) cuida dos níveis de definição.
   - **Feito: montagem.** `columnTask_dense` (`ParquetColumn.lean`): cada coluna volta com o buffer original, com qualquer número de páginas e row groups. `readBytes_writeBytes` (`ParquetRoundtrip.lean`): o arquivo volta como o mesmo dataframe; `read_write` é a versão em linhas. `Writable` pede as opções acima, nomes de coluna diferentes, rodapé com menos de 4 GiB e arquivo que cabe na memória endereçável; que as estatísticas cabem no formato passou a ser provado.
3. **Nulos, bool e strings: feito.**
   - **Feito: uma página com nulos.** `decodeInto_page` (`Tabulean/Proof/ParquetNulls.lean`): decodificar a página das linhas `[s, e)` leva a leitura das linhas `[0, s)` à das linhas `[0, e)`. Voltam a validade de cada linha, os bytes das linhas válidas e a contagem de nulos (`Got`). O conteúdo de uma linha nula não é gravado e pode mudar. As contas de bits, com o `popcount` de 64 bits, ficam em `ParquetBits.lean`.
   - **Feito: o arquivo com nulos.** `read_write_fixed` (`ParquetNullsRoundtrip.lean`): colunas de largura fixa, com ou sem nulos, voltam com as mesmas linhas, lidas em paralelo ou não. As hipóteses estão em `WritableFixed`: as de `Writable`, sem a proibição de nulos, e menos de 2³² linhas por página (`pageRows`; o padrão é 131.072). A igualdade é só de linhas: um bitmap sem nenhum nulo volta como "sem bitmap". Para colunas sem bitmap continua valendo `readBytes_writeBytes`, que dá o mesmo dataframe.
   - **Feito: bool.** `read_write_notext` (`ParquetEach.lean`): colunas de largura fixa e de booleanos, em qualquer combinação de opções. O escritor junta os bits das linhas válidas (`compactBits_page`) e o leitor os espalha de volta (`expandBits_spec`, `decodeInto_bits`, em `ParquetBool.lean`). As hipóteses estão em `WriteLimits`: as de `WritableOpts`, com o arquivo limitado em bits, porque o leitor conta posições de booleanos em bits. Em 64 bits isso já segue do limite de 2⁵⁸ bytes. `read_write_each` junta as colunas de um arquivo a partir do que se prova de cada uma, para qualquer tipo.
   - **Feito: strings, e com elas todos os tipos.** `read_write_all` (`ParquetAll.lean`): gravar e ler devolve as mesmas linhas, para qualquer combinação de tipos e de opções. De cada coluna de texto supõe-se (`TextOK`): offsets em ordem e dentro dos dados, UTF-8 válido nas linhas não nulas, menos de 2 GiB de texto na coluna e no máximo 512 MiB em cada página de linhas. Os dois primeiros só falham em buffers montados à mão; o limite da coluna é o dos offsets `int32`. O da página vem de exigir até 1 GiB de valores por página, o mesmo dos outros tipos. As partes: a página PLAIN (`plainStr_eq` e `plainStrs_read`), o dicionário (`dictStr_spec` para o escritor, `dictStrs_read` para o leitor), o chunk (`str_chunk`) e a coluna (`str_groups`), esta sobre a junção de fragmentos de `str_ok`.
   - **Feito: as colunas de texto criadas pela API cumprem essas hipóteses.** `TextWF` (`ParquetTextWF.lean`) diz que os offsets estão em ordem e dentro dos dados e que o UTF-8 é válido. Vale para o que `ofFn` e `build` criam, e portanto para `withArray`, `filter`, `sortBy`, `take` e `head`. Vale também para `ofRows` e, se as entradas são bem formadas, para `vstack` e `concat` (`dfWF_ofRows`, `dfWF_concat`, `ParquetTextConcat.lean`). Escolher linhas mantém a propriedade (`dfWF_takeFn`, `dfWF_takeArr`, `dfWF_filterSel`, `colsWF_takeOpt`, `ParquetTextTake.lean`): é assim que `sort`, `filterE`, `dropNulls`, `unique` e os joins copiam texto. Cada verbo que devolve um dataframe tem o seu enunciado (`dfWF_select`, `dfWF_join`, `dfWF_agg`, `dfWF_withWindows` e os outros, em `ParquetTextVerbs.lean`), e os planos sobre dataframes também (`dfWF_run`). Valem para as expressões que criam texto, como `replace` (`ParquetTextExpr.lean`); a tática `text_wf` fecha essa hipótese. Só um `mapK` ou `zipK` de texto montado à mão precisa de prova. Com isso, `read_write_wf` só pede o limite de tamanho: até 512 MiB de texto por coluna. Vale também para o que se lê de qualquer arquivo (`readBytes_wf`, `ParquetTextRead.lean`): se a leitura dá certo, cada linha tem UTF-8 válido, porque o leitor valida o buffer da página e confere que nenhum valor começa no meio de um caractere. Daí `read_write_read`: ler um arquivo qualquer, gravar e ler de novo dá as mesmas linhas.
4. **Dicionário e híbrido RLE: feito.** O dicionário de strings está na etapa 3; o que segue é o de largura fixa.
   - **Feito: os índices.** `indices_hybrid` (`Tabulean/Proof/ParquetHybridWrite.lean`): ler os índices que o escritor gravou no híbrido RLE/bit-packed devolve os mesmos índices, em qualquer largura de 1 a 32 bits. O formato é a relação `Runs` (`ParquetHybrid.lean`), e os dois leitores desfazem qualquer sequência de trechos, não só as do escritor: `indices`, usado com nulos, e `gatherDict`, que vai direto aos valores do dicionário.
   - **Feito: a tabela de hash.** `dictFixed_spec` (`ParquetDict.lean`): se o escritor monta um dicionário para uma coluna de largura fixa, o valor no índice de cada linha válida é o da linha, byte a byte. A tabela nunca enche, porque tem mais que o dobro do limite de valores, e por isso a busca sempre termina. Vale para até 2²⁶ valores distintos por chunk (o padrão é no máximo 2¹⁸).
   - **Feito: uma página com dicionário.** `decodeInto_dict` (`ParquetDictPage.lean`): o par de `decodeInto_page` para páginas com índices, com ou sem nulos.
   - **Feito: o arquivo nas opções padrão.** `read_write_default` (`ParquetDictRoundtrip.lean`): gravar com as opções padrão (dicionário e Snappy) e ler devolve as mesmas linhas, em colunas de largura fixa com ou sem nulos. `read_write_opts` é o mesmo para qualquer combinação de opções; `WritableOpts` pede até 2²⁶ linhas por página, 2³¹ por row group e 2²⁸ bytes de dicionário, além dos limites de tamanho de antes. O escritor decide chunk a chunk se usa o dicionário, e as duas formas podem aparecer na mesma coluna. `encodeChunk_dict` (`ParquetDictChunk.lean`) diz quais são os bytes do chunk; `decodeStep_dict` (`ParquetDictRead.lean`) lê cada página dele.
5. **Snappy: feito.** `decompress_compress` (`Tabulean/Proof/ParquetSnappy.lean`): descomprimir o que o compressor gravou, em qualquer posição de um arquivo, dá o texto original, até 2 GiB por bloco. `loop_enc` (`ParquetSnappyDecode.lean`) vai além do nosso compressor: o descompressor desfaz qualquer sequência de literais e cópias de até 64 bytes com deslocamento de 16 bits (`Enc`). A prova achou um defeito que só aparece em plataformas de 32 bits (literais de mais de 64 KiB), corrigido. O laço rápido da descompressão dá o mesmo resultado que o simples, inclusive os mesmos erros (`loopF_eq`, `run_eq`, `ParquetSnappyFast.lean`), então os teoremas não mudaram.
   - **Feito: o arquivo com Snappy.** `read_write_codec` (`ParquetSnappyRoundtrip.lean`): a ida e volta de colunas de largura fixa, com ou sem nulos, vale com e sem Snappy. As hipóteses (`WritableCodec`) são as de `WritableFixed`, com páginas de até 2²⁶ linhas (a página descomprimida, com valores de até 16 bytes, tem de caber em 2 GiB) e arquivo de menos de 2⁵⁸ bytes (o rodapé guarda o tamanho descomprimido em 64 bits). As provas da coluna passaram a pedir do codec só o que está em `CodecOK`, então outro codec entraria sem refazê-las.
6. **ZSTD: feito.** `Zstd.compress` (`Tabulean/IO/ZstdSafe.lean`) descomprime e compara cada página antes de devolvê-la. Se algo não bater, a página vai num frame ZSTD sem compressão, que continua sendo ZSTD válido; como o rodapé guarda um codec por chunk, isso evita ter de regravar o chunk em outro. `decompress_compress` (`Tabulean/Proof/ZstdSafe.lean`) diz que a página sempre volta igual, e `read_write_all` e os demais teoremas do arquivo valem para `.zstd`. Não está provado que o compressor dispensa essa saída: isso só foi testado.
   - O leitor copia os bytes comprimidos da página antes de descomprimir, para o resultado não depender do que vem depois dela no arquivo.
   - Uma página não encolhe mais de 64 vezes, limite de que a prova do rodapé precisa. Páginas muito repetitivas ficam maiores do que poderiam.

### Garantia por arquivo, antes do teorema

`writeChecked`: grava, relê na memória, compara com o original e só devolve os bytes se forem iguais, junto com a prova disso para aquele arquivo. Cobre todas as opções desde o primeiro dia, inclusive Snappy e dicionário, ao custo de uma leitura a mais. Não substitui o teorema, porque garante este arquivo e não todos.
