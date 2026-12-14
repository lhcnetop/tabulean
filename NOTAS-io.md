# NOTAS-io: leitura e escrita Parquet (branch `io`)

Frente de I/O de disco da lib `tabulean`. Tudo é Lean 4 puro, sem FFI, sem `partial` e sem `sorry`. Os erros são `Except`.
Toolchain: `leanprover/lean4-nightly:nightly-2026-12-09`.

## Resumo

- **Leitura** dos 5 arquivos NY taxi disponíveis: **checksums idênticos aos do pyarrow** nas 19 colunas.
  - Os checksums são sensíveis à posição: nulos, Σu e Σ(i+1)·u mod 2⁶⁴; para strings, FNV-1a mais o total de bytes.
  - Arquivos: 2023-01 GZIP; 2023-02/03 ZSTD (parquet-cpp 8 e 12); recodificados snappy com 1 e 9,4 M linhas.
- **Descompressores em Lean puro:**
  - GZIP/DEFLATE ~390–480 MB/s, com CRC-32 slicing-by-8 a ~2,3 GB/s.
  - ZSTD ~360–410 MB/s (FSE, Huffman, sequências, XXH64).
  - Snappy ~1,2–1,5 GB/s.
- **Escritor Parquet em Lean puro:**
  - PLAIN e dicionário (`RLE_DICTIONARY`), níveis de definição RLE/bit-packed, páginas V1 e V2;
  - codecs UNCOMPRESSED e SNAPPY (compressor snappy próprio);
  - estatísticas min/max/null_count e CRC-32 por página;
  - metadados Thrift (incluindo `column_orders` e `logicalType`).
  - Validação: **pyarrow, polars e duckdb** leem os arquivos com checksums iguais, inclusive na matriz de 72 casos de borda, e a ida e volta Lean→Lean confere.
  - Taxi jan/2023: **538 ms em 1 thread e 101 ms em paralelo, contra 973 ms do pyarrow e 145 ms do polars.**
- **Novos tipos** (mudança aditiva em `DType`): `utf8` (offsets int32 Arrow), `float32` e `timestamp` (micros int64).

## Arquivos

| Arquivo | Conteúdo |
|---|---|
| `Tabulean/IO/Bytes.lean` | leituras e escritas LE com índice `Nat` e `USize`; lema `fits` (checagem de limites só em `USize`); `lzCopy`; CRC-32 (`crc32`, `crc32Pieces`) |
| `Tabulean/IO/Inflate.lean` | DEFLATE, gzip (multi-membro, CRC e ISIZE conferidos) e zlib |
| `Tabulean/IO/ZstdEnc.lean` | compressor ZSTD: duas tabelas de hash, Huffman e FSE por bloco |
| `Tabulean/IO/ZstdSafe.lean` | compressão com conferência: descomprime e compara cada página |
| `Tabulean/IO/Zstd.lean` | ZSTD (RFC 8878): frames, blocos raw/RLE/compressed, FSE, Huffman de 1 e 4 streams, repeat offsets, XXH64 |
| `Tabulean/IO/Snappy.lean` | descompressor (USize, cópias curtas em 2 palavras; `loopF` trata num passo só um literal curto seguido de cópia, com a prova `loopF_eq` de que dá o mesmo que o laço simples) e compressor (guloso, hash de 2¹⁴) |
| `Tabulean/IO/Kernels.lean` | kernels de leitura: híbrido RLE/bit-packed, gather de dicionário, níveis → bitmap, scatter de nulos, strings |
| `Tabulean/IO/Encode.lean` | kernels de escrita: compactação de não nulos, dicionários com hash aberto (fixos e strings), híbrido, PLAIN de strings, estatísticas |
| `Tabulean/IO/ParquetWrite.lean` | `Parquet.writeBytes`/`Parquet.write` com `WriteOpts` |
| `Tabulean/Parquet.lean` | leitor (reescrito): footer, páginas V1/V2, codecs 0/1/2/6, tipos novos, paralelismo |
| `Tabulean/Thrift.lean` | + codificador compact (`Thrift.W`) |
| `Tabulean/Utf8.lean` | `StrBuf n`: coluna utf8 Arrow; `build` e o teorema `load_build` |
| `Tabulean/Timestamp.lean` | `Timestamp` (micros `Int64`), conversão civil e ISO |
| `Tabulean/Column.lean`, `Tabulean/Ops.lean` | **mudanças mínimas e aditivas** (ver "Riscos de merge") |
| `Tests/TaxiRead.lean` (`taxi-read`) | checksums e tempos de leitura; `--phases`, `--cols`; escrita com `--write out [--v2] [--plain] [--codec 0\|1] [--rg N] [--wcols]` |
| `Tests/ParquetCopy.lean` (`parquet-copy`) | lê qualquer Parquet plano suportado (schema vindo do arquivo) e o reescreve; confere a ida e volta Lean→Lean bit a bit |
| `Tests/InflateCheck.lean` (`inflate-check`) | vetores .gz/.zst; `--corrupt N` aplica mutações |
| `Tests/SnappyCheck.lean` (`snappy-check`) | ida e volta e vazão do snappy; grava `.sz` para conferência no pyarrow |
| `Tests/KernProf.lean` (`kern-prof`) | microbenchmarks dos kernels |
| `scripts/taxi_ref.py` | checksums de referência (pyarrow) e tempos pyarrow/polars em 1 thread e multi-thread |
| `scripts/check_written.py` | lê o arquivo escrito com pyarrow, polars e duckdb e confere checksums e estatísticas por row group; `--bench-write` mede a escrita do pyarrow e do polars |
| `scripts/gen_edge.py`, `scripts/edge_matrix.sh` | matriz de casos de borda do escritor |
| `scripts/fuzz_read.py` | fuzz do leitor (mutações) |
| `scripts/gen_gz.py`, `scripts/gen_zst.py` | geram os vetores de teste de gzip e zstd |

## Leitura seletiva (13/dez/2026)

Em `Tabulean/IO/ParquetScan.lean`; provas em `Tabulean/Proof/ParquetSkip.lean`. É a base física de um `scanParquet`.

**Colunas.** O schema pedido já escolhe as colunas: as páginas das outras não são descomprimidas nem decodificadas. Isso vale para `readBytes`, `readChunksBytes` e as funções abaixo.

**Row groups.** Uma decisão `keep : GroupStats σ → Bool` diz quais blocos ler.

| Função | O que faz |
|---|---|
| `readChunksWhereBytes σ bs keep par`, `readChunksWhere σ path keep` | um `DataFrame σ` por row group com `keep = true` |
| `readWhereBytes σ bs keep par`, `readWhere σ path keep` | o mesmo num `DataFrame σ` contíguo. As linhas são as da versão em pedaços (`readWhereBytes_chunks`) |
| `fileStats σ bs` | estatísticas de todos os row groups, lendo só o rodapé (para `explain`) |
| `GroupStats σ` | `rows` e, por coluna, `ColStats t` = `nulls`, `lo`, `hi`, cada um `Option`; `none` = desconhecido. Acesso por `g.cols.getIdx ix` (o mesmo `Idx` das expressões) ou `g.col "fare"` |
| `ColStats.mayLt/mayLe/mayGt/mayGe/mayEq x`, `mayNull`, `mayValue rows` | "alguma linha do bloco pode satisfazer isto?" |
| `statsCheck σ bs dfs` | confere as estatísticas do arquivo contra uma leitura completa |

**Para o otimizador** (frente Interfaces):
- `Safe keep p`: a decisão só pula blocos em que nenhuma linha passa em `p`. Lemas prontos: `safe_lt`, `safe_le`, `safe_gt`, `safe_ge`, `safe_eq`, `safe_isNull`, `safe_notNull`, `Safe.all`, `Safe.and`, `Safe.or`, `Safe.both`, `Safe.mono`. Cada um fixa o par (decisão, filtro), com o filtro na forma `(r.getIdx ix).any …`.
- As comparações usam `DType.statLt`/`statLe`, definidas pela ordem da API (`ordLt`): em floats, NaN é igual a si mesmo e maior que todos os outros valores.
- **`>` e `>=` em colunas float não pulam row groups pelo máximo.** Um NaN na coluna passa nesses filtros, e a estatística do Parquet não avisa que há NaN. `mayGe` responde sempre sim, e `mayGt`, sim para todo literal que não seja NaN. `mayLt` e `mayLe` continuam a usar o mínimo, e `mayEq`, os dois limites. Com literal NaN, `mayLt`, `mayLe`, `mayGe` e `mayEq` leem tudo; nada é maior que NaN, então `mayGt` pula tudo. Para poupar leitura, combine com um limite superior: `x > 5 && x < 100` ainda pula pelo mínimo.
- **Negação não é automática.** Em `float64`, `!(x < 5)` é verdadeiro para NaN, e a estatística não avisa que há NaN. Para o que não tiver lema, use `Safe.all` (ler tudo).
- `readChunksWhere_filter`: se a leitura completa dá certo, `Safe keep p` e `StatsSound σ bs dfs`, a leitura seletiva dá certo e as linhas filtradas são as mesmas, na mesma ordem. Sugestão: definir a denotação de `scanParquet` como `chunkRows` da leitura completa.
- `readBytes_chunks` e `readWhereBytes_chunks` (`Tabulean/Proof/ParquetConcat.lean`): se `readBytes` lê o arquivo, as outras três leituras também dão certo, e a contígua tem as linhas da leitura em pedaços, em ordem; a seletiva também. Valem para todos os tipos e para qualquer arquivo que `readBytes` aceite, mesmo malformado. A volta não é teorema, e é falsa: uma coluna de texto com mais de 2 GiB pode ser lida em pedaços e não inteira.
- **`StatsSound` é hipótese sobre o arquivo** e deve aparecer no teorema público: um arquivo externo com estatísticas erradas faz qualquer leitor perder linhas. `statsCheck_sound` a troca por uma conferência em runtime.

**Quando a estatística é ignorada (o bloco é lido):** campo ausente; só `min`/`max` do formato antigo; rodapé sem `column_orders`; anotação que pede outra ordem (inteiros sem sinal) ou desconhecida; min ou max que não decodifica (tamanho errado, UTF-8 cortado); NaN; min > max; contagem de nulos negativa ou maior que o bloco. Se um dos dois limites é suspeito, o outro também é descartado. Valores truncados valem como limites.

**Limites:** o arquivo inteiro ainda é lido do disco, porque o `IO.FS.Handle` do Lean não tem `seek`; poupam-se descompressão e decodificação. Um defeito num bloco pulado não é percebido. Não há uso de page index nem de bloom filter.

**Testes:** `parquet-seletivo` (casos duvidosos e consultas) e `Tests/parquet_seletivo.py`, que compara com o pyarrow e repete cada consulta num arquivo com os bytes desnecessários destruídos:
`$PY -I Tests/parquet_seletivo.py .lake/build/bin/parquet-seletivo.exe PASTA [arquivo.parquet coluna]...`

**Defeito corrigido no caminho:** `IO.K.orBits` copiava bits além dos pedidos. Colunas booleanas com página ou row group de tamanho não múltiplo de 8 podiam voltar com valores errados, sem erro, em `readBytes`. O escritor daqui sempre usa múltiplos de 8, por isso a ida e volta não pegava.

## Benchmarks

Máquina com 16 threads lógicas, Windows. Outras frentes rodavam ao mesmo tempo, então os números são o melhor de 5 a 7 execuções. Antes e depois foram medidos na mesma janela.
Leitura = decodificação a partir do `ByteArray` já em memória; a leitura do disco leva 8–32 ms à parte. pyarrow 23 e polars 1.x, no mesmo processo Python.

### Leitura (ms)

| arquivo | linhas | Lean 1 thread | Lean paralelo | pyarrow 1 thread | pyarrow multi | polars 1 thread | polars multi |
|---|---|---|---|---|---|---|---|
| yellow 2023-01 (GZIP, 1 RG) | 3 066 766 | 372 | 61 | 308 | 57 | 169 | 45 |
| yellow 2023-02 (ZSTD) | 2 913 955 | 387 | 59 | 177 | 50 | 93 | 34 |
| yellow 2023-03 (ZSTD) | 3 403 766 | 456 | 68 | 208 | 57 | 107 | 39 |
| taxi_2023_01_snappy (4 RG) | 3 066 766 | 171 | 46 | 60 | 36 | 75 | 23 |
| taxi_2023q1_snappy (9 RG) | 9 384 487 | 642 | 199 | 208 | 114 | 235 | 69 |

Só a descompressão, 1 thread / paralelo:

| arquivo | 1 thread | paralelo |
|---|---|---|
| gzip jan | 249 ms | 29 ms |
| zstd fev | 266 ms | 28 ms |
| zstd mar | 313 ms | 33 ms |
| snappy jan | 44 ms | 6,6 ms |
| snappy Q1 | 134 ms | 19 ms |

Progressão no arquivo de janeiro (GZIP), 1 thread / paralelo:

| etapa | 1 thread | paralelo |
|---|---|---|
| primeira versão correta | 1019 ms | 163 ms |
| cursores USize | 702 ms | 116 ms |
| kernels fundidos | 472 ms | 90 ms |
| decodificação direto no buffer final | ~410 ms | ~76 ms |
| lema `fits` | 372 ms | 61 ms |

No snappy de janeiro, 1 thread: 265 → 171 ms.

Leituras:
- Em paralelo, o Lean fica perto do pyarrow nos arquivos de 1 row group: 61 contra 57 ms em gzip, 59 contra 50 em zstd.
- Em 1 thread, o Lean perde por 1,2–2,5×. O custo é a descompressão: o inflate e o zstd em Lean rodam a ~400 MB/s, contra ~1 GB/s+ em C.
- No snappy Q1 em paralelo (199 contra 114 ms) o gargalo não é descompressão nem decodificação (ver "Limitações").

### Escrita (yellow 2023-01 em memória → `ByteArray`, 3 066 766 × 19, row groups de 1 Mi linhas)

| escritor | 1 thread | paralelo | tamanho |
|---|---|---|---|
| **Lean**, dicionário + snappy, V1 | **538 ms** | **101 ms** | 64,8 MB |
| **Lean**, dicionário + snappy, V2 | 527 ms | 99 ms | 64,9 MB |
| **Lean**, PLAIN, sem compressão | 391 ms | 117 ms | 454 MB |
| pyarrow, snappy, V1 (padrão) | 973 ms | — | 62,8 MB |
| pyarrow, snappy, V2 | 1002 ms | — | 62,8 MB |
| pyarrow, sem compressão | 931 ms | — | 80,5 MB |
| polars, snappy | — | 145 ms | — |

Gravar no disco leva mais 30–60 ms (comprimido) ou ~250 ms (454 MB).
Progressão do escritor Lean, dicionário + snappy, 1 thread / paralelo: 769/135 → 538/101 ms.
- O híbrido RLE/bit-packed ficou pré-alocado e sem `push`: 64 → 3,9 ms em 3 M índices.
- As estatísticas deixaram de usar closures (floats boxeados): 29 → 5 ms.

### Codecs (vetores de teste, MB/s)

| codec | Lean | pyarrow/C |
|---|---|---|
| inflate (texto, doubles) | 390–480 | — |
| zstd nível 3 (texto, timestamps) | 360–410 | — |
| snappy, descompressão | 1230–1550 | — |
| snappy, compressão | 300–430 | 850–1700 |

O compressor Lean comprime mais (texto 1,42 MB contra 1,87 MB) porque sempre estende os casamentos.

### Codecs, 2ª rodada (2026-12-10): colunas do taxi, 8 MiB cada, 1 thread

Corpus: `tpep_pickup_datetime` (ts), `fare_amount` (fare), `PULocationID` (pu) como int64/f64 crus,
comprimidos com gzip nível 6 e zstd nível 3. Referência: zlib e libzstd via Python (pyarrow).

| arquivo | antes | depois | C |
|---|---|---|---|
| ts.gz | 24,3 ms (345 MB/s) | 20,7 ms (404) | 16,2 ms (519) |
| fare.gz | 12,8 ms (654) | 9,6 ms (869) | 11,3 ms (743) |
| pu.gz | 11,3 ms (743) | 7,7 ms (1083) | 8,4 ms (1004) |
| ts.zst | 29,3 ms (286) | 21,4 ms (391) | 7,9 ms (1065) |
| fare.zst | 19,7 ms (426) | 12,9 ms (648) | 5,8 ms (1456) |
| pu.zst | 21,0 ms (399) | 15,9 ms (527) | 6,2 ms (1354) |

O que mudou:
- `rd64Slow`/`rd32Slow` `@[noinline]`: o caminho byte a byte perto do fim do buffer era embutido em
  cada `rdu64` e inchava os laços (o de sequências do zstd caiu de 15 mil para 3 mil linhas de C).
- zstd: cópia literal+match curta inline (16 bytes, como o wildcopy do libzstd) e os três campos de
  bits extras (e as três atualizações de estado) lidos de uma só carga de 64 bits. Diagnóstico com
  `zstd-prof`: 75–95% do tempo está nas sequências, ~11–12 ns por sequência (libzstd ≈ 5–6).
- inflate: cópia de match curta inline e dois literais por recarga do buffer de bits.
- CRC-32 slicing-by-16 (agora ~3 GB/s; o gzip gasta ~2,5 ms de CRC a cada 8 MiB).
- Parquet: 8 bytes de folga no dicionário utf8; `store_and_fwd_flag` 26 → 14 ms (1 thread).

Leitura do arquivo inteiro, 1 thread: gzip (jan) 376 → 327 ms, zstd (fev) 380 → 345 ms, snappy
169 → 157 ms. O zstd ainda é ~2,5× o C; o próximo passo é o laço de sequências (pré-busca das
tabelas, estados em registradores, menos verificações por sequência).

## Decisões (e por quê)

1. **Checagem de limites só em `USize`**, com o lema `Bytes.fits`. Esta foi a maior lição de desempenho.
   - O padrão `if h : i.toNat + 8 ≤ a.size` (ou `a.size < USize.size`) compila para **comparações de bignum por acesso**: `USize.size` é `2^64`, que não cabe num escalar.
   - Agora a condição é `i + 8 ≤ a.usize ∧ i ≤ i + 8` (duas comparações de máquina), e `fits` prova a partir dela o `i.toNat + 8 ≤ a.size` que `ugetUInt64LE` exige.
   - Ganho: 1019 → 702 ms (USize) e mais ~10% (`fits`).
   - **Aviso à frente de memória:** `Tabulean.Word.W32/W64.read/write` ainda usam `a.size < USize.size` e pagam esse custo.
2. **Laços com cursores `USize` e combustível `Nat`.** Funções totais sem `termination_by` complicado, compiladas para laços C sem boxing. Ler antes de escrever evita cópias não exclusivas: o padrão `wr8 (wr8 b …) … (gb b …)` era quadrático.
3. **Decodificação direto no buffer final**: uma `Task` por coluna percorre as páginas em ordem. A descompressão é uma `Task` por página e o dicionário uma `Task` por row group. Strings vão em fragmentos por página, montados no fim.
   - **Tentativa rejeitada:** decodificar cada row group num buffer local, em paralelo, e concatenar no fim. Piorou: snappy Q1 em paralelo foi de 199 para 268 ms, e 1 thread de 174 para 197 ms. A cópia extra e as páginas novas custam mais que o paralelismo ganho.
4. **Política de UTF-8:**
   - O leitor **valida** BYTE_ARRAY/STRING: `ByteArray.validateUTF8` no buffer inteiro, mais a checagem de que nenhum valor começa num byte de continuação. Dado inválido vira erro, nunca resultado silenciosamente errado.
   - A denotação `StrBuf.load` é com perdas (U+FFFD por byte inválido) só para ser total.
5. **`StrBuf.build`**:
   - Offsets por somas prefixadas, mais uma conferência em runtime (`Utf8.allFin`). Assim `load_build` é um teorema sem hipóteses extras.
   - Se a conferência falha ou os bytes passam de 2³¹, `build` cai na forma `boxed`.
6. **Timestamps:** só `TIMESTAMP(MICROS)` vira `.timestamp`. MILLIS e NANOS são lidos como `int64` crus; o escritor grava `MICROS, isAdjustedToUTC=false`, como o pyarrow faz para timestamps sem fuso.
7. **Escritor:**
   - Todas as colunas são `OPTIONAL`, como o pyarrow faz com campos anuláveis.
   - Níveis de definição: um run RLE se a página não tem nulos; senão o **próprio bitmap Arrow** vira um run bit-packed, sem trabalho por linha. Por isso páginas e row groups têm múltiplos de 8 linhas.
   - Dicionário por column chunk: tenta construir até `maxDictBytes` (1 MiB); se não cabe, usa PLAIN no chunk inteiro (o pyarrow troca no meio do chunk).
   - Booleanos são sempre PLAIN.
   - Cada column chunk é uma `Task`. As páginas viram "pedaços" (`Pieces`), copiados uma única vez para o buffer final de tamanho exato.
   - Estatísticas: `min_value`/`max_value` com `column_orders = TypeDefinedOrder`; NaN ignorado; zeros gravados como −0.0 (min) e +0.0 (max), como recomenda a especificação; strings em ordem de bytes sem sinal.
8. **FFI:** não usei. A diferença restante está nos codecs, ~2–3× em relação ao C. O ganho possível com zlib/zstd em C seria de ~200 ms (1 thread) por arquivo, que não pareceu "enorme" diante do custo de perder o 100% Lean.
9. **Kernel provado do spike** (`../spike/Proven2.lean`): **não foi integrado**. Os kernels de `Kernels.lean` seguem a mesma ideia (sem `partial`, limites checados uma vez por acesso), mas sem as provas de "nunca fora dos limites" do spike. Portá-lo seria o próximo passo para o gather de dicionário de int32.

## Como reproduzir

Os comandos rodam a partir de `wt-io/`, com `PY` = o python do venv (sempre `-I`).

```bash
lake build taxi-read parquet-copy inflate-check snappy-check kern-prof parquet-check

# leitura: checksums Lean contra pyarrow (as linhas "rows=" e "col: nulls=" têm de ser iguais)
.lake/build/bin/taxi-read ../bench/data/yellow_tripdata_2023-01.parquet --reps 5 [--phases] [--cols]
$PY -I scripts/taxi_ref.py ../bench/data/yellow_tripdata_2023-01.parquet --reps 5   # checksums + tempos pyarrow/polars

# escrita do taxi, conferida por pyarrow/polars/duckdb (o ref vem do taxi_ref.py do original)
.lake/build/bin/taxi-read ../bench/data/yellow_tripdata_2023-01.parquet --reps 3 --write /tmp/w.parquet [--v2] [--plain] [--codec 0]
$PY -I scripts/check_written.py /tmp/w.parquet ref01.txt
$PY -I scripts/check_written.py --bench-write ../bench/data/yellow_tripdata_2023-01.parquet --reps 3

# casos de borda do escritor (0/1/7/8/9/1000/200003 linhas; nulos, NaN, ±0, inf, unicode,
# colunas só de nulos, alta cardinalidade, fixtures) × 6 combinações de opções = 72 casos
scripts/edge_matrix.sh $PY /tmp/pasta

# codecs e robustez
.lake/build/bin/inflate-check vetores/*.gz vetores/*.zst --corrupt 200
.lake/build/bin/snappy-check vetores/*
$PY -I scripts/fuzz_read.py <caminho absoluto de parquet-copy.exe> 400 arquivos.parquet...
```

## Robustez

- **Fuzz do leitor:** 400 arquivos mutados deram 232 lidos e 168 erros `Except`, com **0 pânicos, crashes ou travamentos**.
- **Mutações nos codecs** (`inflate-check --corrupt`): gzip detecta tudo via CRC e ISIZE.
- **ZSTD:** detecta com o checksum XXH64 quando ele existe. O zstd do Parquet normalmente vem sem checksum, e aí algumas mutações produzem saída diferente sem erro. O teste reporta esses casos à parte.
- **Encodings de outros escritores** (`Tests/parquet_encodings.py`): grava com o pyarrow, copia com `parquet-copy`, compara, e depois lê arquivos alterados. `python -I Tests/parquet_encodings.py .lake/build/bin/parquet-copy PASTA [N]`.

## Limitações

- **Leitura:**
  - Colunas aninhadas e REPEATED não são suportadas, nem LZ4/LZ4_RAW/BROTLI.
  - O leitor aceita PLAIN, dicionário, DELTA_BINARY_PACKED, BYTE_STREAM_SPLIT e, em texto, DELTA_LENGTH_BYTE_ARRAY e DELTA_BYTE_ARRAY (`Tabulean/IO/Delta.lean`). O escritor só grava PLAIN e dicionário. Nos dois encodings de texto, `checkTextRows_ok` prova que o que se lê é UTF-8 válido; que os valores são os do arquivo só foi testado, contra o pyarrow.
  - **Tipos** (`Leaf.dtype?`, lista de permissão). Uma coluna só é lida se o valor devolvido é o gravado. O resto é recusado com erro que diz a coluna e o tipo do arquivo, em todas as formas de leitura, e fica fora de `parquet_schema%`, com aviso. Vale a anotação nova (`LogicalType`); sem ela, a antiga (`ConvertedType`). Anotação desconhecida é recusada.

    | No arquivo | Lido como |
    |---|---|
    | BOOLEAN, INT32, INT64, FLOAT e DOUBLE sem anotação | `bool`, `int32`, `int64`, `float32`, `float64` |
    | inteiros de 8 e 16 bits, com ou sem sinal | `int32` |
    | TIMESTAMP em microssegundos | `timestamp` |
    | BYTE_ARRAY com STRING, ENUM ou JSON | `utf8` |
    | BYTE_ARRAY sem anotação | `utf8`, conferido: bytes que não são UTF-8 dão erro. Arquivos antigos gravam texto assim; o polars lê como binário, tipo que não existe aqui |
    | coluna sem tipo, só de nulos | o tipo físico, com tudo nulo |
    | `uint32`, `uint64`, DECIMAL, DATE, TIME, TIMESTAMP em ms ou ns, INT96, FIXED_LEN_BYTE_ARRAY (UUID, FLOAT16), BSON, INTERVAL | recusado |

  - **Fuso horário:** `timestamp` não tem fuso. Uma coluna marcada como UTC (`isAdjustedToUTC`) é lida como os instantes em UTC, sem aviso, e a marca se perde ao gravar de novo. O polars mostra essas colunas como `datetime[μs, UTC]`. `.dt.hour` e as outras contas dão a hora em UTC.
  - O leitor não confere o CRC das páginas: mutações em dados não comprimidos (ou zstd sem checksum) passam silenciosamente. É uma limitação do formato quando não há CRC.
- **Paralelismo no Q1 snappy** (199 ms contra 114 do pyarrow e 69 do polars): o paralelismo é por coluna (19 tarefas de decodificação). A hipótese principal é o custo de faltas de página e alocação de buffers grandes no Windows (cada leitura aloca ~1,4 GB); medir com um alocador que reaproveite buffers.
- **Escrita:**
  - Ainda não há dicionário para booleanos, nem fallback de dicionário no meio do chunk, estatísticas por página, page index (column/offset index), bloom filters, `ARROW:schema` em key_value_metadata nem gzip.
  - Uma coluna utf8 na forma `boxed` (rara) é convertida antes de escrever.
- **Compressor snappy:** ~2–4× mais lento que o C.

## Próximos passos

1. Conferir o CRC das páginas na leitura quando o campo existe (o escritor Lean já grava).
2. zstd: laço de sequências ainda ~2,5× o libzstd (ver “Codecs, 2ª rodada”). Inflate já empata com o zlib fora de timestamps.
3. Paralelismo dentro da coluna sem cópia extra (exige um buffer final compartilhado: estudar `ByteArray` com regiões disjuntas ou montagem por `copySlice` só onde vale).
4. Portar o kernel provado do spike para o gather de dicionário.
5. Escritor: gzip (compressor), fallback de dicionário por página, page index, metadados `ARROW:schema`.
6. Arrow IPC/Feather v2 (opcional da tarefa), **não feito**.

## Riscos de merge

- **`Tabulean/Column.lean`:**
  - `DType` ganhou três construtores no fim (`utf8 | float32 | timestamp`), com `Val`/`Store`, instâncias, `load`, `gather`, `canon` e `build`.
  - As provas `load_gather` e `load_build` incluem `StrBuf.load_build` no `simp`.
  - Todo `match` exaustivo sobre `DType` em outros módulos (frente de memória) precisa dos três casos novos.
- **`Tabulean/Ops.lean`:** `DType.le` ganhou os três casos.
- **Módulos novos:** `Tabulean/Utf8.lean` e `Tabulean/Timestamp.lean`, importados por `Column.lean`.
- **`Tabulean.lean`:** importa `Tabulean.IO.ParquetWrite`.
- **`lakefile.lean`:** novos executáveis (`inflate-check`, `taxi-read`, `kern-prof`, `snappy-check`, `parquet-copy`).
- **Fora do meu escopo:** `Buf`, `Bitmap`, `Word` e `DataFrame` não foram tocados.
