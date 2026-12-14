import Tabulean
open Tabulean

/-! Regressões: nomes de coluna repetidos, codecs do escritor e dicionário de strings sem
compressão. uso: regressoes [arquivo-com-coluna-a-repetida.parquet] -/

def ints (xs : List (Option Int)) (h : xs.length * 8 < USize.size := by frame_small) : Column .int64 xs.length :=
  Column.ofFn xs.length (fun i => xs[i].map Int64.ofInt) h

abbrev L : Schema := [("id", .int64), ("v", .int64)]
abbrev R : Schema := [("id", .int64), ("v", .int64), ("w", .int64)]

def l : DataFrame L :=
  { nrows := 3, cols := .cons "id" (ints [some 1, some 2, some 3]) (.cons "v" (ints [some 10, some 20, some 30]) .nil),
    small := by frame_small }
def r : DataFrame R :=
  { nrows := 2, small := by frame_small,
    cols := .cons "id" (ints [some 1, some 2]) (.cons "v" (ints [some 77, some 88]) (.cons "w" (ints [some 5, some 6]) .nil)) }

/-! ## O schema do `join`, conferido na compilação -/

-- o nome com sufixo é o literal esperado (igual por definição)
example : DataFrame [("id", .int64), ("v", .int64), ("v_right", .int64), ("w", .int64)] := l.join r "id"

-- e as expressões o encontram
def soma := (l.join r "id").withColumns sel![s := col "v" + col "v_right"]

/-- error: coluna "v_rigth" não existe no schema.
Colunas disponíveis: [id, v, v_right, w]
Você quis dizer "v_right"? -/
#guard_msgs (error, substring := true) in
example := (l.join r "id").filterE (col "v_rigth" >. 5)

-- sufixo que colide de novo: não compila (polars: DuplicateError)
/-- error: join: o resultado teria nomes de coluna repetidos, mesmo com o sufixo `_right`. -/
#guard_msgs (error, substring := true) in
example := l.join (r.rename "w" "v_right") "id"

/-- error: join: o resultado teria nomes de coluna repetidos, mesmo com o sufixo `_right`. -/
#guard_msgs (error, substring := true) in
example (a : DataFrame [("id", .int64), ("v", .int64), ("v_right", .int64)]) := a.join r "id"

/-- Rodapé que diz ter 5 linhas, num arquivo sem nenhum row group. -/
def semRowGroup : ByteArray :=
  let c : Parquet.RawCol := { name := "x", t := .int64, valid := none, vals := .fixed 8 .empty }
  let fmd := Thrift.W.encode (.struct (Parquet.fileMetaFields #[c] 5 #[]))
  Parquet.assemble #[] fmd (4 + fmd.size + 8)
/-- Um arquivo com uma coluna de texto `s`: uma página de `n` linhas, todas com o único valor do dicionário, de `len` bytes. -/
def textoRepetido (n len : Nat) : ByteArray :=
  let o : Parquet.WriteOpts := {}
  let dic := IO.wr32 (ByteArray.replicate 4 0) 0 len.toUInt32 ++ ByteArray.replicate len 120
  let (p1, u1) := Parquet.page o 2 dic.size #[Parquet.compressBody o.codec dic] (7, .struct #[(1, .i32 1), (2, .i32 0)])
  let vals := ByteArray.empty.push 1 ++ IO.E.hybrid (ByteArray.replicate (4 * n) 0) 0 n 1
  let (p2, u2) := Parquet.dataPage o n 0 8 (IO.E.defLevels none 0 n n) vals
  let ch : Parquet.ChunkOut :=
    { pieces := p1 ++ p2, size := Parquet.Pieces.size (p1 ++ p2), dictLen := some (Parquet.Pieces.size p1), numValues := n
      usize := u1 + u2, encodings := #[0, 3, 8], stats := Parquet.statsW 0 none }
  let c : Parquet.RawCol := { name := "s", t := .utf8, valid := none, vals := .str .empty .empty }
  let (rgs, pos) := Parquet.groupMetas #[c] o.codec [((0, n), #[ch])] 0 4 #[]
  let fmd := Thrift.W.encode (.struct (Parquet.fileMetaFields #[c] n rgs))
  Parquet.assemble #[#[ch]] fmd (pos + fmd.size + 8)

/-! ## Execução -/

/-- 7, 5, 3, 1, 2, 3, 4, 5, 900 e -40 em DELTA_BINARY_PACKED, gravados pelo pyarrow: um minibloco de 64 valores de 11 bits. -/
def deltaPyarrow : ByteArray :=
  ⟨#[128, 2, 4, 10, 14, 215, 14, 11, 0, 0, 0, 170, 83, 157, 234, 90, 215, 186, 214, 181, 110, 229]⟩ ++ ByteArray.replicate 77 0

/-- "abc", "abcd", "ab", "", "漢字" e "漢字漢", do pyarrow, em DELTA_LENGTH_BYTE_ARRAY e DELTA_BYTE_ARRAY. -/
def textoTamanhos : ByteArray := ⟨#[128, 1, 4, 6, 6, 3, 4, 0, 0, 0, 3, 128, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  97, 98, 99, 97, 98, 99, 100, 97, 98, 230, 188, 162, 229, 173, 151, 230, 188, 162, 229, 173, 151, 230, 188, 162]⟩
def textoPrefixos : ByteArray := ⟨#[128, 1, 4, 6, 0, 3, 4, 0, 0, 0, 21, 32, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  128, 1, 4, 6, 6, 5, 4, 0, 0, 0, 33, 147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 98, 99, 100, 230, 188, 162, 229, 173, 151, 230, 188, 162]⟩

def rows {σ : Schema} (df : DataFrame σ) : List (List String) := df.toRows.map Row.toStrings

def check (nome : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "ok    " else "FALHOU"} {nome}"
  return ok

def isError {α : Type} (parte : String) : Except String α → Bool
  | .error e => (e.splitOn parte).length > 1
  | .ok _ => false

def main (args : List String) : IO UInt32 := do
  let mut ok := true
  let inner := l.join r "id"
  let left := l.join r "id" (how := .left)
  -- valores conferidos com o polars 2.2.0
  ok := (← check "inner join" (rows inner == [["1", "10", "77", "5"], ["2", "20", "88", "6"]])) && ok
  ok := (← check "left join" (rows left ==
    [["1", "10", "77", "5"], ["2", "20", "88", "6"], ["3", "30", "null", "null"]])) && ok
  ok := (← check "nomes" (left.cols.names == ["id", "v", "v_right", "w"])) && ok
  ok := (← check "coluna v_right em expressão" ((rows soma).map (·.getLast?) == [some "87", some "108"])) && ok
  for c in [Parquet.Codec.uncompressed, .snappy, .zstd] do
    for v2 in [false, true] do
      let back := do Parquet.readBytes [("id", .int64), ("v", .int64), ("v_right", .int64), ("w", .int64)]
                       (← Parquet.writeBytes left { codec := c, pageV2 := v2 })
      ok := (← check s!"ida e volta do join, {repr c}, v2={v2}"
        (match back with | .ok d => rows d == rows left | .error _ => false)) && ok
  -- operações de baixo nível ainda podem repetir nomes: gravar é erro, não perda de dados
  let dup := l.withColumn "v" (l.col "id")
  ok := (← check "gravar nomes repetidos é erro" (isError "repetidos: v;" (Parquet.writeBytes dup))) && ok
  -- Dicionário de strings sem compressão: o leitor validava como UTF-8 também os bytes do arquivo
  -- que vêm depois do dicionário. Tamanhos e textos variados mudam esses bytes.
  let mut ruins := 0
  for k in [1:200] do
    if h : k * 8 < USize.size then
      let d : DataFrame [("s", .utf8)] :=
        { nrows := k, small := h, cols := .cons "s" (Column.ofFn k (fun i => some s!"{i.val % 5}{k % 7}") h) .nil }
      match (do Parquet.readBytes [("s", .utf8)] (← Parquet.writeBytes d { codec := .uncompressed })) with
      | .ok d2 => if rows d2 != rows d then ruins := ruins + 1
      | .error _ => ruins := ruins + 1
  ok := (← check s!"dicionário de strings sem compressão ({ruins} falhas em 199)" (ruins == 0)) && ok
  -- `orBits` copiava bits além dos `c` pedidos: colunas booleanas com página ou row group de
  -- tamanho não múltiplo de 8 voltavam com valores errados, sem erro.
  let mut ruinsB := 0
  let src : ByteArray := ⟨#[0xA5, 0xFF, 0x3C, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]⟩
  for row in [0:20] do
    for c in [0:28] do
      let out := Tabulean.IO.K.orBits src 0 (ByteArray.replicate 12 0) row c
      for i in [0:88] do
        let quer := row ≤ i && i < row + c && Tabulean.IO.K.bitAt src (i - row)
        if Tabulean.IO.K.bitAt out i != quer then ruinsB := ruinsB + 1
  ok := (← check s!"orBits copia só os bits pedidos ({ruinsB} bits errados)" (ruinsB == 0)) && ok
  -- O total de linhas do rodapé não era comparado com a soma dos row groups: aqui vinham 5 zeros, sem erro.
  ok := (← check "rodapé com total de linhas errado é erro"
    (isError "rodapé inconsistente" (Parquet.readBytes [("x", .int64)] semRowGroup))) && ok
  -- Uma página de texto com 4 GiB ou mais dava a volta nos offsets de 32 bits: linhas vazias, sem erro.
  -- Com dicionário, um arquivo de 3 KB chega lá (70.000 linhas de 64 KiB).
  ok := (← check "texto repetido, dentro do limite" (match Parquet.readBytes [("s", .utf8)] (textoRepetido 100 1000) with
    | .ok d => d.nrows == 100 && (rows d).all (· == ["".pushn 'x' 1000])
    | .error _ => false)) && ok
  ok := (← check "página de texto com mais de 4 GiB é erro"
    (isError "mais de 2 GiB" (Parquet.readBytes [("s", .utf8)] (textoRepetido 70000 65536)))) && ok
  ok := (← check "o mesmo, lendo por row group"
    (isError "mais de 2 GiB" (Parquet.readChunksBytes [("s", .utf8)] (textoRepetido 70000 65536)))) && ok
  -- DELTA_BINARY_PACKED: os valores do pyarrow e, com a página cortada em qualquer ponto, os mesmos valores ou um erro
  let quer : List Int := [7, 5, 3, 1, 2, 3, 4, 5, 900, -40]
  let delta (stop n w : Nat) : Except String (List Int) := (Tabulean.IO.K.deltaInts deltaPyarrow 0 stop n w).map fun v =>
    (List.range n).map fun i =>
      if w == 8 then (Tabulean.IO.rd64 v.1 (8 * i)).toInt64.toInt else (Tabulean.IO.rd32 v.1 (4 * i)).toInt32.toInt
  for w in [4, 8] do
    ok := (← check s!"DELTA_BINARY_PACKED, {w} bytes" (match delta 99 10 w with | .ok v => v == quer | .error _ => false)) && ok
    -- sete bytes de cabeçalho, quatro larguras e 13 bytes para nove diferenças de 11 bits
    ok := (← check s!"DELTA_BINARY_PACKED cortado, {w} bytes" ((List.range 100).all fun k => match delta k 10 w with
      | .ok v => k ≥ 24 && v == quer
      | .error e => k < 24 && (e.splitOn "truncada").length > 1)) && ok
  ok := (← check "DELTA_BINARY_PACKED com outro número de valores" (isError "eram esperados 9" (delta 99 9 8))) && ok
  -- BYTE_STREAM_SPLIT contra a definição: o byte `j` do valor `i` está em `j * n + i`
  let mut ruinsS := 0
  for w in [4, 8] do
    for n in [0:70] do
      let pagina : ByteArray := ⟨(Array.range (n * w + 3)).map fun i => (i * 167 + i / 256 + 3).toUInt8⟩
      match Tabulean.IO.K.unsplit pagina 3 (n * w + 3) n w with
      | .ok v => if v.size != n * w || !(List.range (n * w)).all fun k =>
          Tabulean.IO.gb v k == Tabulean.IO.gb pagina (3 + k % w * n + k / w) then ruinsS := ruinsS + 1
      | .error _ => ruinsS := ruinsS + 1
      if !(List.range (n * w)).all fun k => isError "truncada" (Tabulean.IO.K.unsplit pagina 3 (3 + k) n w) then ruinsS := ruinsS + 1
  ok := (← check s!"BYTE_STREAM_SPLIT, inteiro e cortado ({ruinsS} falhas em 140)" (ruinsS == 0)) && ok
  for (nome, pre, pagina) in [("DELTA_LENGTH_BYTE_ARRAY", false, textoTamanhos), ("DELTA_BYTE_ARRAY", true, textoPrefixos)] do
    let texto (stop : Nat) := (Tabulean.IO.K.deltaText pre pagina 0 stop 6).map fun t =>
      ((List.range 6).map fun i => (Tabulean.IO.rd32 t.1 (4 * i)).toNat, String.fromUTF8? t.2)
    ok := (← check nome (match texto pagina.size with
      | .ok t => t == ([3, 4, 2, 0, 6, 9], some "abcabcdab漢字漢字漢")
      | .error _ => false)) && ok
    ok := (← check s!"{nome} cortado" ((List.range pagina.size).all fun k => isError "truncada" (texto k))) && ok
  -- arquivo de outra ferramenta com a coluna `a` repetida
  if let some p := args.head? then
    let bs ← IO.FS.readBinFile p
    ok := (← check "ler coluna ambígua é erro" (isError "mais de uma vez" (Parquet.readBytes [("a", .int64)] bs))) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
