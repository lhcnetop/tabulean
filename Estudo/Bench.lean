import Estudo.Colunas
open Tabulean DataFrame Estudo

/-! Medições do estudo de colunas. `LEAN_NUM_THREADS` limita as tarefas. Linhas `nome;ms;linhas;soma`.

  estudo-colunas dic PASTA 1k REPS          texto simples contra dicionário, com as mesmas contas
  estudo-colunas escolha ARQUIVO…           o que a leitura escolheria, por row group, e a amostra
  estudo-colunas ler ARQUIVO MODO REPS      contiguo | blocos | junta
  estudo-colunas acesso REPS                acesso aleatório contíguo e em blocos
  estudo-colunas fluxo ARQUIVO REPS         agregar lendo tudo ou um row group por vez
  estudo-colunas pula PASTA REPS            `join` pulando row groups pelo mínimo e máximo das chaves
  estudo-colunas metadados PASTA REPS       custo de calcular cada metadado e de viver sem ele
  estudo-colunas larguras REPS              códigos de 8, 16 e 32 bits

Com `MEM=operação`, faz só ela, uma vez, com o protocolo de memória de `bench_mem.py` (`pronto`, `fim`). -/

def ok {α : Type} (x : Except String α) : IO α := IO.ofExcept x

@[noinline, nospecialize] def medir {α : Type} (nome : String) (reps : Nat) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit := do
  let mut melhor := 0
  let mut r : Nat × Float := (0, 0)
  -- medição de memória: só a operação pedida, uma vez, com o protocolo de `scripts/bench_mem.py`
  if let some so ← IO.getEnv "MEM" then
    unless so == nome do return
    IO.println s!"pronto;{nome};{← IO.Process.getPID}"; (← IO.getStdout).flush
    let _ ← (← IO.getStdin).getLine
    -- as entradas (`f`) e o resultado ficam vivos até a segunda espera
    let vivos ← IO.mkRef (none : Option ((Nat → α) × α))
    let x := f 0
    r := resumo x
    vivos.set (some (f, x))
    IO.println s!"fim;{nome};{r.1};{r.2}"; (← IO.getStdout).flush
    let _ ← (← IO.getStdin).getLine
    vivos.set none
    IO.Process.exit 0
  for k in [0:reps] do
    let a ← IO.monoNanosNow
    let x := f k
    if (resumo x).1 == 123456789 then IO.println ""
    let b ← IO.monoNanosNow
    melhor := if k == 0 then b - a else min melhor (b - a)
    r := resumo x
  IO.println s!"{nome};{melhor.toFloat / 1e6};{r.1};{r.2}"
  (← IO.getStdout).flush

/-- Como `medir`, para resultados que podem falhar. -/
def medirE {α : Type} (nome : String) (reps : Nat) (f : Nat → Except String α) (resumo : α → Nat × Float) : IO Unit :=
  medir nome reps f fun | .ok x => resumo x | .error e => dbgTrace e fun _ => (0, 0)

def somaF {σ : Schema} (nm : String) [HasCol σ nm .float64] (df : DataFrame σ) : Nat × Float := (df.nrows, (df.col nm).sumF64 16)
def somaI {σ : Schema} (nm : String) [HasCol σ nm .int64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, Float.ofInt ((df.col nm).sumI64 16).toInt)

abbrev P : Schema := [("s", .utf8), ("v", .float64)]
abbrev C : Schema := [("s", .int32), ("v", .float64)]
abbrev Dim : Schema := [("s", .utf8), ("w", .float64)]
abbrev DimC : Schema := [("s", .int32), ("w", .float64)]

def quadro2 {a b : DType} {n : Nat} (x y : String) (c : Column a n) (d : Column b n) : Except String (DataFrame [(x, a), (y, b)]) :=
  if h : n * 8 < USize.size then .ok ⟨n, .cons x c (.cons y d .nil), h⟩ else .error "grande demais"
def quadro1 {a : DType} {n : Nat} (x : String) (c : Column a n) : Except String (DataFrame [(x, a)]) :=
  if h : n * 8 < USize.size then .ok ⟨n, .cons x c .nil, h⟩ else .error "grande demais"

def bytesTxt {n : Nat} (c : Column .utf8 n) : Nat := let s : StrBuf n := c.data; s.data.size + s.offsets.bytes.size

/-- Uma coluna calculada no dicionário, levada às linhas pelos códigos. -/
def leva {n : Nat} {t : DType} {d : Nat} (codes : Column .int32 n) (x : Column t d) : Except String (Column t n) :=
  if h : 0 < d ∧ n * 8 < USize.size then
    let c : Buf UInt32 n := codes.data
    .ok (x.gatherT (fun i => let k := (c.get i).toNat; if hk : k < d then ⟨k, hk⟩ else ⟨0, h.1⟩) h.2 16)
  else .error "dicionário vazio"

def filtraDict (dc : (n : Nat) × DictCol n) (cf : DataFrame C) (p : Expr [("s", .utf8)] .bool) : Except String (DataFrame C) := do
  let q ← quadro1 "s" dc.2.dict
  let m := (q.select sel![s := p]).col "s"
  let c ← quadro1 "s" dc.2.codes
  let mask ← leva (c.col "s") m
  if h : c.nrows = cf.nrows then pure (cf.filterMaskT (h ▸ mask) 16) else throw "linhas"

/-- As linhas `ix`, pelo kernel paralelo da biblioteca. -/
@[noinline] def embaralha {σ : Schema} (df : DataFrame σ) (ix : ByteArray) : DataFrame σ :=
  df.takeFn (m := df.nrows) (fun j => let k := (Raw.rd32 ix (USize.ofNat j.val)).toNat
    if h : k < df.nrows then ⟨k, h⟩ else j) df.small 16

/-- Agrupa cada bloco com os códigos dele e junta pelos códigos globais: os códigos das linhas não são reescritos. -/
def agrupaBlocos (bl : Array Bloco) (vs : Array (DataFrame [("v", .float64)])) : Except String (DataFrame [("s", .utf8), ("soma", .float64)]) := do
  let g ← mapaGlobal bl
  let ts ← (bl.toList.zip (vs.toList.zip g.2.2.2.toList)).mapM fun (b, v, ini) => do
    let f ← quadro2 "s" "v" (← col32 v.nrows b.codes) (v.col "v")
    pure (Task.spawn fun _ => (do
      let r := (f.groupBy ["s"]).agg aggs![v := (col "v").sum]
      let c : Buf UInt32 r.nrows := (r.col "s").data
      quadro2 "s" "v" (← col32 r.nrows (remap g.2.2.1 c.bytes ini.toUSize 0 (Raw.zeros32 r.nrows) r.nrows)) (r.col "v") : Except String (DataFrame C)))
  let r := ((DataFrame.concat (← ts.mapM (·.get))).groupBy ["s"]).agg aggs![soma := (col "v").sum]
  let c : Buf UInt32 r.nrows := (r.col "s").data
  quadro2 "s" "soma" (← pega g.2.1 c.bytes r.nrows 16) (r.col "soma")

def dic (pasta nome : String) (reps : Nat) : IO Unit := do
  let arq := fun suf => s!"{pasta}/s_{nome}_{suf}.parquet"
  let bs ← IO.FS.readBinFile (arq "dic")
  let bsSem ← IO.FS.readBinFile (arq "sem")
  let umaCol : Schema := [("s", .utf8)]
  let linhas := fun (d : DataFrame [("s", .utf8)]) => (d.nrows, (0 : Float))
  -- leitura da coluna de texto
  medirE "le_texto_de_dic" reps (fun k => if k == 99 then .error "" else Parquet.readBytes umaCol bs) linhas
  medirE "le_texto_de_plain" reps (fun k => if k == 99 then .error "" else Parquet.readBytes umaCol bsSem) linhas
  medirE "le_codigos_blocos" reps (fun k => if k == 99 then .error "" else readDict bs "s" true) (fun b => (b.size, 0))
  let bl ← ok (readDict bs "s" true)
  let n := bl.foldl (· + ·.rows) 0
  medirE "unifica_mapa" reps (fun k => if k == 99 then .error "" else mapaGlobal bl) (fun g => (g.1, 0))
  medirE "decide" reps (fun k => if k == 99 then .error "" else usaDictArquivo n (bl.map (·.dict))) (fun b => (if b then 1 else 0, 0))
  let g ← ok (mapaGlobal bl)
  medirE "unifica_reescreve" reps (fun k => if k == 99 then .error "" else unifica bl n g) (fun c => (c.d, 0))
  let dc ← ok (unifica bl n g)
  let df ← ok (Parquet.readBytes P bs)
  let v := df.col "v"
  let s := df.col "s"
  let dim ← Parquet.read Dim s!"{pasta}/d_{nome}.parquet"
  if hn : n = df.nrows then
    let codes : Column .int32 df.nrows := hn ▸ dc.codes
    let cf ← ok (quadro2 "s" "v" codes v)
    let dcs : (n : Nat) × DictCol n := ⟨df.nrows, { codes, dict := dc.dict }⟩
    IO.println s!"mem_texto;{bytesTxt s};0;0"
    IO.println s!"mem_dic;{n * 4 + bytesTxt dc.dict};{dc.d};0"
    -- texto simples para dicionário
    medir "codifica_1t" (min reps 2) (fun k => encode (n := df.nrows) s.data (df.nrows - k / 99)) (fun e => (e.count, 0))
    let cs ← ok (Parquet.readChunksBytes umaCol bsSem)
    let pcs := cs.toList.map fun c => (⟨c.nrows, c.col "s"⟩ : (n : Nat) × Column .utf8 n)
    medirE "codifica_blocos" (min reps 3) (fun k => do let b ← codificaBlocos (if k == 99 then [] else pcs); unifica b n (← mapaGlobal b)) (fun c => (c.d, 0))
    medir "codifica_limite_n8" (min reps 2) (fun k => encode (n := df.nrows) s.data (df.nrows / 8 - k / 99)) (fun e => (e.count, 0))
    medir "amostra" reps (fun k => estima (n := df.nrows) s.data (16384 - k / 99)) (fun e => (e, 0))
    medirE "decodifica" reps (fun k => if k == 99 then .error "" else pega dc.dict (codes.data : Buf UInt32 df.nrows).bytes df.nrows 16) (fun c => (bytesTxt c, 0))
    -- agrupar
    medir "t_group_by" reps (fun _ => (df.groupBy ["s"]).agg aggs![soma := (col "v").sum]) (somaF "soma")
    medirE "d_group_by" reps (fun _ => do
      let r := (cf.groupBy ["s"]).agg aggs![soma := (col "v").sum]
      let t ← pega dc.dict (r.col "s" |>.data : Buf UInt32 r.nrows).bytes r.nrows 16
      quadro2 "s" "soma" t (r.col "soma")) (somaF "soma")
    let vs ← ok (Parquet.readChunksBytes [("v", .float64)] bs)
    medirE "b_group_by_com_mapa" reps (fun k => if k == 99 then .error "" else agrupaBlocos bl vs) (somaF "soma")
    -- filtrar pelo texto, e pelo número levando o texto junto
    let alvo : String := ((df.slice 12345 1).toRows.head?.bind (fun r => r.1)).getD ""
    medir "t_filtro_igual" reps (fun _ => df.filterE (col "s" ==. lit alvo)) (somaF "v")
    medirE "d_filtro_igual" reps (fun _ => filtraDict dcs cf (col "s" ==. lit alvo)) (somaF "v")
    medir "t_filtro_contains" reps (fun _ => df.filterE ((col "s").str.contains "77")) (somaF "v")
    medirE "d_filtro_contains" reps (fun _ => filtraDict dcs cf ((col "s").str.contains "77")) (somaF "v")
    medir "t_filtro_num" reps (fun _ => df.filterE (col "v" >. 0.5)) (somaF "v")
    medir "d_filtro_num" reps (fun _ => cf.filterE (col "v" >. 0.5)) (somaF "v")
    -- funções de texto
    medir "t_maiuscula" reps (fun _ => df.select sel![s := (col "s").str.toUppercase]) (fun d => (d.nrows, 0))
    let dq ← ok (quadro1 "s" dc.dict)
    medir "d_maiuscula" reps (fun _ => dq.select sel![s := (col "s").str.toUppercase]) (fun d => (df.nrows + d.nrows / 1000000000, 0))
    medir "t_len" reps (fun _ => df.select sel![k := (col "s").str.lenChars]) (somaI "k")
    medirE "d_len" reps (fun _ => do quadro1 "k" (← leva codes ((dq.select sel![k := (col "s").str.lenChars]).col "k"))) (somaI "k")
    -- join com a tabela das chaves
    medir "t_join" (min reps 3) (fun _ => df.join dim "s") (somaF "w")
    medirE "d_join" (min reps 3) (fun _ => do
      let e := encode (n := dc.d) dc.dict.data
      let k ← col32 dim.nrows (lookup (n := dc.d) dc.dict.data e (m := dim.nrows) (dim.col "s").data 16)
      let dimC ← quadro2 "s" "w" k (dim.col "w")
      pure (cf.join dimC "s")) (somaF "w")
    -- ordenar pelo texto: o dicionário ordenado dá a posição de cada código
    medir "t_sort" (min reps 3) (fun _ => df.sort [asc (col "s")]) (fun d => (d.nrows, (somaF "v" (d.head' 1000000)).2))
    medirE "d_sort" (min reps 3) (fun _ => do
      let ids ← col32 dc.d ((List.range dc.d).foldl (fun b i => Raw.wr32 b i.toUSize i.toUInt32) (Raw.zeros32 dc.d))
      let o := (← quadro2 "s" "i" dc.dict ids).sort [asc (col "s")]
      let ordem := (o.col "i" |>.data : Buf UInt32 o.nrows).bytes
      let pos ← col32 dc.d ((List.range dc.d).foldl (fun b i => Raw.wr32 b (Raw.rd32 ordem i.toUSize).toUSize i.toUInt32) (Raw.zeros32 dc.d))
      pure ((← quadro2 "s" "v" (← leva codes pos) v).sort [asc (col "s")])) (fun d => (d.nrows, (somaF "v" (d.head' 1000000)).2))
    let ix := (List.range n).foldl (fun b i => Raw.wr32 b i.toUSize ((fin i.toUInt64) % n.toUInt64).toUInt32) (Raw.zeros32 n)
    medir "t_take" reps (fun k => embaralha df (if k == 99 then .empty else ix)) (somaF "v")
    medir "d_take" reps (fun k => embaralha cf (if k == 99 then .empty else ix)) (somaF "v")
  else throw (IO.userError "linhas")

open Parquet in
def escolha (arqs : List String) : IO Unit := do
  for a in arqs do
    let bs ← IO.FS.readBinFile a
    let fm ← ok (readFooter bs)
    for l in fm.leaves do
      if l.dtype? == some .utf8 then
        let mut sim := 0
        let mut dns : Array Nat := #[]
        let mut plain := 0
        let t0 ← IO.monoNanosNow
        for (rows, cms) in fm.rowGroups do
          if let some cm := cms.find? (·.name == l.name) then
            let ch ← ok (scanChunk bs cm 0 rows)
            if usaDict ch rows then sim := sim + 1
            if !(ch.pages.all fun p => p.enc == 2 || p.enc == 8) then plain := plain + 1
            dns := dns.push ((ch.dict.map (·.n)).getD 0)
        let t1 ← IO.monoNanosNow
        let junto ← if plain > 0 then pure "não (PLAIN)" else do
          let bl ← ok (readDict bs l.name true)
          let a ← IO.monoNanosNow
          let r ← ok (usaDictArquivo fm.numRows (bl.map (·.dict)))
          let b ← IO.monoNanosNow
          pure s!"{if r then "sim" else "não"} ({(b - a) / 1000} us)"
        let nome := (System.FilePath.mk a).fileName.getD a
        IO.println s!"{nome};{l.name};grupos={fm.rowGroups.size};linhas={fm.numRows};dicionario_em={sim};com_paginas_plain={plain};valores_max={dns.foldl max 0};arquivo={junto};us={(t1 - t0) / 1000}"

open Parquet in
def ler (arq modo : String) (reps : Nat) : IO Unit := do
  let bs ← IO.FS.readBinFile arq
  let fm ← ok (readFooter bs)
  let σ : Schema := fm.leaves.toList.filterMap fun l => l.dtype?.map (l.name, ·)
  let nome := s!"{modo}"
  match modo with
  | "contiguo" => medirE nome reps (fun k => if k == 99 then .error "" else readBytes σ bs) (fun d => (d.nrows, 0))
  | "blocos" => medirE nome reps (fun k => if k == 99 then .error "" else readChunksBytes σ bs) (fun d => (d.foldl (· + ·.nrows) 0, 0))
  | "junta" => medirE nome reps (fun k => if k == 99 then .error "" else (readChunksBytes σ bs).map fun d => DataFrame.concat d.toList) (fun d => (d.nrows, 0))
  | _ => IO.println s!"base;0;{σ.length};0"

def acesso (reps : Nat) : IO Unit := do
  let n := 10485760   -- 10 blocos de 2^20
  let B := 1048576
  let nb := n / B
  let a := (List.range n).foldl (fun b i => Raw.wr64 b i.toUSize (fin i.toUInt64)) (Raw.zeros64 n)
  let bl := Array.ofFn (n := nb) fun b => a.extract (b.val * B * 8) ((b.val + 1) * B * 8)
  -- blocos de tamanhos diferentes, de 2^16 linhas ou mais: 700 mil, 1,4 milhão, …
  let tam := fun k => if k % 2 == 0 then 700000 else 1397152
  let ini := Id.run do
    let mut s := #[0]
    let mut k := 0
    while s.back! < n do
      s := s.push (min n (s.back! + tam k)); k := k + 1
    return s
  let blV := Array.ofFn (n := ini.size - 1) fun b => a.extract (ini[b.val]! * 8) (ini[b.val + 1]! * 8)
  let iniB := (ini ++ #[n, n]).zipIdx.foldl (fun b (x, i) => Raw.wr32 b i.toUSize (if i ≥ ini.size - 1 then 0xFFFFFFFF else x.toUInt32)) (Raw.zeros32 (ini.size + 2))
  let tab := (List.range (n / 65536 + 1)).foldl (fun b q =>
    Raw.wr32 b q.toUSize ((ini.toList.countP (· ≤ q * 65536)) - 1).toUInt32) (Raw.zeros32 (n / 65536 + 1))
  let oo := (List.range (n + 1)).foldl (fun b i => Raw.wr32 b i.toUSize (12 * i).toUInt32) (Raw.zeros32 (n + 1))
  let oo8 := (List.range (n + 1)).foldl (fun b i => Raw.wr64 b i.toUSize (12 * i).toUInt64) (Raw.zeros64 (n + 1))
  let dados := ((List.range (n * 12 / 8)).foldl (fun b i => Raw.wr64 b i.toUSize (fin i.toUInt64)) (Raw.zeros64 (n * 12 / 8 + 2)))
  let offsB := Array.ofFn (n := nb) fun _ => oo.extract 0 ((B + 1) * 4)
  let dadosB := Array.ofFn (n := nb) fun b => dados.extract (b.val * B * 12) ((b.val + 1) * B * 12 + 16)
  let T := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 16
  -- partes em `T` tarefas, sem juntar: numa coluna em blocos o resultado também fica em blocos
  let partes := fun (m w : Nat) (f : Nat → Nat → ByteArray) =>
    let c := (m + T - 1) / T
    let ts := (List.range T).map fun t => Task.spawn fun _ => f (t * c) (min c (m - t * c))
    ts.foldl (fun (k, s) t => (k + t.get.size / w, s + (Raw.rd64 t.get 7).toNat.toFloat)) (0, (0 : Float))
  for (nm, m, ordenado) in [("aleatorio_10M", n, false), ("aleatorio_1M", n / 10, false), ("crescente_1M", n / 10, true)] do
    let ix := (List.range m).foldl (fun b i => Raw.wr32 b i.toUSize (if ordenado then (i * 10 + i % 7).toUInt32
      else ((fin i.toUInt64) % n.toUInt64).toUInt32)) (Raw.zeros32 m)
    medir s!"{nm};contiguo" reps (fun k => partes (m - k / 99) 8 fun o l => takeC a ix o.toUSize 0 (Raw.zeros64 l) l) id
    medir s!"{nm};blocos_iguais" reps (fun k => partes (m - k / 99) 8 fun o l => takeU bl ix o.toUSize 0 (Raw.zeros64 l) l) id
    medir s!"{nm};blocos_quaisquer" reps (fun k => partes (m - k / 99) 8 fun o l => takeV blV iniB tab ix o.toUSize 0 (Raw.zeros64 l) l) id
    medir s!"{nm};codigos_contiguo" reps (fun k => partes (m - k / 99) 4 fun o l => take4 oo ix o.toUSize 0 (Raw.zeros32 l) l) (fun x => (x.1, 0))
    let txt := fun (o : Nat) (l : Nat) (f : ByteArray → ByteArray → ByteArray × ByteArray) => let r := f (ByteArray.replicate (l * 12 + 16) 0) (Raw.zeros32 (l + 1)); if r.2.size == 1 + o * 0 then r.2 else r.1
    medir s!"{nm};texto_contiguo_32" reps (fun k => partes (m - k / 99) 12 fun o l => txt o l fun x y => takeTxt false oo dados ix o.toUSize 0 0 x y l) id
    medir s!"{nm};texto_contiguo_64" reps (fun k => partes (m - k / 99) 12 fun o l => txt o l fun x y => takeTxt true oo8 dados ix o.toUSize 0 0 x y l) id
    medir s!"{nm};texto_blocos_32" reps (fun k => partes (m - k / 99) 12 fun o l => txt o l fun x y => takeTxtU offsB dadosB ix o.toUSize 0 0 x y l) id

/-- Soma de `v` por `s`, do arquivo ao resultado: lendo tudo antes, ou um row group por vez, que é descartado em seguida. -/
def fluxo (arq : String) (reps : Nat) : IO Unit := do
  let bs ← IO.FS.readBinFile arq
  let soma := fun (d : DataFrame P) => (d.groupBy ["s"]).agg aggs![v := (col "v").sum]
  let fim := fun (ds : List (DataFrame P)) => ((DataFrame.concat ds).groupBy ["s"]).agg aggs![soma := (col "v").sum]
  medirE "fluxo_inteiro" reps (fun k => if k == 99 then .error "" else do pure ((( ← Parquet.readBytes P bs).groupBy ["s"]).agg aggs![soma := (col "v").sum])) (somaF "soma")
  medirE "fluxo_blocos" reps (fun k => if k == 99 then .error "" else do
    let fm ← Parquet.readFooter bs
    let mut ps : List (DataFrame P) := []
    for rg in fm.rowGroups do
      for d in ← Parquet.readGroups P bs fm [rg] true do ps := soma d :: ps
    pure (fim ps.reverse)) (somaF "soma")
  medirE "fluxo_blocos_codigos" reps (fun k => if k == 99 then .error "" else do
    let fm ← Parquet.readFooter bs
    let mut ps : List (DataFrame P) := []
    for rg in fm.rowGroups do
      for b in ← readDictFm bs { fm with rowGroups := #[rg] } "s" true do
        for v in ← Parquet.readGroups [("v", .float64)] bs fm [rg] true do
          let r := ((← quadro2 "s" "v" (← col32 v.nrows b.codes) (v.col "v")).groupBy ["s"]).agg aggs![v := (col "v").sum]
          let c : Buf UInt32 r.nrows := (r.col "s").data
          ps := (← quadro2 "s" "v" (← pega (← colTxt b.dict) c.bytes r.nrows 16) (r.col "v")) :: ps
    pure (fim ps.reverse)) (somaF "soma")

abbrev Fato : Schema := [("k", .int64), ("s", .utf8), ("v", .float64)]
abbrev DimK : Schema := [("k", .int64), ("w", .float64)]

/-- `join` com uma tabela pequena: lendo tudo, só os row groups que o mínimo e o máximo das chaves deixam, e esses um por vez. -/
def pula (pasta : String) (reps : Nat) : IO Unit := do
  let bs ← IO.FS.readBinFile s!"{pasta}/fato.parquet"
  let dim ← Parquet.read DimK s!"{pasta}/dim_k.parquet"
  let keep := fun (_ : Nat) => match (dim.col "k").minI64 16, (dim.col "k").maxI64 16 with
    | some lo, some hi => fun (g : Parquet.GroupStats Fato) => (g.col "k").mayGe lo && (g.col "k").mayLe hi
    | _, _ => fun _ => false
  medirE "join_le_tudo" reps (fun k => if k == 99 then .error "" else do pure ((← Parquet.readBytes Fato bs).join dim "k")) (somaF "w")
  medirE "join_pula" reps (fun k => if k == 99 then .error "" else do pure ((← Parquet.readWhereBytes Fato bs (keep k)).join dim "k")) (somaF "w")
  medirE "join_pula_por_bloco" reps (fun k => if k == 99 then .error "" else do
    let fm ← Parquet.readFooter bs
    let mut ps := []
    for rg in fm.rowGroups do
      if keep k (Parquet.groupStats Fato fm rg) then
        for d in ← Parquet.readGroups Fato bs fm [rg] true do ps := d.join dim "k" :: ps
    pure (DataFrame.concat ps.reverse)) (somaF "w")
  medirE "join_tudo_por_bloco" reps (fun k => if k == 99 then .error "" else do
    let fm ← Parquet.readFooter bs
    let mut ps := []
    for rg in fm.rowGroups do
      for d in ← Parquet.readGroups Fato bs fm [rg] true do ps := d.join dim "k" :: ps
    pure (DataFrame.concat ps.reverse)) (somaF "w")
  medirE "rodape_estatisticas" reps (fun k => if k == 99 then .error "" else Parquet.fileStats Fato bs) (fun g => (g.size, 0))

/-- Quanto custa calcular cada metadado em 10 milhões de linhas, e quanto custa a conta que ele evitaria. -/
def metadados (pasta : String) (reps : Nat) : IO Unit := do
  let d ← Parquet.read P s!"{pasta}/s_1k_dic.parquet"
  let n := d.nrows
  let s : StrBuf d.nrows := (d.col "s").data
  let vazio := ByteArray.empty
  medir "meta_ascii" reps (fun k => Utf8.asciiAll (if k == 99 then vazio else s.data)) (fun b => (if b then 1 else 0, 0))
  medir "meta_utf8_com_acento" reps (fun k => ByteArray.validateUTF8 (if k == 99 then vazio else s.data)) (fun b => (if b then 1 else 0, 0))
  let a := (List.range n).foldl (fun b i => Raw.wr64 b i.toUSize i.toUInt64) (Raw.zeros64 n)
  let bits := ByteArray.replicate ((n + 7) / 8) 0xF7
  let c ← ok (Parquet.mkColumn .int64 d.nrows { vals := a, offs := .empty, valid := none })
  let cn ← ok (Parquet.mkColumn .int64 d.nrows { vals := a, offs := .empty, valid := some bits })
  medir "meta_nulos" reps (fun k => IO.K.popcount (if k == 99 then vazio else bits) n) (fun x => (x, 0))
  medir "meta_min_max" reps (fun k => (c.minI64 (16 + k / 99), c.maxI64 16)) (fun (x, y) => (if x.isSome && y.isSome then 1 else 0, 0))
  medir "meta_em_ordem" reps (fun k => crescente (if k == 99 then vazio else a) 0 n.toUSize Int64.minValue n) (fun b => (if b then 1 else 0, 0))
  medir "meta_distintos_amostra" reps (fun k => estima (n := d.nrows) s (16384 - k / 99)) (fun x => (x, 0))
  let q ← ok (quadro2 "k" "v" c (d.col "v"))
  let qn ← ok (quadro2 "k" "v" cn (d.col "v"))
  medir "uso_sort_ja_ordenada" reps (fun _ => q.sort [asc (col "k")]) (fun d => (d.nrows, 0))
  medir "uso_sum_sem_nulos" reps (fun _ => q.agg aggs![s := (col "k").sum]) (fun d => (d.nrows, 0))
  medir "uso_sum_com_nulos" reps (fun _ => qn.agg aggs![s := (col "k").sum]) (fun d => (d.nrows, 0))
  medir "uso_filtro_fora_do_intervalo" reps (fun _ => q.filterE (col "k" <. lit (-1 : Int64))) (fun d => (d.nrows, 0))
  medir "uso_len_chars" reps (fun _ => d.select sel![k := (col "s").str.lenChars]) (somaI "k")

def larguras (reps : Nat) : IO Unit := do
  let n := 10000000
  let T := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 16
  let v := (List.range n).foldl (fun b i => Raw.wr64 b i.toUSize (1.0 : Float).toBits) (Raw.zeros64 n)
  let ix := (List.range n).foldl (fun b i => Raw.wr32 b i.toUSize ((fin i.toUInt64) % n.toUInt64).toUInt32) (Raw.zeros32 n)
  let c4 := (List.range n).foldl (fun b i => Raw.wr32 b i.toUSize ((fin (i.toUInt64 * 3)) % 200).toUInt32) (Raw.zeros32 n)
  let c2 := copiaCod (cod 4) (poe 2) c4 0 0 (ByteArray.replicate (2 * n) 0) n
  let c1 := copiaCod (cod 4) (poe 1) c4 0 0 (ByteArray.replicate n 0) n
  let junta := fun (f : Nat → Nat → ByteArray) =>
    let c := (n + T - 1) / T
    ((List.range T).map fun t => Task.spawn fun _ => f (t * c) (min n ((t + 1) * c))).foldl (fun s t => s + Float.ofBits (Raw.rd64 t.get 7)) 0
  medir "soma_por_codigo_8" reps (fun k => junta fun a z => somaCod (cod 1) c1 v (a + k / 99).toUSize z.toUSize (Raw.zeros64 256) n) (fun x => (n, x))
  medir "soma_por_codigo_16" reps (fun k => junta fun a z => somaCod (cod 2) c2 v (a + k / 99).toUSize z.toUSize (Raw.zeros64 256) n) (fun x => (n, x))
  medir "soma_por_codigo_32" reps (fun k => junta fun a z => somaCod (cod 4) c4 v (a + k / 99).toUSize z.toUSize (Raw.zeros64 256) n) (fun x => (n, x))
  medir "take_codigo_8" reps (fun k => junta fun a z => takeCod (cod 1) (poe 1) c1 ix (a + k / 99).toUSize 0 (ByteArray.replicate (z - a) 0) (z - a)) (fun _ => (n, 0))
  medir "take_codigo_16" reps (fun k => junta fun a z => takeCod (cod 2) (poe 2) c2 ix (a + k / 99).toUSize 0 (ByteArray.replicate (2 * (z - a)) 0) (z - a)) (fun _ => (n, 0))
  medir "take_codigo_32" reps (fun k => junta fun a z => takeCod (cod 4) (poe 4) c4 ix (a + k / 99).toUSize 0 (Raw.zeros32 (z - a)) (z - a)) (fun _ => (n, 0))
  medir "estreita_32_para_8" reps (fun k => junta fun a z => copiaCod (cod 4) (poe 1) c4 (a + k / 99).toUSize 0 (ByteArray.replicate (z - a) 0) (z - a)) (fun _ => (n, 0))

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dic", p, n, r] => dic p n r.toNat!
  | "escolha" :: as => escolha as
  | ["ler", a, m, r] => ler a m r.toNat!
  | ["fluxo", a, r] => fluxo a r.toNat!
  | ["pula", p, r] => pula p r.toNat!
  | ["metadados", p, r] => metadados p r.toNat!
  | ["larguras", r] => larguras r.toNat!
  | ["acesso", r] => acesso r.toNat!
  | _ => IO.eprintln "uso: ver o começo de Estudo/Bench.lean"; return 2
  return 0
