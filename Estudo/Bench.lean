import Estudo.Colunas
open Tabulean DataFrame Estudo

/-! Medições do estudo de colunas. `LEAN_NUM_THREADS` limita as tarefas. Linhas `nome;ms;linhas;soma`.

  estudo-colunas dic PASTA 1k REPS          texto simples contra dicionário, com as mesmas contas
  estudo-colunas escolha ARQUIVO…           o que a leitura escolheria, por row group, e a amostra
  estudo-colunas ler ARQUIVO MODO REPS      contiguo | blocos | junta
  estudo-colunas acesso REPS                acesso aleatório contíguo e em blocos -/

def ok {α : Type} (x : Except String α) : IO α := IO.ofExcept x

@[noinline, nospecialize] def medir {α : Type} (nome : String) (reps : Nat) (f : Nat → α) (resumo : α → Nat × Float) : IO Unit := do
  let mut melhor := 0
  let mut r : Nat × Float := (0, 0)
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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dic", p, n, r] => dic p n r.toNat!
  | "escolha" :: as => escolha as
  | ["ler", a, m, r] => ler a m r.toNat!
  | ["acesso", r] => acesso r.toNat!
  | _ => IO.eprintln "uso: ver o começo de Estudo/Bench.lean"; return 2
  return 0
