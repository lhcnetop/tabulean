import Tabulean
open Tabulean Tabulean.Parquet

/-! Leitura seletiva de Parquet: casos duvidosos das estatísticas (sempre); consultas seletivas
contra a leitura completa, em arquivos dados e regravados em row groups pequenos; e, com um arquivo
de consultas, comparação com o pyarrow (feita por `Tests/parquet_seletivo.py`).

uso: parquet-seletivo [arquivo.parquet]...           casos internos e leitura seletiva = completa
     parquet-seletivo --tipos arquivo.parquet        por coluna: tipo e checksum, ou o erro da recusa
     parquet-seletivo --consultas consultas.txt      uma consulta por linha, campos separados por TAB:
                                                     arquivo, colunas (vírgula), coluna do filtro, operador, valor
Para cada linha de consultas sai `blocos lidos/total`, o número de linhas e os checksums por coluna das linhas
filtradas (mesma fórmula de `scripts/taxi_ref.py`). -/

/-! ## Uso com schema fixo: a decisão e o filtro ligados pelo teorema -/

abbrev V : Schema := [("id", .int64), ("fare", .float64)]
def fareIx : Idx V .float64 := .there .here

-- `fare > 100`: decisão e filtro, com o `>` da API (NaN é maior que 100)
def keepFare (g : GroupStats V) : Bool := (g.col "fare").mayGt 100.0
def passFare (r : Row V) : Bool := (r.getIdx fareIx).any fun v => OrdT.lt (t := .float64) 100.0 v

theorem safeFare : Safe keepFare passFare := safe_gt fareIx 100.0

example (bs : ByteArray) (dfs : Array (DataFrame V)) (h : readChunksBytes V bs = .ok dfs) (hs : StatsSound V bs dfs) :
    ∃ dfs', readChunksWhereBytes V bs keepFare = .ok dfs' ∧
      (chunkRows dfs').filter passFare = (chunkRows dfs).filter passFare :=
  readChunksWhere_filter V bs true keepFare passFare dfs h safeFare hs

/-! ## Consultas em tempo de execução -/

def fnv (b : ByteArray) : UInt64 := b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def u64 : (t : DType) → t.Val → UInt64
  | .bool, b => if b then 1 else 0
  | .int32, x => x.toInt64.toUInt64
  | .int8, x => x.toInt64.toUInt64
  | .int16, x => x.toInt64.toUInt64
  | .uint8, x => x.toUInt64
  | .uint16, x => x.toUInt64
  | .uint32, x => x.toUInt64
  | .uint64, x => x
  | .int64, x => x.toUInt64
  | .float64, x => x.toBits
  | .float32, x => x.toBits.toUInt64
  | .timestamp, x => x.micros.toUInt64
  | .timestampMs, x => x.ticks.toUInt64
  | .timestampNs, x => x.ticks.toUInt64
  | .time, x => x.nanos.toUInt64
  | .decimal .., x => x.units.toUInt64
  | .decimal128 .., x => x.units.lo ^^^ x.units.hi.toUInt64
  | .date, x => x.days.toInt64.toUInt64
  | .utf8, s => fnv s.toUTF8

/-- Valor da consulta: inteiros em decimal, floats pelos bits (decimal), texto como está. -/
def parseVal : (t : DType) → String → Option t.Val
  | .bool, s => some (s == "1")
  | .int32, s => s.toInt?.map Int32.ofInt
  | .int8, s => s.toInt?.map Int8.ofInt
  | .int16, s => s.toInt?.map Int16.ofInt
  | .uint8, s => s.toInt?.map UInt8.ofInt
  | .uint16, s => s.toInt?.map UInt16.ofInt
  | .uint32, s => s.toInt?.map UInt32.ofInt
  | .uint64, s => s.toInt?.map UInt64.ofInt
  | .int64, s => s.toInt?.map Int64.ofInt
  | .float64, s => s.toNat?.map fun n => Float.ofBits n.toUInt64
  | .float32, s => s.toNat?.map fun n => Float32.ofBits n.toUInt32
  | .timestamp, s => s.toInt?.map fun n => ⟨Int64.ofInt n⟩
  | .timestampMs, s => s.toInt?.map fun n => ⟨Int64.ofInt n⟩
  | .timestampNs, s => s.toInt?.map fun n => ⟨Int64.ofInt n⟩
  | .time, s => s.toInt?.map fun n => ⟨Int64.ofInt n⟩
  | .decimal .., s => s.toInt?.map fun n => ⟨Int64.ofInt n⟩
  | .decimal128 .., s => s.toInt?.map fun n => ⟨I128.ofInt n⟩
  | .date, s => s.toInt?.map fun n => ⟨Int32.ofInt n⟩
  | .utf8, s => some s

def findIdx : (σ : Schema) → String → Option ((t : DType) × Idx σ t)
  | [], _ => none
  | (k, t) :: σ, nm => if k == nm then some ⟨t, .here⟩ else (findIdx σ nm).map fun ⟨u, i⟩ => ⟨u, .there i⟩

/-- Decisão e filtro de uma consulta, com a prova de que combinam. -/
structure Query (σ : Schema) where
  keep : GroupStats σ → Bool
  pass : Row σ → Bool
  safe : Safe keep pass

def mkCmp {σ : Schema} {t : DType} (ix : Idx σ t) (op : String) (x : t.Val) : Option (Query σ) :=
  match op with
  | "<" => some ⟨_, _, safe_lt ix x⟩
  | "<=" => some ⟨_, _, safe_le ix x⟩
  | ">" => some ⟨_, _, safe_gt ix x⟩
  | ">=" => some ⟨_, _, safe_ge ix x⟩
  | "==" => some ⟨_, _, safe_eq ix x⟩
  | _ => none

def mkQuery {σ : Schema} {t : DType} (ix : Idx σ t) (op v : String) : Option (Query σ) :=
  match op with
  | "all" => some ⟨_, _, Safe.all fun _ => true⟩
  | "isnull" => some ⟨_, _, safe_isNull ix⟩
  | "notnull" => some ⟨_, _, safe_notNull ix (fun r => (r.getIdx ix).isSome) (fun r h => by simp [h])⟩
  | _ => (parseVal t v).bind (mkCmp ix op)

def colSums : (σ : Schema) → List (Row σ) → List String
  | [], _ => []
  | (nm, t) :: σ, rows =>
    let (nulls, s, w, _) := rows.foldl (init := ((0 : Nat), (0 : UInt64), (0 : UInt64), (1 : UInt64)))
      fun (a, s, w, i) r => match r.1 with
        | some v => let u := u64 t v; (a, s + u, w + u * i, i + 1)
        | none => (a + 1, s, w, i + 1)
    s!"{nm}:{nulls}:{s}:{w}" :: colSums σ (rows.map (·.2))

/-- Nomes e posições das colunas de um schema. -/
def allIdx : (σ : Schema) → List ((t : DType) × Idx σ t)
  | [] => []
  | (_, t) :: σ => ⟨t, .here⟩ :: (allIdx σ).map fun ⟨u, i⟩ => ⟨u, .there i⟩

/-- Em todo filtro de comparação com valores da própria coluna, e em todo teste de nulo, a leitura
seletiva (em pedaços, sequencial e contígua) dá as linhas da completa. Devolve (consultas, consultas
que pularam blocos, falhas). -/
def selfCheck (σ : Schema) (bs : ByteArray) : Except String (Nat × Nat × Nat) := do
  let dfs ← readChunksBytes σ bs
  if !statsCheck σ bs dfs then throw "as estatísticas do arquivo não batem com os dados"
  let rows := chunkRows dfs
  let arr := rows.toArray
  let mut n := 0
  let mut pulou := 0
  let mut bad := 0
  for ⟨_, ix⟩ in allIdx σ do
    let vals := [0, arr.size / 3, arr.size / 2, arr.size - 1].filterMap fun i => arr[i]?.bind (·.getIdx ix)
    let qs := ["all", "isnull", "notnull"].filterMap (mkQuery ix · "") ++
      vals.flatMap fun x => ["<", "<=", ">", ">=", "=="].filterMap (mkCmp ix · x)
    for q in qs do
      let want := colSums σ (rows.filter q.pass)
      let sel ← readChunksWhereBytes σ bs q.keep
      let seq ← readChunksWhereBytes σ bs q.keep (parallel := false)
      let one ← readWhereBytes σ bs q.keep
      n := n + 1
      if sel.size < dfs.size then pulou := pulou + 1
      if colSums σ ((chunkRows sel).filter q.pass) != want || colSums σ ((chunkRows seq).filter q.pass) != want ||
          colSums σ (one.filter q.pass).toRows != want then bad := bad + 1
  pure (n, pulou, bad)

def runQuery (bs : ByteArray) (cols : List String) (fcol op v : String) : Except String String := do
  let fm ← readFooter bs
  let σ : Schema ← cols.mapM fun c => do
    let some l := fm.leaves.find? (·.name == c) | throw s!"sem coluna {c}"
    let some t := l.dtype? | throw s!"tipo de {c}"
    pure (c, t)
  let some ⟨_, ix⟩ := findIdx σ fcol | throw "coluna do filtro fora das colunas lidas"
  let some q := mkQuery ix op v | throw s!"consulta inválida: {op} {v}"
  let sel ← readChunksWhereBytes σ bs q.keep
  let seq ← readChunksWhereBytes σ bs q.keep (parallel := false)
  let one ← readWhereBytes σ bs q.keep
  let rows := (chunkRows sel).filter q.pass
  let out := colSums σ rows
  if colSums σ ((chunkRows seq).filter q.pass) != out then throw "paralelo ≠ sequencial"
  if colSums σ (one.filter q.pass).toRows != out then throw "contíguo ≠ pedaços"
  -- com o arquivo íntegro, confere também contra a leitura completa e confere as estatísticas
  let full := match readChunksBytes σ bs with
    | .error _ => "ilegivel"
    | .ok dfs =>
      if !statsCheck σ bs dfs then "ESTATISTICA-ERRADA"
      else if colSums σ ((chunkRows dfs).filter q.pass) == out then "igual" else "DIFERENTE"
  pure s!"{sel.size}/{fm.rowGroups.size} {full} {rows.length} {" ".intercalate out}"

/-! ## Casos duvidosos -/

def b64 (x : UInt64) : ByteArray := Tabulean.IO.wr64 (ByteArray.replicate 8 0) 0 x
def b32 (x : UInt32) : ByteArray := Tabulean.IO.wr32 (ByteArray.replicate 4 0) 0 x
def f64 (x : Float) : ByteArray := b64 x.toBits

def unit : List (String × Bool) :=
  let none2 {t : DType} (p : Option t.Val × Option t.Val) : Bool := p.1.isNone && p.2.isNone
  let leaf : Leaf := { name := "x", phys := 1, rep := 1, conv := none, logical := none, nested := false, typeOrder := true }
  let cm (st : RawStats) : ColMeta := { name := "x", physType := 2, codec := 0, numValues := 10, dataPageOffset := 4,
                                        dictPageOffset := none, totalCompressed := 0, stats := st }
  let fm (l : Leaf) : FileMeta := { numRows := 10, leaves := #[l], rowGroups := #[] }
  let i64 : Leaf := { leaf with phys := 2 }
  let st : RawStats := { nullCount := some 3, min := some (b64 1), max := some (b64 9) }
  let cs (l : Leaf) (s : RawStats) : ColStats .int64 := colStats (fm l) (10, #[cm s]) "x" .int64
  [ ("int64 normal", let s := cs i64 st; s.nulls == some 3 && s.lo == some 1 && s.hi == some 9),
    ("sem column_orders: sem limites, nulos valem", let s := cs { i64 with typeOrder := false } st
      s.nulls == some 3 && s.lo.isNone && s.hi.isNone),
    ("sem estatísticas", let s := cs i64 {}; s.nulls.isNone && s.lo.isNone && s.hi.isNone),
    ("coluna REQUIRED: zero nulos", (cs { i64 with rep := 0 } {}).nulls == some 0),
    ("nulos negativos", (cs i64 { st with nullCount := some (-1) }).nulls.isNone),
    ("nulos demais", (cs i64 { st with nullCount := some 11 }).nulls.isNone),
    ("uint64 na ordem sem sinal", let s := colStats (fm { i64 with conv := some 14 }) (10, #[cm { st with max := some (b64 0x8000000000000001) }]) "x" .uint64
      s.lo == some 1 && s.hi == some 0x8000000000000001),
    ("uint32 na ordem sem sinal", statBounds .uint32 { min := some (b32 5), max := some (b32 0xFFFFFFFF) } == (some 5, some 0xFFFFFFFF)),
    ("uint64 lido como int64 (convertido)", (cs { i64 with conv := some 14 } st).lo.isNone),
    ("uint64 lido como int64 (lógico)", (cs { i64 with logical := some (.struct #[(10, .struct #[(1, .int 64), (2, .bool false)])]) } st).lo.isNone),
    ("int64 (lógico)", (cs { i64 with logical := some (.struct #[(10, .struct #[(1, .int 64), (2, .bool true)])]) } st).lo == some 1),
    ("anotação desconhecida", (cs { i64 with logical := some (.struct #[(99, .struct #[])]) } st).lo.isNone),
    ("tipo diferente do schema", (colStats (fm i64) (10, #[cm st]) "x" .float64).nulls.isNone),
    ("coluna inexistente", (colStats (fm i64) (10, #[cm st]) "y" .int64).nulls.isNone),
    ("min > max", none2 (statBounds .int64 { min := some (b64 5), max := some (b64 4) })),
    ("int64 truncado", none2 (statBounds .int64 { min := some (b32 1), max := some (b64 4) })),
    ("int32 comprido", none2 (statBounds .int32 { min := some (b64 1), max := some (b64 4) })),
    ("só max", let p := statBounds .int32 { max := some (b32 4) }; p.1.isNone && p.2 == some 4),
    ("min NaN", none2 (statBounds .float64 { min := some (f64 (0.0/0.0)), max := some (f64 1) })),
    ("max NaN", none2 (statBounds .float64 { min := some (f64 1), max := some (f64 (0.0/0.0)) })),
    ("+0 no min não exclui -0", let p := statBounds .float64 { min := some (f64 0.0), max := some (f64 1) }
      (ColStats.mk (t := .float64) none p.1 p.2).mayEq (-0.0)),
    ("== NaN nunca pula", (ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0)).mayEq (0.0/0.0)),
    -- NaN é maior que tudo e a estatística não o mostra: o máximo não serve para pular em `>` e `≥`
    ("float: > acima do máximo lê", (ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0)).mayGt 5.0),
    ("float: >= acima do máximo lê", (ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0)).mayGe 5.0),
    ("float32: > e >= acima do máximo leem",
      let s := ColStats.mk (t := .float32) (some 0) (some 1.0) (some 2.0); s.mayGt 5.0 && s.mayGe 5.0),
    ("float: nada é > NaN", !(ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0)).mayGt (0.0/0.0)),
    ("float: >= NaN lê", (ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0)).mayGe (0.0/0.0)),
    ("float: < NaN e <= NaN leem",
      let s := ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0); s.mayLt (0.0/0.0) && s.mayLe (0.0/0.0)),
    ("float: == acima do máximo ou abaixo do mínimo pula",
      let s := ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0); !s.mayEq 5.0 && !s.mayEq 0.5 && s.mayEq 2.0),
    ("float: < e <= abaixo do mínimo pulam",
      let s := ColStats.mk (t := .float64) (some 0) (some 1.0) (some 2.0); !s.mayLt 1.0 && !s.mayLe 0.5 && s.mayLe 1.0),
    ("int64: > e >= acima do máximo pulam",
      let s := ColStats.mk (t := .int64) (some 0) (some 1) (some 2); !s.mayGt 2 && !s.mayGe 3 && s.mayGe 2),
    ("utf8 cortado no meio de um caractere", none2 (statBounds .utf8 { min := some "ma".toUTF8, max := some ("maç".toUTF8.extract 0 3) })),
    ("utf8 truncado em fronteira vale como limite", (statBounds .utf8 { min := some "ab".toUTF8, max := some "b".toUTF8 }).2 == some "b"),
    ("bool inválido", none2 (statBounds .bool { min := some ⟨#[2]⟩, max := some ⟨#[1]⟩ })),
    ("formato antigo (campos 1 e 2) é ignorado",
      let r := rawStats (.struct #[(12, .struct #[(1, .bin (b64 9)), (2, .bin (b64 1)), (3, .int 4)])])
      r.min.isNone && r.max.isNone && r.nullCount == some 4) ]

/-! ## Tipos aceitos e recusados -/

/-- Anotações, antigas e novas, com o tipo esperado (`none` = recusa). -/
def tipos : List (String × Bool) :=
  let ty (phys : Nat) (conv : Option Nat) (logical : Option Thrift.Val := none) : Option DType :=
    ({ name := "x", phys, rep := 1, conv, logical, nested := false } : Leaf).dtype?
  let dec (phys prec scale : Nat) (conv : Option Nat) (logical : Option Thrift.Val := none) : Option DType :=
    ({ name := "x", phys, rep := 1, conv, logical, nested := false, prec, scale } : Leaf).dtype?
  let st (fs : Array (Nat × Thrift.Val)) : Thrift.Val := .struct fs
  let un (k : Nat) (fs : Array (Nat × Thrift.Val) := #[]) : Option Thrift.Val := some (st #[(k, st fs)])
  let unit (u : Nat) : Array (Nat × Thrift.Val) := #[(1, .bool true), (2, st #[(u, st #[])])]
  let int (b : Int) (s : Bool) : Array (Nat × Thrift.Val) := #[(1, .int b), (2, .bool s)]
  -- sem anotação
  let fisicos : List (Nat × Option DType) := [(0, some .bool), (1, some .int32), (2, some .int64), (3, none),
    (4, some .float32), (5, some .float64), (6, some .utf8), (7, none)]
  let r (b : Bool) (t : DType) : Option DType := if b then some t else none
  fisicos.map (fun (p, t) => (s!"físico {p}", ty p none == t)) ++
  -- antigas em INT32, INT64 e BYTE_ARRAY: tudo o que não está na lista é recusado
  (List.range 30).flatMap (fun c =>
    [(s!"INT32 convertido {c}", ty 1 (some c) ==
       match c with
       | 6 => some .date | 11 => some .uint8 | 12 => some .uint16 | 13 => some .uint32 | 15 => some .int8 | 16 => some .int16
       | c => r ([17, 18].contains c) .int32),
     (s!"INT64 convertido {c}", ty 2 (some c) ==
       if c == 8 then some .time else if c == 9 then some .timestampMs else if c == 10 then some .timestamp else if c == 14 then some .uint64 else r ([11, 12, 13, 15, 16, 17, 18].contains c) .int64),
     (s!"BYTE_ARRAY convertido {c}", ty 6 (some c) == r ([0, 4, 19].contains c) .utf8),
     (s!"DOUBLE convertido {c}", ty 5 (some c) == none)]) ++
  -- novas
  ((List.range 30).filter fun k => k != 8 && k != 10).flatMap (fun k =>
    [(s!"INT32 lógico {k}", ty 1 none (un k) == if k == 6 then some .date else r (k == 11) .int32),
     (s!"INT64 lógico {k}", ty 2 none (un k) == r (k == 11) .int64),
     (s!"BYTE_ARRAY lógico {k}", ty 6 none (un k) == r ([1, 4, 11, 12].contains k) .utf8)]) ++
  [ ("timestamp ms", ty 2 none (un 8 (unit 1)) == some .timestampMs),
    ("timestamp us", ty 2 none (un 8 (unit 2)) == some .timestamp),
    ("timestamp ns", ty 2 none (un 8 (unit 3)) == some .timestampNs),
    ("time ms", ty 1 (some 7) (un 7 (unit 1)) == none),
    ("time us", ty 2 (some 8) (un 7 (unit 2)) == some .time),
    ("time ns", ty 2 none (un 7 (unit 3)) == some .time),
    ("time sem unidade", ty 2 none (un 7) == none),
    ("time em INT32", ty 1 none (un 7 (unit 3)) == none),
    ("timestamp sem unidade", ty 2 none (un 8) == none),
    ("a anotação nova vale mais que a antiga", ty 2 (some 10) (un 8 (unit 3)) == some .timestampNs),
    ("lógico vazio", ty 2 none (some (st #[])) == none),
    ("uint32 em INT32", ty 1 none (un 10 (int 32 false)) == some .uint32),
    ("uint16 em INT32", ty 1 none (un 10 (int 16 false)) == some .uint16),
    ("int8 em INT32", ty 1 none (un 10 (int 8 true)) == some .int8),
    ("uint64 em INT64", ty 2 none (un 10 (int 64 false)) == some .uint64),
    ("uint32 em INT64", ty 2 none (un 10 (int 32 false)) == some .int64),
    ("uint64 em INT32", ty 1 none (un 10 (int 64 false)) == none),
    ("int64 em INT64", ty 2 none (un 10 (int 64 true)) == some .int64),
    ("decimal antigo em INT32", dec 1 9 2 (some 5) == some (.decimal 9 2)),
    ("decimal antigo em INT64", dec 2 18 18 (some 5) == some (.decimal 18 18)),
    ("decimal novo em INT64", dec 2 0 0 none (un 5 #[(1, .int 4), (2, .int 15)]) == some (.decimal 15 4)),
    ("decimal em bytes", dec 7 10 2 (some 5) == some (.decimal 10 2)),
    -- 19 dígitos ou mais: o tipo existe, mas o leitor ainda recusa a coluna (`Leaf.readable?`)
    ("decimal de 19 dígitos", dec 7 19 2 (some 5) == some (.decimal128 19 2)),
    ("decimal de 10 dígitos em INT32", dec 1 10 2 (some 5) == none),
    ("decimal sem dígitos", dec 2 0 0 (some 5) == none),
    ("decimal com escala maior", dec 2 4 5 (some 5) == none),
    ("decimal em BYTE_ARRAY", dec 6 9 2 (some 5) == none),
    ("inteiro sem sinal declarado", ty 1 none (un 10 #[(1, .int 32)]) == none) ]

/-- Lê cada coluna com o tipo que o leitor diz. Se ele a recusa, a recusa vale para qualquer tipo pedido, em toda
forma de leitura, com a mesma mensagem, e `parquet_schema%` a deixa de fora com aviso. -/
def runTipos (bs : ByteArray) : Except String (List String) := do
  let fm ← readFooter bs
  let (sch, _) := schemaOfMeta fm
  fm.leaves.toList.mapM fun l => do
    let avisada := (skippedColumns fm).any (·.startsWith s!"{l.name} (")
    match l.readable? with
    | some t =>
      if avisada || !sch.contains (l.name, t) then throw s!"{l.name}: parquet_schema% não confere"
      let df ← readBytes [(l.name, t)] bs
      let nome := match t with | .decimal p s _ => s!"decimal({p},{s})" | t => ((reprStr t).splitOn ".").getLast!
      pure s!"{l.name}\t{nome}\t{" ".intercalate (colSums _ df.toRows)}"
    | none =>
      if !avisada || sch.any (·.1 == l.name) then throw s!"{l.name}: parquet_schema% não confere"
      let errs := [DType.bool, .int8, .int16, .uint8, .uint16, .uint32, .uint64, .int32, .int64, .float64, .utf8, .float32, .timestamp, .date, .timestampMs, .timestampNs, .time, .decimal 18 2].flatMap fun t =>
        let σ : Schema := [(l.name, t)]
        let e {α : Type} (r : Except String α) : String := match r with | .ok _ => "LEU" | .error e => e
        [e (readBytes σ bs), e (readChunksBytes σ bs), e (readWhereBytes σ bs fun _ => true),
          e (readChunksWhereBytes σ bs fun _ => true), e (readChunksWhereBytes σ bs fun _ => false)]
      pure s!"{l.name}\tRECUSA\t{" / ".intercalate errs.eraseDups}"

/-- Cinco row groups de 8 linhas, quatro deles com um NaN que a estatística não mostra. `fare > 100` fica
só com os NaN, e todo filtro de `selfCheck` (que usa NaN como literal nas linhas 0 e 20) bate com a leitura completa. -/
def arquivoComNaN : Except String Bool := do
  let fare : Column .float64 40 := Column.ofFn 40 (fun i => some (if i.val % 10 == 0 then 0.0/0.0 else i.val.toFloat))
    (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  let id : Column .int64 40 := Column.ofFn 40 (fun i => some (Int64.ofNat i.val)) (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  let df : DataFrame V := { nrows := 40, cols := .cons "id" id (.cons "fare" fare .nil), small := Nat.lt_of_lt_of_le (by decide) USize.le_size }
  let bs ← writeBytes df { rowGroupRows := 8 }
  let st ← fileStats V bs
  let sel ← readChunksWhereBytes V bs keepFare
  let (_, pulou, falhas) ← selfCheck V bs
  let limites := st.size == 5 && st.all fun g => (g.col "fare" (t := .float64)).hi.isSome
  pure (limites && ((chunkRows sel).filter passFare).length == 4 && pulou > 0 && falhas == 0)

/-- Um arquivo com TIME em microssegundos, feito trocando a unidade no rodapé de um em nanossegundos: em toda forma de leitura, cada valor vem
multiplicado por mil, as estatísticas também, e o que não é hora do dia não vira hora. -/
def horasEmMicros : Except String Bool := do
  let micro (i : Nat) : Option Int64 :=
    if i % 7 == 3 then none else if i == 100 then some Int64.maxValue else if i == 101 then some Int64.minValue else if i == 102 then some 9223372036854776
    else some (Int64.ofNat (i * 719999999 + i % 2))
  let t : Column .time 120 := Column.ofFn 120 (fun i => (micro i.val).map (⟨·⟩)) (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  let id : Column .int64 120 := Column.ofFn 120 (fun i => some (Int64.ofNat i.val)) (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  let df : DataFrame [("id", .int64), ("t", .time)] :=
    { nrows := 120, cols := .cons "id" id (.cons "t" t .nil), small := Nat.lt_of_lt_of_le (by decide) USize.le_size }
  let bs ← writeBytes df { rowGroupRows := 8 }
  let lugares := (List.range (bs.size - 4)).filter fun i => [0, 1, 2, 3].map (bs.get! <| i + ·) == [0x7C, 0x12, 0x1C, 0x3C]
  let [i] := lugares | throw s!"a anotação do rodapé aparece {lugares.length} vezes"
  let bs := bs.set! (i + 3) 0x2C
  let quer := (List.range 120).map fun i => (micro i).map fun x =>
    if i == 100 || i == 102 then Int64.maxValue else if i == 101 then Int64.minValue else x * 1000
  let σ : Schema := [("t", .time)]
  let veio (rs : List (Row σ)) : Bool := rs.map (fun r => (Option.map Time.nanos r.1 : Option Int64)) == quer
  let (_, pulou, falhas) ← selfCheck σ bs
  let (_, _, falhas') ← selfCheck [("id", .int64), ("t", .time)] bs
  pure (veio (← readBytes σ bs).toRows && veio (← readBytes σ bs false).toRows && veio (chunkRows (← readChunksBytes σ bs)) &&
    pulou > 0 && falhas == 0 && falhas' == 0 && ((← readFooter bs).leaves.map (·.annot == .timeMicros)) == #[false, true])

def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  match arquivoComNaN with
  | .ok true => pure ()
  | .ok false => IO.println "FALHOU arquivo com NaN"; bad := bad + 1
  | .error e => IO.println s!"FALHOU arquivo com NaN: {e}"; bad := bad + 1
  match horasEmMicros with
  | .ok true => pure ()
  | .ok false => IO.println "FALHOU horas em microssegundos"; bad := bad + 1
  | .error e => IO.println s!"FALHOU horas em microssegundos: {e}"; bad := bad + 1
  for (nm, ok) in unit ++ tipos do
    if !ok then IO.println s!"FALHOU {nm}"; bad := bad + 1
  IO.println s!"casos internos: {unit.length + tipos.length}, falhas: {bad}"
  if let ["--tipos", path] := args then
    match runTipos (← IO.FS.readBinFile path) with
    | .ok ls => for l in ls do IO.println l
    | .error e => IO.println s!"FALHOU {e}"
    return if bad == 0 then 0 else 1
  if let ["--consultas", qs] := args then
    for line in (← IO.FS.lines qs) do
      let [path, cols, fcol, op, v] := line.splitOn "\t" | IO.eprintln s!"linha inválida: {line}"; return 2
      let bs ← IO.FS.readBinFile path
      match runQuery bs (cols.splitOn ",") fcol op v with
      | .ok s => IO.println s
      | .error e => IO.println s!"ERRO {e}"; bad := bad + 1
  else
    for path in args do
      let bs ← IO.FS.readBinFile path
      let r := do
        let fm ← readFooter bs
        let σ : Schema := fm.leaves.toList.filterMap fun (l : Leaf) => l.readable?.map (l.name, ·)
        let df ← readBytes σ bs
        let a ← selfCheck σ bs
        -- regravado com uns 25 row groups, para haver o que pular
        let b ← selfCheck σ (← writeBytes df { rowGroupRows := df.nrows / 25 })
        pure (a, b)
      match r with
      | .error e => IO.println s!"FALHOU {path}: {e}"; bad := bad + 1
      | .ok ((n, p, f), (n', p', f')) =>
        IO.println s!"{path}: {n} consultas ({p} pularam blocos), falhas {f}; regravado: {n'} ({p'} pularam), falhas {f'}"
        bad := bad + f + f'
        if p' == 0 then IO.println "FALHOU: nenhum bloco pulado no arquivo regravado"; bad := bad + 1
  return if bad == 0 then 0 else 1
