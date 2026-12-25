import Tabulean.Dyn
import Tabulean.IO.ParquetSchemaOf
import Tabulean.Api.Write

/-! # `tabulean-engine`

Lê um pedido em JSON por linha na entrada e responde com uma linha de JSON na saída, até a entrada acabar. Com um argumento,
atende só o pedido desse arquivo e sai com código 1 se houve erro.

* `{"command": "version"}`: diz também quantas tabelas estão na memória.
* `{"command": "functions"}`: os nomes de `Tabulean/Dyn/Functions.lean`.
* `{"command": "schema", "path": p}`: as colunas do arquivo e as que a biblioteca não lê. Sem `path`, o primeiro buffer é o arquivo.
* `{"command": "put", "table": id, "rows": n, "columns": [...]}`: guarda na memória a tabela dos buffers (`Tabulean/Dyn/Wire.lean`).
* `{"command": "check", "inputs": [{"schema": s}], "steps": [...]}`: o schema de cada passo, sem ler arquivos.
* `{"command": "run", "inputs": [{"path": p, "schema": s}], "steps": [...], "outputs": [{"step": i, "path": p}]}`:
  roda e grava. Cada saída aceita `compression`, `row_group_size` e `dictionary`. Sem `schema`, o do arquivo. `"optimize": false` lê todas as colunas.
  Em `inputs`, `{"table": id}` é uma tabela guardada. Em `outputs`, `{"step": i, "table": id}` guarda o resultado, e
  `{"step": i, "send": true}` o manda de volta.
* `{"command": "cases", "schema": s, "assumptions": [e, ...], "cases": [[nome, e], ...]}`: que linhas não caem em nenhum caso
  (`Tabulean/Dyn/Cases.lean`). Não usa dados.
* `{"command": "drop", "tables": [id, ...]}`: solta tabelas. É o único pedido **sem resposta**.

**Buffers.** Um pedido com `"buffers": [tamanho, ...]` é seguido desses bytes, logo depois da linha. O motor lê todos antes de
responder, e só responde depois: os dois lados nunca escrevem ao mesmo tempo. Na resposta, `"buffers"` e os bytes são iguais.
Os pipes são binários também no Windows.

Resposta: `{"ok": true, ...}` ou `{"ok": false, "error": {"code": c, "message": m}}`. Os passos estão em
`Tabulean/Dyn/Plan.lean` e as expressões em `Tabulean/Dyn/Expr.lean`. -/

open Tabulean Tabulean.Dyn

namespace Engine

/-- Versão do protocolo. O pacote Python recusa um executável de outra versão. -/
def protocol : Nat := 2

def schemaJson (σ : Schema) : Json := .arr (σ.map fun (c, t) => Json.arr #[.str c, .str (typeName t)]).toArray

def parseSchema (j : Json) : Res Schema := do
  (← arrArg "schema" j).toList.mapM fun p => do
    match ← strings "schema" p with
    | [c, t] => .ok (c, ← parseType t)
    | _ => fail "invalid_request" "schema: expected pairs of name and type"

def readFile (path : String) : IO (Res ByteArray) := do
  try return .ok (← IO.FS.readBinFile path)
  catch e => return fail "io_error" s!"cannot read {path}: {e}"

def footer (path : String) (bs : ByteArray) : Res (Schema × List String) := do
  match Parquet.readFooter bs with
  | .ok fm => .ok ((Parquet.schemaOfMeta fm).1, Parquet.skippedColumns fm)
  | .error e => fail "parquet_error" s!"{path}: {e}"

/-- As tabelas guardadas. -/
abbrev Tables := IO.Ref (Std.HashMap Nat Frame)

inductive Source where
  | file (path : String)
  | table (f : Frame)

structure Input where
  source : Source
  schema : Schema

/-- As colunas pedidas de um arquivo ou de uma tabela guardada. Sem nenhuma, a primeira, que dá o número de linhas. -/
def load (inputs : Array Input) (k : Nat) (need : Need) : IO (Res Frame) := do
  let some i := inputs[k]? | return fail "invalid_request" s!"plan: source {k} does not exist"
  let σ := match i.schema.filter fun c => need.has c.1 with
    | [] => i.schema.take 1
    | σ => σ
  match i.source with
  | .table f => return Wire.pick f (σ.map Prod.fst)
  | .file path =>
    match ← readFile path with
    | .error e => return .error e
    | .ok bs => match Parquet.readBytes σ bs with
      | .ok df => return .ok ⟨σ, df⟩
      | .error e => return fail "parquet_error" s!"{path}: {e}"

inductive Target where
  | file (path : String) (opts : Parquet.WriteOpts)
  | table (id : Nat)
  | send

structure Output where
  step : Nat
  target : Target

def parseOutput (j : Json) : Res Output := do
  let step ← natArg "outputs" (← field "outputs" j "step")
  if let some id := j.get? "table" then
    fields "outputs" j ["step", "table"]
    return { step, target := .table (← natArg "outputs" id) }
  if let some (.bool true) := j.get? "send" then
    fields "outputs" j ["step", "send"]
    return { step, target := .send }
  fields "outputs" j ["step", "path", "compression", "row_group_size", "dictionary"]
  let codec ← match ← strArg "outputs" (fieldOr j "compression" (.str "snappy")) with
    | "snappy" => pure .snappy | "zstd" => pure .zstd | "uncompressed" => pure .uncompressed
    | c => fail "unsupported" s!"unsupported compression: {c.quote}; use \"snappy\", \"zstd\" or \"uncompressed\""
  let rows ← optArg (natArg "outputs") (fieldOr j "row_group_size" .null)
  if rows == some 0 then fail "invalid_argument" "row_group_size must be positive"
  let dictionary ← boolArg "outputs" (fieldOr j "dictionary" (.bool true))
  let opts : Parquet.WriteOpts := { codec, dictionary }
  .ok { step, target := .file (← strArg "outputs" (← field "outputs" j "path")) { opts with rowGroupRows := rows.getD opts.rowGroupRows } }

/-- Entrega um resultado. Os buffers a mandar vão para o fim de `out`. -/
def deliver (tables : Tables) (out : IO.Ref (Array ByteArray)) (t : Target) (f : Frame) : IO (Res Json) := do
  let info := [("rows", Json.int f.2.nrows), ("schema", schemaJson f.1)]
  match t with
  | .file path opts => match Dyn.distinct f.1 with
    | .error e => return .error e
    | .ok ⟨h⟩ =>
      try
        f.2.writeParquet path opts h
        return .ok (.obj info)
      catch e => return fail "io_error" s!"cannot write {path}: {e}"
  | .table id => tables.modify (·.insert id f); return .ok (.obj info)
  | .send =>
    let (cols, bufs) := Wire.send f
    out.modify (· ++ bufs)
    return .ok (.obj (info ++ [("columns", cols)]))

def parseInput (tables : Std.HashMap Nat Frame) (j : Json) : ExceptT Err IO Input := do
  if let some id := j.get? "table" then
    let id ← ofRes (natArg "inputs" id)
    let some f := tables[id]? | throw ⟨"table_not_found", s!"table {id} is not in the memory of the engine"⟩
    return { source := .table f, schema := f.1 }
  let path ← ofRes (do strArg "inputs" (← field "inputs" j "path"))
  match j.get? "schema" with
  | some s => return { source := .file path, schema := ← ofRes (parseSchema s) }
  | none => return { source := .file path, schema := (← ofRes (footer path (← ExceptT.mk (readFile path)))).1 }
where ofRes {α : Type} (r : Res α) : ExceptT Err IO α := ExceptT.mk (pure r)

def lift {α : Type} (r : Res α) : ExceptT Err IO α := liftExcept r
where liftExcept (r : Res α) : ExceptT Err IO α := ExceptT.mk (pure r)

def answer (tables : Tables) (bufs : Array ByteArray) (out : IO.Ref (Array ByteArray)) (j : Json) : ExceptT Err IO (List (String × Json)) := do
  match ← lift (do strArg "request" (← field "request" j "command")) with
  | "version" => return [("protocol", .int protocol), ("version", .str "0.1.0"), ("tables", .int (← tables.get).size)]
  | "functions" => return [("functions", .arr (functions|>.map (·.name) |>.eraseDups.map Json.str).toArray)]
  | "schema" =>
    let (σ, skipped) ← match j.get? "path", bufs[0]? with
      | none, some bs => lift (footer "footer" bs)
      | _, _ => do
        let path ← lift (do strArg "request" (← field "request" j "path"))
        lift (footer path (← ExceptT.mk (readFile path)))
    return [("schema", schemaJson σ), ("unsupported", .arr (skipped.map Json.str).toArray)]
  | "put" =>
    let id ← lift (do natArg "request" (← field "request" j "table"))
    let f ← lift (Wire.table j bufs)
    tables.modify (·.insert id f)
    return [("rows", .int f.2.nrows), ("schema", schemaJson f.1)]
  | "check" =>
    let inputs ← lift (do (← arrArg "request" (← field "request" j "inputs")).mapM fun i => do parseSchema (← field "inputs" i "schema"))
    let steps ← lift (do parseSteps inputs.size (← field "request" j "steps"))
    return [("schemas", .arr ((← lift (check inputs steps)).map schemaJson))]
  | "run" =>
    let js ← lift (do arrArg "request" (← field "request" j "inputs"))
    let inputs ← js.mapM (parseInput (← tables.get))
    let steps ← lift (do parseSteps inputs.size (← field "request" j "steps"))
    let outs ← lift (do (← arrArg "request" (← field "request" j "outputs")).toList.mapM parseOutput)
    if let some o := outs.find? (·.step ≥ steps.size) then
      lift (fail "invalid_request" s!"outputs: step {o.step} does not exist")
    let schemas ← lift (check (inputs.map (·.schema)) steps)
    let optimize ← lift (boolArg "optimize" (fieldOr j "optimize" (.bool true)))
    let written ← IO.mkRef (outs.map fun _ => Json.null)
    let emit (i : Nat) (f : Frame) : IO (Res Unit) := do
      for (o, k) in outs.zipIdx do
        if o.step == i then
          match ← deliver tables out o.target f with
          | .error e => return .error e
          | .ok r => written.modify (·.set k r)
      return .ok ()
    ExceptT.mk (run (fun k need => load inputs k (if optimize then need else none)) emit schemas steps (outs.map (·.step)))
    return [("outputs", .arr (← written.get).toArray)]
  | "cases" =>
    let (kvs, examples) ← lift (do Cases.check (← parseSchema (← field "request" j "schema")) j)
    out.modify (· ++ examples)
    return kvs
  | c => lift (fail "invalid_request" s!"unknown command: {c.quote}")

def errorLine (e : Err) : String :=
  (Json.obj [("ok", .bool false), ("error", .obj [("code", .str e.code), ("message", .str e.message)])]).compress

/-- Responde a um pedido. O `Bool` diz se deu certo, e os buffers vão depois da linha. -/
def reply (tables : Tables) (bufs : Array ByteArray) (j : Json) : IO (Bool × String × Array ByteArray) := do
  let out ← IO.mkRef #[]
  let r ← try (answer tables bufs out j).run catch e => pure (fail "io_error" (toString e))
  match r with
  | .ok kvs =>
    let out ← out.get
    let sizes := if out.isEmpty then [] else [("buffers", Json.arr (out.map fun b => .int b.size))]
    return (true, (Json.obj (("ok", .bool true) :: kvs ++ sizes)).compress, out)
  | .error e => return (false, errorLine e, #[])

/-- Quanto vai em cada leitura e escrita. O Windows copia cada uma para a memória do sistema, e uma de muitos megabytes às vezes falha
por falta de recursos. -/
def piece : Nat := 262144

/-- Lê `n` bytes a partir da posição `p` de `out`. Para antes se a entrada acabou. -/
partial def readInto (stdin : IO.FS.Stream) (n : Nat) (out : ByteArray) (p : Nat) : IO (Option ByteArray) := do
  if p ≥ n then return some out
  let b ← stdin.read (min piece (n - p)).toUSize
  if b.isEmpty then return none
  readInto stdin n (b.copySlice 0 out p b.size false) (p + b.size)

partial def writeFrom (stdout : IO.FS.Stream) (b : ByteArray) (p : Nat) : IO Unit := do
  if p < b.size then
    stdout.write (b.extract p (min b.size (p + piece)))
    writeFrom stdout b (p + piece)

/-- Os buffers que seguem um pedido. `none` se a entrada acabou antes. -/
def readBuffers (stdin : IO.FS.Stream) (j : Json) : IO (Option (Array ByteArray)) := do
  let mut out := #[]
  for s in ((j.get? "buffers").bind Json.arr?).getD #[] do
    let some n := s.nat? | return none
    let some b ← readInto stdin n (ByteArray.replicate n 0) 0 | return none
    out := out.push b
  return some out

def drop (tables : Tables) (j : Json) : IO Unit :=
  for id in ((j.get? "tables").bind Json.arr?).getD #[] do
    if let some id := id.nat? then tables.modify (·.erase id)

partial def serve (tables : Tables) (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  unless line.trimAscii.isEmpty do
    match Json.parse line with
    | .error e => stdout.putStrLn (errorLine ⟨"invalid_request", s!"invalid JSON: {e}"⟩)
    | .ok j =>
      if j.get? "command" matches some (.str "drop") then drop tables j
      else
        let some bufs ← readBuffers stdin j | return
        let (_, line, out) ← reply tables bufs j
        stdout.putStrLn line
        for b in out do writeFrom stdout b 0
    stdout.flush
  serve tables stdin stdout

end Engine

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => Engine.serve (← IO.mkRef {}) (← IO.getStdin) (← IO.getStdout); return 0
  | [path] =>
    match Json.parse (← IO.FS.readFile path) with
    | .error e => IO.println (Engine.errorLine ⟨"invalid_request", s!"invalid JSON: {e}"⟩); return 1
    | .ok j =>
      let (ok, line, _) ← Engine.reply (← IO.mkRef {}) #[] j
      IO.println line
      return if ok then 0 else 1
  | _ => IO.eprintln "usage: tabulean-engine [request.json]"; return 2
