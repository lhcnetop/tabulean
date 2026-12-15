import Tabulean.Dyn.Plan
import Tabulean.IO.ParquetSchemaOf
import Tabulean.Api.Write

/-! # `tabulean-engine`

Lê um pedido em JSON por linha na entrada e responde com uma linha de JSON na saída, até a entrada acabar. Com um argumento,
atende só o pedido desse arquivo e sai com código 1 se houve erro.

* `{"command": "version"}`
* `{"command": "functions"}`: os nomes de `Tabulean/Dyn/Functions.lean`.
* `{"command": "schema", "path": p}`: as colunas do arquivo e as que a biblioteca não lê.
* `{"command": "check", "inputs": [{"schema": s}], "steps": [...]}`: o schema de cada passo, sem ler arquivos.
* `{"command": "run", "inputs": [{"path": p, "schema": s}], "steps": [...], "outputs": [{"step": i, "path": p}]}`:
  roda e grava. Cada saída aceita `compression`, `row_group_size` e `dictionary`. Sem `schema`, o do arquivo. `"optimize": false` lê todas as colunas.

Resposta: `{"ok": true, ...}` ou `{"ok": false, "error": {"code": c, "message": m}}`. Os passos estão em
`Tabulean/Dyn/Plan.lean` e as expressões em `Tabulean/Dyn/Expr.lean`. -/

open Tabulean Tabulean.Dyn

namespace Engine

/-- Versão do protocolo. O pacote Python recusa um executável de outra versão. -/
def protocol : Nat := 1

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

structure Input where
  path : String
  schema : Schema

/-- Lê de um arquivo as colunas pedidas. Sem nenhuma, lê a primeira, que dá o número de linhas. -/
def load (inputs : Array Input) (k : Nat) (need : Need) : IO (Res Frame) := do
  let some i := inputs[k]? | return fail "invalid_request" s!"plan: source {k} does not exist"
  let σ := match i.schema.filter fun c => need.has c.1 with
    | [] => i.schema.take 1
    | σ => σ
  match ← readFile i.path with
  | .error e => return .error e
  | .ok bs => match Parquet.readBytes σ bs with
    | .ok df => return .ok ⟨σ, df⟩
    | .error e => return fail "parquet_error" s!"{i.path}: {e}"

structure Output where
  step : Nat
  path : String
  opts : Parquet.WriteOpts

def parseOutput (j : Json) : Res Output := do
  fields "outputs" j ["step", "path", "compression", "row_group_size", "dictionary"]
  let codec ← match ← strArg "outputs" (fieldOr j "compression" (.str "snappy")) with
    | "snappy" => pure .snappy | "zstd" => pure .zstd | "uncompressed" => pure .uncompressed
    | c => fail "unsupported" s!"unsupported compression: {c.quote}; use \"snappy\", \"zstd\" or \"uncompressed\""
  let rows ← optArg (natArg "outputs") (fieldOr j "row_group_size" .null)
  if rows == some 0 then fail "invalid_argument" "row_group_size must be positive"
  let dictionary ← boolArg "outputs" (fieldOr j "dictionary" (.bool true))
  let opts : Parquet.WriteOpts := { codec, dictionary }
  .ok { step := ← natArg "outputs" (← field "outputs" j "step"), path := ← strArg "outputs" (← field "outputs" j "path"),
        opts := { opts with rowGroupRows := rows.getD opts.rowGroupRows } }

def writeFile (o : Output) (f : Frame) : IO (Res Json) := do
  match Dyn.distinct f.1 with
  | .error e => return .error e
  | .ok ⟨h⟩ =>
    try
      f.2.writeParquet o.path o.opts h
      return .ok (.obj [("rows", .int f.2.nrows), ("schema", schemaJson f.1)])
    catch e => return fail "io_error" s!"cannot write {o.path}: {e}"

def lift {α : Type} (r : Res α) : ExceptT Err IO α := liftExcept r
where liftExcept (r : Res α) : ExceptT Err IO α := ExceptT.mk (pure r)

def answer (j : Json) : ExceptT Err IO (List (String × Json)) := do
  match ← lift (do strArg "request" (← field "request" j "command")) with
  | "version" => return [("protocol", .int protocol), ("version", .str "0.1.0")]
  | "functions" => return [("functions", .arr (functions|>.map (·.name) |>.eraseDups.map Json.str).toArray)]
  | "schema" =>
    let path ← lift (do strArg "request" (← field "request" j "path"))
    let (σ, skipped) ← lift (footer path (← ExceptT.mk (readFile path)))
    return [("schema", schemaJson σ), ("unsupported", .arr (skipped.map Json.str).toArray)]
  | "check" =>
    let inputs ← lift (do (← arrArg "request" (← field "request" j "inputs")).mapM fun i => do parseSchema (← field "inputs" i "schema"))
    let steps ← lift (do parseSteps inputs.size (← field "request" j "steps"))
    return [("schemas", .arr ((← lift (check inputs steps)).map schemaJson))]
  | "run" =>
    let js ← lift (do arrArg "request" (← field "request" j "inputs"))
    let inputs ← js.mapM fun i => do
      let path ← lift (do strArg "inputs" (← field "inputs" i "path"))
      match i.get? "schema" with
      | some s => return { path, schema := ← lift (parseSchema s) : Input }
      | none => return { path, schema := (← lift (footer path (← ExceptT.mk (readFile path)))).1 }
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
          match ← writeFile o f with
          | .error e => return .error e
          | .ok r => written.modify (·.set k r)
      return .ok ()
    ExceptT.mk (run (fun k need => load inputs k (if optimize then need else none)) emit schemas steps (outs.map (·.step)))
    return [("outputs", .arr (← written.get).toArray)]
  | c => lift (fail "invalid_request" s!"unknown command: {c.quote}")

/-- Responde a um pedido. O `Bool` diz se deu certo. -/
def reply (line : String) : IO (Bool × String) := do
  let err (e : Err) := (false, (Json.obj [("ok", .bool false),
    ("error", .obj [("code", .str e.code), ("message", .str e.message)])]).compress)
  match Json.parse line with
  | .error e => return err ⟨"invalid_request", s!"invalid JSON: {e}"⟩
  | .ok j =>
    let r ← try (answer j).run catch e => pure (fail "io_error" (toString e))
    match r with
    | .ok kvs => return (true, (Json.obj (("ok", .bool true) :: kvs)).compress)
    | .error e => return err e

partial def serve (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  unless line.trimAscii.isEmpty do
    stdout.putStrLn (← reply line).2
    stdout.flush
  serve stdin stdout

end Engine

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => Engine.serve (← IO.getStdin) (← IO.getStdout); return 0
  | [path] =>
    let (ok, out) ← Engine.reply (← IO.FS.readFile path)
    IO.println out
    return if ok then 0 else 1
  | _ => IO.eprintln "usage: tabulean-engine [request.json]"; return 2
