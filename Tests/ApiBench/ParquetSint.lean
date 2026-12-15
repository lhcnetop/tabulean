import Tests.ApiBench.Comum
open Tabulean DataFrame

/-! Leitura e gravação dos arquivos sintéticos de `scripts/gen_parquet.py`: `api-bench parquet PASTA - [reps]`.

Tudo na memória: o disco não entra na conta. Em todos os arquivos, a primeira coluna é `v`, um `float64`. -/

namespace ParquetSint

abbrev Base : Schema :=
  [("v", .float64), ("f_muitos", .float64), ("i_poucos", .int64), ("i_muitos", .int64), ("t_poucos", .utf8),
   ("t_muitos", .utf8), ("quando", .timestamp)]

/-- 240 colunas, 80 de cada tipo: `v`, `i000`, `t000`, `f001`, `i001`, … -/
abbrev Largo : Schema := ("v", .float64) ::
  ((List.range 80).flatMap fun k =>
    let n := (toString (1000 + k)).drop 1 |>.toString
    (if k == 0 then [] else [(s!"f{n}", DType.float64)]) ++ [(s!"i{n}", .int64), (s!"t{n}", .utf8)])

abbrev Longos : Schema := [("v", .float64), ("curto", .utf8), ("longo", .utf8)]

abbrev Nulos : Schema := [("v", .float64), ("f1", .float64), ("f2", .float64), ("f3", .float64), ("i1", .int64),
  ("i2", .int64), ("i3", .int64), ("t1", .utf8), ("t2", .utf8)]

/-- Depende de `k`: sem isto o compilador reaproveita a leitura feita fora da medição. -/
@[noinline] def le (σ : Schema) (k : Nat) (bs : ByteArray) : Except String (DataFrame σ) :=
  if k == 123456789 then .error "" else Parquet.readBytes σ bs

@[noinline] def grava {σ : Schema} (k : Nat) (df : DataFrame σ) (o : Parquet.WriteOpts) : Except String ByteArray :=
  if k == 123456789 then .error "" else Parquet.writeBytes df o

/-- Mede a leitura de `arq` e as gravações pedidas, na ordem. Com `API_BENCH_GRAVA`, só grava os resultados. -/
def arquivo (σ : Schema) [HasCol σ "v" .float64] (pasta arq : String) (reps : Nat)
    (gravacoes : List (String × Parquet.WriteOpts)) : IO Unit := do
  let leitura := s!"pq_le_{arq}"
  unless ← (leitura :: gravacoes.map (s!"pq_grava_{·.1}")).anyM pedida do return
  let bs ← IO.FS.readBinFile s!"{pasta}/{arq}.parquet"
  if let some saida ← IO.getEnv "API_BENCH_GRAVA" then
    let df ← ok (le σ 0 bs)
    for (nome, o) in (leitura, {}) :: gravacoes.map (fun g => (s!"pq_grava_{g.1}", g.2)) do
      if ← pedida nome then IO.FS.writeBinFile s!"{saida}/{nome}.parquet" (← ok (grava 0 df o))
    return
  medir leitura reps (fun k => le σ k bs) (fun r => match r with | .ok d => somaF "v" d | .error _ => (0, 0))
  if gravacoes.isEmpty then return
  let df ← ok (le σ 0 bs)
  for (nome, o) in gravacoes do
    medir s!"pq_grava_{nome}" reps (fun k => grava k df o)
      (fun r => match r with | .ok b => (if b.size > 0 then df.nrows else 0, 0) | .error _ => (0, 0))

def main (args : List String) : IO UInt32 := do
  let pasta :: _ :: resto := args | IO.eprintln "uso: api-bench parquet PASTA - [reps]"; return 2
  let reps := (resto.head?.bind String.toNat?).getD 5
  arquivo Base pasta "snappy" reps [("snappy", {}), ("zstd", { codec := .zstd }), ("sem_codec", { codec := .uncompressed }),
    ("grupos", { rowGroupRows := 10000 })]
  arquivo Base pasta "zstd" reps []
  arquivo Base pasta "gzip" reps []
  arquivo Base pasta "sem_dic" reps []
  arquivo Base pasta "grupos" reps []
  arquivo Largo pasta "largo" reps [("largo", {})]
  arquivo Longos pasta "longos" reps [("longos", {})]
  arquivo Nulos pasta "nulos" reps [("nulos", {})]
  return 0

end ParquetSint
