import Tests.ApiBench.Comum
open Tabulean DataFrame

/-! As consultas de `scripts/bench_nichos.py`, que procura um nicho em que o Tabulean seja mais rápido que o polars:

* `nichos ordem PASTA L D [reps]`: eventos em ordem, com sequências repetidas de `L` linhas e `D` milésimos fora do lugar;
* `nichos fluxo PASTA SAIDA [reps]`: ler Parquet, extrair partes da data, acumular por loja e gravar, inteiro e por etapa;
* `nichos pequenas PASTA [reps]`: tabelas de 10 a 100 mil linhas, em microssegundos por consulta.

Os dados vêm de `scripts/gen_nichos.py`, e o cronômetro, de `Tests/ApiBench/Comum.lean`. Só entra o que um usuário da API chamaria. -/

namespace Nichos

abbrev Eventos : Schema := [("t", .timestamp), ("k", .int64), ("v", .float64), ("w", .int64)]
abbrev Chaves : Schema := [("k", .int64), ("d", .int64)]
abbrev Vendas : Schema := [("t", .timestamp), ("loja", .int64), ("v", .float64), ("q", .int64)]
abbrev Pequena : Schema := [("k", .int64), ("v", .float64), ("w", .int64)]

/-- Linhas, e a soma de `nm` nas mil primeiras: confere a ordem do `sort`. -/
def topo {σ : Schema} (nm : String) [HasCol σ nm .float64] (df : DataFrame σ) : Nat × Float :=
  (df.nrows, (somaF nm (df.head' 1000)).2)

def ordem (pasta : String) (seq des : String) (reps : Nat) : IO Unit := do
  let df ← Parquet.read Eventos s!"{pasta}/eventos_{seq}_{des}.parquet"
  let ch ← Parquet.read Chaves s!"{pasta}/chaves_{seq}.parquet"
  let t : Expr Eventos .timestamp := col "t"
  medirModos "sort_t" reps (os_dois! df p (p.sort [asc (col "t")])) (topo "v")
  medirModos "sort_t_desc" reps (os_dois! df p (p.sort [desc (col "t")])) (topo "v")
  medirModos "sort_k_t" reps (os_dois! df p (p.sort [asc (col "k"), asc (col "t")])) (topo "v")
  let meses : Expr Eventos .bool := t >=. lit (Timestamp.datetime 2023 3 1) &&& t <. lit (Timestamp.datetime 2023 9 1)
  let dia : Expr Eventos .bool := t >=. lit (Timestamp.datetime 2023 6 10) &&& t <. lit (Timestamp.datetime 2023 6 11)
  medirModos "filtro_dia" reps (filtra! df dia) (somaF "v")
  medirModos "filtro_6_meses" reps (filtra! df meses) (somaF "v")
  medirModos "filtro_dia_soma" reps [
    ("eager", fun _ => ((df.selectCols ["t", "v"]).filterE
      ((col "t" : Expr [("t", .timestamp), ("v", .float64)] .timestamp) >=. lit (Timestamp.datetime 2023 6 10) &&&
        col "t" <. lit (Timestamp.datetime 2023 6 11))).agg aggs![n := len, s := (col "v").sum]),
    ("lazy", fun _ => ((df.lazy.filter dia).agg aggs![n := len, s := (col "v").sum]).run)] (somaF "s")
  medirModos "grupo_k" reps (os_dois! df p ((p.groupBy ["k"]).agg aggs![n := len, s := (col "v").sum])) (somaF "s")
  medirModos "grupo_k_int" reps (os_dois! df p ((p.groupBy ["k"]).agg aggs![n := len, s := (col "w").sum])) (somaI "s")
  medirModos "conta_k" reps [("eager", fun _ => df.valueCounts "k"),
    ("lazy", fun _ => ((df.lazy.groupBy ["k"]).agg aggs![count := len]).run)] (somaI "count")
  medir "unique_k" reps (fun _ => (df.selectCols ["k"]).unique) (somaI "k")
  medir "join_k" reps (fun _ => df.join ch "k" (how := .left)) (somaI "d")
  medir "join_inner_k" reps (fun _ => df.join ch "k") (somaI "d")
  medir "cum_sum_over_k" reps (fun _ => df.withWindows sel![c := (col "v").cumSum.over ["k"]]) (somaF "c")
  medir "cum_sum_int_over_k" reps (fun _ => df.withWindows sel![c := (col "w").cumSum.over ["k"]]) (somaI "c")
  medir "shift_over_k" reps (fun _ => df.withWindows sel![c := (col "v").shift 1 |>.over ["k"]]) (somaF "c")
  medir "rank_over_k" reps (fun _ => df.withWindows sel![c := (col "v").rank .min |>.over ["k"]]) (somaI "c")
  medir "diff_w" reps (fun _ => df.withWindows sel![c := (col "w").diff]) (somaI "c")
  medir "rolling_sum_100" reps (fun _ => df.withWindows sel![c := (col "v").rollingSum 100]) (somaF "c")
  medir "rolling_max_100" reps (fun _ => df.withWindows sel![c := (col "v").rollingMax 100]) (somaF "c")
  medirModos "ultimos" reps [("eager", fun _ => df.topK 1000 [key (col "t")]),
    ("lazy", fun _ => ((df.lazy.sort [desc (col "t")]).head 1000).run)] (somaF "v")
  medirModos "hora" reps (os_dois! df p (p.select sel![h := (col "t" : Expr Eventos .timestamp).dt.hour])) (somaI32 "h")
  vivoAteAqui (df, ch)

/-! ## O fluxo de preparação -/

abbrev Partes : Schema := [("t", .timestamp), ("loja", .int64), ("v", .float64), ("q", .int64), ("ano", .int32), ("mes", .int32), ("dia", .int32), ("hora", .int32)]

@[inline] def partes (df : DataFrame Vendas) : DataFrame Partes :=
  let t : Expr Vendas .timestamp := col "t"
  df.withColumns sel![ano := t.dt.year, mes := t.dt.month, dia := t.dt.day, hora := t.dt.hour]

/-- As partes da data, num plano. -/
@[inline] def planoPartes {S : Schema → Type} (p : PlanOf S Vendas) : PlanOf S Partes :=
  let t : Expr Vendas .timestamp := col "t"
  p.withColumns sel![ano := t.dt.year, mes := t.dt.month, dia := t.dt.day, hora := t.dt.hour]

abbrev Acumulado : Schema := [("t", .timestamp), ("loja", .int64), ("v", .float64), ("q", .int64), ("ano", .int32), ("mes", .int32),
  ("dia", .int32), ("hora", .int32), ("acum", .float64)]

@[inline] def acumula (df : DataFrame Partes) : DataFrame Acumulado :=
  df.withWindows sel![acum := (col "v").cumSum.over ["loja"]]

def codecs : List (String × Parquet.WriteOpts) :=
  [("snappy", {}), ("zstd", { codec := .zstd }), ("sem_codec", { codec := .uncompressed })]

/-- O tamanho do arquivo entra no resumo no lugar da soma, e não é conferido: os dois lados codificam de modos diferentes. -/
def gravou : Except String ByteArray → Nat × Float
  | .ok b => (1, b.size.toFloat)
  | .error _ => (0, 0)

/-- A tabela, dependendo de `k`: sem isto o compilador reaproveita o que foi calculado fora da medição. -/
@[noinline] def denovo {σ : Schema} (k : Nat) (df : DataFrame σ) : DataFrame σ := if k == 123456789 then df.head' 0 else df

/-- O melhor tempo de uma gravação em disco. O resumo é o tamanho do arquivo. -/
def medirDisco (nome : String) (reps : Nat) (alvo : System.FilePath) (f : Nat → IO Unit) : IO Unit := do
  unless ← pedida nome do return
  let mut melhor := 0
  for k in [0:reps] do
    let a ← IO.monoNanosNow
    f k
    let b ← IO.monoNanosNow
    melhor := if k == 0 then b - a else min melhor (b - a)
  IO.println s!"{nome};eager;{melhor.toFloat / 1e6};1;{(← alvo.metadata).byteSize.toNat.toFloat}"

def fluxo (pasta saida : String) (reps : Nat) : IO Unit := do
  let arq := s!"{pasta}/vendas.parquet"
  let bs ← IO.FS.readBinFile arq
  let df ← ok (Parquet.readBytes Vendas bs)
  let comPartes := partes df
  let pronto := acumula comPartes
  medirModos "le" reps (doArquivo bs none id id id) (seLeu (somaF (σ := Vendas) "v"))
  medirModos "partes" reps [("eager", fun k => partes (denovo k df)), ("lazy", fun k => (planoPartes (denovo k df).lazy).run)] (somaI32 "hora")
  medir "acumula" reps (fun k => acumula (denovo k comPartes)) (somaF "acum")
  for (nm, o) in codecs do
    medir s!"grava_{nm}" reps (fun k => (denovo k pronto).toParquetBytes o |> Except.ok) gravou
    -- do disco para o disco (com o arquivo no cache do sistema), que é o que se faz na prática
    let alvo : System.FilePath := s!"{saida}/tab.parquet"
    medirDisco s!"disco_grava_{nm}" reps alvo fun k => (denovo k pronto).writeParquet alvo o
    medirDisco s!"disco_fluxo_{nm}" reps alvo fun _ => do (acumula (partes (← Parquet.read Vendas arq))).writeParquet alvo o
    medirDisco s!"disco_fluxo_sem_acum_{nm}" reps alvo fun _ => do (partes (← Parquet.read Vendas arq)).writeParquet alvo o
  medirModos "fluxo_snappy" reps [
    ("eager", fun k => do return (acumula (partes (← Parquet.readBytes Vendas (deNovo k bs)))).toParquetBytes),
    ("lazy", fun k => do
      return (acumula (← daMemoria (deNovo k bs) (planoPartes (scanParquet Vendas "da memória")))).toParquetBytes)] gravou
  vivoAteAqui (bs, df, comPartes, pronto)

/-! ## Tabelas pequenas -/

/-- Microssegundos por consulta: o melhor de `reps` lotes de cerca de 5 ms, até o resultado inteiro pronto. -/
@[noinline, nospecialize] def medirPequena {α : Type} (nome : String) (reps : Nat) (fs : List (String × (Nat → α)))
    (resumo : α → Nat × Float) : IO Unit := do
  unless ← pedida nome do return
  for (modo, f) in fs do
    let mut lote := 1
    let mut melhor : Float := 0
    for r in [0:reps + 20] do
      let a ← IO.monoNanosNow
      for k in [0:lote] do
        let _ ← faz f k
      let b ← IO.monoNanosNow
      let us := (b - a).toFloat / 1e3 / lote.toFloat
      if r == 0 || us < melhor then melhor := us
      if r < 20 && b - a < 5000000 then lote := lote * 2
    let (n, s) := resumo (← faz f 0)
    IO.println s!"{nome};{modo};{melhor};{n};{s}"

def pequenas (pasta : String) (reps : Nat) : IO Unit := do
  for n in ["10", "100", "1000", "10000", "100000"] do
    let bs ← IO.FS.readBinFile s!"{pasta}/p_{n}.parquet"
    let df ← ok (Parquet.readBytes Pequena bs)
    let ch ← Parquet.read Chaves s!"{pasta}/pd_{n}.parquet"
    let q := fun nm => s!"{nm}_{n}"
    medirPequena (q "filtro") reps (filtra! df (col "v" >. 50.0)) (somaF "v")
    medirPequena (q "conta") reps (os_dois! df p (p.withColumns sel![x := col "v" * 2.0 + 1.0])) (somaF "x")
    medirPequena (q "soma") reps [("eager", fun _ => df.agg aggs![s := (col "v").sum, m := (col "w").max]),
      ("lazy", fun _ => (df.lazy.agg aggs![s := (col "v").sum, m := (col "w").max]).run)] (somaF "s")
    medirPequena (q "soma_escalar") reps [("eager", fun k => ((denovo k df).col "v").sumF64 16)] (fun s => (1, s))
    medirPequena (q "grupo") reps (os_dois! df p ((p.groupBy ["k"]).agg aggs![n := len, s := (col "v").sum])) (somaF "s")
    medirPequena (q "ordena") reps (os_dois! df p (p.sort [asc (col "v")])) (topo "v")
    medirPequena (q "join") reps [("eager", fun _ => df.join ch "k" (how := .left))] (somaI "d")
    medirPequena (q "acumula") reps [("eager", fun _ => df.withWindows sel![c := (col "v").cumSum.over ["k"]])] (somaF "c")
    medirPequena (q "cadeia") reps (
      [("eager", fun _ => (((df.filterE (col "v" >. 50.0)).groupBy ["k"]).agg aggs![n := len, s := (col "v").sum]).sort [desc (col "s")]),
       ("lazy", fun _ => ((((df.lazy.filter (col "v" >. 50.0)).groupBy ["k"]).agg aggs![n := len, s := (col "v").sum]).sort [desc (col "s")]).run)])
      (somaF "s")
    medirPequena (q "le") reps (doArquivo bs none id id id) (seLeu (somaF (σ := Pequena) "v"))
    medirPequena (q "grava") reps [("eager", fun _ => Except.ok df.toParquetBytes)] gravou

end Nichos

def main (args : List String) : IO UInt32 := do
  let reps := fun (r : List String) => (r.head?.bind String.toNat?).getD 5
  match args with
  | "ordem" :: pasta :: seq :: des :: r => Nichos.ordem pasta seq des (reps r); return 0
  | "fluxo" :: pasta :: saida :: r => Nichos.fluxo pasta saida (reps r); return 0
  | "pequenas" :: pasta :: r => Nichos.pequenas pasta (reps r); return 0
  | _ => IO.eprintln "uso: nichos ordem|fluxo|pequenas PASTA … [reps]"; return 2
