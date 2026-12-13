import Tabulean
open Tabulean

/-! Benchmark de operações em memória. Mesmos dados e checksums de `scripts/mem_bench_ref.py`.

Uso: `mem-bench [n] [reps] [threads] [ops]` (ops separadas por vírgula; padrão = todas).
Saída: uma linha TSV por (op, threads):
`op  T  melhor_ms  nrows  cs_int  cs_fbits  fsum`
* `cs_int`: Σ (i+1)·bits(v) (mod 2^64) das colunas inteiras/bool (nulo ↦ constante), combinado entre colunas;
* `cs_fbits`: idem para as colunas float (bits IEEE) — exato;
* `fsum`: Σ (i+1)·v das colunas float (aproximado, para agregações). -/

def NULLC : UInt64 := 0x9E3779B97F4A7C15

/-- Bits de um valor (para checksum). Inteiros com sinal: complemento de 2. -/
def valBits : (t : DType) → t.Val → UInt64
  | .bool, b => if b then 1 else 0
  | .int32, x => x.toInt64.toUInt64
  | .int64, x => x.toUInt64
  | .float64, x => x.toBits
  | .float32, x => x.toBits.toUInt64
  | .timestamp, x => x.micros.toUInt64
  | .utf8, x => x.hash

def isFloat : DType → Bool
  | .float64 => true
  | _ => false

structure CS where
  ci : UInt64 := 0
  cf : UInt64 := 0
  fs : Float := 0

def colCS {t : DType} {n : Nat} (c : Column t n) : UInt64 × Float := Id.run do
  let mut s : UInt64 := 0
  let mut f : Float := 0
  for h : i in [0:n] do
    let w : UInt64 := (i + 1).toUInt64
    match c.get ⟨i, h.upper⟩ with
    | some v =>
      s := s + w * valBits t v
      if isFloat t then
        match t, v with
        | .float64, x => f := f + (i + 1).toFloat * x
        | _, _ => pure ()
    | none => s := s + w * NULLC
  return (s, f)

def colsCS : {σ : Schema} → {n : Nat} → Cols σ n → CS → CS
  | [], _, .nil, acc => acc
  | (_, t) :: _, _, .cons _ c rest, acc =>
    let (s, f) := colCS c
    let acc := if isFloat t then { acc with cf := acc.cf * 1000003 + s, fs := acc.fs + f }
               else { acc with ci := acc.ci * 1000003 + s }
    colsCS rest acc

def dfCS {σ : Schema} (df : DataFrame σ) : CS := colsCS df.cols {}

/-! ### Dados sintéticos (fórmulas idênticas às do script Python) -/

abbrev MainS : Schema :=
  [("id", .int64), ("k", .int64), ("g", .int64), ("p", .int64), ("x", .float64), ("y", .float64), ("jk", .int64)]
abbrev RightS : Schema := [("r", .int64), ("rk", .int64), ("rv", .float64)]

def i64 (x : Nat) : Int64 := Int64.ofNat x

def mkMain (n : Nat) (h : n * 8 < USize.size) : DataFrame MainS :=
  let q := max 1 (n / 4)
  let cid : Column .int64 n := Column.ofFnDense n (fun i => i64 i.val) h
  let ck : Column .int64 n := Column.ofFnDense n (fun i => i64 ((i.val * 7919 + 13) % 1000003) - 500000) h
  let cg : Column .int64 n := Column.ofFnDense n (fun i => i64 ((i.val * 2654435761) % 1000003 % 265 + 1)) h
  let cp : Column .int64 n := Column.ofFn n (fun i =>
    if i.val % 13 == 0 then none else some (i64 ((i.val * 31 + 7) % 97 % 7))) h
  let cx : Column .float64 n := Column.ofFnDense n (fun i => ((i.val * 2654435761) % 10007).toFloat / 100.0) h
  let cy : Column .float64 n := Column.ofFn n (fun i =>
    if i.val % 11 == 3 then none else some (((i.val * 40503) % 65521).toFloat / 7.0 - 4000.0)) h
  let cj : Column .int64 n := Column.ofFnDense n (fun i => i64 ((i.val * 97) % q)) h
  { nrows := n, small := h,
    cols := .cons "id" cid (.cons "k" ck (.cons "g" cg (.cons "p" cp (.cons "x" cx (.cons "y" cy (.cons "jk" cj .nil)))))) }

def mkRight (n : Nat) (h : n * 8 < USize.size) : DataFrame RightS :=
  let m := n / 8
  have hm : m * 8 < USize.size := by omega
  let q := max 1 (n / 16)
  { nrows := m, small := hm,
    cols := .cons "r" (Column.ofFnDense m (fun i => i64 i.val) hm)
      (.cons "rk" (Column.ofFnDense m (fun i => i64 ((i.val * 13) % q)) hm)
      (.cons "rv" (Column.ofFnDense m (fun i => (i.val).toFloat / 4.0) hm) .nil)) }

/-! ### Medição -/

def timeBest {α : Type} (reps : Nat) (f : Nat → IO α) : IO (Nat × α) := do
  let mut best := 1000000000000000
  let mut last ← f 0
  for r in [0:reps] do
    let t0 ← IO.monoNanosNow
    let x ← f (r + 1)
    let t1 ← IO.monoNanosNow
    best := min best (t1 - t0)
    last := x
  return (best, last)

def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (us % 1000 + 1000) |>.drop 1}"

def report (op : String) (T : Nat) (ns : Nat) (nrows : Nat) (cs : CS) : IO Unit :=
  IO.println s!"{op}\t{T}\t{fmtMs ns}\t{nrows}\t{cs.ci}\t{cs.cf}\t{cs.fs}"

/-- Constantes `Float` fora dos laços (literais viram `Float.ofScientific` em runtime). -/
def c50 : Float := 50.0
def c11 : Float := 1.1
def c30 : Float := 3.0

abbrev GS : Schema := [("g", .int64), ("sx", .float64), ("mx", .float64), ("n", .int64)]
abbrev PS : Schema := [("p", .int64), ("sk", .int64), ("my", .float64), ("n", .int64)]

def groupG (df : DataFrame MainS) (T : Nat) : DataFrame GS :=
  match df.groupIdx "g" T with
  | some g =>
    let x := df.col "x"
    { nrows := g.ng, small := g.small,
      cols := .cons "g" (g.keys (df.col "g")) (.cons "sx" (g.sumF64 x T) (.cons "mx" (g.meanF64 x T)
        (.cons "n" (g.size T) .nil))) }
  | none => { nrows := 0, small := Nat.lt_of_lt_of_le (by decide) USize.le_size,
              cols := .cons "g" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) (.cons "sx" (Column.ofFnDense 0 (fun _ => 0) (by frame_small))
                (.cons "mx" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) (.cons "n" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) .nil))) }

def groupP (df : DataFrame MainS) (T : Nat) : DataFrame PS :=
  match df.groupIdx "p" T with
  | some g =>
    { nrows := g.ng, small := g.small,
      cols := .cons "p" (g.keys (df.col "p")) (.cons "sk" (g.sumI64 (df.col "k") T) (.cons "my" (g.meanF64 (df.col "y") T)
        (.cons "n" (g.size T) .nil))) }
  | none => { nrows := 0, small := Nat.lt_of_lt_of_le (by decide) USize.le_size,
              cols := .cons "p" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) (.cons "sk" (Column.ofFnDense 0 (fun _ => 0) (by frame_small))
                (.cons "my" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) (.cons "n" (Column.ofFnDense 0 (fun _ => 0) (by frame_small)) .nil))) }

def optF : Option Float → Float
  | some x => x
  | none => 0.0 / 0.0

def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "1000000").toNat!
  let reps := (args.getD 1 "5").toNat!
  let tmax := (args.getD 2 "8").toNat!
  let opsArg := args.getD 3 "all"
  let want (op : String) : Bool := opsArg == "all" || (opsArg.splitOn ",").contains op
  if h : n * 8 < USize.size then
    let df := mkMain n h
    let rt := mkRight n h
    let ts := if tmax ≤ 1 then [1] else [1, tmax]
    if want "alloc" then
      let (ns, r) ← timeBest reps fun k => pure (ByteArray.replicate (n * 8 + k) 0)
      report "alloc_zero" 1 ns r.size {}
      let (ns, r) ← timeBest reps fun k => pure ((Buf.ofFn (α := UInt64) n (fun i => (i.val + k).toUInt64) h).bytes)
      report "alloc_fill" 1 ns r.size {}
    -- filtros, take, sort
    for T in ts do
      if want "filter_gt" then
        let (ns, r) ← timeBest reps fun _ => pure <|
          df.filterMaskT (Column.map (df.col "x") (u := .bool) (fun x => x > c50) df.small) T
        report "filter_gt" T ns r.nrows (dfCS r)
      if want "sel_gt" then
        let m := (Column.map (df.col "x") (u := .bool) (fun x => x > c50) df.small)
        let (ns, r) ← timeBest reps fun _ => pure <| DataFrame.selIdxT n (fun i => DType.load .bool m.data i) T
        report "sel_gt" T ns r.size {}
      if want "seltake_gt" then
        let m := (Column.map (df.col "x") (u := .bool) (fun x => x > c50) df.small)
        let sel := DataFrame.selIdx n (fun i => m.maskAt i)
        have hs : sel.size * 8 < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (DataFrame.selIdx_size_le n _)) h
        let (ns, r) ← timeBest reps fun _ => pure <| df.takeT (fun j : Fin sel.size => sel[j]) hs T
        report "seltake_gt" T ns r.nrows {}
      if want "filter_eq" then
        let (ns, r) ← timeBest reps fun _ => pure <|
          df.filterMaskT (Column.map (df.col "g") (u := .bool) (fun x => x == 42) df.small) T
        report "filter_eq" T ns r.nrows (dfCS r)
      if want "take" then
        let perm : Array (Fin n) := Array.ofFn fun (j : Fin n) => ⟨(j.val * 7919) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩
        have hp : perm.size = n := by simp [perm]
        let (ns, r) ← timeBest reps fun _ => pure <|
          df.takeT (m := n) (fun j => perm[j.val]'(by rw [hp]; exact j.isLt)) h T
        report "take" T ns r.nrows (dfCS r)
      if want "sort_k" then
        let (ns, r) ← timeBest reps fun _ => pure (df.sortByFast "k" (T := T))
        report "sort_k" T ns r.nrows (dfCS r)
      if want "sort_x_desc" then
        let (ns, r) ← timeBest reps fun _ => pure (df.sortByFast "x" (descending := true) (T := T))
        report "sort_x_desc" T ns r.nrows (dfCS r)
      if want "sort_y" then
        let (ns, r) ← timeBest reps fun _ => pure (df.sortByFast "y" (T := T))
        report "sort_y" T ns r.nrows (dfCS r)
    -- a API: `group_by().agg()` pelo kernel e por hash (várias chaves, agregação fora do kernel)
    for T in ts do
      if want "api_group_g" then
        let (ns, r) ← timeBest reps fun k => pure <|
          (df.groupBy ["g"]).agg aggs![sx := (col "x").sum, mx := (col "x").mean, n := len] (T + k - k)
        report "api_group_g" T ns r.nrows (dfCS r)
      if want "api_group_2col" then
        let (ns, r) ← timeBest reps fun k => pure <|
          (df.groupBy ["g"]).agg aggs![sx := (col "x").sum, my := (col "y").mean, n := len] (T + k - k)
        report "api_group_2col" T ns r.nrows (dfCS r)
      if want "api_group_jk" then
        let (ns, r) ← timeBest reps fun k => pure <|
          (df.groupBy ["jk"]).agg aggs![sx := (col "x").sum, n := len] (T + k - k)
        report "api_group_jk" T ns r.nrows (dfCS r)
    if want "api_group_hash" then
      let (ns, r) ← timeBest reps fun k => pure <|
        (df.groupBy ["g", "p"]).agg aggs![sx := (col "x").sum, n := len] (1 + k)
      report "api_group_hash" 1 ns r.nrows (dfCS r)
    if want "api_group_min" then
      let (ns, r) ← timeBest reps fun k => pure <|
        (df.groupBy ["g"]).agg aggs![mx := (col "x").max, n := len] (1 + k)
      report "api_group_min" 1 ns r.nrows (dfCS r)
    -- a definição executada ao pé da letra (só se pedida: é quadrática)
    if opsArg == "api_group_def" then
      let (ns, r) ← timeBest reps fun _ => pure <|
        DataFrame.ofRows _ ((df.groupBy ["g"]).aggRows aggs![sx := (col "x").sum, mx := (col "x").mean, n := len])
      report "api_group_def" 1 ns r.nrows (dfCS r)
    if want "api_kern_jk" then
      let (ns, r) ← timeBest reps fun k => pure <| ((df.groupAgg "jk" (df.col "x") (tmax + k - k)).map (·.ng)).getD 0
      report "api_kern_jk" tmax ns r {}
    if want "sortspec_k" then
      let (ns, r) ← timeBest reps fun _ => pure (df.sortBy "k")
      report "sortspec_k" 1 ns r.nrows (dfCS r)
    if want "argsort_k" then
      let (ns, r) ← timeBest reps fun _ => pure ((df.col "k").argsortFast)
      report "argsort_k" 1 ns (r.map (·.size)).get! {}
    if want "argsort_x" then
      let (ns, r) ← timeBest reps fun _ => pure ((df.col "x").argsortFast)
      report "argsort_x" 1 ns (r.map (·.size)).get! {}
    if want "mask_gt" then
      let (ns, r) ← timeBest reps fun _ => pure <|
        (Column.map (df.col "x") (u := .bool) (fun x => x > c50) df.small)
      report "mask_gt" 1 ns n (dfCS ((DataFrame.empty n h).withColumn "m" r))
    -- agregações
    for T in ts do
      if want "sum_k" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "k").sumI64 T)
        report "sum_k" T ns 1 { ci := r.toUInt64 }
      if want "sum_x" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "x").sumF64 T)
        report "sum_x" T ns 1 { fs := r }
      if want "mean_y" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "y").meanF64 T)
        report "mean_y" T ns 1 { fs := optF r }
      if want "min_k" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "k").minI64 T)
        report "min_k" T ns 1 { ci := (r.getD 0).toUInt64 }
      if want "max_x" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "x").maxF64 T)
        report "max_x" T ns 1 { fs := optF r }
      if want "count_y" then
        let (ns, r) ← timeBest reps fun _ => pure ((df.col "y").count T)
        report "count_y" T ns 1 { ci := r.toUInt64 }
      if want "gidx_g" then
        let (ns, r) ← timeBest reps fun _ => pure (df.groupIdx "g" T)
        report "gidx_g" T ns (r.map (·.ng)).get! {}
        if let some g := r then
          let (ns, r) ← timeBest reps fun _ => pure (g.size T)
          report "gsize_g" T ns 1 {ci := if h0 : 0 < g.ng then Buf.get r.data ⟨0, h0⟩ else 0}
          let (ns, r) ← timeBest reps fun _ => pure (g.sumF64 (df.col "x") T)
          report "gsum_g" T ns 1 {}
          let _ := r
      if want "groupby_g" then
        let (ns, r) ← timeBest reps fun _ => pure (groupG df T)
        report "groupby_g" T ns r.nrows (dfCS (r.sortByFast "g"))
      if want "groupby_p" then
        let (ns, r) ← timeBest reps fun _ => pure (groupP df T)
        report "groupby_p" T ns r.nrows (dfCS (r.sortByFast "p"))
      if want "join_inner" then
        let (ns, r) ← timeBest reps fun _ => pure (df.innerJoin rt "jk" "rk" T)
        match r with
        | some r => report "join_inner" T ns r.nrows (dfCS r)
        | none => IO.println "join_inner falhou"
      if want "join_left" then
        let (ns, r) ← timeBest reps fun _ => pure (df.leftJoin rt "jk" "rk" T)
        match r with
        | some r => report "join_left" T ns r.nrows (dfCS r)
        | none => IO.println "join_left falhou"
    -- map / zipWith
    if want "map_x" then
      let (ns, r) ← timeBest reps fun _ => pure <|
        Column.map (df.col "x") (u := .float64) (fun x => x * c11 + c30) df.small
      report "map_x" 1 ns n (dfCS ((DataFrame.empty n h).withColumn "m" r))
    if want "zip_xy" then
      let (ns, r) ← timeBest reps fun _ => pure <|
        Column.zipWith (df.col "x") (df.col "y") (v := .float64) (fun x y => x + y) df.small
      report "zip_xy" 1 ns n (dfCS ((DataFrame.empty n h).withColumn "m" r))
    return 0
  else
    IO.eprintln "n grande demais"; return 1
