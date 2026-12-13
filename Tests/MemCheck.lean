import Tabulean
open Tabulean

/-! Testes diferenciais dos kernels rápidos sem prova contra especificações simples por listas.

Para cada semente: dados aleatórios (com nulos, repetidos, negativos, tamanhos 0..300) e
casos grandes (70 mil e 200 mil linhas) que exercitam os caminhos paralelos (`T = 4`).

As especificações por listas (`groupSpec`, `joinSpec`) são quadráticas. Nos casos grandes usam-se
as versões `groupSpecA` e `joinSpecH`, conferidas contra as primeiras em todos os casos pequenos.
As fases independentes rodam em paralelo; o tempo de cada uma sai em stderr.
Saída: `ok` ou a lista de falhas; código de saída 1 se algo falhar. -/

abbrev S : Schema := [("a", .int64), ("b", .float64), ("c", .int32), ("d", .bool), ("e", .int64)]
abbrev R : Schema := [("rk", .int64), ("rv", .float64)]

/-- `group_by(k).agg(s = b.sum(), m = b.mean())` pela especificação da API. -/
def apiSumMean {κ ρ : Schema} (g : GroupBy S κ) [A : SAppend κ [("s", .float64), ("m", .float64)] ρ] :
    List (Option Float × Option Float) :=
  (g.agg aggs![s := (col "b").sum, m := (col "b").mean]).toRows.map fun r =>
    let x := A.right r; (x.1, x.2.1)

/-- Gerador congruencial (determinístico). -/
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def rnd (seed i salt : Nat) : Nat :=
  ((lcg (lcg (seed.toUInt64 * 1000003 + i.toUInt64 * 7919 + salt.toUInt64))) >>> 33).toNat

def mkS (seed n : Nat) (h : n * 8 < USize.size) : DataFrame S :=
  let nullIf (i salt : Nat) (k : Nat) : Bool := rnd seed i salt % k == 0
  { nrows := n, small := h,
    cols := .cons "a" (Column.ofFn n (fun i => if nullIf i.val 1 7 then none
                        else some (Int64.ofInt ((rnd seed i.val 2 % 41 : Nat) - 20))) h)
      (.cons "b" (Column.ofFn n (fun i => if nullIf i.val 3 9 then none
                        else some (((rnd seed i.val 4 % 23).toFloat - 11.0) / 4.0)) h)
      (.cons "c" (Column.ofFn n (fun i => if nullIf i.val 5 11 then none
                        else some (Int32.ofInt ((rnd seed i.val 6 % 1000 : Nat) - 500))) h)
      (.cons "d" (Column.ofFn n (fun i => if nullIf i.val 7 5 then none else some (rnd seed i.val 8 % 2 == 0)) h)
      (.cons "e" (Column.ofFnDense n (fun i => Int64.ofNat (rnd seed i.val 9 % 1000000)) h) .nil)))) }

def mkR (seed n : Nat) (h : n * 8 < USize.size) : DataFrame R :=
  { nrows := n, small := h,
    cols := .cons "rk" (Column.ofFn n (fun i => if rnd seed i.val 11 % 8 == 0 then none
                        else some (Int64.ofInt ((rnd seed i.val 12 % 41 : Nat) - 20))) h)
      (.cons "rv" (Column.ofFnDense n (fun i => (i.val).toFloat) h) .nil) }

def mkRBig (seed n : Nat) (h : n * 8 < USize.size) : DataFrame R :=
  { nrows := n, small := h,
    cols := .cons "rk" (Column.ofFn n (fun i => if rnd seed i.val 13 % 8 == 0 then none
                        else some (Int64.ofNat (rnd seed i.val 14 % 1000000))) h)
      (.cons "rv" (Column.ofFnDense n (fun i => (i.val).toFloat) h) .nil) }

def rows {σ : Schema} (df : DataFrame σ) : List (List String) := df.toRows.map Row.toStrings

/-- Igualdade de linhas, bit a bit nos `Float` (mais forte que comparar os textos). -/
def rowEq : {σ : Schema} → Row σ → Row σ → Bool
  | [], _, _ => true
  | (_, t) :: _, a, b => (match t, a.1, b.1 with
      | _, none, none => true
      | .float64, some x, some y => x.toBits == y.toBits
      | .float32, some x, some y => x.toBits == y.toBits
      | _, some x, some y => x == y
      | _, _, _ => false) && rowEq a.2 b.2

def dfEq {σ : Schema} (a b : DataFrame σ) : Bool :=
  if h : a.nrows = b.nrows then (List.finRange a.nrows).all fun i => rowEq (a.row i) (b.row (i.cast h)) else false

/-! ### Especificações por listas -/

/-- Grupos em ordem de primeira aparição (igualdade de `Option`, com `BEq`). -/
def groupSpec {t : DType} {n : Nat} (c : Column t n) : List (Option t.Val × List (Fin n)) :=
  (List.finRange n).foldl (fun acc i =>
    let k := c.get i
    if acc.any (·.1 == k) then acc.map (fun (k', is) => if k' == k then (k', is ++ [i]) else (k', is))
    else acc ++ [(k, [i])]) []

def joinSpec {n m : Nat} (a : Column .int64 n) (b : Column .int64 m) (left : Bool) : List (Nat × Option Nat) :=
  (List.finRange n).flatMap fun i =>
    let js := (List.finRange m).filter fun j => match a.get i, b.get j with
      | some x, some y => x == y
      | _, _ => false
    if js.isEmpty then (if left then [(i.val, none)] else []) else js.map fun j => (i.val, some j.val)


/-- `groupSpec` com vetores: linear para poucos grupos. -/
def groupSpecA {t : DType} {n : Nat} (c : Column t n) : List (Option t.Val × List (Fin n)) :=
  let gs := (List.finRange n).foldl (init := (#[] : Array (Option t.Val × Array (Fin n)))) fun gs i =>
    let k := c.get i
    match gs.findIdx? (·.1 == k) with
    | some j => gs.modify j fun (k', is) => (k', is.push i)
    | none => gs.push (k, #[i])
  gs.toList.map fun (k, is) => (k, is.toList)

/-- `joinSpec` com um índice das linhas da direita por chave. -/
def joinSpecH {n m : Nat} (a : Column .int64 n) (b : Column .int64 m) (left : Bool) : Array (Fin n × Option (Fin m)) :=
  let ix : Std.HashMap Int64 (Array (Fin m)) := (List.finRange m).foldl (init := {}) fun ix j =>
    match b.get j with
    | some y => ix.alter y fun o => some ((o.getD #[]).push j)
    | none => ix
  (List.finRange n).foldl (init := #[]) fun out i =>
    match (a.get i).bind (ix[·]?) with
    | some js => js.foldl (fun out j => out.push (i, some j)) out
    | none => if left then out.push (i, none) else out

def check (errs : IO.Ref (Array String)) (name : String) (ok : Bool) : IO Unit := do
  if !ok then errs.modify (·.push name)

def floatEq (a b : Float) : Bool := a == b || (a - b).abs ≤ 1e-9 * (max 1.0 (max a.abs b.abs))

def runSeed (errs : IO.Ref (Array String)) (seed n : Nat) (T : Nat) (h : n * 8 < USize.size) (hn : 0 < n) : IO Unit := do
  let df := mkS seed n h
  let tag := s!"seed={seed} n={n} T={T}"
  -- sort: rápido = especificação (asc/desc, cada tipo)
  check errs s!"sort a {tag}" (rows (df.sortByFast "a" (T := T)) == rows (df.sortBy "a"))
  check errs s!"sort a desc {tag}" (rows (df.sortByFast "a" true T) == rows (df.sortBy "a" true))
  check errs s!"sort b {tag}" (rows (df.sortByFast "b" (T := T)) == rows (df.sortBy "b"))
  check errs s!"sort b desc {tag}" (rows (df.sortByFast "b" true T) == rows (df.sortBy "b" true))
  check errs s!"sort c {tag}" (rows (df.sortByFast "c" (T := T)) == rows (df.sortBy "c"))
  check errs s!"sort d desc {tag}" (rows (df.sortByFast "d" true T) == rows (df.sortBy "d" true))
  check errs s!"sort e {tag}" (rows (df.sortByFast "e" (T := T)) == rows (df.sortBy "e"))
  -- filtro rápido = filtro semântico
  let mask := Column.map (df.col "b") (u := .bool) (fun x => x > 0.5) df.small
  check errs s!"filterMaskT {tag}" (rows (df.filterMaskT mask T) ==
    rows (df.filter fun r => match r.get "b" with | some x => x > 0.5 | none => false))
  check errs s!"filterBy {tag}" (rows (df.filterBy "b" (fun x => x > 0.5) T) ==
    rows (df.filter fun r => match r.get "b" with | some x => x > 0.5 | none => false))
  check errs s!"filterBy a {tag}" (rows (df.filterBy "a" (fun x => x % 3 == 0) T) ==
    rows (df.filter fun r => match r.get "a" with | some x => x % 3 == 0 | none => false))
  -- agregações
  let a := df.col "a"
  let b := df.col "b"
  let avals := (List.ofFn a.get).filterMap id
  let bvals := (List.ofFn b.get).filterMap id
  check errs s!"sumI64 {tag}" (a.sumI64 T == avals.foldl (· + ·) 0)
  check errs s!"count {tag}" (a.count T == avals.length && b.count T == bvals.length)
  check errs s!"sumF64 {tag}" (floatEq (b.sumF64 T) (bvals.foldl (· + ·) 0))
  -- semântica em blocos da API = kernel, bit a bit
  check errs s!"sumF64 = blockSumF {tag}" ((b.sumF64 T).toBits == (blockSumF (List.ofFn b.get).zipIdx).toBits)
  let apiSum := (df.agg aggs![s := (col "b").sum]).toRows.map (·.1)
  check errs s!"API sum = sumF64 {tag}" (apiSum.map (·.map Float.toBits) == [some (b.sumF64 T).toBits])
  check errs s!"minI64 {tag}" (a.minI64 T == avals.foldl (fun m x => some (match m with | some y => if x < y then x else y | none => x)) none)
  check errs s!"maxF64 {tag}" (b.maxF64 T == bvals.foldl (fun m x => some (match m with | some y => if y < x then x else y | none => x)) none)
  -- top-k = ordenar decrescente e pegar k
  for k in [1, 5, n + 3] do
    let tk := (b.topKF64 k T).toList
    let spec := (bvals.mergeSort (fun x y => x ≥ y)).take k
    check errs s!"topK k={k} {tag}" (tk.map (·.toBits) == spec.map (·.toBits))
  -- filtro + agregado fundido = filtrar e depois agregar
  let fr := df.filter fun r => match r.get "b", r.get "a" with
    | some x, some y => x > 0.5 && y % 2 == 0 | _, _ => false
  let cs := cntSumWhere (fun i => b.validAt i && a.validAt i && DType.load .float64 b.data i > 0.5 &&
      DType.load .int64 a.data i % 2 == 0) (fun i => DType.load .float64 b.data i) T
  check errs s!"cntSumWhere {tag}" (cs.cnt == fr.nrows && floatEq cs.sum ((fr.col "b").sumF64 1))
  -- groupBy: chaves (ordem de 1ª aparição), tamanhos, somas, médias
  for kc in ["a", "c", "d"] do
    let spec : List (String × List (Fin n)) := match kc with
      | "a" => (groupSpec (df.col "a")).map fun p => (toString p.1, p.2)
      | "c" => (groupSpec (df.col "c")).map fun p => (toString p.1, p.2)
      | _ => (groupSpec (df.col "d")).map fun p => (toString p.1, p.2)
    let gi := match kc with
      | "a" => df.groupIdx "a" T
      | "c" => df.groupIdx "c" T
      | _ => df.groupIdx "d" T
    match gi with
    | none => check errs s!"groupIdx {kc} {tag}" false
    | some g =>
      let keys := match kc with
        | "a" => (List.ofFn (g.keys (df.col "a")).get).map toString
        | "c" => (List.ofFn (g.keys (df.col "c")).get).map toString
        | _ => (List.ofFn (g.keys (df.col "d")).get).map toString
      check errs s!"group keys {kc} {tag}" (keys == spec.map (·.1))
      let sizes := (List.ofFn (g.size T).get).map (·.getD 0)
      check errs s!"group size {kc} {tag}" (sizes == spec.map (fun p => Int64.ofNat p.2.length))
      let sums := (List.ofFn (g.sumI64 (df.col "e") T).get).map (·.getD 0)
      let sspec := spec.map fun (_, is) => is.foldl (fun s i => s + ((df.col "e").get i).getD 0) 0
      check errs s!"group sumI64 {kc} {tag}" (sums == sspec)
      let fs := (List.ofFn (g.sumF64 b T).get).map (·.getD 0)
      let fspec := spec.map fun (_, is) => is.foldl (fun s i => s + (b.get i).getD 0) 0
      check errs s!"group sumF64 {kc} {tag}" ((fs.zip fspec).all fun (x, y) => floatEq x y)
      let ms := List.ofFn (g.meanF64 b T).get
      let mspec := spec.map fun (_, is) =>
        let vs := is.filterMap b.get
        if vs.isEmpty then none else some (vs.foldl (· + ·) 0 / vs.length.toFloat)
      check errs s!"group mean {kc} {tag}" (ms.length == mspec.length &&
        (ms.zip mspec).all fun | (some x, some y) => floatEq x y | (none, none) => true | _ => false)
      let minSpecI := spec.map fun (_, is) => (is.filterMap (df.col "a").get).foldl
        (fun m x => some (match m with | some y => if x < y then x else y | none => x)) none
      let maxSpecI := spec.map fun (_, is) => (is.filterMap (df.col "e").get).foldl
        (fun m x => some (match m with | some y => if y < x then x else y | none => x)) none
      check errs s!"group minI64 {kc} {tag}" (List.ofFn (g.minI64 (df.col "a") T).get == minSpecI)
      check errs s!"group maxI64 {kc} {tag}" (List.ofFn (g.maxI64 (df.col "e") T).get == maxSpecI)
      let minSpecF := spec.map fun (_, is) => (is.filterMap b.get).foldl
        (fun m x => some (match m with | some y => if x < y then x else y | none => x)) none
      let maxSpecF := spec.map fun (_, is) => (is.filterMap b.get).foldl
        (fun m x => some (match m with | some y => if y < x then x else y | none => x)) none
      let feq : Option Float → Option Float → Bool := fun
        | some x, some y => x.toBits == y.toBits | none, none => true | _, _ => false
      check errs s!"group minF64 {kc} {tag}" ((List.ofFn (g.minF64 b T).get).zipWith feq minSpecF |>.all id)
      check errs s!"group maxF64 {kc} {tag}" ((List.ofFn (g.maxF64 b T).get).zipWith feq maxSpecF |>.all id)
    -- agregação parcial (groupAgg): mesmas chaves, tamanhos, somas e médias
    let ga := match kc with
      | "a" => df.groupAgg "a" b T
      | "c" => df.groupAgg "c" b T
      | _ => df.groupAgg "d" b T
    match ga with
    | none => check errs s!"groupAgg {kc} {tag}" false
    | some g =>
      let keys := match kc with
        | "a" => (List.ofFn (g.keys (df.col "a")).get).map toString
        | "c" => (List.ofFn (g.keys (df.col "c")).get).map toString
        | _ => (List.ofFn (g.keys (df.col "d")).get).map toString
      check errs s!"groupAgg keys {kc} {tag}" (keys == spec.map (·.1))
      check errs s!"groupAgg size {kc} {tag}" ((List.ofFn g.size.get).map (·.getD 0) == spec.map (fun p => Int64.ofNat p.2.length))
      let fspec := spec.map fun (_, is) => is.foldl (fun s i => s + (b.get i).getD 0) 0
      check errs s!"groupAgg sum {kc} {tag}" (((List.ofFn g.sum.get).map (·.getD 0)).zip fspec |>.all fun (x, y) => floatEq x y)
      check errs s!"groupAgg count {kc} {tag}" ((List.ofFn g.count.get).map (·.getD 0) ==
        spec.map (fun (_, is) => Int64.ofNat (is.filterMap b.get).length))
      let mspec := spec.map fun (_, is) =>
        let vs := is.filterMap b.get
        if vs.isEmpty then none else some (vs.foldl (· + ·) 0 / vs.length.toFloat)
      check errs s!"groupAgg mean {kc} {tag}" ((List.ofFn g.mean.get).zip mspec |>.all fun
        | (some x, some y) => floatEq x y | (none, none) => true | _ => false)
      -- especificação da API (group_by().agg(sum, mean) em blocos) = kernel, bit a bit
      let bits : List (Option Float) → List (Option UInt64) := List.map (·.map Float.toBits)
      let api := match kc with
        | "a" => apiSumMean (df.groupBy ["a"])
        | "c" => apiSumMean (df.groupBy ["c"])
        | _ => apiSumMean (df.groupBy ["d"])
      check errs s!"API group sum = groupAgg {kc} {tag}" (bits (api.map Prod.fst) == bits (List.ofFn g.sum.get))
      check errs s!"API group mean = groupAgg {kc} {tag}" (bits (api.map Prod.snd) == bits (List.ofFn g.mean.get))
  -- join (inner/left) contra a especificação por compreensão de listas
  let m := n / 3 + 1
  have hm : m * 8 < USize.size := by have := USize.le_size; omega
  let rt := mkR seed m hm
  for left in [false, true] do
    let spec := joinSpec (df.col "a") (rt.col "rk") left
    check errs s!"joinSpecH {left} {tag}"
      ((joinSpecH (df.col "a") (rt.col "rk") left).toList.map (fun p => (p.1.val, p.2.map (·.val))) == spec)
    let res := if left then df.leftJoin rt "a" "rk" T else df.innerJoin rt "a" "rk" T
    match res with
    | none => check errs s!"join {left} {tag}" false
    | some j =>
      let expect := spec.map fun (i, oj) =>
        (df.row ⟨i % df.nrows, Nat.mod_lt _ hn⟩).toStrings ++
        (match oj with
         | some jj => (rt.row ⟨jj % rt.nrows, Nat.mod_lt _ (Nat.succ_pos _)⟩).toStrings
         | none => ["null", "null"])
      check errs s!"join left={left} {tag}" (rows j == expect)

/-! ## Chaves de outros tipos (float64, float32, timestamp, utf8)

Floats com a igualdade do polars: todo `NaN` (qualquer payload ou sinal) é um grupo só e
`-0.0 == 0.0`. Os padrões de bits incluem `NaN` com payload e `-NaN`, que chegam intactos
ao buffer em tempo de execução. -/

abbrev KS : Schema := [("f", .float64), ("g", .float32), ("ts", .timestamp), ("s", .utf8), ("b", .float64)]

def f64Pool : Array UInt64 := #[0x7FF8000000000000, 0x7FF8000000000123, 0xFFF8000000000000,
  0x8000000000000000, 0, 0x3FF8000000000000, 0xC002000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
  0x7FF0000000000001]
def f32Pool : Array UInt32 := #[0x7FC00000, 0x7FC00123, 0xFFC00000, 0x80000000, 0, 0x3FC00000,
  0xC0100000, 0x7F800000, 0xFF800000, 0x7F800001]
def strPool : Array String := #["", "a", "b", "ab", "ç", "a\x00b"]

def mkKS (seed n : Nat) (h : n * 8 < USize.size) : DataFrame KS :=
  let nullIf (i salt : Nat) : Bool := rnd seed i salt % 8 == 0
  { nrows := n, small := h,
    cols := .cons "f" (Column.ofFn n (fun i => if nullIf i.val 21 then none
                        else some (Float.ofBits f64Pool[rnd seed i.val 22 % f64Pool.size]!)) h)
      (.cons "g" (Column.ofFn n (fun i => if nullIf i.val 23 then none
                        else some (Float32.ofBits f32Pool[rnd seed i.val 24 % f32Pool.size]!)) h)
      (.cons "ts" (Column.ofFn n (fun i => if nullIf i.val 25 then none
                        else some ⟨Int64.ofInt ((rnd seed i.val 26 % 7 : Nat) * 86400000000 - 200000000000)⟩) h)
      (.cons "s" (Column.ofFn n (fun i => if nullIf i.val 27 then none
                        else some strPool[rnd seed i.val 28 % strPool.size]!) h)
      (.cons "b" (Column.ofFn n (fun i => if rnd seed i.val 29 % 9 == 0 then none
                        else some (((rnd seed i.val 30 % 23).toFloat - 11.0) / 4.0)) h) .nil)))) }

/-- `group_by(k).agg(n = len, s = b.sum(), m = b.mean())` pela especificação da API. -/
def apiKS {κ ρ : Schema} (g : GroupBy KS κ) [A : SAppend κ [("n", .int64), ("s", .float64), ("m", .float64)] ρ] :
    List (Option Int64 × Option Float × Option Float) :=
  (g.agg aggs![n := len, s := (col "b").sum, m := (col "b").mean]).toRows.map fun r =>
    let x := A.right r; (x.1, x.2.1, x.2.2.1)

def specOf {t : DType} {n : Nat} (c : Column t n) : List String × List Int64 :=
  let sp := groupSpecA c
  (sp.map fun p => toString p.1, sp.map fun p => Int64.ofNat p.2.length)

/-- As duas versões da especificação de grupos concordam (chaves como texto, posições). -/
def sameSpec {t : DType} {n : Nat} (c : Column t n) : Bool :=
  let f : List (Option t.Val × List (Fin n)) → List (String × List Nat) := List.map fun p => (toString p.1, p.2.map (·.val))
  f (groupSpecA c) == f (groupSpec c)

def runKeys (errs : IO.Ref (Array String)) (seed n : Nat) (Ts : List Nat) (h : n * 8 < USize.size)
    (kcs : List String := ["f", "g", "ts", "s"]) : IO Unit := do
  let df := mkKS seed n h
  let b := df.col "b"
  let bits : List (Option Float) → List (Option UInt64) := List.map (·.map Float.toBits)
  for kc in kcs do
    let tag := s!"seed={seed} n={n}"
    if n ≤ 300 then
      check errs s!"groupSpecA {kc} {tag}" (match kc with
        | "f" => sameSpec (df.col "f")
        | "g" => sameSpec (df.col "g")
        | "ts" => sameSpec (df.col "ts")
        | _ => sameSpec (df.col "s"))
    let (specKeys, specLen) : List String × List Int64 := match kc with
      | "f" => specOf (df.col "f")
      | "g" => specOf (df.col "g")
      | "ts" => specOf (df.col "ts")
      | _ => specOf (df.col "s")
    let api : List (Option Int64 × Option Float × Option Float) := match kc with
      | "f" => apiKS (df.groupBy ["f"])
      | "g" => apiKS (df.groupBy ["g"])
      | "ts" => apiKS (df.groupBy ["ts"])
      | _ => apiKS (df.groupBy ["s"])
    check errs s!"API group len {kc} {tag}" (api.map (·.1.getD 0) == specLen)
    for T in Ts do
      let tag := s!"{tag} T={T}"
      let ga := match kc with
        | "f" => df.groupAgg "f" b T
        | "g" => df.groupAgg "g" b T
        | "ts" => df.groupAgg "ts" b T
        | _ => df.groupAgg "s" b T
      match ga, kc with
      | none, "s" => pure ()
      | none, _ => check errs s!"groupAgg {kc} {tag}" false
      | some _, "s" => check errs s!"groupAgg utf8 deveria ser none {tag}" false
      | some g, _ =>
        let keys := match kc with
          | "f" => (List.ofFn (g.keys (df.col "f")).get).map toString
          | "g" => (List.ofFn (g.keys (df.col "g")).get).map toString
          | _ => (List.ofFn (g.keys (df.col "ts")).get).map toString
        check errs s!"groupAgg keys {kc} {tag}" (keys == specKeys)
        check errs s!"groupAgg size {kc} {tag}" ((List.ofFn g.size.get).map (·.getD 0) == specLen)
        check errs s!"API group sum = groupAgg {kc} {tag}" (bits (api.map (·.2.1)) == bits (List.ofFn g.sum.get))
        check errs s!"API group mean = groupAgg {kc} {tag}" (bits (api.map (·.2.2)) == bits (List.ofFn g.mean.get))

/-! ## Os caminhos de `agg` contra a definição (`aggRows`, linha a linha)

`toRows_agg` prova a igualdade; aqui se confere o código compilado, bit a bit. -/

def rowBits : {σ : Schema} → Row σ → List String
  | [], _ => []
  | (_, t) :: _, r => (match t, r.1 with
      | _, none => "null"
      | .float64, some x => toString (Float.toBits x)
      | .float32, some x => toString (Float32.toBits x)
      | t, some x => toString (some x : Option t.Val)) :: rowBits r.2

def same {κ α ρ : Schema} {σ : Schema} (errs : IO.Ref (Array String)) (tag : String) (g : GroupBy σ κ)
    (as : Aggs σ α) [A : SAppend κ α ρ] : IO Unit := do
  let ref := (g.aggRows as).map rowBits
  for T in [1, 16] do
    check errs s!"agg = aggRows {tag} T={T}" ((g.agg as T).toRows.map rowBits == ref)

/-- Todos os tipos de chave, uma e várias; agregações do kernel, de fora dele e misturadas. -/
def runPaths (errs : IO.Ref (Array String)) (seed n : Nat) (h : n * 8 < USize.size) : IO Unit := do
  let ds := mkS seed n h
  let dk := mkKS seed n h
  let tag := s!"seed={seed} n={n}"
  let asS : Aggs S _ := aggs![n := len, s := (col "b").sum, m := (col "b").mean, c := (col "b").count,
    z := (col "a").nullCount, ca := (col "a").count, sx := ((col "b") * (lit (2.0 : Float))).sum, cb := (col "b").nullCount]
  same errs s!"a {tag}" (ds.groupBy ["a"]) asS
  same errs s!"c {tag}" (ds.groupBy ["c"]) asS
  same errs s!"d {tag}" (ds.groupBy ["d"]) asS
  same errs s!"a,d {tag}" (ds.groupBy ["a", "d"]) asS
  same errs s!"a len {tag}" (ds.groupBy ["a"]) aggs![n := len]
  same errs s!"a vazio {tag}" (ds.groupBy ["a"]) (.nil : Aggs S [])
  let mix : Aggs S _ := aggs![n := len, s := (col "a").sum, lo := (col "b").min, hi := (col "c").max,
    u := (col "c").nUnique, sd := (col "b").std, f := (col "b").first, l := (col "d").last, t := (col "b").sum]
  same errs s!"a mistura {tag}" (ds.groupBy ["a"]) mix
  same errs s!"d,c mistura {tag}" (ds.groupBy ["d", "c"]) mix
  let asK : Aggs KS _ := aggs![s := (col "b").sum, n := len, m := (col "b").mean, u := (col "s").count, f := (col "f").count]
  same errs s!"f {tag}" (dk.groupBy ["f"]) asK
  same errs s!"g {tag}" (dk.groupBy ["g"]) asK
  same errs s!"ts {tag}" (dk.groupBy ["ts"]) asK
  same errs s!"s {tag}" (dk.groupBy ["s"]) asK
  same errs s!"s,f,g,ts {tag}" (dk.groupBy ["s", "f", "g", "ts"]) asK

/-- Caso fixo: `[NaN, NaN com payload, -NaN, -0.0, 0.0, nulo, 1.0]` → 4 grupos `[3, 2, 1, 1]`
(conferido no polars 1.x/2.2). -/
def fixedNaN (errs : IO.Ref (Array String)) : IO Unit := do
  let n := 7
  have h : n * 8 < USize.size := by have := USize.le_size; omega
  let ks : Array (Option UInt64) := #[some 0x7FF8000000000000, some 0x7FF8000000000123,
    some 0xFFF8000000000000, some 0x8000000000000000, some 0, none, some 0x3FF0000000000000]
  let kcol : Column .float64 n := Column.ofFn n (fun i => (ks[i.val]!).map Float.ofBits) h
  let bcol : Column .float64 n := Column.ofFnDense n (fun i => (i.val + 1).toFloat) h
  let df : DataFrame [("k", .float64), ("b", .float64)] :=
    { nrows := n, small := h, cols := .cons "k" kcol (.cons "b" bcol .nil) }
  match df.groupAgg "k" (df.col "b") 1 with
  | some g =>
    check errs "NaN/-0.0 groupAgg" ((List.ofFn g.size.get).map (·.getD 0) == [3, 2, 1, 1])
    check errs "NaN/-0.0 groupAgg sum" ((List.ofFn g.sum.get).map (·.getD 0) == [6, 9, 6, 7])
  | none => check errs "NaN/-0.0 groupAgg" false
  check errs "NaN/-0.0 API" ((groupSpec (df.col "k")).map (·.2.length) == [3, 2, 1, 1])
  -- filtro `==` da API (igualdade de `DType`, não o `==` de IEEE)
  let nan := df.filterE ((col "k").eq (lit (0.0 / 0.0 : Float)))
  check errs "NaN filtro ==" (nan.nrows == 3)
  let z := df.filterE ((col "k").eq (lit (0.0 : Float)))
  check errs "-0.0 filtro ==" (z.nrows == 2)

/-- Casos grandes (200 mil linhas): 4 blocos de 65536, todos os caminhos paralelos. As
especificações não dependem de `T` e são calculadas uma vez por semente. -/
def runBig (errs : IO.Ref (Array String)) (seed n : Nat) (Ts : List Nat) (h : n * 8 < USize.size) : IO Unit := do
  let df := mkS seed n h
  let a := df.col "a"
  let b := df.col "b"
  let e := df.col "e"
  let sortA := df.sortBy "a"
  let sortB := df.sortBy "b" true
  let sumA := ((List.ofFn a.get).filterMap id).foldl (· + ·) 0
  let topB := ((((List.ofFn b.get).filterMap id).mergeSort (fun x y => x ≥ y)).take 1000).map (·.toBits)
  -- valores espalhados: os maiores vêm de todos os blocos (em "b" há só 23 valores distintos)
  let w : Column .float64 n := Column.ofFn n (fun i => if i.val % 10 == 0 then none else (e.get i).map (·.toFloat)) h
  let topW := ((((List.ofFn w.get).filterMap id).mergeSort (fun x y => x ≥ y)).take 1000).map (·.toBits)
  let sumB := (blockSumF (List.ofFn b.get).zipIdx).toBits
  -- join à esquerda pela especificação, já como linhas
  let m := n / 3
  have hm : m * 8 < USize.size := by omega
  let rt := mkRBig seed m hm
  let pairs := joinSpecH e (rt.col "rk") true
  -- grupos de "e" (centenas de milhares): índice por hash das chaves, em ordem de 1ª aparição
  let (_, groups) : Std.HashMap (Option Int64) Nat × Array (Option Int64 × Array (Fin n)) :=
    (List.finRange n).foldl (init := ({}, #[])) fun (ix, gs) i =>
      let k := e.get i
      match ix[k]? with
      | some j => (ix, gs.modify j fun (k', is) => (k', is.push i))
      | none => (ix.insert k gs.size, gs.push (k, #[i]))
  let gkeys := groups.toList.map (·.1)
  let gsize := groups.toList.map fun p => some (Int64.ofNat p.2.size)
  let gsumA := groups.toList.map fun p => some (p.2.foldl (fun s i => s + (a.get i).getD 0) 0)
  let gsumB := groups.toList.map fun p => some (blockSumF (p.2.toList.map fun i => (b.get i, i.val))).toBits
  for T in Ts do
    let tag := s!"seed={seed} n={n} T={T}"
    check errs s!"big sort a {tag}" (dfEq (df.sortByFast "a" (T := T)) sortA)
    check errs s!"big sort b desc {tag}" (dfEq (df.sortByFast "b" true T) sortB)
    check errs s!"big sumI64 {tag}" (a.sumI64 T == sumA)
    check errs s!"big topK {tag}" ((b.topKF64 1000 T).toList.map (·.toBits) == topB)
    check errs s!"big topK espalhado {tag}" ((w.topKF64 1000 T).toList.map (·.toBits) == topW)
    check errs s!"big sumF64 = blockSumF {tag}" ((b.sumF64 T).toBits == sumB)
    match df.groupIdx "e" T with
    | some g =>
      check errs s!"big groupIdx keys {tag}" (List.ofFn (g.keys e).get == gkeys)
      check errs s!"big groupIdx size {tag}" (List.ofFn (g.size T).get == gsize)
      check errs s!"big groupIdx sumI64 {tag}" (List.ofFn (g.sumI64 a T).get == gsumA)
    | none => check errs s!"big groupIdx {tag}" false
    match df.groupAgg "e" b T with
    | some g =>
      check errs s!"big groupAgg keys {tag}" (List.ofFn (g.keys e).get == gkeys)
      check errs s!"big groupAgg size {tag}" (List.ofFn g.size.get == gsize)
      check errs s!"big groupAgg sum = blockSumF {tag}" ((List.ofFn g.sum.get).map (·.map Float.toBits) == gsumB)
    | none => check errs s!"big groupAgg {tag}" false
    match df.leftJoin rt "e" "rk" T with
    | some j => check errs s!"big join {tag}" (j.nrows == pairs.size && (List.finRange j.nrows).all fun k =>
        match pairs[k.val]? with
        | some (i, oj) =>
          let l := df.row i
          let r : Row R := match oj with | some x => rt.row x | none => (none, none, ())
          rowEq (j.row k) (l.1, l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2.1, r)
        | none => false)
    | none => check errs s!"big join {tag}" false

/-- Chave nula + chave válida com bits 0 (`Int64.min`) depois de vários rehash. -/
def nullVsZero (errs : IO.Ref (Array String)) : IO Unit := do
  let nz := 5000
  if hz : nz * 8 < USize.size then
    let col : Column .int64 nz := Column.ofFn nz (fun i =>
      if i.val % 97 == 0 then none else if i.val == 4000 then some Int64.minValue
      else some (Int64.ofNat (i.val * 1000003 % 70001))) hz
    let dz : DataFrame [("k", .int64)] := { nrows := nz, small := hz, cols := .cons "k" col .nil }
    let spec := groupSpec col
    match dz.groupLen "k" 1, dz.groupIdx "k" 1 with
    | some g, some gi =>
      check errs "nulo vs chave 0: groupAgg" (g.ng == spec.length &&
        (List.ofFn g.size.get).map (·.getD 0) == spec.map (fun p => Int64.ofNat p.2.length))
      check errs "nulo vs chave 0: groupIdx" (gi.ng == spec.length &&
        (List.ofFn (gi.size 1).get).map (·.getD 0) == spec.map (fun p => Int64.ofNat p.2.length))
    | _, _ => check errs "nulo vs chave 0" false

/-- Uma fase em sua própria tarefa; o tempo dela sai em stderr. -/
def phase (name : String) (act : IO Unit) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    let t0 ← IO.monoMsNow
    act
    IO.eprintln s!"  {name}: {(← IO.monoMsNow) - t0} ms"

def main : IO UInt32 := do
  let errs ← IO.mkRef (#[] : Array String)
  let mut ts := #[]
  -- 40 sementes pequenas, repartidas em 4 tarefas
  for w in [0:4] do
    ts := ts.push (← phase s!"pequenos {w}" do
      for s in [0:10] do
        let seed := 4 * s + w
        let n := rnd seed 0 99 % 300 + 1
        if h : n * 8 < USize.size ∧ 0 < n then
          runSeed errs seed n 1 h.1 h.2
          runSeed errs seed n 3 h.1 h.2
          runKeys errs seed n [1, 3] h.1)
  ts := ts.push (← phase "NaN e nulo vs 0" do fixedNaN errs; nullVsZero errs)
  ts := ts.push (← phase "caminhos de agg" do
    for seed in [300:320] do
      let n := if seed = 300 then 0 else rnd seed 0 98 % 300 + 1
      if h : n * 8 < USize.size then runPaths errs seed n h)
  -- acima de `minParRows`: kernel em paralelo
  if h : 70003 * 8 < USize.size then
    ts := ts.push (← phase "agg 70003" do
      same errs "a 70003" ((mkS 320 70003 h).groupBy ["a"]) aggs![n := len, s := (col "b").sum, m := (col "b").mean,
        z := (col "a").nullCount, sx := ((col "b") * (lit (2.0 : Float))).sum])
  if h : 70001 * 8 < USize.size then
    for kc in ["f", "g", "ts", "s"] do
      ts := ts.push (← phase s!"chaves 70001 {kc}" (runKeys errs 200 70001 [1, 4] h [kc]))
  if h : 200003 * 8 < USize.size then
    for seed in [100:102] do
      ts := ts.push (← phase s!"grande 200003 {seed}" (runBig errs seed 200003 [1, 4] h))
  for t in ts do
    match t.get with
    | .ok _ => pure ()
    | .error e => check errs s!"exceção: {e}" false
  let e ← errs.get
  if e.isEmpty then
    IO.println "ok"; return 0
  else
    IO.println s!"{e.size} falhas:"
    for x in e.toList.take 30 do IO.println s!"  {x}"
    return 1
