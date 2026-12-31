import Tabulean
import Tests.Conferencia
open Tabulean DataFrame

/-! Quanto de cada operação a GPU poderia substituir (`docs/gpu.md`).

* `gpu-perfil sort N [reps]`: etapas do `sort` com 1 e 16 tarefas (montar as chaves e ordenar, conferir,
  escolher as linhas). Chaves `int64` aleatórias; a tabela tem a chave e 3 colunas.
* `gpu-perfil join N [reps]`: o `join` com `N` linhas de cada lado, e a conferência do que a GPU devolveria.
* `gpu-perfil taxi trips.parquet [reps]`: as etapas do `sort` por `total_amount`, com 10 colunas.
* `gpu-perfil grava N chaves.bin`: grava as chaves de `sort N`, para `medir.py --ordena`.
* `gpu-perfil confere N permutacao.bin [reps]`: confere a permutação que veio da GPU, termina o `sort`
  com ela e compara com o `sort` da biblioteca; depois a estraga num lugar, e a conferência tem de recusar. -/

abbrev E : Schema := [("k", .int64), ("a", .int64), ("b", .int64), ("c", .int64)]
abbrev D : Schema := [("k", .int64), ("v", .int64)]
abbrev Trips : Schema :=
  [("VendorID", .int64), ("tpep_pickup_datetime", .timestamp), ("passenger_count", .float64),
   ("trip_distance", .float64), ("store_and_fwd_flag", .utf8), ("PULocationID", .int64),
   ("DOLocationID", .int64), ("fare_amount", .float64), ("tip_amount", .float64), ("total_amount", .float64)]

@[noinline, nospecialize] def medir {α : Type} (nome : String) (n T reps : Nat) (f : Nat → α) (usa : α → Nat) : IO Unit := do
  let mut ts : Array Nat := #[]
  for k in [0:reps] do
    let a ← IO.monoNanosNow
    if usa (f k) == 123456789123 then IO.println ""
    let b ← IO.monoNanosNow
    ts := ts.push (b - a)
  let o := ts.qsort (· < ·)
  IO.println s!"{nome};{n};{T};{o[0]!.toFloat / 1e6};{o[reps / 2]!.toFloat / 1e6}"

@[inline] def mistura (x : UInt64) : UInt64 :=
  let x := x + 0x9E3779B97F4A7C15
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

def coluna (n : Nat) (h : n * 8 < USize.size) (f : UInt64 → UInt64) : Column .int64 n :=
  ⟨Buf.ofFn n (fun i => f i.val.toUInt64) h, none⟩

def tabela (m : Nat) (h : m * 8 < USize.size) : DataFrame E :=
  ⟨m, Cols.cons "k" (coluna m h mistura) (Cols.cons "a" (coluna m h id)
    (Cols.cons "b" (coluna m h (· * 3)) (Cols.cons "c" (coluna m h (· ^^^ 7)) Cols.nil))), h⟩

/-- Escolher as linhas de uma coluna de 8 bytes em blocos, com o `Buf.ofFnT` que a biblioteca já tem. -/
def escolheBlocos {n : Nat} (b : Buf UInt64 n) (p : ByteArray) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 n :=
  Buf.ofFnT n (fun j => b.get (permAt p j)) h T

@[specialize] def etapas {σ : Schema} (df : DataFrame σ) (ks : List (SortKey σ)) (ch : List (SortCol df.nrows)) (reps : Nat)
    (escolhe : ByteArray → Nat → DataFrame σ) : IO Unit := do
  let m := df.nrows
  for T in [1, 16] do
    if T == 16 || m ≤ 20000000 then
      medir "sort: todo" m T reps (fun _ => df.sort ks T) (·.nrows)
      medir "sort: chaves e radix" m T reps (fun _ => sortPerm ch T) (fun o => (o.map (·.size)).getD 0)
      let some p := sortPerm ch T | throw (IO.userError "sem caminho rápido")
      medir "sort: conferir" m T reps (fun k => checkPerm ch (if k == 1000000 then .empty else p) T) (·.toNat)
      unless checkPerm ch p T do throw (IO.userError "a conferência falhou")
      medir "sort: escolher as linhas" m T reps (fun _ => escolhe p T) (·.nrows)

/-- As duas metades da conferência de um `join`: `pr` põe a direita em ordem (`checkPerm`), e `pos i` é
a primeira posição dela com chave `≥` a da linha `i` da esquerda. Juntas, dizem quais linhas casam com
`i`: nenhuma, se a chave em `pos i` for outra. -/
def conferePos {n m : Nat} (kl : Buf UInt64 n) (kr : Buf UInt64 m) (h0 : 0 < m) (pr pos : ByteArray) (T : Nat) : Bool :=
  allT n T fun lo hi => allFrom (n := n) (fun i =>
    let p := (Raw.rd32 pos (USize.ofNat i.val)).toNat
    let k := (kl.get i).toInt64
    (p == 0 || decide ((kr.get (permN pr h0 (p - 1))).toInt64 < k)) &&
    (decide (m ≤ p) || decide (k ≤ (kr.get (permN pr h0 p)).toInt64))) hi lo

def main (args : List String) : IO UInt32 := do
  let uso : IO UInt32 := do IO.eprintln "uso: gpu-perfil sort|join|taxi|grava|confere ..."; return 2
  let z := (← IO.monoNanosNow) / 1000000000000000000   -- 0, sem que o compilador saiba
  let cmd :: x :: resto := args | uso
  if cmd == "taxi" then
    let reps := (resto[0]?.bind String.toNat?).getD 9
    let df ← Parquet.read Trips x
    IO.println "etapa;n;tarefas;melhor_ms;mediana_ms"
    let ks : List (SortKey Trips) := [desc (col "total_amount")]
    etapas df ks (ks.map (·.col df)) reps fun p T => df.takeFn (permAt p) df.small T
    return 0
  let n := x.toNat?.getD 1000000
  let m := n + z
  if h : m * 8 < USize.size then
    let df := tabela m h
    let ks : List (SortKey E) := [asc (col "k")]
    let ch := ks.map (·.col df)
    match cmd, resto with
    | "sort", _ =>
      let reps := (resto[0]?.bind String.toNat?).getD 9
      IO.println "etapa;n;tarefas;melhor_ms;mediana_ms"
      etapas df ks ch reps fun p T => df.takeFn (permAt p) df.small T
      let some p := sortPerm ch 16 | return 1
      let a := (df.col "a").data
      for T in [1, 16] do
        medir "escolher 1 coluna, como hoje" m T reps (fun _ => (df.selectCols ["a"]).takeFn (permAt p) df.small T) (·.nrows)
        medir "escolher 1 coluna, em blocos" m T reps (fun _ => escolheBlocos a p df.small T) (·.bytes.size)
        medir "escolher as 4 colunas, em blocos" m T reps (fun _ => [(df.col "k").data, a, (df.col "b").data, (df.col "c").data].map
          (escolheBlocos · p df.small T)) (·.foldl (· + ·.bytes.size) 0)
        medir "soma int64" m T reps (fun k => (if k == 1000000 then df.col "a" else df.col "k").sumI64 T) (·.toNatClampNeg)
      return 0
    | "join", _ =>
      let reps := (resto[0]?.bind String.toNat?).getD 9
      IO.println "etapa;n;tarefas;melhor_ms;mediana_ms"
      -- direita: as mesmas chaves noutra ordem (a de `mistura (i ^^^ 1)` e do resto), uma linha por chave
      let dir : DataFrame D := ⟨m, Cols.cons "k" (coluna m h fun i => mistura (m.toUInt64 - 1 - i)) (Cols.cons "v" (coluna m h id) Cols.nil), h⟩
      let some pr := sortPerm [⟨dir.col "k", false, false⟩] 16 | return 1
      let some pl := sortPerm ch 16 | return 1
      -- cada chave aparece uma vez em cada lado: a posição da linha da esquerda na ordem é a da direita
      let pos := Id.run do
        let mut b := ByteArray.replicate (4 * m) 0
        for j in [0:m] do b := Raw.wr32 b (Raw.rd32 pl (USize.ofNat j)).toUSize j.toUInt32
        return b
      if h0 : 0 < dir.nrows then
        for T in [1, 16] do
          medir "join: todo" m T reps (fun _ => (df.joinT dir "k" .left T : DataFrame _)) (·.nrows)
          medir "join: conferir a ordem da direita" m T reps
            (fun k => checkPerm [⟨dir.col "k", false, false⟩] (if k == 1000000 then .empty else pr) T) (·.toNat)
          medir "join: conferir as posições" m T reps
            (fun k => conferePos (df.col "k").data (dir.col "k").data h0 pr (if k == 1000000 then .empty else pos) T) (·.toNat)
          unless conferePos (df.col "k").data (dir.col "k").data h0 pr pos T do IO.eprintln "posições erradas"; return 1
      return 0
    | "grava", arq :: _ =>
      IO.FS.writeBinFile arq (df.col "k").data.bytes
      return 0
    | "confere", arq :: r =>
      let reps := (r[0]?.bind String.toNat?).getD 9
      let p ← IO.FS.readBinFile arq
      unless p.size == 4 * m do IO.eprintln "tamanho errado"; return 1
      IO.println "etapa;n;tarefas;melhor_ms;mediana_ms"
      medir "permutação da GPU: conferir" m 16 reps (fun k => checkPerm ch (if k == 1000000 then .empty else p) 16) (·.toNat)
      unless checkPerm ch p 16 do IO.eprintln "RECUSADA"; return 1
      let r := df.takeFn (permAt p) df.small 16
      let s := df.sort ks 16
      unless (r.col "k").data.bytes == (s.col "k").data.bytes && (r.col "a").data.bytes == (s.col "a").data.bytes do
        IO.eprintln "conferida, mas diferente do sort"; return 1
      let i := (m / 3).toUSize
      let ruim := Raw.wr32 (Raw.wr32 p i (Raw.rd32 p (i + 1))) (i + 1) (Raw.rd32 p i)
      if checkPerm ch ruim 16 then IO.eprintln "a conferência aceitou uma permutação errada"; return 1
      IO.println "# aceita e igual ao sort da biblioteca; com duas posições trocadas, recusada"
      return 0
    | _, _ => uso
  else return 1
