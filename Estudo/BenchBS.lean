import Estudo.Medir
import Estudo.Blocos
import Estudo.Sequencias
open Tabulean DataFrame Estudo

/-! Medições do estudo de blocos e sequências. Linhas `nome;ms;linhas;soma`: `t_` é a biblioteca de hoje; `z_`, com min/max por bloco; `r_`, com
run-length. `LEAN_NUM_THREADS` diz quantas tarefas usar.

  estudo-bs blocos ARQUIVO REPS
  estudo-bs seq ARQUIVO DIM DIMC REPS

Com `MEM=operação`, faz só ela, uma vez, com o protocolo de `scripts/bench_mem.py`. -/

abbrev KV : Schema := [("k", .int64), ("v", .float64)]
abbrev DV : Schema := [("d", .date), ("v", .float64)]
abbrev FV : Schema := [("f", .float64), ("v", .float64)]
abbrev NV : Schema := [("kn", .int64), ("v", .float64)]

def blocos (arq : String) (reps T : Nat) : IO Unit := do
  let bs ← IO.FS.readBinFile arq
  let nada {α : Type} (k : Nat) (x : Unit → Except String α) : Except String α := if k == 99 then .error "" else x ()
  -- leitura, com e sem os valores
  let linhas := fun (d : DataFrame KV) => (d.nrows, (0 : Float))
  medirE "t_le" reps (fun k => nada k fun _ => Parquet.readBytes KV bs) linhas
  let quais := fun (s : String) => s == "k" || s == "d" || s == "f" || s == "kn"
  medirE "z_le_65536" reps (fun k => nada k fun _ => do let d ← Parquet.readBytes KV bs; pure (d, (zonas d quais 65536 T).size)) fun d => (d.1.nrows, 0)
  medirE "z_le_todas_65536" reps (fun k => nada k fun _ => do let d ← Parquet.readBytes KV bs; pure (d, (zonas d (fun _ => true) 65536 T).size)) fun d => (d.1.nrows, 0)
  medirE "z_rodape" reps (fun k => nada k fun _ => do let fm ← Parquet.readFooter bs; pure (fm.rowGroups.map fun rg => Parquet.groupStats KV fm rg)) fun d => (d.size, 0)
  let df ← ok (Parquet.readBytes KV bs)
  let dd ← ok (Parquet.readBytes DV bs)
  let dfl ← ok (Parquet.readBytes FV bs)
  let dn ← ok (Parquet.readBytes NV bs)
  for B in [4096, 65536, 1048576] do
    medir s!"z_calc_k_{B}" reps (fun k => zonas df quais (B + k / 99) T) (fun z => (z.size, 0))
    medir s!"z_calc_d_{B}" reps (fun k => zonas dd quais (B + k / 99) T) (fun z => (z.size, 0))
    medir s!"z_calc_f_{B}" reps (fun k => zonas dfl quais (B + k / 99) T) (fun z => (z.size, 0))
    medir s!"z_calc_kn_{B}" reps (fun k => zonas dn quais (B + k / 99) T) (fun z => (z.size, 0))
  let zs := [4096, 65536, 1048576].map fun B => (B, zonas df quais B T, zonas dd quais B T, zonas dfl quais B T)
  let casos : List (String × Int64 × Int64) := [("0.1", 49950000, 50050000), ("1", 49500000, 50500000), ("10", 45000000, 55000000), ("50", 25000000, 75000000)]
  for (nm, lo, hi) in casos do
    let e : Expr KV .bool := (col "k" >=. lit lo) &&& (col "k" <. lit hi)
    medir s!"t_filtro_{nm}" reps (fun k => (if k == 99 then df.head' 1 else df).filterE e T) (somaF "v")
    for (B, z, _, _) in zs do
      medirE s!"z_filtro_{nm}_{B}" reps (fun k => nada k fun _ => filtraZ df e z T) (somaF "v")
      if (← IO.getEnv "MEM").isNone then
        IO.println s!"trechos_{nm}_{B};{(z.filter fun z => e.mayPass z.g).size};{(z.filter fun z => nega e z.g).size};{z.size}"
  let e : Expr KV .bool := col "k" ==. lit (((df.slice 5000000 1).toRows.head?.bind (·.1)).getD 0)
  medir "t_filtro_igual" reps (fun k => (if k == 99 then df.head' 1 else df).filterE e T) (somaF "v")
  for (B, z, _, _) in zs do medirE s!"z_filtro_igual_{B}" reps (fun k => nada k fun _ => filtraZ df e z T) (somaF "v")
  let e : Expr DV .bool := (col "d" >=. lit (⟨4950⟩ : Date)) &&& (col "d" <. lit (⟨5050⟩ : Date))
  medir "t_filtro_data_1" reps (fun k => (if k == 99 then dd.head' 1 else dd).filterE e T) (somaF "v")
  for (B, _, z, _) in zs do medirE s!"z_filtro_data_1_{B}" reps (fun k => nada k fun _ => filtraZ dd e z T) (somaF "v")
  -- com NaN: `<` ainda pula pelo mínimo; `≥` não pula nada, porque NaN é o maior valor
  let e : Expr FV .bool := col "f" <. lit (1000000.0 : Float)
  medir "t_filtro_nan_menor" reps (fun k => (if k == 99 then dfl.head' 1 else dfl).filterE e T) (somaF "v")
  medirE "z_filtro_nan_menor_65536" reps (fun k => nada k fun _ => filtraZ dfl e zs[1]!.2.2.2 T) (somaF "v")
  let e : Expr FV .bool := col "f" >=. lit (99000000.0 : Float)
  medir "t_filtro_nan_maior" reps (fun k => (if k == 99 then dfl.head' 1 else dfl).filterE e T) (somaF "v")
  medirE "z_filtro_nan_maior_65536" reps (fun k => nada k fun _ => filtraZ dfl e zs[1]!.2.2.2 T) (somaF "v")
  -- mínimo e máximo
  let mm := fun (d : DataFrame [("a", .int64), ("b", .int64)]) => (d.nrows, (somaI "a" d).2 + (somaI "b" d).2)
  medir "t_minmax" reps (fun k => (if k == 99 then df.head' 1 else df).agg aggs![a := (col "k").min, b := (col "k").max] T) mm
  for (B, z, _, _) in zs do medir s!"z_minmax_{B}" reps (fun k => minMaxZ (if k == 99 then #[] else z) (σ := KV) (t := .int64) .here) (fun r => match r with | some (a, b) => (1, Float.ofInt a.toInt + Float.ofInt b.toInt) | none => (0, 0))
  -- ordem
  medir "t_sort" (min reps 3) (fun k => (if k == 99 then df.head' 1 else df).sort [asc (col "k")] T) (fun d => (d.nrows, (somaF "v" (d.head' 1000000)).2))
  let kb : Buf UInt64 df.nrows := (df.col "k").data
  medir "o_confere_ordem" reps (fun k => emOrdem kb.bytes (df.nrows - k / 99) T) (fun b => (if b then 1 else 0, 0))
  for (B, z, _, _) in zs do medir s!"z_trechos_em_ordem_{B}" reps (fun k => trechosEmOrdem (if k == 99 then #[] else z) (σ := KV) (t := .int64) .here) (fun b => (if b then 1 else 0, 0))

abbrev KW : Schema := [("k", .int64), ("w", .int64)]
abbrev CW : Schema := [("c", .int32), ("w", .int64)]
abbrev KVW : Schema := [("k", .int64), ("v", .float64), ("w", .int64)]

def b64 {n : Nat} (b : Buf UInt64 n) : ByteArray := b.bytes
def b32 {n : Nat} (b : Buf UInt32 n) : ByteArray := b.bytes

def seqo (m : Nat) : ByteArray := Seq.numera m.toUSize 0 (Raw.zeros32 m)

/-- Coluna em sequências mais uma coluna simples de 64 bits. -/
structure RV where
  s : Seq.S
  a : ByteArray
  m : Nat

def somaRV (x : RV) : Nat × Float := match coluna .float64 x.m x.a with | .ok c => (x.m, c.sumF64 16) | .error _ => (0, 0)
def somaRI (x : RV) : Nat × Float := match coluna .int64 x.m x.a with | .ok c => (x.m, Float.ofInt (c.sumI64 16).toInt) | .error _ => (0, 0)

/-- Filtro pela própria coluna: o predicado roda nos valores das sequências. -/
def filtraR (t : DType) (s : Seq.S) (a : ByteArray) (e : Expr [("x", t), ("r", .uint32)] .bool) (T : Nat) : Except String RV := do
  let q ← quadro2 "x" "r" (← coluna t s.k s.vals) (← coluna .uint32 s.k (seqo s.k))
  let f := q.filterE e T
  let r := Seq.mantem s (b32 (f.col "r").data) a f.nrows T
  pure ⟨{ n := r.2.2, k := f.nrows, w := s.w, ends := r.1, vals := brutos t.layout (f.col "x").data }, r.2.1, r.2.2⟩

def seq (arq dimA dimcA : String) (reps T : Nat) : IO Unit := do
  let bs ← IO.FS.readBinFile arq
  let nada {α : Type} (k : Nat) (x : Unit → Except String α) : Except String α := if k == 99 then .error "" else x ()
  let df ← ok (Parquet.readBytes KVW bs)
  let dc ← ok (Parquet.readBytes CW bs)
  let db ← ok (Parquet.readBytes [("b", .bool), ("v", .float64)] bs)
  let dim ← Parquet.read [("k", .int64), ("z", .int64)] dimA
  let dimc ← Parquet.read [("c", .int32), ("z", .int64)] dimcA
  let n := df.nrows
  let k := b64 (df.col "k").data
  let v := b64 (df.col "v").data
  let w := b64 (df.col "w").data
  let c := b32 (dc.col "c").data
  let kw := df.select sel![k := col "k", w := col "w"]
  let kv := df.select sel![k := col "k", v := col "v"]
  let so1 := fun (s : Seq.S) => (s.k, (0 : Float))
  -- detectar, codificar e desfazer
  medir "r_amostra_k" reps (fun i => Seq.amostra 8 k (n - i / 99)) (fun x => (x, 0))
  medir "r_conta_k" reps (fun i => Seq.numSeq 8 k (n - i / 99) T) (fun x => (x, 0))
  medir "r_conta_c" reps (fun i => Seq.numSeq 4 c (n - i / 99) T) (fun x => (x, 0))
  let bb : ByteArray := Buf.bytes (α := UInt8) (db.col "b").data
  medir "r_conta_b" reps (fun i => Seq.contaBits bb ((n - i / 99) / 64).toUSize 0 (1 - (Raw.rd64 bb 0 &&& 1)) 0) (fun x => (x.toNat, 0))
  medir "r_codifica_k" reps (fun i => Seq.codifica 8 k (n - i / 99) T) so1
  medir "r_codifica_c" reps (fun i => Seq.codifica 4 c (n - i / 99) T) so1
  let sk := Seq.codifica 8 k n T
  let sc := Seq.codifica 4 c n T
  -- quem mede memória não pode ficar com o buffer da outra forma
  medir "r_expande_k" reps (fun i => Seq.expande { sk with n := n - i / 99 } T) (fun b => (if b == k then 1 else 0, 0))
  medir "r_expande_c" reps (fun i => Seq.expande { sc with n := n - i / 99 } T) (fun b => (if b == c then 1 else 0, 0))
  if (← IO.getEnv "MEM").isNone then
    IO.println s!"mem_k;{k.size};{sk.ends.size + sk.vals.size};{sk.k}"
    IO.println s!"mem_c;{c.size};{sc.ends.size + sc.vals.size};{sc.k}"
    IO.println s!"mem_b;{bb.size};{sk.k * 4 + sk.k / 8};{sk.k}"
  -- soma
  medir "t_soma" reps (fun i => (if i == 99 then df.head' 1 else df).agg aggs![k := (col "k").sum] T) (somaI "k")
  medir "r_soma" reps (fun i => Seq.soma { sk with n := n - i / 99 } T) (fun x => (1, Float.ofInt x.toInt))
  -- filtro pela própria coluna, 10% e 50% dos valores
  let lk := (dim.col "k")
  let corte := fun (i : Nat) => if h : i < dim.nrows then (lk.get ⟨i, h⟩).getD 0 else 0
  for (nm, x) in [("10", corte 50), ("50", corte 250)] do
    let e : Expr KV .bool := col "k" <. lit x
    medir s!"t_filtro_{nm}" reps (fun i => (if i == 99 then kv.head' 1 else kv).filterE e T) (somaF "v")
    let e : Expr [("x", .int64), ("r", .uint32)] .bool := col "x" <. lit x
    medirE s!"r_filtro_{nm}" reps (fun i => nada i fun _ => filtraR .int64 sk v e T) somaRV
  -- filtro por outra coluna: `k` só acompanha
  for (nm, x) in [("10", (0.9 : Float)), ("50", 0.5)] do
    let e : Expr KV .bool := col "v" >. lit x
    medir s!"t_filtro_outra_{nm}" reps (fun i => (if i == 99 then kv.head' 1 else kv).filterE e T) (somaF "v")
    let so := kv.select sel![v := col "v"]
    let e : Expr [("v", .float64)] .bool := col "v" >. lit x
    medir s!"r_filtro_outra_{nm}" reps (fun i =>
      let q := if i == 99 then so.head' 1 else so
      let m := trueBits q.small (e.evalColT q T)
      let s := Seq.mascara sk (Buf.bytes (α := UInt8) m) T
      (s, q.filterSel (fun i => m.get i) T)) (fun p => (p.1.n, (somaF "v" p.2).2))
  -- agrupar
  medir "t_group_k" reps (fun i => ((if i == 99 then kw.head' 1 else kw).groupBy ["k"]).agg aggs![s := (col "w").sum] T) (somaI "s")
  medirE "r_group_k" reps (fun i => nada i fun _ => do
    let q ← quadro2 "k" "w" (← coluna .int64 sk.k sk.vals) (← coluna .int64 sk.k (Seq.parciais sk w T))
    pure ((q.groupBy ["k"]).agg aggs![s := (col "w").sum] T)) (somaI "s")
  medir "t_group_c" reps (fun i => ((if i == 99 then dc.head' 1 else dc).groupBy ["c"]).agg aggs![s := (col "w").sum] T) (somaI "s")
  medirE "r_group_c" reps (fun i => nada i fun _ => do
    let q ← quadro2 "c" "w" (← coluna .int32 sc.k sc.vals) (← coluna .int64 sc.k (Seq.parciais sc w T))
    pure ((q.groupBy ["c"]).agg aggs![s := (col "w").sum] T)) (somaI "s")
  -- take aleatório de uma coluna
  let ix := Seq.sorteia n.toUInt64 n.toUSize 0 (Raw.zeros32 n)
  let q1 := df.select sel![k := col "k"]
  medir "t_take" reps (fun i => let ix := if i == 99 then .empty else ix
    q1.takeFn (m := q1.nrows) (fun j => let r := (Raw.rd32 ix (USize.ofNat j.val)).toNat; if h : r < q1.nrows then ⟨r, h⟩ else j) q1.small T) (somaI "k")
  let somaB := fun (b : ByteArray) => match coluna .int64 (b.size / 8) b with | .ok c => (b.size / 8, Float.ofInt (c.sumI64 16).toInt) | .error _ => (0, 0)
  medir "r_take_busca" (min reps 3) (fun i => Seq.pega sk none (if i == 99 then .empty else ix) n T) somaB
  medir "r_atalho" reps (fun i => Seq.atalho { sk with w := 8 + i / 99 }) (fun b => (b.size, 0))
  let tab := Seq.atalho sk
  medir "r_take_atalho" (min reps 3) (fun i => Seq.pega sk (some tab) (if i == 99 then .empty else ix) n T) somaB
  -- join com metade das chaves
  medir "t_join_k" reps (fun i => (if i == 99 then kw.head' 1 else kw).join dim "k") (fun d => (d.nrows, (somaI "w" d).2 + (somaI "z" d).2))
  let junta {t : DType} (s : Seq.S) (q : DataFrame [("r", .uint32), ("z", .int64)]) (_ : Column t q.nrows) : (Seq.S × RV) :=
    let r := Seq.mantem s (b32 (q.col "r").data) w q.nrows T
    ({ n := r.2.2, k := q.nrows, w := 8, ends := r.1, vals := b64 (q.col "z").data }, ⟨s, r.2.1, r.2.2⟩)
  let somaJ := fun (p : Seq.S × RV) => (p.1.n, (somaRI p.2).2 + Float.ofInt (Seq.soma p.1 1).toInt)
  medirE "r_join_k" reps (fun i => nada i fun _ => do
    let q ← quadro2 "k" "r" (← coluna .int64 sk.k sk.vals) (← coluna .uint32 sk.k (seqo sk.k))
    let j := q.join dim "k"
    pure (junta sk (j.select sel![r := col "r", z := col "z"]) (j.col "k"))) somaJ
  medir "t_join_c" reps (fun i => (if i == 99 then dc.head' 1 else dc).join dimc "c") (fun d => (d.nrows, (somaI "w" d).2 + (somaI "z" d).2))
  medirE "r_join_c" reps (fun i => nada i fun _ => do
    let q ← quadro2 "c" "r" (← coluna .int32 sc.k sc.vals) (← coluna .uint32 sc.k (seqo sc.k))
    let j := q.join dimc "c"
    pure (junta sc (j.select sel![r := col "r", z := col "z"]) (j.col "c"))) somaJ

def main (args : List String) : IO UInt32 := do
  let T := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 16
  match args with
  | ["blocos", a, r] => blocos a r.toNat! T
  | ["seq", a, d, dc, r] => seq a d dc r.toNat! T
  | _ => IO.eprintln "uso: estudo-bs blocos ARQUIVO REPS | seq ARQUIVO DIM DIMC REPS"; return 1
  return 0
