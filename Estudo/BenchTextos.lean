import Estudo.Medir
import Estudo.Textos
open Tabulean DataFrame Estudo Estudo.Txt

/-! Medições do estudo de textos quase todos distintos. `t_` é a biblioteca de hoje; `u_`, um laço do protótipo em UTF-8 (só para comparar com
os outros laços do protótipo); `c0_`, chave de poucos bits só para a operação; `c_`, coluna guardada em 64 ou 128 bits; `f_`, C2.

  estudo-textos mede ARQUIVO DIREITA PADRAO REPS
  estudo-textos amostras ARQUIVO -/

abbrev SW : Schema := [("s", .utf8), ("w", .int64)]
abbrev SZ : Schema := [("s", .utf8), ("z", .int64)]

def paraT {n : Nat} (c : Column .utf8 n) : T := let b : StrBuf n := c.data; ⟨n, Buf.bytes b.offsets, b.data⟩
def colT (x : T) : Except String (Column .utf8 x.n) := Parquet.mkColumn .utf8 x.n { vals := x.data, offs := x.offs, valid := none }
def quadroT (x : T) : Except String (DataFrame [("s", .utf8)]) := do quadro1 "s" (← colT x)

def b64 {n : Nat} (b : Buf UInt64 n) : ByteArray := b.bytes
def bitsDe {n : Nat} (b : Column .bool n) : ByteArray := Buf.bytes (α := UInt8) b.data

/-- Chaves de uma ou duas palavras e uma coluna `w`. -/
def comChave (nm : String) (c : C) (w : ByteArray) : Except String (DataFrame [("a", .uint64), (nm, .int64)]) := do
  quadro2 "a" nm (← coluna .uint64 c.n c.a) (← coluna .int64 c.n w)
def quadro3 {a b c : DType} {n : Nat} (x y z : String) (p : Column a n) (q : Column b n) (r : Column c n) : Except String (DataFrame [(x, a), (y, b), (z, c)]) :=
  if h : n * 8 < USize.size then .ok ⟨n, .cons x p (.cons y q (.cons z r .nil)), h⟩ else .error "grande demais"
def comChave2 (nm : String) (c : C) (w : ByteArray) : Except String (DataFrame [("a", .uint64), ("b", .uint64), (nm, .int64)]) := do
  quadro3 "a" "b" nm (← coluna .uint64 c.n c.a) (← coluna .uint64 c.n c.b) (← coluna .int64 c.n w)

def grupoC (c : C) (w : ByteArray) (P : Nat) : Except String (C × DataFrame [("s", .int64)]) := do
  if c.duas then
    let g := ((← comChave2 "w" c w).groupBy ["a", "b"]).agg aggs![s := (col "w").sum] P
    pure ({ c with n := g.nrows, a := b64 (g.col "a").data, b := b64 (g.col "b").data }, g.select sel![s := col "s"])
  else
    let g := ((← comChave "w" c w).groupBy ["a"]).agg aggs![s := (col "w").sum] P
    pure ({ c with n := g.nrows, a := b64 (g.col "a").data }, g.select sel![s := col "s"])

def juntaC (c : C) (w : ByteArray) (d : C) (z : ByteArray) (P : Nat) : Except String (C × DataFrame [("w", .int64), ("z", .int64)]) := do
  if c.duas then
    let j := (← comChave2 "w" c w).joinT (← comChave2 "z" d z) ["a", "b"] .inner P
    pure ({ c with n := j.nrows, a := b64 (j.col "a").data, b := b64 (j.col "b").data }, j.select sel![w := col "w", z := col "z"])
  else
    let j := (← comChave "w" c w).joinT (← comChave "z" d z) "a" .inner P
    pure ({ c with n := j.nrows, a := b64 (j.col "a").data }, j.select sel![w := col "w", z := col "z"])

def ordenaC (c : C) (w : ByteArray) (P : Nat) : Except String (C × DataFrame [("w", .int64)]) := do
  if c.duas then
    let j := (← comChave2 "w" c w).sort [asc (col "a"), asc (col "b")] P
    pure ({ c with a := b64 (j.col "a").data, b := b64 (j.col "b").data }, j.select sel![w := col "w"])
  else
    let j := (← comChave "w" c w).sort [asc (col "a")] P
    pure ({ c with a := b64 (j.col "a").data }, j.select sel![w := col "w"])

/-- Resumo barato de um texto grande: soma dos bytes de 8 em 8. -/
def somaBytes (x : T) : Float := (Seq.somaTrecho x.data (x.data.size / 8).toUSize 0 0).toFloat

def mede (arq dir padrao : String) (reps P : Nat) : IO Unit := do
  let nada {α : Type} (k : Nat) (x : Unit → Except String α) : Except String α := if k == 99 then .error "" else x ()
  let df ← Parquet.read SW arq
  let dim ← Parquet.read SZ dir
  let q := df.select sel![s := col "s"]
  let x := paraT (df.col "s")
  let y := paraT (dim.col "s")
  let w := b64 (df.col "w").data
  let z := b64 (dim.col "z").data
  let n := x.n
  let r3 := min reps 3
  let pb := padrao.toUTF8
  let alvo := ((df.slice (n / 2) 1).toRows.head?.bind (·.1)).getD ""
  let ab := alvo.toUTF8
  let ix := Seq.sorteia n.toUInt64 n.toUSize 0 (Raw.zeros32 n)
  let ehX := fun (r : T) => (if r.offs == x.offs && r.data == x.data then 1 else 0, (0 : Float))
  let conta := fun (r : ByteArray × Nat) => (r.2, (0 : Float))
  let somaW := fun (d : DataFrame [("w", .int64)]) => (somaI "w" (d.head' 1000000)).2
  let memo ← IO.getEnv "MEM"
  if memo.isNone then IO.println s!"mem_utf8;{x.data.size};{x.offs.size};{n}"
  -- a biblioteca de hoje, e os laços do protótipo em UTF-8
  let trocado := fun (k : Nat) => if k == 99 then df.head' 1 else df
  let e : Expr SW .bool := col "s" ==. lit alvo
  medir "t_igual" reps (fun k => (trocado k).filterE e P) (fun d => (d.nrows, 0))
  medir "u_igual" reps (fun k => igual { x with n := n - k / 99 } ab P) conta
  let e : Expr SW .bool := (col "s").str.contains padrao
  medir "t_contem" reps (fun k => (⟨_, e.evalColT (trocado k) P⟩ : (m : Nat) × Column .bool m)) (fun d => (Id.run do
    let b := bitsDe d.2; let mut c := 0; for i in [0:b.size / 8] do c := c + (Seq.pop (Raw.rd64 b i.toUSize)).toNat
    for i in [b.size / 8 * 8:b.size] do c := c + (Seq.pop (rd8 b i.toUSize).toUInt64).toNat
    return c, 0))
  medir "u_contem" reps (fun k => contemU { x with n := n - k / 99 } pb P) conta
  let e : Expr SW .utf8 := (col "s").str.toUppercase
  medir "t_maiuscula" reps (fun k => (⟨_, e.evalColT (trocado k) P⟩ : (m : Nat) × Column .utf8 m)) (fun d => (d.1, somaBytes (paraT d.2)))
  let pega {σ : Schema} (d : DataFrame σ) (k : Nat) : DataFrame σ :=
    let ix := if k == 99 then .empty else ix
    d.takeFn (m := d.nrows) (fun j => let r := (Raw.rd32 ix (USize.ofNat j.val)).toNat; if h : r < d.nrows then ⟨r, h⟩ else j) d.small P
  medir "t_take" reps (fun k => pega q k) (fun d => (d.nrows, somaBytes (paraT (d.col "s"))))
  medir "u_take" reps (fun k => pegaT x (if k == 99 then .empty else ix) n P) (fun d => (d.n, somaBytes d))
  medir "t_group" r3 (fun k => ((trocado k).groupBy ["s"]).agg aggs![t := (col "w").sum] P) (fun d => (d.nrows, (somaI "t" d).2))
  let somaJ := fun (d : DataFrame [("w", .int64), ("z", .int64)]) => (somaI "w" d).2 + (somaI "z" d).2
  medir "t_join" r3 (fun k => (trocado k).joinT dim "s" .inner P) (fun d => (d.nrows, (somaI "w" d).2 + (somaI "z" d).2))
  medir "t_sort" r3 (fun k => (trocado k).sort [asc (col "s")] P) (fun d => (d.nrows, somaW (d.select sel![w := col "w"])))
  -- C1: cabe em 64 bits? em 128?
  let v0 := vistosAmostra x 4096 true
  let vT := une (vistos x P) (vistos y P)
  let tb := tabela vT
  let c1 := chaves tb x false P
  let c := if c1.ruins == 0 then c1 else chaves tb x true P
  if memo.isNone then
    IO.println s!"tab_bits;{tb.w};{c1.ruins};{if c1.ruins == 0 then 0 else c.ruins}"
    IO.println s!"mem_c1;{c.a.size + c.b.size};{c.ruins};{n}"
  if c.ruins == 0 then
    let d := chaves tb y c.duas P
    let duas := c.duas
    medir "c_vistos" reps (fun k => vistos { x with n := n - k / 99 } P) (fun b => (b.size, 0))
    medir "c_fecha" reps (fun k => chaves tb { x with n := n - k / 99 } duas P) (fun c => (c.n, 0))
    medir "c_fecha_amostra" reps (fun k => cabe { x with n := n - k / 99 } v0 duas P) (fun c => (c.elim 0 (·.n), 0))
    medir "c_abre" reps (fun k => abre { c with n := n - k / 99 } tb.inv P) ehX
    medirE "c_igual" reps (fun k => nada k fun _ => do
      let (a, bom) := chave1 tb.cod ab tb.w (min ab.size (64 / tb.w).toNat).toUSize 0 true
      let (b, _) := chave1 tb.cod ab tb.w ab.usize (min ab.size (64 / tb.w).toNat).toUSize true
      if !bom then pure 0 else
      if duas then pure ((← comChave2 "w" c w).filterE ((col "a" ==. lit a) &&& (col "b" ==. lit b)) P).nrows
      else pure ((← comChave "w" c w).filterE (col "a" ==. lit a) P).nrows) (fun m => (m, 0))
    medir "c_contem" reps (fun k => contem { c with n := n - k / 99 } pb P) conta
    let mai := mapT maiB tb.inv
    medir "c_maiuscula_tabela" reps (fun k => mapT maiB (if k == 99 then .empty else tb.inv)) (fun b => (b.size, 0))
    medir "c_maiuscula_abre" reps (fun k => abre { c with n := n - k / 99 } mai P) (fun d => (d.n, somaBytes d))
    unless duas do
      let tm := tabela ((List.range 256).foldl (fun s b => if rd8 vT b.toUSize == 1 then wr8 s (maiB b.toUInt8).toUSize 1 else s) (vazio ()))
      medir "c_recodifica" reps (fun k => recod { c with n := n - k / 99 } maiB tm P) (fun b => (b.size / 8, 0))
    medirE "c_take" reps (fun k => nada k fun _ => do
      if duas then
        let r := pega (← quadro2 "a" "b" (← coluna .uint64 n c.a) (← coluna .uint64 n c.b)) k
        pure { c with a := b64 (r.col "a").data, b := b64 (r.col "b").data }
      else
        let r := pega (← quadro1 "a" (← coluna .uint64 n c.a)) k
        pure { c with a := b64 (r.col "a").data }) (fun c => (c.n, somaBytes (abre c tb.inv 16)))
    medirE "c_group" r3 (fun k => nada k fun _ => grupoC c w P) (fun r => (r.2.nrows, (somaI "s" r.2).2))
    medirE "c_join" r3 (fun k => nada k fun _ => juntaC c w d z P) (fun r => (r.2.nrows, somaJ r.2))
    unless duas do
      -- o lado direito tem outra tabela: sem o último byte da esquerda, os códigos dos dois lados são diferentes
      let d2 := chaves (tabela (wr8 (vistos y P) 33 1)) y false P
      medirE "c_join_outra_tabela" r3 (fun k => nada k fun _ => do
        juntaC c w { d2 with a := recod d2 id tb P } z P) (fun r => (r.2.nrows, somaJ r.2))
    medirE "c_sort" r3 (fun k => nada k fun _ => ordenaC c w P) (fun r => (r.2.nrows, somaW r.2))
    -- C0: a chave é feita e desfeita dentro da operação
    medirE "c0_group" r3 (fun k => nada k fun _ => do
      let some c := cabe x v0 duas P | throw "não cabe"
      let r ← grupoC c w P
      pure (← quadroT (abre r.1 c.tb.inv P), r.2)) (fun r => (r.1.nrows, (somaI "s" r.2).2))
    medirE "c0_join" r3 (fun k => nada k fun _ => do
      let v := une v0 (vistosAmostra y 4096 true)
      let some c := cabe x v duas P | throw "não cabe"
      let d := chaves c.tb y duas P   -- linha da direita que não serve não acha par; aqui todas servem
      let r ← juntaC c w d z P
      pure (← quadroT (abre r.1 c.tb.inv P), r.2)) (fun r => (r.1.nrows, somaJ r.2))
    medirE "c0_sort" r3 (fun k => nada k fun _ => do
      let some c := cabe x v0 duas P | throw "não cabe"
      let r ← ordenaC c w P
      pure (← quadroT (abre r.1 c.tb.inv P), r.2)) (fun r => (r.1.nrows, somaW r.2))
  -- C2
  let am := x.amostra 65536 true
  medir "f_treina" r3 (fun k => treina (if k == 99 then { am with n := 1 } else am)) (fun s => (s.k, 0))
  let s := treina am
  medir "f_fecha" r3 (fun k => fecha2 s { x with n := n - k / 99 } P) (fun f => (f.data.size, 0))
  let f := fecha2 s x P
  if memo.isNone then IO.println s!"mem_c2;{f.data.size};{f.offs.size};{n}"
  let id := ident ()
  medir "f_abre" reps (fun k => abre2 s id { f with n := n - k / 99 } P) ehX
  medir "f_igual" reps (fun k => igual { f with n := n - k / 99 } (fecha2 s ⟨1, Raw.wr32 (Raw.zeros32 2) 1 ab.size.toUInt32, ab⟩ 1).data P) conta
  medir "f_contem_automato" reps (fun k => contem2 s { f with n := n - k / 99 } pb P) conta
  medir "f_contem_abrindo" reps (fun k => contemAbrindo s { f with n := n - k / 99 } pb P) conta
  medir "f_maiuscula_abre" reps (fun k => let (s, e) := maiSim s; abre2 s e { f with n := n - k / 99 } P) (fun d => (d.n, somaBytes d))
  medir "f_take" reps (fun k => pegaT f (if k == 99 then .empty else ix) n P) (fun d => (d.n, somaBytes (abre2 s id d 16)))
  medir "f_take_abre" reps (fun k => abre2 s id (pegaT f (if k == 99 then .empty else ix) n P) P) (fun d => (d.n, somaBytes d))
  medirE "f_group" r3 (fun k => nada k fun _ => do
    let g ← quadro2 "s" "w" (← colT (abre2 s id f P)) (← coluna .int64 f.n w)
    pure ((g.groupBy ["s"]).agg aggs![t := (col "w").sum] P)) (fun d => (d.nrows, (somaI "t" d).2))

/-- Quanto a tabela depende da amostra. C1: linhas que a tabela da amostra não codifica. C2: bytes comprimidos com cada amostra. -/
def amostras (arq : String) : IO Unit := do
  let df ← Parquet.read SW arq
  let x := paraT (df.col "s")
  for q in [1024, 4096, 65536, 1048576] do
    for (nm, e) in [("comeco", false), ("espalhada", true)] do
      let c := chaves (tabela (vistosAmostra x q e)) x true 16
      IO.println s!"tab_c1_{nm}_{q};{c.tb.w};{c.ruins};{x.n}"
  let tb := tabela (vistos x 16)
  IO.println s!"tab_c1_inteira;{tb.w};{(chaves tb x true 16).ruins};{x.n}"
  for b in [16384, 65536, 1048576] do
    for (nm, e) in [("comeco", false), ("espalhada", true)] do
      let a ← IO.monoNanosNow
      let s ← IO.lazyPure fun _ => treina (x.amostra b e)
      let ms := ((← IO.monoNanosNow) - a) / 1000000
      IO.println s!"tab_c2_{nm}_{b};{(fecha2 s x 16).data.size};{ms};{x.data.size}"

def main (args : List String) : IO UInt32 := do
  let P := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 16
  match args with
  | ["mede", a, d, p, r] => mede a d p r.toNat! P
  | ["amostras", a] => amostras a
  | _ => IO.eprintln "uso: estudo-textos mede ARQUIVO DIREITA PADRAO REPS | amostras ARQUIVO"; return 1
  return 0
