import Tabulean
open Tabulean DataFrame

/-! Testes de `concat`/`vstack` contra a definição (`toRows_concat`): as linhas do resultado são as
linhas dos frames, na ordem. Cobre os 7 tipos, com e sem nulos, tamanhos que não são múltiplos de 8,
frames vazios, muitos pedaços pequenos e buffers fora do comum.

`lake build concat-teste && .lake/build/bin/concat-teste`. Os argumentos que `scripts/check.sh`
passa são ignorados; `--medir` mede em vez de testar. -/

def check (nome : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "ok    " else "FALHOU"} {nome}"
  return ok

def rows {σ : Schema} (df : DataFrame σ) : List (List String) := df.toRows.map Row.toStrings

abbrev S : Schema :=
  [("b", .bool), ("i32", .int32), ("i64", .int64), ("f64", .float64), ("s", .utf8), ("f32", .float32), ("ts", .timestamp), ("d", .date),
   ("tm", .timestampMs), ("tn", .timestampNs), ("h", .time), ("de", .decimal 12 3)]

/-- Mistura determinística. -/
def rnd (a b : Nat) : Nat :=
  let x := (a * 0x9E3779B97F4A7C15 + b * 0xC2B2AE3D27D4EB4F + 0x165667B19E3779F9) % 2 ^ 64
  let x := ((x ^^^ (x >>> 31)) * 0xD6E8FEB86659FD93) % 2 ^ 64
  x ^^^ (x >>> 29)

/-- Liga os bits de sobra do último byte, que o tipo não garante serem zero. -/
def sujar {n : Nat} (b : Bitmap n) : Bitmap n :=
  if n % 8 = 0 then b
  else
    let q := n / 8
    let bytes := W8.write b.bytes q (W8.read b.bytes q ||| ((0xFF : UInt8) <<< (n % 8).toUInt8))
    if h : bytes.size = b.bytes.size then ⟨bytes, h.trans b.size_eq, h ▸ b.lt_usize⟩ else b

/-- Coluna de `n` linhas. `modo`: 0 sem bitmap, 1 com alguns nulos, 2 toda nula. -/
def coluna (t : DType) (n modo seed : Nat) (f : Nat → t.Val) (h : n * 8 < USize.size) : Column t n :=
  if modo = 0 then Column.ofFnDense n (fun i => f (rnd seed i)) h
  else
    let c := Column.ofFn n (fun i => if modo = 2 || rnd (seed + 1) i % 3 = 0 then none else some (f (rnd seed i))) h
    { c with valid := c.valid.map sujar }

def textos : Array String := #["", "a", "ação", "日本語", "🙂", "um texto mais comprido do que os outros", "x\x00y", "ß"]

def frame (n seed : Nat) (modo : Nat → Nat) : DataFrame S :=
  let n := min n 100000000
  have h : n * 8 < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.min_le_right _ _))
    (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  let b := coluna .bool n (modo 0) seed (fun x => x % 2 = 0) h
  { nrows := n, small := h,
    cols := .cons "b" { b with data := sujar b.data }
      <| .cons "i32" (coluna .int32 n (modo 1) (seed + 10) (fun x => Int32.ofNat x) h)
      <| .cons "i64" (coluna .int64 n (modo 2) (seed + 20) (fun x => Int64.ofNat x) h)
      <| .cons "f64" (coluna .float64 n (modo 3) (seed + 30) (fun x => Float.ofBits x.toUInt64) h)
      <| .cons "s" (coluna .utf8 n (modo 4) (seed + 40) (fun x => textos[x % textos.size]!) h)
      <| .cons "f32" (coluna .float32 n (modo 5) (seed + 50) (fun x => Float32.ofBits x.toUInt32) h)
      <| .cons "ts" (coluna .timestamp n (modo 6) (seed + 60) (fun x => ⟨Int64.ofNat (x % 2 ^ 50)⟩) h)
      <| .cons "d" (coluna .date n (modo 7) (seed + 70) (fun x => ⟨Int32.ofNat x⟩) h)
      <| .cons "tm" (coluna .timestampMs n (modo 6) (seed + 80) (fun x => ⟨Int64.ofNat (x % 2 ^ 40)⟩) h)
      <| .cons "tn" (coluna .timestampNs n (modo 7) (seed + 90) (fun x => ⟨Int64.ofNat (x % 2 ^ 60)⟩) h)
      <| .cons "h" (coluna .time n (modo 6) (seed + 100) (fun x => ⟨Int64.ofNat (x % 86400000000000)⟩) h)
      <| .cons "de" (coluna (.decimal 12 3) n (modo 7) (seed + 110) (fun x => ⟨Int64.ofNat (x % 10 ^ 12) - 500⟩) h) .nil }

/-- `concat` = linhas em sequência, e o número de linhas é a soma. -/
def certo {σ : Schema} (dfs : List (DataFrame σ)) : Bool :=
  let r := concat dfs
  rows r == dfs.flatMap rows && r.nrows == (dfs.map nrows).sum

/-- As colunas saíram do caminho por blocos: nenhuma usa a forma `boxed`, e o caminho rápido aceita. -/
def porBlocos : {σ : Schema} → Pieces (Cols σ) → Nat → Bool
  | [], _, _ => true
  | _ :: _, ps, m => (Column.cat? (ps.map fun p => ⟨p.1, p.2.head⟩) m).isSome && porBlocos (ps.map fun p => ⟨p.1, p.2.tail⟩) m

def tamanhos : Array Nat := #[0, 1, 3, 7, 8, 9, 15, 16, 17, 31, 63, 64, 65, 100]

/-! ## Textos com buffers fora do comum -/

def offs (xs : Array UInt32) (n : Nat) (h : n * 8 < USize.size) : Buf UInt32 (n + 1) :=
  .ofFn (n + 1) (fun i => xs[i.val]!) (TextBuf.offs_small n h)

abbrev T : Schema := [("s", .utf8)]

def texto (o : Array UInt32) (d : ByteArray) (boxed : Option (Array String) := none) (n : Nat := o.size - 1)
    (h : n * 8 < USize.size := by frame_small) : DataFrame T :=
  { nrows := n, small := h, cols := .cons "s" { data := boxed.elim (.plain { offsets := offs o n h, data := d }) .boxed, valid := none } .nil }

/-- Começa no meio do buffer e sobra texto no fim. -/
def recorte := texto #[3, 5, 5, 9] "abcdefghijkl".toUTF8 (n := 3)
/-- UTF-8 inválido, inclusive cortado no fim do trecho: cada valor é decodificado com substituição. -/
def invalido := texto #[0, 2, 3, 6, 9] ⟨#[0xE3, 0x81, 0x82, 0xFF, 0x41, 0xF0, 0x9F, 0x99, 0x82]⟩ (n := 4)
/-- Offsets fora de ordem: o caminho por blocos recusa. -/
def desordem := texto #[4, 0, 6, 2] "abcdefgh".toUTF8 (n := 3)
/-- Offsets além do fim dos bytes. -/
def alem := texto #[0, 2, 50] "abcd".toUTF8 (n := 2)
def caixa := texto #[0, 0, 0] .empty (some #["ab", "ção"]) (n := 2)

def medir (nome : String) (f : Nat → Nat) : IO Unit := do
  let mut best := 0
  for k in [0:5] do
    let t0 ← IO.monoNanosNow
    let r := f k
    if r = 12345678910 then IO.println ""
    let t1 ← IO.monoNanosNow
    if k = 0 || t1 - t0 < best then best := t1 - t0
  IO.println s!"{nome}: {best / 1000} µs"

@[noinline] def comK {α : Type} (_ : Nat) (x : α) : α := x

def medicoes : IO Unit := do
  let um := frame 1000000 1 (· % 2)
  IO.println s!"frame de {um.nrows} linhas, 7 tipos"
  medir "2 x 1.000.000" fun k => (concat (comK k [um, um])).nrows
  let d := um.slice 1 999999
  medir "2 x 999.999 (bits deslocados)" fun k => (concat (comK k [d, d])).nrows
  let peq := (List.range 10000).map fun i => frame 100 i (· % 2)
  IO.println s!"{(peq.map nrows).sum} linhas em pedaços"
  medir "10.000 x 100" fun k => (concat (comK k peq)).nrows

def main (args : List String) : IO UInt32 := do
  if args.contains "--medir" then medicoes; return 0
  let mut ok := true
  let mut ruins := 0
  let mut lentos := 0
  for caso in [0:400] do
    let k := rnd 7 caso % 6
    -- um terço sem nulo nenhum, um terço com nulos em toda parte, um terço misturado
    let dfs := (List.range k).map fun j =>
      frame tamanhos[rnd (100 + caso) j % tamanhos.size]! (caso * 1000 + j * 100)
        (fun c => match caso % 3 with | 0 => 0 | 1 => 1 | _ => rnd (caso + j) c % 3)
    unless certo dfs do ruins := ruins + 1
    unless porBlocos (dfs.map fun d => ⟨d.nrows, d.cols⟩) (dfs.map nrows).sum do lentos := lentos + 1
  ok := (← check s!"concat = linhas em sequência, 400 listas de frames de 7 tipos ({ruins} falhas)" (ruins == 0)) && ok
  ok := (← check s!"todas pelo caminho por blocos ({lentos} recusas)" (lentos == 0)) && ok
  let mut pares := 0
  for a in tamanhos do
    for b in tamanhos do
      let x := frame a (a * 31 + b) (· % 2)
      let y := frame b (a + b * 37) (fun c => (c + 1) % 3)
      unless rows (x.vstack y) == rows x ++ rows y do pares := pares + 1
  ok := (← check s!"vstack em todos os pares de tamanhos ({pares} falhas em {tamanhos.size ^ 2})" (pares == 0)) && ok
  let peq := (List.range 3000).map fun i => frame (i % 11) i (fun c => (i + c) % 3)
  ok := (← check "3.000 pedaços de 0 a 10 linhas" (certo peq)) && ok
  let g := frame 70001 5 (· % 3)
  ok := (← check "uma tarefa por coluna (mais de 65.536 linhas)" (certo [g, g.slice 3 70, g])) && ok
  let semNulos := concat [frame 9 1 (fun _ => 0), frame 5 2 (fun _ => 0)]
  ok := (← check "sem nulos na entrada, sem bitmap na saída" ((semNulos.col "i64").valid.isNone && (semNulos.col "s").valid.isNone)) && ok
  ok := (← check "lista vazia e só frames vazios" (certo ([] : List (DataFrame S)) && certo [frame 0 1 (· % 3), frame 0 2 (· % 3)])) && ok
  ok := (← check "textos que começam no meio do buffer"
    (rows (concat [recorte, recorte]) == [["de"], [""], ["fghi"], ["de"], [""], ["fghi"]])) && ok
  for (nome, x, bloco) in [("UTF-8 inválido", invalido, true), ("offsets fora de ordem", desordem, false),
      ("offsets além dos bytes", alem, false), ("forma boxed", caixa, false)] do
    let ps : Pieces (Cols T) := [⟨_, recorte.cols⟩, ⟨_, x.cols⟩]
    ok := (← check nome (certo [recorte, x, recorte] && certo [x, x] && porBlocos ps (recorte.nrows + x.nrows) == bloco)) && ok
  IO.println (if ok then "TUDO OK" else "HÁ FALHAS")
  return if ok then 0 else 1
