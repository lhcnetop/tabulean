import Tabulean
open Tabulean DataFrame
open Tabulean.IO (gb rdu32 wru32 rdu64 wru64)

/-! # Estudo: texto com dicionário e colunas em blocos (protótipo, fora da biblioteca)

Um `DictCol` guarda um código `int32` por linha e os textos distintos. As operações usam os kernels da própria biblioteca
sobre os códigos, para a comparação com o texto simples ser justa. `Estudo/Bench.lean` mede; o desenho está em
`frentes/plano-colunas.md` (fora do repositório). -/

namespace Estudo
open Parquet

/-! ## A coluna e o que ela denota -/

structure DictCol (n : Nat) where
  {d : Nat}
  codes : Column .int32 n
  dict : Column .utf8 d

namespace DictCol
variable {n : Nat}

/-- Denotação: a mesma de uma coluna de texto. Código fora do dicionário conta como nulo. -/
def get (c : DictCol n) (i : Fin n) : Option String :=
  (c.codes.get i).bind fun k => if h : k.toInt.toNat < c.d then c.dict.get ⟨k.toInt.toNat, h⟩ else none

/-- Escolher linhas só mexe nos códigos. -/
def gather {m : Nat} (c : DictCol n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : DictCol m :=
  { codes := c.codes.gather idx h, dict := c.dict }

theorem get_gather {m : Nat} (c : DictCol n) (idx : Fin m → Fin n) (h) (j : Fin m) : (c.gather idx h).get j = c.get (idx j) := by
  simp only [get, gather, Column.get_gather]; rfl

/-- Uma função de texto que nunca dá nulo é calculada uma vez por valor do dicionário. -/
theorem get_mapDict (c : DictCol n) (dict' : Column .utf8 c.d) (f : String → String) (hf : ∀ k, dict'.get k = (c.dict.get k).map f) (i : Fin n) :
    ({ codes := c.codes, dict := dict' } : DictCol n).get i = (c.get i).map f := by
  simp only [get]
  cases c.codes.get i with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    split
    · exact hf _
    · rfl

/-- Sem repetidos no dicionário e com códigos válidos, comparar textos é comparar códigos. -/
theorem get_eq_iff (c : DictCol n) (i j : Fin n) (k l : Int32) (hi : c.codes.get i = some k) (hj : c.codes.get j = some l)
    (hk : k.toInt.toNat < c.d) (hl : l.toInt.toNat < c.d) (inj : ∀ a b : Fin c.d, c.dict.get a = c.dict.get b → a = b) :
    c.get i = c.get j ↔ k.toInt.toNat = l.toInt.toNat := by
  simp only [get, hi, hj, Option.bind_some, dite_eq_left hk, dite_eq_left hl]
  exact ⟨fun h => congrArg Fin.val (inj _ _ h), fun h => by congr 1; exact Fin.ext h⟩

end DictCol

/-! ## Textos distintos por tabela de hash -/

@[inline] def fin (h : UInt64) : UInt64 := let x := h * 0x9E3779B97F4A7C15; x ^^^ (x >>> 32)

/-- Entrada da tabela: 32 bits altos do hash e código + 1. Devolve a casa do texto igual ou a primeira vazia. -/
def probe {n m : Nat} (a : StrBuf n) (firsts tab : ByteArray) (mask : USize) (b : StrBuf m) (j : Fin m) (h : UInt64) (p : USize) : Nat → USize
  | 0 => p
  | f + 1 =>
    let e := Raw.rd64 tab p
    if e == 0 then p
    else if (e >>> 32) == (h >>> 32) &&
        (let r := (Raw.rd32 firsts ((e &&& 0xFFFFFFFF).toUSize - 1)).toNat
         if hr : r < n then a.eqRow b ⟨r, hr⟩ j else false) then p
    else probe a firsts tab mask b j h ((p + 1) &&& mask) f

def vazia (tab : ByteArray) (mask p : USize) : Nat → USize
  | 0 => p
  | f + 1 => if Raw.rd64 tab p == 0 then p else vazia tab mask ((p + 1) &&& mask) f

@[inline] def entrada (h : UInt64) (c : USize) : UInt64 := ((h >>> 32) <<< 32) ||| (c.toUInt64 + 1)

def rehash {n : Nat} (a : StrBuf n) (firsts : ByteArray) (mask c cnt : USize) (tab : ByteArray) : Nat → ByteArray
  | 0 => tab
  | f + 1 =>
    if c < cnt then
      let r := (Raw.rd32 firsts c).toNat
      if hr : r < n then
        let h := fin (a.hashRow ⟨r, hr⟩)
        rehash a firsts mask (c + 1) cnt (Raw.wr64 tab (vazia tab mask (h.toUSize &&& mask) (mask.toNat + 1)) (entrada h c)) f
      else tab
    else tab

structure Enc where
  tab : ByteArray
  mask : USize
  firsts : ByteArray     -- u32: primeira linha de cada código
  count : Nat
  codes : ByteArray      -- u32 por linha
  inteiro : Bool         -- falso: passou de `limite` e parou

def encGo {n : Nat} (a : StrBuf n) (limite : USize) (tab firsts codes : ByteArray) (mask i cnt : USize) : Nat → Enc
  | 0 => ⟨tab, mask, firsts, cnt.toNat, codes, true⟩
  | f + 1 =>
    if hi : i.toNat < n then
      let j : Fin n := ⟨i.toNat, hi⟩
      let h := fin (a.hashRow j)
      let p := probe a firsts tab mask a j h (h.toUSize &&& mask) (mask.toNat + 1)
      let e := Raw.rd64 tab p
      if e != 0 then encGo a limite tab firsts (Raw.wr32 codes i ((e &&& 0xFFFFFFFF).toUInt32 - 1)) mask (i + 1) cnt f
      else if cnt ≥ limite then ⟨tab, mask, firsts, cnt.toNat, codes, false⟩
      else
        let tab := Raw.wr64 tab p (entrada h cnt)
        let firsts := Raw.wr32 firsts cnt i.toUInt32
        let codes := Raw.wr32 codes i cnt.toUInt32
        if (cnt + 1) * 2 > mask then
          let mask' := mask * 4 + 3
          encGo a limite (rehash a firsts mask' 0 (cnt + 1) (Raw.zeros64 (mask'.toNat + 1)) (cnt.toNat + 1)) firsts codes mask' (i + 1) (cnt + 1) f
        else encGo a limite tab firsts codes mask (i + 1) (cnt + 1) f
    else ⟨tab, mask, firsts, cnt.toNat, codes, true⟩

/-- Código de cada linha, na ordem da primeira aparição. Para se passar de `limite` valores distintos. -/
def encode {n : Nat} (a : StrBuf n) (limite : Nat := n) : Enc :=
  encGo a limite.toUSize (Raw.zeros64 1024) (Raw.zeros32 (min n limite + 1)) (Raw.zeros32 n) 1023 0 0 n

/-- Código em `a` do texto de cada linha de `b`, ou -1. -/
def lookupGo {n m : Nat} (a : StrBuf n) (e : Enc) (b : StrBuf m) (o i : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    if hi : (o + i).toNat < m then
      let j : Fin m := ⟨(o + i).toNat, hi⟩
      let h := fin (b.hashRow j)
      let x := Raw.rd64 e.tab (probe a e.firsts e.tab e.mask b j h (h.toUSize &&& e.mask) (e.mask.toNat + 1))
      lookupGo a e b o (i + 1) (Raw.wr32 out i ((x &&& 0xFFFFFFFF).toUInt32 - 1)) f
    else out

/-- `f lo len` em `T` tarefas, juntos num buffer de `n` palavras de 4 bytes. -/
def emTarefas (n T w : Nat) (f : Nat → Nat → ByteArray) : ByteArray :=
  let B := (n + T - 1) / T
  let ts := (List.range T).map fun t => let lo := min (t * B) n; let len := min B (n - lo); (lo, len, Task.spawn fun _ => f lo len)
  ts.foldl (fun o (lo, len, tk) => tk.get.copySlice 0 o (lo * w) (len * w) false) (ByteArray.replicate (n * w) 0)

def lookup {n m : Nat} (a : StrBuf n) (e : Enc) (b : StrBuf m) (T : Nat) : ByteArray :=
  emTarefas m T 4 fun lo len => lookupGo a e b lo.toUSize 0 (Raw.zeros32 len) len

/-! ## Ler Parquet guardando os códigos -/

structure Bloco where
  rows : Nat
  codes : ByteArray
  dict : Dict

def maxU32 (b : ByteArray) (i : USize) (m : UInt32) : Nat → UInt32
  | 0 => m
  | f + 1 => maxU32 b (i + 1) (max m (Raw.rd32 b i)) f

def codesPage (optional : Bool) (dict : Option Dict) (pg : Page) (pb : PageBuf) : Except String ByteArray := do
  let some d := dict | throw "sem página de dicionário"
  unless pg.enc == 2 || pg.enc == 8 do throw "página sem dicionário"
  let (_, pres) ← if optional then IO.K.defLevels pb.lb pb.ls pb.le pg.nv else pure (.empty, pg.nv)
  if pres != pg.nv then throw "protótipo: sem nulos"
  let idx ← IO.K.indices pb.vb (pb.vs + 1) pb.ve (gb pb.vb pb.vs).toNat pres
  if pres > 0 && (maxU32 idx 0 0 pres).toNat ≥ d.n then throw "índice de dicionário fora do intervalo"
  pure idx

/-- Um bloco de códigos, com o seu dicionário, por row group de `fm`. -/
def readDictFm (bs : ByteArray) (fm : FileMeta) (nm : String) (par : Bool) : Except String (Array Bloco) := do
  let leaf ← checkColumn fm nm .utf8
  let opt := leaf.rep == 1
  let mut ts : Array (Task (Except String Bloco)) := #[]
  for (rows, cms) in fm.rowGroups do
    let some cm := cms.find? (·.name == nm) | throw "coluna ausente"
    let ch ← scanChunk bs cm 0 rows
    let dT : Task (Except String (Option Dict)) := match ch.dict with
      | none => Task.pure (.ok none)
      | some dp => spawnIf par fun _ => (decodeDict .utf8 bs ch.codec dp).map some
    let ps := ch.pages.toList.map fun pg =>
      let f (d : Except String (Option Dict)) : Except String ByteArray := do codesPage opt (← d) pg (← pageBuf opt bs ch.codec pg)
      if par then dT.map f else Task.pure (f dT.get)
    let junta (cs : List (Except String ByteArray)) : Except String Bloco := do
      let some d := (← dT.get) | throw "sem página de dicionário"
      let mut o := ByteArray.replicate (4 * rows) 0
      for (pg, c) in ch.pages.toList.zip cs do
        o := (← c).copySlice 0 o (4 * pg.row) (4 * pg.nv) false
      pure { rows, codes := o, dict := d }
    ts := ts.push (if par then Task.mapList junta ps else Task.pure (junta (ps.map Task.get)))
  ts.mapM (·.get)

def readDict (bs : ByteArray) (nm : String) (par : Bool) : Except String (Array Bloco) := do readDictFm bs (← readFooter bs) nm par

def col32 (n : Nat) (b : ByteArray) : Except String (Column .int32 n) := mkColumn .int32 n { vals := b, offs := .empty, valid := none }
def colTxt (d : Dict) : Except String (Column .utf8 d.n) := mkColumn .utf8 d.n { vals := d.vals, offs := d.offs, valid := none }

/-- As linhas `ix` (`u32`) de uma coluna de texto. -/
def pega {d : Nat} (c : Column .utf8 d) (ix : ByteArray) (m T : Nat) : Except String (Column .utf8 m) :=
  if h : m * 8 < USize.size then
    let a := Array.ofFn (n := m) fun j => (Raw.rd32 ix j.val.toUSize).toNat
    .ok (c.takeOpt a (by simp [a]) h T)
  else .error "grande demais"

def remap (mapa codes : ByteArray) (base i : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => remap mapa codes base (i + 1) (Raw.wr32 out i (Raw.rd32 mapa (base + (Raw.rd32 codes i).toUSize))) f

/-- O mapa dos dicionários dos blocos para um só: `(dicionário, mapa, começo de cada bloco no mapa)`. -/
def mapaGlobal (bl : Array Bloco) : Except String ((d : Nat) × Column .utf8 d × ByteArray × Array Nat) := do
  let ps ← bl.toList.mapM fun b => do pure (⟨b.dict.n, ← colTxt b.dict⟩ : (n : Nat) × Column .utf8 n)
  let m := (ps.map (·.1)).sum
  if h : m * 8 < USize.size then
    let todos := Column.cat (t := .utf8) ps m h
    let e := encode (n := m) todos.data
    let dict ← pega todos e.firsts e.count 16
    pure ⟨e.count, dict, e.codes, (bl.foldl (fun (a, s) b => (a.push s, s + b.dict.n)) (#[], 0)).1⟩
  else throw "grande demais"

/-- Reescreve os códigos dos blocos para o dicionário único, num buffer só. -/
def unifica (bl : Array Bloco) (n : Nat) (g : (d : Nat) × Column .utf8 d × ByteArray × Array Nat) : Except String (DictCol n) := do
  let ts := bl.toList.zipWith (fun b s => (b.rows, Task.spawn fun _ => remap g.2.2.1 b.codes s.toUSize 0 (Raw.zeros32 b.rows) b.rows)) g.2.2.2.toList
  let (o, _) := ts.foldl (fun (o, r) (k, t) => (t.get.copySlice 0 o (4 * r) (4 * k) false, r + k)) (ByteArray.replicate (4 * n) 0, 0)
  pure { codes := ← col32 n o, dict := g.2.1 }

/-! ## Escolha automática -/

/-- Guarda os códigos se todas as páginas usam o dicionário e cada valor aparece, em média, ao menos `rep` vezes. -/
def usaDict (ch : Chunk) (rows : Nat) (rep : Nat := 4) : Bool :=
  match ch.dict with
  | none => false
  | some dp => ch.pages.all (fun p => p.enc == 2 || p.enc == 8) && dp.n * rep ≤ rows

/-- Distintos no arquivo, pelos dicionários de dois row groups e os valores que eles têm em comum (`n₁ n₂ / comuns`). -/
def estimaPar (a b : Dict) : Except String Nat := do
  let x ← colTxt a
  let y ← colTxt b
  let l := lookup (n := a.n) x.data (encode (n := a.n) x.data) (m := b.n) y.data 1
  let comuns := (List.range b.n).foldl (fun k i => if Raw.rd32 l i.toUSize == 0xFFFFFFFF then k else k + 1) 0
  pure (a.n * b.n / max 1 comuns)

/-- A decisão para o arquivo todo: os dicionários somados são pequenos, ou a estimativa diz que, unidos, serão. -/
def usaDictArquivo (rows : Nat) (dicts : Array Dict) (rep : Nat := 4) : Except String Bool := do
  if dicts.foldl (· + ·.n) 0 * rep ≤ rows then return true
  match dicts[0]?, dicts[dicts.size / 2]? with
  | some a, some b => if dicts.size < 2 then pure false else pure ((← estimaPar a b) * rep ≤ rows)
  | _, _ => pure false

/-- Codifica texto simples em blocos, um por tarefa; falta juntar os dicionários. -/
def codificaBlocos (cs : List ((n : Nat) × Column .utf8 n)) : Except String (Array Bloco) := do
  let ts := cs.map fun ⟨n, c⟩ => Task.spawn fun _ => (do
    let e := encode (n := n) c.data
    let d ← pega c e.firsts e.count 1
    let t : StrBuf e.count := d.data
    pure { rows := n, codes := e.codes, dict := { vals := t.data, offs := t.offsets.bytes, n := e.count } } : Except String Bloco)
  (← ts.mapM (·.get)).toArray |> pure

/-- Distintos estimados por uma amostra de `k` linhas espalhadas (Chao1: `u + f1² / (2 f2)`). -/
def estima {n : Nat} (s : StrBuf n) (k : Nat := 16384) : Nat :=
  let k := min k n
  if hn : 0 < n then
    if h : k * 8 < USize.size then
      let a := StrBuf.take (m := k) s (fun j => ⟨(j.val * n / k + (j.val * 2654435761 % (n / k + 1))) % n, Nat.mod_lt _ hn⟩) (fun _ => true) h 1
      let e := encode a
      let cont := (List.range k).foldl (fun c i => c.modify (Raw.rd32 e.codes i.toUSize).toNat (· + 1)) (Array.replicate e.count 0)
      let f1 := cont.countP (· == 1)
      let f2 := cont.countP (· == 2)
      min n (e.count + f1 * f1 / (2 * max f2 1))
    else n
  else 0

/-! ## Acesso aleatório: contíguo e em blocos -/

def takeC (a ix : ByteArray) (o j : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => takeC a ix o (j + 1) (Raw.wr64 out j (Raw.rd64 a (Raw.rd32 ix (o + j)).toUSize)) f

/-- Blocos do mesmo tamanho, `2^20` linhas: o bloco sai de um deslocamento. -/
def takeU (bl : Array ByteArray) (ix : ByteArray) (o j : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let i := Raw.rd32 ix (o + j)
    let b := (i >>> 20).toUSize
    let x := if h : b.toNat < bl.size then Raw.rd64 (bl.uget b h) (i &&& 0xFFFFF).toUSize else 0
    takeU bl ix o (j + 1) (Raw.wr64 out j x) f

@[inline] def acha (ini : ByteArray) (i : UInt32) (b : USize) : USize :=
  if Raw.rd32 ini (b + 1) ≤ i then (if Raw.rd32 ini (b + 2) ≤ i then b + 2 else b + 1) else b

/-- Blocos de qualquer tamanho a partir de `2^16` linhas: uma tabela por `2^16` linhas dá o bloco, com até dois passos de correção. -/
def takeV (bl : Array ByteArray) (ini tab ix : ByteArray) (o j : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 =>
    let i := Raw.rd32 ix (o + j)
    let b := acha ini i (Raw.rd32 tab (i >>> 16).toUSize).toUSize
    let x := if h : b.toNat < bl.size then Raw.rd64 (bl.uget b h) (i - Raw.rd32 ini b).toUSize else 0
    takeV bl ini tab ix o (j + 1) (Raw.wr64 out j x) f

def take4 (a ix : ByteArray) (o j : USize) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => take4 a ix o (j + 1) (Raw.wr32 out j (Raw.rd32 a (Raw.rd32 ix (o + j)).toUSize)) f

/-- Texto contíguo com posições de 32 bits (`larg = false`) ou de 64: cópia de textos de até 16 bytes, em palavras. -/
def takeTxt (larg : Bool) (offs d ix : ByteArray) (o j p : USize) (out oo : ByteArray) : Nat → ByteArray × ByteArray
  | 0 => (out, oo)
  | f + 1 =>
    let i := (Raw.rd32 ix (o + j)).toUSize
    let a := if larg then (Raw.rd64 offs i).toUSize else (Raw.rd32 offs i).toUSize
    let z := if larg then (Raw.rd64 offs (i + 1)).toUSize else (Raw.rd32 offs (i + 1)).toUSize
    let out := wru64 (wru64 out p (rdu64 d a)) (p + 8) (rdu64 d (a + 8))
    takeTxt larg offs d ix o (j + 1) (p + (z - a)) out (Raw.wr32 oo (j + 1) (p + (z - a)).toUInt32) f

def takeTxtU (offs ds : Array ByteArray) (ix : ByteArray) (o j p : USize) (out oo : ByteArray) : Nat → ByteArray × ByteArray
  | 0 => (out, oo)
  | f + 1 =>
    let i := Raw.rd32 ix (o + j)
    let b := (i >>> 20).toUSize
    let r := (i &&& 0xFFFFF).toUSize
    if h : b.toNat < offs.size ∧ b.toNat < ds.size then
      let a := (Raw.rd32 (offs.uget b h.1) r).toUSize
      let z := (Raw.rd32 (offs.uget b h.1) (r + 1)).toUSize
      let out := wru64 (wru64 out p (rdu64 (ds.uget b h.2) a)) (p + 8) (rdu64 (ds.uget b h.2) (a + 8))
      takeTxtU offs ds ix o (j + 1) (p + (z - a)) out (Raw.wr32 oo (j + 1) (p + (z - a)).toUInt32) f
    else (out, oo)

/-! ## Largura dos códigos: 8, 16 ou 32 bits -/

/-- Código `i` num buffer de códigos de `w` bytes. -/
@[inline] def cod (w : Nat) (b : ByteArray) (i : USize) : USize :=
  match w with
  | 1 => (IO.gbu b i).toUSize
  | 2 => (IO.gbu b (i <<< 1)).toUSize ||| ((IO.gbu b ((i <<< 1) + 1)).toUSize <<< 8)
  | _ => (Raw.rd32 b i).toUSize

@[inline] def poe (w : Nat) (b : ByteArray) (i : USize) (v : USize) : ByteArray :=
  match w with
  | 1 => IO.wru8 b i v.toUInt8
  | 2 => IO.wru8 (IO.wru8 b (i <<< 1) v.toUInt8) ((i <<< 1) + 1) (v >>> 8).toUInt8
  | _ => Raw.wr32 b i v.toUInt32

/-- As linhas `ix` dos códigos de `w` bytes. -/
@[specialize] def takeCod (le : ByteArray → USize → USize) (poe : ByteArray → USize → USize → ByteArray) (a ix : ByteArray) (o j : USize)
    (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => takeCod le poe a ix o (j + 1) (poe out j (le a (Raw.rd32 ix (o + j)).toUSize)) f

/-- Copia os códigos `o, o+1, …` de uma largura para outra. -/
@[specialize] def copiaCod (le : ByteArray → USize → USize) (poe : ByteArray → USize → USize → ByteArray) (a : ByteArray) (o j : USize)
    (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | f + 1 => copiaCod le poe a o (j + 1) (poe out j (le a (o + j))) f

/-- Soma de `v` por código, o laço central de um `group_by`. -/
@[specialize] def somaCod (le : ByteArray → USize → USize) (a v : ByteArray) (i fim : USize) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | f + 1 =>
    if i < fim then
      let c := le a i
      somaCod le a v (i + 1) fim (Raw.wr64 acc c (Float.ofBits (Raw.rd64 acc c) + Float.ofBits (Raw.rd64 v i)).toBits) f
    else acc

/-! ## Conferir em vez de acreditar: a coluna está em ordem? -/

def crescente (a : ByteArray) (i fim : USize) (ant : Int64) : Nat → Bool
  | 0 => true
  | f + 1 =>
    if i < fim then
      let x := (Raw.rd64 a i).toInt64
      if ant ≤ x then crescente a (i + 1) fim x f else false
    else true

end Estudo
