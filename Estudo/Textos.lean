import Estudo.Sequencias
import Std.Data.HashMap
open Tabulean DataFrame

/-! # Estudo C: textos quase todos distintos (protótipo, fora da biblioteca)

C0 e C1: cada byte vira um código de `w` bits, na ordem dos bytes, e o texto que cabe vira um número de 64 bits, ou dois. Em C0 o número é só a
chave de uma operação; em C1 ele é a coluna. C2: trechos frequentes de 1 a 8 bytes viram um byte, no estilo do FSST, e cada texto se abre sozinho.

Estes laços não estão provados (`Estudo/TextosProvas.lean` prova o que eles calculam, sobre listas); o banco de medidas confere os resultados. -/

namespace Estudo.Txt
open Raw Seq

/-- Coluna de texto do Arrow: offsets de 32 bits e bytes. Os códigos de C2 têm a mesma forma. -/
structure T where
  n : Nat
  offs : ByteArray
  data : ByteArray
  deriving Inhabited

def T.tam (x : T) : Nat := x.offs.size + x.data.size

/-! ## Bytes -/

@[inline] def rd8 (a : ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then a.uget i (by have := USize.lt_iff_toNat_lt.mp h; have := usize_le a; omega) else 0
@[inline] def wr8 (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < a.usize then a.uset i v (by have := USize.lt_iff_toNat_lt.mp h; have := usize_le a; omega) else a

theorem ok8 (a : ByteArray) (p : USize) (h : 8 ≤ a.usize ∧ p ≤ a.usize - 8) : p.toNat + 8 ≤ a.size := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  have h3 := usize_le a
  rw [USize.toNat_sub_of_le _ _ h.1] at h2
  have e : (8 : USize).toNat = 8 := by simp
  omega

/-- 8 bytes a partir de `p`, um por vez, com zeros depois do fim. -/
@[noinline] def lento (a : ByteArray) (p : USize) : UInt64 :=
  (List.range 8).foldl (fun x k => x ||| ((if h : p.toNat + k < a.size then a[p.toNat + k] else 0).toUInt64 <<< (8 * k).toUInt64)) 0

@[inline] def rdA (a : ByteArray) (p : USize) : UInt64 :=
  if h : 8 ≤ a.usize ∧ p ≤ a.usize - 8 then a.ugetUInt64LE p (ok8 a p h) else lento a p
/-- Quem escreve deixa 8 bytes de folga no fim. -/
@[inline] def wrA (a : ByteArray) (p : USize) (v : UInt64) : ByteArray :=
  if h : 8 ≤ a.usize ∧ p ≤ a.usize - 8 then a.usetUInt64LE p v (ok8 a p h) else a

theorem passo2 (p q e : USize) (h : p < e) (k : p < q) : e.toNat - q.toNat < e.toNat - p.toNat := by
  have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp k; omega

@[inline] def T.ini (x : T) (i : USize) : USize := (rd32 x.offs i).toUSize

/-! ## A tabela de largura fixa -/

/-- `cod` dá o código de cada byte, ou 0 se ele não está na tabela; `inv`, o byte de cada código. -/
structure Tab where
  w : UInt64
  cod : ByteArray
  inv : ByteArray
  deriving Inhabited

/-- Marca os bytes que aparecem em `[p, e)`. -/
def marca (a : ByteArray) (e p : USize) (s : ByteArray) : ByteArray :=
  if h : p < e then marca a e (p + 1) (wr8 s (rd8 a p).toUSize 1) else s
termination_by e.toNat - p.toNat
decreasing_by exact passo p e h

/-- 256 zeros. O argumento impede que o buffer seja guardado como constante e copiado a cada escrita. -/
def vazio (_ : Unit) : ByteArray := ByteArray.replicate 256 0

/-- Os bytes que aparecem na coluna inteira. -/
def vistos (x : T) (P : Nat) : ByteArray :=
  let m := x.data.size
  let ts := (List.range P).map fun t => tarefa P fun _ => marca x.data (cut m P (t + 1)).toUSize (cut m P t).toUSize (vazio ())
  ts.foldl (fun s t => (List.range 256).foldl (fun s b => if rd8 t.get b.toUSize == 1 then wr8 s b.toUSize 1 else s) s) (vazio ())

/-- Os bytes que aparecem em `q` linhas: as primeiras, ou espalhadas em 64 trechos. -/
def vistosAmostra (x : T) (q : Nat) (espalha : Bool) : ByteArray :=
  if espalha then
    let r := min (q / 64) (x.n / 64)
    (List.range 64).foldl (fun s t => let lo := t * (x.n - r) / 63; marca x.data (x.ini (lo + r).toUSize) (x.ini lo.toUSize) s) (vazio ())
  else marca x.data (x.ini (min q x.n).toUSize) 0 (vazio ())

def tabela (v : ByteArray) : Tab :=
  let (c, i, k) := (List.range 256).foldl (fun (c, i, k) b =>
    if rd8 v b.toUSize == 1 && k < 255 then (wr8 c b.toUSize (k + 1).toUInt8, wr8 i (k + 1).toUSize b.toUInt8, k + 1) else (c, i, k)) (vazio (), vazio (), 0)
  ⟨(k.log2 + 1).toUInt64, c, i⟩

def une (a b : ByteArray) : ByteArray := (List.range 256).foldl (fun s k => if rd8 b k.toUSize == 1 then wr8 s k.toUSize 1 else s) a

/-! ## O texto como número -/

/-- Os códigos de `[p, e)` acumulados; `bom` fica falso se algum byte não está na tabela. -/
def acumula (cod a : ByteArray) (w : UInt64) (e p : USize) (x : UInt64) (bom : Bool) : UInt64 × Bool :=
  if h : p < e then
    let c := rd8 cod (rd8 a p).toUSize
    acumula cod a w e (p + 1) ((x <<< w) ||| c.toUInt64) (bom && c != 0)
  else (x, bom)
termination_by e.toNat - p.toNat
decreasing_by exact passo p e h

/-- `[p, e)`, com até `64 / w` bytes, alinhado à esquerda. -/
@[inline] def chave1 (cod a : ByteArray) (w : UInt64) (e p : USize) (bom : Bool) : UInt64 × Bool :=
  let (x, b) := acumula cod a w e p 0 bom
  (if p < e then x <<< (64 - w * (e - p).toUInt64) else 0, b)

/-- Uma ou duas palavras por linha. `ruins` conta as linhas que não servem; elas ficam com zero. -/
def chavesGo (tb : Tab) (x : T) (duas : Bool) (cap b hi i p : USize) (o1 o2 : ByteArray) (ruins : USize) : ByteArray × ByteArray × USize :=
  if h : i < hi then
    let e := x.ini (i + 1)
    let l := e - p
    if duas then
      if l > 2 * cap then chavesGo tb x duas cap b hi (i + 1) e o1 o2 (ruins + 1) else
        let m := if l > cap then p + cap else e
        let (k1, b1) := chave1 tb.cod x.data tb.w m p true
        let (k2, b2) := chave1 tb.cod x.data tb.w e m b1
        if b2 then chavesGo tb x duas cap b hi (i + 1) e (wr64 o1 (i - b) k1) (wr64 o2 (i - b) k2) ruins
        else chavesGo tb x duas cap b hi (i + 1) e o1 o2 (ruins + 1)
    else if l > cap then chavesGo tb x duas cap b hi (i + 1) e o1 o2 (ruins + 1) else
      let (k1, b1) := chave1 tb.cod x.data tb.w e p true
      if b1 then chavesGo tb x duas cap b hi (i + 1) e (wr64 o1 (i - b) k1) o2 ruins
      else chavesGo tb x duas cap b hi (i + 1) e o1 o2 (ruins + 1)
  else (o1, o2, ruins)
termination_by hi.toNat - i.toNat
decreasing_by all_goals exact passo i hi h

/-- Uma coluna de C1: um ou dois números por linha. -/
structure C where
  n : Nat
  tb : Tab
  duas : Bool
  a : ByteArray
  b : ByteArray
  ruins : Nat
  deriving Inhabited

def chaves (tb : Tab) (x : T) (duas : Bool) (P : Nat) : C :=
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut x.n P t; let hi := cut x.n P (t + 1)
    chavesGo tb x duas (64 / tb.w).toUSize lo.toUSize hi.toUSize lo.toUSize (x.ini lo.toUSize) (zeros64 (hi - lo)) (if duas then zeros64 (hi - lo) else .empty) 0
  let ps := ts.map (·.get)
  ⟨x.n, tb, duas, cola (ps.map (·.1)) (x.n * 8), if duas then cola (ps.map (·.2.1)) (x.n * 8) else .empty, ps.foldl (fun s p => s + p.2.2.toNat) 0⟩

/-- Tenta a tabela da amostra; se alguma linha não serve, lê os bytes da coluna inteira. `none`: não cabe. -/
def cabe (x : T) (v0 : ByteArray) (duas : Bool) (P : Nat) : Option C :=
  let c := chaves (tabela v0) x duas P
  if c.ruins == 0 then some c else
  let c := chaves (tabela (vistos x P)) x duas P
  if c.ruins == 0 then some c else none

/-! ### Abrir -/

def abreK (inv : ByteArray) (w : UInt64) (x : UInt64) (o : ByteArray) (p : USize) : Nat → ByteArray × USize
  | 0 => (o, p)
  | f + 1 => if x == 0 then (o, p) else abreK inv w (x <<< w) (wr8 o p (rd8 inv (x >>> (64 - w)).toUSize)) (p + 1) f

def abreGo (c : C) (inv : ByteArray) (cap : Nat) (b hi i p : USize) (o of : ByteArray) : ByteArray × ByteArray × USize :=
  if h : i < hi then
    let (o, p) := abreK inv c.tb.w (rd64 c.a i) o p cap
    let (o, p) := if c.duas then abreK inv c.tb.w (rd64 c.b i) o p cap else (o, p)
    abreGo c inv cap b hi (i + 1) p o (wr32 of (i - b) p.toUInt32)
  else (o, of, p)
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- Junta pedaços de texto: o segundo buffer guarda o fim de cada linha, contado do começo do pedaço. -/
def colaT (n : Nat) (ps : List (ByteArray × ByteArray × USize)) (P : Nat) : T :=
  let r := ps.foldl (fun (l, s) p => (l ++ [(p, s)], s + p.2.2.toNat)) (([] : List ((ByteArray × ByteArray × USize) × Nat)), 0)
  let os : List (Task ByteArray) := r.1.map fun ((_, of, _), s) => tarefa P fun _ => if s == 0 then of else somaA of s.toUInt32 (of.size / 4).toUSize 0
  let offs := (os.foldl (fun (o, k) q => (q.get.copySlice 0 o k q.get.size false, k + q.get.size)) (zeros32 (n + 1), 4)).1
  ⟨n, offs, r.1.foldl (fun o ((d, _, m), s) => d.copySlice 0 o s m.toNat false) (ByteArray.replicate r.2 0)⟩

/-- De volta ao layout Arrow. `inv` é a tabela de leitura: trocá-la aplica uma função byte a byte. -/
def abre (c : C) (inv : ByteArray) (P : Nat) : T :=
  let cap := (64 / c.tb.w).toNat
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut c.n P t; let hi := cut c.n P (t + 1)
    abreGo c inv cap lo.toUSize hi.toUSize lo.toUSize 0 (ByteArray.replicate ((hi - lo) * cap * (if c.duas then 2 else 1)) 0) (zeros32 (hi - lo))
  colaT c.n (ts.map (·.get)) P

def maiB (b : UInt8) : UInt8 := if b ≥ 97 && b ≤ 122 then b - 32 else b
def mapT (f : UInt8 → UInt8) (a : ByteArray) : ByteArray := ⟨a.data.map f⟩

/-! ### Direto nos códigos -/

/-- O padrão `pc` (`m` códigos à direita) aparece entre os códigos de `x`? `jan` são os últimos `m` códigos lidos. -/
def achaK (w pc mk x jan : UInt64) : Nat → Bool × UInt64
  | 0 => (false, jan)
  | f + 1 => if x == 0 then (false, jan) else
      let jan := ((jan <<< w) ||| (x >>> (64 - w))) &&& mk
      if jan == pc then (true, jan) else achaK w pc mk (x <<< w) jan f

def contemGo (c : C) (pc mk : UInt64) (cap : Nat) (b hi i : USize) (o : ByteArray) (pal : UInt64) (tot : UInt64) : ByteArray × UInt64 :=
  if h : i < hi then
    let (r, j) := achaK c.tb.w pc mk (rd64 c.a i) 0 cap
    let r := if r || !c.duas then r else (achaK c.tb.w pc mk (rd64 c.b i) j cap).1
    let q := i - b
    let pal := pal ||| (r.toUInt64 <<< (q &&& 63).toUInt64)
    let tot := tot + r.toUInt64
    if q &&& 63 == 63 || i + 1 == hi then contemGo c pc mk cap b hi (i + 1) (wr64 o (q >>> 6) pal) 0 tot else contemGo c pc mk cap b hi (i + 1) o pal tot
  else (o, tot)
termination_by hi.toNat - i.toNat
decreasing_by all_goals exact passo i hi h

/-- Pedaços que começam em múltiplos de 64 linhas: cada um escreve palavras inteiras do bitmap. -/
def corte64 (n P t : Nat) : Nat := if t == P then n else cut n P t / 64 * 64

def bitsPar (n P : Nat) (f : Nat → Nat → ByteArray → ByteArray × UInt64) : ByteArray × Nat :=
  let ts : List (Task (ByteArray × UInt64)) := (List.range P).map fun t => tarefa P fun _ => let lo := corte64 n P t; let hi := corte64 n P (t + 1); f lo hi (zeros64 ((hi - lo + 63) / 64))
  let ps := ts.map (·.get)
  (cola (ps.map (·.1)) ((n + 63) / 64 * 8), ps.foldl (fun s p => s + p.2.toNat) 0)

/-- `contains` nos códigos: bitmap e quantas linhas. O padrão precisa caber numa palavra. -/
def contem (c : C) (p : ByteArray) (P : Nat) : ByteArray × Nat :=
  let (pc, bom) := acumula c.tb.cod p c.tb.w p.usize 0 0 true
  let mk : UInt64 := if c.tb.w * p.size.toUInt64 == 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< (c.tb.w * p.size.toUInt64)) - 1
  bitsPar c.n P fun lo hi o => if bom then contemGo c pc mk (64 / c.tb.w).toNat lo.toUSize hi.toUSize lo.toUSize o 0 0 else (o, 0)

def recodK (de para : UInt64) (m : ByteArray) (x a : UInt64) (l : UInt64) (bom : Bool) : Nat → UInt64 × UInt64 × Bool
  | 0 => (a, l, bom)
  | f + 1 => if x == 0 then (a, l, bom) else
      let c := rd8 m (x >>> (64 - de)).toUSize
      recodK de para m (x <<< de) ((a <<< para) ||| c.toUInt64) (l + 1) (bom && c != 0) f

/-- Uma palavra por linha: de uma tabela para outra. Linha com byte que a outra não tem não acha par: fica com todos os bits ligados. -/
def recodGo (de para : UInt64) (m : ByteArray) (a : ByteArray) (cap : Nat) (b hi i : USize) (o : ByteArray) : ByteArray :=
  if h : i < hi then
    let (x, l, bom) := recodK de para m (rd64 a i) 0 0 true cap
    recodGo de para m a cap b hi (i + 1) (wr64 o (i - b) (if bom && l * para ≤ 64 then (if l == 0 then 0 else x <<< (64 - l * para)) else 0xFFFFFFFFFFFFFFFF))
  else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- `f` byte a byte e a tabela `tb`: serve para `join` entre tabelas diferentes e para usar como chave depois de maiúscula. -/
def recod (c : C) (f : UInt8 → UInt8) (tb : Tab) (P : Nat) : ByteArray :=
  let m := (List.range 255).foldl (fun s k => let k := k + 1; if k < 2 ^ c.tb.w.toNat then wr8 s k.toUSize (rd8 tb.cod (f (rd8 c.tb.inv k.toUSize)).toUSize) else s) (vazio ())
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut c.n P t; let hi := cut c.n P (t + 1)
    recodGo c.tb.w tb.w m c.a (64 / c.tb.w).toNat lo.toUSize hi.toUSize lo.toUSize (zeros64 (hi - lo))
  cola (ts.map (·.get)) (c.n * 8)

/-! ## C2: trechos de 1 a 8 bytes trocados por um byte -/

/-- `val` e `tam`: bytes e tamanho de cada código. `um`, `dois`: código e tamanho (`tam << 8 | código`) pelo primeiro byte e pelos dois
primeiros. `hv`, `hi`: símbolos de 3 bytes ou mais, pelo espalhamento dos três primeiros. -/
structure Sim where
  k : Nat
  val : ByteArray
  tam : ByteArray
  um : ByteArray
  dois : ByteArray
  hv : ByteArray
  hi : ByteArray
  deriving Inhabited

@[inline] def masc (l : UInt64) : UInt64 := if l ≥ 8 then 0xFFFFFFFFFFFFFFFF else (1 <<< (8 * l)) - 1
@[inline] def hash3 (x : UInt64) : USize := (((x &&& 0xFFFFFF) * 0x9E3779B97F4A7C15) >>> 52).toUSize

/-- `ss` em ordem de ganho: numa colisão, fica o primeiro. -/
def montaSim (ss : Array (UInt64 × UInt64)) : Sim := Id.run do
  let mut val := zeros64 256
  let mut tam := vazio ()
  let mut um := ByteArray.replicate 1024 0
  let mut dois := ByteArray.replicate (65536 * 4) 0
  let mut hv := zeros64 4096
  let mut hi := zeros32 4096
  let mut k := 0
  for (v, l) in ss do
    if k ≥ 255 then break
    let ent := (l <<< 8 ||| k.toUInt64).toUInt32
    if l ≥ 3 then
      let h := hash3 v
      if rd32 hi h != 0 then continue
      hv := wr64 hv h v; hi := wr32 hi h ent
    else if l == 2 then dois := wr32 dois v.toUSize ent
    else um := wr32 um v.toUSize ent
    val := wr64 val k.toUSize v; tam := wr8 tam k.toUSize l.toUInt8; k := k + 1
  for b in [0:65536] do
    if rd32 dois b.toUSize == 0 then dois := wr32 dois b.toUSize (rd32 um (b % 256).toUSize)
  return ⟨k, val, tam, um, dois, hv, hi⟩

/-- O símbolo que começa o texto `x`, com `r` bytes restantes: `tam << 8 | código`, ou 0. -/
@[inline] def Sim.casa (s : Sim) (x : UInt64) (r : UInt64) : UInt32 :=
  let h := hash3 x
  let e := rd32 s.hi h
  let l := (e >>> 8).toUInt64
  if e != 0 && l ≤ r && (x &&& masc l) == rd64 s.hv h then e
  else if r ≥ 2 then rd32 s.dois (x &&& 0xFFFF).toUSize else rd32 s.um (x &&& 0xFF).toUSize

def fechaL (s : Sim) (a : ByteArray) (e p : USize) (o : ByteArray) (q : USize) : ByteArray × USize :=
  if h : p < e then
    let x := rdA a p
    let c := s.casa x (e - p).toUInt64
    let p' := p + (c >>> 8).toUSize
    if k : p < p' then fechaL s a e p' (wr8 o q c.toUInt8) (q + 1)
    else fechaL s a e (p + 1) (wr8 (wr8 o q 255) (q + 1) x.toUInt8) (q + 2)
  else (o, q)
termination_by e.toNat - p.toNat
decreasing_by
  · exact passo2 _ _ _ h k
  · exact passo p e h

def fechaGo (s : Sim) (x : T) (b hi i p : USize) (o of : ByteArray) (q : USize) : ByteArray × ByteArray × USize :=
  if h : i < hi then
    let e := x.ini (i + 1)
    let (o, q) := fechaL s x.data e p o q
    fechaGo s x b hi (i + 1) e o (wr32 of (i - b) q.toUInt32) q
  else (o, of, q)
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def fecha2 (s : Sim) (x : T) (P : Nat) : T :=
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut x.n P t; let hi := cut x.n P (t + 1)
    let p := x.ini lo.toUSize
    fechaGo s x lo.toUSize hi.toUSize lo.toUSize p (ByteArray.replicate (2 * (x.ini hi.toUSize - p).toNat) 0) (zeros32 (hi - lo)) 0
  colaT x.n (ts.map (·.get)) P

/-- Uma rodada: conta os símbolos usados e os pares vizinhos, e fica com os 255 de maior ganho. -/
def rodada (s : Sim) (x : T) : Sim := Id.run do
  let mut m : Std.HashMap (UInt64 × UInt64) Nat := {}
  for i in [0:x.n] do
    let e := x.ini (i + 1).toUSize
    let mut p := x.ini i.toUSize
    let mut ant : UInt64 × UInt64 := (0, 0)
    for _ in [0:(e - p).toNat] do
      if p ≥ e then break
      let w := rdA x.data p
      let l := (s.casa w (e - p).toUInt64 >>> 8).toUInt64
      let l := if l == 0 then 1 else l
      let v := w &&& masc l
      m := m.insert (v, l) (m.getD (v, l) 0 + (if l == 1 then 8 else l.toNat))
      if l > 1 then m := m.insert (w &&& 0xFF, 1) (m.getD (w &&& 0xFF, 1) 0 + 1)
      if ant.2 > 0 && ant.2 < 8 then
        let l2 := min 8 (ant.2 + l)
        let v2 := (ant.1 ||| (v <<< (8 * ant.2))) &&& masc l2
        m := m.insert (v2, l2) (m.getD (v2, l2) 0 + l2.toNat)
      ant := (v, l)
      p := p + l.toUSize
  let c := m.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && (a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)))
  return montaSim ((c.extract 0 2000).map (·.1))

/-- As linhas de `lo` a `hi`. -/
def T.trecho (x : T) (lo hi : Nat) : T :=
  let a := rd32 x.offs lo.toUSize
  ⟨hi - lo, somaA (x.offs.extract (lo * 4) ((hi + 1) * 4)) (0 - a) (hi + 1 - lo).toUSize 0, x.data.extract a.toNat (rd32 x.offs hi.toUSize).toNat⟩

def T.junta (xs : List T) : T :=
  colaT (xs.foldl (fun s x => s + x.n) 0) (xs.map fun x => (x.data, x.offs.extract 4 x.offs.size, x.data.usize)) 1

/-- Cerca de `bytes` de texto: das primeiras linhas, ou de 64 trechos espalhados. -/
def T.amostra (x : T) (bytes : Nat) (espalha : Bool) : T :=
  let q := min x.n (bytes * x.n / max 1 x.data.size + 1)
  if espalha then
    let r := min (max 1 (q / 64)) (x.n / 64)
    .junta ((List.range 64).map fun t => let lo := t * (x.n - r) / 63; x.trecho lo (lo + r))
  else x.trecho 0 q

def treina (a : T) : Sim := (List.range 5).foldl (fun s _ => rodada s a) (montaSim #[])

/-! ### Abrir -/

def tamL (s : Sim) (a : ByteArray) (e p l : USize) : USize :=
  if h : p < e then
    let c := rd8 a p
    if c == 255 then
      if k : p < p + 2 then tamL s a e (p + 2) (l + 1) else l
    else tamL s a e (p + 1) (l + (rd8 s.tam c.toUSize).toUSize)
  else l
termination_by e.toNat - p.toNat
decreasing_by
  · exact passo2 _ _ _ h k
  · exact passo p e h

def abreL2 (s : Sim) (esc a : ByteArray) (e p : USize) (o : ByteArray) (q : USize) : ByteArray × USize :=
  if h : p < e then
    let c := rd8 a p
    if c == 255 then
      if k : p < p + 2 then abreL2 s esc a e (p + 2) (wr8 o q (rd8 esc (rd8 a (p + 1)).toUSize)) (q + 1) else (o, q)
    else abreL2 s esc a e (p + 1) (wrA o q (rd64 s.val c.toUSize)) (q + (rd8 s.tam c.toUSize).toUSize)
  else (o, q)
termination_by e.toNat - p.toNat
decreasing_by
  · exact passo2 _ _ _ h k
  · exact passo p e h

def abreGo2 (s : Sim) (esc : ByteArray) (x : T) (b hi i p : USize) (o of : ByteArray) (q : USize) : ByteArray × ByteArray × USize :=
  if h : i < hi then
    let e := x.ini (i + 1)
    let (o, q) := abreL2 s esc x.data e p o q
    abreGo2 s esc x b hi (i + 1) e o (wr32 of (i - b) q.toUInt32) q
  else (o, of, q)
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def ident (_ : Unit) : ByteArray := (List.range 256).foldl (fun s k => wr8 s k.toUSize k.toUInt8) (vazio ())

/-- De volta ao layout Arrow. `esc` diz o que fazer com um byte solto. -/
def abre2 (s : Sim) (esc : ByteArray) (x : T) (P : Nat) : T :=
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut x.n P t; let hi := cut x.n P (t + 1)
    let p := x.ini lo.toUSize
    let m := (tamL s x.data (x.ini hi.toUSize) p 0).toNat
    abreGo2 s esc x lo.toUSize hi.toUSize lo.toUSize p (ByteArray.replicate (m + 8) 0) (zeros32 (hi - lo)) 0
  colaT x.n (ts.map (·.get)) P

/-- Maiúscula em ASCII: só as tabelas mudam. -/
def maiSim (s : Sim) : Sim × ByteArray := ({ s with val := mapT maiB s.val }, mapT maiB (ident ()))

/-! ### Direto nos códigos -/

/-- Um teste por linha, escrito como bitmap. -/
@[specialize] def linhasGo (f : USize → Bool) (b hi i : USize) (o : ByteArray) (pal tot : UInt64) : ByteArray × UInt64 :=
  if h : i < hi then
    let r := f i
    let q := i - b
    let pal := pal ||| (r.toUInt64 <<< (q &&& 63).toUInt64)
    let tot := tot + r.toUInt64
    if q &&& 63 == 63 || i + 1 == hi then linhasGo f b hi (i + 1) (wr64 o (q >>> 6) pal) 0 tot else linhasGo f b hi (i + 1) o pal tot
  else (o, tot)
termination_by hi.toNat - i.toNat
decreasing_by all_goals exact passo i hi h

/-- Os bytes de `p` a partir de `j` são os de `a` a partir de `k`? -/
def resto (a p : ByteArray) (m k j : USize) : Bool :=
  if h : j < m then if rd8 a k == rd8 p j then resto a p m (k + 1) (j + 1) else false else true
termination_by m.toNat - j.toNat
decreasing_by exact passo j m h

/-- `== p`, em UTF-8 ou nos códigos de C2 (com `p` comprimido pela mesma tabela). -/
def igual (x : T) (p : ByteArray) (P : Nat) : ByteArray × Nat :=
  bitsPar x.n P fun lo hi o => linhasGo (fun i => let a := x.ini i; x.ini (i + 1) - a == p.usize && resto x.data p p.usize a 0) lo.toUSize hi.toUSize lo.toUSize o 0 0

/-- Autômato de "contém `p`": estados de 0 a `m`, e o último não sai mais. -/
def passoA (p : ByteArray) (q : Nat) (b : UInt8) : Nat :=
  if q ≥ p.size then q else
  let l := (p.extract 0 q).push b
  ((List.range (q + 2)).reverse.find? fun k => (l.extract (q + 1 - k) (q + 1)).data == (p.extract 0 k).data).getD 0

/-- Transições por byte e por código (um byte por estado; o padrão tem menos de 255 bytes). -/
def automatoT (s : Sim) (p : ByteArray) : ByteArray × ByteArray :=
  let m := p.size + 1
  let por := (List.range (m * 256)).foldl (fun t j => wr8 t j.toUSize (passoA p (j / 256) (j % 256).toUInt8).toUInt8) (ByteArray.replicate (m * 256) 0)
  let sim := (List.range (m * 256)).foldl (fun t j =>
    let c := (j % 256).toUSize
    let v := rd64 s.val c
    let q := (List.range (rd8 s.tam c).toNat).foldl (fun q k => (rd8 por (q * 256 + ((v >>> (8 * k).toUInt64) &&& 255).toNat).toUSize).toNat) (j / 256)
    wr8 t j.toUSize q.toUInt8) (ByteArray.replicate (m * 256) 0)
  (por, sim)

def andaL (por sim a : ByteArray) (fim : USize) (e p q : USize) : Bool :=
  if h : p < e then
    if q == fim then true else
    let c := rd8 a p
    if c == 255 then
      if k : p < p + 2 then andaL por sim a fim e (p + 2) (rd8 por ((q <<< 8) ||| (rd8 a (p + 1)).toUSize)).toUSize else false
    else andaL por sim a fim e (p + 1) (rd8 sim ((q <<< 8) ||| c.toUSize)).toUSize
  else q == fim
termination_by e.toNat - p.toNat
decreasing_by
  · exact passo2 _ _ _ h k
  · exact passo p e h

/-- `contains` nos códigos de C2, sem abrir: um passo do autômato por código. -/
def contem2 (s : Sim) (x : T) (p : ByteArray) (P : Nat) : ByteArray × Nat :=
  let (por, sim) := automatoT s p
  bitsPar x.n P fun lo hi o => linhasGo (fun i => andaL por sim x.data p.usize (x.ini (i + 1)) (x.ini i) 0) lo.toUSize hi.toUSize lo.toUSize o 0 0

/-- `p` começa em alguma posição de `[k, e)`? Procura o primeiro byte e depois compara. -/
def achaB (a p : ByteArray) (f : UInt8) (e k : USize) : Bool :=
  if h : k < e then if rd8 a k == f && resto a p p.usize (k + 1) 1 then true else achaB a p f e (k + 1) else false
termination_by e.toNat - k.toNat
decreasing_by exact passo k e h

@[inline] def temB (a p : ByteArray) (e k : USize) : Bool := e - k ≥ p.usize && achaB a p (rd8 p 0) (e - p.usize + 1) k

/-- O mesmo laço em UTF-8, para comparar. -/
def contemU (x : T) (p : ByteArray) (P : Nat) : ByteArray × Nat :=
  bitsPar x.n P fun lo hi o => linhasGo (fun i => temB x.data p (x.ini (i + 1)) (x.ini i)) lo.toUSize hi.toUSize lo.toUSize o 0 0

def linhasP (ras of p : ByteArray) (m j a : USize) (pal c : UInt64) : UInt64 × UInt64 :=
  if h : j < m then
    let e := (rd32 of j).toUSize
    let r := temB ras p e a
    linhasP ras of p m (j + 1) e (pal ||| (r.toUInt64 <<< j.toUInt64)) (c + r.toUInt64)
  else (pal, c)
termination_by m.toNat - j.toNat
decreasing_by exact passo j m h

/-- `contains` abrindo 64 linhas por vez num rascunho reaproveitado. -/
def contemBl (s : Sim) (id : ByteArray) (x : T) (p : ByteArray) (hi b i : USize) (ras of o : ByteArray) (tot : UInt64) : ByteArray × UInt64 :=
  if h : i < hi then
    let e := if i + 64 < hi then i + 64 else hi
    if k : i < e then
      let a := x.ini i
      let nec := (x.ini e - a).toNat * 8 + 8
      let ras := if ras.size < nec then ByteArray.replicate (2 * nec) 0 else ras
      let (ras, of, _) := abreGo2 s id x i e i a ras of 0
      let (pal, c) := linhasP ras of p (e - i) 0 0 0 0
      contemBl s id x p hi b e ras of (wr64 o ((i - b) >>> 6) pal) (tot + c)
    else (o, tot)
  else (o, tot)
termination_by hi.toNat - i.toNat
decreasing_by exact passo2 _ _ _ h k

def contemAbrindo (s : Sim) (x : T) (p : ByteArray) (P : Nat) : ByteArray × Nat :=
  bitsPar x.n P fun lo hi o => contemBl s (ident ()) x p hi.toUSize lo.toUSize lo.toUSize .empty (zeros32 64) o 0

/-! ### `take` -/

def tamGo2 (x : T) (ix : ByteArray) (b hi i q : USize) (of : ByteArray) : ByteArray × USize :=
  if h : i < hi then
    let r := (rd32 ix i).toUSize
    let q := q + (x.ini (r + 1) - x.ini r)
    tamGo2 x ix b hi (i + 1) q (wr32 of (i - b) q.toUInt32)
  else (of, q)
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def copia (a : ByteArray) (e p : USize) (o : ByteArray) (q : USize) : ByteArray :=
  if h : p < e then
    if k : p < p + 8 then copia a e (p + 8) (wrA o q (rdA a p)) (q + 8) else o
  else o
termination_by e.toNat - p.toNat
decreasing_by exact passo2 _ _ _ h k

def pegaTGo (x : T) (ix : ByteArray) (hi i q : USize) (o : ByteArray) : ByteArray :=
  if h : i < hi then
    let r := (rd32 ix i).toUSize
    let a := x.ini r
    let e := x.ini (r + 1)
    pegaTGo x ix hi (i + 1) (q + (e - a)) (copia x.data e a o q)
  else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- As linhas `ix` (`u32`). Os bytes são copiados como estão: serve para UTF-8 e para C2. -/
def pegaT (x : T) (ix : ByteArray) (m P : Nat) : T :=
  let ts := (List.range P).map fun t => tarefa P fun _ =>
    let lo := cut m P t; let hi := cut m P (t + 1)
    let (of, q) := tamGo2 x ix lo.toUSize hi.toUSize lo.toUSize 0 (zeros32 (hi - lo))
    (pegaTGo x ix hi.toUSize lo.toUSize 0 (ByteArray.replicate (q.toNat + 8) 0), of, q)
  colaT m (ts.map (·.get)) P

end Estudo.Txt
