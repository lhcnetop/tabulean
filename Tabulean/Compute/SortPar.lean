import Tabulean.Compute.Sort

/-! # Radix em paralelo

`sortPairs` ordena pares (chave, linha) pela chave, de forma estável, em `T` tarefas:

1. uma amostra das chaves dá 31 cortes, que separam 32 faixas de tamanho parecido;
2. cada tarefa separa um trecho dos pares pelas faixas, sem mudar a ordem dentro de cada uma;
3. cada faixa junta os seus pedaços, na ordem dos trechos, e é ordenada pelo radix em série;
4. as faixas são coladas.

Chaves iguais caem na mesma faixa. Nada aqui é provado nem precisa ser: `checkPerm`
(`Api/SortFast.lean`) confere a permutação. -/

namespace Tabulean.Radix
open Raw

/-- Mínimo, máximo e bits que mudam (em relação a `k0`) das chaves `[i, m)`. -/
def rangeGo (keys : ByteArray) (k0 : UInt64) (i m : USize) (mn mx df : UInt64) : UInt64 × UInt64 × UInt64 :=
  if i < m then
    let k := rd64 keys i
    rangeGo keys k0 (i + 1) m (if k < mn then k else mn) (if k > mx then k else mx) (df ||| (k ^^^ k0))
  else (mn, mx, df)
termination_by m.toNat - i.toNat
decreasing_by
  have h : i < m := by assumption
  rw [usize_toNat_succ i m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Zeros à direita de `x` (até `k`). -/
def lowZeros (x : UInt64) : Nat → UInt64
  | 0 => 0
  | k + 1 => if x &&& 1 == 1 then 0 else lowZeros (x >>> 1) k + 1

/-- Menor chave, `maior - menor` e quantos bits à direita são iguais em todas. -/
def keyRange (keys : ByteArray) (m : USize) : UInt64 × UInt64 × UInt64 :=
  let (mn, mx, df) := rangeGo keys (rd64 keys 0) 0 m 0xFFFFFFFFFFFFFFFF 0 0
  (mn, mx - mn, lowZeros df 63)

/-- O radix em série: linhas `idx[0, m)` na ordem de `keys`. Os bits à direita iguais em todas as chaves
são pulados: um texto curto, por exemplo, só ocupa os primeiros bytes da sua chave.
O resultado tem o tamanho de `idx`: quem chama ainda escreve os nulos depois de `m`. -/
def sortPairsSeq (keys idx : ByteArray) (m : USize) : ByteArray :=
  if m ≤ 1 then idx else
    let (mn, range, sh) := keyRange keys m
    if range == 0 then idx
    else passes 6 keys idx (zeros64 m.toNat) (ByteArray.replicate idx.size 0) m mn range sh

@[inline] def rd8 (a : ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then a.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (usize_le a)) else 0
@[inline] def wr8 (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < a.usize then a.uset i v (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (usize_le a)) else a

/-- Número de faixas. -/
def nBuckets : Nat := 32

/-- 1 se o corte `i` é `≤ k`, senão 0. -/
@[inline] def leCut (cuts : ByteArray) (i : USize) (k : UInt64) : USize := (decide (rd64 cuts i ≤ k)).toUInt64.toUSize

/-- Faixa da chave `k`: quantos dos 31 cortes são `≤ k`. A busca binária é feita com somas, sem desvios: a
resposta de cada comparação é imprevisível, e errar o desvio custaria mais do que a conta. -/
@[inline] def bucketOf (cuts : ByteArray) (k : UInt64) : USize :=
  let b := leCut cuts 15 k <<< 4
  let b := b + leCut cuts (b + 7) k <<< 3
  let b := b + leCut cuts (b + 3) k <<< 2
  let b := b + leCut cuts (b + 1) k <<< 1
  b + leCut cuts b k

/-- `f` em `[i, hi)`, por índice `USize`. -/
@[specialize] def foldU {β : Type} (f : β → USize → β) (i hi : USize) (acc : β) : β :=
  if i < hi then foldU f (i + 1) hi (f acc i) else acc
termination_by hi.toNat - i.toNat
decreasing_by
  have h : i < hi := by assumption
  rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Os cortes: de 1024 chaves espaçadas, uma a cada 32. -/
def cutsOf (keys : ByteArray) (m : USize) : ByteArray :=
  let st := m / 1024
  let (sk, si) := foldU (fun (a : ByteArray × ByteArray) j => (wr64 a.1 j (rd64 keys (j * st)), wr32 a.2 j j.toUInt32)) 0 1024
    (zeros64 1024, zeros32 1024)
  let o := sortPairsSeq sk si 1024
  -- o radix usa `sk` como rascunho: as chaves são lidas de novo da origem
  foldU (fun a j => wr64 a j (rd64 keys ((rd32 o ((j + 1) * 32)).toUSize * st))) 0 31 (zeros64 31)

/-- Faixa de cada par de `[lo, hi)`, e quantos há em cada uma. -/
def labelGo (keys cuts : ByteArray) (lo j m : USize) (lab cnt : ByteArray) : ByteArray × ByteArray :=
  if j < m then
    let b := bucketOf cuts (rd64 keys (lo + j))
    labelGo keys cuts lo (j + 1) m (wr8 lab j b.toUInt8) (wr64 cnt b (rd64 cnt b + 1))
  else (lab, cnt)
termination_by m.toNat - j.toNat
decreasing_by
  have h : j < m := by assumption
  rw [usize_toNat_succ j m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Leva cada par ao lugar da sua faixa. -/
def splitGo (keys idx lab : ByteArray) (lo j m : USize) (pos dk di : ByteArray) : ByteArray × ByteArray :=
  if j < m then
    let b := (rd8 lab j).toUSize
    let p := rd64 pos b
    splitGo keys idx lab lo (j + 1) m (wr64 pos b (p + 1)) (wr64 dk p.toUSize (rd64 keys (lo + j)))
      (wr32 di p.toUSize (rd32 idx (lo + j)))
  else (dk, di)
termination_by m.toNat - j.toNat
decreasing_by
  have h : j < m := by assumption
  rw [usize_toNat_succ j m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Um trecho separado por faixas: a faixa `b` ocupa `[ends b-1, ends b)` de `keys` e `idx`. -/
structure Split where
  ends : ByteArray
  keys : ByteArray
  idx : ByteArray

namespace Split

def lo (s : Split) (b : Nat) : Nat := if b = 0 then 0 else (rd64 s.ends (USize.ofNat (b - 1))).toNat
def hi (s : Split) (b : Nat) : Nat := (rd64 s.ends (USize.ofNat b)).toNat

def make (keys idx cuts : ByteArray) (lo hi : Nat) : Split :=
  let m := hi - lo
  let (lab, cnt) := labelGo keys cuts (USize.ofNat lo) 0 (USize.ofNat m) (ByteArray.replicate m 0) (zeros64 nBuckets)
  let (pos, ends, _) := foldU (fun (a : ByteArray × ByteArray × UInt64) b =>
    let c := a.2.2 + rd64 cnt b
    (wr64 a.1 b a.2.2, wr64 a.2.1 b c, c)) 0 (USize.ofNat nBuckets) (zeros64 nBuckets, zeros64 nBuckets, 0)
  let (dk, di) := splitGo keys idx lab (USize.ofNat lo) 0 (USize.ofNat m) pos (zeros64 m) (zeros32 m)
  ⟨ends, dk, di⟩

end Split

/-- A faixa `b` inteira, ordenada. -/
def sortBucket (ss : Array Split) (b : Nat) : ByteArray :=
  let m := ss.foldl (fun a s => a + (s.hi b - s.lo b)) 0
  if m = 0 then .empty else
    let (k, i) := ss.foldl (fun (a : ByteArray × ByteArray) s =>
      let lo := s.lo b
      let len := s.hi b - lo
      (s.keys.copySlice (lo * 8) a.1 a.1.size (len * 8) false, s.idx.copySlice (lo * 4) a.2 a.2.size (len * 4) false))
      (ByteArray.emptyWithCapacity (m * 8), ByteArray.emptyWithCapacity (m * 4))
    sortPairsSeq k i (USize.ofNat m)

/-- Linhas `idx[0, m)` na ordem de `keys`, estável, em até `T` tarefas. O resultado tem o
tamanho de `idx`. -/
def sortPairs (keys idx : ByteArray) (m : USize) (T : Nat) : ByteArray :=
  if T ≤ 1 || m < 65536 then sortPairsSeq keys idx m
  else
    let (mn, range, sh) := keyRange keys m
    if range == 0 then idx
    -- uma passada só: não compensa separar em faixas
    else if range >>> sh < 2048 then passes 6 keys idx (zeros64 m.toNat) (ByteArray.replicate idx.size 0) m mn range sh
    else
    let cuts := cutsOf keys m
    let n := m.toNat
    let ts := (List.range T).map fun t => Task.spawn fun _ => Split.make keys idx cuts (n * t / T) (n * (t + 1) / T)
    let ss := (ts.map (·.get)).toArray
    let bs := (List.range nBuckets).map fun b => Task.spawn fun _ => sortBucket ss b
    -- `idx` é do tamanho certo: as posições depois de `m`, usadas para os nulos, continuam lá
    (bs.foldl (fun (a : ByteArray × Nat) t =>
      let r := t.get
      (r.copySlice 0 a.1 a.2 r.size, a.2 + r.size)) (idx, 0)).1

end Tabulean.Radix
