import Tabulean.Compute.GroupBy
import Tabulean.Compute.GroupOp

/-! Group-by com agregação parcial (ideia do duckdb): agrupar e agregar numa passada, sem
id de grupo por linha.

Cada bloco de `blockSize` linhas monta uma tabela local pequena (chave → contagem, soma e
contagem de não nulos de uma coluna). O endereçamento é direto se a faixa de chaves
do bloco for pequena (< 65536); senão é feito por hash. As tabelas locais são fundidas em
ordem de bloco por `parCombine`. Consequências:

* grupos em ordem de primeira aparição, como em `groupIdx`;
* resultado independente do número de tarefas `T` (`parCombine_eq`): as somas de `Float`
  seguem a semântica em blocos de `sumF64Spec`;
* nenhum passe serial sobre as `n` linhas: a faixa de chaves é calculada por bloco, e não há
  vetor de ids de grupo para concatenar. Era isso que impedia `groupIdx` de escalar.

Layout de um grupo: 5 palavras de 64 bits `[chave, 1ª linha, linhas, s, c]`, com `(s, c)`
o par de `Op` (`GroupOp.lean`): nas somas, a soma e os não nulos.
O grupo da chave nula nunca entra na tabela hash: uma chave válida com os mesmos bits
(`0`) forma outro grupo.

**Prova:** `Tabulean.GAggRep.build_spec` (`Tabulean/Proof/MergeAgg.lean`) diz que `GroupAgg.build`
calcula a tabela de grupos da especificação por listas, para qualquer `T`, se `n < 2^31` e
`128 n + 16384 < USize.size`. O `group_by` da API usa este kernel (`Tabulean/Api/AggFast.lean`),
com a igualdade provada também por tipo de chave. O `mem-check` segue comparando os dois em
execução. -/

namespace Tabulean
open Raw

namespace GAgg
open Hash (mix)

/-- Tabela de grupos de um bloco (ou a global). -/
structure Tbl where
  acc : ByteArray     -- 5 palavras por grupo
  ng : USize
  nullG : USize       -- vale se `hasNull`
  hasNull : Bool
  deriving Inhabited

@[inline] def ensureAcc (acc : ByteArray) (ng : USize) : ByteArray :=
  if (ng + 1) * 5 ≤ acc.usize / 8 then acc else acc ++ zeros64 (acc.size / 8 + 320)

/-- Grupo novo `ng` (campos de agregação ficam em zero). -/
@[inline] def newGroup (acc : ByteArray) (ng : USize) (k row : UInt64) : ByteArray :=
  let acc := ensureAcc acc ng
  wr64 (wr64 acc (ng * 5) k) (ng * 5 + 1) row

/-- Acumula uma linha no grupo `g`. -/
@[inline] def upd (op : Op) (acc : ByteArray) (g : USize) (hasV : Bool) (x : UInt64) : ByteArray :=
  let b := g * 5
  let acc := wr64 acc (b + 2) (rd64 acc (b + 2) + 1)
  if hasV then
    -- ler tudo antes de escrever: um `rd64 acc` depois de um `wr64 acc` torna o buffer
    -- compartilhado e força uma cópia por linha (era 30× mais lento)
    let s := rd64 acc (b + 3)
    let c := rd64 acc (b + 4)
    wr64 (wr64 acc (b + 3) (op.addS s c x)) (b + 4) (op.addC s c x)
  else acc

/-- Slot da chave `k` ou o primeiro vazio (slots guardam `gid + 1`). -/
def probe (slots acc : ByteArray) (k : UInt64) (h mask : USize) : Nat → USize
  | 0 => h
  | fuel + 1 =>
    let s := rd32 slots h
    if s == 0 then h
    else if rd64 acc ((s.toUSize - 1) * 5) == k then h
    else probe slots acc k ((h + 1) &&& mask) mask fuel

/-- Reinsere os grupos `[g, ng)`, exceto o nulo (`skip`). -/
def rehash (acc : ByteArray) (g ng skip : USize) (mask : USize) (slots : ByteArray) : ByteArray :=
  if g < ng then
    if g == skip then rehash acc (g + 1) ng skip mask slots
    else
      let k := rd64 acc (g * 5)
      let p := probe slots acc k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      rehash acc (g + 1) ng skip mask (wr32 slots p (g + 1).toUInt32)
  else slots
termination_by ng.toNat - g.toNat
decreasing_by
  all_goals (have h : g < ng := by assumption
             rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Linhas `[i, hi)` por hash. -/
@[specialize] def aggHash (op : Op) {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (vv : Fin n → Bool)
    (vx : Fin n → UInt64) (i hi : USize) (hhi : hi.toNat ≤ n)
    (slots : ByteArray) (mask : USize) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool) : Tbl :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      let p := probe slots acc k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      let s := rd32 slots p
      if s == 0 then
        let acc := upd op (newGroup acc ng k i.toUInt64) ng (vv fi) (vx fi)
        let slots := wr32 slots p (ng + 1).toUInt32
        let ng' := ng + 1
        if ng' * 2 > mask + 1 then
          let mask' := mask * 2 + 1
          let slots := rehash acc 0 ng' (if hasNull then nullG else ng') mask' (zeros32 (mask'.toNat + 1))
          aggHash op key valid vv vx (i + 1) hi hhi slots mask' acc ng' nullG hasNull
        else
          aggHash op key valid vv vx (i + 1) hi hhi slots mask acc ng' nullG hasNull
      else
        aggHash op key valid vv vx (i + 1) hi hhi slots mask (upd op acc (s.toUSize - 1) (vv fi) (vx fi)) ng nullG hasNull
    else if hasNull then
      aggHash op key valid vv vx (i + 1) hi hhi slots mask (upd op acc nullG (vv fi) (vx fi)) ng nullG hasNull
    else
      let acc := upd op (newGroup acc ng 0 i.toUInt64) ng (vv fi) (vx fi)
      aggHash op key valid vv vx (i + 1) hi hhi slots mask acc (ng + 1) ng true
  else { acc, ng, nullG, hasNull }
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Linhas `[i, hi)` por endereçamento direto (`slot = k - mn`). -/
@[specialize] def aggDirect (op : Op) {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (vv : Fin n → Bool)
    (vx : Fin n → UInt64) (mn : UInt64) (i hi : USize) (hhi : hi.toNat ≤ n)
    (slots : ByteArray) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool) : Tbl :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      let p := (k - mn).toUSize
      let s := rd32 slots p
      if s == 0 then
        let acc := upd op (newGroup acc ng k i.toUInt64) ng (vv fi) (vx fi)
        aggDirect op key valid vv vx mn (i + 1) hi hhi (wr32 slots p (ng + 1).toUInt32) acc (ng + 1) nullG hasNull
      else
        aggDirect op key valid vv vx mn (i + 1) hi hhi slots (upd op acc (s.toUSize - 1) (vv fi) (vx fi)) ng nullG hasNull
    else if hasNull then
      aggDirect op key valid vv vx mn (i + 1) hi hhi slots (upd op acc nullG (vv fi) (vx fi)) ng nullG hasNull
    else
      let acc := upd op (newGroup acc ng 0 i.toUInt64) ng (vv fi) (vx fi)
      aggDirect op key valid vv vx mn (i + 1) hi hhi slots acc (ng + 1) ng true
  else { acc, ng, nullG, hasNull }
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Um bloco: escolhe direto ou hash pela faixa de chaves do próprio bloco. -/
@[specialize] def aggBlock (op : Op) {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (vv : Fin n → Bool)
    (vx : Fin n → UInt64) (lo hi : USize) (hhi : hi.toNat ≤ n) : Tbl :=
  let (mn, mx) := Hash.keyRange key valid lo hi hhi 0xFFFFFFFFFFFFFFFF 0
  if mn ≤ mx && mx - mn < 65536 then
    aggDirect op key valid vv vx mn lo hi hhi (zeros32 ((mx - mn).toNat + 1)) (zeros64 320) 0 0 false
  else
    aggHash op key valid vv vx lo hi hhi (zeros32 1024) 1023 (zeros64 320) 0 0 false

/-- Estado global da fusão: tabela + índice hash. -/
structure G where
  t : Tbl
  slots : ByteArray
  mask : USize

def G.empty : G := { t := { acc := zeros64 320, ng := 0, nullG := 0, hasNull := false }, slots := zeros32 1024, mask := 1023 }

/-- Soma os campos de agregação do grupo `src` de `L` no grupo `dst` de `acc`. -/
@[inline] def addInto (op : Op) (acc L : ByteArray) (dst src : USize) : ByteArray :=
  let d := dst * 5
  let s := src * 5
  let acc := wr64 acc (d + 2) (rd64 acc (d + 2) + rd64 L (s + 2))
  let s1 := rd64 acc (d + 3)
  let c1 := rd64 acc (d + 4)
  let s2 := rd64 L (s + 3)
  let c2 := rd64 L (s + 4)
  wr64 (wr64 acc (d + 3) (op.mrgS s1 c1 s2 c2)) (d + 4) (op.mrgC s1 c1 s2 c2)

/-- Grupos `[j, L.ng)` da tabela local `L` somados na global. -/
def mergeGo (op : Op) (L : Tbl) (j : USize) (acc : ByteArray) (ng nullG : USize) (hasNull : Bool)
    (slots : ByteArray) (mask : USize) : G :=
  if j < L.ng then
    if L.hasNull && j == L.nullG then
      if hasNull then mergeGo op L (j + 1) (addInto op acc L.acc nullG j) ng nullG hasNull slots mask
      else
        mergeGo op L (j + 1) (addInto op (newGroup acc ng 0 (rd64 L.acc (j * 5 + 1))) L.acc ng j) (ng + 1) ng true slots mask
    else
      let k := rd64 L.acc (j * 5)
      let p := probe slots acc k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      let s := rd32 slots p
      if s == 0 then
        let acc := addInto op (newGroup acc ng k (rd64 L.acc (j * 5 + 1))) L.acc ng j
        let slots := wr32 slots p (ng + 1).toUInt32
        let ng' := ng + 1
        if ng' * 2 > mask + 1 then
          let mask' := mask * 2 + 1
          let slots := rehash acc 0 ng' (if hasNull then nullG else ng') mask' (zeros32 (mask'.toNat + 1))
          mergeGo op L (j + 1) acc ng' nullG hasNull slots mask'
        else mergeGo op L (j + 1) acc ng' nullG hasNull slots mask
      else mergeGo op L (j + 1) (addInto op acc L.acc (s.toUSize - 1) j) ng nullG hasNull slots mask
  else { t := { acc, ng, nullG, hasNull }, slots, mask }
termination_by L.ng.toNat - j.toNat
decreasing_by
  all_goals (have h : j < L.ng := by assumption
             rw [usize_toNat_succ j L.ng h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Funde a tabela de um bloco na global (blocos em ordem ⇒ ordem de 1ª aparição). -/
def merge (op : Op) (g : G) (L : Tbl) : G :=
  let { t := { acc, ng, nullG, hasNull }, slots, mask } := g
  mergeGo op L 0 acc ng nullG hasNull slots mask

end GAgg

/-- Resultado: `ng` grupos com contagem de linhas, soma e contagem de não nulos. -/
structure GroupAgg (n : Nat) where
  ng : Nat
  acc : ByteArray
  small : ng * 8 < USize.size
  ng_le : ng ≤ n

namespace GroupAgg
open GAgg

/-- Agrupa por `key` (com `valid`) agregando `vx` onde `vv` vale; `T` tarefas. -/
@[specialize] def build (op : Op) {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (vv : Fin n → Bool)
    (vx : Fin n → UInt64) (T : Nat) : GroupAgg n :=
  let blk : Fin (nBlocks n) → Tbl := fun b =>
    let lo := USize.ofNat (b.val * blockSize)
    let hi := USize.ofNat (min ((b.val + 1) * blockSize) n)
    if hhi : hi.toNat ≤ n then aggBlock op key valid vv vx lo hi hhi else default
  let g := parCombine (nBlocks n) blk (merge op) G.empty T
  let ng := g.t.ng.toNat
  if hs : ng * 8 < USize.size ∧ ng ≤ n then { ng, acc := g.t.acc, small := hs.1, ng_le := hs.2 }
  else { ng := 0, acc := .empty, small := Nat.lt_of_lt_of_le (by decide) USize.le_size, ng_le := Nat.zero_le _ }

variable {n : Nat}

@[inline] def word (g : GroupAgg n) (j : Fin g.ng) (f : Nat) : UInt64 := rd64 g.acc (USize.ofNat (j.val * 5 + f))

@[inline] def firstRow (g : GroupAgg n) (j : Fin g.ng) : Fin n :=
  let v := (g.word j 1).toNat
  if h : v < n then ⟨v, h⟩ else ⟨0, by have := j.isLt; have := g.ng_le; omega⟩

/-- Coluna-chave (valor da primeira ocorrência de cada grupo). -/
def keys {t : DType} (g : GroupAgg n) (c : Column t n) : Column t g.ng := c.gather g.firstRow g.small

/-- Linhas por grupo (`len` / `count(*)`). -/
def size (g : GroupAgg n) : Column .int64 g.ng := Column.ofFnDense g.ng (fun j => (g.word j 2).toInt64) g.small

/-- Soma dos não nulos (0 se não houver). -/
def sum (g : GroupAgg n) : Column .float64 g.ng := Column.ofFnDense g.ng (fun j => Float.ofBits (g.word j 3)) g.small

/-- Não nulos por grupo. -/
def count (g : GroupAgg n) : Column .int64 g.ng := Column.ofFnDense g.ng (fun j => (g.word j 4).toInt64) g.small

/-- Média dos não nulos (nulo se não houver). -/
def mean (g : GroupAgg n) : Column .float64 g.ng :=
  Column.ofFn g.ng (fun j => let c := g.word j 4
    if c == 0 then none else some (Float.ofBits (g.word j 3) / c.toNat.toFloat)) g.small

end GroupAgg

namespace Column
open GAgg (Op)
variable {t : DType} {n : Nat}

/-- Agrupa pela coluna `c` (despacho pelo tipo); `vv`/`vx` descrevem a coluna de valores.
`none` para chave `utf8`. -/
@[inline] def groupAggWith (c : Column t n) (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64) (T : Nat) :
    Option (GroupAgg n) :=
  match t, c.data, c.valid with
  | .bool, d, none => some (GroupAgg.build op (fun i => DType.keyBool d i) (fun _ => true) vv vx T)
  | .bool, d, some v => some (GroupAgg.build op (fun i => DType.keyBool d i) (fun i => v.get i) vv vx T)
  | .int32, d, none => some (GroupAgg.build op (fun i => DType.keyI32 d i) (fun _ => true) vv vx T)
  | .int32, d, some v => some (GroupAgg.build op (fun i => DType.keyI32 d i) (fun i => v.get i) vv vx T)
  | .int64, d, none => some (GroupAgg.build op (fun i => DType.keyI64 d i) (fun _ => true) vv vx T)
  | .int64, d, some v => some (GroupAgg.build op (fun i => DType.keyI64 d i) (fun i => v.get i) vv vx T)
  | .float64, d, none => some (GroupAgg.build op (fun i => DType.keyF64 d i) (fun _ => true) vv vx T)
  | .float64, d, some v => some (GroupAgg.build op (fun i => DType.keyF64 d i) (fun i => v.get i) vv vx T)
  | .float32, d, none => some (GroupAgg.build op (fun i => DType.keyF32 d i) (fun _ => true) vv vx T)
  | .float32, d, some v => some (GroupAgg.build op (fun i => DType.keyF32 d i) (fun i => v.get i) vv vx T)
  | .timestamp, d, none => some (GroupAgg.build op (fun i => DType.keyI64 d i) (fun _ => true) vv vx T)
  | .timestamp, d, some v => some (GroupAgg.build op (fun i => DType.keyI64 d i) (fun i => v.get i) vv vx T)
  | .utf8, _, _ => none

/-- Agrupa por `c` somando a coluna `v`. Os bits vão ao kernel como estão no buffer: `toBits` não é
expandido em linha e custaria uma chamada por linha. -/
def groupAggVal (c : Column t n) (v : Column .float64 n) (T : Nat) : Option (GroupAgg n) :=
  match v.valid with
  | none => c.groupAggWith .sumF (fun _ => true) (fun i => Buf.get v.data i) T
  | some b => c.groupAggWith .sumF (fun i => b.get i) (fun i => Buf.get v.data i) T

/-- Agrupa por `c` acumulando a coluna `v` de `int64`, com `m` somado a cada valor (`2^63` põe os
valores na ordem sem sinal; `0` serve para somar). -/
def groupAggI64 (c : Column t n) (op : Op) (m : UInt64) (v : Column .int64 n) (T : Nat) : Option (GroupAgg n) :=
  c.groupAggWith op (fun i => v.validAt i) (fun i => (DType.load .int64 v.data i).toUInt64 + m) T

/-- Idem para `int32`, estendida a 64 bits com sinal. -/
def groupAggI32 (c : Column t n) (op : Op) (m : UInt64) (v : Column .int32 n) (T : Nat) : Option (GroupAgg n) :=
  c.groupAggWith op (fun i => v.validAt i) (fun i => (DType.load .int32 v.data i).toInt64.toUInt64 + m) T

/-- Idem para `bool` (0 ou 1). -/
def groupAggBool (c : Column t n) (op : Op) (v : Column .bool n) (T : Nat) : Option (GroupAgg n) :=
  c.groupAggWith op (fun i => v.validAt i) (fun i => (DType.load .bool v.data i).toUInt64) T

/-- Agrupa por `c` acumulando os bits da coluna `v` de `float64`. -/
def groupAggF64 (c : Column t n) (op : Op) (v : Column .float64 n) (T : Nat) : Option (GroupAgg n) :=
  c.groupAggWith op (fun i => v.validAt i) (fun i => Buf.get v.data i) T

/-- Agrupa por `c` contando as linhas em que `valid` vale (`none` = todas). -/
def groupAggValid (c : Column t n) (valid : Option (Bitmap n)) (T : Nat) : Option (GroupAgg n) :=
  match valid with
  | none => c.groupAggWith .count (fun _ => true) (fun _ => 0) T
  | some b => c.groupAggWith .count (fun i => b.get i) (fun _ => 0) T

/-- Agrupa por `c` contando só as linhas. -/
def groupAggLen (c : Column t n) (T : Nat) : Option (GroupAgg n) :=
  c.groupAggWith .count (fun _ => false) (fun _ => 0) T

end Column

namespace DataFrame
variable {σ : Schema}

/-- `group_by(nm).agg(len, sum(v), count(v), mean(v))` numa passada. `none` para chave utf8. -/
def groupAgg (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (v : Column .float64 df.nrows)
    (T : Nat := 1) : Option (GroupAgg df.nrows) := (df.col nm).groupAggVal v T

/-- `group_by(nm).len()` numa passada. -/
def groupLen (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (T : Nat := 1) :
    Option (GroupAgg df.nrows) :=
  (df.col nm).groupAggLen T

end DataFrame
end Tabulean
