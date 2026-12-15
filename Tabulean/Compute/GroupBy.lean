import Tabulean.Compute.Sort
import Tabulean.Compute.Agg

/-! Agrupamento por hash (`GroupIdx`).

Cada linha recebe um id de grupo (`gids`, `UInt32`); grupos são numerados por **ordem de primeira
aparição** (determinístico, igual com 1 ou N threads), e `first[g]` é a linha da primeira ocorrência
(a coluna-chave do resultado é um `gather` por `first`, para qualquer tipo de chave). Nulos formam um
grupo próprio (como polars).
* Chaves com faixa pequena (`max - min < 2^20`): endereçamento direto (`slot = k - min`).
* Caso geral: tabela hash aberta (sondagem linear) em `ByteArray`, crescendo ×2 a 50%.
* Paralelo: cada tarefa agrupa um bloco de linhas (tabela local); as tabelas locais são
  fundidas em ordem de bloco (preserva a ordem de primeira aparição) e os ids locais
  remapeados para globais.

As agregações por grupo estão em `GroupAgg.lean`.

**Dívida de prova**: não há teorema ligando `GroupIdx.build` à especificação por listas (`groupSpec` em
`Tests/MemCheck.lean`); há teste diferencial contra ela. A API só usa o resultado depois de conferi-lo
durante a execução (`Api/GroupCode.lean`). -/

namespace Tabulean
open Raw

namespace Hash

@[inline] def mix (k : UInt64) : UInt64 :=
  let h := k * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 32)

/-- Slot onde está a chave `k`, ou o primeiro slot vazio. -/
def probe (slots keys : ByteArray) (k : UInt64) (h mask : USize) : Nat → USize
  | 0 => h
  | fuel + 1 =>
    let s := rd32 slots h
    if s == 0 then h
    else if rd64 keys (s.toUSize - 1) == k then h
    else probe slots keys k ((h + 1) &&& mask) mask fuel

/-- Reinsere os grupos `[g, ng)` numa tabela nova, exceto `skip` (o grupo nulo, que não
pode entrar na tabela: sua chave `0` colidiria com uma chave válida de bits `0`). -/
def rehash (keys : ByteArray) (g ng skip : USize) (mask : USize) (slots : ByteArray) : ByteArray :=
  if g < ng then
    if g == skip then rehash keys (g + 1) ng skip mask slots
    else
      let k := rd64 keys g
      let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      rehash keys (g + 1) ng skip mask (wr32 slots p (g + 1).toUInt32)
  else slots
termination_by ng.toNat - g.toNat
decreasing_by
  all_goals (have h : g < ng := by assumption
             rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Garante capacidade para o grupo `ng` em `keys`/`first`. -/
@[inline] def ensure (keys first : ByteArray) (ng : USize) : ByteArray × ByteArray :=
  if ng < keys.usize / 8 then (keys, first)
  else
    let c := keys.size / 8 + 64
    (keys ++ zeros64 c, first ++ zeros32 c)

/-- Resultado da fase 1 sobre um intervalo de linhas. -/
structure Local where
  keys : ByteArray   -- chave (u64) por grupo
  first : ByteArray  -- linha (u32) da 1ª ocorrência por grupo
  gids : ByteArray   -- gid (u32) por linha do intervalo
  ng : USize
  nullG : USize      -- gid do grupo nulo (`ng` se não houver)
  deriving Inhabited

/-- Fase 1, tabela hash, linhas `[i, hi)`; `gids` indexado por `i - base`. -/
@[specialize] def assignHash {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool)
    (i hi base : USize) (hhi : hi.toNat ≤ n)
    (slots : ByteArray) (mask : USize) (keys first gids : ByteArray) (ng nullG : USize) (hasNull : Bool) : Local :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      let s := rd32 slots p
      if s == 0 then
        -- grupo novo
        let (keys, first) := ensure keys first ng
        let keys := wr64 keys ng k
        let first := wr32 first ng i.toUInt32
        let gids := wr32 gids (i - base) ng.toUInt32
        let slots := wr32 slots p (ng + 1).toUInt32
        let ng' := ng + 1
        if ng' * 2 > mask + 1 then
          let mask' := mask * 2 + 1
          let slots := rehash keys 0 ng' (if hasNull then nullG else ng') mask' (zeros32 (mask'.toNat + 1))
          assignHash key valid (i + 1) hi base hhi slots mask' keys first gids ng' nullG hasNull
        else
          assignHash key valid (i + 1) hi base hhi slots mask keys first gids ng' nullG hasNull
      else
        assignHash key valid (i + 1) hi base hhi slots mask keys first (wr32 gids (i - base) (s - 1)) ng nullG hasNull
    else if hasNull then
      assignHash key valid (i + 1) hi base hhi slots mask keys first (wr32 gids (i - base) nullG.toUInt32) ng nullG hasNull
    else
      let (keys, first) := ensure keys first ng
      let keys := wr64 keys ng 0
      let first := wr32 first ng i.toUInt32
      assignHash key valid (i + 1) hi base hhi slots mask keys first (wr32 gids (i - base) ng.toUInt32) (ng + 1) ng true
  else { keys, first, gids, ng, nullG := if hasNull then nullG else ng }
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Fase 1, endereçamento direto (`slot = k - mn`), linhas `[i, hi)`. -/
@[specialize] def assignDirect {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (mn : UInt64)
    (i hi base : USize) (hhi : hi.toNat ≤ n)
    (slots : ByteArray) (keys first gids : ByteArray) (ng nullG : USize) (hasNull : Bool) : Local :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      let p := (k - mn).toUSize
      let s := rd32 slots p
      if s == 0 then
        let (keys, first) := ensure keys first ng
        assignDirect key valid mn (i + 1) hi base hhi (wr32 slots p (ng + 1).toUInt32) (wr64 keys ng k)
          (wr32 first ng i.toUInt32) (wr32 gids (i - base) ng.toUInt32) (ng + 1) nullG hasNull
      else
        assignDirect key valid mn (i + 1) hi base hhi slots keys first (wr32 gids (i - base) (s - 1)) ng nullG hasNull
    else if hasNull then
      assignDirect key valid mn (i + 1) hi base hhi slots keys first (wr32 gids (i - base) nullG.toUInt32) ng nullG hasNull
    else
      let (keys, first) := ensure keys first ng
      assignDirect key valid mn (i + 1) hi base hhi slots (wr64 keys ng 0) (wr32 first ng i.toUInt32)
        (wr32 gids (i - base) ng.toUInt32) (ng + 1) ng true
  else { keys, first, gids, ng, nullG := if hasNull then nullG else ng }
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Mín/máx das chaves válidas em `[i, hi)`. -/
@[specialize] def keyRange {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool)
    (i hi : USize) (hhi : hi.toNat ≤ n) (mn mx : UInt64) : UInt64 × UInt64 :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    if valid fi then
      let k := key fi
      keyRange key valid (i + 1) hi hhi (if k < mn then k else mn) (if k > mx then k else mx)
    else keyRange key valid (i + 1) hi hhi mn mx
  else (mn, mx)
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Fase 1 num intervalo de linhas, escolhendo endereçamento direto quando a faixa é pequena. -/
@[specialize] def assignRange {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool)
    (lo hi : USize) (hhi : hi.toNat ≤ n) (mn mx : UInt64) (direct : Bool) : Local :=
  let len := (hi - lo).toNat
  if direct then
    assignDirect key valid mn lo hi lo hhi (zeros32 ((mx - mn).toNat + 1)) (zeros64 64) (zeros32 64)
      (zeros32 len) 0 0 false
  else
    assignHash key valid lo hi lo hhi (zeros32 1024) 1023 (zeros64 64) (zeros32 64) (zeros32 len) 0 0 false

end Hash

/-- Ids de grupo para as `n` linhas de uma tabela. -/
structure GroupIdx (n : Nat) where
  ng : Nat
  /-- gid (`UInt32`) por linha. -/
  gids : ByteArray
  /-- linha da primeira ocorrência (`UInt32`) por grupo. -/
  first : ByteArray
  small : ng * 8 < USize.size
  ng_le : ng ≤ n

namespace GroupIdx
open Hash

/-- Funde tabelas locais (em ordem de bloco): devolve chaves/primeiras linhas globais e,
por bloco, o mapa gid local → gid global. -/
def merge (locs : Array Local) : ByteArray × ByteArray × USize × Array ByteArray := Id.run do
  let mut slots := zeros32 1024
  let mut mask : USize := 1023
  let mut keys := zeros64 64
  let mut first := zeros32 64
  let mut ng : USize := 0
  let mut nullG : USize := 0
  let mut hasNull := false
  let mut maps : Array ByteArray := #[]
  for L in locs do
    let mut mp := zeros32 L.ng.toNat
    for gu in [0:L.ng.toNat] do
      let g := gu.toUSize
      if g == L.nullG then
        if !hasNull then
          let (k', f') := ensure keys first ng
          keys := wr64 k' ng 0; first := wr32 f' ng (rd32 L.first g)
          nullG := ng; hasNull := true; ng := ng + 1
        mp := wr32 mp g nullG.toUInt32
      else
        let k := rd64 L.keys g
        let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
        let s := rd32 slots p
        if s == 0 then
          let (k', f') := ensure keys first ng
          keys := wr64 k' ng k; first := wr32 f' ng (rd32 L.first g)
          slots := wr32 slots p (ng + 1).toUInt32
          mp := wr32 mp g ng.toUInt32
          ng := ng + 1
          if ng * 2 > mask + 1 then
            mask := mask * 2 + 1
            slots := rehash keys 0 ng (if hasNull then nullG else ng) mask (zeros32 (mask.toNat + 1))
        else
          mp := wr32 mp g (s - 1)
    maps := maps.push mp
  return (keys, first, ng, maps)

/-- Remapeia gids locais de um bloco para globais, escrevendo em `out[lo + j]`. -/
def remap (gids mp : ByteArray) (j len lo : USize) (out : ByteArray) : ByteArray :=
  if j < len then remap gids mp (j + 1) len lo (wr32 out (lo + j) (rd32 mp (rd32 gids j).toUSize))
  else out
termination_by len.toNat - j.toNat
decreasing_by
  have h : j < len := by assumption
  rw [usize_toNat_succ j len h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Fase 1 completa (sequencial se `T ≤ 1` ou poucas linhas; senão `T` tarefas). -/
@[specialize] def build {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (T : Nat)
    (h32 : n < 2 ^ 32) : GroupIdx n :=
  let nU := USize.ofNat n
  have hn : nU.toNat = n := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h32 USize.le_size)
  let (mn, mx) := if T ≤ 1 || n < 2 * blockSize then keyRange key valid 0 nU (Nat.le_of_eq hn) 0xFFFFFFFFFFFFFFFF 0 else
    parCombine T (fun b =>
        let hi := USize.ofNat (cut n T (b.val + 1))
        if hhi : hi.toNat ≤ n then keyRange key valid (USize.ofNat (cut n T b.val)) hi hhi 0xFFFFFFFFFFFFFFFF 0 else (0xFFFFFFFFFFFFFFFF, 0))
      (fun a r => (if r.1 < a.1 then r.1 else a.1, if r.2 > a.2 then r.2 else a.2)) (0xFFFFFFFFFFFFFFFF, 0) T
  let direct := mn ≤ mx && mx - mn < 1048576
  let (keys, first, ngU, gids) :=
    if T ≤ 1 || n < 2 * blockSize then
      let L := assignRange key valid 0 nU (Nat.le_of_eq hn) mn mx direct
      (L.keys, L.first, L.ng, L.gids)
    else
      let cuts := (List.range (T + 1)).toArray.map fun t => USize.ofNat (t * n / T)
      let tasks := (List.range T).toArray.map fun t =>
        let lo := cuts[t]!
        let hi := cuts[t + 1]!
        Task.spawn fun _ =>
          if hhi : hi.toNat ≤ n then assignRange key valid lo hi hhi mn mx direct else default
      let locs := tasks.map Task.get
      let (keys, first, ng, maps) := merge locs
      -- remapeia em paralelo (cada tarefa escreve no seu próprio pedaço) e concatena
      let parts := (List.range T).toArray.map fun t =>
        Task.spawn fun _ =>
          let len := cuts[t + 1]! - cuts[t]!
          remap (locs[t]!).gids (maps[t]!) 0 len 0 (zeros32 len.toNat)
      let gids := parts.foldl (fun acc tk => acc ++ tk.get) (ByteArray.emptyWithCapacity (n * 4))
      (keys, first, ng, gids)
  let _ := keys
  if hs : ngU.toNat * 8 < USize.size ∧ ngU.toNat ≤ n then
    { ng := ngU.toNat, gids, first, small := hs.1, ng_le := hs.2 }
  else { ng := 0, gids, first, small := Nat.lt_of_lt_of_le (by decide) USize.le_size, ng_le := Nat.zero_le _ }

end GroupIdx

namespace DataFrame
variable {σ : Schema}

/-- Agrupa pelas chaves de uma coluna (`T` tarefas). `none` se o tipo não tiver chave de
64 bits ou se houver ≥ 2^32 linhas. -/
def groupIdx (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (T : Nat := 1) :
    Option (GroupIdx df.nrows) :=
  let c := df.col nm
  if h : df.nrows < 2 ^ 32 then
    -- um ramo por (tipo, validade): o laço é especializado com a chave inline
    match t, c.data, c.valid with
    | .bool, d, none => some (GroupIdx.build (fun i => DType.keyBool d i) (fun _ => true) T h)
    | .bool, d, some v => some (GroupIdx.build (fun i => DType.keyBool d i) (fun i => v.get i) T h)
    | .int32, d, none => some (GroupIdx.build (fun i => DType.keyI32 d i) (fun _ => true) T h)
    | .int32, d, some v => some (GroupIdx.build (fun i => DType.keyI32 d i) (fun i => v.get i) T h)
    | .int64, d, none => some (GroupIdx.build (fun i => DType.keyI64 d i) (fun _ => true) T h)
    | .int64, d, some v => some (GroupIdx.build (fun i => DType.keyI64 d i) (fun i => v.get i) T h)
    | .float64, d, none => some (GroupIdx.build (fun i => DType.keyF64 d i) (fun _ => true) T h)
    | .float64, d, some v => some (GroupIdx.build (fun i => DType.keyF64 d i) (fun i => v.get i) T h)
    | .float32, d, some v => some (GroupIdx.build (fun i => DType.keyF32 d i) (fun i => v.get i) T h)
    | .float32, d, none => some (GroupIdx.build (fun i => DType.keyF32 d i) (fun _ => true) T h)
    | .timestamp, d, some v => some (GroupIdx.build (fun i => DType.keyI64 d i) (fun i => v.get i) T h)
    | .date, d, some v => some (GroupIdx.build (fun i => DType.keyI32 d i) (fun i => v.get i) T h)
    | .timestamp, d, none => some (GroupIdx.build (fun i => DType.keyI64 d i) (fun _ => true) T h)
    | .date, d, none => some (GroupIdx.build (fun i => DType.keyI32 d i) (fun _ => true) T h)
    | .utf8, _, _ => none
  else none

end DataFrame

namespace GroupIdx
variable {n : Nat}

/-- Índice (seguro) da linha `first[g]`. -/
@[inline] def firstRow (g : GroupIdx n) (j : Fin g.ng) : Fin n :=
  let v := (rd32 g.first (USize.ofNat j.val)).toNat
  if h : v < n then ⟨v, h⟩ else ⟨0, by have := j.isLt; have := g.ng_le; omega⟩

/-- Coluna-chave do resultado (valor da primeira ocorrência de cada grupo). -/
def keys {t : DType} (g : GroupIdx n) (c : Column t n) : Column t g.ng :=
  c.gather (g.firstRow) g.small

end GroupIdx
end Tabulean
