import Tabulean.Parquet
import Tabulean.Api.Expr

/-! # Leitura seletiva de Parquet: só as colunas e os row groups necessários

* **Colunas.** O schema `σ` pedido escolhe as colunas: só as páginas delas são descomprimidas e
  decodificadas.
* **Row groups.** `GroupStats σ` traz, por row group, o número de linhas e as estatísticas do
  rodapé (nulos, mínimo, máximo) das colunas de `σ`, já com o tipo da coluna. Uma função de
  decisão `keep : GroupStats σ → Bool` diz quais row groups ler; os outros não são tocados.

Na dúvida, a estatística vira `none` ("não sei") e o bloco é lido. Não se usa min/max quando:
o campo falta; só existe no formato antigo (`min`/`max`, sem ordem definida); o rodapé não declara
a ordem do tipo (`column_orders`); a anotação lógica da coluna pede outra ordem (inteiros sem
sinal, por exemplo); algum dos dois não decodifica (tamanho errado, UTF-8 cortado no meio); algum
é NaN; ou min > max.

Estatística truncada (`is_min_value_exact = false`) continua valendo, porque aqui `lo` e `hi` são
só **limites**: nada garante que o valor ocorra na coluna. NaN fica fora dos limites: uma coluna
de float pode conter NaN sem que a estatística avise. Como NaN é maior que todos os outros valores,
`> x` e `≥ x` em coluna de float não pulam bloco nenhum pelo máximo (ver `mayGt`).

Que pular não perde linhas está em `Tabulean.Proof.ParquetSkip` (`readChunksWhere_filter`). -/

namespace Tabulean

/-! ## Ordem dos valores -/

namespace DType

/-- `a < b` na ordem das estatísticas, que é a da API (`ordLt`). Em floats, NaN é igual a si mesmo e
maior que todos os outros valores; em strings, vale a ordem dos bytes. -/
def statLt (t : DType) (a b : t.Val) : Bool := t.ordLt a b

/-- `a ≤ b` na ordem das estatísticas (ver `statLt`). -/
def statLe (t : DType) (a b : t.Val) : Bool := !t.ordLt b a

/-- É NaN? (só floats) -/
def isNaNV : (t : DType) → t.Val → Bool
  | .float64, x => x.isNaN
  | .float32, x => x.isNaN
  | _, _ => false

/-- Tem NaN? -/
def isFloat : DType → Bool
  | .float64 | .float32 => true
  | _ => false

end DType

namespace Parquet
open Tabulean.IO (rd32 rd64)

/-! ## Estatísticas tipadas -/

/-- O que se sabe de uma coluna num row group. `none` = desconhecido. `lo` e `hi` são limites dos
valores não nulos e não NaN; não precisam ocorrer na coluna. -/
structure ColStats (t : DType) where
  nulls : Option Nat := none
  lo : Option t.Val := none
  hi : Option t.Val := none

/-- Estatísticas de todas as colunas de um schema. -/
def StatsRow : Schema → Type
  | [] => Unit
  | (_, t) :: σ => ColStats t × StatsRow σ

/-- Estatísticas de uma coluna, por posição (como `Row.getIdx`). -/
def StatsRow.getIdx : {σ : Schema} → {t : DType} → StatsRow σ → Idx σ t → ColStats t
  | _ :: _, _, s, .here => s.1
  | _ :: _, _, s, .there i => StatsRow.getIdx s.2 i

/-- Um row group visto pelo rodapé: número de linhas e estatísticas por coluna. -/
structure GroupStats (σ : Schema) where
  rows : Nat
  cols : StatsRow σ

/-- Estatísticas de uma coluna pelo nome, conferido na compilação. -/
def GroupStats.col {σ : Schema} (g : GroupStats σ) (nm : String) {t : DType} [h : HasIdx σ nm t] : ColStats t :=
  g.cols.getIdx h.idx

/-! ## Do rodapé aos tipos -/

/-- Valor PLAIN de uma estatística; `none` se não tem exatamente a forma do tipo. -/
def decodeStat (t : DType) (b : ByteArray) : Option t.Val := (raw t.layout).map t.ofRaw
where
  raw : (l : Layout) → Option l.Raw
  | .bit => if b.size == 1 then (match b.get! 0 with | 0 => some false | 1 => some true | _ => none) else none
  | .w8 => let x := rd32 b 0; if b.size == 4 && Tabulean.IO.wide8 t.prim.signed x.toUInt8 == x then some x.toUInt8 else none
  | .w16 => let x := rd32 b 0; if b.size == 4 && Tabulean.IO.wide16 t.prim.signed x.toUInt16 == x then some x.toUInt16 else none
  | .w32 => if b.size == 4 then some (rd32 b 0) else none
  | .w64 => if b.size == 8 then some (rd64 b 0) else none
  | .str => String.fromUTF8? b
  | .w128 => none

/-- A ordem em que o min/max da coluna foi calculado é a de `DType.statLe`? Lista de permissão:
anotação desconhecida conta como não. -/
def Leaf.signedOrder (l : Leaf) : Bool :=
  l.typeOrder && match l.phys with
  | 1 | 2 =>  -- INT32/INT64: DECIMAL, DATE, TIME_*, TIMESTAMP_*, INT_* e UINT_*: `dtype?` dá a cada um o tipo com a sua ordem
    (match l.conv with | none => true | some c => 5 ≤ c && c ≤ 18) &&
    (match l.logical with
      | none => true
      | some v => (v.field 5).isSome || (v.field 6).isSome || (v.field 7).isSome || (v.field 8).isSome ||
          (v.field 10).isSome)
  | 6 =>      -- BYTE_ARRAY: UTF8/STRING, ENUM, JSON, BSON
    (match l.conv with | none => true | some c => c == 0 || c == 4 || c == 19 || c == 20) &&
    (match l.logical with
      | none => true
      | some v => (v.field 1).isSome || (v.field 4).isSome || (v.field 12).isSome || (v.field 13).isSome)
  | 7 => (l.annot matches .decimal ..)   -- inteiros com sinal, também em FIXED_LEN_BYTE_ARRAY
  | 0 | 4 | 5 => l.conv.isNone && l.logical.isNone
  | _ => false

/-- Min e max decodificados, ou nada se algum deles for suspeito. -/
def statBounds (t : DType) (r : RawStats) : Option t.Val × Option t.Val :=
  let lo := r.min.bind (decodeStat t)
  let hi := r.max.bind (decodeStat t)
  let bad (raw : Option ByteArray) (v : Option t.Val) : Bool := (raw.isSome && v.isNone) || v.any t.isNaNV
  let crossed := match lo, hi with
    | some a, some b => !t.statLe a b
    | _, _ => false
  if bad r.min lo || bad r.max hi || crossed then (none, none) else (lo, hi)

/-- Os limites de um decimal em 8 bytes (`fullWidth`); os dos outros tipos, como estão no arquivo. O que não se entende vira um valor vazio, que
`statBounds` recusa. -/
def fullStats (t : DType) (phys : Nat) (r : RawStats) : RawStats :=
  let full (b : ByteArray) : ByteArray := match fullWidth t (pageEnc phys 0) 1 b 0 b.size with
    | .ok (_, v, _, _) => v
    | .error _ => .empty
  if t matches .decimal .. then { r with min := r.min.map full, max := r.max.map full } else r

/-- Estatísticas da coluna `nm : t` num row group; tudo `none` se a coluna não bate com o arquivo. -/
def colStats (fm : FileMeta) (rg : Nat × Array ColMeta) (nm : String) (t : DType) : ColStats t :=
  match checkColumn fm nm t, rg.2.find? (·.name == nm) with
  | .ok leaf, some cm =>
    let nulls := if leaf.rep == 0 then some 0 else
      cm.stats.nullCount.bind fun k => if 0 ≤ k && k ≤ rg.1 then some k.toNat else none
    let (lo, hi) := if leaf.signedOrder then statBounds t (fullStats t cm.physType cm.stats) else (none, none)
    let nanos := nanosVal (isMicros fm nm) t
    { nulls, lo := lo.map nanos, hi := hi.map nanos }
  | _, _ => {}

def statsRow (fm : FileMeta) (rg : Nat × Array ColMeta) : (σ : Schema) → StatsRow σ
  | [] => ()
  | (nm, t) :: σ => (colStats fm rg nm t, statsRow fm rg σ)

def groupStats (σ : Schema) (fm : FileMeta) (rg : Nat × Array ColMeta) : GroupStats σ :=
  { rows := rg.1, cols := statsRow fm rg σ }

/-- Estatísticas de cada row group do arquivo, lendo só o rodapé. -/
def fileStats (σ : Schema) (bs : ByteArray) : Except String (Array (GroupStats σ)) := do
  let fm ← readFooter bs
  pure (fm.rowGroups.map (groupStats σ fm))

/-! ## Decisões prontas

Cada uma responde "alguma linha do bloco pode satisfazer isto?". `false` é certeza de que não
(dada a correção das estatísticas); `true` é "talvez". As provas estão em `Proof.ParquetSkip`. -/

namespace ColStats
variable {t : DType}

/-- Pode haver valor `< x`? -/
def mayLt (s : ColStats t) (x : t.Val) : Bool := s.lo.all fun l => t.statLt l x
/-- Pode haver valor `≤ x`? -/
def mayLe (s : ColStats t) (x : t.Val) : Bool := s.lo.all fun l => t.statLe l x
/-- Pode haver valor `> x`? Em floats a resposta é sim, seja qual for o máximo: pode haver NaN, que é maior
que todos. Só nada é maior que o próprio NaN. -/
def mayGt (s : ColStats t) (x : t.Val) : Bool :=
  if t.isFloat then !t.isNaNV x else s.hi.all fun h => t.statLt x h
/-- Pode haver valor `≥ x`? Em floats, sempre (ver `mayGt`). -/
def mayGe (s : ColStats t) (x : t.Val) : Bool := t.isFloat || s.hi.all fun h => t.statLe x h
/-- Pode haver valor `== x` (igualdade da API, com NaN == NaN)? Se `x` não é NaN, os dois limites
valem, também em floats. -/
def mayEq (s : ColStats t) (x : t.Val) : Bool :=
  t.isNaNV x || ((s.lo.all fun l => t.statLe l x) && (s.hi.all fun h => t.statLe x h))
/-- Pode haver nulo? -/
def mayNull (s : ColStats t) : Bool := s.nulls != some 0
/-- Pode haver valor não nulo num bloco de `rows` linhas? -/
def mayValue (s : ColStats t) (rows : Nat) : Bool := s.nulls != some rows

end ColStats

/-! ## Conferência

As estatísticas de um arquivo externo são uma afirmação de quem o gravou. Estas funções a
conferem contra os dados (custa uma leitura completa; serve para testes e diagnóstico). -/

/-- `s` descreve os valores `vs`? -/
def ColStats.check {t : DType} (s : ColStats t) (vs : List (Option t.Val)) : Bool :=
  (s.nulls.all fun k => vs.countP (·.isNone) == k) &&
  vs.all fun
    | none => true
    | some v => t.isNaNV v || ((s.lo.all fun l => t.statLe l v) && (s.hi.all fun h => t.statLe v h))

def StatsRow.check : {σ : Schema} → StatsRow σ → List (Row σ) → Bool
  | [], _, _ => true
  | _ :: _, s, rows => ColStats.check s.1 (rows.map (·.1)) && StatsRow.check s.2 (rows.map (·.2))

/-- As estatísticas do rodapé batem com `dfs`, a leitura completa em pedaços do mesmo arquivo? -/
def statsCheck (σ : Schema) (bs : ByteArray) (dfs : Array (DataFrame σ)) : Bool :=
  match readFooter bs with
  | .error _ => true
  | .ok fm => (fm.rowGroups.toList.zip dfs.toList).all fun x => (statsRow fm x.1 σ).check x.2.toRows

/-! ## Leitura -/

/-- Como `readChunksBytes`, mas só os row groups em que `keep` é `true`. Os outros não são
varridos, descomprimidos nem decodificados. -/
def readChunksWhereBytes (σ : Schema) (bs : ByteArray) (keep : GroupStats σ → Bool) (parallel : Bool := true) :
    Except String (Array (DataFrame σ)) := do
  let fm ← readFooter bs
  pure (← readGroups σ bs fm (fm.rowGroups.toList.filter fun rg => keep (groupStats σ fm rg)) parallel).toArray

/-- Como `readBytes` (um `DataFrame` contíguo), mas só os row groups em que `keep` é `true`. -/
def readWhereBytes (σ : Schema) (bs : ByteArray) (keep : GroupStats σ → Bool) (parallel : Bool := true) :
    Except String (DataFrame σ) := do
  let fm ← readFooter bs
  σ.forM fun (nm, t) => discard (checkColumn fm nm t)
  let rgs := fm.rowGroups.filter fun rg => keep (groupStats σ fm rg)
  let n := rgs.foldl (fun a rg => a + rg.1) 0
  if h : n * 8 < USize.size then
    pure { nrows := n, cols := nanosCols fm h (← buildCols bs fm rgs n parallel σ), small := h }
  else throw "arquivo grande demais para esta plataforma"

/-- `readChunksWhereBytes` a partir de um caminho. O arquivo inteiro ainda é lido do disco (o Lean
não expõe `seek`); o que se poupa é descompressão e decodificação. -/
def readChunksWhere (σ : Schema) (path : System.FilePath) (keep : GroupStats σ → Bool) (parallel : Bool := true) :
    IO (Array (DataFrame σ)) := do
  match readChunksWhereBytes σ (← IO.FS.readBinFile path) keep parallel with
  | .ok dfs => pure dfs
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- `readWhereBytes` a partir de um caminho (ver a nota de `readChunksWhere`). -/
def readWhere (σ : Schema) (path : System.FilePath) (keep : GroupStats σ → Bool) (parallel : Bool := true) :
    IO (DataFrame σ) := do
  match readWhereBytes σ (← IO.FS.readBinFile path) keep parallel with
  | .ok df => pure df
  | .error e => throw (IO.userError s!"{path}: {e}")

end Parquet
end Tabulean
