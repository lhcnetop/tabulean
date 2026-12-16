import Tabulean.Api.Verbs
import Tabulean.Compute.GroupOp
import Tabulean.Compute.IntFloat
import Tabulean.Compute.Quantile
import Tabulean.Proof.GroupOp

/-! # Agregações e agrupamento em listas (especificação)

* `AggExpr σ u`: uma expressão `e : Expr σ t` e uma função de redução
  `List (Option t.Val × Nat) → Option u.Val` sobre os valores do grupo **com a linha de origem**.
  Denotação sobre um grupo de linhas numeradas: `a.eval rows = a.f (rows.map (e.eval ·.1, ·.2))`.
  `sum`, `mean`, `min`, `max`, `count`, `len`, `n_unique`, `first`, `last`, `std` são
  construtores derivados; só a soma de `float64` usa a linha (ver abaixo).
* **Soma de `float64` em blocos** (`blockSumF`): as linhas são divididas em blocos de
  `blockSize` (65536) pela posição no frame; cada bloco soma seus valores em ordem a partir de
  `0`, e as somas dos blocos em que o grupo aparece são somadas em ordem a partir de `0`. É a
  ordem dos kernels paralelos (`groupAgg`, `sumF64`): o resultado é determinístico, não depende
  do número de threads e difere da soma sequencial só por arredondamento. `mean` de `float64`
  usa a mesma soma. Somas de inteiros são exatas (`Int64` modular) e não mudam.
* `groupList key xs`: agrupamento de referência em listas, grupos na ordem da 1ª ocorrência
  (como `group_by(..., maintain_order=True)` do polars).
* Teoremas: os grupos particionam as linhas (`groupList_perm`), a soma das contagens é o número
  de linhas (`sum_len_groupList`) e, para `int64`, a soma das somas por grupo é a soma total
  (`sum_sums_groupList`). O mesmo vale no frame (`agg_len_total`, `agg_sum_total`).

O que liga estas definições aos kernels está em `Api/AggFast.lean`; `group_by` no frame, em
`Api/Agg.lean`. -/

namespace Tabulean

/-! ## Expressões de agregação -/

/-- Soma ignorando nulos (soma vazia = 0, como no polars). -/
def sumVals {t : DType} [NumT t] (vs : List (Option t.Val)) : t.Val :=
  vs.foldr (fun o acc => match o with | some x => NumT.add x acc | none => acc) NumT.zero

/-- Valores não nulos. -/
def nonNull {t : DType} (vs : List (Option t.Val)) : List t.Val := vs.filterMap id

def meanVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := nonNull vs
  if xs.isEmpty then none else some ((xs.foldl (fun a x => a + NumT.toFloat x) 0) / xs.length.toFloat)

/-- Desvio padrão amostral (ddof = 1), em duas passadas. -/
def stdVals {t : DType} [NumT t] (vs : List (Option t.Val)) : Option Float :=
  let xs := (nonNull vs).map NumT.toFloat
  if xs.length < 2 then none else
    let m := xs.foldl (· + ·) 0 / xs.length.toFloat
    some (Float.sqrt (xs.foldl (fun a x => a + (x - m) * (x - m)) 0 / (xs.length - 1).toFloat))

/-- Menor valor: o primeiro, entre iguais. `NaN` é o maior de todos, então só sai se não há outro. -/
def minVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt x m then some x else some m) none

/-- Maior valor que não é `NaN`: o primeiro, entre iguais. Só `NaN`s dão `NaN`, como no polars. -/
def maxVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if !OrdT.isNaN x && (OrdT.isNaN m || OrdT.lt m x) then some x else some m) none

/-- **Soma em blocos** de `Float` (nulos ignorados): cada bloco de `blockSize` linhas (pela
posição `i / blockSize`) soma em ordem a partir de `0`; as somas dos blocos presentes são
somadas em ordem a partir de `0`. Uma linha nula ainda abre seu bloco (contribui `+0`). -/
def blockSumF (vs : List (Option Float × Nat)) : Float := go vs 0 none
where
  go : List (Option Float × Nat) → Float → Option (Nat × Float) → Float
    | [], acc, none => acc
    | [], acc, some (_, p) => acc + p
    | (o, i) :: r, acc, cur =>
      let b := i / blockSize
      let (acc, p) := match cur with
        | some (b', p) => if b' == b then (acc, p) else (acc + p, 0)
        | none => (acc, 0)
      go r acc (some (b, match o with | some x => p + x | none => p))

/-- Soma modular de `int64` e de `int32`: `sumVals` com as instâncias da biblioteca. -/
def sumI64 (vs : List (Option Int64)) : Int64 := sumVals (t := .int64) vs
def sumI32 (vs : List (Option Int32)) : Int32 := sumVals (t := .int32) vs

/-- Soma de um grupo: em blocos para `float64`, sequencial (exata) para os demais tipos. -/
def sumPos : (t : DType) → [NumT t] → List (Option t.Val × Nat) → t.Val
  | .float64, _, vs => blockSumF vs
  | .int64, _, vs => sumI64 (vs.map (·.1))
  | .int32, _, vs => sumI32 (vs.map (·.1))
  | _, _, vs => sumVals (vs.map (·.1))

def meanI64 (vs : List (Option Int64)) : Option Float := meanVals (t := .int64) vs
def meanI32 (vs : List (Option Int32)) : Option Float := meanVals (t := .int32) vs
def stdF64 (vs : List (Option Float)) : Option Float := stdVals (t := .float64) vs
def stdI64 (vs : List (Option Int64)) : Option Float := stdVals (t := .int64) vs
def stdI32 (vs : List (Option Int32)) : Option Float := stdVals (t := .int32) vs

/-- Desvio padrão amostral: `stdVals`, com as instâncias da biblioteca nos tipos dela. -/
def stdPos : (t : DType) → [NumT t] → List (Option t.Val) → Option Float
  | .float64, _, vs => stdF64 vs
  | .int64, _, vs => stdI64 vs
  | .int32, _, vs => stdI32 vs
  | _, _, vs => stdVals vs

/-- Quantil dos valores não nulos, convertidos a `float64` (`Quant.quantL`). -/
def quantVals {t : DType} [NumT t] (q : Float) (m : QuantileMethod) (vs : List (Option t.Val)) : Option Float :=
  Quant.quantL q m ((nonNull vs).map NumT.toFloat)

def quantF64 (q : Float) (m : QuantileMethod) (vs : List (Option Float)) : Option Float := quantVals (t := .float64) q m vs
def quantI64 (q : Float) (m : QuantileMethod) (vs : List (Option Int64)) : Option Float := quantVals (t := .int64) q m vs
def quantI32 (q : Float) (m : QuantileMethod) (vs : List (Option Int32)) : Option Float := quantVals (t := .int32) q m vs

/-- Quantil: `quantVals`, com as instâncias da biblioteca nos tipos dela. -/
def quantPos (q : Float) (m : QuantileMethod) : (t : DType) → [NumT t] → List (Option t.Val) → Option Float
  | .float64, _, vs => quantF64 q m vs
  | .int64, _, vs => quantI64 q m vs
  | .int32, _, vs => quantI32 q m vs
  | _, _, vs => quantVals q m vs

/-- Média: soma em blocos / contagem para `float64`; para os demais, soma em `Float`. -/
def meanPos : (t : DType) → [NumT t] → List (Option t.Val × Nat) → Option Float
  | .float64, _, vs =>
    let k := (nonNull (vs.map (·.1))).length
    if k = 0 then none else some (blockSumF vs / k.toFloat)
  | .int64, _, vs => meanI64 (vs.map (·.1))
  | .int32, _, vs => meanI32 (vs.map (·.1))
  | _, _, vs => meanVals (vs.map (·.1))

/-! ### Agregações que o kernel `groupAgg` calcula

Para cada grupo o kernel dá o número de linhas e o par acumulado por uma operação `Op` sobre uma
coluna codificada em `UInt64`. `Kern f` diz qual é a operação e a codificação (`KernIn`) e como
obter `f` dos três números, com a prova. -/

open GAgg (Op)

/-- O que o kernel lê da expressão agregada e o que acumula. -/
inductive KernIn : DType → Type where
  /-- Soma em blocos (bits do `Float`). -/
  | sumF : KernIn .float64
  /-- Soma modular. -/
  | sum64 : KernIn .int64
  /-- Soma modular de 64 bits dos valores estendidos com sinal. -/
  | sum32 : KernIn .int32
  /-- Máximo (`mx`) ou mínimo. Os inteiros vão com `2^63` somado, o que preserva a ordem sem sinal. -/
  | extB (mx : Bool) : KernIn .bool
  | ext32 (mx : Bool) : KernIn .int32
  | ext64 (mx : Bool) : KernIn .int64
  | extT (mx : Bool) : KernIn .timestamp
  | extD (mx : Bool) : KernIn .date
  | extF (mx : Bool) : KernIn .float64
  /-- Só a validade. -/
  | valid {t : DType} : KernIn t
  /-- Nada: basta o número de linhas. -/
  | none {t : DType} : KernIn t

namespace KernIn
variable {t : DType}

def op : {t : DType} → KernIn t → Op
  | _, .sumF => .sumF
  | _, .sum64 | _, .sum32 => .sumI
  | _, .extB mx | _, .ext32 mx | _, .ext64 mx | _, .extT mx | _, .extD mx => .extU mx
  | _, .extF mx => .extF mx
  | _, .valid | _, .none => .count

/-- Codificação de um valor. -/
def enc : {t : DType} → KernIn t → t.Val → UInt64
  | _, .sumF, x => Float.toBits x
  | _, .sum64, x => Int64.toUInt64 x
  | _, .sum32, x => (Int32.toInt64 x).toUInt64
  | _, .extB _, x => Bool.toUInt64 x
  | _, .ext32 _, x => (Int32.toInt64 x).toUInt64 + 0x8000000000000000
  | _, .ext64 _, x => Int64.toUInt64 x + 0x8000000000000000
  | _, .extT _, x => (Timestamp.micros x).toUInt64 + 0x8000000000000000
  | _, .extD _, x => (Int32.toInt64 (Date.days x)).toUInt64 + 0x8000000000000000
  | _, .extF _, x => Float.toBits x
  | _, .valid, _ | _, .none, _ => 0

/-- Par que o kernel acumula sobre os valores de um grupo. -/
def pair (kd : KernIn t) (vs : List (Option t.Val × Nat)) : Op.St :=
  kd.op.blocks (vs.map fun r => (r.1.map kd.enc, r.2))

/-- O que vale do par `(s, c)` lido do kernel. -/
def Sees : {t : DType} → KernIn t → List (Option t.Val × Nat) → UInt64 → UInt64 → Prop
  | _, .none, _, _, _ => True
  | _, .valid, vs, _, c => c = (KernIn.valid.pair vs).2
  | _, kd, vs, s, c => (s, c) = kd.pair vs

/-- A tabela feita para `a` responde também a `b`? Toda tabela conta os não nulos. -/
def serves : {t : DType} → (a b : KernIn t) → Bool
  | _, _, .none | _, _, .valid => true
  | _, .sumF, .sumF | _, .sum64, .sum64 | _, .sum32, .sum32 => true
  | _, .extB a, .extB b | _, .ext32 a, .ext32 b | _, .ext64 a, .ext64 b
  | _, .extT a, .extT b | _, .extD a, .extD b | _, .extF a, .extF b => a == b
  | _, _, _ => false

/-- Passe feito quando nenhuma tabela pronta serve: para contar uma coluna `float64` já soma. -/
def pass : {t : DType} → KernIn t → KernIn t
  | .float64, .valid => .sumF
  | _, kd => kd

end KernIn

/-- Não nulos, como o kernel os conta. -/
def cntOf {t : DType} (vs : List (Option t.Val × Nat)) : UInt64 :=
  UInt64.ofNat (vs.filter fun r => r.1.isSome).length

theorem KernIn.pair_snd {t : DType} (kd : KernIn t) (vs : List (Option t.Val × Nat)) :
    (kd.pair vs).2 = cntOf vs := by
  rw [pair, Op.blocks_snd, cntOf, List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr; intro r _; simp

theorem KernIn.sees_of_serves {t : DType} (a b : KernIn t) (h : a.serves b = true) (vs : List (Option t.Val × Nat)) :
    b.Sees vs (a.pair vs).1 (a.pair vs).2 := by
  cases b with
  | none => exact trivial
  | valid =>
    show _ = _; rw [pair_snd, pair_snd]
  | _ => cases a <;> first | rfl | (cases h; done) | (cases eq_of_beq h; rfl)

theorem KernIn.serves_pass {t : DType} (a : KernIn t) : a.pass.serves a = true := by
  cases a with
  | valid | none => cases t <;> rfl
  | extB mx | ext32 mx | ext64 mx | extT mx | extD mx | extF mx => cases mx <;> rfl
  | _ => rfl

/-- `Column.ofFn` com o corpo embutido em quem chama. Com tarefas, é preciso: uma função guardada que lê um objeto compartilhado mexe no
contador de referências dele a cada linha. -/
@[inline] def Column.ofFnI {t : DType} (n : Nat) (f : Fin n → Option t.Val) (h : n * 8 < USize.size) : Column t n :=
  { data := t.build n (fun i => (f i).getD default) h, valid := some (Bitmap.ofFn n (fun i => (f i).isSome) h) }

/-- Os resultados dos grupos `o`, `o + 1`, …, pelas palavras deles em `acc`: número de linhas e, se `full`, as duas do acumulador (senão,
zeros). -/
@[inline] def Kern.pieceOf {u : DType} (out : UInt64 → UInt64 → UInt64 → Option u.Val) (acc : ByteArray) (full : Bool) (o len : Nat)
    (h : len * 8 < USize.size) : Column u len :=
  if full then Column.ofFnI len (fun j => out (Raw.rd64 acc (USize.ofNat ((o + j.val) * 5 + 2))) (Raw.rd64 acc (USize.ofNat ((o + j.val) * 5 + 3)))
    (Raw.rd64 acc (USize.ofNat ((o + j.val) * 5 + 4)))) h
  else Column.ofFnI len (fun j => out (Raw.rd64 acc (USize.ofNat ((o + j.val) * 5 + 2))) 0 0) h

structure Kern {t u : DType} (f : List (Option t.Val × Nat) → Option u.Val) where
  kind : KernIn t
  /-- Linhas e par acumulado ↦ resultado. -/
  out : UInt64 → UInt64 → UInt64 → Option u.Val
  ok : ∀ vs, vs.length < 2 ^ 31 → ∀ s c, kind.Sees vs s c → f vs = out (UInt64.ofNat vs.length) s c
  /-- Os resultados de um bloco de grupos. É um campo para o compilador embutir `out` no laço: chamar a função guardada em `out` a cada
  grupo faria as tarefas disputarem o contador de referências dela. -/
  piece : ByteArray → Bool → (o len : Nat) → len * 8 < USize.size → Column u len := fun acc full o len h => Kern.pieceOf out acc full o len h
  piece_eq : piece = Kern.pieceOf out := by rfl

theorem length_nonNull {t : DType} (vs : List (Option t.Val × Nat)) :
    (nonNull (vs.map (·.1))).length = (vs.filter fun r => r.1.isSome).length := by
  induction vs with
  | nil => rfl
  | cons r vs ih =>
    obtain ⟨o, i⟩ := r
    cases o <;> simp_all [nonNull]

theorem toNat_cntOf {t : DType} (vs : List (Option t.Val × Nat)) (h : vs.length < 2 ^ 31) :
    (cntOf vs).toNat = (nonNull (vs.map (·.1))).length := by
  rw [length_nonNull]
  have := List.length_filter_le (fun r : Option t.Val × Nat => r.1.isSome) vs
  exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)

def Kern.len {t : DType} : Kern (t := t) (u := .int64) (fun vs => some (Int64.ofNat vs.length)) where
  kind := .none
  out n _ _ := some n.toInt64
  ok _ _ _ _ _ := rfl

def Kern.count {t : DType} :
    Kern (t := t) (u := .int64) (fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length)) where
  kind := .valid
  out _ _ c := some c.toInt64
  ok vs _ _ c h := by rw [show c = cntOf vs from h.trans (KernIn.pair_snd ..), length_nonNull]; rfl

def Kern.nullCount {t : DType} :
    Kern (t := t) (u := .int64) (fun vs => some (Int64.ofNat ((vs.map (·.1)).filter Option.isNone).length)) where
  kind := .valid
  out n _ c := some (n - c).toInt64
  ok vs hl s c h := by
    rw [show c = cntOf vs from h.trans (KernIn.pair_snd ..)]
    clear h hl
    have : ((vs.map (·.1)).filter Option.isNone).length + (vs.filter fun r => r.1.isSome).length = vs.length := by
      induction vs with
      | nil => rfl
      | cons r vs ih => obtain ⟨o, i⟩ := r; cases o <;> simp_all <;> omega
    unfold cntOf
    rw [← this, UInt64.ofNat_add, UInt64.add_sub_cancel]; rfl

/-- O kernel acumula a soma em blocos da especificação. -/
theorem sumF_pair (vs : List (Option Float × Nat)) :
    Float.ofBits (KernIn.sumF.pair vs).1 = blockSumF vs := by
  have : ∀ (vs : List (Option Float × Nat)) (a : Op.St) (cur : Option (Nat × Op.St)),
      Float.ofBits (Op.sumF.fin ((vs.map fun r => (r.1.map KernIn.sumF.enc, r.2)).foldl Op.sumF.step (a, cur))).1 =
        blockSumF.go vs (Float.ofBits a.1) (cur.map fun q => (q.1, Float.ofBits q.2.1)) := by
    intro vs
    induction vs with
    | nil =>
      intro a cur
      cases cur <;> simp [Op.fin, blockSumF.go, Op.mrg, Op.mrgS, Float.ofBits_toBits]
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro a cur
      rw [List.map_cons, List.foldl_cons]
      have hO : ∀ p : Op.St, Float.ofBits (Op.sumF.addO p (o.map KernIn.sumF.enc, i)).1 =
          match o with | some x => Float.ofBits p.1 + x | none => Float.ofBits p.1 := by
        intro p; cases o <;> simp [Op.addO, Op.add, Op.addS, KernIn.enc, Float.ofBits_toBits]
      have h0 : Float.ofBits ((0, 0) : Op.St).1 = 0 := rfl
      cases cur with
      | none =>
        simp only [Op.step, Option.map_none, blockSumF.go]
        rw [ih]; simp only [Option.map_some, hO, h0]
      | some c =>
        obtain ⟨b, p⟩ := c
        simp only [Op.step, Option.map_some, blockSumF.go]
        split
        · rw [ih]; simp only [Option.map_some, hO]
        · rw [ih]; simp only [Option.map_some, hO, h0, Op.mrg, Op.mrgS, Float.ofBits_toBits]
  exact this vs (0, 0) none

theorem sumI_run (l : List (Option UInt64 × Nat)) : Op.sumI.blocks l = Op.sumI.run l :=
  Op.blocks_eq_run _ (fun p => by simp [Op.mrg, Op.mrgS, Op.mrgC])
    (fun p q x => by simp [Op.mrg, Op.add, Op.mrgS, Op.mrgC, Op.addS, Op.addC, UInt64.add_assoc]) l

theorem sum64_pair (vs : List (Option Int64 × Nat)) :
    (KernIn.sum64.pair vs).1.toInt64 = sumI64 (vs.map (·.1)) := by
  have : ∀ (vs : List (Option Int64 × Nat)) (p : Op.St),
      ((vs.map fun r => (r.1.map KernIn.sum64.enc, r.2)).foldl Op.sumI.addO p).1.toInt64 =
        p.1.toInt64 + sumI64 (vs.map (·.1)) := by
    intro vs
    induction vs with
    | nil => intro p; exact (Int64.add_zero _).symm
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro p
      rw [List.map_cons, List.foldl_cons, ih]
      cases o with
      | none => rfl
      | some x =>
        show (p.1 + x.toUInt64).toInt64 + _ = _ + (x + _)
        rw [UInt64.toInt64_add, Int64.toInt64_toUInt64, Int64.add_assoc]; rfl
  rw [KernIn.pair, show KernIn.sum64.op = .sumI from rfl, sumI_run, Op.run, this]
  exact Int64.zero_add _

theorem sum32_pair (vs : List (Option Int32 × Nat)) :
    (KernIn.sum32.pair vs).1.toInt64.toInt32 = sumI32 (vs.map (·.1)) := by
  have : ∀ (vs : List (Option Int32 × Nat)) (p : Op.St),
      ((vs.map fun r => (r.1.map KernIn.sum32.enc, r.2)).foldl Op.sumI.addO p).1.toInt64.toInt32 =
        p.1.toInt64.toInt32 + sumI32 (vs.map (·.1)) := by
    intro vs
    induction vs with
    | nil => intro p; exact (Int32.add_zero _).symm
    | cons r vs ih =>
      obtain ⟨o, i⟩ := r
      intro p
      rw [List.map_cons, List.foldl_cons, ih]
      cases o with
      | none => rfl
      | some x =>
        show (p.1 + x.toInt64.toUInt64).toInt64.toInt32 + _ = _ + (x + _)
        rw [UInt64.toInt64_add, Int64.toInt64_toUInt64, Int64.toInt32_add, Int32.toInt32_toInt64, Int32.add_assoc]; rfl
  rw [KernIn.pair, show KernIn.sum32.op = .sumI from rfl, sumI_run, Op.run, this]
  exact Int32.zero_add _

def Kern.sum : (t : DType) → [NumT t] → Option (Kern (t := t) (u := t) (fun vs => some (sumPos t vs)))
  | .float64, _ => some
    { kind := .sumF, out := fun _ s _ => some (Float.ofBits s)
      ok := fun vs _ s c h => by rw [show s = _ from congrArg Prod.fst h, sumF_pair]; rfl }
  | .int64, _ => some
    { kind := .sum64, out := fun _ s _ => some s.toInt64
      ok := fun vs _ s c h => by rw [show s = _ from congrArg Prod.fst h, sum64_pair]; rfl }
  | .int32, _ => some
    { kind := .sum32, out := fun _ s _ => some s.toInt64.toInt32
      ok := fun vs _ s c h => by rw [show s = _ from congrArg Prod.fst h, sum32_pair]; rfl }
  | _, _ => none

def Kern.mean : (t : DType) → [NumT t] → Option (Kern (t := t) (u := .float64) (meanPos t))
  | .float64, _ => some
    { kind := .sumF, out := fun _ s c => if c.toNat = 0 then none else some (Float.ofBits s / c.toNat.toFloat)
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, KernIn.pair_snd, sumF_pair,
          toNat_cntOf vs hl]; rfl }
  | _, _ => none

/-! Mínimo e máximo: `best` (em `Proof/GroupOp.lean`) é a forma comum de `minVals` e `maxVals`. -/

theorem nonNull_map {t : DType} (vs : List (Option t.Val × Nat)) : nonNull (vs.map (·.1)) = vs.filterMap (·.1) := by
  rw [nonNull, List.filterMap_map]; rfl

theorem minVals_eq {t : DType} [OrdT t] (vs : List (Option t.Val × Nat)) :
    minVals (vs.map (·.1)) = GAgg.best (fun m x => OrdT.lt x m) none (vs.filterMap (·.1)) := by
  rw [minVals, nonNull_map, GAgg.best]
  congr 1; funext acc x; cases acc <;> rfl

theorem maxVals_eq {t : DType} [OrdT t] (vs : List (Option t.Val × Nat)) :
    maxVals (vs.map (·.1)) = GAgg.best (fun m x => !OrdT.isNaN x && (OrdT.isNaN m || OrdT.lt m x)) none (vs.filterMap (·.1)) := by
  rw [maxVals, nonNull_map, GAgg.best]
  congr 1; funext acc x; cases acc <;> rfl

theorem off64_dec (x : Int64) : (x.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64 = x := by
  rw [UInt64.add_sub_cancel, Int64.toInt64_toUInt64]

/-- Leitura do par de `extU`. -/
@[inline] def outU {α : Type} (mx : Bool) (dec : UInt64 → α) (s c : UInt64) : Option α :=
  if c = 0 then none else some (dec (if mx then s else ~~~s))

/-- Leitura do par de `extF`. -/
@[inline] def outF (s c : UInt64) : Option Float :=
  if c = 0 then none else some (Float.ofBits (~~~s))

def decB (w : UInt64) : Bool := w != 0
def dec32 (w : UInt64) : Int32 := (w - 0x8000000000000000).toInt64.toInt32
def dec64 (w : UInt64) : Int64 := (w - 0x8000000000000000).toInt64
def decT (w : UInt64) : Timestamp := ⟨(w - 0x8000000000000000).toInt64⟩
def decD (w : UInt64) : Date := ⟨dec32 w⟩

theorem extB_spec (mx : Bool) (better : Bool → Bool → Bool) (hb : ∀ a b, better a b = if mx then !a && b else !b && a)
    (vs : List (Option Bool × Nat)) (hl : vs.length < 2 ^ 31) :
    GAgg.best better none (vs.filterMap (·.1)) = outU mx decB ((KernIn.extB mx).pair vs).1 ((KernIn.extB mx).pair vs).2 :=
  GAgg.extU_spec mx Bool.toUInt64 decB better (by decide) (by
    intro a b; rw [hb]; cases mx <;> cases a <;> cases b <;> decide) vs hl

theorem ext32_spec (mx : Bool) (better : Int32 → Int32 → Bool) (hb : ∀ a b, better a b = decide (if mx then a < b else b < a))
    (vs : List (Option Int32 × Nat)) (hl : vs.length < 2 ^ 31) :
    GAgg.best better none (vs.filterMap (·.1)) = outU mx dec32 ((KernIn.ext32 mx).pair vs).1 ((KernIn.ext32 mx).pair vs).2 :=
  GAgg.extU_spec mx (KernIn.ext32 mx).enc dec32 better
    (fun x => by show (x.toInt64.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64.toInt32 = x; rw [off64_dec, Int32.toInt32_toInt64])
    (fun a b => by rw [hb]; cases mx <;> simp [KernIn.enc, off32_lt]) vs hl

theorem ext64_spec (mx : Bool) (better : Int64 → Int64 → Bool) (hb : ∀ a b, better a b = decide (if mx then a < b else b < a))
    (vs : List (Option Int64 × Nat)) (hl : vs.length < 2 ^ 31) :
    GAgg.best better none (vs.filterMap (·.1)) = outU mx dec64 ((KernIn.ext64 mx).pair vs).1 ((KernIn.ext64 mx).pair vs).2 :=
  GAgg.extU_spec mx (KernIn.ext64 mx).enc dec64 better off64_dec
    (fun a b => by rw [hb]; cases mx <;> simp [KernIn.enc, off64_lt]) vs hl

theorem extD_spec (mx : Bool) (better : Date → Date → Bool) (hb : ∀ a b, better a b = decide (if mx then a < b else b < a))
    (vs : List (Option Date × Nat)) (hl : vs.length < 2 ^ 31) :
    GAgg.best better none (vs.filterMap (·.1)) = outU mx decD ((KernIn.extD mx).pair vs).1 ((KernIn.extD mx).pair vs).2 :=
  GAgg.extU_spec mx (KernIn.extD mx).enc decD better
    (fun x => congrArg Date.mk (by
      show (x.days.toInt64.toUInt64 + 0x8000000000000000 - 0x8000000000000000).toInt64.toInt32 = x.days
      rw [off64_dec, Int32.toInt32_toInt64]))
    (fun a b => by
      have e : ∀ a b : Date, a < b ↔ a.days < b.days := fun _ _ => Iff.rfl
      rw [hb]; cases mx <;> simp [KernIn.enc, off32_lt, e]) vs hl

theorem extT_spec (mx : Bool) (better : Timestamp → Timestamp → Bool) (hb : ∀ a b, better a b = decide (if mx then a < b else b < a))
    (vs : List (Option Timestamp × Nat)) (hl : vs.length < 2 ^ 31) :
    GAgg.best better none (vs.filterMap (·.1)) = outU mx decT ((KernIn.extT mx).pair vs).1 ((KernIn.extT mx).pair vs).2 :=
  GAgg.extU_spec mx (KernIn.extT mx).enc decT better (fun x => congrArg Timestamp.mk (off64_dec x.micros))
    (fun a b => by
      have e : ∀ a b : Timestamp, a < b ↔ a.micros < b.micros := fun _ _ => Iff.rfl
      rw [hb]; cases mx <;> simp [KernIn.enc, off64_lt, e]) vs hl

/-- O valor `x` toma o lugar de `m` no `max` (`mx`) ou no `min`? -/
@[inline] def betterOf (t : DType) (mx : Bool) (m x : t.Val) : Bool :=
  if mx then !t.ordNaN x && (t.ordNaN m || t.ordLt m x) else t.ordLt x m

/-- `minVals` e `maxVals` pela ordem do tipo. -/
theorem minVals_ord {t : DType} [OrdT t] (vs : List (Option t.Val × Nat)) :
    minVals (vs.map (·.1)) = GAgg.best (fun m x => t.ordLt x m) none (vs.filterMap (·.1)) := by
  rw [minVals_eq]; congr 1; funext m x; exact OrdT.lt_eq x m

theorem maxVals_ord {t : DType} [OrdT t] (vs : List (Option t.Val × Nat)) :
    maxVals (vs.map (·.1)) =
      GAgg.best (fun m x => !t.ordNaN x && (t.ordNaN m || t.ordLt m x)) none (vs.filterMap (·.1)) := by
  rw [maxVals_eq]; congr 1; funext m x; rw [OrdT.lt_eq, OrdT.isNaN_eq, OrdT.isNaN_eq]

def Kern.min : (t : DType) → [OrdT t] → Option (Kern (t := t) (u := t) (fun vs => minVals (vs.map (·.1))))
  | .bool, _ => some
    { kind := .extB false, out := fun _ s c => outU false decB s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        exact extB_spec false _ (fun _ _ => rfl) vs hl }
  | .int32, _ => some
    { kind := .ext32 false, out := fun _ s c => outU false dec32 s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        exact ext32_spec false _ (fun _ _ => by simp [DType.ordLt]) vs hl }
  | .int64, _ => some
    { kind := .ext64 false, out := fun _ s c => outU false dec64 s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        exact ext64_spec false _ (fun _ _ => by simp [DType.ordLt]) vs hl }
  | .float64, _ => some
    { kind := .extF false, out := fun _ s c => outF s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        refine Eq.trans ?_ (GAgg.extF_spec false vs hl)
        rfl }
  | .timestamp, _ => some
    { kind := .extT false, out := fun _ s c => outU false decT s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        exact extT_spec false _ (fun _ _ => by simp [DType.ordLt]) vs hl }
  | .date, _ => some
    { kind := .extD false, out := fun _ s c => outU false decD s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, minVals_ord]
        exact extD_spec false _ (fun _ _ => by simp [DType.ordLt]) vs hl }
  | _, _ => none

def Kern.max : (t : DType) → [OrdT t] → Option (Kern (t := t) (u := t) (fun vs => maxVals (vs.map (·.1))))
  | .bool, _ => some
    { kind := .extB true, out := fun _ s c => outU true decB s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        exact extB_spec true _ (fun _ _ => rfl) vs hl }
  | .int32, _ => some
    { kind := .ext32 true, out := fun _ s c => outU true dec32 s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        exact ext32_spec true _ (fun _ _ => by simp [DType.ordLt, DType.ordNaN]) vs hl }
  | .int64, _ => some
    { kind := .ext64 true, out := fun _ s c => outU true dec64 s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        exact ext64_spec true _ (fun _ _ => by simp [DType.ordLt, DType.ordNaN]) vs hl }
  | .float64, _ => some
    { kind := .extF true, out := fun _ s c => outF s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        refine Eq.trans ?_ (GAgg.extF_spec true vs hl)
        congr 1; funext m x; exact (DType.floatLtMax_eq m x).symm }
  | .timestamp, _ => some
    { kind := .extT true, out := fun _ s c => outU true decT s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        exact extT_spec true _ (fun _ _ => by simp [DType.ordLt, DType.ordNaN]) vs hl }
  | .date, _ => some
    { kind := .extD true, out := fun _ s c => outU true decD s c
      ok := fun vs hl s c h => by
        rw [show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h, maxVals_ord]
        exact extD_spec true _ (fun _ _ => by simp [DType.ordLt, DType.ordNaN]) vs hl }
  | _, _ => none

/-! ### `mean` de inteiros e `std` numa coluna inteira

Não são do kernel: a definição soma em sequência. `Direct f` calcula `f` de uma coluna com um laço
sobre o buffer, sem montar a lista. -/

/-- Cálculo de `f` sobre todas as linhas de uma coluna. -/
structure Direct {t u : DType} (f : List (Option t.Val × Nat) → Option u.Val) where
  run : {n : Nat} → Column t n → Option u.Val
  ok : ∀ {n : Nat} (c : Column t n), run c = f ((List.finRange n).map fun i => (c.get i, i.val))

/-- Dobra dos valores não nulos de uma coluna, em ordem. -/
@[inline] def foldVals {t : DType} {n : Nat} {β : Type} (c : Column t n) (g : β → t.Val → β) (a : β) : β :=
  match c.valid with
  | none => foldR (fun a i => g a (t.load c.data i)) 0 n a
  | some b => foldR (fun a i => if b.get i then g a (t.load c.data i) else a) 0 n a

theorem foldVals_eq {t : DType} {n : Nat} {β : Type} (c : Column t n) (g : β → t.Val → β) (a : β) :
    foldVals c g a = (nonNull (((List.finRange n).map fun i => (c.get i, i.val)).map (·.1))).foldl g a := by
  have key : foldVals c g a = (List.finRange n).foldl (fun a i => match c.get i with | some x => g a x | none => a) a := by
    obtain ⟨d, v⟩ := c
    unfold foldVals
    cases v with
    | none => simp only; rw [foldR_full]; rfl
    | some b =>
      simp only; rw [foldR_full]
      congr 1; funext a i; simp only [Column.get]; cases b.get i <;> rfl
  rw [key, List.map_map, nonNull]
  clear key
  generalize List.finRange n = l
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.filterMap_cons]
    simp only [Function.comp, id]
    cases c.get i <;> rfl

theorem foldl_succ {α : Type} (l : List α) (k : Nat) : l.foldl (fun k _ => k + 1) k = k + l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons _ l ih => rw [List.foldl_cons, ih, List.length_cons]; omega

@[inline] def meanCol {t : DType} {n : Nat} (tf : t.Val → Float) (c : Column t n) : Option Float :=
  let k := foldVals c (fun k _ => k + 1) (0 : Nat)
  if k = 0 then none else some (foldVals c (fun a x => a + tf x) 0 / k.toFloat)

theorem meanCol_eq {t : DType} [NumT t] {n : Nat} (c : Column t n) :
    meanCol NumT.toFloat c = meanVals (((List.finRange n).map fun i => (c.get i, i.val)).map (·.1)) := by
  unfold meanCol meanVals
  simp only [foldVals_eq, foldl_succ, Nat.zero_add]
  generalize nonNull (((List.finRange n).map fun i => (c.get i, i.val)).map (·.1)) = xs
  cases xs <;> simp

@[inline] def stdCol {t : DType} {n : Nat} (tf : t.Val → Float) (c : Column t n) : Option Float :=
  let k := foldVals c (fun k _ => k + 1) (0 : Nat)
  if k < 2 then none else
    let m := foldVals c (fun a x => a + tf x) 0 / k.toFloat
    some (Float.sqrt (foldVals c (fun a x => let d := tf x - m; a + d * d) 0 / (k - 1).toFloat))

theorem stdCol_eq {t : DType} [NumT t] {n : Nat} (c : Column t n) :
    stdCol NumT.toFloat c = stdVals (((List.finRange n).map fun i => (c.get i, i.val)).map (·.1)) := by
  unfold stdCol stdVals
  simp only [foldVals_eq, foldl_succ, Nat.zero_add, List.length_map, List.foldl_map]

/-! Uma definição por tipo, fora do `match`, para valerem as instâncias da biblioteca. -/

theorem toFloat_i64 : f64OfI64 = NumT.toFloat (t := .int64) := funext f64OfI64_eq
theorem toFloat_i32 : (fun x : Int32 => f64OfI64 x.toInt64) = NumT.toFloat (t := .int32) := funext f64OfI32_eq

def Direct.meanI64 : Direct (t := .int64) (u := .float64) (fun vs => Tabulean.meanI64 (vs.map (·.1))) :=
  ⟨fun c => meanCol f64OfI64 c, fun c => by rw [toFloat_i64]; exact meanCol_eq c⟩
def Direct.meanI32 : Direct (t := .int32) (u := .float64) (fun vs => Tabulean.meanI32 (vs.map (·.1))) :=
  ⟨fun c => meanCol (fun x : Int32 => f64OfI64 x.toInt64) c, fun c => by rw [toFloat_i32]; exact meanCol_eq c⟩
def Direct.stdF64 : Direct (t := .float64) (u := .float64) (fun vs => Tabulean.stdF64 (vs.map (·.1))) :=
  ⟨fun c => stdCol NumT.toFloat c, fun c => stdCol_eq c⟩
def Direct.stdI64 : Direct (t := .int64) (u := .float64) (fun vs => Tabulean.stdI64 (vs.map (·.1))) :=
  ⟨fun c => stdCol f64OfI64 c, fun c => by rw [toFloat_i64]; exact stdCol_eq c⟩
def Direct.stdI32 : Direct (t := .int32) (u := .float64) (fun vs => Tabulean.stdI32 (vs.map (·.1))) :=
  ⟨fun c => stdCol (fun x : Int32 => f64OfI64 x.toInt64) c, fun c => by rw [toFloat_i32]; exact stdCol_eq c⟩

def Direct.mean : (t : DType) → [NumT t] → Option (Direct (t := t) (u := .float64) (meanPos t))
  | .int64, _ => some Direct.meanI64
  | .int32, _ => some Direct.meanI32
  | _, _ => none

def Direct.std : (t : DType) → [NumT t] → Option (Direct (t := t) (u := .float64) (fun vs => stdPos t (vs.map (·.1))))
  | .float64, _ => some Direct.stdF64
  | .int64, _ => some Direct.stdI64
  | .int32, _ => some Direct.stdI32
  | _, _ => none

/-- Distintos (com nulo como um valor), na ordem da 1ª ocorrência. -/
def distinct {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ### Agregações com cálculo próprio por grupo

Não são do kernel, mas também não precisam da lista de valores de cada grupo. `PerGroup f` diz qual é o
cálculo; ele está em `Api/AggGroup.lean`. -/

/-- `tf` é a conversão de um tipo inteiro: a soma pode ser feita em `Int64` (`Parts.meanInt`). -/
inductive IntKind : (t : DType) → (t.Val → Float) → Type where
  | i32 : IntKind .int32 (NumT.toFloat (t := .int32))
  | i64 : IntKind .int64 (NumT.toFloat (t := .int64))

/-- A conversão `tf` para `float64`, coluna a coluna. -/
structure ToF (t : DType) (tf : t.Val → Float) where
  run : {n : Nat} → n * 8 < USize.size → Column t n → Column .float64 n
  ok : ∀ {n : Nat} (h : n * 8 < USize.size) (c : Column t n) (i : Fin n), (run h c).get i = (c.get i).map tf
  int : Option (IntKind t tf) := none

/-- Média em sequência. -/
def meanL (ys : List Float) : Option Float :=
  if ys.length = 0 then none else some (ys.foldl (· + ·) 0 / ys.length.toFloat)

/-- Desvio padrão amostral, em duas passadas em sequência. -/
def stdL (ys : List Float) : Option Float :=
  if ys.length < 2 then none else
    let m := ys.foldl (· + ·) 0 / ys.length.toFloat
    some (Float.sqrt (ys.foldl (fun a x => a + (x - m) * (x - m)) 0 / (ys.length - 1).toFloat))

theorem meanVals_eq {t : DType} [NumT t] (vs : List (Option t.Val)) : meanVals vs = meanL ((nonNull vs).map NumT.toFloat) := by
  unfold meanVals meanL
  simp only [List.foldl_map, List.length_map]
  generalize nonNull vs = xs
  cases xs <;> simp

theorem stdVals_eq {t : DType} [NumT t] (vs : List (Option t.Val)) : stdVals vs = stdL ((nonNull vs).map NumT.toFloat) := rfl

inductive PerGroup {t : DType} : {u : DType} → (List (Option t.Val × Nat) → Option u.Val) → Type where
  | first : PerGroup (u := t) (fun vs => vs.head?.bind (·.1))
  | last : PerGroup (u := t) (fun vs => vs.getLast?.bind (·.1))
  | nUnique : PerGroup (u := .int64) (fun vs => some (Int64.ofNat (distinct (vs.map (·.1))).length))
  /-- `mean` (`sd = false`) ou `std`, com a soma em sequência. -/
  | moments (sd : Bool) {tf : t.Val → Float} (conv : ToF t tf) {f : List (Option t.Val × Nat) → Option (DType.Val .float64)}
      (h : ∀ vs, f vs = (cond sd stdL meanL) ((nonNull (vs.map (·.1))).map tf)) : PerGroup (u := .float64) f
  /-- `median` e `quantile`. -/
  | quant (q : Float) (m : QuantileMethod) {tf : t.Val → Float} (conv : ToF t tf)
      {f : List (Option t.Val × Nat) → Option (DType.Val .float64)}
      (h : ∀ vs, f vs = Quant.quantL q m ((nonNull (vs.map (·.1))).map tf)) : PerGroup (u := .float64) f
  /-- `max` (`mx`) ou `min`: o primeiro dos melhores valores. -/
  | best (mx : Bool) {f : List (Option t.Val × Nat) → Option t.Val}
      (h : ∀ vs, f vs = GAgg.best (betterOf t mx) none (vs.filterMap (·.1))) : PerGroup (u := t) f

def ToF.f64 : ToF .float64 (NumT.toFloat (t := .float64)) := ⟨fun _ c => c, fun _ c i => (Option.map_id' (x := c.get i)).symm, none⟩
def ToF.ofKern {t : DType} {tf : t.Val → Float} (k : Kern1 (t := t) (u := .float64) (fun x => some (tf x))) : ToF t tf :=
  ⟨k.run, fun h c i => by rw [k.ok]; cases c.get i <;> rfl, none⟩
def ToF.i64 : ToF .int64 (NumT.toFloat (t := .int64)) :=
  { ToF.ofKern ((Kern1.total (t := .int64) (u := .float64) (fun x => f64OfI64 x)).congr (fun x => by rw [f64OfI64_eq]; rfl)) with int := some .i64 }
def ToF.i32 : ToF .int32 (NumT.toFloat (t := .int32)) :=
  { ToF.ofKern ((Kern1.total (t := .int32) (u := .float64) (fun x => f64OfI64 x.toInt64)).congr (fun x => by rw [f64OfI32_eq]; rfl)) with int := some .i32 }

def PerGroup.meanI64 : PerGroup (t := .int64) (u := .float64) (fun vs => Tabulean.meanI64 (vs.map (·.1))) :=
  .moments false .i64 (by intro vs; exact meanVals_eq (t := .int64) (vs.map Prod.fst))
def PerGroup.meanI32 : PerGroup (t := .int32) (u := .float64) (fun vs => Tabulean.meanI32 (vs.map (·.1))) :=
  .moments false .i32 (by intro vs; exact meanVals_eq (t := .int32) (vs.map Prod.fst))
def PerGroup.stdF64 : PerGroup (t := .float64) (u := .float64) (fun vs => Tabulean.stdF64 (vs.map (·.1))) :=
  .moments true .f64 (by intro vs; exact stdVals_eq (t := .float64) (vs.map Prod.fst))
def PerGroup.stdI64 : PerGroup (t := .int64) (u := .float64) (fun vs => Tabulean.stdI64 (vs.map (·.1))) :=
  .moments true .i64 (by intro vs; exact stdVals_eq (t := .int64) (vs.map Prod.fst))
def PerGroup.stdI32 : PerGroup (t := .int32) (u := .float64) (fun vs => Tabulean.stdI32 (vs.map (·.1))) :=
  .moments true .i32 (by intro vs; exact stdVals_eq (t := .int32) (vs.map Prod.fst))

def PerGroup.mean : (t : DType) → [NumT t] → Option (PerGroup (t := t) (u := .float64) (meanPos t))
  | .int64, _ => some .meanI64
  | .int32, _ => some .meanI32
  | _, _ => none

def PerGroup.std : (t : DType) → [NumT t] → Option (PerGroup (t := t) (u := .float64) (fun vs => stdPos t (vs.map (·.1))))
  | .float64, _ => some .stdF64
  | .int64, _ => some .stdI64
  | .int32, _ => some .stdI32
  | _, _ => none

def PerGroup.quantile (q : Float) (m : QuantileMethod) :
    (t : DType) → [NumT t] → Option (PerGroup (t := t) (u := .float64) (fun vs => quantPos q m t (vs.map (·.1))))
  | .float64, _ => some (.quant q m .f64 (fun _ => rfl))
  | .int64, _ => some (.quant q m .i64 (fun _ => rfl))
  | .int32, _ => some (.quant q m .i32 (fun _ => rfl))
  | _, _ => none

/-- Agregação: reduz os valores de `e` num grupo. -/
structure AggExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  f : List (Option t.Val × Nat) → Option u.Val
  /-- Como obtê-la do kernel `groupAgg`, se der (`none`: calculada linha a linha). -/
  kern : Option (Kern f) := none
  /-- Como calculá-la direto de uma coluna inteira, se não for do kernel. -/
  direct : Option (Direct f) := none
  /-- Como calculá-la por grupo, se não for do kernel (`none`: pela lista de valores do grupo). -/
  group : Option (PerGroup f) := none

namespace AggExpr
variable {σ : Schema} {u : DType}

/-- Denotação sobre um grupo de linhas (cada uma com sua posição no frame). -/
def eval (a : AggExpr σ u) (rows : List (Row σ × Nat)) : Option u.Val :=
  a.f (rows.map fun r => (a.e.eval r.1, r.2))

instance : ToString (AggExpr σ u) := ⟨fun a => s!"{a.e}.{a.name}()"⟩

end AggExpr

namespace Expr
variable {σ : Schema} {t : DType}

def sum [NumT t] (e : Expr σ t) : AggExpr σ t := { name := "sum", e, f := fun vs => some (sumPos t vs), kern := Kern.sum t }
def mean [NumT t] (e : Expr σ t) : AggExpr σ .float64 :=
  { name := "mean", e, f := meanPos t, kern := Kern.mean t, direct := Direct.mean t,
    group := PerGroup.mean t }
def std [NumT t] (e : Expr σ t) : AggExpr σ .float64 :=
  { name := "std", e, f := fun vs => stdPos t (vs.map (·.1)), direct := Direct.std t,
    group := PerGroup.std t }
/-- Quantil `q`, entre 0 e 1 (fora disso dá nulo; no polars é erro). Como lá, `NaN` é o maior valor. -/
def quantile [NumT t] (e : Expr σ t) (q : Float) (interpolation : QuantileMethod := .nearest) : AggExpr σ .float64 :=
  { name := "quantile", e, f := fun vs => quantPos q interpolation t (vs.map (·.1)), group := PerGroup.quantile q interpolation t }
/-- Mediana: com um número par de valores, a média dos dois do meio. -/
def median [NumT t] (e : Expr σ t) : AggExpr σ .float64 := { e.quantile 0.5 .linear with name := "median" }
def min [OrdT t] (e : Expr σ t) : AggExpr σ t :=
  { name := "min", e, f := fun vs => minVals (vs.map (·.1)), kern := Kern.min t,
    group := some (.best false minVals_ord) }
def max [OrdT t] (e : Expr σ t) : AggExpr σ t :=
  { name := "max", e, f := fun vs => maxVals (vs.map (·.1)), kern := Kern.max t,
    group := some (.best true maxVals_ord) }
/-- Número de valores não nulos. -/
def count (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "count", e, f := fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length), kern := some Kern.count }
def nullCount (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "null_count", e, f := fun vs => some (Int64.ofNat ((vs.map (·.1)).filter Option.isNone).length),
    kern := some Kern.nullCount }
/-- Número de valores distintos (nulo conta como um valor, como no polars). -/
def nUnique (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "n_unique", e, f := fun vs => some (Int64.ofNat (distinct (vs.map (·.1))).length), group := some .nUnique }
def first (e : Expr σ t) : AggExpr σ t := { name := "first", e, f := fun vs => vs.head?.bind (·.1), group := some .first }
def last (e : Expr σ t) : AggExpr σ t := { name := "last", e, f := fun vs => vs.getLast?.bind (·.1), group := some .last }

end Expr

/-- Número de linhas do grupo (`pl.len()`). -/
def len {σ : Schema} : AggExpr σ .int64 := 
  { name := "len", e := Expr.lit (t := .bool) none, f := fun vs => some (Int64.ofNat vs.length), kern := some Kern.len }

/-- Agregações nomeadas; schema de saída no tipo. Construa com `aggs![…]`. -/
inductive Aggs (σ : Schema) : Schema → Type where
  | nil : Aggs σ []
  | cons (nm : String) {u : DType} {α : Schema} (a : AggExpr σ u) (rest : Aggs σ α) : Aggs σ ((nm, u) :: α)

/-- Denotação: a linha de agregados de um grupo. -/
def Aggs.eval {σ : Schema} : {α : Schema} → Aggs σ α → List (Row σ × Nat) → Row α
  | [], .nil, _ => ()
  | _ :: _, .cons _ a rest, rows => (a.eval rows, rest.eval rows)

/-! ## Agrupamento em listas e seus teoremas -/

section Group
variable {K α : Type} [BEq K]

/-- Põe `x` no grupo de chave `k` (ou cria um grupo novo no fim). -/
def addTo (k : K) (x : α) : List (K × List α) → List (K × List α)
  | [] => [(k, [x])]
  | (k', xs) :: gs => if k' == k then (k', xs ++ [x]) :: gs else (k', xs) :: addTo k x gs

/-- Grupos por chave, na ordem da 1ª ocorrência; cada grupo na ordem original. -/
def groupList (key : α → K) (xs : List α) : List (K × List α) :=
  xs.foldl (fun gs x => addTo (key x) x gs) []

theorem perm_addTo (k : K) (x : α) (gs : List (K × List α)) :
    ((addTo k x gs).flatMap (·.2)).Perm (gs.flatMap (·.2) ++ [x]) := by
  induction gs with
  | nil => simp [addTo]
  | cons g gs ih =>
    obtain ⟨k', xs⟩ := g
    simp only [addTo]
    split
    · simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
      exact List.Perm.append_left _ (by simpa using (List.perm_middle (a := x) (l₂ := [])).symm)
    · simp only [List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ ih

theorem perm_foldl_addTo (key : α → K) (xs : List α) (gs : List (K × List α)) :
    ((xs.foldl (fun gs x => addTo (key x) x gs) gs).flatMap (·.2)).Perm (gs.flatMap (·.2) ++ xs) := by
  induction xs generalizing gs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have := (perm_addTo (key x) x gs).append_right xs
    simpa [List.append_assoc] using this

/-- **Os grupos particionam a entrada**: concatenados, são uma permutação das linhas. -/
theorem groupList_perm (key : α → K) (xs : List α) :
    ((groupList key xs).flatMap (·.2)).Perm xs := by
  simpa [groupList] using perm_foldl_addTo key xs []

theorem length_addTo_le (k : K) (x : α) (gs : List (K × List α)) :
    (addTo k x gs).length ≤ gs.length + 1 := by
  induction gs with
  | nil => simp [addTo]
  | cons g gs ih =>
    obtain ⟨k', xs⟩ := g
    simp only [addTo]; split <;> simp <;> omega

theorem length_groupList_le (key : α → K) (xs : List α) : (groupList key xs).length ≤ xs.length := by
  suffices ∀ gs : List (K × List α), (xs.foldl (fun gs x => addTo (key x) x gs) gs).length ≤ gs.length + xs.length by
    simpa [groupList] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro gs
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addTo (key x) x gs)
    have := length_addTo_le (key x) x gs
    omega

/-- **Contagem total**: a soma dos tamanhos dos grupos é o número de linhas. -/
theorem sum_len_groupList (key : α → K) (xs : List α) :
    ((groupList key xs).map (·.2.length)).sum = xs.length := by
  rw [← (groupList_perm key xs).length_eq, List.length_flatMap]

end Group

/-! ### Somas `int64`: a soma das somas dos grupos é a soma total -/

@[simp] theorem sumVals_nil {t : DType} [NumT t] : sumVals (t := t) [] = NumT.zero := rfl
@[simp] theorem sumVals_cons_none {t : DType} [NumT t] (a : List (Option t.Val)) :
    sumVals (none :: a) = sumVals a := rfl
@[simp] theorem sumVals_cons_some {t : DType} [NumT t] (x : t.Val) (a : List (Option t.Val)) :
    sumVals (some x :: a) = NumT.add x (sumVals a) := rfl

theorem sumVals_int64_append (a b : List (Option Int64)) :
    sumVals (t := .int64) (a ++ b) = sumVals (t := .int64) a + sumVals (t := .int64) b := by
  induction a with
  | nil => show sumVals (t := .int64) b = 0 + _; rw [Int64.zero_add]
  | cons o a ih =>
    rw [List.cons_append]
    cases o with
    | none => rw [sumVals_cons_none, sumVals_cons_none, ih]
    | some x =>
      rw [sumVals_cons_some, sumVals_cons_some, ih]
      show x + (_ + _) = x + _ + _
      rw [Int64.add_assoc]

theorem sumVals_int64_perm {a b : List (Option Int64)} (h : a.Perm b) :
    sumVals (t := .int64) a = sumVals (t := .int64) b := by
  unfold sumVals
  apply h.foldr_eq'
  intro x _ y _ z
  cases x with
  | none => cases y <;> rfl
  | some a => cases y with
    | none => rfl
    | some b =>
      show b + (a + z) = a + (b + z)
      rw [← Int64.add_assoc, ← Int64.add_assoc, Int64.add_comm b a]

theorem sumVals_int64_flatMap {β : Type} (L : List β) (g : β → List (Option Int64)) :
    sumVals (t := .int64) (L.flatMap g) = (L.map (fun b => sumVals (t := .int64) (g b))).foldr (· + ·) 0 := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.flatMap_cons, sumVals_int64_append, ih, List.map_cons, List.foldr_cons]

/-- **Conservação da soma** (inteiros): somar por grupo e depois somar os grupos dá a soma total. -/
theorem sum_sums_groupList {α K : Type} [BEq K] (key : α → K) (v : α → Option Int64) (xs : List α) :
    ((groupList key xs).map (fun g => sumVals (t := .int64) (g.2.map v))).foldr (· + ·) 0
      = sumVals (t := .int64) (xs.map v) := by
  have hp := (groupList_perm key xs).map v
  rw [← sumVals_int64_perm hp, List.map_flatMap, sumVals_int64_flatMap]

end Tabulean
