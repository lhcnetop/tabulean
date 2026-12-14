import Tabulean.Api.Verbs
import Tabulean.Compute.GroupOp
import Tabulean.Proof.FloatBits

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

def minVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt x m then some x else some m) none

def maxVals {t : DType} [OrdT t] (vs : List (Option t.Val)) : Option t.Val :=
  (nonNull vs).foldl (fun acc x => match acc with
    | none => some x
    | some m => if OrdT.lt m x then some x else some m) none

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

/-- Média: soma em blocos / contagem para `float64`; para os demais, soma em `Float`. -/
def meanPos : (t : DType) → [NumT t] → List (Option t.Val × Nat) → Option Float
  | .float64, _, vs =>
    let k := (nonNull (vs.map (·.1))).length
    if k = 0 then none else some (blockSumF vs / k.toFloat)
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
  /-- Só a validade. -/
  | valid {t : DType} : KernIn t
  /-- Nada: basta o número de linhas. -/
  | none {t : DType} : KernIn t

namespace KernIn
variable {t : DType}

def op : {t : DType} → KernIn t → Op
  | _, .sumF => .sumF
  | _, .sum64 | _, .sum32 => .sumI
  | _, .valid | _, .none => .count

/-- Codificação de um valor. -/
def enc : {t : DType} → KernIn t → t.Val → UInt64
  | _, .sumF, x => Float.toBits x
  | _, .sum64, x => Int64.toUInt64 x
  | _, .sum32, x => (Int32.toInt64 x).toUInt64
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
  | _, _, _ => false

/-- Passe feito quando nenhuma tabela pronta serve: para contar uma coluna `float64` já soma. -/
def pass : {t : DType} → KernIn t → KernIn t
  | .float64, _ => .sumF
  | _, kd => kd

end KernIn

/-- Não nulos, como o kernel os conta. -/
def cntOf {t : DType} (vs : List (Option t.Val × Nat)) : UInt64 :=
  UInt64.ofNat (vs.filter fun r => r.1.isSome).length

theorem KernIn.pair_snd {t : DType} (kd : KernIn t) (vs : List (Option t.Val × Nat)) : (kd.pair vs).2 = cntOf vs := by
  rw [pair, Op.blocks_snd, cntOf, List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr; intro r _; simp

theorem KernIn.sees_of_serves {t : DType} (a b : KernIn t) (h : a.serves b = true) (vs : List (Option t.Val × Nat)) :
    b.Sees vs (a.pair vs).1 (a.pair vs).2 := by
  cases b with
  | none => exact trivial
  | valid => show _ = _; rw [pair_snd, pair_snd]
  | _ => cases a <;> first | rfl | cases h

theorem KernIn.serves_pass {t : DType} (a : KernIn t) : a.pass.serves a = true := by
  cases a with
  | valid | none => cases t <;> rfl
  | _ => rfl

structure Kern {t u : DType} (f : List (Option t.Val × Nat) → Option u.Val) where
  kind : KernIn t
  /-- Linhas e par acumulado ↦ resultado. -/
  out : UInt64 → UInt64 → UInt64 → Option u.Val
  ok : ∀ vs, vs.length < 2 ^ 31 → ∀ s c, kind.Sees vs s c → f vs = out (UInt64.ofNat vs.length) s c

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

/-- Agregação: reduz os valores de `e` num grupo. -/
structure AggExpr (σ : Schema) (u : DType) where
  name : String
  {t : DType}
  e : Expr σ t
  f : List (Option t.Val × Nat) → Option u.Val
  /-- Como obtê-la do kernel `groupAgg`, se der (`none`: calculada linha a linha). -/
  kern : Option (Kern f) := none

namespace AggExpr
variable {σ : Schema} {u : DType}

/-- Denotação sobre um grupo de linhas (cada uma com sua posição no frame). -/
def eval (a : AggExpr σ u) (rows : List (Row σ × Nat)) : Option u.Val :=
  a.f (rows.map fun r => (a.e.eval r.1, r.2))

instance : ToString (AggExpr σ u) := ⟨fun a => s!"{a.e}.{a.name}()"⟩

end AggExpr

/-- Distintos (com nulo como um valor), na ordem da 1ª ocorrência. -/
def distinct {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

namespace Expr
variable {σ : Schema} {t : DType}

def sum [NumT t] (e : Expr σ t) : AggExpr σ t := { name := "sum", e, f := fun vs => some (sumPos t vs), kern := Kern.sum t }
def mean [NumT t] (e : Expr σ t) : AggExpr σ .float64 := { name := "mean", e, f := meanPos t, kern := Kern.mean t }
def std [NumT t] (e : Expr σ t) : AggExpr σ .float64 := { name := "std", e, f := fun vs => stdVals (vs.map (·.1)) }
def min [OrdT t] (e : Expr σ t) : AggExpr σ t := { name := "min", e, f := fun vs => minVals (vs.map (·.1)) }
def max [OrdT t] (e : Expr σ t) : AggExpr σ t := { name := "max", e, f := fun vs => maxVals (vs.map (·.1)) }
/-- Número de valores não nulos. -/
def count (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "count", e, f := fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length), kern := some Kern.count }
def nullCount (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "null_count", e, f := fun vs => some (Int64.ofNat ((vs.map (·.1)).filter Option.isNone).length),
    kern := some Kern.nullCount }
/-- Número de valores distintos (nulo conta como um valor, como no polars). -/
def nUnique (e : Expr σ t) : AggExpr σ .int64 :=
  { name := "n_unique", e, f := fun vs => some (Int64.ofNat (distinct (vs.map (·.1))).length) }
def first (e : Expr σ t) : AggExpr σ t := { name := "first", e, f := fun vs => vs.head?.bind (·.1) }
def last (e : Expr σ t) : AggExpr σ t := { name := "last", e, f := fun vs => vs.getLast?.bind (·.1) }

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
