import Tabulean.Ops
import Tabulean.Compute.Par

/-! Agregações (null-aware) com execução paralela por blocos.

* `sumI64`: igual à especificação sequencial `sumI64Spec` (soma em `Int64`, com estouro em
  complemento de 2) para **qualquer** número de tarefas (`sumI64_eq`).
* `sumF64`: a semântica da soma de `Float` é fixada *em blocos de `blockSize` linhas*
  (`sumF64Spec`), o que a torna determinística e independente do número de tarefas
  (`sumF64_eq`). Difere da soma sequencial só por arredondamento.
* `count`, `mean`, `min`/`max`. -/

set_option linter.deprecated false

namespace Tabulean

/-- Tamanho do bloco ("morsel") das operações paralelas. -/
def blockSize : Nat := 65536

/-- Número de blocos para `n` linhas. -/
@[inline] def nBlocks (n : Nat) : Nat := (n + blockSize - 1) / blockSize

theorem nBlocks_cover (n : Nat) : n ≤ nBlocks n * blockSize := by
  unfold nBlocks blockSize; omega

/-- Soma em blocos, paralela, de valores `Int64` = soma sequencial. -/
theorem sumBlocks_eq {n : Nat} (g : Fin n → Int64) (T : Nat) :
    parCombine (nBlocks n) (fun b => foldR (fun a i => a + g i) (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T = (List.finRange n).foldl (fun a i => a + g i) 0 := by
  rw [parCombine_eq, foldR_blocks (fun a i => a + g i) 0 blockSize (nBlocks n) (nBlocks_cover n) (· + ·)
    (fun acc lo hi => (foldR_hom (· + ·) 0 g Int64.add_assoc Int64.zero_add Int64.add_zero lo hi acc).symm),
    foldR_full]

namespace Column
variable {t : DType} {n : Nat}

theorem foldl_ofFn {α β : Type} (f : Fin n → α) (g : β → α → β) (init : β) :
    (List.ofFn f).foldl g init = (List.finRange n).foldl (fun a i => g a (f i)) init := by
  rw [show List.ofFn f = (List.finRange n).map f by simp [List.finRange, List.map_ofFn]; rfl, List.foldl_map]

/-! ### Soma de `Int64` -/

/-- Especificação: soma dos valores não nulos (aritmética de `Int64`). -/
def sumI64Spec (c : Column .int64 n) : Int64 := (List.ofFn c.get).foldl (fun a o => a + o.getD 0) 0

/-- Soma rápida e paralela (`T` tarefas; `T ≤ 1` = sequencial). -/
def sumI64 (c : Column .int64 n) (T : Nat := 1) : Int64 :=
  match c.valid with
  | none => parCombine (nBlocks n)
      (fun b => foldR (fun a i => a + DType.load .int64 c.data i) (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T
  | some v => parCombine (nBlocks n)
      (fun b => foldR (fun a i => a + (if v.get i then DType.load .int64 c.data i else 0))
        (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T

theorem sumI64_eq (c : Column .int64 n) (T : Nat) : c.sumI64 T = c.sumI64Spec := by
  unfold sumI64 sumI64Spec
  rw [foldl_ofFn]
  cases c with
  | mk d v =>
    cases v with
    | none => simp only; rw [sumBlocks_eq]; simp [get]
    | some v =>
      simp only; rw [sumBlocks_eq]
      congr; funext a i; simp only [get]; split <;> simp_all

/-! ### Soma de `Float` (semântica em blocos) -/

/-- Especificação: soma por blocos de `blockSize` linhas (cada bloco somado em ordem a partir
de `0`, blocos somados em ordem). Nulos são pulados (como no `groupAgg` e em `blockSumF` da API;
somar `0` mudaria `-0.0` para `0.0`). -/
def sumF64Spec (c : Column .float64 n) : Float :=
  foldR (n := nBlocks n) (fun acc b => acc +
      foldR (fun a i => match c.get i with | some x => a + x | none => a)
        (b.val * blockSize) ((b.val + 1) * blockSize) 0)
    0 (nBlocks n) 0

def sumF64 (c : Column .float64 n) (T : Nat := 1) : Float :=
  match c.valid with
  | none => parCombine (nBlocks n)
      (fun b => foldR (fun a i => a + DType.load .float64 c.data i) (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T
  | some v => parCombine (nBlocks n)
      (fun b => foldR (fun a i => if v.get i then a + DType.load .float64 c.data i else a)
        (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T

theorem sumF64_eq (c : Column .float64 n) (T : Nat) : c.sumF64 T = c.sumF64Spec := by
  unfold sumF64 sumF64Spec
  cases c with
  | mk d v =>
    cases v with
    | none => simp only; rw [parCombine_eq]; simp [get]
    | some v =>
      simp only; rw [parCombine_eq]
      congr; funext acc b; congr; funext a i; simp only [get]; split <;> simp_all

/-! ### Contagem, média, mínimo e máximo -/

/-- Especificação: número de valores não nulos. -/
def countSpec (c : Column t n) : Nat := (List.ofFn c.get).countP (·.isSome)

def count (c : Column t n) (T : Nat := 1) : Nat :=
  match c.valid with
  | none => n
  | some v => parCombine (nBlocks n)
      (fun b => foldR (fun a i => a + (if v.get i then 1 else 0)) (b.val * blockSize) ((b.val + 1) * blockSize) 0)
      (· + ·) 0 T

theorem count_eq (c : Column t n) (T : Nat) : c.count T = c.countSpec := by
  unfold count countSpec
  rw [List.countP_eq_length_filter]
  cases c with
  | mk d v =>
    cases v with
    | none =>
      show n = _
      rw [List.filter_eq_self.mpr (by intro a ha; simp [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; rfl)]
      simp
    | some v =>
      simp only
      rw [parCombine_eq, foldR_blocks (fun a i => a + (if v.get i then 1 else 0)) 0 blockSize (nBlocks n)
        (nBlocks_cover n) (· + ·)
        (fun acc lo hi => (foldR_hom (· + ·) 0 (fun i => if v.get i then 1 else 0) Nat.add_assoc Nat.zero_add
          Nat.add_zero lo hi acc).symm), foldR_full]
      rw [show List.ofFn (get ⟨d, some v⟩) = (List.finRange n).map (get ⟨d, some v⟩) by
        simp [List.finRange, List.map_ofFn]; rfl]
      rw [List.filter_map, List.length_map]
      generalize List.finRange n = l
      suffices ∀ k, l.foldl (fun a i => a + if v.get i = true then 1 else 0) k
          = k + (l.filter ((·.isSome) ∘ get ⟨d, some v⟩)).length by simpa using this 0
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro k
        simp only [List.foldl_cons, ih, List.filter_cons, Function.comp, get]
        by_cases hx : v.get x <;> simp [hx] <;> omega

/-- Média dos não nulos (`none` se não houver nenhum). -/
def meanF64 (c : Column .float64 n) (T : Nat := 1) : Option Float :=
  let k := c.count T
  if k = 0 then none else some (c.sumF64 T / k.toFloat)

def meanI64 (c : Column .int64 n) (T : Nat := 1) : Option Float :=
  let k := c.count T
  if k = 0 then none else some ((c.sumI64 T).toFloat / k.toFloat)

/-- Mínimo/máximo em blocos (sentinela = elemento neutro; o resultado é `none` se não há válidos). -/
@[inline] def minmaxBlocks (c : Column t n) (sel : t.Val → t.Val → t.Val) (neutral : t.Val) (T : Nat) : t.Val :=
  match c.valid with
  | none => parCombine (nBlocks n)
      (fun b => foldR (fun a i => sel a (t.load c.data i)) (b.val * blockSize) ((b.val + 1) * blockSize) neutral)
      sel neutral T
  | some v => parCombine (nBlocks n)
      (fun b => foldR (fun a i => if v.get i then sel a (t.load c.data i) else a)
        (b.val * blockSize) ((b.val + 1) * blockSize) neutral)
      sel neutral T

def minI64 (c : Column .int64 n) (T : Nat := 1) : Option Int64 :=
  if c.count T = 0 then none else some (c.minmaxBlocks (fun a x => if x < a then x else a) Int64.maxValue T)
def maxI64 (c : Column .int64 n) (T : Nat := 1) : Option Int64 :=
  if c.count T = 0 then none else some (c.minmaxBlocks (fun a x => if a < x then x else a) Int64.minValue T)
def minF64 (c : Column .float64 n) (T : Nat := 1) : Option Float :=
  if c.count T = 0 then none else some (c.minmaxBlocks (fun a x => if x < a then x else a) (1.0 / 0.0) T)
def maxF64 (c : Column .float64 n) (T : Nat := 1) : Option Float :=
  if c.count T = 0 then none else some (c.minmaxBlocks (fun a x => if a < x then x else a) (-1.0 / 0.0) T)

end Column
end Tabulean
