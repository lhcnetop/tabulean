import Tabulean.Api.Verbs
import Tabulean.Api.Narrow
import Tabulean.IO.Kernels

/-! # O resultado de um filtro sem copiar as linhas

`Picked σ` é uma tabela de origem e as linhas dela que ficam, um bit por linha (`Sel`). No plano lazy (`Api/Lazy.lean`), `filter`,
`select` e `withColumns` entregam um `Picked` à operação seguinte: dois filtros combinam os bits, e um `select` calcula sobre a origem.
As linhas só são copiadas no fim (`force`), e só nas colunas que saem.

| passo | o que faz | contrato |
|---|---|---|
| `Picked.filter` | "e" entre os bits | `toRows_filter` |
| `Picked.select`, `Picked.withColumns` | contas sobre a origem, com os mesmos bits | `toRows_select`, `toRows_withColumns` |
| `Picked.selectDF` | `select` como último passo | `toRows_selectDF` |
| `Picked.force` | copia as linhas escolhidas | `toRows_force` |
| `Picked.slice` | copia só a faixa pedida das linhas escolhidas | `toRows_slice` |
| `Picked.sort` (`Api/PickedSort.lean`) | ordena as chaves escolhidas e copia as linhas uma vez | `toRows_sort` |

**Quando se copia antes.** Uma conta sobre a origem também passa pelas linhas descartadas. Quando ficam poucas (`Sel.under`), copiá-las
primeiro sai mais barato. A escolha só muda o tempo: os dois lados têm o mesmo contrato. -/

namespace Tabulean

/-- Quais das `n` linhas ficam, na ordem da tabela. -/
inductive Sel (n : Nat) where
  | all
  | mask (m : Bitmap n)

namespace Sel
variable {n : Nat}

/-- As linhas escolhidas. -/
def rows : Sel n → List (Fin n)
  | .all => List.finRange n
  | .mask m => (List.finRange n).filter m.get

/-- Quantas linhas ficam. Só decide o caminho mais rápido: nenhum teorema depende da conta. -/
def count : Sel n → Nat
  | .all => n
  | .mask m => IO.K.popcount m.bytes n

/-- Fica menos de uma linha em cada `k`? -/
def under (k : Nat) : Sel n → Bool
  | .all => false
  | s => s.count * k < n

end Sel

/-- Uma tabela de origem e as linhas dela que ficam. -/
structure Picked (σ : Schema) where
  base : DataFrame σ
  sel : Sel base.nrows

namespace Picked
variable {σ : Schema}

/-- As linhas que a tabela escolhida representa. -/
def toRows (v : Picked σ) : List (Row σ) := v.sel.rows.map v.base.row

/-- Todas as linhas de `df`. -/
def of (df : DataFrame σ) : Picked σ := ⟨df, .all⟩

@[simp] theorem toRows_of (df : DataFrame σ) : (of df).toRows = df.toRows := (df.toRows_eq_map).symm

/-- Copia as linhas escolhidas. Se são todas, nada é copiado. -/
def force : Picked σ → DataFrame σ
  | ⟨df, .all⟩ => df
  | ⟨df, .mask m⟩ => df.keepBits m 16

/-- **`force` não muda as linhas.** -/
@[simp] theorem toRows_force (v : Picked σ) : v.force.toRows = v.toRows := by
  obtain ⟨df, _ | m⟩ := v
  · exact (toRows_of df).symm
  · exact df.toRows_keepBits m 16

/-- As linhas `o … o + len - 1` das escolhidas. As que o filtro deixou fora da faixa não são copiadas. -/
def slice (v : Picked σ) (o len : Nat) : DataFrame σ :=
  match v with
  | ⟨df, .all⟩ => df.slice o len
  | ⟨df, .mask m⟩ =>
    -- em tabelas pequenas, copiar as linhas custa menos do que listar os índices
    if hn : 8192 ≤ df.nrows then
      have hn : 0 < df.nrows := by omega
      match selBits? m (if df.nrows < 65536 then 1 else 16) with
      | some ⟨k, b⟩ =>
        if h : min len (k - o) * 8 < USize.size then
          df.takeFn (m := min len (k - o)) (fun j => selAt hn b ⟨o + j.val, by omega⟩) h 16
        else (force ⟨df, .mask m⟩).slice o len
      | none => (force ⟨df, .mask m⟩).slice o len
    else (force ⟨df, .mask m⟩).slice o len

/-- **Especificação de `Picked.slice`**: cortar as linhas escolhidas = copiar todas e depois cortar. -/
theorem toRows_slice (v : Picked σ) (o len : Nat) : (v.slice o len).toRows = (v.toRows.drop o).take len := by
  obtain ⟨df, _ | m⟩ := v
  · rw [← toRows_force]; exact df.toRows_slice o len
  · have key : ((force ⟨df, .mask m⟩).slice o len).toRows = ((toRows ⟨df, .mask m⟩).drop o).take len := by
      rw [DataFrame.toRows_slice, toRows_force]
    unfold slice
    simp only
    split
    · rename_i hn
      split
      · rename_i k b hb
        split
        · rename_i h
          have e := selBits?_spec (by omega : 0 < df.nrows) hb
          have e2 : (DataFrame.selIdx df.nrows fun i => m.get i).toList = (List.finRange df.nrows).filter m.get := by
            rw [DataFrame.selIdx, Array.toList_filter]; congr 1; simp [Array.finRange, List.finRange]
          rw [DataFrame.toRows_takeFn]
          show _ = ((((List.finRange df.nrows).filter m.get).map df.row).drop o).take len
          rw [← e2, ← e]
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        · exact key
      · exact key
    · exact key

/-- Copia já as linhas, se são poucas. Todas as colunas seriam copiadas, e por isso o limite cai com o número delas. -/
def settle (v : Picked σ) : Picked σ := if v.sel.under (max 2 σ.length) then of v.force else v

@[simp] theorem toRows_settle (v : Picked σ) : v.settle.toRows = v.toRows := by
  unfold settle; split
  · rw [toRows_of, toRows_force]
  · rfl

/-! ## filter -/

/-- Os bits de `e`, calculados sobre a origem, combinados com os de antes. -/
def andTrue (v : Picked σ) (e : Expr σ .bool) : Picked σ :=
  let b := trueBits v.base.small (e.evalColT v.base 16)
  ⟨v.base, .mask (match v.sel with
    | .all => b
    | .mask m => m.and b)⟩

theorem toRows_andTrue (v : Picked σ) (e : Expr σ .bool) : (v.andTrue e).toRows = v.toRows.filter e.holds := by
  obtain ⟨df, s⟩ := v
  have hb : ∀ i, (trueBits df.small (e.evalColT df 16)).get i = e.holds (df.row i) := fun i => by
    rw [get_trueBits, Expr.get_evalColT, Expr.get_evalCol, e.evalM_eq_eval]; rfl
  cases s with
  | all =>
    simp only [andTrue, toRows, Sel.rows, List.filter_map]
    congr 1; exact List.filter_congr fun i _ => hb i
  | mask m =>
    simp only [andTrue, toRows, Sel.rows, List.filter_map, List.filter_filter]
    congr 1; refine List.filter_congr fun i _ => ?_
    rw [Bitmap.get_and, hb, Bool.and_comm]; rfl

/-- As linhas escolhidas em que `e` vale. Dois filtros seguidos combinam os bits. -/
def filter (v : Picked σ) (e : Expr σ .bool) : Picked σ := v.settle.andTrue e

/-- **Especificação de `Picked.filter`.** -/
theorem toRows_filter (v : Picked σ) (e : Expr σ .bool) : (v.filter e).toRows = v.toRows.filter e.holds := by
  rw [filter, toRows_andTrue, toRows_settle]

/-! ## select e with_columns -/

/-- Todas as expressões são colunas? Então `select` não calcula nada. -/
def _root_.Tabulean.Exprs.plain : {τ : Schema} → Exprs σ τ → Bool
  | _, .nil => true
  | _, .cons _ (.col _) es => es.plain
  | _, .cons .. => false

/-- `select` sobre a origem, com as mesmas linhas escolhidas. -/
@[inline] def over {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : Picked τ := ⟨v.base.select es, v.sel⟩

theorem toRows_over {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : (v.over es).toRows = v.toRows.map es.evalRow := by
  show v.sel.rows.map (fun i => (es.evalColsT v.base 16).row i) = _
  rw [toRows, List.map_map]
  congr 1; funext i; exact es.row_evalColsT v.base 16 i

/-- `select` em que as linhas são copiadas antes das contas, só nas colunas que `es` usa. -/
def narrow {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : DataFrame τ :=
  let s := Sub.of es.uses.contains σ
  match es.lower s.2.find with
  | some es' => (v.over (s.2.exprs id)).force.select es'
  | none => v.force.select es

theorem toRows_narrow {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : (v.narrow es).toRows = v.toRows.map es.evalRow := by
  unfold narrow
  simp only
  split
  · rename_i es' h
    rw [DataFrame.toRows_select, toRows_force, toRows_over, List.map_map]
    apply List.map_congr_left; intro r _
    rw [Function.comp, Sub.evalRow_cols]
    exact Exprs.evalRow_lower _ _ r (fun e e' he => Sub.eval_find _ e e' he r) es es' h
  · rw [DataFrame.toRows_select, toRows_force]

/-- `select`, para mais uma operação sobre as linhas escolhidas. Com menos da metade das linhas, as contas são feitas depois da cópia. -/
def select {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : Picked τ :=
  if !es.plain && v.sel.under 2 then of (v.narrow es) else v.over es

/-- **Especificação de `Picked.select`.** -/
theorem toRows_select {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : (v.select es).toRows = v.toRows.map es.evalRow := by
  unfold select; split
  · rw [toRows_of, toRows_narrow]
  · exact toRows_over v es

/-- `select` como último passo: o resultado é uma tabela. As contas são feitas sobre a origem quando assim se copiam menos colunas e
as linhas descartadas são poucas. -/
def selectDF {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : DataFrame τ :=
  match v.sel with
  | .all => v.base.select es
  | .mask _ => if τ.length < es.uses.eraseDups.length && !v.sel.under 2 then (v.over es).force else v.narrow es

/-- **Especificação de `Picked.selectDF`.** -/
theorem toRows_selectDF {τ : Schema} (v : Picked σ) (es : Exprs σ τ) : (v.selectDF es).toRows = v.toRows.map es.evalRow := by
  unfold selectDF
  split
  · rename_i h
    rw [DataFrame.toRows_select, toRows, h, DataFrame.toRows_eq_map]; rfl
  · split
    · rw [toRows_force, toRows_over]
    · exact toRows_narrow v es

/-- `with_columns` sobre a origem. -/
def withColumns {τ ρ : Schema} (v : Picked σ) (es : Exprs σ τ) (U : Upsert σ τ ρ) : Picked ρ :=
  let w := v.settle
  ⟨w.base.withColumns es, w.sel⟩

/-- **Especificação de `Picked.withColumns`.** -/
theorem toRows_withColumns {τ ρ : Schema} (v : Picked σ) (es : Exprs σ τ) (U : Upsert σ τ ρ) :
    (v.withColumns es U).toRows = v.toRows.map (fun r => U.row r (es.evalRow r)) := by
  rw [← toRows_settle v]
  unfold withColumns
  generalize v.settle = w
  show w.sel.rows.map (fun i => (U.cols w.base.cols (es.evalColsT w.base 16)).row i) = _
  rw [toRows, List.map_map]
  congr 1; funext i
  rw [U.row_cols, Exprs.row_evalColsT]; rfl

end Picked
end Tabulean
