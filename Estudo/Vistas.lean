import Tabulean.Api

/-! # Vistas e pedaços, sem mudar a `Column`: definições e teoremas

* `Vista t n`: `n` linhas seguidas de uma coluna maior, por um começo. Ler pela vista = ler da cópia (`Vista.get_copia`).
* `Partes σ`: uma tabela em pedaços, cada um uma tabela de origem com os bits do filtro (`Picked`). `concat` só faz a lista;
  `filter` e `select` passam por cada pedaço; `junta` copia tudo uma vez, no fim. Cada passo tem as linhas da definição.
* `Pares σ τ`: o resultado de um `join` como posições dos dois lados. `select` copia só as colunas pedidas (`toRows_escolhe`). -/

namespace Tabulean.Estudo
open Tabulean

/-! ## Vista -/

structure Vista (t : DType) (n : Nat) where
  {N : Nat}
  col : Column t N
  lo : Nat
  h : lo + n ≤ N
  small : N * 8 < USize.size

namespace Vista
variable {t : DType} {n : Nat}

@[inline] def get (v : Vista t n) (i : Fin n) : Option t.Val := v.col.get ⟨v.lo + i.val, by have := v.h; omega⟩

/-- A cópia, para o fim da consulta. -/
def copia (v : Vista t n) : Column t n := v.col.gatherT (fun j => ⟨v.lo + j.val, by have := v.h; omega⟩) (by have := v.h; have := v.small; omega) 1

/-- **Ler pela vista = ler da cópia.** -/
theorem get_copia (v : Vista t n) (i : Fin n) : v.copia.get i = v.get i := Column.get_gatherT ..

/-- Uma vista de uma vista é outra vista da mesma coluna. -/
def corta (v : Vista t n) (o m : Nat) (h : o + m ≤ n) : Vista t m := ⟨v.col, v.lo + o, by have := v.h; omega, v.small⟩

theorem get_corta (v : Vista t n) (o m : Nat) (h : o + m ≤ n) (i : Fin m) : (v.corta o m h).get i = v.get ⟨o + i.val, by omega⟩ := by
  unfold get corta; congr 2; simp only; omega

end Vista

/-! ## Tabela em pedaços -/

abbrev Partes (σ : Schema) := List (Picked σ)

namespace Partes
variable {σ : Schema}

def toRows (p : Partes σ) : List (Row σ) := p.flatMap Picked.toRows

/-- `concat` sem copiar. -/
def concat (dfs : List (DataFrame σ)) : Partes σ := dfs.map Picked.of
def filter (p : Partes σ) (e : Expr σ .bool) : Partes σ := p.map (·.filter e)
def select {τ : Schema} (p : Partes σ) (es : Exprs σ τ) : Partes τ := p.map (·.select es)

/-- A tabela inteira, copiada uma vez. -/
def junta (p : Partes σ) : DataFrame σ := DataFrame.concat (p.map Picked.force)

theorem toRows_concat (dfs : List (DataFrame σ)) : (concat dfs).toRows = dfs.flatMap DataFrame.toRows := by
  simp [toRows, concat, List.flatMap_map]

theorem toRows_filter (p : Partes σ) (e : Expr σ .bool) : (p.filter e).toRows = p.toRows.filter e.holds := by
  simp only [toRows, filter, List.flatMap_map, Picked.toRows_filter]
  induction p with
  | nil => rfl
  | cons a p ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem toRows_select {τ : Schema} (p : Partes σ) (es : Exprs σ τ) : (p.select es).toRows = p.toRows.map es.evalRow := by
  simp only [toRows, select, List.flatMap_map, Picked.toRows_select, List.map_flatMap]

/-- **`junta` tem as linhas dos pedaços**, se o total cabe. -/
theorem toRows_junta (p : Partes σ) (h : (p.map (·.force.nrows)).sum ≤ DataFrame.maxRows) : p.junta.toRows = p.toRows := by
  rw [junta, DataFrame.toRows_concat _ (by simpa [List.map_map, Function.comp_def] using h)]
  simp [toRows, List.flatMap_map]

/-- **Executar em pedaços = juntar antes e executar.** -/
theorem concat_filter_select {τ : Schema} (dfs : List (DataFrame σ)) (e : Expr σ .bool) (es : Exprs σ τ) :
    (((concat dfs).filter e).select es).toRows = ((dfs.flatMap DataFrame.toRows).filter e.holds).map es.evalRow := by
  rw [toRows_select, toRows_filter, toRows_concat]

end Partes

/-! ## `join` por posições -/

/-- Os pares de um `inner join`: a linha `j` do resultado é a `l j` da esquerda com a `r j` da direita. -/
structure Pares (σ τ : Schema) where
  esq : DataFrame σ
  dir : DataFrame τ
  m : Nat
  small : m * 8 < USize.size
  l : Buf UInt32 m
  r : Buf UInt32 m
  hl : 0 < esq.nrows
  hr : 0 < dir.nrows

namespace Pares
variable {σ τ : Schema}

def toRows (p : Pares σ τ) : List (Row σ × Row τ) :=
  List.ofFn fun j : Fin p.m => (p.esq.row (selAt p.hl p.l j), p.dir.row (selAt p.hr p.r j))

/-- Copia só as colunas pedidas de cada lado. -/
def escolhe (p : Pares σ τ) {κ κ' ρ : Schema} (ks : List String) (ks' : List String) [P : Project σ ks κ] [P' : Project τ ks' κ'] [A : SAppend κ κ' ρ] : DataFrame ρ :=
  { nrows := p.m, small := p.small
    cols := A.cols ((p.esq.selectCols ks).cols.takeFn (selAt p.hl p.l) p.small 16) ((p.dir.selectCols ks').cols.takeFn (selAt p.hr p.r) p.small 16) }

/-- **As linhas são as do `join` completo, só com as colunas pedidas.** -/
theorem toRows_escolhe (p : Pares σ τ) {κ κ' ρ : Schema} (ks ks' : List String) [P : Project σ ks κ] [P' : Project τ ks' κ'] [A : SAppend κ κ' ρ] :
    (p.escolhe ks ks').toRows = List.ofFn fun j : Fin p.m =>
      A.row ((p.esq.selectCols ks).row (selAt p.hl p.l j)) ((p.dir.selectCols ks').row (selAt p.hr p.r j)) := by
  show List.ofFn (fun j => (A.cols _ _).row j) = _
  refine congrArg List.ofFn (funext fun j => (A.row_cols _ _ _).trans ?_)
  exact congr (congrArg A.row (Cols.row_takeFn (p.esq.selectCols ks).cols (selAt p.hl p.l) p.small 16 j))
    (Cols.row_takeFn (p.dir.selectCols ks').cols (selAt p.hr p.r) p.small 16 j)

end Pares

/-! ## Um buffer em pedaços iguais -/

/-- `n` palavras em pedaços de 65.536, na ordem. -/
structure Pedacos (n : Nat) where
  ps : Array ((m : Nat) × Buf UInt64 m)
  f : Fin n → UInt64
  cobre : ∀ i : Fin n, ∃ (h : i.val / blockSize < ps.size) (h2 : i.val % blockSize < ps[i.val / blockSize].1),
    ps[i.val / blockSize].2.get ⟨i.val % blockSize, h2⟩ = f i

/-- Leitura solta: dois índices. -/
@[inline] def Pedacos.get {n : Nat} (p : Pedacos n) (i : Fin n) : UInt64 :=
  if h : i.val / blockSize < p.ps.size then
    let q := p.ps[i.val / blockSize]
    if h2 : i.val % blockSize < q.1 then q.2.get ⟨i.val % blockSize, h2⟩ else 0
  else 0

/-- **Ler pelos pedaços = ler o valor calculado.** -/
theorem Pedacos.get_eq {n : Nat} (p : Pedacos n) (i : Fin n) : p.get i = p.f i := by
  obtain ⟨h, h2, e⟩ := p.cobre i
  unfold get
  rw [dite_eq_left h]; simp only; rw [dite_eq_left h2]; exact e

end Tabulean.Estudo
