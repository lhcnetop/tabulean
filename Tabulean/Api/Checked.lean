import Tabulean.Api.Lazy

/-! # Dados checados: evidência que viaja com o dataframe

* `AllRows df q` — toda linha satisfaz `q` (p.ex. `(col "fare" >=. 0).holds`).
* `Checked σ P := {df : DataFrame σ // P df}` — um frame com a prova de `P`.
* `Checked.allRows? df q` — checa `AllRows` **em tempo de execução** (via `Decidable`) e, se
  passar, devolve o frame com a evidência. A confiança é "kernel + compilador", como em
  `native_decide`: a decisão roda compilada sobre os dados reais.
* Propagação sem rechecagem: `filterE`, `sort`, `slice`/`head'`/`tail`, `unique` preservam
  `AllRows` (lemas `AllRows.filterE` etc.), em O(1). E `filterE e` *estabelece* `e`
  (`allRows_filterE`).
-/

namespace Tabulean

/-- Toda linha satisfaz `q`. -/
def AllRows {σ : Schema} (df : DataFrame σ) (q : Row σ → Bool) : Prop := ∀ r ∈ df.toRows, q r = true

instance {σ : Schema} (df : DataFrame σ) (q : Row σ → Bool) : Decidable (AllRows df q) :=
  decidable_of_iff (df.toRows.all q = true) (by simp [AllRows])

/-- Um dataframe com a evidência de uma propriedade. -/
abbrev Checked (σ : Schema) (P : DataFrame σ → Prop) := {df : DataFrame σ // P df}

namespace Checked
variable {σ : Schema}

/-- Checa `AllRows df q` em runtime; sucesso carrega a prova. -/
def allRows? (df : DataFrame σ) (q : Row σ → Bool) : Option (Checked σ (AllRows · q)) :=
  if h : AllRows df q then some ⟨df, h⟩ else none

/-- Checa uma expressão booleana em todas as linhas (nulo conta como falso). -/
def expr? (df : DataFrame σ) (e : Expr σ .bool) : Option (Checked σ (AllRows · e.holds)) :=
  allRows? df e.holds

/-- Checa em runtime que `on` é chave única (para `nrows_join_left`). -/
def keyUnique? {t : DType} [LawfulBEq t.Val] (df : DataFrame σ) (on : String) [HasIdx σ on t] :
    Option (Checked σ (DataFrame.KeyUnique · on)) :=
  if h : df.KeyUnique on then some ⟨df, h⟩ else none

end Checked

namespace AllRows
variable {σ : Schema} {df : DataFrame σ} {q : Row σ → Bool}

theorem of_subset {df' : DataFrame σ} (h : AllRows df q) (hs : ∀ r ∈ df'.toRows, r ∈ df.toRows) :
    AllRows df' q := fun r hr => h r (hs r hr)

/-- **O filtro preserva** qualquer propriedade de todas as linhas. -/
theorem filterE (h : AllRows df q) (e : Expr σ .bool) : AllRows (df.filterE e) q :=
  h.of_subset fun r hr => by rw [DataFrame.toRows_filterE] at hr; exact (List.mem_filter.mp hr).1

theorem sort (h : AllRows df q) (ks : List (DataFrame.SortKey σ)) : AllRows (df.sort ks) q :=
  h.of_subset fun r hr => by
    rw [DataFrame.toRows_sort] at hr; exact (List.mergeSort_perm _ _).subset hr

theorem slice (h : AllRows df q) (o n : Nat) : AllRows (df.slice o n) q :=
  h.of_subset fun r hr => by
    rw [DataFrame.toRows_slice] at hr; exact List.mem_of_mem_drop (List.mem_of_mem_take hr)

theorem head' (h : AllRows df q) (k : Nat) : AllRows (df.head' k) q := h.slice 0 k
theorem tail (h : AllRows df q) (k : Nat) : AllRows (df.tail k) q := h.slice _ k

/-- Conjunção. -/
theorem and {q' : Row σ → Bool} (h : AllRows df q) (h' : AllRows df q') : AllRows df (fun r => q r && q' r) :=
  fun r hr => by simp [h r hr, h' r hr]

/-- Enfraquecimento. -/
theorem mono {q' : Row σ → Bool} (h : AllRows df q) (hq : ∀ r, q r = true → q' r = true) : AllRows df q' :=
  fun r hr => hq r (h r hr)

end AllRows

/-- **O filtro estabelece o predicado**: depois de `filterE e`, toda linha satisfaz `e`. -/
theorem allRows_filterE {σ : Schema} (df : DataFrame σ) (e : Expr σ .bool) : AllRows (df.filterE e) e.holds :=
  fun r hr => by rw [DataFrame.toRows_filterE] at hr; exact (List.mem_filter.mp hr).2

namespace Checked
variable {σ : Schema} {q : Row σ → Bool}

/-! Versões que carregam a evidência (sem rechecagem). -/

def filterE (c : Checked σ (AllRows · q)) (e : Expr σ .bool) : Checked σ (AllRows · q) :=
  ⟨c.1.filterE e, c.2.filterE e⟩

def sort (c : Checked σ (AllRows · q)) (ks : List (DataFrame.SortKey σ)) : Checked σ (AllRows · q) :=
  ⟨c.1.sort ks, c.2.sort ks⟩

def head' (c : Checked σ (AllRows · q)) (k : Nat) : Checked σ (AllRows · q) :=
  ⟨c.1.head' k, c.2.head' k⟩

end Checked
end Tabulean
