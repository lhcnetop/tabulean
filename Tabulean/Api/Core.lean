import Tabulean.Ops

/-! # Núcleo da API: índices de coluna tipados, linhas canônicas e construção a partir de linhas

* `Idx σ t` — posição de uma coluna de tipo `t` no schema `σ` (de Bruijn tipado). As expressões
  (`Tabulean.Api.Expr`) guardam um `Idx`, não um nome: isso torna as reescritas do otimizador
  (que movem expressões entre schemas) provadas por indução simples, sem precisar de unicidade
  de nomes.
* `HasIdx σ nm t` — resolvido em tempo de compilação a partir do *nome*; nome inexistente é erro.
* `Row.canon` — a forma de uma linha após ida e volta pelo armazenamento Arrow (`DType.canon`
  em cada campo). É a identidade em runtime; só não é *provadamente* a identidade em `float64`.
* `DataFrame.ofRowFn`/`ofRows` — materializa linhas em colunas. É o executor de referência de
  várias operações (groupBy, join, unique): calcula-se a semântica em listas e materializa-se.
  **Ponto de ligação**: os kernels rápidos (frente "memória", `Tabulean/Compute/*`) substituem
  essas versões; o contrato é o teorema `toRows_*` de cada operação.

Este arquivo não faz `match` exaustivo sobre `DType`, para não quebrar quando a frente "disco"
acrescentar construtores (utf8, float32, timestamp, …). -/

namespace Tabulean

/-- Fecha `Schema.Distinct σ` para schemas literais. -/
macro "distinct_columns" : tactic => `(tactic| first
  | assumption
  | (unfold Schema.Distinct; decide +kernel)
  | fail "há nomes de coluna repetidos (ou o schema não é literal).\nUse `rename`, ou passe a prova de `Schema.Distinct`.")

/-- Posição tipada de uma coluna num schema. -/
inductive Idx : Schema → DType → Type where
  | here {nm : String} {t : DType} {σ : Schema} : Idx ((nm, t) :: σ) t
  | there {p : String × DType} {σ : Schema} {t : DType} : Idx σ t → Idx (p :: σ) t

namespace Idx

/-- Nome da coluna apontada. -/
def name : {σ : Schema} → {t : DType} → Idx σ t → String
  | (nm, _) :: _, _, .here => nm
  | _ :: _, _, .there i => i.name

def toNat : {σ : Schema} → {t : DType} → Idx σ t → Nat
  | _, _, .here => 0
  | _, _, .there i => i.toNat + 1

/-- Índice numa concatenação, à direita. -/
def appR : (σ : Schema) → {τ : Schema} → {t : DType} → Idx τ t → Idx (σ ++ τ) t
  | [], _, _, i => i
  | _ :: σ, _, _, i => .there (appR σ i)

/-- Índice numa concatenação, à esquerda. -/
def appL : {σ : Schema} → (τ : Schema) → {t : DType} → Idx σ t → Idx (σ ++ τ) t
  | _ :: _, _, _, .here => .here
  | _ :: _, τ, _, .there i => .there (appL τ i)

end Idx

/-- Valor de uma coluna numa linha, por posição. -/
def Row.getIdx : {σ : Schema} → {t : DType} → Row σ → Idx σ t → Option t.Val
  | _ :: _, _, r, .here => r.1
  | _ :: _, _, r, .there i => Row.getIdx r.2 i

/-- Coluna por posição. -/
def Cols.getIdx : {σ : Schema} → {n : Nat} → {t : DType} → Cols σ n → Idx σ t → Column t n
  | _ :: _, _, _, .cons _ c _, .here => c
  | _ :: _, _, _, .cons _ _ rest, .there i => Cols.getIdx rest i

@[simp] theorem Cols.row_getIdx {σ : Schema} {n : Nat} {t : DType} (cs : Cols σ n) (ix : Idx σ t)
    (i : Fin n) : (cs.row i).getIdx ix = (cs.getIdx ix).get i := by
  induction ix with
  | here => cases cs; rfl
  | there ix ih => cases cs with | cons _ _ rest => exact ih rest

theorem Row.getIdx_appR (σ : Schema) {τ : Schema} {t : DType} (r : Row (σ ++ τ)) (ix : Idx τ t) :
    r.getIdx (Idx.appR σ ix) = (Row.splitR σ r).getIdx ix := by
  induction σ with
  | nil => rfl
  | cons p σ ih => exact ih r.2

theorem Row.getIdx_appL {σ : Schema} (τ : Schema) {t : DType} (r : Row (σ ++ τ)) (ix : Idx σ t) :
    r.getIdx (Idx.appL τ ix) = (Row.splitL σ r).getIdx ix := by
  induction ix with
  | here => rfl
  | there ix ih => exact ih r.2

/-- Evidência, em tempo de compilação, de que `σ` tem a coluna `nm` de tipo `t` (inferido).
Como `HasCol`, mas devolve uma *posição* (`Idx`). -/
class HasIdx (σ : Schema) (nm : String) (t : outParam DType) where
  idx : Idx σ t

instance (priority := high) HasIdx.head {nm : String} {t : DType} {σ : Schema} :
    HasIdx ((nm, t) :: σ) nm t := ⟨.here⟩

instance HasIdx.tail {nm k : String} {t u : DType} {σ : Schema} [h : HasIdx σ nm t] :
    HasIdx ((k, u) :: σ) nm t := ⟨.there h.idx⟩

/-- Schemas `σ ++ τ` (vindos de `DataFrame.withColumn`): procura à direita primeiro. -/
instance (priority := high) HasIdx.appR {σ τ : Schema} {nm : String} {t : DType} [h : HasIdx τ nm t] :
    HasIdx (σ ++ τ) nm t := ⟨Idx.appR σ h.idx⟩

instance HasIdx.appL {σ τ : Schema} {nm : String} {t : DType} [h : HasIdx σ nm t] :
    HasIdx (σ ++ τ) nm t := ⟨Idx.appL τ h.idx⟩

/-! ## Linhas canônicas, nulas, igualdade -/

namespace Row

/-- Forma canônica (após ida e volta pelos buffers). Identidade em runtime. -/
def canon : {σ : Schema} → Row σ → Row σ
  | [], r => r
  | (_, t) :: _, r => (r.1.map t.canon, canon r.2)

/-- Primeiro campo. -/
def first {nm : String} {t : DType} {σ : Schema} (r : Row ((nm, t) :: σ)) : Option t.Val := r.1

/-- Linha toda nula (lado direito de um left join sem par). -/
def nulls : (σ : Schema) → Row σ
  | [] => ()
  | _ :: σ => (none, nulls σ)

/-- Igualdade de linhas campo a campo (`BEq` de cada tipo; nulo = nulo). -/
def beq : {σ : Schema} → Row σ → Row σ → Bool
  | [], _, _ => true
  | _ :: _, a, b => a.1 == b.1 && beq a.2 b.2

instance {σ : Schema} : BEq (Row σ) := ⟨beq⟩

/-- Concatenação de linhas (`Row (σ ++ τ)`). -/
def append : {σ τ : Schema} → Row σ → Row τ → Row (σ ++ τ)
  | [], _, _, s => s
  | _ :: _, _, r, s => (r.1, append r.2 s)

@[simp] theorem canon_append {σ τ : Schema} (r : Row σ) (s : Row τ) :
    (append r s).canon = append r.canon s.canon := by
  induction σ with
  | nil => rfl
  | cons p σ ih => exact congrArg (Prod.mk _) (ih r.2)

end Row

/-! ## Materialização: de linhas para colunas -/

namespace Cols

/-- Constrói as colunas a partir de uma função de linhas (uma passada por coluna). -/
def ofRowFn : (σ : Schema) → (n : Nat) → (Fin n → Row σ) → n * 8 < USize.size → Cols σ n
  | [], _, _, _ => .nil
  | (nm, _) :: σ, n, f, h => .cons nm (Column.ofFn n (fun i => (f i).1) h) (ofRowFn σ n (fun i => (f i).2) h)

@[simp] theorem row_ofRowFn (σ : Schema) (n : Nat) (f : Fin n → Row σ) (h) (i : Fin n) :
    (ofRowFn σ n f h).row i = (f i).canon := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨nm, t⟩ := p
    simp only [ofRowFn, row, Column.get_ofFn, ih]; rfl

end Cols

namespace DataFrame
variable {σ : Schema}

/-- Dataframe a partir de uma função de linhas. -/
def ofRowFn (σ : Schema) (n : Nat) (f : Fin n → Row σ) (h : n * 8 < USize.size) : DataFrame σ :=
  { nrows := n, cols := Cols.ofRowFn σ n f h, small := h }

theorem toRows_ofRowFn (σ : Schema) (n : Nat) (f : Fin n → Row σ) (h) :
    (ofRowFn σ n f h).toRows = (List.ofFn f).map Row.canon := by
  show List.ofFn (fun i => (Cols.ofRowFn σ n f h).row i) = _
  simp [List.map_ofFn]; rfl

/-- Limite de linhas de um dataframe (`n * 8 < USize.size`). -/
def maxRows : Nat := (USize.size - 1) / 8

theorem maxRows_spec {n : Nat} (h : n ≤ maxRows) : n * 8 < USize.size := by
  have := USize.size_pos; unfold maxRows at h; omega

/-- Dataframe a partir de uma lista de linhas. Linhas além de `maxRows` (≥ 2^29) são descartadas;
o teorema `toRows_ofRows` vale sempre que a lista cabe. -/
def ofRows (σ : Schema) (rs : List (Row σ)) : DataFrame σ :=
  let a := (rs.take maxRows).toArray
  ofRowFn σ a.size (fun i => a[i]) (maxRows_spec (by simp [a]; exact Nat.min_le_left _ _))

theorem toRows_ofRows (σ : Schema) (rs : List (Row σ)) (h : rs.length ≤ maxRows) :
    (ofRows σ rs).toRows = rs.map Row.canon := by
  simp only [ofRows, toRows_ofRowFn]
  have ht := List.take_of_length_le h
  apply List.ext_getElem <;> simp [ht]

theorem maxRows_of_small {n : Nat} (h : n * 8 < USize.size) : n ≤ maxRows := by
  unfold maxRows; omega

/-- Troca o schema por um igual por definição — normaliza p.ex. `[] ++ [a] ++ [b]` (vindo de
`withColumn`/`withArray`) para `[a, b]`, que as instâncias de schema sabem percorrer. -/
def as (τ : Schema) (df : DataFrame σ) (h : σ = τ := by rfl) : DataFrame τ := h ▸ df

theorem length_toRows (df : DataFrame σ) : df.toRows.length = df.nrows := by simp [toRows]

end DataFrame
end Tabulean
