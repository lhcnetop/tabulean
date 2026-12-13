import Tabulean.Api.Agg

/-! # Joins (referência)

`df.join other "id" (how := .left)`: o schema de saída é `σ ++ (τ sem "id")`, calculado por
instâncias (`DropCol`, `Suffixed`, `SAppend`). Uma coluna da direita cujo nome já existe à esquerda
ganha o sufixo `_right`, como no polars; se ainda assim sobrar nome repetido, o `join` não compila
(o polars dá `DuplicateError`). Chaves nulas não casam (polars: `nulls_equal=False`).
Ordem: linhas da esquerda na ordem original; para cada uma, os pares da direita na ordem
original (como `maintain_order="left_right"`).

Limitação desta versão: uma coluna-chave.

**Ponto de ligação**: um hash join rápido deve provar `toRows_join` (contrato em listas). -/

namespace Tabulean

inductive JoinHow where
  | inner | left
  deriving DecidableEq, Repr

section
variable {σ τ τ' ρ : Schema} {t : DType}

/-- Linhas da direita cuja chave é igual à da linha `l` (chave nula não casa). -/
def joinMatches (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (l : Row σ) (rs : List (Row τ)) :
    List (Row τ) :=
  match kl l with
  | none => []
  | some k => rs.filter (fun r => kr r == some k)

/-- Semântica do join em listas. -/
def joinRows (how : JoinHow) (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ)) : List (Row ρ) :=
  ls.flatMap fun l =>
    let ms := joinMatches kl kr l rs
    match how with
    | .inner => ms.map (fun r => app l (drop r))
    | .left => if ms.isEmpty then [app l (Row.nulls τ')] else ms.map (fun r => app l (drop r))

/-- **Left join com chave única à direita preserva o número de linhas.** -/
theorem length_joinRows_left (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ))
    (huniq : ∀ l ∈ ls, (joinMatches kl kr l rs).length ≤ 1) :
    (joinRows .left kl kr drop app ls rs).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [joinRows, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih (fun l' h => huniq l' (List.mem_cons_of_mem _ h))]
    have hl := huniq l List.mem_cons_self
    split
    · simp; omega
    · rename_i hne
      simp only [List.length_map]
      have : (joinMatches kl kr l rs).length ≠ 0 := by
        intro h0; apply hne; simp [List.length_eq_zero_iff.mp h0]
      omega

/-- Inner join com chave única à direita não aumenta o número de linhas. -/
theorem length_joinRows_inner_le (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ))
    (huniq : ∀ l ∈ ls, (joinMatches kl kr l rs).length ≤ 1) :
    (joinRows .inner kl kr drop app ls rs).length ≤ ls.length := by
  induction ls with
  | nil => simp [joinRows]
  | cons l ls ih =>
    simp only [joinRows, List.flatMap_cons, List.length_append, List.length_cons, List.length_map] at ih ⊢
    have := ih (fun l' h => huniq l' (List.mem_cons_of_mem _ h))
    have := huniq l List.mem_cons_self
    omega

/-- Cada linha do inner join vem de um par com chaves iguais (e não nulas). -/
theorem mem_joinRows_inner (kl : Row σ → Option t.Val) (kr : Row τ → Option t.Val) (drop : Row τ → Row τ')
    (app : Row σ → Row τ' → Row ρ) (ls : List (Row σ)) (rs : List (Row τ)) (x : Row ρ)
    (hx : x ∈ joinRows .inner kl kr drop app ls rs) :
    ∃ l ∈ ls, ∃ r ∈ rs, ∃ k, kl l = some k ∧ (kr r == some k) = true ∧ x = app l (drop r) := by
  simp only [joinRows, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨l, hl, r, hr, rfl⟩ := hx
  unfold joinMatches at hr
  split at hr
  · simp at hr
  · rename_i k hk
    rw [List.mem_filter] at hr
    exact ⟨l, hl, r, hr.1, k, hk, hr.2, rfl⟩

end

namespace DataFrame
variable {σ τ : Schema}

/-- Fecha `Schema.Distinct ρ` para schemas literais. -/
macro "distinct_names" : tactic => `(tactic| first
  | assumption
  | (unfold Schema.Distinct; decide +kernel)
  | fail "join: o resultado teria nomes de coluna repetidos, mesmo com o sufixo `_right`.\nUse `rename` antes do `join`.")

/-- Linhas do join (semântica). -/
def joinList {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow := .inner) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] : List (Row ρ) :=
  joinRows how (·.getIdx hl.idx) (·.getIdx hr.idx) (fun r => S.row (D.row r)) A.row df.toRows other.toRows

/-- `join` (inner/left) por uma coluna-chave de mesmo nome e tipo nos dois lados. -/
def join {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow := .inner) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ']
    [A : SAppend σ τ' ρ] (_distinct : ρ.Distinct := by distinct_names) : DataFrame ρ :=
  ofRows ρ (df.joinList other on how)

/-- **Especificação de `join`** (vale sempre que o resultado cabe: < 2^61 linhas em 64 bits). -/
theorem toRows_join {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    (how : JoinHow) [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (hsize : (df.joinList other on how).length ≤ maxRows) :
    (df.join other on how hd).toRows = (df.joinList other on how).map Row.canon :=
  toRows_ofRows _ _ hsize

/-- A chave é única em `other`. -/
def KeyUnique {t : DType} (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] : Prop :=
  ∀ k : t.Val, (other.toRows.filter (fun r => r.getIdx hr.idx == some k)).length ≤ 1

/-- `KeyUnique` em termos da lista de chaves não nulas. -/
theorem keyUnique_iff_count {t : DType} (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] :
    other.KeyUnique on ↔ ∀ k : t.Val, (other.toRows.filterMap (·.getIdx hr.idx)).count k ≤ 1 := by
  unfold KeyUnique
  simp only [List.count_filterMap, List.countP_eq_length_filter]

/-- Com `BEq` legítimo (inteiros, bool; não `Float`), `KeyUnique` é decidível: basta olhar as
chaves que ocorrem. É o *checker* do nível 2 para joins. -/
instance {t : DType} [LawfulBEq t.Val] (other : DataFrame τ) (on : String) [hr : HasIdx τ on t] :
    Decidable (other.KeyUnique on) :=
  let L := other.toRows.filterMap (·.getIdx hr.idx)
  decidable_of_iff (∀ k ∈ L, L.count k ≤ 1) (by
    rw [keyUnique_iff_count]
    constructor
    · intro h k
      by_cases hk : k ∈ L
      · exact h k hk
      · rw [List.count_eq_zero_of_not_mem hk]; omega
    · intro h k _; exact h k)

/-- **Left join com chave única à direita preserva o número de linhas** (no frame). -/
theorem nrows_join_left {τ₁ τ' ρ : Schema} {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] [D : DropCol τ on τ₁] [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ]
    {hd : ρ.Distinct} (huniq : other.KeyUnique on) :
    (df.join other on .left hd).nrows = df.nrows := by
  have hlen : (df.joinList other on .left).length = df.nrows := by
    rw [joinList, length_joinRows_left, length_toRows]
    intro l _
    unfold joinMatches
    split
    · simp
    · rename_i k _; exact huniq k
  rw [← length_toRows, toRows_join _ _ _ _ (by rw [hlen]; exact maxRows_of_small df.small),
    List.length_map, hlen]

/-- `semi` join: linhas da esquerda que têm par à direita. -/
def semiJoin {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] : DataFrame σ :=
  let rs := other.toRows
  df.filter fun l => !(joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l rs).isEmpty

/-- `anti` join: linhas da esquerda sem par à direita. -/
def antiJoin {t : DType} (df : DataFrame σ) (other : DataFrame τ) (on : String)
    [hl : HasIdx σ on t] [hr : HasIdx τ on t] : DataFrame σ :=
  let rs := other.toRows
  df.filter fun l => (joinMatches (·.getIdx hl.idx) (·.getIdx hr.idx) l rs).isEmpty

end DataFrame
end Tabulean
