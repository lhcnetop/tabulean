import Tabulean.Api.Core

/-! # Esquemas calculados no tipo

As operações que mudam o schema (`with_columns`, `rename`, `drop`, `select` por nomes, `agg`,
`join`) calculam o schema de saída por **resolução de instâncias**, não por funções recursivas:
a resolução de instâncias não reduz funções sobre `String` (comparar nomes), mas unifica
literais de string diretamente (`"a" =?= "a"` sim, `"a" =?= "b"` não). Assim o schema de saída
é sempre uma lista *literal*, e `col "x"` continua funcionando depois da operação.

Cada classe carrega a operação física (sobre `Cols`), a operação sobre linhas (`Row`) e o lema
que as liga. -/

namespace Tabulean

/-! ## `Upsert1 σ nm t ρ`: substitui a coluna `nm` (se existir) ou acrescenta ao fim -/

class Upsert1 (σ : Schema) (nm : String) (t : DType) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Column t n → Cols ρ n
  row : Row σ → Option t.Val → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (c : Column t n) (i : Fin n), (cols cs c).row i = row (cs.row i) (c.get i)
  /-- Colunas de `ρ` que vêm intactas de `σ`. -/
  back : {u : DType} → Idx ρ u → Option (Idx σ u)
  back_spec : ∀ {u : DType} (ix : Idx ρ u) (jx : Idx σ u), back ix = some jx →
    ∀ (r : Row σ) (v : Option t.Val), (row r v).getIdx ix = r.getIdx jx
  /-- De onde vem cada coluna de `ρ`: de `σ`, ou é a nova. -/
  src : {u : DType} → Idx ρ u → Idx σ u ⊕ Idx [(nm, t)] u
  src_spec : ∀ {u : DType} (ix : Idx ρ u) (r : Row σ) (v : Option t.Val), (row r v).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => Row.getIdx (σ := [(nm, t)]) (v, ()) kx

instance (priority := high) Upsert1.replace {nm : String} {t u : DType} {σ : Schema} :
    Upsert1 ((nm, u) :: σ) nm t ((nm, t) :: σ) where
  cols := fun | .cons _ _ rest, c => .cons nm c rest
  row r v := (v, r.2)
  row_cols cs c i := by cases cs; rfl
  back := fun | .here => none | .there ix => some (.there ix)
  back_spec ix jx h r v := by
    cases ix with
    | here => cases h
    | there ix => cases h; rfl
  src := fun | .here => .inr .here | .there ix => .inl (.there ix)
  src_spec ix r v := by cases ix <;> rfl

instance Upsert1.skip {nm k : String} {t u : DType} {σ ρ : Schema} [U : Upsert1 σ nm t ρ] :
    Upsert1 ((k, u) :: σ) nm t ((k, u) :: ρ) where
  cols := fun | .cons _ c0 rest, c => .cons k c0 (U.cols rest c)
  row r v := (r.1, U.row r.2 v)
  row_cols cs c i := by cases cs with | cons _ c0 rest => exact congrArg (Prod.mk _) (U.row_cols rest c i)
  back := fun | .here => some .here | .there ix => (U.back ix).map .there
  back_spec ix jx h r v := by
    cases ix with
    | here => cases h; rfl
    | there ix =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨jx', hj, rfl⟩ := h
      exact U.back_spec ix jx' hj r.2 v
  src := fun | .here => .inl .here | .there ix => (U.src ix).map .there id
  src_spec ix r v := by
    cases ix with
    | here => rfl
    | there ix =>
      refine (U.src_spec ix r.2 v).trans ?_
      cases h : U.src ix <;> simp only [h, Sum.map] <;> rfl

instance Upsert1.nil {nm : String} {t : DType} : Upsert1 [] nm t [(nm, t)] where
  cols := fun | .nil, c => .cons nm c .nil
  row _ v := (v, ())
  row_cols cs c i := by cases cs; rfl
  back := fun _ => none
  back_spec _ _ h := by cases h
  src := .inr
  src_spec _ _ _ := rfl

/-! ### Passos maiores

A busca de instâncias do Lean desiste de uma solução com 128 instâncias ou mais (`synthInstance.maxSize`). Com uma
instância por coluna pulada, 8 colunas novas numa tabela de 19 já passavam disso. `upsert1_passos 16` declara, só compondo
`replace` e `skip`:

* `Upsert1.replace2` … `replace16`: a coluna está na posição 2 … 16;
* `Upsert1.skip2`, `skip4`, `skip8` e `skip16`: pulam várias colunas de uma vez.

A ordem em que são tentadas dá o mesmo resultado de antes: primeiro a posição mais próxima do começo, e só se pula quando o
nome não está em nenhuma das 16 primeiras. -/

namespace Upsert1.Passos
open Lean

def nomes (p : String) (j : Nat) : Array Ident := (Array.range j).map fun i => mkIdent (.mkSimple s!"{p}{i}")

/-- `(k0, u0) :: … :: (kj, uj) :: s` -/
def lista (j : Nat) (s : Term) : MacroM Term :=
  ((nomes "k" j).zip (nomes "u" j)).foldrM (fun (k, u) s => `(($k, $u) :: $s)) s

/-- `Upsert1.skip`, `j` vezes, em volta de `U`. -/
def pula (j : Nat) (U : Term) : MacroM Term := (List.range j).foldlM (fun U _ => `(Upsert1.skip (U := $U))) U

def nome (p : String) (j : Nat) : Ident := mkIdent (`Upsert1 ++ .mkSimple s!"{p}{j}")

end Upsert1.Passos

open Lean Upsert1.Passos in
/-- Declara as instâncias de vários passos de `Upsert1`, até `m` colunas. -/
local macro "upsert1_passos " m:num : command => do
  let mut cs : Array Command := #[]
  let U := mkIdent `U
  for j in List.range m.getNat do
    if j > 0 then
      cs := cs.push (← `(instance (priority := $(quote (10000 - j))) $(nome "replace" (j + 1)):ident
        {nm $(nomes "k" j)* : String} {t u $(nomes "u" j)* : DType} {σ : Schema} :
        Upsert1 $(← lista j (← `((nm, u) :: σ))) nm t $(← lista j (← `((nm, t) :: σ))) := $(← pula j (← `(Upsert1.replace)))))
  for j in [2, 4, 8, 16] do
    cs := cs.push (← `(instance (priority := $(quote (1000 + j))) $(nome "skip" j):ident
      {nm $(nomes "k" j)* : String} {t $(nomes "u" j)* : DType} {σ ρ : Schema} [$U:ident : Upsert1 σ nm t ρ] :
      Upsert1 $(← lista j (← `(σ))) nm t $(← lista j (← `(ρ))) := $(← pula j U)))
  return ⟨mkNullNode cs⟩

upsert1_passos 16

/-! ## `Upsert σ τ ρ`: `with_columns` (todas as colunas de `τ`, em ordem) -/

class Upsert (σ τ : Schema) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols τ n → Cols ρ n
  row : Row σ → Row τ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (i : Fin n), (cols cs ds).row i = row (cs.row i) (ds.row i)
  back : {u : DType} → Idx ρ u → Option (Idx σ u)
  back_spec : ∀ {u : DType} (ix : Idx ρ u) (jx : Idx σ u), back ix = some jx →
    ∀ (r : Row σ) (s : Row τ), (row r s).getIdx ix = r.getIdx jx
  /-- De onde vem cada coluna de `ρ`: de `σ` ou de `τ`. -/
  src : {u : DType} → Idx ρ u → Idx σ u ⊕ Idx τ u
  src_spec : ∀ {u : DType} (ix : Idx ρ u) (r : Row σ) (s : Row τ), (row r s).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => s.getIdx kx

instance Upsert.nil {σ : Schema} : Upsert σ [] σ where
  cols cs _ := cs
  row r _ := r
  row_cols _ _ _ := rfl
  back ix := some ix
  back_spec _ _ h _ _ := by cases h; rfl
  src := .inl
  src_spec _ _ _ := rfl

instance Upsert.cons {σ σ₁ τ ρ : Schema} {nm : String} {t : DType} [U₁ : Upsert1 σ nm t σ₁] [U : Upsert σ₁ τ ρ] :
    Upsert σ ((nm, t) :: τ) ρ where
  cols cs ds := match ds with | .cons _ c ds => U.cols (U₁.cols cs c) ds
  row r s := U.row (U₁.row r s.1) s.2
  row_cols cs ds i := by
    cases ds with
    | cons _ c ds => simp only [U.row_cols, U₁.row_cols]; rfl
  back ix := (U.back ix).bind U₁.back
  back_spec ix jx h r s := by
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨kx, hk, hj⟩ := h
    rw [U.back_spec ix kx hk, U₁.back_spec kx jx hj]
  src ix := match U.src ix with
    | .inr kx => .inr (.there kx)
    | .inl kx => match U₁.src kx with
      | .inl jx => .inl jx
      | .inr .here => .inr .here
  src_spec ix r s := by
    refine (U.src_spec ix (U₁.row r s.1) s.2).trans ?_
    cases U.src ix with
    | inr kx => rfl
    | inl kx =>
      refine (U₁.src_spec kx r s.1).trans ?_
      dsimp only
      cases U₁.src kx with
      | inl jx => rfl
      | inr kx => cases kx with | here => rfl | there k => cases k

/-! ## `Rename σ old new ρ` -/

class Rename (σ : Schema) (old new : String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance (priority := high) Rename.head {old new : String} {t : DType} {σ : Schema} :
    Rename ((old, t) :: σ) old new ((new, t) :: σ) where
  cols := fun | .cons _ c rest => .cons new c rest
  row r := r
  row_cols cs i := by cases cs; rfl

instance Rename.tail {old new k : String} {u : DType} {σ ρ : Schema} [R : Rename σ old new ρ] :
    Rename ((k, u) :: σ) old new ((k, u) :: ρ) where
  cols := fun | .cons _ c rest => .cons k c (R.cols rest)
  row r := (r.1, R.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (R.row_cols rest i)

/-! ## `DropCol σ nm ρ` -/

class DropCol (σ : Schema) (nm : String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance (priority := high) DropCol.head {nm : String} {t : DType} {σ : Schema} :
    DropCol ((nm, t) :: σ) nm σ where
  cols := fun | .cons _ _ rest => rest
  row r := r.2
  row_cols cs i := by cases cs; rfl

instance DropCol.tail {nm k : String} {u : DType} {σ ρ : Schema} [D : DropCol σ nm ρ] :
    DropCol ((k, u) :: σ) nm ((k, u) :: ρ) where
  cols := fun | .cons _ c rest => .cons k c (D.cols rest)
  row r := (r.1, D.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (D.row_cols rest i)

/-- Várias colunas: `DropCols σ ["a", "b"] ρ`. -/
class DropCols (σ : Schema) (nms : List String) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols ρ n
  row : Row σ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropCols.nil {σ : Schema} : DropCols σ [] σ := ⟨id, id, fun _ _ => rfl⟩

instance DropCols.cons {σ σ₁ ρ : Schema} {nm : String} {nms : List String} [D : DropCol σ nm σ₁]
    [Ds : DropCols σ₁ nms ρ] : DropCols σ (nm :: nms) ρ where
  cols cs := Ds.cols (D.cols cs)
  row r := Ds.row (D.row r)
  row_cols cs i := by simp only [Ds.row_cols, D.row_cols]

/-! ## `Project σ ks κ`: seleção de colunas por nome (também chaves de `group_by`/`join`) -/

class Project (σ : Schema) (ks : List String) (κ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols κ n
  row : Row σ → Row κ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance Project.nil {σ : Schema} : Project σ [] [] := ⟨fun _ => .nil, fun _ => (), fun _ _ => rfl⟩

instance Project.cons {σ κ : Schema} {k : String} {ks : List String} {t : DType} [h : HasIdx σ k t]
    [P : Project σ ks κ] : Project σ (k :: ks) ((k, t) :: κ) where
  cols cs := .cons k (cs.getIdx h.idx) (P.cols cs)
  row r := (r.getIdx h.idx, P.row r)
  row_cols cs i := by
    show ((Cols.getIdx cs h.idx).get i, (P.cols cs).row i) = ((cs.row i).getIdx h.idx, P.row (cs.row i))
    rw [Cols.row_getIdx, P.row_cols]

/-! ## `SAppend σ τ ρ`: concatenação com resultado literal -/

class SAppend (σ τ : Schema) (ρ : outParam Schema) where
  cols : {n : Nat} → Cols σ n → Cols τ n → Cols ρ n
  row : Row σ → Row τ → Row ρ
  row_cols : ∀ {n : Nat} (cs : Cols σ n) (ds : Cols τ n) (i : Fin n), (cols cs ds).row i = row (cs.row i) (ds.row i)
  /-- `row` comuta com a forma canônica. -/
  row_canon : ∀ (r : Row σ) (s : Row τ), (row r s).canon = row r.canon s.canon
  /-- Parte direita. -/
  right : Row ρ → Row τ
  right_row : ∀ (r : Row σ) (s : Row τ), right (row r s) = s
  /-- De onde vem cada coluna de `ρ`. -/
  src : {t : DType} → Idx ρ t → Idx σ t ⊕ Idx τ t
  src_spec : ∀ {t : DType} (ix : Idx ρ t) (r : Row σ) (s : Row τ), (row r s).getIdx ix =
    match src ix with | .inl jx => r.getIdx jx | .inr kx => s.getIdx kx

instance SAppend.nil {τ : Schema} : SAppend [] τ τ where
  cols _ ds := ds
  row _ s := s
  row_cols _ _ _ := rfl
  row_canon _ _ := rfl
  right r := r
  right_row _ _ := rfl
  src := .inr
  src_spec _ _ _ := rfl

/-- De onde vem cada coluna, com uma coluna a mais à esquerda. -/
def SAppend.srcCons {p : String × DType} {σ τ ρ : Schema} (f : {t : DType} → Idx ρ t → Idx σ t ⊕ Idx τ t) :
    {t : DType} → Idx (p :: ρ) t → Idx (p :: σ) t ⊕ Idx τ t
  | _, .here => .inl .here
  | _, .there ix => (f ix).map .there id

instance SAppend.cons {p : String × DType} {σ τ ρ : Schema} [A : SAppend σ τ ρ] : SAppend (p :: σ) τ (p :: ρ) where
  cols := fun | .cons nm c rest, ds => .cons nm c (A.cols rest ds)
  row r s := (r.1, A.row r.2 s)
  row_cols cs ds i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (A.row_cols rest ds i)
  row_canon r s := by obtain ⟨nm, t⟩ := p; exact congrArg (Prod.mk _) (A.row_canon r.2 s)
  right r := A.right r.2
  right_row r s := A.right_row r.2 s
  src := SAppend.srcCons A.src
  src_spec ix r s := by
    cases ix with
    | here => rfl
    | there ix =>
      refine (A.src_spec ix r.2 s).trans ?_
      rw [show srcCons A.src (.there ix) = (A.src ix).map (.there (p := p)) id from rfl]
      cases A.src ix <;> rfl

/-! ## `Suffixed σ τ τ'`: sufixo `_right` nas colunas de `τ` que já existem em `σ`

A resolução de instâncias não concatena literais, mas sabe ver `"v"` como `String.ofList ['v']`.
O nome com sufixo é montado na lista de caracteres, e `col "v_right"` o encontra.
Quem garante que o resultado não tem nomes repetidos é a hipótese `Schema.Distinct` de `join`,
não a ordem em que as instâncias são tentadas. -/

class StrEq (a : String) (b : semiOutParam String) where
  eq : a = b

instance StrEq.refl {a : String} : StrEq a a := ⟨rfl⟩

class CharsAppend (a b : List Char) (c : outParam (List Char)) where
  eq : a ++ b = c

instance CharsAppend.nil {b : List Char} : CharsAppend [] b b := ⟨rfl⟩

instance CharsAppend.cons {x : Char} {a b c : List Char} [h : CharsAppend a b c] :
    CharsAppend (x :: a) b (x :: c) := ⟨congrArg (x :: ·) h.eq⟩

/-- `nm' = nm ++ "_right"`, com `nm'` calculado em tempo de compilação. -/
class RightName (nm : String) (nm' : outParam String) where
  eq : nm' = nm ++ "_right"

instance RightName.mk' {nm : String} {l c : List Char} [h : StrEq nm (String.ofList l)]
    [a : CharsAppend l ['_', 'r', 'i', 'g', 'h', 't'] c] : RightName nm (String.ofList c) :=
  ⟨by rw [h.eq, ← a.eq, String.ofList_append]⟩

class Suffixed (σ τ : Schema) (τ' : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ' n
  row : Row τ → Row τ'
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance Suffixed.nil {σ : Schema} : Suffixed σ [] [] := ⟨id, id, fun _ _ => rfl⟩

instance (priority := high) Suffixed.clash {σ τ τ' : Schema} {nm nm' : String} {t u : DType} [HasIdx σ nm u]
    [RightName nm nm'] [S : Suffixed σ τ τ'] : Suffixed σ ((nm, t) :: τ) ((nm', t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm' c (S.cols rest)
  row r := (r.1, S.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i)

instance (priority := low) Suffixed.keep {σ τ τ' : Schema} {nm : String} {t : DType} [S : Suffixed σ τ τ'] :
    Suffixed σ ((nm, t) :: τ) ((nm, t) :: τ') where
  cols := fun | .cons _ c rest => .cons nm c (S.cols rest)
  row r := (r.1, S.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i)

/-- Mostra `String.ofList ['v', '_', …]` como `"v_…"` nos tipos e nas mensagens. -/
@[app_unexpander String.ofList] def unexpandOfList : Lean.PrettyPrinter.Unexpander
  | `($_ [$cs,*]) => do
    let some l := cs.getElems.toList.mapM fun c => (⟨c.raw⟩ : Lean.TSyntax `char).raw.isCharLit?
      | throw ()
    if l.isEmpty then throw ()
    return Lean.Syntax.mkStrLit (String.ofList l)
  | _ => throw ()

end Tabulean
