import Tabulean.Api.JoinSemi
import Tabulean.Api.Verbs

/-! # Schemas conhecidos só na execução

Em Lean, o schema de saída de cada verbo sai da resolução de instâncias (`Api/Schema.lean`). Aqui as mesmas
instâncias são montadas por funções comuns, a partir de um schema que só se conhece ao rodar. Os verbos são
os da API, sem cópia: os teoremas `toRows_*` valem para qualquer instância, então valem para estas.

O que falta provar é que a instância montada é a pedida, isto é, que o schema de saída tem os nomes e os tipos
certos. É o que dizem os teoremas deste arquivo. -/

-- as instâncias montadas com `let` são usadas pela resolução de instâncias, que o linter não vê
set_option linter.unusedVariables false

namespace Tabulean.Dyn

/-- Erro do motor: um código estável, para o programa, e uma mensagem, para a pessoa. -/
structure Err where
  code : String
  message : String
  deriving Repr, Inhabited

abbrev Res := Except Err

def fail {α : Type} (code message : String) : Res α := .error ⟨code, message⟩

/-- Um dataframe cujo schema só se conhece na execução. -/
abbrev Frame := (σ : Schema) × DataFrame σ

/-! ## Uma coluna pelo nome -/

/-- A primeira coluna de nome `nm`. -/
def find? : (σ : Schema) → (nm : String) → Option ((t : DType) × Idx σ t)
  | [], _ => none
  | (k, t) :: σ, nm => if k = nm then some ⟨t, .here⟩ else (find? σ nm).map fun p => ⟨p.1, .there p.2⟩

/-- **A coluna achada tem o nome pedido.** -/
theorem name_find? {σ : Schema} {nm : String} {p : (t : DType) × Idx σ t} (h : find? σ nm = some p) : p.2.name = nm := by
  induction σ with
  | nil => cases h
  | cons q σ ih =>
    obtain ⟨k, t⟩ := q
    unfold find? at h
    split at h
    · cases h; assumption
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨p', hp, rfl⟩ := h
      exact ih hp

/-- **Uma coluna só não é achada se o nome não está no schema.** -/
theorem find?_eq_none {σ : Schema} {nm : String} : find? σ nm = none ↔ nm ∉ σ.map Prod.fst := by
  induction σ with
  | nil => simp [find?]
  | cons q σ ih =>
    obtain ⟨k, t⟩ := q
    unfold find?
    split
    · rename_i h; simp [h]
    · rename_i h; simp [ih, Ne.symm h]

def names (σ : Schema) : String := ", ".intercalate (σ.map fun c => c.1.quote)

def find (σ : Schema) (nm : String) : Res ((t : DType) × Idx σ t) :=
  match find? σ nm with
  | some p => .ok p
  | none => fail "column_not_found" s!"column not found: {nm.quote}; available columns: {if σ.isEmpty then "none" else names σ}"

/-! ## Seleção por nomes -/

/-- As colunas `ks`, com o nome de `as`. -/
def projectAs (σ : Schema) : (ks : List String) → (as : List String) → Res ((κ : Schema) × Project σ ks κ)
  | [], _ => .ok ⟨[], .nil⟩
  | k :: ks, as => do
    let ⟨t, ix⟩ ← find σ k
    let ⟨κ, P⟩ ← projectAs σ ks as.tail
    let a := as.head?.getD k
    .ok ⟨(a, t) :: κ, {
      cols := fun cs => .cons a (cs.getIdx ix) (P.cols cs)
      row := fun r => (r.getIdx ix, P.row r)
      row_cols := fun cs i => by
        show ((Cols.getIdx cs ix).get i, (P.cols cs).row i) = ((cs.row i).getIdx ix, P.row (cs.row i))
        rw [Cols.row_getIdx, P.row_cols] }⟩

def project (σ : Schema) (ks : List String) : Res ((κ : Schema) × Project σ ks κ) := projectAs σ ks []

/-- **A seleção tem as colunas pedidas, na ordem pedida.** -/
theorem names_project {σ : Schema} {ks : List String} {κ : Schema} {P : Project σ ks κ} (h : project σ ks = .ok ⟨κ, P⟩) :
    κ.map Prod.fst = ks := by
  unfold project at h
  induction ks generalizing κ with
  | nil => cases h; rfl
  | cons k ks ih =>
    unfold projectAs at h
    cases hf : find σ k with
    | error e => rw [hf] at h; cases h
    | ok p =>
      cases hp : projectAs σ ks [] with
      | error e => rw [hf] at h; simp only [List.tail_nil, hp] at h; cases h
      | ok q =>
        rw [hf] at h; simp only [List.tail_nil, hp] at h
        cases h
        exact congrArg (k :: ·) (ih (P := q.2) hp)

/-! ## Concatenação de schemas -/

@[reducible] def append : (σ τ : Schema) → SAppend σ τ (σ ++ τ)
  | [], _ => .nil
  | _ :: σ, τ => let A := append σ τ; SAppend.cons (A := A)

/-! ## `with_columns` -/

def upsert1 : (σ : Schema) → (nm : String) → (t : DType) → (ρ : Schema) × Upsert1 σ nm t ρ
  | [], _, _ => ⟨_, .nil⟩
  | (k, u) :: σ, nm, t =>
    if h : k = nm then ⟨(nm, t) :: σ, h ▸ Upsert1.replace⟩
    else let ⟨ρ, U⟩ := upsert1 σ nm t; ⟨(k, u) :: ρ, Upsert1.skip (U := U)⟩

/-- O schema esperado: troca o tipo da primeira coluna de nome `nm`, ou acrescenta uma ao fim. -/
def set : Schema → String → DType → Schema
  | [], nm, t => [(nm, t)]
  | (k, u) :: σ, nm, t => if k = nm then (nm, t) :: σ else (k, u) :: set σ nm t

theorem schema_upsert1 (σ : Schema) (nm : String) (t : DType) : (upsert1 σ nm t).1 = set σ nm t := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨k, u⟩ := q
    unfold upsert1 set
    split
    · rfl
    · exact congrArg ((k, u) :: ·) ih

def upsert : (σ τ : Schema) → (ρ : Schema) × Upsert σ τ ρ
  | σ, [] => ⟨σ, .nil⟩
  | σ, (nm, t) :: τ =>
    let ⟨σ₁, U₁⟩ := upsert1 σ nm t
    let ⟨ρ, U⟩ := upsert σ₁ τ
    ⟨ρ, Upsert.cons (U₁ := U₁) (U := U)⟩

/-- **O schema de `with_columns`**: cada coluna nova troca a de mesmo nome, ou vai para o fim. -/
theorem schema_upsert (σ τ : Schema) : (upsert σ τ).1 = τ.foldl (fun ρ c => set ρ c.1 c.2) σ := by
  induction τ generalizing σ with
  | nil => rfl
  | cons q τ ih =>
    show (upsert (upsert1 σ q.1 q.2).1 τ).1 = _
    rw [ih, schema_upsert1]; rfl

/-! ## `drop` e `rename` -/

def dropCol : (σ : Schema) → (nm : String) → Option ((ρ : Schema) × DropCol σ nm ρ)
  | [], _ => none
  | (k, t) :: σ, nm =>
    if h : k = nm then some ⟨σ, h ▸ DropCol.head⟩
    else (dropCol σ nm).map fun p => ⟨(k, t) :: p.1, DropCol.tail (D := p.2)⟩

/-- **`drop` tira a primeira coluna de nome `nm`**, e só ela. -/
theorem schema_dropCol {σ : Schema} {nm : String} {p : (ρ : Schema) × DropCol σ nm ρ} (h : dropCol σ nm = some p) :
    p.1 = σ.eraseP (fun c => c.1 = nm) := by
  induction σ with
  | nil => cases h
  | cons q σ ih =>
    obtain ⟨k, t⟩ := q
    unfold dropCol at h
    split at h
    · rename_i e; cases h; simp [e]
    · rename_i e
      rw [Option.map_eq_some_iff] at h
      obtain ⟨p', hp, rfl⟩ := h
      simp [e, ih hp]

def dropCols : (σ : Schema) → (nms : List String) → Res ((ρ : Schema) × DropCols σ nms ρ)
  | σ, [] => .ok ⟨σ, .nil⟩
  | σ, nm :: nms => do
    let some ⟨σ₁, D⟩ := dropCol σ nm
      | fail "column_not_found" s!"column not found: {nm.quote}; available columns: {names σ}"
    let ⟨ρ, Ds⟩ ← dropCols σ₁ nms
    .ok ⟨ρ, DropCols.cons (D := D) (Ds := Ds)⟩

/-- As mesmas colunas, com outros nomes. Os nomes trocam todos de uma vez (`{"a": "b", "b": "a"}` vale). -/
def renamed (f : String → String) : Schema → Schema := List.map fun c => (f c.1, c.2)

def renameCols (f : String → String) : {σ : Schema} → {n : Nat} → Cols σ n → Cols (renamed f σ) n
  | [], _, .nil => .nil
  | _ :: _, _, .cons nm c rest => .cons (f nm) c (renameCols f rest)

def renameRow (f : String → String) : {σ : Schema} → Row σ → Row (renamed f σ)
  | [], _ => ()
  | _ :: _, r => (r.1, renameRow f r.2)

theorem row_renameCols (f : String → String) {σ : Schema} {n : Nat} (cs : Cols σ n) (i : Fin n) :
    (renameCols f cs).row i = renameRow f (cs.row i) := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih => exact congrArg (Prod.mk _) (ih i)

/-- `rename` de várias colunas. -/
def rename {σ : Schema} (df : DataFrame σ) (f : String → String) : DataFrame (renamed f σ) :=
  { nrows := df.nrows, cols := renameCols f df.cols, small := df.small }

/-- **`rename` não mexe nos valores.** -/
theorem toRows_rename {σ : Schema} (df : DataFrame σ) (f : String → String) :
    (rename df f).toRows = df.toRows.map (renameRow f) := by
  show List.ofFn (fun i => (renameCols f df.cols).row i) = _
  simp only [row_renameCols, DataFrame.toRows, List.map_ofFn]; rfl

/-! ## Joins -/

/-- O nome que uma coluna da direita tem no resultado. -/
def rightName (σ : Schema) (suffix nm : String) : String := if (find? σ nm).isSome then nm ++ suffix else nm

@[reducible] def suffixed (σ : Schema) (suffix : String) : (τ : Schema) → Suffixed σ τ (renamed (rightName σ suffix) τ)
  | [] => .nil
  | (nm, _) :: τ =>
    let S := suffixed σ suffix τ
    { cols := fun | .cons _ c rest => .cons (rightName σ suffix nm) c (S.cols rest)
      row := fun r => (r.1, S.row r.2)
      row_cols := fun cs i => by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i) }

@[reducible] def suffixedBy (σ : Schema) (suffix : String) (τ : Schema) : SuffixedBy σ τ suffix (renamed (rightName σ suffix) τ) :=
  let S := suffixed σ suffix τ
  ⟨S.cols, S.row, S.row_cols⟩

/-- Colunas-chave dos dois lados. Os nomes em `κ` são os da esquerda. -/
structure Keys (σ τ : Schema) (as bs : List String) where
  k : String
  t : DType
  κ : Schema
  left : Project σ as ((k, t) :: κ)
  right : Project τ bs ((k, t) :: κ)

/-- Nome de um tipo, o mesmo que se usa em Python. -/
def typeName : DType → String
  | .bool => "bool" | .int8 => "int8" | .int16 => "int16" | .uint8 => "uint8" | .uint16 => "uint16" | .uint32 => "uint32" | .uint64 => "uint64" | .int32 => "int32" | .int64 => "int64" | .float64 => "float64" | .utf8 => "utf8"
  | .float32 => "float32" | .timestamp => "timestamp" | .date => "date"
  | .timestampMs => "timestamp_ms" | .timestampNs => "timestamp_ns" | .time => "time"
  | .decimal p s _ => s!"decimal({p},{s})"
  | .decimal128 p s _ => s!"decimal({p},{s})"

def keys (σ τ : Schema) (as bs : List String) : Res (Keys σ τ as bs) := do
  if as.length ≠ bs.length then
    fail "invalid_argument" s!"left_on has {as.length} columns and right_on has {bs.length}"
  let ⟨κ, L⟩ ← project σ as
  let ⟨κ', R⟩ ← projectAs τ bs as
  match κ, L with
  | [], _ => fail "invalid_argument" "join needs at least one key column"
  | (k, t) :: κ₁, L =>
    if h : κ' = (k, t) :: κ₁ then .ok ⟨k, t, κ₁, L, h ▸ R⟩
    else match (((k, t) :: κ₁).zip κ').find? fun p => p.1.2 ≠ p.2.2 with
      | some ((a, t), (_, u)) => fail "type_mismatch" s!"join key {a.quote} is {typeName t} on the left and {typeName u} on the right"
      | none => fail "invalid_argument" "the join keys do not match"

section
variable {σ τ : Schema} {as bs : List String}

/-- `on` só serve para achar as instâncias na compilação; aqui elas são dadas, e ele é `()`. -/
@[reducible] def Keys.cols (K : Keys σ τ as bs) : JoinCols σ τ () :=
  ⟨K.k, K.t, K.κ, K.left.cols, K.left.row, K.left.row_cols, K.right.cols, K.right.row, K.right.row_cols⟩

def Keys.on (K : Keys σ τ as bs) (nullsEqual : Bool) : Res (JoinOn σ τ ()) :=
  if nullsEqual then .ok (@JoinOn.ofCols σ τ Unit () true K.cols)
  else match as, bs with
    -- com uma chave só, a tabela é direto pela coluna
    | [a], [b] => do
      let ⟨t, i⟩ ← find σ a
      let ⟨u, j⟩ ← find τ b
      if h : u = t then .ok (JoinOn.ofOne () (a := a) (b := b) ⟨i⟩ ⟨h ▸ j⟩)
      else .ok (JoinOn.ofMany () K.left K.right)
    | _, _ => .ok (JoinOn.ofMany () K.left K.right)

end

def coalesceOn (σ τ : Schema) : (as bs : List String) → Res (CoalesceOn σ τ as bs)
  | [], [] => .ok .nil
  | a :: as, b :: bs => do
    let ⟨t, i⟩ ← find σ a
    let ⟨u, j⟩ ← find τ b
    let C ← coalesceOn σ τ as bs
    if h : u = t then
      let hl : HasIdx σ a t := ⟨i⟩
      let hr : HasIdx τ b t := ⟨h ▸ j⟩
      let C₁ : CoalesceOn σ τ a b := .one
      .ok .cons
    else fail "type_mismatch" s!"join key {a.quote} is {typeName t} on the left and {typeName u} on the right"
  | _, _ => fail "invalid_argument" "left_on and right_on have different lengths"

def distinct (ρ : Schema) (hint : String := "") : Res (PLift ρ.Distinct) :=
  if h : ρ.Distinct then .ok ⟨h⟩
  else
    let ns := ρ.map Prod.fst
    let rep := (ns.find? fun n => (ns.filter (· == n)).length > 1).getD "?"
    fail "duplicate_column" s!"duplicate column name: {rep.quote}{hint}"

/-- Um verbo de duas tabelas, já com os tipos conferidos. -/
abbrev Binary (σ τ : Schema) := (ρ : Schema) × (DataFrame σ → DataFrame τ → DataFrame ρ)

def joinHint : String := "; rename it before the join, or choose another suffix"

/-- `join` com as opções do polars. `how` é `inner`, `left`, `right`, `full`, `semi`, `anti` ou `cross`. -/
def join (σ τ : Schema) (how : String) (as bs : List String) (suffix : String) (nullsEqual : Bool) (coalesce : Option Bool) :
    Res (Binary σ τ) := do
  if how == "cross" then
    unless as.isEmpty && bs.isEmpty do fail "invalid_argument" "a cross join takes no key columns"
    let S := suffixed σ suffix τ
    let A := append σ (renamed (rightName σ suffix) τ)
    let ⟨hd⟩ ← distinct (σ ++ renamed (rightName σ suffix) τ) joinHint
    return ⟨_, fun a b => a.crossJoin b hd⟩
  let K ← keys σ τ as bs
  if how == "semi" || how == "anti" then
    let J ← K.on nullsEqual
    let J' : JoinOnNulls σ τ () nullsEqual := ⟨J⟩
    return ⟨σ, fun a b => if how == "semi" then a.semiJoin b () nullsEqual else a.antiJoin b () nullsEqual⟩
  let strategy ← match how with
    | "inner" => pure JoinStrategy.inner | "left" => pure .left | "right" => pure .right | "full" => pure .full
    | h => fail "invalid_argument" s!"unknown join type: {h.quote}"
  let J := K.cols
  let shaped (ρ : Schema) (O : JoinShape σ τ () strategy coalesce suffix ρ) : Res (Binary σ τ) := do
    let ⟨hd⟩ ← distinct ρ joinHint
    return ⟨ρ, fun a b => a.joinWith b () strategy suffix nullsEqual coalesce hd⟩
  if coalesce == some false || (strategy = .full && coalesce == none) then
    let S := suffixedBy σ suffix τ
    let A := append σ (renamed (rightName σ suffix) τ)
    shaped _ (JoinShape.both strategy coalesce)
  else if strategy = .right then
    let ⟨σ₁, D⟩ ← dropCols σ as
    let D : DropLeft σ () σ₁ := ⟨D.cols, D.row, D.row_cols⟩
    let S := suffixedBy σ₁ suffix τ
    let A := append σ₁ (renamed (rightName σ₁ suffix) τ)
    shaped _ (JoinShape.keepRight strategy coalesce)
  else
    let ⟨τ₁, D⟩ ← dropCols τ bs
    let D : DropOn τ () τ₁ := ⟨D.cols, D.row, D.row_cols⟩
    let S := suffixedBy σ suffix τ₁
    let A := append σ (renamed (rightName σ suffix) τ₁)
    if strategy = .full then
      let C ← coalesceOn σ τ as bs
      let C : CoalesceKeys σ τ () := ⟨C.cols, C.row, C.row_cols⟩
      shaped _ (JoinShape.merged strategy coalesce)
    else
      -- `inner` e `left`: o verbo `join`, que tem o caminho rápido para chaves únicas
      let J' ← K.on nullsEqual
      let S' := suffixed σ suffix τ₁
      let ⟨hd⟩ ← distinct (σ ++ renamed (rightName σ suffix) τ₁) joinHint
      return ⟨_, fun a b => a.join b () (if strategy = .left then .left else .inner) hd⟩

end Tabulean.Dyn
