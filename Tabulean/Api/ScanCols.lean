import Tabulean.Api.Scan
import Tabulean.Proof.ParquetTime

/-! # `scanParquet` lê só as colunas que o plano usa

`ScanPlan.prune p` reescreve o plano para partir de um schema menor: só as colunas de que algum
filtro, chave de ordenação ou coluna de saída precisa. Como o leitor de Parquet só descomprime e
decodifica as colunas do schema pedido, ler menos colunas sai de graça da reescrita.

* `readBytes_sub`: ler um subconjunto das colunas dá as linhas da leitura completa, projetadas.
* `denote_prune`: a reescrita não muda as linhas.
* `runCols_implements`: a execução cumpre o contrato `ScanPlan.Implements`, sem hipótese sobre o
  arquivo.

O schema inteiro continua conferido contra o arquivo: uma coluna declarada que não existe, ou que
tem outro tipo, é erro mesmo que o plano não a use. O que deixa de ser notado é um defeito nas
páginas de uma coluna que não precisou ser lida. -/

namespace Tabulean

/-! ## Subconjunto de colunas -/

/-- `τ` são algumas das colunas de `σ`, na mesma ordem. -/
inductive Sub : Schema → Schema → Type where
  | nil : Sub [] []
  | keep {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub (p :: τ) (p :: σ)
  | drop {p : String × DType} {τ σ : Schema} (s : Sub τ σ) : Sub τ (p :: σ)

namespace Sub

def row : {τ σ : Schema} → Sub τ σ → Row σ → Row τ
  | _, _, .nil, _ => ()
  | _, _, .keep s, r => (r.1, s.row r.2)
  | _, _, .drop s, r => s.row r.2

/-- A posição da coluna no schema menor, se ela ficou. -/
def find : {τ σ : Schema} → Sub τ σ → {t : DType} → Idx σ t → Option (Idx τ t)
  | _, _, .keep _, _, .here => some .here
  | _, _, .keep s, _, .there ix => (s.find ix).map .there
  | _, _, .drop _, _, .here => none
  | _, _, .drop s, _, .there ix => s.find ix

/-- As colunas de `σ` cujas posições estão em `want`. -/
def of (want : Nat → Bool) : (σ : Schema) → (τ : Schema) × Sub τ σ
  | [] => ⟨[], .nil⟩
  | p :: σ =>
    let ⟨τ, s⟩ := of (fun i => want (i + 1)) σ
    if want 0 then ⟨p :: τ, .keep s⟩ else ⟨τ, .drop s⟩

/-- As mesmas colunas, como expressões. -/
def exprs {ρ : Schema} : {τ σ : Schema} → Sub τ σ → (∀ {t : DType}, Idx σ t → Idx ρ t) → Exprs ρ τ
  | _, _, .nil, _ => .nil
  | (nm, _) :: _, _, .keep s, f => .cons nm (.col (f .here)) (s.exprs fun ix => f (.there ix))
  | _, _, .drop s, f => s.exprs fun ix => f (.there ix)

theorem evalRow_exprs {ρ τ σ : Schema} (s : Sub τ σ) (f : ∀ {t : DType}, Idx σ t → Idx ρ t) (r : Row ρ) (q : Row σ)
    (h : ∀ {t : DType} (ix : Idx σ t), r.getIdx (f ix) = q.getIdx ix) : (s.exprs f).evalRow r = s.row q := by
  induction s with
  | nil => rfl
  | keep s ih => exact Prod.ext (h .here) (ih _ q.2 fun ix => h (.there ix))
  | drop s ih => exact ih _ q.2 fun ix => h (.there ix)

/-- Só as expressões das colunas que ficaram. -/
def pick {ρ : Schema} : {τ σ : Schema} → Sub τ σ → Exprs ρ σ → Exprs ρ τ
  | _, _, .nil, _ => .nil
  | _, _, .keep s, .cons nm e es => .cons nm e (s.pick es)
  | _, _, .drop s, .cons _ _ es => s.pick es

theorem evalRow_pick {ρ τ σ : Schema} (s : Sub τ σ) (es : Exprs ρ σ) (r : Row ρ) :
    (s.pick es).evalRow r = s.row (es.evalRow r) := by
  induction s with
  | nil => rfl
  | keep s ih => cases es with | cons nm e es => exact congrArg (Prod.mk _) (ih es)
  | drop s ih => cases es with | cons nm e es => exact ih es

/-- A linha menor, completada com os valores de `q`. -/
def fill : {τ σ : Schema} → Sub τ σ → Row σ → Row τ → Row σ
  | _, _, .nil, _, _ => ()
  | _, _, .keep s, q, r => (r.1, s.fill q.2 r.2)
  | _, _, .drop s, q, r => (q.1, s.fill q.2 r)

theorem fill_row {τ σ : Schema} (s : Sub τ σ) (q : Row σ) : s.fill q (s.row q) = q := by
  induction s with
  | nil => rfl
  | keep s ih => exact congrArg (Prod.mk _) (ih q.2)
  | drop s ih => exact congrArg (Prod.mk _) (ih q.2)

theorem fill_find {τ σ : Schema} (s : Sub τ σ) (q : Row σ) {t : DType} (ix : Idx σ t) (jx : Idx τ t)
    (h : s.find ix = some jx) (r : Row τ) : (s.fill q r).getIdx ix = r.getIdx jx := by
  induction s with
  | nil => cases ix
  | keep s ih =>
    cases ix with
    | here => cases h; rfl
    | there ix =>
      simp only [find, Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact ih q.2 ix k hk r.2
  | drop s ih =>
    cases ix with
    | here => cases h
    | there ix => exact ih q.2 ix jx h r

/-- Uma expressão reescrita para o schema menor tem o mesmo valor. -/
theorem eval_find {τ σ : Schema} (s : Sub τ σ) {t : DType} (e : Expr σ t) (e' : Expr τ t)
    (h : e.lower s.find = some e') (q : Row σ) : e'.eval (s.row q) = e.eval q := by
  rw [Expr.eval_lower s.find (s.fill q) (fun ix jx hj r => s.fill_find q ix jx hj r) e e' h, s.fill_row]

end Sub

/-! ## Colunas usadas e troca de schema -/

/-- Posições das colunas que a expressão lê. -/
def Expr.uses {σ : Schema} : {t : DType} → Expr σ t → List Nat
  | _, .col ix => [ix.toNat]
  | _, .lit _ => []
  | _, .map _ _ a | _, .mapK _ _ _ a | _, .isNull a => a.uses
  | _, .zip _ _ a b | _, .zipK _ _ _ a b | _, .zipOpt _ _ _ a b | _, .cmp _ _ _ _ a b | _, .and a b | _, .or a b | _, .fillNull a b => a.uses ++ b.uses
  | _, .cond c a b => c.uses ++ a.uses ++ b.uses

namespace Exprs
variable {σ ρ : Schema}

def uses : {τ : Schema} → Exprs σ τ → List Nat
  | _, .nil => []
  | _, .cons _ e es => e.uses ++ es.uses

def lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : {τ : Schema} → Exprs ρ τ → Option (Exprs σ τ)
  | _, .nil => some .nil
  | _, .cons nm e es => do let e' ← e.lower f; let es' ← es.lower f; pure (.cons nm e' es')

theorem evalRow_lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (r : Row σ) (q : Row ρ)
    {τ : Schema} (hf : ∀ {t : DType} (e : Expr ρ t) (e' : Expr σ t), e.lower f = some e' → e'.eval r = e.eval q)
    (es : Exprs ρ τ) (es' : Exprs σ τ) (h : es.lower f = some es') : es'.evalRow r = es.evalRow q := by
  induction es with
  | nil => cases h; rfl
  | cons nm e es ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e', he, es', hes, rfl⟩ := h
    simp only [evalRow, ih es' hes, Expr.evalM_eq_eval, hf e e' he]; rfl

/-- A expressão de uma coluna. -/
def get : {τ : Schema} → Exprs σ τ → {t : DType} → Idx τ t → Expr σ t
  | _, .cons _ e _, _, .here => e
  | _, .cons _ _ es, _, .there ix => es.get ix

theorem eval_get {τ : Schema} (es : Exprs σ τ) {t : DType} (ix : Idx τ t) (r : Row σ) :
    (es.get ix).eval r = (es.evalRow r).getIdx ix := by
  induction es with
  | nil => cases ix
  | cons nm e es ih =>
    cases ix with
    | here => exact (e.evalM_eq_eval r).symm
    | there ix => exact ih ix

end Exprs

/-- `with_columns` como um `select` de todas as colunas de saída. -/
def Upsert.exprs {σ τ ρ : Schema} (U : Upsert σ τ ρ) (es : Exprs σ τ) : Exprs σ ρ :=
  .ofIdx ρ fun ix => match U.src ix with
    | .inl jx => .col jx
    | .inr kx => es.get kx

theorem Upsert.evalRow_exprs {σ τ ρ : Schema} (U : Upsert σ τ ρ) (es : Exprs σ τ) (r : Row σ) :
    (U.exprs es).evalRow r = U.row r (es.evalRow r) := by
  apply Exprs.evalRow_ofIdx
  intro t ix
  rw [U.src_spec]
  cases U.src ix with
  | inl jx => rfl
  | inr kx => exact es.eval_get kx r

namespace Aggs
variable {σ ρ : Schema}

/-- Posições das colunas que as agregações leem. -/
def uses : {α : Schema} → Aggs σ α → List Nat
  | _, .nil => []
  | _, .cons _ a as => a.e.uses ++ as.uses

/-- As mesmas agregações, sobre outro schema. -/
def lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : {α : Schema} → Aggs ρ α → Option (Aggs σ α)
  | _, .nil => some .nil
  | _, .cons nm a as => do
    let e' ← a.e.lower f; let as' ← as.lower f
    pure (.cons nm { name := a.name, e := e', f := a.f, kern := a.kern, direct := a.direct, group := a.group } as')

theorem eval_lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (g : Row ρ → Row σ)
    (hf : ∀ {t : DType} (e : Expr ρ t) (e' : Expr σ t), e.lower f = some e' → ∀ q, e'.eval (g q) = e.eval q)
    {α : Schema} (as : Aggs ρ α) (as' : Aggs σ α) (h : as.lower f = some as') (rows : List (Row ρ × Nat)) :
    as'.eval (rows.map fun r => (g r.1, r.2)) = as.eval rows := by
  induction as with
  | nil => cases h; rfl
  | cons nm a as ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e', he, as₁, has, rfl⟩ := h
    refine Prod.ext ?_ (ih as₁ has)
    show a.f ((rows.map fun r => (g r.1, r.2)).map fun r => (e'.eval r.1, r.2)) = a.f (rows.map fun r => (a.e.eval r.1, r.2))
    rw [List.map_map]
    congr 1; apply List.map_congr_left; intro r _
    exact congrArg (·, r.2) (hf a.e e' he r.1)

end Aggs

namespace DataFrame.SortKey
variable {σ ρ : Schema}

def lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : List (SortKey ρ) → Option (List (SortKey σ))
  | [] => some []
  | k :: ks => do
    let e' ← k.e.lower f; let ks' ← lower f ks
    pure ({ t := k.t, ord := k.ord, e := e', descending := k.descending, nullsLast := k.nullsLast } :: ks')

theorem leRows_lower (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) (r s : Row σ) (q u : Row ρ)
    (hr : ∀ {t : DType} (e : Expr ρ t) (e' : Expr σ t), e.lower f = some e' → e'.eval r = e.eval q)
    (hs : ∀ {t : DType} (e : Expr ρ t) (e' : Expr σ t), e.lower f = some e' → e'.eval s = e.eval u)
    (ks : List (SortKey ρ)) (ks' : List (SortKey σ)) (h : lower f ks = some ks') :
    leRows ks' r s = leRows ks q u := by
  unfold leRows
  congr 1
  induction ks generalizing ks' with
  | nil => cases h; rfl
  | cons k ks ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e', he, ks', hks, rfl⟩ := h
    have := ih ks' hks
    unfold cmpRows at this ⊢
    simp only [List.foldr_cons, this, hr _ _ he, hs _ _ he]
    congr 1
    generalize k.e.eval q = x; generalize k.e.eval u = y
    cases x <;> cases y <;> rfl

end DataFrame.SortKey

/-! ## O leitor: menos colunas, mesmas linhas -/

namespace Parquet

/-- Montar as colunas de um subconjunto, com as mesmas tarefas de leitura. -/
theorem buildCols_go_sub {τ σ : Schema} (s : Sub τ σ) {n : Nat}
    (f : String × DType → Except String (Task (Except String ColBufs))) :
    ∀ (ts : List (Task (Except String ColBufs))) (cs : Cols σ n), σ.mapM f = .ok ts → buildCols.go n σ ts = .ok cs →
      ∃ ts' cs', τ.mapM f = .ok ts' ∧ buildCols.go n τ ts' = .ok cs' ∧ ∀ i, cs'.row i = s.row (cs.row i) := by
  induction s with
  | nil => intro ts cs h1 h2; cases h1; exact ⟨[], cs, rfl, h2, fun _ => rfl⟩
  | @keep p τ σ s ih =>
    obtain ⟨nm, t⟩ := p
    intro ts cs h1 h2
    rw [List.mapM_cons] at h1
    cases ha : f (nm, t) with
    | error e => rw [ha] at h1; cases h1
    | ok tk =>
      cases hl : σ.mapM f with
      | error e => rw [ha, hl] at h1; cases h1
      | ok tks =>
        rw [ha, hl] at h1; cases h1
        simp only [buildCols.go, bind, Except.bind] at h2
        cases hg : tk.get with
        | error e => rw [hg] at h2; cases h2
        | ok b =>
          rw [hg] at h2; dsimp only at h2
          cases hc : mkColumn t n b with
          | error e => rw [hc] at h2; cases h2
          | ok c =>
            rw [hc] at h2; dsimp only at h2
            cases hr : buildCols.go n σ tks with
            | error e => rw [hr] at h2; cases h2
            | ok cs0 =>
              rw [hr] at h2; cases h2
              obtain ⟨ts', cs', e1, e2, e3⟩ := ih tks cs0 hl hr
              refine ⟨tk :: ts', .cons nm c cs', ?_, ?_, fun i => congrArg (Prod.mk _) (e3 i)⟩
              · rw [List.mapM_cons, ha, e1]; rfl
              · simp only [buildCols.go, bind, Except.bind, hg, hc, e2]; rfl
  | @drop p τ σ s ih =>
    obtain ⟨nm, t⟩ := p
    intro ts cs h1 h2
    rw [List.mapM_cons] at h1
    cases ha : f (nm, t) with
    | error e => rw [ha] at h1; cases h1
    | ok tk =>
      cases hl : σ.mapM f with
      | error e => rw [ha, hl] at h1; cases h1
      | ok tks =>
        rw [ha, hl] at h1; cases h1
        simp only [buildCols.go, bind, Except.bind] at h2
        cases hg : tk.get with
        | error e => rw [hg] at h2; cases h2
        | ok b =>
          rw [hg] at h2; dsimp only at h2
          cases hc : mkColumn t n b with
          | error e => rw [hc] at h2; cases h2
          | ok c =>
            rw [hc] at h2; dsimp only at h2
            cases hr : buildCols.go n σ tks with
            | error e => rw [hr] at h2; cases h2
            | ok cs0 =>
              rw [hr] at h2; cases h2
              exact ih tks cs0 hl hr

theorem nanosRow_sub (fm : FileMeta) : ∀ {τ σ : Schema} (s : Sub τ σ) (r : Row σ), nanosRow fm (s.row r) = s.row (nanosRow fm r)
  | _, _, .nil, _ => rfl
  | _, _, .keep s, r => congrArg (Prod.mk _) (nanosRow_sub fm s r.2)
  | _, _, .drop s, r => nanosRow_sub fm s r.2

/-- **Ler um subconjunto das colunas é ler tudo e projetar**, sempre que ler tudo funciona. -/
theorem readBytes_sub {τ σ : Schema} (s : Sub τ σ) (bs : ByteArray) (par : Bool) (df : DataFrame σ)
    (h : readBytes σ bs par = .ok df) :
    ∃ df', readBytes τ bs par = .ok df' ∧ df'.toRows = df.toRows.map s.row := by
  unfold readBytes at h ⊢
  cases hf : readFooter bs with
  | error e => rw [hf] at h; cases h
  | ok fm =>
    rw [hf] at h
    simp only [bind, Except.bind] at h ⊢
    cases hk : checkRows fm with
    | error e => rw [hk] at h; cases h
    | ok u =>
    rw [hk] at h
    dsimp only at h ⊢
    by_cases hn : fm.numRows * 8 < USize.size
    · rw [dite_eq_left hn] at h ⊢
      unfold buildCols at h ⊢
      simp only [bind, Except.bind] at h ⊢
      split at h
      · cases h
      · rename_i cs hcs
        cases h
        split at hcs
        · cases hcs
        · rename_i ts hts
          obtain ⟨ts', cs', e1, e2, e3⟩ := buildCols_go_sub s _ ts cs hts hcs
          rw [e1]; dsimp only; rw [e2]
          refine ⟨_, rfl, ?_⟩
          show List.ofFn (nanosCols fm hn cs').row = (List.ofFn (nanosCols fm hn cs).row).map s.row
          rw [List.map_ofFn]; congr 1; funext i
          show _ = s.row _
          rw [nanosCols_row, nanosCols_row, e3, nanosRow_sub]
    · rw [dite_eq_right hn] at h; cases h

/-- Confere nomes e tipos de `σ` contra o rodapé, sem ler coluna nenhuma. -/
def checkSchema (σ : Schema) (bs : ByteArray) : Except String Unit := do
  let fm ← readFooter bs
  σ.forM fun (nm, t) => discard (checkColumn fm nm t)

/-- Se ler tudo funciona, o schema confere. -/
theorem checkSchema_of_readBytes {σ : Schema} {bs : ByteArray} {par : Bool} {df : DataFrame σ}
    (h : readBytes σ bs par = .ok df) : checkSchema σ bs = .ok () := by
  unfold readBytes at h
  unfold checkSchema
  cases hf : readFooter bs with
  | error e => rw [hf] at h; cases h
  | ok fm =>
    rw [hf] at h
    simp only [bind, Except.bind] at h ⊢
    cases hk : checkRows fm with
    | error e => rw [hk] at h; cases h
    | ok u =>
    rw [hk] at h
    dsimp only at h ⊢
    by_cases hn : fm.numRows * 8 < USize.size
    · rw [dite_eq_left hn] at h
      unfold buildCols at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i cs hcs
        split at hcs
        · cases hcs
        · rename_i ts hts
          clear hcs h cs df hf hk
          induction σ generalizing ts with
          | nil => rfl
          | cons p σ ih =>
            rw [List.mapM_cons] at hts
            cases ha : columnTask bs fm fm.rowGroups fm.numRows par p.1 p.2 with
            | error e => simp only [ha] at hts; cases hts
            | ok tk =>
              cases hl : σ.mapM fun (x : String × DType) => columnTask bs fm fm.rowGroups fm.numRows par x.1 x.2 with
              | error e => simp only [ha, hl] at hts; cases hts
              | ok tks =>
                have hc : ∃ l, checkColumn fm p.1 p.2 = .ok l := by
                  unfold columnTask at ha
                  cases hk : checkColumn fm p.1 p.2 with
                  | error e => rw [hk] at ha; cases ha
                  | ok l => exact ⟨l, rfl⟩
                obtain ⟨l, hl'⟩ := hc
                have := ih (.error "") tks hl
                show (discard (checkColumn fm p.1 p.2) >>= fun _ => σ.forM fun x => discard (checkColumn fm x.1 x.2)) = _
                rw [hl']; exact this
    · rw [dite_eq_right hn] at h; cases h

end Parquet

/-! ## A reescrita -/

namespace ScanPlan

/-- `select es` sobre o plano `p`, lendo só as colunas de que `es` e os nós de `p` precisam. Cada nó
trabalha só com as colunas usadas dele para cima. -/
def pruneE : {σ : Schema} → ScanPlan σ → {τ : Schema} → Exprs σ τ → ScanPlan τ
  | σ, .scan src, _, es =>
    let s := Sub.of es.uses.contains σ
    match es.lower s.2.find with
    | some es' => .select (.scan { path := src.path, useStatistics := src.useStatistics }) es'
    | none => .select (.scan src) es
  | σ, .filter p e, _, es =>
    let s := Sub.of (e.uses ++ es.uses).contains σ
    match e.lower s.2.find, es.lower s.2.find with
    | some e', some es' => .select (.filter (pruneE p (s.2.exprs id)) e') es'
    | _, _ => .select (.filter p e) es
  | _, .select (τ := σ) p es₀, _, es =>
    let s := Sub.of es.uses.contains σ
    match es.lower s.2.find with
    | some es' => .select (pruneE p (s.2.pick es₀)) es'
    | none => .select (.select p es₀) es
  | _, .withCols (ρ := σ) p es₀ U, _, es =>
    let s := Sub.of es.uses.contains σ
    match es.lower s.2.find with
    | some es' => .select (pruneE p (s.2.pick (U.exprs es₀))) es'
    | none => .select (.withCols p es₀ U) es
  | σ, .sort p ks, _, es =>
    let s := Sub.of (ks.flatMap (·.e.uses) ++ es.uses).contains σ
    match DataFrame.SortKey.lower s.2.find ks, es.lower s.2.find with
    | some ks', some es' => .select (.sort (pruneE p (s.2.exprs id)) ks') es'
    | _, _ => .select (.sort p ks) es
  | σ, .slice p o n, _, es =>
    let s := Sub.of es.uses.contains σ
    match es.lower s.2.find with
    | some es' => .select (.slice (pruneE p (s.2.exprs id)) o n) es'
    | none => .select (.slice p o n) es
  | _, .groupAgg (σ := σ) p ks as A, _, es =>
    let s := Sub.of (ks.uses ++ as.uses).contains σ
    match ks.lower s.2.find, as.lower s.2.find with
    | some ks', some as' => .select (.groupAgg (pruneE p (s.2.exprs id)) ks' as' A) es
    | _, _ => .select (.groupAgg p ks as A) es

/-- O mesmo plano, lendo do arquivo só as colunas usadas. -/
def prune {σ : Schema} (p : ScanPlan σ) : ScanPlan σ := pruneE p (.ofIdx σ .col)

section
variable {σ : Schema} (files : Files)

theorem denote_map {τ : Schema} (p : ScanPlan σ) (q : ScanPlan τ) (f : List (Row σ) → List (Row τ))
    (h : ∀ p' : Plan σ, load files p = .ok p' → ∃ q' : Plan τ, load files q = .ok q' ∧
      PlanOf.denote q' = f (PlanOf.denote p')) (rows : List (Row σ)) (hp : denote files p = .ok rows) :
    denote files q = .ok (f rows) := by
  unfold denote at hp ⊢
  cases hl : load files p with
  | error e => rw [hl] at hp; cases hp
  | ok p' =>
    rw [hl] at hp; cases hp
    obtain ⟨q', e1, e2⟩ := h p' hl
    rw [e1]; exact congrArg Except.ok e2

theorem denote_select {τ : Schema} (p : ScanPlan σ) (es : Exprs σ τ) (rows : List (Row σ))
    (h : denote files p = .ok rows) : denote files (.select p es) = .ok (rows.map es.evalRow) :=
  denote_map files p _ _ (fun p' hp => ⟨.select p' es, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

theorem denote_withCols {τ ρ : Schema} (p : ScanPlan σ) (es : Exprs σ τ) (U : Upsert σ τ ρ) (rows : List (Row σ))
    (h : denote files p = .ok rows) :
    denote files (.withCols p es U) = .ok (rows.map fun r => U.row r (es.evalRow r)) :=
  denote_map files p _ _ (fun p' hp => ⟨.withCols p' es U, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

theorem denote_filter (p : ScanPlan σ) (e : Expr σ .bool) (rows : List (Row σ))
    (h : denote files p = .ok rows) : denote files (.filter p e) = .ok (rows.filter e.holds) :=
  denote_map files p _ _ (fun p' hp => ⟨.filter p' e, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

theorem denote_sort (p : ScanPlan σ) (ks : List (DataFrame.SortKey σ)) (rows : List (Row σ))
    (h : denote files p = .ok rows) :
    denote files (.sort p ks) = .ok (rows.mergeSort (DataFrame.SortKey.leRows ks)) :=
  denote_map files p (.sort p ks) (·.mergeSort (DataFrame.SortKey.leRows ks)) (fun p' hp => ⟨.sort p' ks, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

theorem denote_slice (p : ScanPlan σ) (o n : Nat) (rows : List (Row σ))
    (h : denote files p = .ok rows) : denote files (.slice p o n) = .ok ((rows.drop o).take n) :=
  denote_map files p (.slice p o n) (fun l => (l.drop o).take n) (fun p' hp => ⟨.slice p' o n, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

theorem denote_groupAgg {κ α ρ : Schema} (p : ScanPlan σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ)
    (rows : List (Row σ)) (h : denote files p = .ok rows) :
    denote files (.groupAgg p ks as A) = .ok (groupRows ks.evalRow as A rows) :=
  denote_map files p _ _ (fun p' hp => ⟨.groupAgg p' ks as A, by unfold load at hp ⊢; rw [PlanOf.mapSrc, hp]; rfl, rfl⟩) rows h

end

/-- Se o nó de cima tem denotação, o de baixo também tem. -/
theorem denote_inv {σ τ : Schema} (files : Files) (p : ScanPlan σ) (q : ScanPlan τ) (g : Plan σ → Plan τ)
    (hq : load files q = (load files p).map g) {rows : List (Row τ)} (h : denote files q = .ok rows) :
    ∃ rows₀, denote files p = .ok rows₀ := by
  unfold denote at h ⊢
  rw [hq] at h
  cases hl : load files p with
  | error e => rw [hl] at h; cases h
  | ok p' => exact ⟨_, rfl⟩

/-- Um `select` por cima do que foi lido com menos colunas. -/
theorem denote_lower {σ τ ρ : Schema} (files : Files) (s : Sub ρ σ) (q : ScanPlan ρ) (es : Exprs σ τ) (es' : Exprs ρ τ)
    (h : es.lower s.find = some es') (rows : List (Row σ)) (hq : denote files q = .ok (rows.map s.row)) :
    denote files (.select q es') = .ok (rows.map es.evalRow) := by
  rw [denote_select files q es' _ hq, List.map_map]
  congr 1; apply List.map_congr_left; intro r _
  exact (Exprs.evalRow_lower s.find (s.row r) r (fun e e' he => s.eval_find e e' he r) es es' h)

theorem evalRow_cols {τ σ : Schema} (s : Sub τ σ) (r : Row σ) : (s.exprs id).evalRow r = s.row r :=
  s.evalRow_exprs _ r r fun _ => rfl

/-- **A reescrita não muda as linhas**: ler menos colunas e aplicar o plano reescrito dá o mesmo que
ler tudo, aplicar o plano e escolher `es`. -/
theorem denote_pruneE (files : Files) {σ : Schema} (p : ScanPlan σ) {τ : Schema} (es : Exprs σ τ) (rows : List (Row σ))
    (h : denote files p = .ok rows) : denote files (pruneE p es) = .ok (rows.map es.evalRow) := by
  induction p generalizing τ with
  | @scan σ src =>
    simp only [pruneE]
    split
    · rename_i es' he
      refine denote_lower files _ _ es es' he rows ?_
      unfold denote load at h ⊢
      simp only [PlanOf.mapSrc] at h ⊢
      cases hb : files src.path with
      | error e => rw [hb] at h; cases h
      | ok bs =>
        rw [hb] at h
        simp only [bind, Except.bind] at h ⊢
        cases hr : Parquet.readBytes σ bs with
        | error e => rw [hr] at h; cases h
        | ok df =>
          rw [hr] at h; cases h
          obtain ⟨df', e1, e2⟩ := Parquet.readBytes_sub (Sub.of es.uses.contains σ).2 bs true df hr
          rw [e1]; exact congrArg Except.ok e2
    · exact denote_select files _ es rows h
  | @filter σ p e ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_filter files p e rows₀ h₀))
    split
    · rename_i e' es' he hes
      refine denote_lower files _ _ es es' hes _ ?_
      have h1 := ih ((Sub.of (e.uses ++ es.uses).contains σ).2.exprs id) rows₀ h₀
      rw [denote_filter files _ e' _ h1]
      congr 1
      rw [List.filter_map]
      simp only [funext (evalRow_cols _)]
      congr 1; apply List.filter_congr; intro r _
      simp only [Function.comp, Expr.holds, Sub.eval_find _ e e' he]
    · exact denote_select files _ es _ h
  | @select σ₀ σ p es₀ ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_select files p es₀ rows₀ h₀))
    split
    · rename_i es' he
      refine denote_lower files _ _ es es' he _ ?_
      rw [ih _ rows₀ h₀, List.map_map]
      congr 1; apply List.map_congr_left; intro r _; exact Sub.evalRow_pick _ es₀ r
    · exact denote_select files _ es _ h
  | @withCols σ₀ τ₀ σ p es₀ U ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_withCols files p es₀ U rows₀ h₀))
    split
    · rename_i es' he
      refine denote_lower files _ _ es es' he _ ?_
      rw [ih _ rows₀ h₀, List.map_map]
      congr 1; apply List.map_congr_left; intro r _
      rw [Sub.evalRow_pick, U.evalRow_exprs]; rfl
    · exact denote_select files _ es _ h
  | @sort σ p ks ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_sort files p ks rows₀ h₀))
    split
    · rename_i ks' es' hk hes
      refine denote_lower files _ _ es es' hes _ ?_
      rw [denote_sort files _ ks' _ (ih _ rows₀ h₀)]
      simp only [funext (evalRow_cols _)]
      congr 1; refine (List.map_mergeSort ?_).symm
      intro r _ q _
      exact (DataFrame.SortKey.leRows_lower _ _ _ r q (fun e e' he => Sub.eval_find _ e e' he r)
        (fun e e' he => Sub.eval_find _ e e' he q) ks ks' hk).symm
    · exact denote_select files _ es _ h
  | @slice σ p o n ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_slice files p o n rows₀ h₀))
    split
    · rename_i es' he
      refine denote_lower files _ _ es es' he _ ?_
      rw [denote_slice files _ o n _ (ih _ rows₀ h₀)]
      simp only [funext (evalRow_cols _), List.map_take, List.map_drop]
    · exact denote_select files _ es _ h
  | @groupAgg σ κ α ρ p ks as A ih =>
    simp only [pruneE]
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_groupAgg files p ks as A rows₀ h₀))
    split
    · rename_i ks' as' hk ha
      refine denote_select files _ es _ ?_
      rw [denote_groupAgg files _ ks' as' A _ (ih _ rows₀ h₀)]
      simp only [funext (evalRow_cols _)]
      refine congrArg Except.ok (groupRows_map _ _ _ _ _ A (fun r => ?_) (fun rs => ?_) rows₀)
      · exact Exprs.evalRow_lower _ _ r (fun e e' he => Sub.eval_find _ e e' he r) ks ks' hk
      · exact as.eval_lower _ _ (fun e e' he q => Sub.eval_find _ e e' he q) as' ha rs
    · exact denote_select files _ es _ h

/-- **Ler só as colunas usadas não muda as linhas.** -/
theorem denote_prune (files : Files) {σ : Schema} (p : ScanPlan σ) (rows : List (Row σ))
    (h : denote files p = .ok rows) : denote files (prune p) = .ok rows := by
  unfold prune
  rw [denote_pruneE files p _ rows h]
  congr 1
  exact (List.map_congr_left fun r _ => Exprs.evalRow_ofIdx σ .col r r fun _ => rfl).trans (List.map_id _)

/-! ## A execução -/

/-- O arquivo de origem, com o schema declarado em `scanParquet`. -/
def source : {σ : Schema} → ScanPlan σ → (τ : Schema) × ParquetFile τ
  | σ, .scan src => ⟨σ, src⟩
  | _, .filter p _ | _, .select p _ | _, .withCols p _ _ | _, .sort p _ | _, .slice p _ _ | _, .groupAgg p _ _ _ => source p

theorem checkSource (files : Files) {σ : Schema} (p : ScanPlan σ) (rows : List (Row σ))
    (h : denote files p = .ok rows) : (files (source p).2.path).bind (Parquet.checkSchema (source p).1) = .ok () := by
  induction p with
  | @scan σ src =>
    unfold denote load at h
    simp only [PlanOf.mapSrc] at h
    show (files src.path).bind (Parquet.checkSchema σ) = _
    cases hb : files src.path with
    | error e => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      simp only [bind, Except.bind] at h ⊢
      cases hr : Parquet.readBytes σ bs with
      | error e => rw [hr] at h; cases h
      | ok df => exact Parquet.checkSchema_of_readBytes hr
  | filter p _ ih | select p _ ih | withCols p _ _ ih | sort p _ ih | slice p _ _ ih | groupAgg p _ _ _ ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    exact ih rows₀ h₀

/-- Execução que otimiza o plano e lê só as colunas usadas. Antes, confere o schema declarado
contra o rodapé do arquivo. -/
def runCols {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ) :=
  ((files (source p).2.path).bind (Parquet.checkSchema (source p).1)).bind fun _ =>
    runWith files (prune (PlanOf.optimize p)) false

/-- **`runCols` cumpre o contrato da leitura**: sempre que ler tudo funciona, dá as mesmas linhas, na
mesma ordem. Sem hipótese sobre o arquivo. -/
theorem runCols_implements : Implements runCols := by
  intro σ files p rows h
  have h1 := denote_prune files (PlanOf.optimize p) rows ((denote_optimize files p).trans h)
  obtain ⟨df, e1, e2⟩ := runWith_implements false files _ rows h1
  refine ⟨df, ?_, e2⟩
  show Except.bind _ _ = _
  rw [checkSource files p rows h]; exact e1

end ScanPlan

end Tabulean
