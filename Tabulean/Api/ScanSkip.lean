import Tabulean.Api.ScanCols
import Tabulean.Proof.ParquetConcat

/-! # `scanParquet` pula os row groups que o filtro descarta

O rodapé do Parquet guarda, por row group, o mínimo, o máximo e o número de nulos de cada coluna.
`Expr.mayPass e` lê o filtro e responde, por row group, se alguma linha pode passar. Os blocos em que a
resposta é "não" nem são descomprimidos.

* `Expr.safe_mayPass`: a decisão é segura para qualquer filtro. O que ela não entende vira "talvez".
* `ScanPlan.exec_spec`: a execução dá as linhas de ler tudo, **se as estatísticas do arquivo estão
  corretas** (`Parquet.StatsCorrect`). Isso depende de quem gravou o arquivo, e todo leitor que pula
  blocos supõe o mesmo. `scanParquet σ path (useStatistics := false)` não usa as estatísticas, e aí não há
  hipótese.

O que pula blocos: comparações `==`, `<`, `<=`, `>` e `>=` entre uma coluna e um literal, `isBetween`,
`isNull`, e a combinação delas com `&&&` e `|||`. Em floats, `>` e `>=` não pulam: `NaN` é maior que
todos os valores, e a estatística não diz se há `NaN`. -/

namespace Tabulean
open Parquet

/-! ## Do filtro à decisão -/

namespace CmpOp

/-- A mesma comparação com os lados trocados. -/
def flip : CmpOp → CmpOp
  | eq => eq | ne => ne | lt => gt | le => ge | gt => lt | ge => le

/-- Algum valor do bloco pode cumprir `valor op x`? `!=` nunca descarta: só o faria um bloco em que todo valor é `x`. -/
def may (op : CmpOp) {t : DType} (s : Parquet.ColStats t) (x : t.Val) : Bool :=
  match op with
  | eq => s.mayEq x | ne => true | lt => s.mayLt x | le => s.mayLe x | gt => s.mayGt x | ge => s.mayGe x

theorem run_flip (op : CmpOp) (t : DType) (a b : t.Val) : op.flip.run t a b = op.run t b a := by
  cases op with
  | eq => simp only [flip, run, t.beq_eq_ordLt]; exact Bool.and_comm _ _
  | ne => simp only [flip, run, t.beq_eq_ordLt]; exact congrArg _ (Bool.and_comm _ _)
  | _ => rfl

theorem safe_may {σ : Schema} {t : DType} (op : CmpOp) (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => op.may (g.cols.getIdx ix) x) (fun r => (r.getIdx ix).any fun v => op.run t v x) := by
  cases op
  · exact safe_eq ix x
  · exact Safe.all _
  · exact safe_lt ix x
  · exact safe_le ix x
  · exact safe_gt ix x
  · exact safe_ge ix x

end CmpOp

namespace Expr
variable {σ : Schema}

/-- Alguma linha do row group pode passar no filtro? `false` é certeza de que não. -/
def mayPass : {t : DType} → Expr σ t → GroupStats σ → Bool
  | _, .and a b, g => a.mayPass g && b.mayPass g
  | _, .or a b, g => a.mayPass g || b.mayPass g
  | _, .isNull (.col ix), g => (g.cols.getIdx ix).mayNull
  | _, .cmp _ op _ _ (.col ix) (.lit (some x)), g => op.may (g.cols.getIdx ix) x
  | _, .cmp _ op _ _ (.lit (some x)) (.col ix), g => op.flip.may (g.cols.getIdx ix) x
  | _, _, _ => true

/-- O valor é `true`? (só faz sentido em `bool`) -/
def isTrue : {t : DType} → Option t.Val → Bool
  | .bool, v => v == some true
  | _, _ => false

theorem isTrue_cmp {t : DType} (f : t.Val → t.Val → Bool) (a b : Option t.Val) :
    isTrue (t := .bool) (lift2 (fun x y => some (f x y)) a b) = a.any fun x => b.any fun y => f x y := by
  cases a <;> cases b <;> try rfl

theorem safe_isTrue {t : DType} (e : Expr σ t) : Safe e.mayPass fun r => isTrue (e.eval r) := by
  induction e with
  | and a b iha ihb =>
    refine (iha.and ihb).mono (fun _ h => h) fun r h => ?_
    revert h
    show (kand (a.eval r) (b.eval r) == some true) = true → ((a.eval r == some true) && (b.eval r == some true)) = true
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> decide
  | or a b iha ihb =>
    refine (iha.or ihb).mono (fun _ h => h) fun r h => ?_
    revert h
    show (kor (a.eval r) (b.eval r) == some true) = true → ((a.eval r == some true) || (b.eval r == some true)) = true
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> decide
  | isNull a _ =>
    cases a with
    | col ix =>
      refine (safe_isNull ix).mono (fun _ h => h) fun r h => ?_
      revert h
      show (some (r.getIdx ix).isNone == some true) = true → _
      cases (r.getIdx ix).isNone <;> simp
    | _ => exact Safe.all _
  | cmp nm op f hf a b _ _ =>
    cases a with
    | col ix =>
      cases b with
      | lit v =>
        cases v with
        | none => exact Safe.all _
        | some x =>
          refine (op.safe_may ix x).mono (fun _ h => h) fun r h => ?_
          rw [show ((Expr.cmp nm op f hf (.col ix) (.lit (some x))).eval r) =
            lift2 f (r.getIdx ix) (some x) from rfl, show f = fun x y => some (op.run _ x y) from
            funext fun x => funext (hf x), isTrue_cmp] at h
          simpa using h
      | _ => exact Safe.all _
    | lit v =>
      cases v with
      | none => cases b <;> exact Safe.all _
      | some x =>
        cases b with
        | col ix =>
          refine (op.flip.safe_may ix x).mono (fun _ h => h) fun r h => ?_
          rw [show ((Expr.cmp nm op f hf (.lit (some x)) (.col ix)).eval r) =
            lift2 f (some x) (r.getIdx ix) from rfl, show f = fun x y => some (op.run _ x y) from
            funext fun x => funext (hf x), isTrue_cmp] at h
          simpa [op.run_flip] using h
        | _ => exact Safe.all _
    | _ => exact Safe.all _
  | _ => exact Safe.all _

/-- **A decisão é segura**: um row group pulado não tem linha que passe no filtro, se as estatísticas dele
estão corretas. Vale para qualquer expressão. -/
theorem safe_mayPass (e : Expr σ .bool) : Safe e.mayPass e.holds := e.safe_isTrue

end Expr

/-! ## A leitura -/

namespace Parquet

/-- **Hipótese sobre o arquivo**: para qualquer escolha de colunas que o leitor aceite, as estatísticas do
rodapé descrevem as linhas de cada row group. Verdadeira se quem gravou o arquivo as calculou direito. -/
def StatsCorrect (bs : ByteArray) : Prop :=
  ∀ (σ : Schema) (dfs : Array (DataFrame σ)), readChunksBytes σ bs = .ok dfs → StatsSound σ bs dfs

/-- Ler só os blocos que `keep` aceita e filtrar é ler tudo e filtrar. -/
theorem readWhereBytes_filter {σ : Schema} {bs : ByteArray} (hs : StatsCorrect bs) {keep : GroupStats σ → Bool}
    {p : Row σ → Bool} (hk : Safe keep p) {df : DataFrame σ} (h : readBytes σ bs = .ok df) :
    ∃ df', readWhereBytes σ bs keep = .ok df' ∧ df'.toRows.filter p = df.toRows.filter p := by
  obtain ⟨dfs, h1, h2⟩ := readBytes_chunks σ bs true true df h
  obtain ⟨df', dfs', e1, e2, e3⟩ := readWhereBytes_chunks σ bs keep true true true df h
  obtain ⟨dfs'', g1, g2⟩ := readChunksWhere_filter σ bs true keep p dfs h1 hk (hs σ dfs h1)
  rw [e2] at g1; cases g1
  exact ⟨df', e1, by rw [← e3, ← h2]; exact g2⟩

end Parquet

namespace ScanPlan

/-- Lê o arquivo de um plano. Um filtro logo acima da origem decide que row groups ler. -/
def loadSkip (files : Files) : {σ : Schema} → ScanPlan σ → Except String (Plan σ)
  | σ, .filter (.scan src) e => do
    let bs ← files src.path
    pure (.filter (.scan (← readWhereBytes σ bs e.mayPass)) e)
  | σ, .scan src => do pure (.scan (← readBytes σ (← files src.path)))
  | _, .filter p e => (loadSkip files p).map (.filter · e)
  | _, .select p es => (loadSkip files p).map (.select · es)
  | _, .withCols p es U => (loadSkip files p).map (.withCols · es U)
  | _, .sort p ks => (loadSkip files p).map (.sort · ks)
  | _, .slice p o n => (loadSkip files p).map (.slice · o n)
  | _, .groupAgg p ks as A => (loadSkip files p).map (.groupAgg · ks as A)

/-- Execução que otimiza o plano, lê só as colunas usadas e pula os row groups que o filtro descarta. O
schema declarado é conferido antes contra o rodapé. -/
def runSkip {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ) :=
  ((files (source p).2.path).bind (checkSchema (source p).1)).bind fun _ =>
    (loadSkip files (PlanOf.optimize (prune (PlanOf.optimize p)))).map PlanOf.collect

theorem denote_loadSkip (files : Files) (hs : ∀ path bs, files path = .ok bs → StatsCorrect bs) {σ : Schema}
    (p : ScanPlan σ) (rows : List (Row σ)) (h : denote files p = .ok rows) :
    ∃ q, loadSkip files p = .ok q ∧ PlanOf.denote q = rows := by
  induction p with
  | scan src =>
    unfold denote load at h
    simp only [PlanOf.mapSrc] at h
    unfold loadSkip
    cases hb : files src.path with
    | error e => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      simp only [bind, Except.bind] at h ⊢
      cases hr : readBytes _ bs with
      | error e => rw [hr] at h; cases h
      | ok df => rw [hr] at h; cases h; exact ⟨_, rfl, rfl⟩
  | @filter σ p e ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_filter files p e rows₀ h₀))
    cases p with
    | scan src =>
      clear ih
      unfold denote load at h₀
      simp only [PlanOf.mapSrc] at h₀
      unfold loadSkip
      cases hb : files src.path with
      | error e => rw [hb] at h₀; cases h₀
      | ok bs =>
        rw [hb] at h₀
        simp only [bind, Except.bind] at h₀ ⊢
        cases hr : readBytes σ bs with
        | error e => rw [hr] at h₀; cases h₀
        | ok df =>
          rw [hr] at h₀; cases h₀
          obtain ⟨df', e1, e2⟩ := readWhereBytes_filter (hs _ _ hb) e.safe_mayPass hr
          rw [e1]
          exact ⟨_, rfl, e2⟩
    | _ =>
      obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
      refine ⟨.filter q e, ?_, congrArg _ e2⟩
      unfold loadSkip; rw [e1]; rfl
  | select p es ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_select files p es rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.select q es, by unfold loadSkip; rw [e1]; rfl, congrArg _ e2⟩
  | withCols p es U ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_withCols files p es U rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.withCols q es U, by unfold loadSkip; rw [e1]; rfl, congrArg _ e2⟩
  | sort p ks ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_sort files p ks rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.sort q ks, by unfold loadSkip; rw [e1]; rfl, congrArg (·.mergeSort (DataFrame.SortKey.leRows ks)) e2⟩
  | slice p o n ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_slice files p o n rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.slice q o n, by unfold loadSkip; rw [e1]; rfl, congrArg (fun l => (l.drop o).take n) e2⟩
  | groupAgg p ks as A ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_groupAgg files p ks as A rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.groupAgg q ks as A, by unfold loadSkip; rw [e1]; rfl, congrArg (groupRows ks.evalRow as A) e2⟩

/-- **Pular colunas e row groups não muda o resultado**: se as estatísticas dos arquivos estão corretas,
sempre que ler tudo funciona, `runSkip` dá as mesmas linhas, na mesma ordem. -/
theorem runSkip_spec (files : Files) (hs : ∀ path bs, files path = .ok bs → StatsCorrect bs) {σ : Schema}
    (p : ScanPlan σ) (rows : List (Row σ)) (h : denote files p = .ok rows) :
    ∃ df, runSkip files p = .ok df ∧ df.toRows = rows := by
  have h1 := denote_prune files (PlanOf.optimize p) rows ((denote_optimize files p).trans h)
  obtain ⟨q, e1, e2⟩ := denote_loadSkip files hs _ rows ((denote_optimize files _).trans h1)
  refine ⟨q.collect, ?_, (PlanOf.toRows_collect q).trans e2⟩
  show Except.bind _ _ = _
  rw [checkSource files p rows h]
  show Except.map _ _ = _
  rw [e1]; rfl

/-- A execução de `collectIO`: lê só as colunas usadas e, se `useStatistics`, pula row groups. -/
def exec {σ : Schema} (files : Files) (p : ScanPlan σ) : Except String (DataFrame σ) :=
  if (source p).2.useStatistics then runSkip files p else runCols files p

/-- **A execução dá as linhas da denotação**: sempre que ler tudo funciona, as mesmas, na mesma ordem. Só
com `useStatistics` é preciso supor que as estatísticas dos arquivos estão corretas. -/
theorem exec_spec (files : Files) {σ : Schema} (p : ScanPlan σ)
    (hs : (source p).2.useStatistics = true → ∀ path bs, files path = .ok bs → StatsCorrect bs)
    (rows : List (Row σ)) (h : denote files p = .ok rows) : ∃ df, exec files p = .ok df ∧ df.toRows = rows := by
  unfold exec
  split
  · rename_i hu; exact runSkip_spec files (hs hu) p rows h
  · exact runCols_implements files p rows h

end ScanPlan

/-- `collect()` de um plano sobre arquivo. Otimiza o plano, lê só as colunas usadas e pula os row groups que
o filtro descarta (`ScanPlan.exec_spec`); com `opt := false`, lê tudo e executa o plano como escrito. -/
def PlanOf.collectIO {σ : Schema} (p : PlanOf ParquetFile σ) (opt : Bool := true) : IO (DataFrame σ) := do
  let bs ← IO.FS.readBinFile p.path
  match if opt then ScanPlan.exec (fun _ => .ok bs) p else ScanPlan.runWith (fun _ => .ok bs) p false with
  | .ok df => pure df
  | .error e => throw (IO.userError s!"{p.path}: {e}")

end Tabulean
