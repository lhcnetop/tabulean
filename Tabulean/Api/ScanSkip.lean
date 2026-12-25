import Tabulean.Api.ScanStream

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

namespace ScanPlan

/-- Lê o arquivo de um plano. Um filtro logo acima da origem decide que row groups ler. Um `groupBy` é calculado durante a leitura,
alguns row groups por vez, se isso compensa (`AggStream.streamAgg`). -/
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
  | _, .groupAgg p ks as A => match AggStream.streamAgg files p ks as A with
    | some d => .ok (.scan d)
    | none => (loadSkip files p).map (.groupAgg · ks as A)
  | _, .agg p as => (loadSkip files p).map (.agg · as)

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
    cases hs' : AggStream.streamAgg files p ks as A with
    | some d => exact ⟨.scan d, by unfold loadSkip; rw [hs'], AggStream.streamAgg_spec files hs p ks as A 16 _ hs' h₀⟩
    | none =>
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.groupAgg q ks as A, by unfold loadSkip; rw [hs', e1]; rfl, congrArg (groupRows ks.evalRow as A) e2⟩
  | agg p as ih =>
    obtain ⟨rows₀, h₀⟩ := denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (denote_agg files p as rows₀ h₀))
    obtain ⟨q, e1, e2⟩ := ih rows₀ h₀
    exact ⟨.agg q as, by unfold loadSkip; rw [e1]; rfl, congrArg (fun l : List (Row _) => [as.eval l.zipIdx]) e2⟩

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
