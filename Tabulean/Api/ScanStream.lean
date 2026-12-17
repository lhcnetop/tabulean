import Tabulean.Api.AggStream
import Tabulean.Api.ScanStats

/-! # `group_by` lendo alguns row groups por vez

Um `groupBy … agg` sobre um arquivo não precisa da tabela inteira na memória. `streamAgg` lê uma janela de row
groups, aplica os filtros e as expressões que vêm antes do `groupBy`, continua o estado de cada grupo (`Api/AggStream.lean`) e
solta as linhas. Ele desiste, devolvendo `none`, quando isso não compensa: arquivo com poucos row groups, agregação que
não é do kernel, ou grupos demais para as linhas lidas. Quem chama lê tudo e agrupa, como antes.

`streamAgg_spec`: quando dá um resultado, as linhas são as de ler tudo e agrupar. -/

namespace Tabulean
open Parquet

namespace AggStream

/-! ## O que vem antes do `groupBy` -/

/-- Um plano que trata cada linha por si: o arquivo, o que fazer com um pedaço dele e o que isso quer dizer nas linhas. -/
structure Feed (σ : Schema) where
  τ : Schema
  src : ParquetFile τ
  /-- Row groups que podem ter linhas úteis. -/
  keep : GroupStats τ → Bool
  run : DataFrame τ → DataFrame σ
  f : List (Row τ) → List (Row σ)
  /-- O filtro que `keep` respeita. -/
  p : Row τ → Bool
  f_nil : f [] = []
  f_append : ∀ a b, f (a ++ b) = f a ++ f b
  f_filter : ∀ a, f (a.filter p) = f a
  run_rows : ∀ d, (run d).toRows = f d.toRows
  safe : Safe keep p

/-- Mais um passo, linha a linha. -/
def Feed.map {σ σ' : Schema} (F : Feed σ) (run : DataFrame σ → DataFrame σ') (f : List (Row σ) → List (Row σ')) (h0 : f [] = [])
    (h1 : ∀ a b, f (a ++ b) = f a ++ f b) (h2 : ∀ d, (run d).toRows = f d.toRows) : Feed σ' :=
  { F with
    run := fun d => run (F.run d), f := fun l => f (F.f l)
    f_nil := by rw [F.f_nil, h0]
    f_append := fun a b => by rw [F.f_append, h1]
    f_filter := fun a => by rw [F.f_filter]
    run_rows := fun d => by rw [h2, F.run_rows] }

def feed? : {σ : Schema} → ScanPlan σ → Option (Feed σ)
  | σ, .scan src => some
    { τ := σ, src, keep := fun _ => true, run := id, f := id, p := fun _ => true
      f_nil := rfl, f_append := fun _ _ => rfl, f_filter := fun a => List.filter_eq_self.mpr fun _ _ => rfl
      run_rows := fun _ => rfl, safe := Safe.all _ }
  | σ, .filter (.scan src) e => some
    { τ := σ, src, keep := e.mayPass, run := fun d => PlanOf.collect (.filter (.scan d) e), f := (·.filter e.holds), p := e.holds
      f_nil := rfl, f_append := fun _ _ => List.filter_append .., f_filter := fun a => by rw [List.filter_filter]; simp
      run_rows := fun d => PlanOf.toRows_collect _, safe := e.safe_mayPass }
  | _, .filter p e => (feed? p).map fun F => F.map (fun d => PlanOf.collect (.filter (.scan d) e)) (·.filter e.holds) rfl
      (fun _ _ => List.filter_append ..) (fun _ => PlanOf.toRows_collect _)
  | _, .select p es => (feed? p).map fun F => F.map (fun d => PlanOf.collect (.select (.scan d) es)) (·.map es.evalRow) rfl
      (fun _ _ => List.map_append ..) (fun _ => PlanOf.toRows_collect _)
  | _, .withCols p es U => (feed? p).map fun F => F.map (fun d => PlanOf.collect (.withCols (.scan d) es U))
      (·.map fun r => U.row r (es.evalRow r)) rfl (fun _ _ => List.map_append ..) (fun _ => PlanOf.toRows_collect _)
  | _, _ => none

/-! ## Janelas -/

/-- `readGroups` em partes. -/
theorem readGroups_append {σ : Schema} {bs : ByteArray} {fm : FileMeta} {par : Bool} {a b : List (Nat × Array ColMeta)} {x y : List (DataFrame σ)}
    (ha : readGroups σ bs fm a par = .ok x) (hb : readGroups σ bs fm b par = .ok y) : readGroups σ bs fm (a ++ b) par = .ok (x ++ y) := by
  unfold readGroups at ha hb ⊢
  simp only [bind, Except.bind] at ha hb ⊢
  cases hc : (σ.forM fun (nm, t) => discard (checkColumn fm nm t) : Except String PUnit) with
  | error e => rw [hc] at ha; cases ha
  | ok u =>
    rw [hc] at ha hb
    simp only at ha hb ⊢
    rw [List.mapM_append]
    cases h1 : a.mapM (startGroup σ bs fm par) with
    | error e => rw [h1] at ha; cases ha
    | ok p =>
      cases h2 : b.mapM (startGroup σ bs fm par) with
      | error e => rw [h2] at hb; cases hb
      | ok q =>
        rw [h1] at ha; rw [h2] at hb
        simp only at ha hb
        simp only [bind, Except.bind, pure, Except.pure]
        rw [List.mapM_append, ha, hb]; rfl

section
variable {σ κ : Schema}

/-- Prepara os pedaços de uma janela, um por tarefa. -/
def prepare (F : Feed σ) (ks : Exprs σ κ) : (ds : List (DataFrame F.τ)) →
    Option { cs : List (Chunk ks) // cs.flatMap (·.d.toRows) = F.f (ds.flatMap (·.toRows)) }
  | [] => some ⟨[], F.f_nil.symm⟩
  | d :: ds =>
    let one := Task.spawn fun _ => chunk? ks (F.run d) 1
    match prepare F ks ds, one.get with
    | some ⟨cs, h⟩, some ⟨c, hc⟩ => some ⟨c :: cs, by
        rw [List.flatMap_cons, List.flatMap_cons, F.f_append, h, hc, F.run_rows]⟩
    | _, _ => none

/-- Row groups lidos por vez. -/
def window : Nat := 8

/-- Até aqui, ter muitos grupos não faz desistir. -/
def fewGroups : Nat := 100000

/-- O laço das janelas. `fuel` limita as voltas. -/
def streamGo (F : Feed σ) (ks : Exprs σ κ) {α ρ : Schema} (as : Aggs σ α) (A : SAppend κ α ρ) (bs : ByteArray) (fm : FileMeta) (T : Nat) :
    (fuel : Nat) → (rgs : List (Nat × Array ColMeta)) → (acc : Acc ks as) →
    Option { d : DataFrame ρ // ∀ xs, acc.OK xs → ∃ dfs, readGroups F.τ bs fm rgs true = .ok dfs ∧
      d.toRows = groupRows ks.evalRow as A (xs ++ F.f (dfs.flatMap (·.toRows))) }
  | _, [], acc =>
    match h : readGroups F.τ bs fm [] true with
    | .ok [] =>
      if hn : acc.total < 2 ^ 31 then some ⟨acc.finish A, fun xs ok => ⟨[], rfl, by
        rw [List.flatMap_nil, F.f_nil, List.append_nil]; exact Acc.toRows_finish A ok (ok.total ▸ hn)⟩⟩
      else none
    | _ => none
  | 0, _ :: _, _ => none
  | fuel + 1, rg :: rgs, acc =>
    match h : readGroups F.τ bs fm ((rg :: rgs).take window) true with
    | .error _ => none
    | .ok ds => match prepare F ks ds with
      | none => none
      | some ⟨cs, hcs⟩ => match acc.push cs T with
        | none => none
        | some ⟨acc', H⟩ =>
          if fewGroups < acc'.K.nrows && acc'.total < 4 * acc'.K.nrows then none
          else match streamGo F ks as A bs fm T fuel ((rg :: rgs).drop window) acc' with
            | none => none
            | some ⟨d, hd⟩ => some ⟨d, fun xs ok => by
                obtain ⟨dfs, e1, e2⟩ := hd _ (H xs ok)
                refine ⟨ds ++ dfs, ?_, ?_⟩
                · have := readGroups_append h e1
                  rwa [List.take_append_drop] at this
                · rw [e2, hcs, List.flatMap_append, F.f_append, List.append_assoc]⟩

/-- Agrupa lendo alguns row groups por vez. `none`: leia tudo. -/
def streamAgg (files : Files) (p : ScanPlan σ) (ks : Exprs σ κ) {α ρ : Schema} (as : Aggs σ α) (A : SAppend κ α ρ) (T : Nat := 16) :
    Option (DataFrame ρ) :=
  if as.canStream then
    match feed? p with
    | none => none
    | some F => match files F.src.path with
      | .error _ => none
      | .ok bs => match readFooter bs with
        | .error _ => none
        | .ok fm =>
          let rgs := fm.rowGroups.toList.filter fun rg => F.keep (groupStats F.τ fm rg)
          if rgs.length ≤ window then none
          else (streamGo F ks as A bs fm T rgs.length rgs (Acc.empty ks as)).map (·.1)
  else none

/-! ## Especificação -/

theorem feed?_denote (files : Files) {σ : Schema} (p : ScanPlan σ) {F : Feed σ} (hF : feed? p = some F) {rows : List (Row σ)}
    (h : ScanPlan.denote files p = .ok rows) :
    ∃ bs df, files F.src.path = .ok bs ∧ readBytes F.τ bs = .ok df ∧ rows = F.f df.toRows := by
  have base : ∀ {σ : Schema} (src : ParquetFile σ) (rows : List (Row σ)), ScanPlan.denote files (.scan src) = .ok rows →
      ∃ bs df, files src.path = .ok bs ∧ readBytes σ bs = .ok df ∧ rows = df.toRows := by
    intro σ src rows h
    unfold ScanPlan.denote ScanPlan.load at h
    simp only [PlanOf.mapSrc] at h
    cases hb : files src.path with
    | error e => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      simp only [bind, Except.bind] at h
      cases hr : readBytes σ bs with
      | error e => rw [hr] at h; cases h
      | ok df => rw [hr] at h; cases h; exact ⟨bs, df, rfl, hr, rfl⟩
  induction p with
  | scan src => cases hF; exact base src rows h
  | filter p e ih =>
    obtain ⟨rows₀, h₀⟩ := ScanPlan.denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (ScanPlan.denote_filter files p e rows₀ h₀))
    cases p with
    | scan src =>
      cases hF
      obtain ⟨bs, df, e1, e2, e3⟩ := base src rows₀ h₀
      exact ⟨bs, df, e1, e2, by rw [e3]⟩
    | _ =>
      obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hF
      obtain ⟨bs, df, e1, e2, e3⟩ := ih hG h₀
      exact ⟨bs, df, e1, e2, by rw [e3]; rfl⟩
  | select p es ih =>
    obtain ⟨rows₀, h₀⟩ := ScanPlan.denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (ScanPlan.denote_select files p es rows₀ h₀))
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hF
    obtain ⟨bs, df, e1, e2, e3⟩ := ih hG h₀
    exact ⟨bs, df, e1, e2, by rw [e3]; rfl⟩
  | withCols p es U ih =>
    obtain ⟨rows₀, h₀⟩ := ScanPlan.denote_inv files p _ _ rfl h
    obtain rfl := Except.ok.inj (h.symm.trans (ScanPlan.denote_withCols files p es U rows₀ h₀))
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hF
    obtain ⟨bs, df, e1, e2, e3⟩ := ih hG h₀
    exact ⟨bs, df, e1, e2, by rw [e3]; rfl⟩
  | _ => cases hF

/-- **Agrupar em pedaços dá as linhas de ler tudo e agrupar**, se as estatísticas do arquivo estão corretas. -/
theorem streamAgg_spec (files : Files) (hs : ∀ path bs, files path = .ok bs → StatsCorrect bs) (p : ScanPlan σ) (ks : Exprs σ κ)
    {α ρ : Schema} (as : Aggs σ α) (A : SAppend κ α ρ) (T : Nat) {d : DataFrame ρ} (hd : streamAgg files p ks as A T = some d)
    {rows : List (Row σ)} (h : ScanPlan.denote files p = .ok rows) : d.toRows = groupRows ks.evalRow as A rows := by
  unfold streamAgg at hd
  split at hd
  · rename_i hc
    split at hd
    · cases hd
    · rename_i F hF
      obtain ⟨bs, df, e1, e2, e3⟩ := feed?_denote files p hF h
      rw [e1] at hd
      simp only at hd
      split at hd
      · cases hd
      · rename_i fm hfm
        split at hd
        · cases hd
        · obtain ⟨⟨d', H⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hd
          obtain ⟨dfs, g1, g2⟩ := H [] (Acc.empty_ok ks as hc)
          obtain ⟨all, h1, h2⟩ := readBytes_chunks F.τ bs true true df e2
          obtain ⟨dfs', k1, k2⟩ := readChunksWhere_filter F.τ bs true F.keep F.p all h1 F.safe (hs _ _ e1 F.τ all h1)
          have k3 : dfs' = dfs.toArray := by
            unfold readChunksWhereBytes at k1
            rw [hfm] at k1
            simp only [bind, Except.bind] at k1
            rw [g1] at k1; cases k1; rfl
          subst k3
          show d'.toRows = _
          rw [g2, List.nil_append, e3, ← F.f_filter df.toRows, ← h2, ← k2, F.f_filter]
          rfl
  · cases hd

end
end AggStream
end Tabulean
