import Tabulean.Api.WindowKern
import Tabulean.Api.AggGroup

/-! # `first`, `last`, `n_unique`, `std`, `median`, `quantile`, `min` e `max` com `over`

Estas agregações não cabem no kernel `groupAgg`. O `group_by` as calcula por grupo, sem lista de valores
(`PerGroup`, em `Api/AggGroup.lean`), e aqui o mesmo cálculo roda sobre os números das partições:

* `std`, `mean` de inteiros, `median` e `quantile` (`momentsCol`, `Parts.quantCol`) já dão uma coluna com
  um valor por partição;
* `min` e `max` de texto e de `float32` (`Parts.bestRows`) dão a linha do melhor valor de cada partição;
* `n_unique` de inteiros de faixa pequena usa uma tabela de presença (`Parts.nUniq`);
* `first`, `last` e os outros `n_unique` (`PerGroup.run`) leem tabelas do kernel, numeradas pela ordem da primeira
  linha. A conferência de que o grupo `j` é a partição `j` é a mesma de `WinKern.over`.

Depois o valor de cada partição é copiado para as linhas dela (`Parts.spread`). -/

namespace Tabulean
namespace Parts
variable {n : Nat}

/-- Uma coluna com um valor por partição, copiada para as linhas. Texto é copiado em bytes. -/
def spread (p : Parts n) {u : DType} (vs : Column u p.ng) (h : n * 8 < USize.size) (T : Nat) : Column u n :=
  if u = .utf8 then vs.takeIx (Array.ofFn fun i : Fin n => (⟨p.g i, p.lt i⟩ : Fin p.ng)) Array.size_ofFn h T
  else vs.gatherT (fun i => ⟨p.g i, p.lt i⟩) h T

theorem get_spread (p : Parts n) {u : DType} (vs : Column u p.ng) (h : n * 8 < USize.size) (T : Nat) (i : Fin n) :
    (p.spread vs h T).get i = vs.get ⟨p.g i, p.lt i⟩ := by
  unfold spread
  split
  · rw [Column.get_takeIx, Array.getElem_ofFn]
  · rw [Column.get_gatherT]

theorem rowsOf_g (p : Parts n) (i : Fin n) : p.rowsOf (p.g i) = p.rows i := rfl

end Parts

namespace WinKern
variable {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} {n : Nat}

/-- O valor de `overF` na linha `i` é o agregado da partição dela. -/
theorem overF_at (c : Column t n) (p : Parts n) (i : Fin n) :
    ((overF f ((p.rows i).map fun r => (c.get r, r.val)))[(p.before i).length]?).join = f ((p.rows i).map fun r => (c.get r, r.val)) := by
  unfold overF
  rw [List.getElem?_replicate, ite_eq_left (by simpa using p.length_before_lt i)]; rfl

/-- Quem lê as tabelas, com a conferência de que o grupo `j` delas é a partição `j`. -/
def perTab (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) (r : GroupReader (gidCol p) f c) :
    Option (Column u n) :=
  match (gidCol p).groupAggLen T with
  | none => none
  | some g =>
    if g.ng == p.ng && allRows (n := p.ng) (fun j =>
        match firstOf g j.val with | some i => p.g i == j.val | none => false) 1 then
      some (p.spread (Column.ofFn p.ng (fun j => r.1 g j.val) p.small) h T)
    else none

theorem perTab_ok (c : Column t n) (p : Parts n) (hn : KernelFits n) (h : n * 8 < USize.size) (T : Nat) (r : GroupReader (gidCol p) f c)
    (out : Column u n) (e : perTab c p h T r = some out) (i : Fin n) : out.get i = f ((p.rows i).map fun r => (c.get r, r.val)) := by
  unfold perTab at e
  split at e
  · cases e
  rename_i g hg
  have G := groupAggLen_spec _ hn _ _ hg
  split at e
  case isFalse => cases e
  rename_i hc
  cases e
  obtain ⟨hng, hall⟩ := Bool.and_eq_true_iff.mp hc
  have hj : p.g i < (grp (gidCol p)).length := by rw [← G.ng, beq_iff_eq.mp hng]; exact p.lt i
  have hfirst : p.g (grp (gidCol p))[p.g i].1 = p.g i := by
    have := allRows_spec _ _ hall ⟨p.g i, p.lt i⟩
    simp only [firstOf_eq G hn.2 _ hj] at this
    exact beq_iff_eq.mp this
  have hrows : (grp (gidCol p))[p.g i].2 = p.rows i := by rw [grp_gidCol, hfirst]; rfl
  rw [p.get_spread, Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id, id, r.2 g ⟨_, _, G⟩ _ hj]
  unfold grpVals
  rw [hrows]

/-- O que `PerGroup.run` precisa, para os números das partições. `parts` só serve a `std` e aos quantis, que
não passam por aqui. -/
def ctx (p : Parts n) (hn : KernelFits n) (T : Nat) : GroupCtx (gidCol p) where
  last := Thunk.mk fun _ => lastTab (gidCol p) hn T
  parts := Thunk.mk fun _ => none

def perRun {t : DType} (c : Unit → Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) {u : DType}
    {f : List (Option t.Val × Nat) → Option u.Val} (pg : PerGroup f) : Option (Column u n) :=
  if hn : KernelFits n then
    let T := tasks n T
    match pg with
    | .moments sd conv _ => some (p.spread (momentsCol p sd (conv.run h (c ())) h T) h T)
    | .quant q m conv _ => (p.quantCol q m (conv.run h (c ())) h hn.2 T).map fun r => p.spread r.1 h T
    | .best mx _ =>
      let c := c ()
      let m := p.bestRows c mx h T
      some (p.spread (Column.ofFn p.ng (fun j => bestVal c (m.get j)) p.small) h T)
    | .nUnique =>
      let c := c ()
      match (Parts.ofCol? c h T).bind (p.nUniq c · h T) with
      | some r => some (p.spread (Column.ofFnDense p.ng (fun j => (r.1.get j).toInt64) p.small) h T)
      | none => (PerGroup.nUnique.run (gidCol p) hn h (ctx p hn T) T c).bind (perTab c p h T)
    | pg =>
      let c := c ()
      (pg.run (gidCol p) hn h (ctx p hn T) T c).bind (perTab c p h T)
  else none

theorem perRun_ok {t : DType} (c : Unit → Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) {u : DType}
    {f : List (Option t.Val × Nat) → Option u.Val} (pg : PerGroup f) (out : Column u n) (e : perRun c p h T pg = some out) (i : Fin n) :
    out.get i = f ((p.rows i).map fun r => ((c ()).get r, r.val)) := by
  unfold perRun at e
  split at e
  case isFalse => cases e
  rename_i hn
  simp only at e
  split at e
  · rename_i f sd tf conv hf
    cases e
    rw [p.get_spread, momentsCol_eq p sd _ h hn.2, hf]
    exact congrArg (cond sd stdL meanL) (filterMap_toF conv h (c ()) _)
  · rename_i f q m tf conv hf
    obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [p.get_spread, r.2, hf]
    exact congrArg (Quant.quantL q m) (filterMap_toF conv h (c ()) _)
  · rename_i f mx hf
    cases e
    rw [p.get_spread, Column.get_ofFn, show t.canon = id from funext t.canon_id, Option.map_id, id, p.bestRows_eq _ hn.2, hf]
    refine congrArg (GAgg.best (betterOf t mx) none) ?_
    rw [List.filterMap_map]; rfl
  · split at e
    · rename_i r _
      cases e
      rw [p.get_spread, Column.get_ofFnDense, show DType.canon .int64 = id from funext (DType.canon_id .int64), id, r.2]
      show _ = some (Int64.ofNat (distinct (((p.rows i).map fun r => ((c ()).get r, r.val)).map (·.1))).length)
      rw [List.map_map]; rfl
    · obtain ⟨r, _, e⟩ := Option.bind_eq_some_iff.mp e
      exact perTab_ok _ _ hn _ _ _ _ e i
  · obtain ⟨r, _, e⟩ := Option.bind_eq_some_iff.mp e
    exact perTab_ok _ _ hn _ _ _ _ e i

/-- O cálculo por grupo, repetido na partição. -/
def overPer (pg : PerGroup f) : WinKern (overF f) where
  run c p h T := perRun c p h T pg
  ok c p h T out e i := (perRun_ok c p h T pg out e i).trans (overF_at _ _ _).symm

end WinKern

/-- O kernel de uma agregação com `over`, se houver um. -/
def AggExpr.winKern {σ : Schema} {u : DType} (a : AggExpr σ u) : Option (WinKern (WinKern.overF a.f)) :=
  match a.kern with
  | some k => some (.over k)
  | none => a.group.map .overPer

end Tabulean
