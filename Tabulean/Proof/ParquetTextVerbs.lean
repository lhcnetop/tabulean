import Tabulean.Proof.ParquetTextExpr
import Tabulean.Api.JoinWith
import Tabulean.Api.WindowScan
import Tabulean.Api.TopK
import Tabulean.Api.Unpivot
import Tabulean.Api.Lazy
import Tabulean.Api.Syntax

/-! # Textos dos verbos da API

Os verbos (`select`, `with_columns`, `filter`, `sort`, `join`, `group_by`, janelas, planos preguiçosos…) dão colunas de
texto bem formadas a partir de colunas bem formadas (`DfWF`). Com `read_write_wf`, o resultado volta do Parquet com as
mesmas linhas.

As operações que mudam o schema vêm de instâncias (`Upsert`, `Project`, `SAppend`…). As classes `…WF` dizem que a
instância não mexe nos buffers, e a resolução de instâncias as encontra junto com as originais. -/

namespace Tabulean.Parquet
open Tabulean.IO

/-! ## Operações sobre o schema -/

class Upsert1WF {σ : Schema} {nm : String} {t : DType} {ρ : Schema} (U : Upsert1 σ nm t ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {c : Column t n}, EachCol ColWF cs → ColWF t n c → EachCol ColWF (U.cols cs c)

instance {nm : String} {t u : DType} {σ : Schema} : Upsert1WF (Upsert1.replace (nm := nm) (t := t) (u := u) (σ := σ)) where
  wf {_ cs _} h hc := by cases cs; exact ⟨hc, h.2⟩

instance {nm k : String} {t u : DType} {σ ρ : Schema} {U : Upsert1 σ nm t ρ} [W : Upsert1WF U] : Upsert1WF (Upsert1.skip (k := k) (u := u) (U := U)) where
  wf {_ cs _} h hc := by cases cs; exact ⟨h.1, W.wf h.2 hc⟩

instance {nm : String} {t : DType} : Upsert1WF (Upsert1.nil (nm := nm) (t := t)) where
  wf {_ cs _} _ hc := by cases cs; exact ⟨hc, trivial⟩

open Lean Upsert1.Passos in
/-- O mesmo para as instâncias de vários passos (`upsert1_passos`, em `Api/Schema.lean`). -/
local macro "upsert1WF_passos " m:num : command => do
  let mut cs : Array Command := #[]
  for j in List.range m.getNat do
    if j > 0 then
      let T ← `(Upsert1 $(← lista j (← `((nm, u) :: σ))) nm t $(← lista j (← `((nm, t) :: σ))))
      cs := cs.push (← `(instance {nm $(nomes "k" j)* : String} {t u $(nomes "u" j)* : DType} {σ : Schema} :
        Upsert1WF ($(nome "replace" (j + 1)) : $T) := (inferInstance : Upsert1WF ($(← pula j (← `(Upsert1.replace))) : $T))))
  for j in [2, 4, 8, 16] do
    let T ← `(Upsert1 $(← lista j (← `(σ))) nm t $(← lista j (← `(ρ))))
    cs := cs.push (← `(instance {nm $(nomes "k" j)* : String} {t $(nomes "u" j)* : DType} {σ ρ : Schema} {U : Upsert1 σ nm t ρ} [Upsert1WF U] :
      Upsert1WF ($(nome "skip" j) (U := U) : $T) := (inferInstance : Upsert1WF ($(← pula j (← `(U))) : $T))))
  return ⟨mkNullNode cs⟩

upsert1WF_passos 16

class UpsertWF {σ τ ρ : Schema} (U : Upsert σ τ ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n}, EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (U.cols cs ds)

instance {σ : Schema} : UpsertWF (Upsert.nil (σ := σ)) where
  wf h _ := h

instance {σ σ₁ τ ρ : Schema} {nm : String} {t : DType} {U₁ : Upsert1 σ nm t σ₁} {U : Upsert σ₁ τ ρ} [W₁ : Upsert1WF U₁] [W : UpsertWF U] :
    UpsertWF (Upsert.cons (U₁ := U₁) (U := U)) where
  wf {_ _ ds} h hd := by cases ds; exact W.wf (W₁.wf h hd.1) hd.2

class RenameWF {σ : Schema} {old new : String} {ρ : Schema} (R : Rename σ old new ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (R.cols cs)

instance {old new : String} {t : DType} {σ : Schema} : RenameWF (Rename.head (old := old) (new := new) (t := t) (σ := σ)) where
  wf {_ cs} h := by cases cs; exact h

instance {old new k : String} {u : DType} {σ ρ : Schema} {R : Rename σ old new ρ} [W : RenameWF R] : RenameWF (Rename.tail (k := k) (u := u) (R := R)) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

class DropColWF {σ : Schema} {nm : String} {ρ : Schema} (D : DropCol σ nm ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

instance {nm : String} {t : DType} {σ : Schema} : DropColWF (DropCol.head (nm := nm) (t := t) (σ := σ)) where
  wf {_ cs} h := by cases cs; exact h.2

instance {nm k : String} {u : DType} {σ ρ : Schema} {D : DropCol σ nm ρ} [W : DropColWF D] : DropColWF (DropCol.tail (k := k) (u := u) (D := D)) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

class DropColsWF {σ : Schema} {nms : List String} {ρ : Schema} (D : DropCols σ nms ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

instance {σ : Schema} : DropColsWF (DropCols.nil (σ := σ)) where
  wf h := h

instance {σ σ₁ ρ : Schema} {nm : String} {nms : List String} {D : DropCol σ nm σ₁} {Ds : DropCols σ₁ nms ρ} [W : DropColWF D] [Ws : DropColsWF Ds] :
    DropColsWF (DropCols.cons (D := D) (Ds := Ds)) where
  wf h := Ws.wf (W.wf h)

class DropOnWF {τ : Schema} {K : Type} {on : K} {τ₁ : Schema} (D : DropOn τ on τ₁) : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

instance {τ τ₁ : Schema} {on : String} {D : DropCol τ on τ₁} [W : DropColWF D] : DropOnWF (DropOn.one (D := D)) := ⟨W.wf⟩
instance {τ τ₁ : Schema} {on : List String} {D : DropCols τ on τ₁} [W : DropColsWF D] : DropOnWF (DropOn.many (D := D)) := ⟨W.wf⟩
instance {τ τ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} {D : DropOn τ b τ₁} [W : DropOnWF D] : DropOnWF (DropOn.leftRight (a := a) (D := D)) := ⟨W.wf⟩

class ProjectWF {σ : Schema} {ks : List String} {κ : Schema} (P : Project σ ks κ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (P.cols cs)

instance {σ : Schema} : ProjectWF (Project.nil (σ := σ)) where
  wf _ := trivial

instance {σ κ : Schema} {k : String} {ks : List String} {t : DType} {h : HasIdx σ k t} {P : Project σ ks κ} [W : ProjectWF P] :
    ProjectWF (Project.cons (h := h) (P := P)) where
  wf hc := ⟨colWF_getIdx _ hc, W.wf hc⟩

class SAppendWF {σ τ ρ : Schema} (A : SAppend σ τ ρ) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n}, EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (A.cols cs ds)

instance {τ : Schema} : SAppendWF (SAppend.nil (τ := τ)) where
  wf _ h := h

instance {p : String × DType} {σ τ ρ : Schema} {A : SAppend σ τ ρ} [W : SAppendWF A] : SAppendWF (SAppend.cons (p := p) (A := A)) where
  wf {_ cs _} h hd := by cases cs; exact ⟨h.1, W.wf h.2 hd⟩

class SuffixedWF {σ τ τ' : Schema} (S : Suffixed σ τ τ') : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (S.cols cs)

instance {σ : Schema} : SuffixedWF (Suffixed.nil (σ := σ)) where
  wf h := h

instance {σ τ τ' : Schema} {nm nm' : String} {t u : DType} {i : HasIdx σ nm u} {r : RightName nm nm'} {S : Suffixed σ τ τ'} [W : SuffixedWF S] :
    SuffixedWF (@Suffixed.clash σ τ τ' nm nm' t u i r S) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

instance {σ τ τ' : Schema} {nm : String} {t : DType} {S : Suffixed σ τ τ'} [W : SuffixedWF S] : SuffixedWF (Suffixed.keep (nm := nm) (t := t) (S := S)) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

/-! ## Verbos de um dataframe -/

section
variable {σ : Schema} {df : DataFrame σ}

theorem dfWF_select (hd : DfWF df) {τ : Schema} {es : Exprs σ τ} (h : ExprsWF es) (threads : Nat := 16) : DfWF (df.select es threads) :=
  colsWF_evalColsT hd threads h

theorem dfWF_withColumns (hd : DfWF df) {τ ρ : Schema} {es : Exprs σ τ} (h : ExprsWF es) (threads : Nat := 16) [U : Upsert σ τ ρ] [W : UpsertWF U] :
    DfWF (df.withColumns es threads) := W.wf hd (colsWF_evalColsT hd threads h)

theorem dfWF_filterE (hd : DfWF df) (e : Expr σ .bool) (threads : Nat) : DfWF (df.filterE e threads) := dfWF_keepBits hd ..

theorem dfWF_slice (hd : DfWF df) (offset len : Nat) : DfWF (df.slice offset len) := dfWF_takeRange hd ..
theorem dfWF_head' (hd : DfWF df) (k : Nat) : DfWF (df.head' k) := dfWF_slice hd ..
theorem dfWF_tail (hd : DfWF df) (k : Nat) : DfWF (df.tail k) := dfWF_slice hd ..

theorem dfWF_sort (hd : DfWF df) (ks : List (DataFrame.SortKey σ)) (threads : Nat) : DfWF (df.sort ks threads) := by
  unfold DataFrame.sort
  simp only
  generalize (if df.nrows < 65536 then 1 else threads) = T
  split
  · exact hd
  split
  · split
    · exact dfWF_takeFn hd ..
    · exact dfWF_take ..
  · exact dfWF_take ..

theorem dfWF_sortHead (hd : DfWF df) (ks : List (DataFrame.SortKey σ)) (k threads : Nat) : DfWF (df.sortHead ks k threads) := by
  unfold DataFrame.sortHead
  split
  · exact dfWF_head' hd _
  · split
    · split
      · simp only; split
        · exact dfWF_head' (dfWF_sort (dfWF_filterE hd ..) ..) _
        · exact dfWF_head' (dfWF_sort hd ..) _
      · exact dfWF_head' (dfWF_sort hd ..) _
    · exact dfWF_head' (dfWF_sort hd ..) _

theorem dfWF_topK (hd : DfWF df) (k : Nat) (ks : List (DataFrame.TopKey σ)) (threads : Nat) : DfWF (df.topK k ks threads) := dfWF_sortHead hd ..
theorem dfWF_bottomK (hd : DfWF df) (k : Nat) (ks : List (DataFrame.TopKey σ)) (threads : Nat) : DfWF (df.bottomK k ks threads) := dfWF_sortHead hd ..

theorem dfWF_rename (hd : DfWF df) (old new : String) {ρ : Schema} [R : Rename σ old new ρ] [W : RenameWF R] : DfWF (df.rename old new) := W.wf hd

theorem dfWF_drop (hd : DfWF df) (nm : String) {ρ : Schema} [D : DropCol σ nm ρ] [W : DropColWF D] : DfWF (df.drop nm) := W.wf hd

theorem dfWF_dropMany (hd : DfWF df) (nms : List String) {ρ : Schema} [D : DropCols σ nms ρ] [W : DropColsWF D] : DfWF (df.dropMany nms) := W.wf hd

theorem dfWF_selectCols (hd : DfWF df) (ks : List String) {κ : Schema} [P : Project σ ks κ] [W : ProjectWF P] : DfWF (df.selectCols ks) := W.wf hd

theorem dfWF_dropNulls (hd : DfWF df) : DfWF df.dropNulls := dfWF_filterSel hd ..

theorem dfWF_dropNullsIn (hd : DfWF df) (ks : List String) {κ : Schema} [P : Project σ ks κ] : DfWF (df.dropNullsIn ks) := dfWF_filterSel hd ..

theorem dfWF_withRowIndex (hd : DfWF df) (name : String) (offset : Nat) (h) : DfWF (df.withRowIndex name offset h) := ⟨trivial, hd⟩

theorem dfWF_uniqueT (hd : DfWF df) (T : Nat) : DfWF (df.uniqueT T) := by
  unfold DataFrame.uniqueT
  split
  · exact dfWF_takeArr hd ..
  · exact dfWF_ofRows _

theorem dfWF_unique (hd : DfWF df) : DfWF df.unique := dfWF_uniqueT hd 16

end

/-! ## Repetir linhas -/

theorem colWF_repeatEach {t : DType} {n : Nat} {c : Column t n} (hc : ColWF t n c) (r : Nat) (h : n * r * 8 < USize.size) (T : Nat) :
    ColWF t (n * r) (c.repeatEach r h T) := by
  cases t <;> try exact trivial
  refine take_wf hc _ _ h T _ fun d j hj => ?_
  obtain ⟨cd, cv⟩ := c
  cases cv with
  | none => rfl
  | some b => simpa [Column.validAt, Bitmap.get_gather] using hj

theorem colsWF_repeatEach {n : Nat} (r : Nat) (h : n * r * 8 < USize.size) (T : Nat) : ∀ {σ : Schema} {cs : Cols σ n},
    EachCol ColWF cs → EachCol ColWF (cs.repeatEach r h T)
  | [], .nil, _ => by unfold Cols.repeatEach; trivial
  | _ :: _, .cons _ c rest, hc => by
    rw [Cols.repeatEach.eq_def]
    simp only
    split <;> exact ⟨colWF_repeatEach hc.1 r h _, colsWF_repeatEach r h T hc.2⟩

theorem colsWF_tileOnce {σ : Schema} {n : Nat} {cs : Cols σ n} (hc : EachCol ColWF cs) (k : Nat) (h : k * n * 8 < USize.size) (par : Bool) :
    EachCol ColWF (cs.tileOnce k h par) :=
  colsWF_cat _ _ fun p hp => by rw [(List.mem_replicate.1 hp).2]; exact hc

theorem colsWF_tile {σ : Schema} {n : Nat} {cs : Cols σ n} (hc : EachCol ColWF cs) (k : Nat) (h : k * n * 8 < USize.size) (par : Bool) :
    EachCol ColWF (cs.tile k h par) := by
  unfold Cols.tile
  simp only
  split
  · exact colsWF_tileOnce hc ..
  · refine colsWF_cat _ _ fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · rw [(List.mem_replicate.1 hp).2]; exact colsWF_tileOnce hc ..
    · rw [List.mem_singleton.1 hp]; exact colsWF_tileOnce hc ..

/-! ## `unpivot` -/

class UnpivotOnWF {σ : Schema} {on : List String} {u : DType} (U : UnpivotOn σ on u) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → ∀ c ∈ U.cols cs, ColWF u n c.2

instance {σ : Schema} {k : String} {u : DType} [H : HasIdx σ k u] : UnpivotOnWF (UnpivotOn.one (H := H)) where
  wf h c hc := by rw [List.mem_singleton.1 hc]; exact colWF_getIdx _ h

instance {σ : Schema} {k k' : String} {ks : List String} {u : DType} [H : HasIdx σ k u] [U : UnpivotOn σ (k' :: ks) u] [W : UnpivotOnWF U] :
    UnpivotOnWF (UnpivotOn.cons (H := H) (U := U)) where
  wf h c hc := by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact colWF_getIdx _ h
    · exact W.wf h c hc

theorem colWF_constText (s : String) (n : Nat) (h : n * 8 < USize.size) (T : Nat) : ColWF .utf8 n (Column.constText s n h T) := by
  have key : ∀ (m : Nat) (e : m = n) (c : Column .utf8 m), ColWF .utf8 m c → ColWF .utf8 n (e ▸ c) := by intro m e c hc; subst e; exact hc
  exact key _ _ _ (colWF_repeatEach (colWF_ofFnDense _ _) ..)

theorem dfWF_unpivot {σ κ ρ : Schema} {u : DType} {df : DataFrame σ} (hd : DfWF df) (on index : List String) (variableName valueName : String) [P : Project σ index κ]
    [U : UnpivotOn σ on u] [S : SAppend κ [(variableName, .utf8), (valueName, u)] ρ] [WP : ProjectWF P] [WU : UnpivotOnWF U] [WS : SAppendWF S] (h : ρ.Distinct) :
    DfWF (df.unpivot on index variableName valueName h) := by
  have hp : ∀ (s : String) (n : Nat) (h : n * 8 < USize.size), ∀ p ∈ Column.constPieces s n h, ColWF .utf8 p.1 p.2 := by
    intro s n h p hp
    rcases List.mem_append.1 hp with hp | hp
    · rw [(List.mem_replicate.1 hp).2]
      exact colWF_constText s (min 1024 n) (by omega) 1
    · rw [List.mem_singleton.1 hp]
      exact colWF_constText s (n % min 1024 n) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mod_le ..)) h) 1
  have hu := WU.wf hd
  unfold DataFrame.unpivot
  simp only
  generalize U.cols df.cols = cs at hu
  split
  · rename_i c
    exact WS.wf (WP.wf hd) ⟨colWF_cat _ (hp _ _ _), hu c (by simp), trivial⟩
  · have e : ∀ (m : Nat) (h : m * 8 < USize.size) (par : Bool), EachCol ColWF (Cols.unpivotCat (S := S) cs (P.cols df.cols) df.small m h par) := by
      intro m h par
      have k1 : EachCol ColWF (Cols.cat (cs.map fun _ => ⟨df.nrows, P.cols df.cols⟩) m h par) := colsWF_cat h par fun p hq => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact WP.wf hd
      have k2 : ColWF .utf8 m (Column.cat (cs.flatMap fun c => Column.constPieces c.1 df.nrows df.small) m h) := colWF_cat h fun p hq => by
        obtain ⟨c, _, hq⟩ := List.mem_flatMap.1 hq; exact hp _ _ _ p hq
      have k3 : ColWF u m (Column.cat (cs.map fun c => ⟨df.nrows, c.2⟩) m h) := colWF_cat h fun p hq => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq; exact hu c hc
      have k4 : ∀ (x : Column .utf8 m) (y : Column u m), ColWF .utf8 m x → ColWF u m y →
          EachCol ColWF (Cols.cons variableName x (.cons valueName y .nil)) := fun _ _ a b => ⟨a, b, trivial⟩
      have k := WS.wf k1 (k4 _ _ k2 k3)
      unfold Cols.unpivotCat
      split <;> exact k
    exact e ..

/-! ## Junções -/

section
variable {σ τ : Schema} {df : DataFrame σ} {other : DataFrame τ}

theorem dfWF_joinOne (hd : DfWF df) {τ' ρ : Schema} {nr : Nat} {right : Cols τ' nr} (hr : EachCol ColWF right) (b : Buf UInt32 df.nrows) (keep : Bool) (T : Nat)
    [A : SAppend σ τ' ρ] [WA : SAppendWF A] : DfWF (df.joinOne right b keep T) := by
  unfold DataFrame.joinOne
  simp only
  have h := WA.wf hd (colsWF_takeLook b (Chain.allT (fun j => (b.get j - 1).toNat < nr) T) df.small T hr)
  split
  · exact h
  · unfold DataFrame.innerOne
    simp only
    repeat' split
    all_goals first
      | exact WA.wf (colsWF_takeFn _ _ _ hd) (colsWF_takeFn _ _ _ hr)
      | exact dfWF_filterSel (df := ⟨_, _, _⟩) h ..

theorem dfWF_join (hd : DfWF df) (ho : DfWF other) {τ₁ τ' ρ : Schema} {K : Type} (on : K) (how : JoinHow) [J : JoinOn σ τ on] [D : DropOn τ on τ₁]
    [S : Suffixed σ τ₁ τ'] [A : SAppend σ τ' ρ] [WD : DropOnWF D] [WS : SuffixedWF S] [WA : SAppendWF A] (h : ρ.Distinct) : DfWF (df.join other on how h) := by
  unfold DataFrame.join DataFrame.joinT
  simp only
  split
  · split
    · exact dfWF_joinOne hd (WS.wf (WD.wf ho)) ..
    cases how
    · simp only
      split
      · exact WA.wf (colsWF_takeIx hd ..) (colsWF_takeIx (WS.wf (WD.wf ho)) ..)
      · exact dfWF_ofRows _
    · simp only
      split
      · exact WA.wf (colsWF_takeIx hd ..) (colsWF_takeOpt _ _ _ _ (WS.wf (WD.wf ho)))
      · exact dfWF_ofRows _
  · exact dfWF_ofRows _

theorem dfWF_fullJoinT (hd : DfWF df) (ho : DfWF other) {τ' ρ : Schema} {K : Type} (on : K) (T : Nat) [J : JoinOn σ τ on] [S : Suffixed σ τ τ']
    [A : SAppend σ τ' ρ] [WS : SuffixedWF S] [WA : SAppendWF A] : DfWF (df.fullJoinT other on T) := by
  unfold DataFrame.fullJoinT
  simp only
  split
  · split
    · exact WA.wf (colsWF_takeOpt _ _ _ _ hd) (WS.wf (colsWF_takeOpt _ _ _ _ ho))
    · exact dfWF_ofRows _
  · exact dfWF_ofRows _

theorem dfWF_crossJoinT (hd : DfWF df) (ho : DfWF other) {τ' ρ : Schema} (T : Nat) [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] [WS : SuffixedWF S]
    [WA : SAppendWF A] : DfWF (df.crossJoinT other T) := by
  unfold DataFrame.crossJoinT
  simp only
  split
  · exact WA.wf (colsWF_repeatEach _ _ _ hd) (WS.wf (colsWF_tile ho ..))
  · exact dfWF_ofRows _

theorem dfWF_fullJoin (hd : DfWF df) (ho : DfWF other) {τ' ρ : Schema} {K : Type} (on : K) [J : JoinOn σ τ on] [S : Suffixed σ τ τ']
    [A : SAppend σ τ' ρ] [WS : SuffixedWF S] [WA : SAppendWF A] (h : ρ.Distinct) : DfWF (df.fullJoin other on h) := dfWF_fullJoinT hd ho on 16

theorem dfWF_crossJoin (hd : DfWF df) (ho : DfWF other) {τ' ρ : Schema} [S : Suffixed σ τ τ'] [A : SAppend σ τ' ρ] [WS : SuffixedWF S]
    [WA : SAppendWF A] (h : ρ.Distinct) : DfWF (df.crossJoin other h) := dfWF_crossJoinT hd ho 16

theorem dfWF_semiAnti (hd : DfWF df) {K : Type} (on : K) (keep : Bool) (T : Nat) [J : JoinOn σ τ on] : DfWF (df.semiAntiRows other on keep T) := by
  unfold DataFrame.semiAntiRows
  split
  · exact colsWF_takeIx hd ..
  · exact dfWF_filter ..

theorem dfWF_semiJoin (hd : DfWF df) {K : Type} (on : K) (nullsEqual : Bool) [J : JoinOnNulls σ τ on nullsEqual] :
    DfWF (df.semiJoin other on nullsEqual) := dfWF_semiAnti (J := J.toOn) hd ..
theorem dfWF_antiJoin (hd : DfWF df) {K : Type} (on : K) (nullsEqual : Bool) [J : JoinOnNulls σ τ on nullsEqual] :
    DfWF (df.antiJoin other on nullsEqual) := dfWF_semiAnti (J := J.toOn) hd ..
end

/-! ## `joinWith` -/

class DropLeftWF {σ : Schema} {K : Type} {on : K} {σ₁ : Schema} (D : DropLeft σ on σ₁) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (D.cols cs)

instance {σ σ₁ : Schema} {on : String} {D : DropCol σ on σ₁} [W : DropColWF D] : DropLeftWF (DropLeft.one (D := D)) := ⟨W.wf⟩
instance {σ σ₁ : Schema} {on : List String} {D : DropCols σ on σ₁} [W : DropColsWF D] : DropLeftWF (DropLeft.many (D := D)) := ⟨W.wf⟩
instance {σ σ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} {D : DropLeft σ a σ₁} [W : DropLeftWF D] : DropLeftWF (DropLeft.leftRight (b := b) (D := D)) := ⟨W.wf⟩

class SuffixedByWF {σ τ : Schema} {suffix : String} {τ' : Schema} (S : SuffixedBy σ τ suffix τ') : Prop where
  wf : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (S.cols cs)

instance {σ : Schema} {suffix : String} : SuffixedByWF (SuffixedBy.nil (σ := σ) (suffix := suffix)) where
  wf h := h

instance {σ τ τ' : Schema} {nm nm' suffix : String} {t u : DType} {i : HasIdx σ nm u} {r : SuffixName nm suffix nm'} {S : SuffixedBy σ τ suffix τ'}
    [W : SuffixedByWF S] : SuffixedByWF (@SuffixedBy.clash σ τ τ' nm nm' suffix t u i r S) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

instance {σ τ τ' : Schema} {nm suffix : String} {t : DType} {S : SuffixedBy σ τ suffix τ'} [W : SuffixedByWF S] :
    SuffixedByWF (SuffixedBy.keep (nm := nm) (t := t) (S := S)) where
  wf {_ cs} h := by cases cs; exact ⟨h.1, W.wf h.2⟩

theorem colWF_orElse {t : DType} {n : Nat} {a b : Column t n} (ha : ColWF t n a) (h : n * 8 < USize.size) : ColWF t n (a.orElse b h) := by
  unfold Column.orElse
  split
  · exact ha
  · exact colWF_pickCol ..

theorem colsWF_setIdx {n : Nat} {t : DType} {c : Column t n} (hc : ColWF t n c) : ∀ {σ : Schema} {cs : Cols σ n} (ix : Idx σ t), EachCol ColWF cs →
    EachCol ColWF (cs.setIdx ix c)
  | _ :: _, .cons _ _ _, .here, h => ⟨hc, h.2⟩
  | _ :: _, .cons _ _ _, .there ix, h => ⟨h.1, colsWF_setIdx hc ix h.2⟩

class CoalesceOnWF {σ τ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} (C : CoalesceOn σ τ a b) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n} (h), EachCol ColWF cs → EachCol ColWF (C.cols cs ds h)

instance {σ τ : Schema} {a b : String} {t : DType} {hl : HasIdx σ a t} {hr : HasIdx τ b t} : CoalesceOnWF (CoalesceOn.one (hl := hl) (hr := hr)) where
  wf h hc := colsWF_setIdx (colWF_orElse (colWF_getIdx _ hc) h) _ hc

instance {σ τ : Schema} : CoalesceOnWF (CoalesceOn.nil (σ := σ) (τ := τ)) where
  wf _ hc := hc

instance {σ τ : Schema} {a b : String} {as bs : List String} {C : CoalesceOn σ τ a b} {Cs : CoalesceOn σ τ as bs} [W : CoalesceOnWF C] [Ws : CoalesceOnWF Cs] :
    CoalesceOnWF (CoalesceOn.cons (C := C) (Cs := Cs)) where
  wf h hc := Ws.wf h (W.wf h hc)

class CoalesceKeysWF {σ τ : Schema} {K : Type} {on : K} (C : CoalesceKeys σ τ on) : Prop where
  wf : ∀ {n : Nat} {cs : Cols σ n} {ds : Cols τ n} (h), EachCol ColWF cs → EachCol ColWF (C.cols cs ds h)

instance {σ τ : Schema} {on : String} {C : CoalesceOn σ τ on on} [W : CoalesceOnWF C] : CoalesceKeysWF (CoalesceKeys.one (C := C)) := ⟨W.wf⟩
instance {σ τ : Schema} {on : List String} {C : CoalesceOn σ τ on on} [W : CoalesceOnWF C] : CoalesceKeysWF (CoalesceKeys.many (C := C)) := ⟨W.wf⟩
instance {σ τ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} {C : CoalesceOn σ τ a b} [W : CoalesceOnWF C] :
    CoalesceKeysWF (CoalesceKeys.leftRight (C := C)) := ⟨W.wf⟩

class JoinShapeWF {σ τ : Schema} {K : Type} {on : K} {how : JoinStrategy} {co : Option Bool} {suffix : String} {ρ : Schema}
    (O : JoinShape σ τ on how co suffix ρ) : Prop where
  left : ∀ {n : Nat} {cs : Cols σ n}, EachCol ColWF cs → EachCol ColWF (O.left cs)
  right : ∀ {n : Nat} {cs : Cols τ n}, EachCol ColWF cs → EachCol ColWF (O.right cs)
  cols : ∀ {n : Nat} {cs : Cols O.σ₁ n} {ds : Cols O.τ₁ n} (h), EachCol ColWF cs → EachCol ColWF ds → EachCol ColWF (O.cols cs ds h)

section
variable {σ τ σ₁ τ₁ τ' ρ : Schema} {K : Type} {on : K} {suffix : String} {how : JoinStrategy} {co : Option Bool}

instance {S : SuffixedBy σ τ suffix τ'} {A : SAppend σ τ' ρ} [WS : SuffixedByWF S] [WA : SAppendWF A] :
    JoinShapeWF (JoinShape.both (on := on) (S := S) (A := A) how co) := ⟨id, WS.wf, fun _ => WA.wf⟩

instance {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [WD : DropOnWF D] [WS : SuffixedByWF S] [WA : SAppendWF A] :
    JoinShapeWF (JoinShape.keepLeft (D := D) (S := S) (A := A) how co) := ⟨id, fun h => WS.wf (WD.wf h), fun _ => WA.wf⟩

instance {D : DropLeft σ on σ₁} {S : SuffixedBy σ₁ τ suffix τ'} {A : SAppend σ₁ τ' ρ} [WD : DropLeftWF D] [WS : SuffixedByWF S] [WA : SAppendWF A] :
    JoinShapeWF (JoinShape.keepRight (D := D) (S := S) (A := A) how co) := ⟨WD.wf, WS.wf, fun _ => WA.wf⟩

instance {C : CoalesceKeys σ τ on} {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [WC : CoalesceKeysWF C] [WD : DropOnWF D]
    [WS : SuffixedByWF S] [WA : SAppendWF A] : JoinShapeWF (JoinShape.merged (C := C) (D := D) (S := S) (A := A) how co) :=
  ⟨id, id, fun h hc hd => WA.wf (WC.wf h hc) (WS.wf (WD.wf hd))⟩

instance {S : SuffixedBy σ τ suffix τ'} {A : SAppend σ τ' ρ} [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.both' : JoinShape σ τ on how (some false) suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.both ..))
instance {S : SuffixedBy σ τ suffix τ'} {A : SAppend σ τ' ρ} [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.full : JoinShape σ τ on .full none suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.both ..))
instance {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [DropOnWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.inner : JoinShape σ τ on .inner none suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepLeft ..))
instance {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [DropOnWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.inner' : JoinShape σ τ on .inner (some true) suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepLeft ..))
instance {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [DropOnWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.left_ : JoinShape σ τ on .left none suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepLeft ..))
instance {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [DropOnWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.left' : JoinShape σ τ on .left (some true) suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepLeft ..))
instance {D : DropLeft σ on σ₁} {S : SuffixedBy σ₁ τ suffix τ'} {A : SAppend σ₁ τ' ρ} [DropLeftWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.right_ : JoinShape σ τ on .right none suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepRight ..))
instance {D : DropLeft σ on σ₁} {S : SuffixedBy σ₁ τ suffix τ'} {A : SAppend σ₁ τ' ρ} [DropLeftWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.right' : JoinShape σ τ on .right (some true) suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.keepRight ..))
instance {C : CoalesceKeys σ τ on} {D : DropOn τ on τ₁} {S : SuffixedBy σ τ₁ suffix τ'} {A : SAppend σ τ' ρ} [CoalesceKeysWF C] [DropOnWF D] [SuffixedByWF S] [SAppendWF A] :
    JoinShapeWF (JoinShape.full' : JoinShape σ τ on .full (some true) suffix ρ) := inferInstanceAs (JoinShapeWF (JoinShape.merged ..))

theorem dfWF_joinWithT {df : DataFrame σ} {other : DataFrame τ} (hd : DfWF df) (ho : DfWF other) (on : K) (how : JoinStrategy) (suffix : String)
    (nullsEqual : Bool) (co : Option Bool) (T : Nat) [J : JoinCols σ τ on] [O : JoinShape σ τ on how co suffix ρ] [W : JoinShapeWF O] :
    DfWF (df.joinWithT (ρ := ρ) other on how suffix nullsEqual co T) := by
  unfold DataFrame.joinWithT
  simp only
  split
  · cases how <;> simp only <;> split <;> first
      | exact dfWF_ofRows _
      | exact W.cols _ (colsWF_takeIx (W.left hd) ..) (colsWF_takeIx (W.right ho) ..)
      | exact W.cols _ (colsWF_takeIx (W.left hd) ..) (colsWF_takeOpt _ _ _ _ (W.right ho))
      | exact W.cols _ (colsWF_takeOpt _ _ _ _ (W.left hd)) (colsWF_takeIx (W.right ho) ..)
      | exact W.cols _ (colsWF_takeOpt _ _ _ _ (W.left hd)) (colsWF_takeOpt _ _ _ _ (W.right ho))
  · exact dfWF_ofRows _

/-- **`joinWith`**, com qualquer combinação de opções. -/
theorem dfWF_joinWith {df : DataFrame σ} {other : DataFrame τ} (hd : DfWF df) (ho : DfWF other) (on : K) (how : JoinStrategy) (suffix : String)
    (nullsEqual : Bool) (co : Option Bool) [J : JoinCols σ τ on] [O : JoinShape σ τ on how co suffix ρ] [W : JoinShapeWF O] (h : ρ.Distinct) :
    DfWF (df.joinWith other on how suffix nullsEqual co h) := dfWF_joinWithT hd ho on how suffix nullsEqual co 16

end

/-! ## `group_by` -/

section
variable {σ κ α ρ : Schema}

theorem colsWF_pick {m n : Nat} (ix : Fin m → Fin n) (h : m * 8 < USize.size) : ∀ {κ : Schema} (cs : Cols κ n), EachCol ColWF (cs.pick ix h)
  | [], .nil => trivial
  | _ :: _, .cons _ _ rest => ⟨colWF_ofFn _ h, colsWF_pick ix h rest⟩

/-- Em `pickB`, o texto só é copiado em bytes depois de conferido, então nada se pede da coluna que entra. -/
theorem colWF_pickB {t : DType} {m n : Nat} (c : Column t n) (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) : ColWF t m (c.pickB b hb h T) := by
  cases t <;> try exact trivial
  show TextWF (c.pickText b hb h T)
  unfold Column.pickText
  split
  · rename_i hk
    unfold Column.pickOk at hk
    have hv : ∀ s, StrBuf.text? c.data = some s → ∀ j, c.validAt (pickRow b hb j) = true → (s.data.extract (s.start (pickRow b hb j)) (s.stop (pickRow b hb j))).IsValidUTF8 := fun s hs j hj => by
      rw [hs] at hk
      simp only [Bool.and_eq_true] at hk
      have hcl := TextBest.clean_of_cleanT hk.1.2
      have := allRows_spec _ _ hk.2 j
      rw [hj] at this
      rw [← TextBuf.toByteArray_load hcl (by simpa using this)]
      exact String.isValidUTF8 _
    unfold Column.takeText
    apply colWF_blocks (t := .utf8) h
    · intro q len hq; exact lookBase_wf_of _ _ (fun s hs j hj => hv s hs _ hj) _ fun _ _ => rfl
    · exact lookBase_wf_of _ _ (fun s hs j hj => hv s hs _ hj) _ fun _ _ => rfl
  · exact textWF_ofFn _ h

theorem colsWF_pickB {m n : Nat} (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) : ∀ {κ : Schema} (cs : Cols κ n), EachCol ColWF (cs.pickB b hb h T)
  | [], .nil => trivial
  | _ :: _, .cons _ c rest => ⟨colWF_pickB c b hb h T, colsWF_pickB b hb h T rest⟩

theorem colsWF_slowCols (df : DataFrame σ) (gs : Array (Fin df.nrows × List (Fin df.nrows))) (h : gs.size * 8 < USize.size) : ∀ {α : Schema} (as : Aggs σ α),
    EachCol ColWF (as.slowCols df gs h)
  | [], .nil => trivial
  | _ :: _, .cons _ _ rest => ⟨colWF_ofFn _ h, colsWF_slowCols df gs h rest⟩

theorem colWF_wordsCol {u : DType} {n : Nat} (w : Words u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) : ColWF u m (wordsCol w b m h T) := by
  have key : ∀ acc o len h, ColWF u len (w.piece acc w.full o len h) := by
    intro acc o len h; rw [w.piece_eq]; unfold Kern.pieceOf; split <;> exact colWF_ofFn _ h
  unfold wordsCol
  exact colWF_blocks h (fun _ _ _ => key _ _ _ _) (key _ _ _ _)

theorem colWF_reader {df : DataFrame σ} {t u : DType} {c : Column t df.nrows} {ev : List (Row σ × Nat) → Option u.Val} (r : Reader df c ev)
    (b : Tab df c) (m : Nat) (h : m * 8 < USize.size) (T : Nat) : ColWF u m (r.col df c b m h T) := by
  unfold Reader.col
  split
  · exact colWF_wordsCol ..
  split
  · rename_i x hx
    obtain ⟨s, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    unfold FirstPick.col at hx
    simp only at hx
    split at hx
    · cases hx; exact colWF_pickB ..
    · cases hx
  · exact colWF_ofFn _ h

theorem colsWF_fast {df : DataFrame σ} {t : DType} {c : Column t df.nrows} (hn : KernelFits df.nrows) (X : GroupCtx c) (T : Nat) : ∀ {α : Schema} (as : Aggs σ α)
    (tabs : List (Tab df c)) {r}, as.fast df c hn X T tabs = some r → ∀ b m hm, EachCol ColWF (r.2.1 b m hm)
  | [], .nil, _, _, h, _, _, _ => by cases h; trivial
  | _ :: _, .cons _ a rest, tabs, r, h, b, m, hm => by
    rw [Aggs.fast] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i he
        cases h
        exact ⟨colWF_reader _ b m hm T, colsWF_fast hn X T rest _ he b m hm⟩

theorem colsWF_whole {df : DataFrame σ} (hn : df.nrows < 2 ^ 31) (T : Nat) : ∀ {α : Schema} (as : Aggs σ α) (ps : List (Pass df)),
    EachCol ColWF (as.whole df hn T ps).1
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ rest, _ => ⟨colWF_ofFn _ _, colsWF_whole hn T rest _⟩

theorem colsWF_cut {df : DataFrame σ} {m : Bitmap df.nrows} (C : Cuts m) (hn : df.nrows < 2 ^ 31) (T : Nat) :
    ∀ {α : Schema} (as : Aggs σ α) (ps : List (PassOn df fun _ v => v.selVals m)), EachCol ColWF (as.cut df C hn T ps).1
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ rest, _ => ⟨colWF_ofFn _ _, colsWF_cut C hn T rest _⟩

/-- `df.select(pl.col(..).sum(), …)`: uma linha. -/
theorem dfWF_aggAll (df : DataFrame σ) (as : Aggs σ α) (threads : Nat) : DfWF (df.agg as threads) := by
  unfold DataFrame.agg
  split
  · exact colsWF_whole _ _ as _
  · exact dfWF_ofRows _

variable [A : SAppend κ α ρ] [W : SAppendWF A]

theorem aggHash_wf (g : GroupBy σ κ) (as : Aggs σ α) : DfWF (g.aggHash as).1 := W.wf (colsWF_pick ..) (colsWF_slowCols ..)

theorem aggKernel_wf (g : GroupBy σ κ) {t : DType} (c : Column t g.df.nrows) (hc) (p) (as : Aggs σ α) (T : Nat) {b} {d}
    (h : g.aggKernel c hc p as T b = some d) : DfWF d.1 := by
  unfold GroupBy.aggKernel at h
  split at h
  case isFalse => cases h
  simp only at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · cases h
      exact W.wf (colsWF_pickB ..) (colsWF_fast _ _ _ as _ hf _ _ _)

theorem aggCoded_wf (g : GroupBy σ κ) (as : Aggs σ α) (T : Nat) {d} (h : g.aggCoded as T = some d) : DfWF d.1 := by
  unfold GroupBy.aggCoded at h
  split at h
  · simp only at h
    split at h
    · exact aggKernel_wf _ _ _ _ _ _ h
    · split at h
      · exact aggKernel_wf _ _ _ _ _ _ h
      · cases h
  · cases h

/-- **`group_by(…).agg(…)`**: chaves e agregados são colunas novas. -/
theorem dfWF_agg (g : GroupBy σ κ) (as : Aggs σ α) (threads : Nat) : DfWF (g.agg as threads) := by
  obtain ⟨df, key, kc, ok⟩ := g
  cases kc with
  | nil =>
    delta GroupBy.agg GroupBy.aggWith GroupBy.aggWith.match_1
    dsimp only
    split
    · rename_i hd; exact aggCoded_wf _ as _ hd
    · exact aggHash_wf _ as
  | cons nm c r =>
    cases r with
    | cons nm' c' r =>
      rename_i t _ _
      cases t <;>
      · delta GroupBy.agg GroupBy.aggWith GroupBy.aggWith.match_1
        dsimp only
        split
        · rename_i hd; exact aggCoded_wf _ as _ hd
        · exact aggHash_wf _ as
    | nil =>
      rename_i t
      delta GroupBy.agg GroupBy.aggWith GroupBy.aggWith.match_1
      dsimp only
      split
      · rename_i hd
        have hk : ∀ (u : DType) (x y z) (c : Column u df.nrows) (A : SAppend [(nm, u)] α ρ) (key ok), u ≠ .utf8 →
            GroupBy.aggWith.match_3 (motive := fun κ g A => Option (GroupBy.Output (κ := κ) g as (A := A))) [(nm, u)] ⟨df, key, .cons nm c .nil, ok⟩ A x y z =
              y nm u df key c ok A := by
          intro u x y z c A key ok hu
          cases u <;> first | rfl | exact absurd rfl hu
        have hu : ∀ (x y z) (c : Column .utf8 df.nrows) (A : SAppend [(nm, .utf8)] α ρ) (key ok),
            GroupBy.aggWith.match_3 (motive := fun κ g A => Option (GroupBy.Output (κ := κ) g as (A := A))) [(nm, .utf8)] ⟨df, key, .cons nm c .nil, ok⟩ A x y z =
              x nm df key c ok A := fun _ _ _ _ _ _ _ => rfl
        by_cases ht : t = .utf8
        · subst ht
          rw [hu] at hd
          split at hd
          · generalize c.shortKey? df.small _ = o at hd
            cases o with
            | none => cases hd
            | some r => exact aggKernel_wf _ _ _ _ _ _ hd
          · cases hd
        · rw [hk _ _ _ _ _ _ _ _ ht] at hd
          exact aggKernel_wf _ _ _ _ _ _ hd
      · split
        · rename_i hd; exact aggCoded_wf _ as _ hd
        · exact aggHash_wf _ as

end

section
variable {σ : Schema} {k : DType} {df : DataFrame σ} {m : Nat} {h0 : 0 < df.nrows} {b : Buf UInt32 m} {c : Column k m}

theorem colWF_groupSel {B : GroupSel.Base c} {hn h T} {u : DType} (a : AggExpr σ u) (tabs : List (GroupSel.Tb df h0 b c)) {r}
    (e : GroupSel.one B hn h T a tabs = some r) : ColWF u _ r.2.1 := by
  unfold GroupSel.one at e
  split at e
  · cases e
  split at e
  · cases e; exact colWF_wordsCol ..
  split at e
  · split at e
    · cases e; exact colWF_wordsCol ..
    · split at e
      · cases e
      · cases e; exact colWF_wordsCol ..
  · split at e
    · cases e
    · cases e; exact colWF_wordsCol ..

theorem colsWF_groupSel {B : GroupSel.Base c} {hn h T} : ∀ {α : Schema} (as : Aggs σ α) (tabs : List (GroupSel.Tb df h0 b c)) {cs},
    GroupSel.all B hn h T as tabs = some cs → EachCol ColWF cs.1
  | [], .nil, _, _, e => by cases e; trivial
  | _ :: _, .cons _ a rest, tabs, _, e => by
    rw [GroupSel.all] at e
    cases h1 : GroupSel.one B hn h T a tabs with
    | none => rw [h1] at e; cases e
    | some r =>
      obtain ⟨tabs', v⟩ := r
      rw [h1] at e
      simp only at e
      cases h2 : GroupSel.all B hn h T rest tabs' with
      | none => rw [h2] at e; cases e
      | some cs => rw [h2] at e; cases e; exact ⟨colWF_groupSel a tabs h1, colsWF_groupSel rest _ h2⟩

end

theorem dfWF_valueCounts {σ : Schema} (df : DataFrame σ) (nm : String) {t : DType} [HasIdx σ nm t] (sort : Bool) : DfWF (df.valueCounts nm sort) := by
  unfold DataFrame.valueCounts
  simp only
  split
  · exact dfWF_ofRows _
  · exact dfWF_agg ..

/-! ## Janelas -/

section
variable {σ : Schema}

/-- O kernel da janela, se houver um, dá colunas bem formadas. Vale para as janelas da API (`winWF_shift`, `winWF_over`,
`winWF_other`). -/
def WinWF {u : DType} (w : WinExpr σ u) : Prop :=
  ∀ K, w.kern = some K → ∀ {n : Nat} (c : Unit → Column w.t n) p h T out, ColWF w.t n (c ()) → K.run c p h T = some out → ColWF u n out

theorem winWF_other {u : DType} (hu : u ≠ .utf8) (w : WinExpr σ u) : WinWF w := fun _ _ _ _ _ _ _ _ _ _ => colWF_other hu _

/-- O mesmo, para um kernel. -/
def WinKernWF {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)} (K : WinKern (t := t) (u := u) f) : Prop :=
  ∀ {n : Nat} (c : Unit → Column t n) p h T out, ColWF t n (c ()) → K.run c p h T = some out → ColWF u n out

theorem colWF_takeBy {t : DType} {n : Nat} {c : Column t n} (hc : ColWF t n c) (ix : Fin n → Nat) (h : n * 8 < USize.size) (T : Nat) :
    ColWF t n (WinKern.takeBy c ix h T) := by
  unfold WinKern.takeBy
  split
  · exact colWF_takeOpt hc ..
  · rename_i ht; exact colWF_other ht _

theorem winWF_shift {t : DType} (e : Expr σ t) (k : Int) : WinWF (e.shift k) := by
  intro K hK n c p h T out hc hr
  cases hK
  replace hr : WinKern.shiftRun k (c ()) p h T = some out := hr
  unfold WinKern.shiftRun at hr
  split at hr
  · cases hr; exact colWF_takeBy hc ..
  split at hr
  case isFalse => cases hr
  simp only at hr
  split at hr
  · cases hr; exact colWF_takeBy hc ..
  · cases hr

theorem winKernWF_pick {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) (fim : Bool := false) : WinKernWF (WinKern.pickK (t := t) better keep fim) := by
  intro n c p h T out hc hr
  replace hr : WinKern.pickRun better keep (c ()) p h T = some out := hr
  unfold WinKern.pickRun at hr
  split at hr
  · cases hr; exact colWF_takeBy hc ..
  · cases hr

/-- De trás para a frente. -/
theorem winKernWF_rev {t u : DType} {g : List (Option t.Val) → List (Option u.Val)} (hg : ∀ xs, (g xs).length = xs.length)
    {K : WinKern (t := t) (u := u) fun vs => g (vs.map (·.1))} (hK : WinKernWF K) : WinKernWF (K.rev hg) := by
  intro n c p h T out hc hr
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact colWF_takeBy (hK _ _ _ _ _ (colWF_takeBy hc ..) ho) ..

theorem winWF_scan {t u : DType} (e : Expr σ t) (nome : String) (g : List (Option t.Val) → List (Option u.Val)) (hg : ∀ xs, (g xs).length = xs.length)
    {K : WinKern (t := t) (u := u) fun vs => g (vs.map (·.1))} (hK : WinKernWF K) (reverse : Bool) : WinWF (e.scanWin nome g hg K reverse) := by
  intro K' hK'
  cases reverse
  · cases hK'; exact hK
  · cases hK'; exact winKernWF_rev hg hK

theorem winWF_cumMax (e : Expr σ .utf8) (reverse : Bool) : WinWF (e.cumMax reverse) := winWF_scan _ _ _ _ (winKernWF_pick _ _) _
theorem winWF_cumMin (e : Expr σ .utf8) (reverse : Bool) : WinWF (e.cumMin reverse) := winWF_scan _ _ _ _ (winKernWF_pick _ _) _
theorem winWF_forwardFill {t : DType} (e : Expr σ t) : WinWF e.forwardFill := winWF_scan _ _ _ _ (winKernWF_pick _ _ _) _
theorem winWF_backwardFill {t : DType} (e : Expr σ t) : WinWF e.backwardFill := winWF_scan _ _ _ _ (winKernWF_pick _ _ _) _

/-- Outra partição, mesma janela. -/
theorem winWF_part {u : DType} {w : WinExpr σ u} (h : WinWF w) (ks : List String) {κ : Schema} [Project σ ks κ] : WinWF (w.over ks) := h

theorem colWF_spread {n : Nat} (p : Parts n) {u : DType} {vs : Column u p.ng} (hv : ColWF u p.ng vs) (h : n * 8 < USize.size) (T : Nat) :
    ColWF u n (p.spread vs h T) := by
  unfold Parts.spread
  split
  · exact colWF_takeIx hv ..
  · rename_i hu
    cases u <;> first | exact trivial | exact absurd rfl hu

theorem colWF_perRun {t u : DType} {n : Nat} {c : Unit → Column t n} {p : Parts n} {h : n * 8 < USize.size} {T : Nat}
    {f : List (Option t.Val × Nat) → Option u.Val} (pg : PerGroup f) {out : Column u n} (hr : WinKern.perRun c p h T pg = some out) : ColWF u n out := by
  unfold WinKern.perRun at hr
  split at hr
  case isFalse => cases hr
  simp only at hr
  split at hr
  · exact colWF_other (by decide) _
  · exact colWF_other (by decide) _
  · cases hr; exact colWF_spread p (colWF_ofFn _ _) ..
  · exact colWF_other (by decide) _
  · obtain ⟨r, _, e⟩ := Option.bind_eq_some_iff.mp hr
    unfold WinKern.perTab at e
    split at e
    · cases e
    · split at e
      · cases e; exact colWF_spread p (colWF_ofFn _ _) ..
      · cases e

/-- Um agregado repetido em cada linha do grupo. -/
theorem winWF_over {u : DType} (a : AggExpr σ u) (ks : List String) {κ : Schema} [P : Project σ ks κ] : WinWF (a.over ks) := by
  intro K hK n c p h T out _ hr
  replace hK : a.winKern = some K := hK
  unfold AggExpr.winKern at hK
  split at hK
  · cases hK
    rename_i kr _
    replace hr : WinKern.overRun kr c p h T = some out := hr
    unfold WinKern.overRun at hr
    split at hr
    case isFalse => cases hr
    simp only at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr; exact colWF_gather ..
      · cases hr
  · obtain ⟨pg, _, rfl⟩ := Option.map_eq_some_iff.1 hK
    exact colWF_perRun pg hr

/-- `WinWF` para uma lista de janelas. -/
def WinsWF : {τ : Schema} → Wins σ τ → Prop
  | [], .nil => True
  | _ :: _, .cons _ w ws => WinWF w ∧ ExprWF w.e ∧ WinsWF ws

theorem colsWF_wins {df : DataFrame σ} (hd : DfWF df) : ∀ {τ : Schema} {ws : Wins σ τ}, WinsWF ws → EachCol ColWF (ws.evalCols df)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ w ws, h => by
    refine ⟨?_, colsWF_wins hd h.2.2⟩
    unfold WinExpr.evalColT
    split
    · rename_i c hc
      unfold WinExpr.fast at hc
      split at hc
      · rename_i hw
        unfold WinExpr.whole at hw
        split at hw
        · rename_i ht; exact colWF_other ht.2 _
        · cases hw
      split at hc
      · cases hc
      · cases hk : w.kern with
        | none =>
          rw [hk] at hc
          replace hc : WinKern.listsRun w.f _ _ _ = some c := hc
          unfold WinKern.listsRun at hc
          split at hc
          · cases hc; exact colWF_ofFn _ _
          · cases hc
        | some K =>
          rw [hk] at hc
          exact h.1 K hk _ _ _ _ _ (colWF_evalCol hd h.2.1) hc
    · exact colWF_ofFn _ _

theorem dfWF_withWindows {df : DataFrame σ} (hd : DfWF df) {τ ρ : Schema} {ws : Wins σ τ} (h : WinsWF ws) [U : Upsert σ τ ρ] [W : UpsertWF U] :
    DfWF (df.withWindows ws) := W.wf hd (colsWF_wins hd h)

end

macro_rules | `(tactic| text_wf) => `(tactic| repeat' first
  | exact True.intro
  | with_reducible exact kernWF_slice _ _
  | with_reducible exact kernWF_lower
  | with_reducible exact kernWF_upper
  | with_reducible exact kernWF_unaccent
  | with_reducible exact kernWF_collapse
  | with_reducible exact kernWF_normalize
  | with_reducible exact kernWF_cut _
  | with_reducible exact kernWF_replace _ _ _ _
  | exact kernWF_other (by decide) _
  | exact kern2WF_other (by decide) _
  | with_reducible exact winWF_shift _ _
  | with_reducible exact winWF_over _ _
  | with_reducible exact winWF_cumMax _ _
  | with_reducible exact winWF_cumMin _ _
  | with_reducible exact winWF_forwardFill _
  | with_reducible exact winWF_backwardFill _
  | exact winWF_other (by decide) _
  | apply And.intro)

/-! ## Planos preguiçosos -/

/-- Toda origem do plano é bem formada, e as expressões são da API. -/
def PlanWF : {σ : Schema} → Plan σ → Prop
  | _, .scan df => DfWF df
  | _, .filter p _ | _, .sort p _ | _, .slice p _ _ => PlanWF p
  | _, .select p es => PlanWF p ∧ ExprsWF es
  | _, .withCols p es U => PlanWF p ∧ ExprsWF es ∧ UpsertWF U
  | _, .groupAgg p _ _ A => PlanWF p ∧ SAppendWF A
  | _, .agg p _ => PlanWF p

/-! ### Tabelas escolhidas (`Picked`) -/

theorem exprsWF_cols {ρ : Schema} : ∀ {τ σ : Schema} (s : Sub τ σ) (f : ∀ {t : DType}, Idx σ t → Idx ρ t), ExprsWF (s.exprs f)
  | _, _, .nil, _ => trivial
  | _, _, .keep s, _ => ⟨trivial, exprsWF_cols s _⟩
  | _, _, .drop s, _ => exprsWF_cols s _

/-- Trocar o schema de uma expressão não muda os kernels dela. -/
theorem exprWF_lower {σ ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) {t : DType} (e : Expr ρ t) :
    ∀ e' : Expr σ t, e.lower f = some e' → ExprWF e → ExprWF e' := by
  induction e with
  | col ix => intro e' h _; simp only [Expr.lower, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; trivial
  | lit _ => intro e' h _; cases h; trivial
  | map _ _ a ih | isNull a ih =>
    intro e' h hw; simp only [Expr.lower, Option.map_eq_some_iff] at h; obtain ⟨_, ha, rfl⟩ := h; exact ih _ ha hw
  | mapK _ _ K a ih =>
    intro e' h hw; simp only [Expr.lower, Option.map_eq_some_iff] at h; obtain ⟨_, ha, rfl⟩ := h; exact ⟨hw.1, ih _ ha hw.2⟩
  | zip _ _ a b iha ihb | cmp _ _ _ _ a b iha ihb | and a b iha ihb | or a b iha ihb | fillNull a b iha ihb =>
    intro e' h hw
    simp only [Expr.lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h; exact ⟨iha _ ha hw.1, ihb _ hb hw.2⟩
  | zipK _ _ K a b iha ihb | zipOpt _ _ K a b iha ihb =>
    intro e' h hw
    simp only [Expr.lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ha, _, hb, rfl⟩ := h; exact ⟨hw.1, iha _ ha hw.2.1, ihb _ hb hw.2.2⟩
  | cond c a b ihc iha ihb =>
    intro e' h hw
    simp only [Expr.lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, hc, _, ha, _, hb, rfl⟩ := h; exact ⟨ihc _ hc hw.1, iha _ ha hw.2.1, ihb _ hb hw.2.2⟩

theorem exprsWF_lower {σ ρ : Schema} (f : ∀ {t : DType}, Idx ρ t → Option (Idx σ t)) : ∀ {τ : Schema} (es : Exprs ρ τ) (es' : Exprs σ τ),
    es.lower f = some es' → ExprsWF es → ExprsWF es'
  | _, .nil, _, h, _ => by cases h; trivial
  | _, .cons _ e es, _, h, hw => by
    simp only [Exprs.lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, he, _, hes, rfl⟩ := h
    exact ⟨exprWF_lower f e _ he hw.1, exprsWF_lower f es _ hes hw.2⟩

section
variable {σ : Schema} {v : Picked σ}

theorem dfWF_force (h : DfWF v.base) : DfWF v.force := by
  obtain ⟨df, _ | m⟩ := v
  · exact h
  · exact dfWF_keepBits h ..

theorem dfWF_settle (h : DfWF v.base) : DfWF v.settle.base := by
  unfold Picked.settle; split
  · exact dfWF_force h
  · exact h

theorem dfWF_narrow (h : DfWF v.base) {τ : Schema} {es : Exprs σ τ} (he : ExprsWF es) : DfWF (v.narrow es) := by
  unfold Picked.narrow
  simp only
  split
  · rename_i es' hl
    exact dfWF_select (dfWF_force (v := v.over _) (dfWF_select h (exprsWF_cols _ _))) (exprsWF_lower _ es es' hl he)
  · exact dfWF_select (dfWF_force h) he

theorem dfWF_pickedSelect (h : DfWF v.base) {τ : Schema} {es : Exprs σ τ} (he : ExprsWF es) : DfWF (v.select es).base := by
  unfold Picked.select; split
  · exact dfWF_narrow h he
  · exact dfWF_select h he

theorem dfWF_selectDF (h : DfWF v.base) {τ : Schema} {es : Exprs σ τ} (he : ExprsWF es) : DfWF (v.selectDF es) := by
  unfold Picked.selectDF
  split
  · exact dfWF_select h he
  · split
    · exact dfWF_force (v := v.over es) (dfWF_select h he)
    · exact dfWF_narrow h he

theorem dfWF_pickedAgg {α : Schema} (as : Aggs σ α) : DfWF (v.agg as) := by
  have hn : ∀ v : Picked σ, DfWF (v.narrowAgg as) := fun v => by
    unfold Picked.narrowAgg; simp only; split <;> exact dfWF_aggAll _ _ _
  obtain ⟨df, _ | m⟩ := v
  · exact dfWF_aggAll _ _ _
  · unfold Picked.agg
    simp only
    split
    · exact colsWF_cut _ _ _ as _
    · exact hn _

theorem groupEnd_wf {κ α ρ : Schema} {A : SAppend κ α ρ} (W : SAppendWF A) {df : DataFrame σ} {h0} {m : Nat} {b : Buf UInt32 m} {h hn h32} {ks : Exprs σ κ}
    {keys hk} {as : Aggs σ α} {T} {t : DType} {c : Column t m} {hc B tabs d}
    (e : Picked.groupEnd df h0 b h hn h32 ks keys hk as A T c hc B tabs = some d) : DfWF d.1 := by
  unfold Picked.groupEnd at e
  split at e
  · cases e
  · rename_i hc
    cases e; exact W.wf (colsWF_pickB ..) (colsWF_groupSel as _ hc)

theorem groupKern_wf {κ α ρ : Schema} {A : SAppend κ α ρ} (W : SAppendWF A) {df : DataFrame σ} {h0} {m : Nat} {b : Buf UInt32 m} {h} {ks : Exprs σ κ}
    {as : Aggs σ α} {T d} (e : Picked.groupKern df h0 b h ks as A T = some d) : DfWF d.1 := by
  unfold Picked.groupKern at e
  split at e
  case isFalse => cases e
  simp only at e
  split at e
  · split at e
    · cases e
    split at e
    · split at e
      · cases e
      split at e
      · cases e
      split at e
      · cases e
      exact groupEnd_wf W e
    split at e
    · split at e
      · cases e
      exact groupEnd_wf W e
    · cases e
  · split at e
    · cases e
    split at e
    · cases e
    exact groupEnd_wf W e

theorem dfWF_pickedGroup {κ α ρ : Schema} (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) (W : SAppendWF A) : DfWF (v.groupAgg ks as A) := by
  have hn : ∀ v : Picked σ, DfWF (v.narrowGroup ks as A) := fun v => by
    unfold Picked.narrowGroup; simp only; split <;> exact @dfWF_agg _ _ _ _ A W ..
  obtain ⟨df, _ | m⟩ := v
  · exact @dfWF_agg _ _ _ _ A W ..
  · unfold Picked.groupAgg
    simp only
    split
    · rename_i d hd
      split at hd
      · split at hd
        · split at hd
          · obtain ⟨d', h, rfl⟩ := Option.map_eq_some_iff.mp hd
            exact groupKern_wf W h
          · cases hd
        · cases hd
      · cases hd
    · exact hn _

end

theorem dfWF_pickedSlice {σ : Schema} {v : Picked σ} (hv : DfWF v.base) (o len : Nat) : DfWF (v.slice o len) := by
  obtain ⟨df, _ | m⟩ := v
  · exact dfWF_slice hv ..
  · unfold Picked.slice
    simp only
    repeat' split
    all_goals first | exact dfWF_takeFn hv .. | exact dfWF_slice (dfWF_force (v := ⟨df, .mask m⟩) hv) ..

theorem dfWF_pickedSort {σ : Schema} {v : Picked σ} (hv : DfWF v.base) (ks : List (DataFrame.SortKey σ)) : DfWF (v.sort ks) := by
  obtain ⟨df, _ | m⟩ := v
  · exact dfWF_sort hv ..
  · have h0 : DfWF ((Picked.force ⟨df, .mask m⟩).sort ks) := dfWF_sort (dfWF_force (v := ⟨df, .mask m⟩) hv) ..
    have h1 : ∀ {hn : 0 < df.nrows} {k : Nat} {b : Buf UInt32 k} {h T r}, df.sortPicked? hn b h ks T = some r → DfWF r := by
      intro hn k b h T r e
      unfold DataFrame.sortPicked? at e
      simp only at e
      split at e
      · cases e; exact dfWF_takeFn hv ..
      split at e
      · split at e
        · cases e; exact dfWF_takeFn hv ..
        · cases e
      · cases e
    unfold Picked.sort
    simp only
    split
    · split
      · split
        · generalize hr : df.sortPicked? _ _ _ ks _ = r
          cases r with
          | none => exact h0
          | some r => exact h1 hr
        · exact h0
      · exact h0
    · exact h0

theorem dfWF_sortTop {σ : Schema} {df : DataFrame σ} (hd : DfWF df) (ks : List (DataFrame.SortKey σ)) (k : Nat) : DfWF (df.sortTop ks k) := by
  unfold DataFrame.sortTop
  split
  · exact dfWF_sortHead hd ..
  · split <;> exact dfWF_sortHead hd ..

theorem dfWF_sortSlice {σ : Schema} {v : Picked σ} (hv : DfWF v.base) (ks : List (DataFrame.SortKey σ)) (o len : Nat) : DfWF (v.sortSlice ks o len) := by
  unfold Picked.sortSlice
  split
  · exact dfWF_slice (dfWF_sortTop (dfWF_force hv) ..) ..
  · exact dfWF_slice (dfWF_pickedSort hv _) ..

/-- As duas execuções de um plano dão tabelas bem formadas. -/
theorem dfWF_exec : {σ : Schema} → (p : Plan σ) → PlanWF p → DfWF p.collect ∧ DfWF p.picked.base
  | _, .scan _, h => ⟨h, h⟩
  | _, .filter p e, h => by
    have h' : DfWF ((p.picked).filter e).base := dfWF_settle (dfWF_exec p h).2
    simp only [PlanOf.collect, PlanOf.picked]
    exact ⟨dfWF_force h', h'⟩
  | _, .select p es, h => by
    have ih := (dfWF_exec p h.1).2
    simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_selectDF ih h.2, dfWF_pickedSelect ih h.2⟩
  | _, .withCols p es U, h => by
    have ih := dfWF_exec p h.1
    simp only [PlanOf.collect, PlanOf.picked]
    exact ⟨@dfWF_withColumns _ _ ih.1 _ _ _ h.2.1 16 U h.2.2, @dfWF_withColumns _ _ (dfWF_settle ih.2) _ _ _ h.2.1 16 U h.2.2⟩
  | _, .sort p ks, h => by
    have ih := (dfWF_exec p h).2
    simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_pickedSort ih _, dfWF_pickedSort ih _⟩
  | _, .slice (.sort p ks) o n, h => by
    have ih := (dfWF_exec p h).2
    simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_sortSlice ih .., dfWF_sortSlice ih ..⟩
  | _, .slice (.scan df) o n, h => by simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_pickedSlice (v := .of df) h .., dfWF_pickedSlice (v := .of df) h ..⟩
  | _, .slice (.filter p e) o n, h => slice_wf _ o n (dfWF_exec (.filter p e) h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .slice (.select p es) o n, h => slice_wf _ o n (dfWF_exec (.select p es) h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .slice (.withCols p es U) o n, h => slice_wf _ o n (dfWF_exec (.withCols p es U) h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .slice (.slice p o' n') o n, h => slice_wf _ o n (dfWF_exec (.slice p o' n') h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .slice (.groupAgg p ks as A) o n, h => slice_wf _ o n (dfWF_exec (.groupAgg p ks as A) h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .slice (.agg p as) o n, h => slice_wf _ o n (dfWF_exec (.agg p as) h).2 (by simp only [PlanOf.collect]) (by simp only [PlanOf.picked])
  | _, .groupAgg p ks as A, h => by simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_pickedGroup ks as A h.2, dfWF_pickedGroup ks as A h.2⟩
  | _, .agg p as, _ => by simp only [PlanOf.collect, PlanOf.picked]; exact ⟨dfWF_pickedAgg as, dfWF_pickedAgg as⟩
where
  slice_wf {σ : Schema} (p : Plan σ) (o n : Nat) (h : DfWF p.picked.base) (e1 : (PlanOf.slice p o n).collect = p.picked.slice o n)
      (e2 : (PlanOf.slice p o n).picked = .of (p.picked.slice o n)) : DfWF (PlanOf.slice p o n).collect ∧ DfWF (PlanOf.slice p o n).picked.base := by
    rw [e1, e2]; exact ⟨dfWF_pickedSlice h .., dfWF_pickedSlice h ..⟩

theorem dfWF_collect {σ : Schema} (p : Plan σ) (h : PlanWF p) : DfWF p.collect := (dfWF_exec p h).1

theorem planWF_pushFilter : ∀ {σ : Schema} (p : Plan σ) (e : Expr σ .bool), PlanWF p → PlanWF (p.pushFilter e) := by
  intro σ p
  induction p with
  | scan _ => intro _ h; exact h
  | sort _ _ _ => intro _ h; exact h
  | slice _ _ _ _ => intro _ h; exact h
  | groupAgg _ _ _ _ _ => intro _ h; exact h
  | agg _ _ _ => intro _ h; exact h
  | filter _ _ ih => intro _ h; exact ih _ h
  | select _ _ ih =>
    intro _ h
    simp only [PlanOf.pushFilter]
    split
    · exact ⟨ih _ h.1, h.2⟩
    · exact h
  | withCols _ _ _ ih =>
    intro _ h
    simp only [PlanOf.pushFilter]
    split
    · exact ⟨ih _ h.1, h.2⟩
    · exact h

theorem planWF_optimize : ∀ {σ : Schema} (p : Plan σ), PlanWF p → PlanWF p.optimize
  | _, .scan _, h => h
  | _, .filter p e, h => planWF_pushFilter _ e (planWF_optimize p h)
  | _, .sort p _, h => planWF_optimize p h
  | _, .slice p _ _, h => planWF_optimize p h
  | _, .groupAgg p _ _ _, h => ⟨planWF_optimize p h.1, h.2⟩
  | _, .agg p _, h => planWF_optimize p h
  | _, .select p _, h => ⟨planWF_optimize p h.1, h.2⟩
  | _, .withCols p _ _, h => ⟨planWF_optimize p h.1, h.2⟩

/-- **`collect` de um plano** sobre dataframes bem formados, com ou sem otimizador. -/
theorem dfWF_run {σ : Schema} (p : Plan σ) (h : PlanWF p) (opt : Bool) : DfWF (p.run opt) := by
  unfold PlanOf.run
  split
  · exact dfWF_collect _ (planWF_optimize p h)
  · exact dfWF_collect p h

/-! ## Exemplo: a resolução de instâncias encontra as classes `…WF` -/

example (a : DataFrame [("id", .int64), ("nome", .utf8)]) (b : DataFrame [("id", .int64), ("nome", .utf8), ("x", .float64)]) (ha : DfWF a) (hb : DfWF b) :
    DfWF (((((a.join b "id").withColumns sel![m := (col "nome").str.toLowercase]).withWindows sel![ant := (col "m").shift 1]).rename "nome" "n").drop "id") :=
  dfWF_drop (dfWF_rename (dfWF_withWindows (dfWF_withColumns (dfWF_join ha hb ..) (by text_wf)) (by text_wf)) ..) ..

example (a : DataFrame [("id", .int64), ("nome", .utf8)]) (b : DataFrame [("k", .int64), ("nome", .utf8)]) (ha : DfWF a) (hb : DfWF b) :
    DfWF ((a.joinWith b (leftRight (leftOn := "id") (rightOn := "k")) (how := .full) (suffix := "_d") (coalesce := some true)).withColumns
      sel![p := (col "nome_d").str.slice (-3)]) := dfWF_withColumns (dfWF_joinWith ha hb ..) (by text_wf)

example (a : DataFrame [("g", .utf8), ("x", .float64)]) :
    DfWF (((a.sort [DataFrame.asc (col "x")]).groupBy ["g"]).agg aggs![s := (col "x").sum, p := (col "g").first]) := dfWF_agg ..

example (a : DataFrame [("id", .int64), ("nome", .utf8)]) (ha : DfWF a) :
    DfWF ((a.withColumns sel![p := ((col "nome").str.stripChars).str.toUppercase, q := (col "nome").str.replace "a" "bc", r := (col "nome").str.head 3]).withWindows
      sel![m := (col "nome").cumMax, f := (col "q").forwardFill]) := dfWF_withWindows (dfWF_withColumns ha (by text_wf)) (by text_wf)

-- 19 colunas e 8 novas
example (a : DataFrame [
  ("c00", .int64), ("c01", .float64), ("c02", .utf8), ("c03", .int64), ("c04", .float64), ("c05", .utf8), ("c06", .int64),
  ("c07", .float64), ("c08", .utf8), ("c09", .int64), ("c10", .float64), ("c11", .utf8), ("c12", .int64), ("c13", .float64),
  ("c14", .utf8), ("c15", .int64), ("c16", .float64), ("c17", .utf8), ("c18", .int64)]) (ha : DfWF a) :
    DfWF (a.withColumns sel![n0 := (col "c02").str.head 0, n1 := (col "c02").str.head 1, n2 := (col "c02").str.head 2, n3 := (col "c02").str.head 3, n4 := (col "c02").str.head 4, n5 := (col "c02").str.head 5, n6 := (col "c02").str.head 6, n7 := (col "c02").str.head 7]) := dfWF_withColumns ha (by text_wf)

end Tabulean.Parquet
