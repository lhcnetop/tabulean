import Tabulean.Api.Agg
import Tabulean.Api.Picked
import Tabulean.Compute.CutAgg

/-! # `agg` das linhas que um filtro escolheu

`Picked.agg` agrega a tabela toda depois de um filtro sem copiar as linhas: as agregações do kernel leem as colunas originais e só as
linhas com o bit ligado (`GAgg.cutAgg`). A soma de `float64` é a da tabela filtrada, bit a bit: os blocos são cortados pela posição que
cada linha teria nela (`Cuts`).

Copiam-se antes as linhas escolhidas, só nas colunas usadas, se alguma agregação não é do kernel (`median`, `first`, `n_unique`…), ou se
há contas a fazer e passa menos de um terço das linhas: uma conta sobre a origem também passaria pelas descartadas. A escolha só muda o tempo.

**Especificação:** `Picked.toRows_agg`. -/

set_option linter.deprecated false

namespace Tabulean
open GAgg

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

/-- As agregações são todas do kernel? -/
def Aggs.kernel {σ : Schema} : {α : Schema} → Aggs σ α → Bool
  | _, .nil => true
  | _, .cons _ a as => a.kern.isSome && as.kernel

/-- As agregações só leem colunas, ou não leem nada (`len`)? Então não há contas a fazer antes. -/
def Aggs.plain {σ : Schema} : {α : Schema} → Aggs σ α → Bool
  | _, .nil => true
  | _, .cons _ a as => (match a.e with | .col _ | .lit _ => true | _ => false) && as.plain

section
variable {t : DType} {n : Nat}

/-- Os valores das linhas de `m`, com a posição de cada uma entre elas. -/
def Column.selVals (m : Bitmap n) (v : Column t n) : List (Option t.Val × Nat) := m.rows.zipIdx.map fun r => (v.get r.1, r.2)

/-- As linhas de `m` em que `v` não é nula. -/
def Column.picks (m : Bitmap n) (v : Column t n) : Bitmap n := match v.valid with | none => m | some b => m.and b

theorem Column.get_picks (m : Bitmap n) (v : Column t n) (i : Fin n) : (v.picks m).get i = (m.get i && v.validAt i) := by
  unfold picks Column.validAt
  cases v.valid with
  | none => simp
  | some b => exact m.get_and b i

/-- Quantas das linhas de `m` não são nulas; `w` são elas. -/
def Column.selCnt {m : Bitmap n} (v : Column t n) (C : Cuts m) (w : Bitmap n) : UInt64 :=
  match v.valid with | none => UInt64.ofNat C.total | some _ => w.ones

theorem filter_zipIdx_length {α : Type} (p : α → Bool) (l : List α) : ∀ s, ((l.zipIdx s).filter fun r => p r.1).length = (l.filter p).length := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]
    split <;> simp [ih]

theorem Column.selCnt_eq {m : Bitmap n} (v : Column t n) (C : Cuts m) : v.selCnt C (v.picks m) = cntOf (v.selVals m) := by
  have e : cntOf (v.selVals m) = UInt64.ofNat (m.rows.filter fun i => v.validAt i).length := by
    unfold cntOf selVals
    rw [List.filter_map, List.length_map, ← filter_zipIdx_length (fun i => v.validAt i) m.rows 0]
    congr 2; apply List.filter_congr; intro r _
    simp only [Function.comp, Column.get_eq_validAt]
    cases v.validAt r.1 <;> rfl
  rw [e]
  unfold selCnt
  cases h : v.valid with
  | none =>
    simp only
    rw [C.total_eq, List.filter_eq_self.mpr fun i _ => by simp [Column.validAt, h]]
  | some b =>
    simp only [Bitmap.ones_eq]
    congr 2
    rw [Bitmap.rows, List.filter_filter]
    apply List.filter_congr; intro i _
    rw [v.get_picks, Bool.and_comm]

/-- 1ª palavra do par das linhas de `m`; `w` são as não nulas. -/
def KernIn.cutS {m : Bitmap n} : {t : DType} → KernIn t → Column t n → Bitmap n → Cuts m → n * 8 < USize.size → Nat → UInt64
  | _, .sumF, v, w, C, h, T => cutAgg .sumF w (fun k hk => Buf.getOff v.data 0 0 rfl k (by omega)) C (by omega) T
  | _, .sum64, v, w, C, h, T => cutAgg .sumI w (fun k hk => Buf.getOff (α := UInt64) v.data 0 0 rfl k (by omega)) C (by omega) T
  | _, .sum32, v, w, C, h, T => cutAgg .sumI w (fun k hk => (DType.load .int32 v.data ⟨k.toNat, hk⟩).toInt64.toUInt64) C (by omega) T
  | _, .sumN _, v, w, C, h, T => v.sumBy fun op vx => cutAgg op w (fun k hk => vx ⟨k.toNat, hk⟩) C (by omega) T
  | _, .ext mx _, v, w, C, h, T => v.extBy mx fun op vx => cutAgg op w (fun k hk => vx ⟨k.toNat, hk⟩) C (by omega) T
  | _, .extF true, v, w, C, h, T => cutAgg .maxF w (fun k hk => Buf.getOff v.data 0 0 rfl k (by omega)) C (by omega) T
  | _, .extF false, v, w, C, h, T => cutAgg .minF w (fun k hk => Buf.getOff v.data 0 0 rfl k (by omega)) C (by omega) T
  | _, .valid, _, _, _, _, _ | _, .none, _, _, _, _, _ => 0

theorem KernIn.cutS_eq {m : Bitmap n} (kd : KernIn t) (v : Column t n) (C : Cuts m) (h : n * 8 < USize.size) (T : Nat) :
    kd.cutS v (v.picks m) C h T = (kd.pair (v.selVals m)).1 := by
  have go : ∀ (op : Op) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64) (_ : ∀ k hk, vx k hk = g ⟨k.toNat, hk⟩) (en : t.Val → UInt64)
      (hn : n < USize.size), (∀ i p, op.add p (g i) = op.add p (en (t.load v.data i))) →
      cutAgg op (v.picks m) vx C hn T = (op.blocks ((v.selVals m).map fun r => (r.1.map en, r.2))).1 := by
    intro op vx g e en hn he
    rw [cutAgg_eq op (v.picks m) vx g e (fun i => if v.validAt i then some (g i) else Option.none)
      (fun i => by rw [v.get_picks]; cases v.validAt i <;> rfl) (fun i x hx => by split at hx <;> simp_all), Column.selVals, List.map_map]
    congr 1
    refine op.blocks_congr _ _ (fun r : Fin n × Nat => (v.get r.1).map en) (·.2) fun r p j => ?_
    rw [Column.get_eq_validAt]
    show op.addO p (if v.validAt r.1 then some (g r.1) else Option.none, j) = _
    cases v.validAt r.1 with
    | false => rfl
    | true => exact he r.1 p
  cases kd with
  | sumF =>
    refine go .sumF _ (Buf.get v.data) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]) _ _ fun i p => ?_
    show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data i)))
    simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  | sum64 =>
    refine go .sumI _ (fun i => Buf.get (α := UInt64) v.data i) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]) _ _ fun i p => ?_
    rfl
  | sum32 => exact go .sumI _ (fun i => (DType.load .int32 v.data i).toInt64.toUInt64) (fun _ _ => rfl) _ _ fun _ _ => rfl
  | @sumN t ht =>
    simp only [cutS]
    rw [v.sumBy_eq ht]
    refine go .sumI _ (fun i => t.prim.wide (t.layout.load v.data i)) (fun _ _ => rfl) _ _ fun i _ => ?_
    show _ = Op.add _ _ (t.prim.wide (t.toRaw (t.load v.data i)))
    rw [t.load_eq, t.toRaw_ofRaw (Prim.exact_of_sums64 ht)]
  | @ext t mx ht =>
    simp only [cutS]
    rw [v.extBy_eq ht mx]
    refine go (.extU mx) _ (fun i => t.prim.ordCode (t.layout.load v.data i)) (fun _ _ => rfl) _ _ fun i _ => ?_
    show _ = Op.add _ _ (t.prim.ordCode (t.toRaw (t.load v.data i)))
    rw [t.load_eq, t.toRaw_ofRaw ht]
  | extF mx =>
    cases mx with
    | false => exact go .minF _ (Buf.get v.data) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]) _ _ fun _ p => extF_add_bits false p _
    | true => exact go .maxF _ (Buf.get v.data) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]) _ _ fun _ p => extF_add_bits true p _
  | valid | none =>
    refine Eq.symm (?_ : (Op.count.blocks _).1 = 0)
    exact blocks_count_fst _

end

section
variable {σ : Schema} (df : DataFrame σ) (m : Bitmap df.nrows)

/-- As linhas de `m`, com a posição de cada uma entre elas. -/
def selRows : List (Row σ × Nat) := (m.rows.map df.row).zipIdx

theorem selRows_eq : selRows df m = m.rows.zipIdx.map fun r => (df.row r.1, r.2) := by
  unfold selRows; apply List.ext_getElem <;> simp

theorem selVals_evalCol {t : DType} (e : Expr σ t) : (e.evalCol df).selVals m = (selRows df m).map fun r => (e.eval r.1, r.2) := by
  rw [selRows_eq, Column.selVals, List.map_map]
  apply List.map_congr_left; intro r _
  exact congrArg (·, r.2) (congrFun (evalCol_get df e) r.1)

theorem selVals_evalColT {t : DType} (e : Expr σ t) (T : Nat) : (e.evalColT df T).selVals m = (selRows df m).map fun r => (e.eval r.1, r.2) := by
  rw [← selVals_evalCol]; simp only [Column.selVals, Expr.get_evalColT]

variable {m}

/-- Uma agregação do kernel sobre as linhas de `m`. As outras caem na definição por listas, e `Picked.agg` não chega aqui com elas. -/
def AggExpr.cut (C : Cuts m) (hn : df.nrows < 2 ^ 31) (T : Nat) {u : DType} (a : AggExpr σ u) (ps : List (PassOn df fun _ v => v.selVals m)) :
    List (PassOn df fun _ v => v.selVals m) × { v : Option u.Val // v = a.eval (selRows df m) } :=
  have hlen : ((selRows df m).map fun r => (a.e.eval r.1, r.2)).length = C.total := by
    rw [selRows_eq, List.length_map, List.length_map, List.length_zipIdx, C.total_eq]
  have hlt : ((selRows df m).map fun r => (a.e.eval r.1, r.2)).length < 2 ^ 31 := by
    rw [hlen, C.total_eq]
    have := List.length_filter_le m.get (List.finRange df.nrows)
    rw [List.length_finRange] at this
    exact Nat.lt_of_le_of_lt this hn
  match a.kern with
  | none => (ps, ⟨a.eval (selRows df m), rfl⟩)
  | some kr =>
    match hk : kr.kind with
    | .none => (ps, ⟨kr.out (UInt64.ofNat C.total) 0 0, by rw [AggExpr.eval, kr.ok _ hlt 0 0 (by rw [hk]; exact trivial), hlen]⟩)
    | _ =>
      match he : a.e with
      | .col ix =>
        have hc : (df.cols.getIdx ix).selVals m = (selRows df m).map fun r => (a.e.eval r.1, r.2) := by
          rw [← selVals_evalCol, he]; rfl
        match findPass df ix kr.kind ps with
        | some ⟨(s, c), h⟩ => (ps, ⟨kr.out (UInt64.ofNat C.total) s c, by
            rw [AggExpr.eval, kr.ok _ hlt s c (by rw [← hc]; exact h), hlen]⟩)
        | none =>
          let v := df.cols.getIdx ix
          let w := v.picks m
          let s := kr.kind.cutS v w C df.small T
          let c := v.selCnt C w
          have h : (s, c) = kr.kind.pair (v.selVals m) :=
            Prod.ext (kr.kind.cutS_eq v C df.small T) ((v.selCnt_eq C).trans (kr.kind.pair_snd _).symm)
          (⟨⟨_, ix, kr.kind⟩, s, c, h⟩ :: ps, ⟨kr.out (UInt64.ofNat C.total) s c, by
            rw [AggExpr.eval, kr.ok _ hlt s c (by
              rw [← hc, show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h]
              exact KernIn.sees_of_serves _ _ (KernIn.serves_self _) _), hlen]⟩)
      | _ =>
        let v := a.e.evalColT df T
        let w := v.picks m
        let s := kr.kind.cutS v w C df.small T
        let c := v.selCnt C w
        have h : (s, c) = kr.kind.pair (v.selVals m) :=
          Prod.ext (kr.kind.cutS_eq v C df.small T) ((v.selCnt_eq C).trans (kr.kind.pair_snd _).symm)
        (ps, ⟨kr.out (UInt64.ofNat C.total) s c, by
          rw [AggExpr.eval, kr.ok _ hlt s c (by
            rw [← selVals_evalColT df m a.e T, show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h]
            exact KernIn.sees_of_serves _ _ (KernIn.serves_self _) _), hlen]⟩)

/-- Todas as agregações, como colunas de uma linha. -/
def Aggs.cut (C : Cuts m) (hn : df.nrows < 2 ^ 31) (T : Nat) : {α : Schema} → (as : Aggs σ α) → List (PassOn df fun _ v => v.selVals m) →
    { cs : Cols α 1 // cs.row 0 = as.eval (selRows df m) }
  | [], .nil, _ => ⟨.nil, rfl⟩
  | (_, u) :: _, .cons nm a rest, ps =>
    let (ps, v) := a.cut df C hn T ps
    let cs := rest.cut C hn T ps
    ⟨.cons nm (Column.ofFn 1 (fun _ => v.1) (Nat.lt_of_lt_of_le (by decide) USize.le_size)) cs.1, by
      show ((Column.ofFn 1 (fun _ => v.1) _).get 0, cs.1.row 0) = _
      rw [Column.get_ofFn, v.2, cs.2, show u.canon = id from funext u.canon_id, Option.map_id]; rfl⟩

end

namespace Picked
variable {σ α : Schema}

/-- `agg` depois de copiar as linhas escolhidas, só nas colunas que `as` usa. -/
def narrowAgg (v : Picked σ) (as : Aggs σ α) : DataFrame α :=
  let s := Sub.of as.uses.contains σ
  match as.lower s.2.find with
  | some as' => (v.over (s.2.exprs id)).force.agg as'
  | none => v.force.agg as

theorem toRows_narrowAgg (v : Picked σ) (as : Aggs σ α) : (v.narrowAgg as).toRows = [as.eval v.toRows.zipIdx] := by
  unfold narrowAgg
  simp only
  split
  · rename_i as' h
    rw [DataFrame.toRows_agg', Row.canon_id, toRows_force, toRows_over]
    congr 1
    rw [show (v.toRows.map ((Sub.of as.uses.contains σ).2.exprs id).evalRow).zipIdx =
      v.toRows.zipIdx.map fun r => (((Sub.of as.uses.contains σ).2.exprs id).evalRow r.1, r.2) from List.zipIdx_map ..]
    simp only [funext (Sub.evalRow_cols _)]
    exact as.eval_lower _ _ (fun e e' he q => Sub.eval_find _ e e' he q) as' h _
  · rw [DataFrame.toRows_agg', Row.canon_id, toRows_force]

/-- `agg` das linhas escolhidas. -/
def agg (v : Picked σ) (as : Aggs σ α) : DataFrame α :=
  match v with
  | ⟨df, .all⟩ => df.agg as
  | ⟨df, .mask m⟩ =>
    if h : df.nrows < 2 ^ 31 ∧ (as.kernel && (as.plain || !(Sel.mask m).under 3)) = true then
      ⟨1, (as.cut df (cuts m) h.1 (if df.nrows < 65536 then 1 else 16) []).1, Nat.lt_of_lt_of_le (by decide) USize.le_size⟩
    else narrowAgg ⟨df, .mask m⟩ as

/-- **Agregar com os bits do filtro = filtrar e depois agregar.** A soma de `float64` é igual bit a bit. -/
theorem toRows_agg (v : Picked σ) (as : Aggs σ α) : (v.agg as).toRows = [as.eval v.toRows.zipIdx] := by
  obtain ⟨df, _ | m⟩ := v
  · show (df.agg as).toRows = _
    rw [DataFrame.toRows_agg', Row.canon_id, df.toRows_eq_map]; rfl
  · unfold agg
    simp only
    split
    · rename_i h
      exact congrArg (fun r => [r]) (as.cut df (cuts m) h.1 (if df.nrows < 65536 then 1 else 16) []).2
    · exact toRows_narrowAgg ⟨df, .mask m⟩ as

end Picked
end Tabulean
