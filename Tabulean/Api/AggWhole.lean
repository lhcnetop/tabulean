import Tabulean.Api.TextBest
import Tabulean.Api.AggGroup
import Tabulean.Api.FirstDirect
import Tabulean.Compute.WholeIx

/-! # `agg` no frame todo, com prova

`AggExpr.whole` calcula uma agregação sobre todas as linhas. As do kernel (`sum`, `min`, `max`,
`mean` de `float64`, `count`, `null_count`, `len`) usam `GAgg.whole` sobre a coluna e
`Bitmap.ones` para os não nulos; o par é o mesmo da especificação do `group_by` com um grupo só,
então `Kern.ok` dá o resultado. `mean` de inteiros e `std` dobram a coluna em sequência (`Direct`). `first`
e `last` leem uma linha e `n_unique` conta as 1ªs ocorrências, por hash (`PerGroup.whole`). As outras aplicam
a definição à lista de valores da coluna, sem montar linhas.

`Aggs.whole` aproveita o passe de uma coluna para as agregações seguintes sobre ela (`findPass`). -/

namespace Tabulean
open GAgg

section
variable {t : DType} {n : Nat}

/-- Valores de uma coluna, com a linha de cada um. -/
def Column.posVals (v : Column t n) : List (Option t.Val × Nat) := (List.finRange n).map fun i => (v.get i, i.val)

/-- Não nulos de uma coluna. -/
def Column.cnt (v : Column t n) : UInt64 := match v.valid with | none => UInt64.ofNat n | some b => b.ones

theorem Column.cnt_eq (v : Column t n) : v.cnt = cntOf v.posVals := by
  unfold Column.cnt cntOf Column.posVals
  rw [List.filter_map, List.length_map]
  cases h : v.valid with
  | none =>
    rw [List.filter_eq_self.mpr (fun i _ => by simp [Column.get_eq_validAt, Column.validAt, h]), List.length_finRange]
  | some b =>
    simp only [Bitmap.ones_eq]
    congr 2
    apply List.filter_congr; intro i _
    simp only [Function.comp, Column.get_eq_validAt, Column.validAt, h]
    cases b.get i <;> rfl

/-- `whole` com um laço para coluna sem nulos e outro para coluna com nulos. -/
@[inline] def Column.wholeWith (v : Column t n) (op : Op) (vx : Fin n → UInt64) (T : Nat) : UInt64 :=
  match v.valid with
  | none => whole op (fun _ => true) vx T
  | some b => whole op (fun i => b.get i) vx T

theorem Column.wholeWith_eq (v : Column t n) (op : Op) (vx : Fin n → UInt64) (T : Nat) :
    v.wholeWith op vx T = (op.blocks ((List.finRange n).map fun i => (if v.validAt i then some (vx i) else none, i.val))).1 := by
  unfold Column.wholeWith
  cases h : v.valid with
  | none => exact whole_eq op _ vx _ (fun i => by simp [Column.validAt, h]) T
  | some b => exact whole_eq op _ vx _ (fun i => by simp [Column.validAt, h]) T

/-- `wholeWith` de `float64`, com os laços de `WholeIx`: a soma, ou o maior (`some true`) ou o menor. -/
@[inline] def Column.wholeF (v : Column .float64 n) (mx : Option Bool) (T : Nat) : UInt64 :=
  have hn : n < USize.size := by have := v.data.lt_usize; rw [v.data.size_eq] at this; have : n * 8 < USize.size := this; omega
  let vx := fun (k : USize) (h : k.toNat < n) => Buf.getOff v.data 0 0 rfl k (by omega)
  match mx, v.valid with
  | none, none => sumIx (fun _ => true) vx hn T
  | none, some b => sumIx (fun i => b.get i) vx hn T
  | some mx, none => extIx mx (fun _ => true) vx hn T
  | some mx, some b => extIx mx (fun i => b.get i) vx hn T

theorem Column.wholeF_eq (v : Column .float64 n) (mx : Option Bool) (T : Nat) :
    v.wholeF mx T = v.wholeWith (match mx with | none => .sumF | some true => .maxF | some false => .minF) (fun i => Buf.get v.data i) T := by
  have e : ∀ (k : USize) (h : k.toNat < n), Buf.getOff v.data 0 0 rfl k (by omega) = Buf.get v.data ⟨k.toNat, h⟩ := fun k h => by
    simp only [Buf.getOff_eq, Nat.zero_add]
  unfold wholeF wholeWith
  cases mx with
  | none => cases v.valid <;> exact sumIx_eq _ _ _ e _ T
  | some mx => cases mx <;> cases v.valid <;> exact extIx_eq _ _ _ _ e _ T

theorem length_distinct_map {α β : Type} [BEq α] [BEq β] (g : α → β) (hg : ∀ a b, (a == b) = (g a == g b)) (xs : List α) :
    (distinct (xs.map g)).length = (distinct xs).length := by
  have key : ∀ acc : List α, (xs.map g).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) (acc.map g) =
      (xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).map g := by
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      have hc : (acc.map g).contains (g x) = acc.contains x := by
        rw [List.contains_eq_any_beq, List.contains_eq_any_beq, List.any_map]
        congr 1; funext a; exact (hg _ _).symm
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih, hc]
      split
      · rfl
      · rw [List.map_append]; rfl
  have := congrArg List.length (key [])
  rwa [List.length_map] at this

/-- Linha de uma coluna só. -/
def oneRow (a : Option t.Val) : Row [("v", t)] := (a, ())

/-- `first`, `last` e `n_unique` de uma coluna inteira. -/
def PerGroup.whole (v : Column t n) (h : n * 8 < USize.size) (h31 : n < 2 ^ 31) (T : Nat) :
    {u : DType} → {f : List (Option t.Val × Nat) → Option u.Val} → PerGroup f → Option { r : Option u.Val // r = f v.posVals }
  | _, _, .first => some ⟨if h : 0 < n then v.get ⟨0, h⟩ else none, by
      unfold Column.posVals
      split
      · rename_i h
        show _ = ((List.finRange n).map fun i => (v.get i, i.val)).head?.bind _
        rw [List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h)]; simp
      · have : n = 0 := by omega
        subst this; rfl⟩
  | _, _, .last => some ⟨if h : 0 < n then v.get ⟨n - 1, by omega⟩ else none, by
      unfold Column.posVals
      split
      · rename_i h
        show _ = ((List.finRange n).map fun i => (v.get i, i.val)).getLast?.bind _
        rw [List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_finRange]; omega)]; simp
      · have : n = 0 := by omega
        subst this; rfl⟩
  | _, _, .nUnique =>
    let cs : Cols [("v", t)] n := .cons "v" v .nil
    some ⟨some (Int64.ofNat (firstRowsD cs h T).size), by
      rw [firstRowsD_eq cs h (by omega)]
      have e := congrArg List.length (distinct_firstRows cs h (by omega) T)
      rw [List.length_map, Array.length_toList] at e
      have h1 : (List.finRange n).map cs.row = ((List.finRange n).map v.get).map oneRow := by rw [List.map_map]; rfl
      have h2 : v.posVals.map (·.1) = (List.finRange n).map v.get := by rw [Column.posVals, List.map_map]; rfl
      rw [h1, length_distinct_map oneRow (fun a b => (Bool.and_true _).symm), ← h2] at e
      exact congrArg (fun k => some (Int64.ofNat k)) e⟩
  | _, _, .moments .. => none
  | _, _, .best mx hf => some ⟨bestVal v (v.bestRowT mx T), by
      rw [v.bestRowT_eq h31, hf, Column.posVals, List.filterMap_map]; rfl⟩
  | _, _, .quant q m conv hf =>
    let p := Parts.one n h
    match p.quantCol q m (conv.run h v) h h31 T with
    | none => none
    | some ⟨r, hr⟩ => some ⟨r.get ⟨0, Nat.one_pos⟩, by
        rw [hr, hf]
        refine congrArg (Quant.quantL q m) ?_
        have e : p.rowsOf 0 = List.finRange n := by
          unfold Parts.rowsOf
          rw [List.filter_eq_self]
          intro i _
          simp [p, Parts.one, Parts.g]
        show (p.rowsOf 0).filterMap _ = _
        rw [e]; exact filterMap_toF conv h v _⟩

theorem KernIn.serves_self (a : KernIn t) : a.serves a = true := by
  cases a <;> simp [KernIn.serves]

/-- Um laço que acumula o valor codificado de cada linha: `wholeWith` na coluna toda, `cutAgg` nas linhas de um filtro. -/
abbrev OpLoop (n : Nat) := Op → (Fin n → UInt64) → UInt64

/-- 1ª palavra do par de `min` ou `max` (`mx`) numa coluna de tipo exato: um laço `W` por representação. -/
@[inline] def Column.extBy (v : Column t n) (mx : Bool) (W : OpLoop n) : UInt64 := go t.prim v.data
where
  @[inline] go : (p : Prim) → p.layout.Store n → UInt64
  | .bool, d =>
    if mx then W .maxU (fun i => Prim.ordCode .bool (Layout.load .bit d i))
    else W .minU (fun i => Prim.ordCode .bool (Layout.load .bit d i))
  | .int32, d =>
    if mx then W .maxU (fun i => Prim.ordCode .int32 (Layout.load .w32 d i))
    else W .minU (fun i => Prim.ordCode .int32 (Layout.load .w32 d i))
  | .int8, d =>
    if mx then W .maxU (fun i => Prim.ordCode .int8 (Layout.load .w8 d i))
    else W .minU (fun i => Prim.ordCode .int8 (Layout.load .w8 d i))
  | .int16, d =>
    if mx then W .maxU (fun i => Prim.ordCode .int16 (Layout.load .w16 d i))
    else W .minU (fun i => Prim.ordCode .int16 (Layout.load .w16 d i))
  | .uint8, d =>
    if mx then W .maxU (fun i => Prim.ordCode .uint8 (Layout.load .w8 d i))
    else W .minU (fun i => Prim.ordCode .uint8 (Layout.load .w8 d i))
  | .uint16, d =>
    if mx then W .maxU (fun i => Prim.ordCode .uint16 (Layout.load .w16 d i))
    else W .minU (fun i => Prim.ordCode .uint16 (Layout.load .w16 d i))
  | .uint32, d =>
    if mx then W .maxU (fun i => Prim.ordCode .uint32 (Layout.load .w32 d i))
    else W .minU (fun i => Prim.ordCode .uint32 (Layout.load .w32 d i))
  | .uint64, d =>
    if mx then W .maxU (fun i => Prim.ordCode .uint64 (Layout.load .w64 d i))
    else W .minU (fun i => Prim.ordCode .uint64 (Layout.load .w64 d i))
  | .int64, d =>
    if mx then W .maxU (fun i => Prim.ordCode .int64 (Layout.load .w64 d i))
    else W .minU (fun i => Prim.ordCode .int64 (Layout.load .w64 d i))
  | _, _ => 0

theorem Column.extBy_eq (v : Column t n) (ht : t.prim.exact = true) (mx : Bool) (W : OpLoop n) :
    v.extBy mx W = W (.extU mx) (fun i => t.prim.ordCode (t.layout.load v.data i)) := by
  have : ∀ (p : Prim) (_ : p.exact = true) (d : p.layout.Store n),
      Column.extBy.go mx W p d = W (.extU mx) (fun i => p.ordCode (p.layout.load d i)) := fun p hp d => by
    cases p <;> first | (cases mx <;> rfl) | cases hp
  exact this _ ht _

/-- 1ª palavra do par da soma em 64 bits dos inteiros de `Prim.sums64`: um laço `W` por representação. -/
@[inline] def Column.sumBy (v : Column t n) (W : OpLoop n) : UInt64 := go t.prim v.data
where
  @[inline] go : (p : Prim) → p.layout.Store n → UInt64
  | .int8, d => W .sumI (fun i => Prim.wide .int8 (Layout.load .w8 d i))
  | .int16, d => W .sumI (fun i => Prim.wide .int16 (Layout.load .w16 d i))
  | .uint8, d => W .sumI (fun i => Prim.wide .uint8 (Layout.load .w8 d i))
  | .uint16, d => W .sumI (fun i => Prim.wide .uint16 (Layout.load .w16 d i))
  | .uint32, d => W .sumI (fun i => Prim.wide .uint32 (Layout.load .w32 d i))
  | .uint64, d => W .sumI (fun i => Prim.wide .uint64 (Layout.load .w64 d i))
  | _, _ => 0

theorem Column.sumBy_eq (v : Column t n) (ht : t.prim.sums64 = true) (W : OpLoop n) :
    v.sumBy W = W .sumI (fun i => t.prim.wide (t.layout.load v.data i)) := by
  have : ∀ (p : Prim) (_ : p.sums64 = true) (d : p.layout.Store n),
      Column.sumBy.go W p d = W .sumI (fun i => p.wide (p.layout.load d i)) := fun p hp d => by
    cases p <;> first | rfl | cases hp
  exact this _ ht _

/-- `extBy` da coluna toda. -/
def Column.wholeExt (v : Column t n) (mx : Bool) (T : Nat) : UInt64 := v.extBy mx fun op vx => v.wholeWith op vx T

/-- `sumBy` da coluna toda. -/
def Column.wholeN (v : Column t n) (T : Nat) : UInt64 := v.sumBy fun op vx => v.wholeWith op vx T

/-- Só contar não mexe na 1ª palavra. -/
theorem blocks_count_fst (l : List (Option UInt64 × Nat)) : (Op.count.blocks l).1 = 0 := by
  have hO : ∀ p e, (Op.count.addO p e).1 = p.1 := by intro p e; unfold Op.addO; cases e.1 <;> rfl
  have : ∀ (l : List (Option UInt64 × Nat)) s, s.1.1 = 0 → (∀ c, s.2 = some c → c.2.1 = 0) →
      (Op.count.fin (l.foldl Op.count.step s)).1 = 0 := by
    intro l
    induction l with
    | nil => intro s h1 _; obtain ⟨a, c⟩ := s; cases c <;> exact h1
    | cons e l ih =>
      intro s h1 h2
      rw [List.foldl_cons]
      obtain ⟨a, c⟩ := s
      cases c with
      | none => exact ih _ h1 (by intro c hc; cases hc; exact hO _ _)
      | some c =>
        obtain ⟨b, p⟩ := c
        simp only [Op.step]
        split
        · exact ih _ h1 (by intro c hc; cases hc; exact (hO _ _).trans (h2 _ rfl))
        · exact ih _ h1 (by intro c hc; cases hc; exact hO _ _)
  exact this l _ rfl (by intro c hc; cases hc)

/-- 1ª palavra do par de uma coluna. -/
def KernIn.wholeS : {t : DType} → KernIn t → Column t n → Nat → UInt64
  | _, .sumF, v, T => v.wholeF Option.none T
  | _, .sum64, v, T => v.wholeWith .sumI (fun i => (DType.load .int64 v.data i).toUInt64) T
  | _, .sum32, v, T => v.wholeWith .sumI (fun i => (DType.load .int32 v.data i).toInt64.toUInt64) T
  | _, .sumN _, v, T => v.wholeN T
  | _, .ext mx _, v, T => v.wholeExt mx T
  | _, .extF true, v, T => v.wholeF (some true) T
  | _, .extF false, v, T => v.wholeF (some false) T
  | _, .valid, _, _ | _, .none, _, _ => 0

theorem KernIn.wholeS_eq (kd : KernIn t) (v : Column t n) (T : Nat) : kd.wholeS v T = (kd.pair v.posVals).1 := by
  have go : ∀ (op : Op) (vx : Fin n → UInt64) (en : t.Val → UInt64),
      (∀ i p, op.add p (vx i) = op.add p (en (t.load v.data i))) →
      v.wholeWith op vx T = (op.blocks (v.posVals.map fun r => (r.1.map en, r.2))).1 := by
    intro op vx en h
    rw [Column.wholeWith_eq, Column.posVals, List.map_map]
    congr 1
    refine op.blocks_congr _ _ (fun i => (v.get i).map en) (·.val) fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt i with
    | false => rfl
    | true => exact h i p
  cases kd with
  | sumF =>
    refine (v.wholeF_eq Option.none T).trans (go .sumF _ _ fun i p => ?_)
    show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data i)))
    simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  | sum64 => exact go .sumI _ _ fun _ _ => rfl
  | sum32 => exact go .sumI _ _ fun _ _ => rfl
  | @sumN t ht =>
    refine (v.sumBy_eq ht fun op vx => v.wholeWith op vx T).trans (go .sumI _ _ fun i _ => ?_)
    show _ = Op.add _ _ (t.prim.wide (t.toRaw (t.load v.data i)))
    rw [t.load_eq, t.toRaw_ofRaw (Prim.exact_of_sums64 ht)]
  | @ext t mx ht =>
    refine (v.extBy_eq ht mx fun op vx => v.wholeWith op vx T).trans (go _ _ _ fun i _ => ?_)
    show _ = Op.add _ _ (t.prim.ordCode (t.toRaw (t.load v.data i)))
    rw [t.load_eq, t.toRaw_ofRaw ht]
  | extF mx =>
    cases mx with
    | false => exact (v.wholeF_eq (Option.some false) T).trans (go _ _ _ fun _ p => extF_add_bits false p _)
    | true => exact (v.wholeF_eq (Option.some true) T).trans (go _ _ _ fun _ p => extF_add_bits true p _)
  | valid | none =>
    exact (blocks_count_fst _).symm

end

section
variable {σ : Schema} (df : DataFrame σ)

/-- Passe já feito sobre uma coluna do frame, em que `L` dá os valores percorridos. -/
structure PassOn (L : (t : DType) → Column t df.nrows → List (Option t.Val × Nat)) where
  src : Src σ
  s : UInt64
  c : UInt64
  ok : (s, c) = src.kd.pair (L _ (df.cols.getIdx src.ix))

/-- Passe já feito sobre todas as linhas de uma coluna do frame. -/
abbrev Pass := PassOn df fun _ v => v.posVals

/-- Passe feito para a mesma coluna e que serve para `kd`. -/
def findPass {L : (t : DType) → Column t df.nrows → List (Option t.Val × Nat)} {t : DType} (ix : Idx σ t) (kd : KernIn t) : List (PassOn df L) →
    Option { p : UInt64 × UInt64 // kd.Sees (L _ (df.cols.getIdx ix)) p.1 p.2 }
  | [] => none
  | ⟨⟨t', ix', kd'⟩, s, c, ok⟩ :: ps =>
    if h : ix'.toNat = ix.toNat then
      have e : (⟨t', ix'⟩ : Σ t, Idx σ t) = ⟨t, ix⟩ := Idx.eq_of_toNat ix' ix h
      have et : t' = t := congrArg Sigma.fst e
      if hk : (et ▸ kd').serves kd = true then
        some ⟨(s, c), by
          cases e
          have := KernIn.sees_of_serves kd' kd hk (L _ (df.cols.getIdx ix))
          rw [← ok] at this; exact this⟩
      else findPass ix kd ps
    else findPass ix kd ps

/-- Linhas do frame com as posições. -/
theorem zipIdx_toRows : df.toRows.zipIdx = (List.finRange df.nrows).map fun i => (df.row i, i.val) := by
  apply List.ext_getElem <;> simp [DataFrame.toRows]

theorem posVals_evalColT {t : DType} (e : Expr σ t) (T : Nat) : (e.evalColT df T).posVals = (e.evalCol df).posVals := by
  simp only [Column.posVals, Expr.get_evalColT]

theorem posVals_evalCol {t : DType} (e : Expr σ t) :
    (e.evalCol df).posVals = df.toRows.zipIdx.map fun r => (e.eval r.1, r.2) := by
  rw [Column.posVals, evalCol_get, zipIdx_toRows, List.map_map]; rfl

/-- Uma agregação sobre o frame todo. -/
def AggExpr.whole (hn : df.nrows < 2 ^ 31) (T : Nat) {u : DType} (a : AggExpr σ u) (ps : List (Pass df)) :
    List (Pass df) × { v : Option u.Val // v = a.eval df.toRows.zipIdx } :=
  have hlen : (df.toRows.zipIdx.map fun r => (a.e.eval r.1, r.2)).length = df.nrows := by
    simp [DataFrame.length_toRows]
  match a.kern with
  | none => match a.direct with
   | some d => (ps, ⟨d.run (a.e.evalColT df T), (d.ok _).trans (congrArg a.f ((posVals_evalColT df a.e T).trans (posVals_evalCol df a.e)))⟩)
   | none => match a.group.bind (PerGroup.whole (a.e.evalColT df T) df.small hn T) with
    | some r => (ps, ⟨r.1, r.2.trans (congrArg a.f ((posVals_evalColT df a.e T).trans (posVals_evalCol df a.e)))⟩)
    | none =>
    let ev := a.e.evalFn df
    (ps, ⟨a.f ((List.finRange df.nrows).map fun i => (ev i, i.val)), by
      rw [AggExpr.eval, zipIdx_toRows, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      exact congrArg (·, i.val) (Expr.evalFn_eq a.e df i)⟩)
  | some kr =>
    match hk : kr.kind with
    | .none => (ps, ⟨kr.out (UInt64.ofNat df.nrows) 0 0, by
        rw [AggExpr.eval, kr.ok _ (by rw [hlen]; exact hn) 0 0 (by rw [hk]; exact trivial), hlen]⟩)
    | _ =>
      match he : a.e with
      | .col ix =>
        have hc : (df.cols.getIdx ix).posVals = df.toRows.zipIdx.map fun r => (a.e.eval r.1, r.2) := by
          rw [← posVals_evalCol, he]; rfl
        match findPass df ix kr.kind ps with
        | some ⟨(s, c), h⟩ => (ps, ⟨kr.out (UInt64.ofNat df.nrows) s c, by
            rw [AggExpr.eval, kr.ok _ (by rw [hlen]; exact hn) s c (by rw [← hc]; exact h), hlen]⟩)
        | none =>
          let v := df.cols.getIdx ix
          let s := kr.kind.wholeS v T
          let c := v.cnt
          have h : (s, c) = kr.kind.pair v.posVals :=
            Prod.ext (kr.kind.wholeS_eq v T) (v.cnt_eq.trans (kr.kind.pair_snd _).symm)
          (⟨⟨_, ix, kr.kind⟩, s, c, h⟩ :: ps, ⟨kr.out (UInt64.ofNat df.nrows) s c, by
            rw [AggExpr.eval, kr.ok _ (by rw [hlen]; exact hn) s c (by
              rw [← hc, show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h]
              exact KernIn.sees_of_serves _ _ (KernIn.serves_self _) _), hlen]⟩)
      | _ =>
        let v := a.e.evalColT df T
        let s := kr.kind.wholeS v T
        let c := v.cnt
        have h : (s, c) = kr.kind.pair v.posVals :=
          Prod.ext (kr.kind.wholeS_eq v T) (v.cnt_eq.trans (kr.kind.pair_snd _).symm)
        (ps, ⟨kr.out (UInt64.ofNat df.nrows) s c, by
          rw [AggExpr.eval, kr.ok _ (by rw [hlen]; exact hn) s c (by
            rw [← posVals_evalCol, ← posVals_evalColT df a.e T, show s = _ from congrArg Prod.fst h, show c = _ from congrArg Prod.snd h]
            exact KernIn.sees_of_serves _ _ (KernIn.serves_self _) _), hlen]⟩)

/-- Todas as agregações, como colunas de uma linha. -/
def Aggs.whole (hn : df.nrows < 2 ^ 31) (T : Nat) : {α : Schema} → (as : Aggs σ α) → List (Pass df) →
    { cs : Cols α 1 // cs.row 0 = as.eval df.toRows.zipIdx }
  | [], .nil, _ => ⟨.nil, rfl⟩
  | (_, u) :: _, .cons nm a rest, ps =>
    let (ps, v) := a.whole df hn T ps
    let cs := rest.whole hn T ps
    ⟨.cons nm (Column.ofFn 1 (fun _ => v.1) (Nat.lt_of_lt_of_le (by decide) USize.le_size)) cs.1, by
      show ((Column.ofFn 1 (fun _ => v.1) _).get 0, cs.1.row 0) = _
      rw [Column.get_ofFn, v.2, cs.2, show u.canon = id from funext u.canon_id, Option.map_id]; rfl⟩

end
end Tabulean
