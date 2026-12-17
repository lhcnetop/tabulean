import Tabulean.Api.AggCarry
import Tabulean.Api.Concat
import Tabulean.Api.GroupAppend
import Tabulean.Api.Lazy

/-! # `group_by` em pedaços

`Acc` guarda o que já se sabe dos grupos: as chaves, na ordem em que apareceram, e um estado por agregação
(`Api/AggCarry.lean`). `Acc.push` recebe mais alguns frames e continua; `Acc.finish` dá a tabela de resultado. As linhas já
vistas não ficam na memória.

`Acc.OK acc xs` diz que `acc` descreve as linhas `xs`. `push` leva de `xs` a `xs` mais as linhas novas, e
`finish` dá exatamente `groupRows` das linhas vistas. Qualquer agregação do kernel serve (`Aggs.canStream`).
Um `none` quer dizer que algo não coube ou não conferiu, e quem chama segue pelo caminho de sempre. -/

namespace Tabulean
namespace AggStream
open GAgg (Op)
open AggCarry GroupAppend

variable {σ κ : Schema}

/-! ## O que o estado descreve -/

/-- Os estados `a` descrevem os grupos `K` das linhas `xs`, para os valores `w`. -/
def CellsOK (op : Op) (w : Row σ → Option UInt64) (key : Row σ → Row κ) (K : DataFrame κ) (xs : List (Row σ)) (a : ByteArray) : Prop :=
  a.size = K.nrows * 40 ∧ ∀ j : Fin K.nrows,
    cellAt a j.val = ((xs.zipIdx.filter fun r => key r.1 == K.row j).map fun r => (w r.1, r.2)).foldl op.step cell0

theorem row_of_toRows {K K' : DataFrame κ} {N : List (Row κ)} (h : K'.toRows = K.toRows ++ N) (j : Nat) (hj : j < K.nrows) :
    ∃ hj' : j < K'.nrows, K'.row ⟨j, hj'⟩ = K.row ⟨j, hj⟩ := by
  have hl := congrArg List.length h
  rw [List.length_append, DataFrame.length_toRows, DataFrame.length_toRows] at hl
  refine ⟨by omega, ?_⟩
  have := congrArg (·[j]?) h
  simp only [DataFrame.toRows] at this
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simpa using hj)] at this
  simpa using this

/-- Entram grupos que nenhuma linha vista tem. -/
theorem CellsOK.grow {op : Op} {w : Row σ → Option UInt64} {key : Row σ → Row κ} {K K' : DataFrame κ} {xs : List (Row σ)} {a : ByteArray}
    (H : CellsOK op w key K xs a) {N : List (Row κ)} (hK : K'.toRows = K.toRows ++ N)
    (hN : ∀ k ∈ N, ∀ x ∈ xs, (key x == k) = false) (hs : K'.nrows * 40 < USize.size) : CellsOK op w key K' xs (grow a K'.nrows) := by
  have hl := congrArg List.length hK
  rw [List.length_append, DataFrame.length_toRows, DataFrame.length_toRows] at hl
  obtain ⟨h1, h2⟩ := cell_grow H.1 (by omega : K.nrows ≤ K'.nrows) hs
  refine ⟨h1, fun j => ?_⟩
  rw [h2 j.val j.isLt]
  split
  · rename_i hj
    obtain ⟨hj', e⟩ := row_of_toRows hK j.val hj
    rw [H.2 ⟨j.val, hj⟩, show K'.row j = K.row ⟨j.val, hj⟩ from e]
  · rename_i hj
    have hm : K'.row j ∈ N := by
      have := congrArg (·[j.val]?) hK
      simp only [DataFrame.toRows] at this
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_getElem (by simp)] at this
      simp only [List.getElem_ofFn] at this
      exact List.mem_of_getElem? this.symm
    have : xs.zipIdx.filter (fun r => key r.1 == K'.row j) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      rw [hN _ hm r.1 (by
        have := List.mem_map_of_mem (f := Prod.fst) hr
        rwa [List.zipIdx_map_fst] at this)]
      exact Bool.false_ne_true
    rw [this]; rfl

/-- O grupo de cada linha do frame `d`, entre as chaves `K`. -/
def GroupIds (key : Row σ → Row κ) (K : DataFrame κ) (d : DataFrame σ) : Type :=
  { ids : Buf UInt32 d.nrows // (∀ i, (ids.get i).toNat < K.nrows) ∧
    ∀ i (j : Fin K.nrows), ((ids.get i).toNat == j.val) = (key (d.row i) == K.row j) }

/-- As linhas de mais um frame. -/
theorem CellsOK.carry {op : Op} {w : Row σ → Option UInt64} {key : Row σ → Row κ} {K : DataFrame κ} {xs : List (Row σ)} {a : ByteArray}
    (H : CellsOK op w key K xs a) {d : DataFrame σ} (g : GroupIds key K d)
    (r : Carried op K.nrows g.1 xs.length a (fun i => w (d.row i))) : CellsOK op w key K (xs ++ d.toRows) r.1 := by
  refine ⟨r.2.1, fun j => ?_⟩
  rw [r.2.2 j.val j.isLt, H.2 j, List.zipIdx_append, List.filter_append, List.map_append, List.foldl_append]
  congr 1
  have e : d.toRows.zipIdx (0 + xs.length) = (List.finRange d.nrows).map fun i => (d.row i, xs.length + i.val) := by
    apply List.ext_getElem <;> simp [DataFrame.toRows]
  rw [e, List.filter_map, List.map_map]
  unfold feed
  congr 1
  exact List.filter_congr fun i _ => g.2.2 i j

/-! ## Numerar as chaves -/

theorem firsts_rows {n : Nat} {cs : Cols κ n} {p : Parts n} (hp : p.For cs) (fi : FirstIds p.g) :
    fi.firsts.toList.map cs.row = distinct ((List.finRange n).map cs.row) := by
  rw [fi.order]
  exact @map_distinct (Fin n) (Row κ) ⟨fun a b => p.g a == p.g b⟩ _ cs.row (fun i j => hp i j) (List.finRange n)

theorem size_firsts {n : Nat} {g : Fin n → Nat} (fi : FirstIds g) : fi.firsts.size ≤ n := by
  rw [← Array.length_toList, fi.order]
  have := @DataFrame.length_distinct_le (Fin n) ⟨fun a b => g a == g b⟩ (List.finRange n)
  rwa [List.length_finRange] at this

/-- As linhas distintas de `D`, na ordem em que aparecem, e qual delas é cada linha. -/
structure Uniq (D : DataFrame κ) where
  U : DataFrame κ
  ids : Buf UInt32 D.nrows
  rows : U.toRows = distinct D.toRows
  lt : ∀ i, (ids.get i).toNat < U.nrows
  same : ∀ i, (U.row ⟨(ids.get i).toNat, lt i⟩ == D.row i) = true

def uniq? (D : DataFrame κ) (T : Nat) : Option (Uniq D) :=
  if h0 : D.nrows = 0 then
    -- comum depois de um filtro: o pedaço ficou sem linhas
    have no : ∀ i : Fin D.nrows, False := fun i => absurd i.isLt (by omega)
    some { U := D, ids := Buf.ofFn D.nrows (fun _ => 0) (by have := D.small; show _ * 4 < _; omega)
           rows := by
            have : D.toRows = [] := List.eq_nil_of_length_eq_zero (by rw [DataFrame.length_toRows, h0])
            rw [this]; rfl
           lt := fun i => (no i).elim, same := fun i => (no i).elim }
  else if h32 : D.nrows < 2 ^ 32 then
    match hp : partsOf D.cols D.small T with
    | none => none
    | some p =>
      have hf := partsOf_spec hp
      let fi := p.firstIds D.small h32
      have hm : fi.firsts.size * 8 < USize.size := by have := size_firsts fi; have := D.small; omega
      have hr : (D.takeArr fi.firsts hm T).toRows = fi.firsts.toList.map D.row := DataFrame.toRows_takeArr ..
      have key : ∀ i, ∃ h : (fi.ids.get i).toNat < fi.firsts.size, p.g fi.firsts[(fi.ids.get i).toNat] = p.g i := fun i => by
        obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.mp (fi.same i)
        obtain ⟨h, e3⟩ := Array.getElem?_eq_some_iff.mp e1
        exact ⟨h, by rw [e3, e2]⟩
      some { U := D.takeArr fi.firsts hm T, ids := fi.ids
             rows := by
              rw [hr]
              refine (firsts_rows hf fi).trans (congrArg distinct ?_)
              apply List.ext_getElem <;> simp [DataFrame.toRows, DataFrame.row]
             lt := fun i => (key i).1
             same := fun i => by
              obtain ⟨h, e⟩ := key i
              have e2 : (D.takeArr fi.firsts hm T).row ⟨(fi.ids.get i).toNat, h⟩ = D.row fi.firsts[(fi.ids.get i).toNat] := by
                have := congrArg (·[(fi.ids.get i).toNat]?) hr
                simp only [DataFrame.toRows] at this
                rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h), List.getElem?_eq_getElem (by simpa using h)] at this
                simpa using this
              rw [e2]
              show (D.cols.row _ == D.cols.row i) = true
              rw [← hf]; exact beq_iff_eq.mpr e }
  else none

/-- As chaves das linhas de um frame. -/
def keyFrame (ks : Exprs σ κ) (d : DataFrame σ) (T : Nat) : DataFrame κ := ⟨d.nrows, ks.evalColsT d T, d.small⟩

theorem toRows_keyFrame (ks : Exprs σ κ) (d : DataFrame σ) (T : Nat) : (keyFrame ks d T).toRows = d.toRows.map ks.evalRow := by
  apply List.ext_getElem
  · simp [DataFrame.toRows, keyFrame]
  · intro i h1 h2; simp [DataFrame.toRows, keyFrame, DataFrame.row]

/-- Um frame com as chaves dele já numeradas. -/
structure Chunk (ks : Exprs σ κ) where
  d : DataFrame σ
  T : Nat
  u : Uniq (keyFrame ks d T)

/-- Prepara um frame. É a parte que não depende dos outros. -/
def chunk? (ks : Exprs σ κ) (d : DataFrame σ) (T : Nat) : Option { c : Chunk ks // c.d = d } :=
  (uniq? (keyFrame ks d T) T).map fun u => ⟨⟨d, T, u⟩, rfl⟩

/-- Dois grupos de chaves distintas não são iguais. -/
theorem distinct_rows_inj {K : DataFrame κ} {l : List (Row κ)} (h : K.toRows = distinct l) (i j : Fin K.nrows)
    (e : (K.row i == K.row j) = true) : i = j := by
  have hn : (K.toRows.map Row.enc).Nodup := by rw [h, map_distinct Row.enc Row.enc_spec]; exact nodup_distinct _
  rw [Row.enc_spec, beq_iff_eq] at e
  apply Fin.ext
  have hl : (K.toRows.map Row.enc).length = K.nrows := by simp [DataFrame.length_toRows]
  refine (List.Nodup.getElem_inj hn (hi := by rw [hl]; exact i.isLt) (hj := by rw [hl]; exact j.isLt)).mp ?_
  simpa [DataFrame.toRows] using e

/-- O grupo, no total, de cada linha de um pedaço cujas chaves começam na posição `off` de `D`. -/
def globalIds {ks : Exprs σ κ} {D : DataFrame κ} (u : Uniq D) (c : Chunk ks) (off : Nat)
    (h : ∀ (l : Nat) (hl : l < c.u.U.nrows), ∃ h' : off + l < D.nrows, D.row ⟨off + l, h'⟩ = c.u.U.row ⟨l, hl⟩) :
    GroupIds ks.evalRow u.U c.d :=
  have hlt : ∀ i : Fin c.d.nrows, off + (c.u.ids.get i).toNat < D.nrows := fun i => (h _ (c.u.lt i)).1
  ⟨Buf.ofFn c.d.nrows (fun i => u.ids.get ⟨off + (c.u.ids.get i).toNat, hlt i⟩) (by have := c.d.small; show _ * 4 < _; omega), by
    refine ⟨fun i => by rw [Buf.get_ofFn]; exact u.lt _, fun i j => ?_⟩
    rw [Buf.get_ofFn]
    have e1 := u.same ⟨off + (c.u.ids.get i).toNat, hlt i⟩
    rw [(h _ (c.u.lt i)).2] at e1
    have e2 := c.u.same i
    have e3 : (keyFrame ks c.d c.T).row i = ks.evalRow (c.d.row i) := by simp [keyFrame, DataFrame.row]
    rw [e3] at e2
    rw [Row.enc_spec, beq_iff_eq] at e1 e2
    rw [Bool.eq_iff_iff, beq_iff_eq]
    constructor
    · intro e
      have : j = ⟨_, u.lt ⟨off + (c.u.ids.get i).toNat, hlt i⟩⟩ := Fin.ext e.symm
      subst this
      rw [Row.enc_spec, beq_iff_eq, e1, e2]
    · intro e
      rw [Row.enc_spec, beq_iff_eq] at e
      exact congrArg Fin.val (distinct_rows_inj u.rows ⟨_, u.lt _⟩ j (by rw [Row.enc_spec, beq_iff_eq, e1, e2, e]))⟩

/-! ## Um estado por agregação -/

/-- Os pedaços com o grupo de cada linha. -/
abbrev Parted (ks : Exprs σ κ) (K : DataFrame κ) := List ((d : DataFrame σ) × GroupIds ks.evalRow K d)

def Parted.rows {ks : Exprs σ κ} {K : DataFrame κ} (cs : Parted ks K) : List (Row σ) := cs.flatMap (·.1.toRows)

/-- Os valores de `e`, como o kernel os lê. -/
def seen {t : DType} (e : Expr σ t) (kd : KernIn t) (r : Row σ) : Option UInt64 := (e.eval r).map kd.enc

/-- Continua um estado por todos os pedaços, em ordem. -/
def runCells {t : DType} (e : Expr σ t) (kd : KernIn t) {ks : Exprs σ κ} {K : DataFrame κ} :
    (cs : Parted ks K) → (base : Nat) → (a : ByteArray) → Option { a' : ByteArray // ∀ xs : List (Row σ), xs.length = base →
      CellsOK kd.op (seen e kd) ks.evalRow K xs a → CellsOK kd.op (seen e kd) ks.evalRow K (xs ++ cs.rows) a' }
  | [], _, a => some ⟨a, fun xs _ H => by rw [Parted.rows, List.flatMap_nil, List.append_nil]; exact H⟩
  | ⟨d, g⟩ :: cs, base, a =>
    if h : base + d.nrows < 2 ^ 63 ∧ a.size = K.nrows * 40 ∧ a.size < USize.size then
      let v := e.evalCol d
      let r := carryCol kd v (ng := K.nrows) (ids := g.1) (base := base) (a := a) ⟨g.2.1, h.1, d.small, h.2.1, h.2.2⟩
      match runCells e kd cs (base + d.nrows) r.1 with
      | none => none
      | some ⟨a', H'⟩ => some ⟨a', fun xs hx H => by
          subst hx
          have e1 : (fun i => (v.get i).map kd.enc) = fun i => seen e kd (d.row i) := funext fun i => by
            show ((e.evalCol d).get i).map _ = _
            rw [Expr.get_evalCol, Expr.evalM_eq_eval]; rfl
          have := H' (xs ++ d.toRows) (by rw [List.length_append, DataFrame.length_toRows])
            (H.carry g (r.congr fun i p j => by rw [congrFun e1 i]))
          rwa [List.append_assoc] at this⟩
    else none

/-- Quem só conta linhas não lê valores. -/
def reads {t : DType} : KernIn t → Bool
  | .none => false
  | _ => true

/-- O estado `a` serve para a agregação. -/
def AggOK {u : DType} (f : AggExpr σ u) (key : Row σ → Row κ) (K : DataFrame κ) (xs : List (Row σ)) (a : ByteArray) : Prop :=
  ∃ kr, f.kern = some kr ∧ (reads kr.kind = true → CellsOK kr.kind.op (seen f.e kr.kind) key K xs a)

/-- As chaves `K'` são as de `K` e outras que as linhas `xs` não têm. -/
def Extends (key : Row σ → Row κ) (K K' : DataFrame κ) (xs : List (Row σ)) : Prop :=
  ∃ N, K'.toRows = K.toRows ++ N ∧ ∀ k ∈ N, ∀ x ∈ xs, (key x == k) = false

def pushAgg {u : DType} (f : AggExpr σ u) {ks : Exprs σ κ} (K K' : DataFrame κ) (cs : Parted ks K') (base : Nat) (a : ByteArray) :
    Option { a' : ByteArray // ∀ xs : List (Row σ), xs.length = base → Extends ks.evalRow K K' xs →
      AggOK f ks.evalRow K xs a → AggOK f ks.evalRow K' (xs ++ cs.rows) a' } :=
  match hk : f.kern with
  | none => none
  | some kr =>
    if hr : reads kr.kind = true then
      if hs : K'.nrows * 40 < USize.size then
        match runCells f.e kr.kind cs base (grow a K'.nrows) with
        | none => none
        | some ⟨a', H'⟩ => some ⟨a', fun xs hx ⟨N, h1, h2⟩ ⟨kr', e, H⟩ => by
            rw [hk] at e; cases e
            exact ⟨kr, hk, fun _ => H' xs hx ((H hr).grow h1 h2 hs)⟩⟩
      else none
    else some ⟨a, fun _ _ _ _ => ⟨kr, hk, fun h => absurd h hr⟩⟩

/-- Um estado por agregação, na ordem delas. -/
def AggsOK (key : Row σ → Row κ) (K : DataFrame κ) (xs : List (Row σ)) : {α : Schema} → Aggs σ α → List ByteArray → Prop
  | _, .nil, _ => True
  | _, .cons _ f as, s :: ss => AggOK f key K xs s ∧ AggsOK key K xs as ss
  | _, .cons .., [] => False

/-- Cada agregação na sua tarefa. Todas começam antes de esperar a primeira: quem espera é o `Thunk` devolvido (com o `get` no mesmo
corpo, ou com uma função no lugar do `Thunk`, as tarefas rodariam uma por vez). -/
def pushAggs {ks : Exprs σ κ} (K K' : DataFrame κ) (cs : Parted ks K') (base : Nat) (par : Bool) : {α : Schema} → (as : Aggs σ α) → (ss : List ByteArray) →
    Thunk (Option { ss' : List ByteArray // ∀ xs : List (Row σ), xs.length = base → Extends ks.evalRow K K' xs →
      AggsOK ks.evalRow K xs as ss → AggsOK ks.evalRow K' (xs ++ cs.rows) as ss' })
  | _, .nil, _ => .mk fun _ => some ⟨[], fun _ _ _ _ => trivial⟩
  | _, .cons .., [] => .mk fun _ => none
  | _, .cons _ f as, s :: ss =>
    let one := if par then Task.spawn fun _ => pushAgg f K K' cs base s else Task.pure (pushAgg f K K' cs base s)
    let rest := pushAggs K K' cs base par as ss
    .mk fun _ => match rest.get, one.get with
    | some ⟨ss', H'⟩, some ⟨s', H⟩ => some ⟨s' :: ss', fun xs hx he h => ⟨H xs hx he h.1, H' xs hx he h.2⟩⟩
    | _, _ => none

/-! ## O acumulador -/

/-- Conta as linhas de cada grupo. -/
def rowCount : AggExpr σ .int64 where
  name := "rows"
  e := Expr.lit (t := .bool) (some true)
  f := fun vs => some (Int64.ofNat (nonNull (vs.map (·.1))).length)
  kern := some Kern.count

structure Acc (ks : Exprs σ κ) {α : Schema} (as : Aggs σ α) where
  K : DataFrame κ
  /-- Linhas já vistas. -/
  total : Nat
  lens : ByteArray
  sts : List ByteArray

/-- `acc` descreve as linhas `xs`. -/
structure Acc.OK {ks : Exprs σ κ} {α : Schema} {as : Aggs σ α} (acc : Acc ks as) (xs : List (Row σ)) : Prop where
  keys : acc.K.toRows = distinct (xs.map ks.evalRow)
  total : acc.total = xs.length
  lens : AggOK rowCount ks.evalRow acc.K xs acc.lens
  sts : AggsOK ks.evalRow acc.K xs as acc.sts

/-- Toda agregação é do kernel? -/
def _root_.Tabulean.Aggs.canStream : {α : Schema} → Aggs σ α → Bool
  | _, .nil => true
  | _, .cons _ f as => f.kern.isSome && as.canStream

/-- Um estado vazio por agregação. -/
def noStates : {α : Schema} → Aggs σ α → List ByteArray
  | _, .nil => []
  | _, .cons _ _ as => ByteArray.empty :: noStates as

/-- Nenhuma linha vista. -/
def Acc.empty (ks : Exprs σ κ) {α : Schema} (as : Aggs σ α) : Acc ks as :=
  ⟨DataFrame.ofRows κ [], 0, ByteArray.empty, noStates as⟩

theorem cellsOK_empty {op : Op} {w : Row σ → Option UInt64} {key : Row σ → Row κ} {K : DataFrame κ} (h : K.nrows = 0) :
    CellsOK op w key K [] ByteArray.empty := ⟨by rw [h]; rfl, fun j => absurd j.isLt (by omega)⟩

theorem Acc.empty_ok (ks : Exprs σ κ) {α : Schema} (as : Aggs σ α) (h : as.canStream = true) : (Acc.empty ks as).OK [] := by
  have hK : (DataFrame.ofRows κ []).toRows = [] := by
    rw [DataFrame.toRows_ofRows _ _ (Nat.zero_le _)]; rfl
  have h0 : (DataFrame.ofRows κ []).nrows = 0 := by rw [← DataFrame.length_toRows, hK]; rfl
  refine ⟨hK, rfl, ⟨_, rfl, fun _ => cellsOK_empty h0⟩, ?_⟩
  show AggsOK ks.evalRow (DataFrame.ofRows κ []) [] as (noStates as)
  induction as with
  | nil => trivial
  | cons nm f as ih =>
    rw [Aggs.canStream, Bool.and_eq_true] at h
    obtain ⟨kr, hk⟩ := Option.isSome_iff_exists.mp h.1
    exact ⟨⟨kr, hk, fun _ => cellsOK_empty h0⟩, ih h.2⟩

/-- Os grupos, no total, das linhas de cada pedaço. As chaves dos pedaços estão em `D` a partir de `off`, na ordem deles.
Uma tarefa por pedaço, como em `pushAggs`. -/
def partAll {ks : Exprs σ κ} {D : DataFrame κ} (u : Uniq D) : (cs : List (Chunk ks)) → (off : Nat) →
    D.toRows.drop off = cs.flatMap (·.u.U.toRows) → Thunk { ps : Parted ks u.U // ps.rows = cs.flatMap (·.d.toRows) }
  | [], _, _ => .mk fun _ => ⟨[], rfl⟩
  | c :: cs, off, h =>
    have hc : ∀ (l : Nat) (hl : l < c.u.U.nrows), ∃ h' : off + l < D.nrows, D.row ⟨off + l, h'⟩ = c.u.U.row ⟨l, hl⟩ := fun l hl => by
      have := congrArg (·[l]?) h
      simp only [List.getElem?_drop, List.flatMap_cons] at this
      rw [List.getElem?_append_left (by rw [DataFrame.length_toRows]; exact hl)] at this
      have h2 : c.u.U.toRows[l]? = some (c.u.U.row ⟨l, hl⟩) := by simp [DataFrame.toRows, hl]
      rw [h2] at this
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp this
      rw [DataFrame.length_toRows] at h3
      exact ⟨h3, by rw [← h4]; simp [DataFrame.toRows]⟩
    let one := Task.spawn fun _ => globalIds u c off hc
    let rest := partAll u cs (off + c.u.U.nrows) (by
      rw [← List.drop_drop, h, List.flatMap_cons, List.drop_append_of_le_length (by rw [DataFrame.length_toRows]; exact Nat.le_refl _),
        List.drop_of_length_le (by rw [DataFrame.length_toRows]; exact Nat.le_refl _), List.nil_append])
    .mk fun _ => ⟨⟨c.d, one.get⟩ :: rest.get.1, by
      show List.flatMap _ (_ :: _) = _
      rw [List.flatMap_cons, List.flatMap_cons]; exact congrArg _ rest.get.2⟩

/-- **Mais alguns frames.** -/
def Acc.push {ks : Exprs σ κ} {α : Schema} {as : Aggs σ α} (acc : Acc ks as) (cs : List (Chunk ks)) (T : Nat) :
    Option { acc' : Acc ks as // ∀ xs, acc.OK xs → acc'.OK (xs ++ cs.flatMap (·.d.toRows)) } :=
  let ds := acc.K :: cs.map (·.u.U)
  if hm : (ds.map DataFrame.nrows).sum ≤ DataFrame.maxRows then
    let D := DataFrame.concat ds
    have hD : D.toRows = acc.K.toRows ++ cs.flatMap (·.u.U.toRows) := by
      rw [show D.toRows = ds.flatMap DataFrame.toRows from DataFrame.toRows_concat ds hm, List.flatMap_cons, List.flatMap_map]
    match uniq? D T with
    | none => none
    | some u =>
      let ps := (partAll u cs acc.K.nrows (by
        rw [hD, List.drop_append_of_le_length (by rw [DataFrame.length_toRows]; exact Nat.le_refl _),
          List.drop_of_length_le (by rw [DataFrame.length_toRows]; exact Nat.le_refl _), List.nil_append])).get
      match (pushAggs acc.K u.U ps.1 acc.total (decide (1 < T)) (.cons "" rowCount as) (acc.lens :: acc.sts)).get with
      | some ⟨lens :: sts, H⟩ =>
        some ⟨⟨u.U, acc.total + (cs.map (·.d.nrows)).sum, lens, sts⟩, fun xs ok => by
          have hK : u.U.toRows = distinct ((xs ++ cs.flatMap (·.d.toRows)).map ks.evalRow) := by
            rw [u.rows, hD, ok.keys, distinct_congr_append (distinct_distinct _), List.map_append, List.map_flatMap]
            exact distinct_flatMap Row.enc Row.enc_spec _ _ cs (fun c _ => by rw [c.u.rows, toRows_keyFrame]) _
          have he : Extends ks.evalRow acc.K u.U xs := by
            obtain ⟨N, e, hN⟩ := distinct_prefix (xs.map ks.evalRow) ((cs.flatMap (·.d.toRows)).map ks.evalRow)
            refine ⟨N, by rw [hK, List.map_append, e, ok.keys], fun k hk x hx => ?_⟩
            have := hN k hk
            rw [contains_distinct Row.enc Row.enc_spec, List.contains_eq_any_beq, List.any_eq_false] at this
            have := this _ (List.mem_map_of_mem hx)
            rw [Row.enc_spec] at this ⊢
            rw [Bool.eq_false_iff]; intro e; apply this; rw [beq_iff_eq] at e ⊢; exact e.symm
          have hl : acc.total = xs.length := ok.total
          obtain ⟨h1, h2⟩ := H xs hl.symm he ⟨ok.lens, ok.sts⟩
          rw [ps.2] at h1 h2
          refine ⟨hK, ?_, h1, h2⟩
          show acc.total + _ = _
          rw [hl, List.length_append, List.length_flatMap]
          simp only [DataFrame.length_toRows]⟩
      | _ => none
  else none

/-! ## O resultado -/

/-- As linhas de um grupo. -/
def rowsIn (key : Row σ → Row κ) (xs : List (Row σ)) (k : Row κ) : List (Row σ × Nat) := xs.zipIdx.filter fun r => key r.1 == k

theorem CellsOK.pair {t : DType} {e : Expr σ t} {kd : KernIn t} {key : Row σ → Row κ} {K : DataFrame κ} {xs : List (Row σ)} {a : ByteArray}
    (H : CellsOK kd.op (seen e kd) key K xs a) (j : Fin K.nrows) :
    kd.op.fin (cellAt a j.val) = kd.pair ((rowsIn key xs (K.row j)).map fun r => (e.eval r.1, r.2)) := by
  rw [H.2 j]
  unfold KernIn.pair Op.blocks rowsIn
  rw [List.map_map]; rfl

/-- Linhas do grupo `j`. -/
@[inline] def lenAt (a : ByteArray) (j : Nat) : UInt64 := (Op.count.fin (cellAt a j)).2

theorem lenAt_eq {key : Row σ → Row κ} {K : DataFrame κ} {xs : List (Row σ)} {a : ByteArray} (H : AggOK rowCount key K xs a) (j : Fin K.nrows) :
    lenAt a j.val = UInt64.ofNat (rowsIn key xs (K.row j)).length := by
  obtain ⟨kr, e, h⟩ := H
  cases e
  have := (h rfl).pair j
  unfold lenAt
  refine (congrArg Prod.snd this).trans ?_
  rw [KernIn.pair_snd, cntOf, List.filter_map, List.length_map]
  congr 2
  rw [List.filter_eq_self]
  intro r _; rfl

/-- A coluna de uma agregação. -/
def outCol {u : DType} (f : AggExpr σ u) (lens a : ByteArray) (m : Nat) (h : m * 8 < USize.size) : Column u m :=
  match f.kern with
  | none => Column.ofFnI m (fun _ => none) h
  | some kr =>
    if reads kr.kind then Column.ofFnI m (fun j => let p := kr.kind.op.fin (cellAt a j.val); kr.out (lenAt lens j.val) p.1 p.2) h
    else Column.ofFnI m (fun j => kr.out (lenAt lens j.val) 0 0) h

theorem get_ofFnI {t : DType} (n : Nat) (f : Fin n → Option t.Val) (h : n * 8 < USize.size) (i : Fin n) :
    (Column.ofFnI n f h).get i = f i := by
  refine (Column.get_ofFn ..).trans ?_
  rw [show t.canon = id from funext t.canon_id, Option.map_id]; rfl

theorem sees_of_not_reads : {t : DType} → (kd : KernIn t) → ¬ reads kd = true → ∀ vs s c, kd.Sees vs s c
  | _, .none, _, _, _, _ => trivial
  | _, .sumF, h, _, _, _ | _, .sum64, h, _, _, _ | _, .sum32, h, _, _, _ | _, .sumN _, h, _, _, _ | _, .ext .., h, _, _, _ | _, .extF _, h, _, _, _
  | _, .valid, h, _, _, _ => absurd rfl h

theorem get_outCol {u : DType} {f : AggExpr σ u} {key : Row σ → Row κ} {K : DataFrame κ} {xs : List (Row σ)} {lens a : ByteArray}
    (H : AggOK f key K xs a) (HL : AggOK rowCount key K xs lens) (hx : xs.length < 2 ^ 31) (j : Fin K.nrows) :
    (outCol f lens a K.nrows K.small).get j = f.eval (rowsIn key xs (K.row j)) := by
  obtain ⟨kr, hk, H⟩ := H
  have hl : ((rowsIn key xs (K.row j)).map fun r => (f.e.eval r.1, r.2)).length < 2 ^ 31 := by
    rw [List.length_map]
    refine Nat.lt_of_le_of_lt (List.length_filter_le ..) ?_
    rwa [List.length_zipIdx]
  have hn : lenAt lens j.val = UInt64.ofNat ((rowsIn key xs (K.row j)).map fun r => (f.e.eval r.1, r.2)).length := by
    rw [lenAt_eq HL, List.length_map]
  unfold outCol AggExpr.eval
  rw [hk]
  simp only
  split
  · rename_i hr
    rw [get_ofFnI, hn]
    have hp := (H hr).pair j
    refine (kr.ok _ hl _ _ ?_).symm
    rw [hp]
    exact KernIn.sees_of_serves _ _ kr.kind.serves_self _
  · rename_i hr
    rw [get_ofFnI, hn]
    exact (kr.ok _ hl _ _ (sees_of_not_reads _ hr _ _ _)).symm

def outCols (lens : ByteArray) (m : Nat) (h : m * 8 < USize.size) : {α : Schema} → Aggs σ α → List ByteArray → Cols α m
  | _, .nil, _ => .nil
  | _, .cons nm f as, ss => .cons nm (outCol f lens (ss.headD ByteArray.empty) m h) (outCols lens m h as ss.tail)

theorem row_outCols {key : Row σ → Row κ} {K : DataFrame κ} {xs : List (Row σ)} {lens : ByteArray} {α : Schema} (as : Aggs σ α)
    (ss : List ByteArray) (H : AggsOK key K xs as ss) (HL : AggOK rowCount key K xs lens) (hx : xs.length < 2 ^ 31) (j : Fin K.nrows) :
    (outCols lens K.nrows K.small as ss).row j = as.eval (rowsIn key xs (K.row j)) := by
  induction as generalizing ss with
  | nil => rfl
  | cons nm f as ih =>
    cases ss with
    | nil => exact H.elim
    | cons s ss => exact Prod.ext (get_outCol H.1 HL hx j) (ih ss H.2)

/-- A tabela de resultado. -/
def Acc.finish {ks : Exprs σ κ} {α ρ : Schema} {as : Aggs σ α} (A : SAppend κ α ρ) (acc : Acc ks as) : DataFrame ρ :=
  ⟨acc.K.nrows, A.cols acc.K.cols (outCols acc.lens acc.K.nrows acc.K.small as acc.sts), acc.K.small⟩

/-- **O resultado é o de `group_by` sobre todas as linhas vistas.** -/
theorem Acc.toRows_finish {ks : Exprs σ κ} {α ρ : Schema} {as : Aggs σ α} (A : SAppend κ α ρ) {acc : Acc ks as} {xs : List (Row σ)}
    (H : acc.OK xs) (hx : xs.length < 2 ^ 31) : (acc.finish A).toRows = groupRows ks.evalRow as A xs := by
  unfold groupRows
  rw [groupList_eq_filter Row.enc Row.enc_spec, List.map_map,
    show xs.zipIdx.map (fun r => ks.evalRow r.1) = xs.map ks.evalRow by
      conv => rhs; rw [← List.zipIdx_map_fst 0 xs, List.map_map]
      rfl, ← H.keys]
  show List.ofFn (fun j => (A.cols _ _).row j) = _
  apply List.ext_getElem
  · simp [DataFrame.length_toRows, Acc.finish]
  · intro j h1 h2
    have hj : j < acc.K.nrows := by simpa [Acc.finish] using h1
    simp only [List.getElem_ofFn, List.getElem_map, Function.comp, DataFrame.toRows]
    exact (A.row_cols _ _ _).trans (congrArg (A.row _) (row_outCols as acc.sts H.sts H.lens hx ⟨j, hj⟩))

end AggStream
end Tabulean
