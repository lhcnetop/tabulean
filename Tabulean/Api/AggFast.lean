import Tabulean.Compute.BufPar
import Tabulean.Api.GroupHash
import Tabulean.Proof.MergeAgg
import Tabulean.Proof.FloatKey
import Tabulean.Compute.Blocks

/-! # `group_by().agg()` pelo kernel `groupAgg`, com prova

`grp c`: os grupos de uma coluna-chave `c`, como listas de linhas. `GroupOf c op w g`: a tabela `g`
do kernel traz, para cada grupo, a primeira linha, o número de linhas e o par acumulado por `op`
sobre os valores codificados `w`. `groupAgg*_spec`: é isso que o kernel devolve.

`Aggs.fast` calcula todas as agregações de um `agg` com tabelas do kernel, reaproveitando a de uma
coluna quando ela serve (`sum`, `mean`, `count` e `len` sobre a mesma coluna `float64` usam uma
passada só; `count` usa a da soma, se já feita). Se
alguma agregação não é do kernel, devolve `none` e a API agrupa por hash (`groupListH`). -/

namespace Tabulean
open Raw GAgg GAggSpec GAggRep

/-! ## A chave do kernel decide a igualdade da API -/

/-- Chave de uma linha: `none` se nula. -/
def rowKey {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (i : Fin n) : Option UInt64 :=
  if valid i then some (key i) else none

theorem rowKey_spec {t : DType} {n : Nat} (c : Column t n) (key : Fin n → UInt64)
    (hk : ∀ i j, (key i == key j) = (t.load c.data i == t.load c.data j)) (i j : Fin n) :
    (c.get i == c.get j) = (rowKey key c.validAt i == rowKey key c.validAt j) := by
  rw [Column.get_eq_validAt, Column.get_eq_validAt]
  unfold rowKey
  cases c.validAt i <;> cases c.validAt j
  · rfl
  · rfl
  · rfl
  · exact (hk i j).symm

theorem groupAggWith_spec {t : DType} {n : Nat} (c : Column t n) :
    (∀ op vv vx T, c.groupAggWith op vv vx T = none) ∨
    ∃ key valid, (∀ i j, (c.get i == c.get j) = (rowKey key valid i == rowKey key valid j)) ∧
      ∀ op vv vx T, c.groupAggWith op vv vx T = some (GroupAgg.build op key valid vv vx T) := by
  rcases c.withKey_spec with h | ⟨key, h1, h2⟩
  · exact .inl fun _ _ _ _ => h _
  · exact .inr ⟨key, c.validAt, rowKey_spec c key h1, fun _ _ _ _ => h2 _⟩

/-! ## Os grupos de uma coluna -/

section
variable {t : DType} {n : Nat}

/-- Grupos de `c`: linha representante (a primeira) e linhas, na ordem da 1ª ocorrência. -/
def grp (c : Column t n) : List (Fin n × List (Fin n)) :=
  @groupList (Fin n) (Fin n) ⟨fun i j => c.get i == c.get j⟩ id (List.finRange n)

theorem groupList_grp {K : Type} [BEq K] (c : Column t n) (key : Fin n → K)
    (h : ∀ i j, (c.get i == c.get j) = (key i == key j)) :
    groupList key (List.finRange n) = (grp c).map fun p => (key p.1, p.2) :=
  @groupList_map_key (Fin n) K (Fin n) ⟨fun i j => c.get i == c.get j⟩ _ key h id (List.finRange n)

theorem grp_head (c : Column t n) : ∀ p ∈ grp c, ∃ ys, p.2 = p.1 :: ys := by
  intro p hp
  obtain ⟨y, ys, e1, e2⟩ := @head_groupList (Fin n) (Fin n) ⟨fun i j => c.get i == c.get j⟩ id (List.finRange n) p hp
  exact ⟨ys, by rw [e1, e2]; rfl⟩

theorem grp_len_le (c : Column t n) : (grp c).length ≤ n := by
  have := @length_groupList_le (Fin n) (Fin n) ⟨fun i j => c.get i == c.get j⟩ id (List.finRange n)
  rw [List.length_finRange] at this; exact this

theorem le_sum_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem grp_size_le (c : Column t n) : ∀ p ∈ grp c, p.2.length ≤ n := by
  intro p hp
  have hp2 := (@groupList_perm (Fin n) (Fin n) ⟨fun i j => c.get i == c.get j⟩ id (List.finRange n)).length_eq
  have h1 : p.2.length ≤ ((grp c).flatMap (·.2)).length := by
    rw [List.length_flatMap]
    exact le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h2 : ((grp c).flatMap (·.2)).length = (List.finRange n).length := hp2
  rw [h2, List.length_finRange] at h1
  exact h1

/-- Palavra `f` do grupo `j`. -/
@[inline] def GroupAgg.raw (g : GroupAgg n) (j f : Nat) : UInt64 := rd64 g.acc (USize.ofNat (j * 5 + f))

/-- Primeira linha do grupo `j`. -/
@[inline] def firstOf (g : GroupAgg n) (j : Nat) : Option (Fin n) :=
  let r := (g.raw j 1).toNat
  if h : r < n then some ⟨r, h⟩ else none

/-- A tabela `g` descreve os grupos de `c` com os valores codificados `w` acumulados por `op`. -/
structure GroupOf (c : Column t n) (op : Op) (w : Fin n → Option UInt64) (g : GroupAgg n) : Prop where
  ng : g.ng = (grp c).length
  first : ∀ j (h : j < (grp c).length), g.raw j 1 = UInt64.ofNat (grp c)[j].1.val
  len : ∀ j (h : j < (grp c).length), g.raw j 2 = UInt64.ofNat (grp c)[j].2.length
  st : ∀ j (h : j < (grp c).length), (g.raw j 3, g.raw j 4) = op.blocks ((grp c)[j].2.map fun i => (w i, i.val))

theorem build_groupOf (c : Column t n) (op : Op) (key : Fin n → UInt64) (valid : Fin n → Bool)
    (hk : ∀ i j, (c.get i == c.get j) = (rowKey key valid i == rowKey key valid j))
    (vv : Fin n → Bool) (vx : Fin n → UInt64) (w : Fin n → Option UInt64)
    (hw : ∀ i, w i = if vv i then some (vx i) else none)
    (hn : 128 * n + 16384 < USize.size) (hn32 : n < 2 ^ 31) (T : Nat) :
    GroupOf c op w (GroupAgg.build op key valid vv vx T) := by
  obtain ⟨hng, R⟩ := build_spec op key valid vv vx hn hn32 T
  have hrows : rowsTo 0 n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp [rowsTo]
  have hkk : ∀ i : Fin n, kkN key valid i.val = rowKey key valid i := by
    intro i; unfold kkN rowKey; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  have hvv : ∀ i : Fin n, vvN vv i.val = (w i).isSome := by
    intro i; unfold vvN; rw [dite_eq_left_of_eq_true (eq_true i.isLt), hw]; cases vv i <;> rfl
  have hopt : ∀ i : Fin n, optv (vvN vv) (vxN vx) i.val = (w i, i.val) := by
    intro i; unfold optv; rw [hvv, hw]
    have : vxN vx i.val = vx i := by unfold vxN; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    rw [this]; cases vv i <;> rfl
  have hT : specTbl op key valid vv vx n = (grp c).map fun p =>
      (rowKey key valid p.1, aggOf (gacc op (vvN vv) (vxN vx)) (p.2.map Fin.val)) := by
    unfold specTbl tbl
    have e := groupList_eq (kkN key valid) (rowsTo 0 n)
    have e2 := groupList_map_val Fin.val (kkN key valid) (List.finRange n)
    rw [← hrows, show (fun x : Fin n => kkN key valid x.val) = rowKey key valid from funext hkk,
      groupList_grp c _ hk, List.map_map] at e2
    have e3 := congrArg (List.map fun g : Option UInt64 × List Nat =>
      (g.1, aggOf (gacc op (vvN vv) (vxN vx)) g.2)) (e.symm.trans e2)
    simpa [List.map_map, Function.comp_def] using e3
  have hlen : (specTbl op key valid vv vx n).length = (grp c).length := by rw [hT]; simp
  have hle := grp_len_le c
  have hsz := R.sz
  have hcap := R.cap
  rw [hlen] at hsz hcap
  have hraw : ∀ j f, j < (grp c).length → f < 5 →
      (GroupAgg.build op key valid vv vx T).raw j f = W64.read (GroupAgg.build op key valid vv vx T).acc (j * 5 + f) := by
    intro j f hj hf
    unfold GroupAgg.raw
    rw [rd64_eq _ _ (by omega), USize.toNat_ofNat_of_lt' (by omega)]
  have hel : ∀ j (h : j < (grp c).length), (specTbl op key valid vv vx n)[j]'(by omega) =
      (rowKey key valid (grp c)[j].1, aggOf (gacc op (vvN vv) (vxN vx)) ((grp c)[j].2.map Fin.val)) := by
    intro j h
    have := List.getElem_of_eq hT (by omega : j < _)
    rw [this]; simp
  refine ⟨by rw [hng, hlen], ?_, ?_, ?_⟩
  · intro j h
    rw [hraw j 1 h (by omega), R.first j (by omega), hel j h]
    obtain ⟨ys, e⟩ := grp_head c _ (List.getElem_mem h)
    simp only [aggOf]; rw [e]; rfl
  · intro j h
    rw [hraw j 2 h (by omega), R.len j (by omega), hel j h]
    simp [aggOf]
  · intro j h
    rw [hraw j 3 h (by omega), hraw j 4 h (by omega), R.s j (by omega), R.c j (by omega), hel j h]
    simp only [aggOf, gacc, List.map_map]
    rw [show optv (vvN vv) (vxN vx) ∘ Fin.val = fun i : Fin n => (w i, i.val) from funext hopt]

/-- Limites em que o kernel está provado (folgados: 2^31 linhas em 64 bits). -/
def KernelFits (n : Nat) : Prop := 128 * n + 16384 < USize.size ∧ n < 2 ^ 31

instance : Decidable (KernelFits n) := inferInstanceAs (Decidable (_ ∧ _))

theorem groupAggWith_of (c : Column t n) (hn : KernelFits n) (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64)
    (w : Fin n → Option UInt64) (hw : ∀ i, w i = if vv i then some (vx i) else none) (T : Nat) (g : GroupAgg n)
    (h : c.groupAggWith op vv vx T = some g) : GroupOf c op w g := by
  rcases groupAggWith_spec c with hs | ⟨key, valid, hk, hs⟩
  · rw [hs] at h; cases h
  · rw [hs] at h; cases h
    exact build_groupOf c op key valid hk vv vx w hw hn.1 hn.2 T

theorem GroupOf.congr {c : Column t n} {op : Op} {w w' : Fin n → Option UInt64} {g : GroupAgg n}
    (G : GroupOf c op w g) (h : ∀ i p j, op.addO p (w i, j) = op.addO p (w' i, j)) : GroupOf c op w' g :=
  { G with st := fun j hj => (G.st j hj).trans (op.blocks_congr _ w w' (·.val) h) }

theorem groupAggVal_spec (c : Column t n) (hn : KernelFits n) (v : Column .float64 n) (T : Nat) (g : GroupAgg n)
    (h : c.groupAggVal v T = some g) : GroupOf c .sumF (fun i => (v.get i).map Float.toBits) g := by
  -- o kernel lê os bits do buffer; somar só vê o `Float` que eles representam
  suffices G : GroupOf c .sumF (fun i => if v.validAt i then some (Buf.get v.data i) else none) g by
    refine G.congr fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt i with
    | false => rfl
    | true =>
      show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data i)))
      simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  unfold Column.groupAggVal at h
  split at h
  · rename_i hv
    exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g h
  · rename_i b hv
    exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g h

theorem groupAggI64_spec (c : Column t n) (hn : KernelFits n) (op : Op) (m : UInt64) (v : Column .int64 n) (T : Nat)
    (g : GroupAgg n) (h : c.groupAggI64 op m v T = some g) : GroupOf c op (fun i => (v.get i).map fun x => x.toUInt64 + m) g :=
  groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.get_eq_validAt]; cases h : v.validAt i <;> simp) T g h

theorem groupAggI32_spec (c : Column t n) (hn : KernelFits n) (op : Op) (m : UInt64) (v : Column .int32 n) (T : Nat)
    (g : GroupAgg n) (h : c.groupAggI32 op m v T = some g) :
    GroupOf c op (fun i => (v.get i).map fun x => x.toInt64.toUInt64 + m) g :=
  groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.get_eq_validAt]; cases h : v.validAt i <;> simp) T g h

theorem groupAggU32_spec (c : Column t n) (hn : KernelFits n) (op : Op) (m : UInt64) (v : Column .uint32 n) (T : Nat)
    (g : GroupAgg n) (h : c.groupAggU32 op m v T = some g) :
    GroupOf c op (fun i => (v.get i).map fun x => x.toUInt64 + m) g :=
  groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.get_eq_validAt]; cases h : v.validAt i <;> simp) T g h

theorem groupAggBool_spec (c : Column t n) (hn : KernelFits n) (op : Op) (v : Column .bool n) (T : Nat)
    (g : GroupAgg n) (h : c.groupAggBool op v T = some g) : GroupOf c op (fun i => (v.get i).map Bool.toUInt64) g :=
  groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.get_eq_validAt]; cases h : v.validAt i <;> simp) T g h

theorem groupAggF64_spec (c : Column t n) (hn : KernelFits n) (mx : Bool) (v : Column .float64 n) (T : Nat)
    (g : GroupAgg n) (h : c.groupAggF64 (.extF mx) v T = some g) :
    GroupOf c (.extF mx) (fun i => (v.get i).map Float.toBits) g := by
  -- o kernel lê os bits do buffer; um `NaN`, de qualquer carga, nunca é escolhido
  refine (groupAggWith_of c hn _ _ _ (fun i => if v.validAt i then some (Buf.get v.data i) else none)
    (fun i => rfl) T g h).congr fun i p j => ?_
  rw [Column.get_eq_validAt]
  cases v.validAt i with
  | false => rfl
  | true => exact extF_add_bits mx p _

theorem groupAggValid_spec {u : DType} (c : Column t n) (hn : KernelFits n) (v : Column u n) (T : Nat) (g : GroupAgg n)
    (h : c.groupAggValid v.valid T = some g) : GroupOf c .count (fun i => (v.get i).map fun _ => 0) g := by
  unfold Column.groupAggValid at h
  split at h
  · rename_i hv
    exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.get_eq_validAt, Column.validAt, hv]; rfl) T g h
  · rename_i b hv
    exact groupAggWith_of c hn _ _ _ _
      (fun i => by rw [Column.get_eq_validAt, Column.validAt, hv]; cases h : b.get i <;> simp [h]) T g h

theorem groupAggLen_spec (c : Column t n) (hn : KernelFits n) (T : Nat) (g : GroupAgg n)
    (h : c.groupAggLen T = some g) : GroupOf c .count (fun _ => none) g :=
  groupAggWith_of c hn _ _ _ _ (fun _ => rfl) T g h

end

/-! ## Agregações de um `agg` pelo kernel -/

theorem Idx.eq_of_toNat {σ : Schema} {t u : DType} (a : Idx σ t) (b : Idx σ u) (h : a.toNat = b.toNat) :
    (⟨t, a⟩ : Σ t, Idx σ t) = ⟨u, b⟩ := by
  induction a with
  | here =>
    cases b with
    | here => rfl
    | there b => simp [Idx.toNat] at h
  | there a ih =>
    cases b with
    | here => simp [Idx.toNat] at h
    | there b =>
      have := ih b (by simpa [Idx.toNat] using h)
      cases this; rfl

section
variable {σ : Schema} {k : DType}

/-- Os inteiros de 8 e 16 bits vão para palavras de 32, e a tabela é a de `int32`. -/
@[inline] def tabWide {n : Nat} (c : Column k n) (op : Op) (m : UInt64) {t : DType} (v : Column t n) (f : Fin n → UInt32) (T : Nat) : Option (GroupAgg n) :=
  if h : n * 4 < USize.size then c.groupAggI32 op m ⟨Buf.ofFnT n f h T, v.valid⟩ T else none

theorem tabWide_spec {n : Nat} (c : Column k n) (hn : KernelFits n) (op : Op) (m : UInt64) {t : DType} (v : Column t n) (f : Fin n → UInt32) (code : Fin n → UInt64) (T : Nat)
    (hf : ∀ i, (f i).toInt32.toInt64.toUInt64 + m = code i) (g : GroupAgg n) (h : tabWide c op m v f T = some g) :
    GroupOf c op (fun i => if v.validAt i then some (code i) else none) g := by
  unfold tabWide at h
  split at h
  · have H := groupAggI32_spec c hn _ _ _ T g h
    have e : ∀ w w' : Fin n → Option UInt64, w = w' → GroupOf c op w g → GroupOf c op w' g := fun _ _ e H => e ▸ H
    refine e _ _ (funext fun i => ?_) H
    rw [Column.get_eq_validAt]
    show Option.map _ (if v.validAt i then _ else _) = _
    cases v.validAt i with
    | false => rfl
    | true =>
      show some ((Buf.get (Buf.ofFnT n f _ T) i).toInt32.toInt64.toUInt64 + m) = some _
      rw [Buf.get_ofFnT, hf]
  · cases h

theorem code_int8 (x : UInt8) : x.toInt8.toInt32.toUInt32.toInt32.toInt64.toUInt64 + 0x8000000000000000 = Prim.ordCode .int8 x := by
  show x.toInt8.toInt32.toInt64.toUInt64 + _ = x.toInt8.toInt64.toUInt64 + _
  rw [show x.toInt8.toInt32.toInt64 = x.toInt8.toInt64 from Int64.toInt_inj.mp (by rw [Int32.toInt_toInt64, Int8.toInt_toInt32, Int8.toInt_toInt64])]
theorem code_int16 (x : UInt16) : x.toInt16.toInt32.toUInt32.toInt32.toInt64.toUInt64 + 0x8000000000000000 = Prim.ordCode .int16 x := by
  show x.toInt16.toInt32.toInt64.toUInt64 + _ = x.toInt16.toInt64.toUInt64 + _
  rw [show x.toInt16.toInt32.toInt64 = x.toInt16.toInt64 from Int64.toInt_inj.mp (by rw [Int32.toInt_toInt64, Int16.toInt_toInt32, Int16.toInt_toInt64])]
theorem code_uint8 (x : UInt8) : x.toUInt32.toInt32.toInt64.toUInt64 + 0x8000000000000000 = Prim.ordCode .uint8 x := by
  show x.toUInt32.toInt32.toInt64.toUInt64 + _ = x.toUInt64 + _
  have := x.toNat_lt
  have e : x.toUInt32.toInt32.toInt64 = x.toUInt64.toInt64 := Int64.toInt_inj.mp (by
    rw [Int32.toInt_toInt64, toInt_ofU8]
    show (x.toUInt32.toBitVec).toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * x.toUInt32.toNat < _; rw [UInt8.toNat_toUInt32]; omega)]
    show ((x.toUInt32.toNat : Nat) : Int) = _; rw [UInt8.toNat_toUInt32])
  rw [e]; rfl
theorem code_uint16 (x : UInt16) : x.toUInt32.toInt32.toInt64.toUInt64 + 0x8000000000000000 = Prim.ordCode .uint16 x := by
  show x.toUInt32.toInt32.toInt64.toUInt64 + _ = x.toUInt64 + _
  have := x.toNat_lt
  have e : x.toUInt32.toInt32.toInt64 = x.toUInt64.toInt64 := Int64.toInt_inj.mp (by
    rw [Int32.toInt_toInt64, toInt_ofU16]
    show (x.toUInt32.toBitVec).toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * x.toUInt32.toNat < _; rw [UInt16.toNat_toUInt32]; omega)]
    show ((x.toUInt32.toNat : Nat) : Int) = _; rw [UInt16.toNat_toUInt32])
  rw [e]; rfl

/-- Tabela de `min` ou `max` (`mx`) de uma coluna de tipo exato: um laço por representação. -/
def tabExt {n : Nat} (c : Column k n) (mx : Bool) {t : DType} (v : Column t n) (T : Nat) : Option (GroupAgg n) := go t.prim v.data
where
  go : (p : Prim) → p.layout.Store n → Option (GroupAgg n)
  | .bool, d => c.groupAggBool (.extU mx) ⟨d, v.valid⟩ T
  | .int32, d => c.groupAggI32 (.extU mx) 0x8000000000000000 ⟨d, v.valid⟩ T
  | .int64, d => c.groupAggI64 (.extU mx) 0x8000000000000000 ⟨d, v.valid⟩ T
  | .int8, d => tabWide c (.extU mx) 0x8000000000000000 v (fun i => (Buf.get d i).toInt8.toInt32.toUInt32) T
  | .int16, d => tabWide c (.extU mx) 0x8000000000000000 v (fun i => (Buf.get d i).toInt16.toInt32.toUInt32) T
  | .uint8, d => tabWide c (.extU mx) 0x8000000000000000 v (fun i => (Buf.get d i).toUInt32) T
  | .uint16, d => tabWide c (.extU mx) 0x8000000000000000 v (fun i => (Buf.get d i).toUInt32) T
  | .uint32, d => c.groupAggU32 (.extU mx) 0x8000000000000000 ⟨d, v.valid⟩ T
  | .uint64, d => c.groupAggI64 (.extU mx) 0 ⟨d, v.valid⟩ T
  | _, _ => none

theorem tabExt_spec {n : Nat} (c : Column k n) (hn : KernelFits n) (mx : Bool) {t : DType} (ht : t.prim.exact = true) (v : Column t n)
    (T : Nat) (g : GroupAgg n) (h : tabExt c mx v T = some g) :
    GroupOf c (.extU mx) (fun i => (v.get i).map fun x => t.prim.ordCode (t.toRaw x)) g := by
  have key : ∀ (p : Prim) (d : p.layout.Store n), p.exact = true → tabExt.go c mx v T p d = some g →
      GroupOf c (.extU mx) (fun i => if v.validAt i then some (p.ordCode (p.layout.load d i)) else none) g := by
    intro p d hp h
    have fim : ∀ (w w' : Fin n → Option UInt64), w = w' → GroupOf c (.extU mx) w g → GroupOf c (.extU mx) w' g := fun _ _ e H => e ▸ H
    cases p with
    | bool =>
      refine fim _ _ (funext fun i => ?_) (groupAggBool_spec c hn _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i with
      | false => rfl
      | true => show some (Bool.toUInt64 (Bitmap.get d i)) = some (if Bitmap.get d i then 1 else 0); cases Bitmap.get d i <;> rfl
    | int32 =>
      refine fim _ _ (funext fun i => ?_) (groupAggI32_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i <;> rfl
    | int64 =>
      refine fim _ _ (funext fun i => ?_) (groupAggI64_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i <;> rfl
    | int8 => exact tabWide_spec c hn _ _ v _ _ T (fun i => code_int8 _) g h
    | int16 => exact tabWide_spec c hn _ _ v _ _ T (fun i => code_int16 _) g h
    | uint8 => exact tabWide_spec c hn _ _ v _ _ T (fun i => code_uint8 _) g h
    | uint16 => exact tabWide_spec c hn _ _ v _ _ T (fun i => code_uint16 _) g h
    | uint32 =>
      refine fim _ _ (funext fun i => ?_) (groupAggU32_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i with
      | false => rfl
      | true => rfl
    | uint64 =>
      refine fim _ _ (funext fun i => ?_) (groupAggI64_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i with
      | false => rfl
      | true => exact congrArg some (UInt64.add_zero _)
    | _ => cases hp
  have e : (fun i => (v.get i).map fun x => t.prim.ordCode (t.toRaw x)) =
      fun i => if v.validAt i then some (t.prim.ordCode (t.layout.load v.data i)) else none := funext fun i => by
    rw [Column.get_eq_validAt, t.load_eq]
    cases v.validAt i with
    | false => rfl
    | true => show some (t.prim.ordCode (t.toRaw (t.ofRaw _))) = _; rw [t.toRaw_ofRaw ht]; rfl
  rw [e]; exact key _ _ ht h

/-- Tabela da soma em 64 bits dos inteiros de `Prim.sums64`: um laço por representação. -/
def tabSumN {n : Nat} (c : Column k n) {t : DType} (v : Column t n) (T : Nat) : Option (GroupAgg n) := go t.prim v.data
where
  go : (p : Prim) → p.layout.Store n → Option (GroupAgg n)
  | .int8, d => tabWide c .sumI 0 v (fun i => (Buf.get d i).toInt8.toInt32.toUInt32) T
  | .int16, d => tabWide c .sumI 0 v (fun i => (Buf.get d i).toInt16.toInt32.toUInt32) T
  | .uint8, d => tabWide c .sumI 0 v (fun i => (Buf.get d i).toUInt32) T
  | .uint16, d => tabWide c .sumI 0 v (fun i => (Buf.get d i).toUInt32) T
  | .uint32, d => c.groupAggU32 .sumI 0 ⟨d, v.valid⟩ T
  | .uint64, d => c.groupAggI64 .sumI 0 ⟨d, v.valid⟩ T
  | _, _ => none

theorem tabSumN_spec {n : Nat} (c : Column k n) (hn : KernelFits n) {t : DType} (ht : t.prim.sums64 = true) (v : Column t n)
    (T : Nat) (g : GroupAgg n) (h : tabSumN c v T = some g) :
    GroupOf c .sumI (fun i => (v.get i).map fun x => t.prim.wide (t.toRaw x)) g := by
  have z : ∀ a b : UInt64, a + 0x8000000000000000 = b + 0x8000000000000000 → a + 0 = b := fun a b e => by
    rw [UInt64.add_zero]; exact (UInt64.add_left_inj _).mp e
  have key : ∀ (p : Prim) (d : p.layout.Store n), p.sums64 = true → tabSumN.go c v T p d = some g →
      GroupOf c .sumI (fun i => if v.validAt i then some (p.wide (p.layout.load d i)) else none) g := by
    intro p d hp h
    have fim : ∀ (w w' : Fin n → Option UInt64), w = w' → GroupOf c .sumI w g → GroupOf c .sumI w' g := fun _ _ e H => e ▸ H
    cases p with
    | int8 => exact tabWide_spec c hn _ _ v _ _ T (fun i => z _ _ (code_int8 _)) g h
    | int16 => exact tabWide_spec c hn _ _ v _ _ T (fun i => z _ _ (code_int16 _)) g h
    | uint8 => exact tabWide_spec c hn _ _ v _ _ T (fun i => z _ _ (code_uint8 _)) g h
    | uint16 => exact tabWide_spec c hn _ _ v _ _ T (fun i => z _ _ (code_uint16 _)) g h
    | uint32 =>
      refine fim _ _ (funext fun i => ?_) (groupAggU32_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i with
      | false => rfl
      | true => exact congrArg some (UInt64.add_zero _)
    | uint64 =>
      refine fim _ _ (funext fun i => ?_) (groupAggI64_spec c hn _ _ _ T g h)
      rw [Column.get_eq_validAt]
      show Option.map _ (if v.validAt i then _ else _) = _
      cases v.validAt i with
      | false => rfl
      | true => exact congrArg some (UInt64.add_zero _)
    | _ => cases hp
  have e : (fun i => (v.get i).map fun x => t.prim.wide (t.toRaw x)) =
      fun i => if v.validAt i then some (t.prim.wide (t.layout.load v.data i)) else none := funext fun i => by
    rw [Column.get_eq_validAt, t.load_eq]
    cases v.validAt i with
    | false => rfl
    | true => show some (t.prim.wide (t.toRaw (t.ofRaw _))) = _; rw [t.toRaw_ofRaw (Prim.exact_of_sums64 ht)]; rfl
  rw [e]; exact key _ _ ht h

/-- Tabela do kernel para a coluna de valores `v`. -/
def tabOf {n : Nat} (c : Column k n) : {t : DType} → KernIn t → Column t n → Nat → Option (GroupAgg n)
  | _, .sumF, v, T => c.groupAggVal v T
  | _, .sum64, v, T => c.groupAggI64 .sumI 0 v T
  | _, .sum32, v, T => c.groupAggI32 .sumI 0 v T
  | _, .sumN _, v, T => tabSumN c v T
  | _, .ext mx _, v, T => tabExt c mx v T
  | _, .extF mx, v, T => c.groupAggF64 (.extF mx) v T
  | _, .valid, v, T | _, .none, v, T => c.groupAggValid v.valid T

theorem tabOf_spec {n : Nat} (c : Column k n) (hn : KernelFits n) {t : DType} (kd : KernIn t) (v : Column t n) (T : Nat)
    (g : GroupAgg n) (h : tabOf c kd v T = some g) : GroupOf c kd.op (fun i => (v.get i).map kd.enc) g := by
  cases kd with
  | sumF => exact groupAggVal_spec c hn v T g h
  | sum64 =>
    have h := groupAggI64_spec c hn _ 0 v T g h
    simp only [UInt64.add_zero] at h
    exact h
  | sum32 =>
    have h := groupAggI32_spec c hn _ 0 v T g h
    simp only [UInt64.add_zero] at h
    exact h
  | sumN ht => exact tabSumN_spec c hn ht v T g h
  | ext mx ht => exact tabExt_spec c hn mx ht v T g h
  | extF mx => exact groupAggF64_spec c hn mx v T g h
  | valid => exact groupAggValid_spec c hn v T g h
  | none => exact groupAggValid_spec c hn v T g h

/-- Uma tabela com a prova do que ela tem. -/
abbrev TabFor {n : Nat} (c : Column k n) {t : DType} (kd : KernIn t) (v : Column t n) : Type :=
  { g : GroupAgg n // GroupOf c kd.op (fun i => (v.get i).map kd.enc) g }

/-- `tabOf` com a prova. -/
def tabFor {n : Nat} (c : Column k n) (hn : KernelFits n) (T : Nat) {t : DType} (kd : KernIn t) (v : Column t n) : Option (TabFor c kd v) :=
  match hg : tabOf c kd v T with
  | none => none
  | some g => some ⟨g, tabOf_spec c hn kd v T g hg⟩

/-- Coluna do frame e o que o kernel leu dela. -/
structure Src (σ : Schema) where
  t : DType
  ix : Idx σ t
  kd : KernIn t

/-- Uma passada do kernel, com a coluna do frame que ela leu (se foi uma). -/
structure Tab (df : DataFrame σ) (c : Column k df.nrows) where
  g : GroupAgg df.nrows
  src : Option (Src σ)
  ok : (∃ op w, GroupOf c op w g) ∧
    ∀ s, src = some s → GroupOf c s.kd.op (fun i => ((df.cols.getIdx s.ix).get i).map s.kd.enc) g

variable (df : DataFrame σ) (c : Column k df.nrows)

/-- Linhas do grupo `j`, com as posições. -/
def grpRows (j : Nat) (h : j < (grp c).length) : List (Row σ × Nat) :=
  (grp c)[j].2.map fun i => (df.row i, i.val)

/-- Resultado de um grupo pelas palavras dele: número de linhas e, se `full`, as duas do acumulador (senão, zeros). `g` é a tabela, ou
nenhuma se serve qualquer uma. -/
structure Words (u : DType) (n : Nat) where
  out : UInt64 → UInt64 → UInt64 → Option u.Val
  piece : ByteArray → Bool → (o len : Nat) → len * 8 < USize.size → Column u len
  piece_eq : piece = Kern.pieceOf out
  g : Option (GroupAgg n)
  full : Bool

@[inline] def Words.at {u : DType} {n : Nat} (w : Words u n) (b : GroupAgg n) (j : Nat) : Option u.Val :=
  let g := w.g.getD b
  if w.full then w.out (g.raw j 2) (g.raw j 3) (g.raw j 4) else w.out (g.raw j 2) 0 0

/-- Resultado de um grupo pela primeira linha dele: um valor de `x`, na posição da linha ou, se há `ids`, no número que ela tem lá. -/
structure FirstPick (u : DType) (n : Nat) where
  k : Nat
  x : Column u k
  ids : Option (Buf UInt32 n)

def FirstPick.idx {u : DType} {n : Nat} (s : FirstPick u n) (i : Fin n) : UInt32 :=
  match s.ids with
  | none => UInt32.ofNat i.val
  | some g => g.get i

def FirstPick.at {u : DType} {n : Nat} (s : FirstPick u n) : Option (Fin n) → Option u.Val
  | none => none
  | some i => if h : (s.idx i).toNat < s.k then s.x.get ⟨_, h⟩ else none

/-- Leitor de uma agregação: do grupo `j` ao resultado. O 1º argumento é uma tabela qualquer,
para quem só precisa do número de linhas. Se o resultado só depende das palavras da tabela, ou da primeira linha do
grupo, `words` ou `pick` dizem como: assim a coluna sai em paralelo (`Reader.col`). -/
structure Reader {u : DType} (ev : List (Row σ × Nat) → Option u.Val) where
  r : Tab df c → Nat → Option u.Val
  ok : ∀ b j (h : j < (grp c).length), r b j = ev (grpRows df c j h)
  words : Option (Words u df.nrows) := none
  wok : ∀ b j w, words = some w → r b j = w.at b.g j := by intro _ _ _ h; cases h
  pick : Option (FirstPick u df.nrows) := none
  pok : ∀ b j s, pick = some s → r b j = s.at (firstOf b.g j) := by intro _ _ _ h; cases h

/-- O que uma tabela feita para `kd'` diz sobre as linhas de um grupo. -/
theorem sees_of {t : DType} (kd kd' : KernIn t) (hs : kd'.serves kd = true) (e : Expr σ t)
    {g : GroupAgg df.nrows} (G : GroupOf c kd'.op (fun i => (e.eval (df.row i)).map kd'.enc) g)
    (j : Nat) (h : j < (grp c).length) :
    kd.Sees ((grpRows df c j h).map fun r => (e.eval r.1, r.2)) (g.raw j 3) (g.raw j 4) := by
  have := KernIn.sees_of_serves kd' kd hs ((grpRows df c j h).map fun r => (e.eval r.1, r.2))
  have hp : kd'.pair ((grpRows df c j h).map fun r => (e.eval r.1, r.2)) = (g.raw j 3, g.raw j 4) := by
    rw [G.st j h, KernIn.pair]
    unfold grpRows
    rw [List.map_map, List.map_map]; rfl
  rwa [hp] at this

theorem len_grpRows_lt (hn : KernelFits df.nrows) (j : Nat) (h : j < (grp c).length) :
    (grpRows df c j h).length < 2 ^ 31 := by
  have := grp_size_le c _ (List.getElem_mem h)
  have := hn.2
  simp only [grpRows, List.length_map]; omega

/-- Leitor a partir de uma tabela que serve para a expressão. -/
def readTab (hn : KernelFits df.nrows) {u : DType} (a : AggExpr σ u) (kr : Kern a.f) (g : GroupAgg df.nrows)
    (h : ∃ kd' : KernIn a.t, kd'.serves kr.kind = true ∧ GroupOf c kd'.op (fun i => (a.e.eval (df.row i)).map kd'.enc) g) :
    Reader df c a.eval :=
  ⟨fun _ j => kr.out (g.raw j 2) (g.raw j 3) (g.raw j 4), fun _ j hj => by
    obtain ⟨kd', S, G⟩ := h
    show kr.out (g.raw j 2) _ _ = a.f _
    rw [kr.ok _ (by simpa using len_grpRows_lt df c hn j hj) _ _ (sees_of df c kr.kind kd' S a.e G j hj), G.len j hj]
    simp [grpRows], some ⟨kr.out, kr.piece, kr.piece_eq, some g, true⟩, fun _ _ _ e => by cases e; rfl, none, fun _ _ _ e => by cases e⟩

/-- Leitor de quem só usa o número de linhas. -/
def readLen (hn : KernelFits df.nrows) {u : DType} (a : AggExpr σ u) (kr : Kern a.f) (hk : kr.kind = .none) :
    Reader df c a.eval :=
  ⟨fun b j => kr.out (b.g.raw j 2) 0 0, fun b j hj => by
    obtain ⟨⟨_, _, G⟩, _⟩ := b.ok
    show kr.out (b.g.raw j 2) 0 0 = a.f _
    rw [kr.ok _ (by simpa using len_grpRows_lt df c hn j hj) 0 0 (by rw [hk]; exact trivial), G.len j hj]
    simp [grpRows], some ⟨kr.out, kr.piece, kr.piece_eq, none, false⟩, fun _ _ _ e => by cases e; rfl, none, fun _ _ _ e => by cases e⟩

/-- A coluna dos resultados dos `m` primeiros grupos, em blocos. -/
def wordsCol {u : DType} {n : Nat} (w : Words u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) : Column u m :=
  let g := w.g.getD b
  Column.blocks (fun q len hq => w.piece g.acc w.full (8 * q) len (by omega)) T fun _ => w.piece g.acc w.full 0 m h

theorem get_wordsCol {u : DType} {n : Nat} (w : Words u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) (j : Fin m) :
    (wordsCol w b m h T).get j = w.at b j.val := by
  have key : ∀ o len h (i : Fin len), (w.piece (w.g.getD b).acc w.full o len h).get i = w.at b (o + i.val) := by
    intro o len h i
    rw [w.piece_eq]
    unfold Kern.pieceOf Words.at GroupAgg.raw
    simp only [show @Column.ofFnI = @Column.ofFn from rfl]
    split <;> simp only [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id] <;> rfl
  unfold wordsCol
  simp only
  rw [Column.get_blocks h _ _ _ fun q len hq i => by rw [key, key]; simp, key]; simp

/-- Tabela já feita para a mesma coluna e que serve para `kd`. -/
def findTab {t : DType} (ix : Idx σ t) (kd : KernIn t) : (tabs : List (Tab df c)) →
    Option { g : GroupAgg df.nrows //
      ∃ kd' : KernIn t, kd'.serves kd = true ∧ GroupOf c kd'.op (fun i => ((df.cols.getIdx ix).get i).map kd'.enc) g }
  | [] => none
  | b :: tabs =>
    match hs : b.src with
    | some ⟨t', ix', kd'⟩ =>
      if h : ix'.toNat = ix.toNat then
        have e : (⟨t', ix'⟩ : Σ t, Idx σ t) = ⟨t, ix⟩ := Idx.eq_of_toNat ix' ix h
        have et : t' = t := congrArg Sigma.fst e
        if hk : (et ▸ kd').serves kd = true then
          some ⟨b.g, by cases e; exact ⟨kd', hk, b.ok.2 _ hs⟩⟩
        else findTab ix kd tabs
      else findTab ix kd tabs
    | none => findTab ix kd tabs

theorem evalCol_get {t : DType} (e : Expr σ t) : (e.evalCol df).get = fun i => e.eval (df.row i) :=
  funext fun i => by rw [Expr.get_evalCol, Expr.evalM_eq_map_canon e _ t.canon_id]

/-- Uma agregação pelo kernel, aproveitando as tabelas já feitas. `mk` faz uma tabela. -/
def AggExpr.fast (hn : KernelFits df.nrows) (mk : {t : DType} → (kd : KernIn t) → (v : Column t df.nrows) → Option (TabFor c kd v)) {u : DType} (a : AggExpr σ u) (tabs : List (Tab df c)) :
    Option (List (Tab df c) × Reader df c a.eval) :=
  match a.kern with
  | none => none
  | some kr =>
    match hk : kr.kind with
    | .none => some (tabs, readLen df c hn a kr hk)
    | _ =>
      match he : a.e with
      | .col ix =>
        have hc : (df.cols.getIdx ix).get = fun i => a.e.eval (df.row i) := by rw [he, ← evalCol_get]; rfl
        match findTab df c ix kr.kind tabs with
        | some ⟨g, h⟩ => some (tabs, readTab df c hn a kr g (by simpa only [hc] using h))
        | none =>
          match mk kr.kind.pass (df.cols.getIdx ix) with
          | none => none
          | some ⟨g, h⟩ =>
            some (⟨g, some ⟨_, ix, kr.kind.pass⟩, ⟨_, _, h⟩, fun s hs => by cases hs; exact h⟩ :: tabs,
              readTab df c hn a kr g ⟨_, kr.kind.serves_pass, by simpa only [hc] using h⟩)
      | _ =>
        match mk kr.kind.pass (a.e.evalCol df) with
        | none => none
        | some ⟨g, h⟩ =>
          some (⟨g, none, ⟨_, _, h⟩, fun s hs => by cases hs⟩ :: tabs,
            readTab df c hn a kr g ⟨_, kr.kind.serves_pass, by simpa only [evalCol_get] using h⟩)

end

/-! ## Grupos de chaves quaisquer -/

/-- Linhas escolhidas de cada coluna. -/
def Cols.pick {m n : Nat} (ix : Fin m → Fin n) (h : m * 8 < USize.size) : {κ : Schema} → Cols κ n → Cols κ m
  | [], .nil => .nil
  | _ :: _, .cons nm c rest => .cons nm (Column.ofFn m (fun j => c.get (ix j)) h) (rest.pick ix h)

theorem Cols.row_pick {m n : Nat} (ix : Fin m → Fin n) (h : m * 8 < USize.size) {κ : Schema} (cs : Cols κ n)
    (j : Fin m) : (cs.pick ix h).row j = cs.row (ix j) := by
  induction cs with
  | nil => rfl
  | @cons n σ nm t c rest ih =>
    show ((Column.ofFn m (fun j => c.get (ix j)) h).get j, (rest.pick ix h).row j) = (c.get (ix j), rest.row (ix j))
    rw [Column.get_ofFn, ih, show t.canon = id from funext t.canon_id, Option.map_id]; rfl

/-- Chave codificada da linha `i`. -/
def Cols.enc {n : Nat} : {κ : Schema} → Cols κ n → Fin n → List (Option (UInt64 ⊕ String))
  | [], .nil, _ => []
  | (_, t) :: _, .cons _ c rest, i => (c.get i).map t.enc :: rest.enc i

theorem Cols.enc_spec {n : Nat} {κ : Schema} (cs : Cols κ n) (i j : Fin n) :
    (cs.row i == cs.row j) = (cs.enc i == cs.enc j) := by
  induction cs with
  | nil => rfl
  | @cons n σ nm t c rest ih =>
    show (c.get i == c.get j && (rest.row i == rest.row j)) =
      ((c.get i).map t.enc == (c.get j).map t.enc && (rest.enc i == rest.enc j))
    rw [ih]
    congr 1
    cases c.get i <;> cases c.get j
    · rfl
    · rfl
    · rfl
    · exact t.enc_spec _ _

/-- A igualdade das linhas de `cs`, como `BEq` nas posições. -/
@[instance_reducible] def Cols.rel {n : Nat} {κ : Schema} (cs : Cols κ n) : BEq (Fin n) := ⟨fun i j => cs.row i == cs.row j⟩

/-- Grupos de chaves `cs` (várias colunas), como `grp`. -/
def grpK {n : Nat} {κ : Schema} (cs : Cols κ n) : List (Fin n × List (Fin n)) :=
  @groupList (Fin n) (Fin n) cs.rel id (List.finRange n)

theorem grpK_single {n : Nat} {nm : String} {t : DType} (c : Column t n) :
    grpK (Cols.cons nm c .nil) = grp c := by
  have : (Cols.cons nm c .nil).rel = ⟨fun i j => c.get i == c.get j⟩ := by
    unfold Cols.rel; congr 1; funext i j
    show (c.get i == c.get j && true) = _
    rw [Bool.and_true]
  unfold grpK grp; rw [this]

local instance : Hashable (UInt64 ⊕ String) where
  hash | .inl a => mixHash 11 (hash a) | .inr b => mixHash 13 (hash b)

/-- Os mesmos grupos, por hash. -/
def hashGroups {n : Nat} {κ : Schema} (cs : Cols κ n) : List (Fin n × List (Fin n)) :=
  groupListH id cs.enc (List.finRange n)

theorem hashGroups_eq {n : Nat} {κ : Schema} (cs : Cols κ n) : hashGroups cs = grpK cs :=
  @groupListH_eq (Fin n) (List (Option (UInt64 ⊕ String))) (Fin n) _ _ cs.rel _ _ id cs.enc
    (fun i j => cs.enc_spec i j) (List.finRange n)

/-- Agregados de cada grupo, pela definição (`a.f`), uma coluna por vez. -/
def Aggs.slowCols {σ : Schema} (df : DataFrame σ) (gs : Array (Fin df.nrows × List (Fin df.nrows)))
    (h : gs.size * 8 < USize.size) : {α : Schema} → Aggs σ α → Cols α gs.size
  | [], .nil => .nil
  | _ :: _, .cons nm a rest =>
    let ev := a.e.evalFn df
    let vals := gs.map fun p => a.f (p.2.map fun i => (ev i, i.val))
    .cons nm (Column.ofFn gs.size (fun j => vals[j.val]'(by simp [vals])) h) (rest.slowCols df gs h)

theorem Aggs.row_slowCols {σ : Schema} (df : DataFrame σ) (gs : Array (Fin df.nrows × List (Fin df.nrows)))
    (h : gs.size * 8 < USize.size) {α : Schema} (as : Aggs σ α) (j : Fin gs.size) :
    (as.slowCols df gs h).row j = as.eval (gs[j].2.map fun i => (df.row i, i.val)) := by
  induction as with
  | nil => rfl
  | @cons nm u _ a rest ih =>
    show ((Column.ofFn gs.size _ h).get j, (rest.slowCols df gs h).row j) = _
    rw [Column.get_ofFn, ih, show u.canon = id from funext u.canon_id, Option.map_id]
    show (_, _) = (a.eval _, rest.eval _)
    simp [AggExpr.eval, List.map_map, Function.comp_def]

theorem Row.canon_id {σ : Schema} (r : Row σ) : r.canon = r := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨nm, t⟩ := p
    show (r.1.map t.canon, Row.canon r.2) = r
    rw [ih, show t.canon = id from funext t.canon_id, Option.map_id]; rfl

end Tabulean
