import Tabulean.Api.PartQuantile
import Tabulean.Api.PartUnique
import Tabulean.Api.GroupUniq
import Tabulean.Api.PartClass
import Tabulean.Api.PartTab
import Tabulean.Api.GroupBest
import Tabulean.Api.PickPar
import Tabulean.Api.MeanInt

/-! # `first`, `last`, `n_unique`, `mean` de inteiros e `std` por grupo, com prova

O kernel `groupAgg` acumula um par de palavras por grupo, e estas agregações não cabem nisso. Em vez de
montar a lista de valores de cada grupo, `PerGroup.run` calcula cada uma assim:

* `first`: toda tabela do kernel já traz a primeira linha do grupo.
* `last`: o kernel com `maxU` sobre o número da linha dá a última.
* `n_unique`: num grupo, os valores distintos são tantos quantas as linhas que são a 1ª ocorrência do
  par (chave, valor) no frame. `firstRows` acha essas linhas e o kernel as conta por grupo. Se os valores são inteiros
  de faixa pequena, uma tabela de presença responde antes (`Parts.nUniq`). Se os grupos são muitos e pequenos, os distintos são contados
  dentro de cada grupo, sem guardar os pares (`uniqCol`).
* `mean` de inteiros e `std`: a soma da definição é em sequência, então as linhas não podem ser
  divididas em blocos. Cada linha recebe o número do grupo (`Parts`), as linhas são separadas por classe de
  grupo sem sair da ordem (`Parts.classes`), e cada tarefa soma as de uma classe.
* `min` e `max` de texto e de `float32`: do mesmo jeito, guardando a linha do melhor valor (`GroupBest`).

`Aggs.fast` junta estas e as do kernel num `agg` só. -/

namespace Tabulean
open Raw GAgg

section
variable {k : DType} {n : Nat}

/-- Linhas do grupo `j` de uma coluna de valores. -/
def grpVals (c : Column k n) {t : DType} (v : Column t n) (j : Nat) (h : j < (grp c).length) : List (Option t.Val × Nat) :=
  (grp c)[j].2.map fun i => (v.get i, i.val)

/-- Chave com igualdade de verdade (`==` é `=`). -/
def colKey (c : Column k n) (i : Fin n) : Option (UInt64 ⊕ String) := (c.get i).map k.enc

theorem colKey_spec (c : Column k n) (i j : Fin n) : (c.get i == c.get j) = (colKey c i == colKey c j) := by
  unfold colKey
  cases c.get i <;> cases c.get j
  · rfl
  · rfl
  · rfl
  · exact k.enc_spec _ _

/-- As linhas de um grupo são as de chave igual à da primeira. -/
theorem grp_rows (c : Column k n) (j : Nat) (h : j < (grp c).length) :
    (grp c)[j].2 = (List.finRange n).filter fun i => c.get i == c.get (grp c)[j].1 := by
  let key := colKey c
  have hk := colKey_spec c
  have e := (groupList_grp c key hk).symm.trans (groupList_eq key (List.finRange n))
  have hm : (key (grp c)[j].1, (grp c)[j].2) ∈ (grp c).map fun q => (key q.1, q.2) :=
    List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩
  rw [e] at hm
  obtain ⟨x, _, e⟩ := List.mem_map.mp hm
  have e1 : x = key (grp c)[j].1 := congrArg Prod.fst e
  have e2 : (List.finRange n).filter (key · == x) = (grp c)[j].2 := congrArg Prod.snd e
  rw [← e2, e1]
  congr 1; funext i; exact (hk _ _).symm

theorem toNat_row (hn : n < 2 ^ 31) (i : Fin n) : (UInt64.ofNat i.val).toNat = i.val :=
  UInt64.toNat_ofNat_of_lt' (by have := i.isLt; show _ < 2 ^ 64; omega)

theorem firstOf_eq {c : Column k n} {op : Op} {w : Fin n → Option UInt64} {g : GroupAgg n} (G : GroupOf c op w g) (hn : n < 2 ^ 31)
    (j : Nat) (h : j < (grp c).length) : firstOf g j = some (grp c)[j].1 := by
  unfold firstOf
  simp only [G.first j h, toNat_row hn]
  rw [dite_eq_left (grp c)[j].1.isLt]

/-! ## A última linha -/

theorem maxU_last (l : List (Fin n)) (hn : n < 2 ^ 31) (p : Op.St) (h1 : ∀ i ∈ l, p.1 ≤ UInt64.ofNat i.val)
    (h2 : l.Pairwise (· < ·)) :
    ((l.map fun i => (some (UInt64.ofNat i.val), i.val)).foldl Op.maxU.addO p).1 =
      match l.getLast? with | none => p.1 | some i => UInt64.ofNat i.val := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    have hx := h1 x (List.mem_cons_self ..)
    have e : (Op.maxU.addO p (some (UInt64.ofNat x.val), x.val)).1 = UInt64.ofNat x.val := by
      show (if p.1 < UInt64.ofNat x.val then UInt64.ofNat x.val else p.1) = _
      split
      · rfl
      · rename_i h; exact UInt64.le_antisymm hx (UInt64.not_lt.mp h)
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
    rw [List.map_cons, List.foldl_cons, ih _ (fun i hi => by
      rw [e, UInt64.le_iff_toNat_le, toNat_row hn, toNat_row hn]; exact Nat.le_of_lt (h3 i hi)) h4, e, List.getLast?_cons]
    cases l.getLast? <;> rfl

/-- A tabela `g` tem a última linha de cada grupo. -/
def LastOf (c : Column k n) (g : GroupAgg n) : Prop :=
  ∀ j (h : j < (grp c).length), some (g.raw j 3).toNat = ((grp c)[j].2.getLast?).map (·.val)

theorem lastOf_of (c : Column k n) (hn : KernelFits n) {g : GroupAgg n} (G : GroupOf c .maxU (fun i => some (UInt64.ofNat i.val)) g) : LastOf c g :=
    fun j h => by
      have e := congrArg Prod.fst (G.st j h)
      have e : g.raw j 3 = _ := e
      rw [e, show Op.maxU = Op.extU true from rfl, extU_run, Op.run]
      have hs : ((grp c)[j].2).Pairwise (· < ·) := by
        rw [grp_rows]; exact (List.pairwise_lt_finRange n).filter _
      rw [show Op.extU true = Op.maxU from rfl, maxU_last _ hn.2 _ (fun i _ => UInt64.zero_le) hs]
      obtain ⟨ys, e⟩ := grp_head c _ (List.getElem_mem h)
      rw [e, List.getLast?_cons]
      simp only [Option.map_some, toNat_row hn.2]

/-- Tabela com a última linha de cada grupo. -/
def lastTab (c : Column k n) (hn : KernelFits n) (T : Nat) : Option { g : GroupAgg n // LastOf c g } :=
  match hg : c.groupAggWith .maxU (fun _ => true) (fun i => UInt64.ofNat i.val) T with
  | none => none
  | some g => some ⟨g, lastOf_of c hn (groupAggWith_of c hn .maxU _ _ (fun i => some (UInt64.ofNat i.val)) (fun _ => rfl) T g hg)⟩

/-- `lastTab`, com as linhas já numeradas. -/
def PartBase.lastTab {c : Column k n} (B : PartBase c) (hn : KernelFits n) (h : n * 8 < USize.size) (T : Nat) : { g : GroupAgg n // LastOf c g } :=
  ⟨_, lastOf_of c hn (B.build_of hn .maxU true (fun _ => true) (fun i => UInt64.ofNat i.val) h T (fun i => some (UInt64.ofNat i.val)) (fun _ => rfl) (fun _ _ => rfl))⟩

/-! ## Valores distintos -/

/-- O par (chave, valor) como colunas. -/
abbrev pairCols (c : Column k n) {t : DType} (v : Column t n) : Cols [("k", k), ("v", t)] n := .cons "k" c (.cons "v" v .nil)

/-- Tabela que conta, em cada grupo, as linhas que são a 1ª ocorrência do par (chave, valor). -/
def uniqueTab (c : Column k n) (hn : KernelFits n) (h : n * 8 < USize.size) {t : DType} (v : Column t n) (T : Nat) :
    Option { g : GroupAgg n // ∀ j (hj : j < (grp c).length),
      (g.raw j 4).toInt64 = Int64.ofNat (distinct ((grpVals c v j hj).map (·.1))).length } :=
  let m := Chain.mark (firstRows (pairCols c v) h T) (ByteArray.replicate n 0)
  match hg : c.groupAggWith .count (fun i => W8.read m i.val == 1) (fun _ => 0) T with
  | none => none
  | some g => some ⟨g, fun j hj => by
      have G := groupAggWith_of c hn .count _ _ (fun i => if W8.read m i.val == 1 then some 0 else none) (fun _ => rfl) T g hg
      have h32 : n < 2 ^ 32 := by have := hn.2; omega
      let same : Fin n → Fin n → Bool := fun i j => (pairCols c v).row i == (pairCols c v).row j
      have S : Chain.Equiv (fun _ : Fin n => 0) same := by
        refine ⟨fun i => ?_, fun i j => ?_, fun i j l => ?_, fun _ _ _ => rfl⟩ <;> simp only [same, Cols.enc_spec, beq_iff_eq]
        · exact Eq.symm
        · exact Eq.trans
      have Sc : ∀ i j, same i j = (c.get i == c.get j && v.get i == v.get j) := by
        intro i j
        show (c.get i == c.get j && (v.get i == v.get j && true)) = _
        rw [Bool.and_true]
      have hm : ∀ i : Fin n, (W8.read m i.val == 1) = Chain.isFirst same i := by
        intro i
        have := (Chain.mark_spec (firstRows (pairCols c v) h T) _ (Buf.size_replicate n 0) (by omega)).2 i
        rw [show W8.read m i.val = _ from this, firstRows_eq _ h h32, Bool.eq_iff_iff, ← Chain.mem_selIdx]
        by_cases hi : i ∈ DataFrame.selIdx n (Chain.isFirst same)
        · simp [hi, same]
        · have h0 : W8.read (ByteArray.replicate n 0) i.val = 0 := by
            unfold W8.read; split
            · exact (Array.getElem_replicate ..)
            · rfl
          rw [ite_eq_right hi, h0]; simp [hi]
      have e : g.raw j 4 = _ := congrArg Prod.snd (G.st j hj)
      rw [e, Op.blocks_snd, List.filter_map, List.length_map]
      have hr := grp_rows c j hj
      have hd := distinct_map_filter (f := v.get) (fun i => c.get i == c.get (grp c)[j].1) same S
        (fun a b ha hb => by
          have hcab : (c.get a == c.get b) = true := by
            simp only [colKey_spec, beq_iff_eq] at ha hb ⊢; rw [ha, hb]
          rw [Sc, hcab, Bool.true_and])
        (fun a b hab hb => by
          have hab := (Bool.and_eq_true_iff.mp ((Sc a b).symm.trans hab)).1
          simp only [colKey_spec, beq_iff_eq] at hab hb ⊢; rw [hab, hb])
      unfold grpVals
      rw [List.map_map, show ((fun r : Option t.Val × Nat => r.1) ∘ fun i : Fin n => (v.get i, i.val)) = v.get from rfl, hr, hd,
        List.length_map]
      congr 3
      apply List.filter_congr; intro i _
      simp only [Function.comp, hm]
      cases Chain.isFirst same i <;> rfl⟩

/-! ## Somas em sequência -/

/-- `mean` ou `std` de cada partição. Uma coluna, e não uma função: a função refaria as somas a cada grupo. -/
def momentsCol (p : Parts n) (sd : Bool) (d : Column .float64 n) (h : n * 8 < USize.size) (T : Nat) : Column .float64 p.ng :=
  -- uma tarefa por partição basta; com até 4, reler as linhas custa menos do que separá-las
  let T := min T p.ng
  let cl := if T ≤ 4 then none else some (p.classes T)
  let cnt := p.contaVals cl d h T
  let sum := p.foldCols cl d (fun a w _ => (Float.ofBits a + Float.ofBits w).toBits) h T
  if sd then
    let ms : Buf UInt64 p.ng := Buf.ofFnT p.ng (fun g => (Float.ofBits (sum.get g) / (cnt.get g).toNat.toFloat).toBits) p.small T
    let sq := p.foldCols cl d (fun a w i => let e := Float.ofBits w - Float.ofBits (ms.get ⟨p.g i, p.lt i⟩); (Float.ofBits a + e * e).toBits) h T
    Column.ofFnF64 p.ng (fun g => if (cnt.get g).toNat < 2 then none else
      some (Float.sqrt (Float.ofBits (sq.get g) / ((cnt.get g).toNat - 1).toFloat))) p.small T
  else Column.ofFnF64 p.ng (fun g => if (cnt.get g).toNat = 0 then none else some (Float.ofBits (sum.get g) / (cnt.get g).toNat.toFloat)) p.small T

theorem momentsCol_eq (p : Parts n) (sd : Bool) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) (x : Fin p.ng) :
    (momentsCol p sd d h T).get x = (cond sd stdL meanL) ((p.rowsOf x.val).filterMap d.get) := by
  have hc := fun cl T => p.get_contaVals cl d h hn T x
  have hs : ∀ cl T, Float.ofBits ((p.foldCols cl d (fun a w _ => (Float.ofBits a + Float.ofBits w).toBits) h T).get x) =
      ((p.rowsOf x.val).filterMap d.get).foldl (· + ·) 0 := fun cl T => by
    rw [p.get_foldCols]
    exact p.foldVals_eq d _ h T Float.ofBits (· + ·) x (fun _ _ _ _ => Float.ofBits_toBits _)
  unfold momentsCol
  cases sd with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [Column.get_ofFnF64]
    simp only [hc, hs, Bool.cond_false]; rfl
  | true =>
    simp only [ite_true]
    rw [Column.get_ofFnF64]
    simp only [hc, Bool.cond_true]
    unfold stdL
    split
    · rfl
    · simp only
      congr 4
      rw [p.get_foldCols]
      refine p.foldVals_eq d _ h _ Float.ofBits
        (fun a y => a + (y - ((p.rowsOf x.val).filterMap d.get).foldl (· + ·) 0 / ((p.rowsOf x.val).filterMap d.get).length.toFloat) *
          (y - ((p.rowsOf x.val).filterMap d.get).foldl (· + ·) 0 / ((p.rowsOf x.val).filterMap d.get).length.toFloat)) x (fun a w i hi => ?_)
      have ei : (⟨p.g i, p.lt i⟩ : Fin p.ng) = x := Fin.ext hi
      rw [Float.ofBits_toBits, ei, Buf.get_ofFnT, Float.ofBits_toBits, hc, hs]

theorem filterMap_toF {t : DType} {tf : t.Val → Float} (conv : ToF t tf) (h : n * 8 < USize.size) (v : Column t n) (l : List (Fin n)) :
    l.filterMap (conv.run h v).get = (nonNull ((l.map fun i => (v.get i, i.val)).map (·.1))).map tf := by
  rw [List.map_map, nonNull]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, conv.ok, List.map_cons, List.filterMap_cons]
    simp only [Function.comp, id]
    cases v.get i with
    | none => exact ih
    | some x => exact congrArg (_ :: ·) ih

/-- A média de uma coluna inteira, com as somas em `Int64`. -/
def meanKind (p : Parts n) {t : DType} {tf : t.Val → Float} (k : IntKind t tf) (v : Column t n) (h : n * 8 < USize.size) (T : Nat) :
    Option (Column .float64 p.ng) :=
  match k, v with
  | .i32, ⟨d, none⟩ => p.meanInt (fun _ => true) (fun i => (Buf.get d i : UInt32).toInt32.toInt64) h T
  | .i32, ⟨d, some b⟩ => p.meanInt b.get (fun i => (Buf.get d i : UInt32).toInt32.toInt64) h T
  | .u32, ⟨d, none⟩ => p.meanInt (fun _ => true) (fun i => (Buf.get d i : UInt32).toUInt64.toInt64) h T
  | .u32, ⟨d, some b⟩ => p.meanInt b.get (fun i => (Buf.get d i : UInt32).toUInt64.toInt64) h T
  | .i64, ⟨d, none⟩ => p.meanInt (fun _ => true) (fun i => (Buf.get d i : UInt64).toInt64) h T
  | .i64, ⟨d, some b⟩ => p.meanInt b.get (fun i => (Buf.get d i : UInt64).toInt64) h T

theorem meanKind_eq (p : Parts n) {t : DType} {tf : t.Val → Float} (k : IntKind t tf) (v : Column t n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31)
    (T : Nat) {m : Column .float64 p.ng} (e : meanKind p k v h T = some m) (x : Fin p.ng) :
    m.get x = meanL (((p.rowsOf x.val).filterMap v.get).map tf) := by
  have key : ∀ (ok : Fin n → Bool) (y : Fin n → Int64), p.meanInt ok y h T = some m →
      (∀ i, (v.get i).map tf = (if ok i then some (y i).toInt else none).map Float.ofInt) → m.get x = meanL (((p.rowsOf x.val).filterMap v.get).map tf) := by
    intro ok y e hy
    rw [p.get_meanInt ok y h hn T e]
    simp only [List.map_filterMap, hy]
  have i32 : ∀ z : Int32, NumT.toFloat (t := .int32) z = Float.ofInt z.toInt64.toInt := fun z => by rw [Int32.toInt_toInt64]; rfl
  have u32 : ∀ z : UInt32, NumT.toFloat (t := .uint32) z = Float.ofInt z.toUInt64.toInt64.toInt := fun z => by rw [toInt_ofU32]; rfl
  cases k with
  | i32 =>
    obtain ⟨d, b⟩ := v
    cases b with
    | none => exact key _ _ e fun i => congrArg some (i32 _)
    | some b =>
      refine key _ _ e fun i => ?_
      rw [Column.get_eq_validAt]
      show Option.map _ (if b.get i then _ else _) = _
      cases b.get i with
      | false => rfl
      | true => exact congrArg some (i32 _)
  | u32 =>
    obtain ⟨d, b⟩ := v
    cases b with
    | none => exact key _ _ e fun i => congrArg some (u32 _)
    | some b =>
      refine key _ _ e fun i => ?_
      rw [Column.get_eq_validAt]
      show Option.map _ (if b.get i then _ else _) = _
      cases b.get i with
      | false => rfl
      | true => exact congrArg some (u32 _)
  | i64 =>
    obtain ⟨d, b⟩ := v
    cases b with
    | none => exact key _ _ e fun i => rfl
    | some b =>
      refine key _ _ e fun i => ?_
      rw [Column.get_eq_validAt]
      show Option.map _ (if b.get i then _ else _) = _
      cases b.get i <;> rfl

/-- `momentsCol` de uma coluna ainda não convertida. A média de inteiros sai das somas em `Int64`, se elas forem exatas em `Float`. -/
def momentsOf (p : Parts n) (sd : Bool) {t : DType} {tf : t.Val → Float} (conv : ToF t tf) (v : Column t n) (h : n * 8 < USize.size) (T : Nat) :
    Column .float64 p.ng :=
  match if sd then none else conv.int.bind fun k => meanKind p k v h T with
  | some m => m
  | none => momentsCol p sd (conv.run h v) h T

theorem momentsOf_eq (p : Parts n) (sd : Bool) {t : DType} {tf : t.Val → Float} (conv : ToF t tf) (v : Column t n) (h : n * 8 < USize.size)
    (hn : n < 2 ^ 31) (T : Nat) (x : Fin p.ng) :
    (momentsOf p sd conv v h T).get x = (cond sd stdL meanL) ((p.rowsOf x.val).filterMap (conv.run h v).get) := by
  unfold momentsOf
  split
  · rename_i m e
    cases sd with
    | true => cases e
    | false =>
      obtain ⟨k, _, e⟩ := Option.bind_eq_some_iff.mp e
      rw [meanKind_eq p k v h hn T e, show (conv.run h v).get = fun i => (v.get i).map tf from funext (conv.ok h v), List.map_filterMap]
      rfl
  · exact momentsCol_eq p sd _ h hn T x

/-! ## Um cálculo por grupo -/

/-- O que várias agregações do mesmo `agg` aproveitam, calculado quando a primeira precisa. -/
structure GroupCtx (c : Column k n) where
  last : Thunk (Option { g : GroupAgg n // LastOf c g })
  parts : Thunk (Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) })
  /-- Os grupos já numerados, se compensa usá-los em todas as tabelas. -/
  base : Thunk (Option (PartBase c)) := .mk fun _ => none

/-- Uma tabela do kernel: pela posição de cada grupo, se eles estão numerados; senão, por hash. -/
def GroupCtx.tabFor {c : Column k n} (X : GroupCtx c) (hn : KernelFits n) (h : n * 8 < USize.size) (T : Nat) {t : DType} (kd : KernIn t) (v : Column t n) :
    Option (TabFor c kd v) :=
  match X.base.get with
  | none => Tabulean.tabFor c hn T kd v
  | some B => match hg : B.tabOf hn kd v h T with
    | none => none
    | some g => some ⟨g, B.tabOf_spec hn kd v h T g hg⟩

/-- A partição de uma coluna que já traz números de grupo (`Cols.gidCol`), sem numerar de novo. -/
def Parts.ofCol (c : Column .int32 n) (T : Nat) : Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  match c with
  | ⟨gid, none⟩ => match hp : Parts.ofGid gid T with
    | none => none
    | some p => some ⟨p, fun i j => by
        show ((p.gid.get i).toNat == (p.gid.get j).toNat) = ((Buf.get gid i).toInt32 == (Buf.get gid j).toInt32)
        rw [Parts.gid_ofGid hp, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun e => by rw [UInt32.toNat_inj.mp e], fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e⟩⟩
  | ⟨_, some _⟩ => none

/-- A partição de uma coluna-chave. -/
def partsOfCol (c : Column k n) (h : n * 8 < USize.size) (T : Nat) :
    Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  match hp : partsOf (.cons "k" c .nil : Cols [("k", k)] n) h T with
  | none => none
  | some p => some ⟨p, fun i j => (partsOf_spec hp i j).trans (by
      show (c.get i == c.get j && true) = _
      rw [Bool.and_true])⟩

/-- Quantos grupos há, mais ou menos, pelas repetições numa amostra: `m` linhas de `g` grupos repetem cerca de `m² / 2g` vezes. -/
def chavesNaAmostra (c : Column k n) (h : n * 8 < USize.size) : Nat :=
  let m := min n 4096
  have hm : m ≤ n := Nat.min_le_left ..
  have hs : m * 8 < USize.size := by omega
  match partsOfCol (c.gather (Chain.sampleRow hm) hs) hs 1 with
  | some p => m * m / (2 * (m - p.1.ng) + 1)
  | none => 0

/-- Há grupos demais para uma tabela de presença com `nv` valores? Então numerar as chaves custaria mais do que o hash dos pares.
Só escolhe o caminho: o resultado é o mesmo. -/
def muitasChaves (c : Column k n) (h : n * 8 < USize.size) (nv : Nat) : Bool := decide (8 * n < chavesNaAmostra c h * max nv 16)

/-- Numa amostra, ao menos um quarto das linhas tem a chave da linha seguinte? -/
def chavesJuntas (c : Column k n) : Bool :=
  let m := min (n - 1) 1024
  let iguais := (List.range m).countP fun j =>
    let r := j * ((n - 1) / m)
    if hr : r + 1 < n then c.eqRow ⟨r, by omega⟩ ⟨r + 1, hr⟩ else false
  decide (m ≤ 4 * iguais)

/-- Vale a pena contar os distintos pela cadeia de cada chave (`uniqCol`)? Com as linhas de cada chave juntas, sim, até uma média de 16 por
grupo. Espalhadas, cada passo da cadeia espera a memória, e só compensa até 4. Só escolhe o caminho: o resultado é o mesmo. -/
def gruposPequenos (c : Column k n) (h : n * 8 < USize.size) : Bool :=
  decide (n ≤ (if chavesJuntas c then 16 else 4) * chavesNaAmostra c h)

/-- Este cálculo usa a partição das linhas? -/
def PerGroup.numera {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} : PerGroup f → Bool
  | .moments .. | .quant .. | .best .. => true
  | _ => false

/-- Quantas passadas pelas linhas as agregações pedem, e se alguma precisa dos grupos numerados (`Parts`). -/
def Aggs.passadas {σ : Schema} : {α : Schema} → Aggs σ α → Nat × Bool
  | [], .nil => (0, false)
  | _ :: _, .cons _ a rest =>
    let (m, b) := rest.passadas
    match a.kern with
    | some kr => (match kr.kind with | .none => m | _ => m + 1, b)
    | none => (m + 1, b || match a.group with | some pg => pg.numera | none => false)

/-- Vale a pena numerar os grupos de uma chave que o kernel lê direto? Numerar custa umas três passadas do kernel com poucas chaves, e menos de uma
quando a tabela delas não cabe no cache. Com as linhas de cada chave juntas, a tabela por blocos do kernel é pequena, e ele ganha.
Só escolhe o caminho: o resultado é o mesmo. -/
def numeraAntes (c : Column k n) (h : n * 8 < USize.size) (passadas : Nat × Bool) : Bool :=
  passadas.2 || (!chavesJuntas c && (3 ≤ passadas.1 || 20000 ≤ chavesNaAmostra c h))

/-- `f` em cada grupo, dada a tabela `b` com as primeiras linhas. -/
structure GroupReader (c : Column k n) {t u : DType} (f : List (Option t.Val × Nat) → Option u.Val) (v : Column t n) where
  r : GroupAgg n → Nat → Option u.Val
  ok : ∀ b, (∃ op w, GroupOf c op w b) → ∀ j (h : j < (grp c).length), r b j = f (grpVals c v j h)
  pick : Option (FirstPick u n) := none
  pok : ∀ b j s, pick = some s → r b j = s.at (firstOf b j) := by intro _ _ _ h; cases h

theorem FirstPick.at_parts {u : DType} (p : Parts n) (x : Column u p.ng) (o : Option (Fin n)) :
    (match o with | some i => x.get ⟨p.g i, p.lt i⟩ | none => none) = (⟨p.ng, x, some p.gid⟩ : FirstPick u n).at o := by
  cases o with
  | none => rfl
  | some i =>
    show _ = if h : (p.gid.get i).toNat < p.ng then x.get ⟨_, h⟩ else none
    rw [dite_eq_left (p.lt i)]; rfl

theorem FirstPick.at_rows {u : DType} (hn : n < 2 ^ 31) (x : Column u n) (o : Option (Fin n)) :
    (match o with | some i => x.get i | none => none) = (⟨n, x, none⟩ : FirstPick u n).at o := by
  cases o with
  | none => rfl
  | some i =>
    have e : (UInt32.ofNat i.val).toNat = i.val := UInt32.toNat_ofNat_of_lt' (by have := i.isLt; show _ < 2 ^ 32; omega)
    show _ = if h : (UInt32.ofNat i.val).toNat < n then x.get ⟨_, h⟩ else none
    simp only [e, i.isLt, dite_true]

/-- Nenhuma linha antes da primeira do grupo tem a chave dele. -/
theorem grp_first (c : Column k n) (j : Nat) (hj : j < (grp c).length) (r : Fin n) (hr : r.val < (grp c)[j].1.val) :
    (c.get r == c.get (grp c)[j].1) = false := by
  refine Bool.eq_false_iff.mpr fun e => ?_
  have hm : r ∈ (grp c)[j].2 := by rw [grp_rows c j hj]; exact List.mem_filter.mpr ⟨List.mem_finRange r, e⟩
  have hs : ((grp c)[j].2).Pairwise (· < ·) := by rw [grp_rows c j hj]; exact (List.pairwise_lt_finRange n).filter _
  obtain ⟨ys, e⟩ := grp_head c _ (List.getElem_mem hj)
  rw [e] at hm hs
  rcases List.mem_cons.mp hm with h | h
  · rw [h] at hr; omega
  · have := (List.pairwise_cons.mp hs).1 r h
    have : (grp c)[j].1.val < r.val := this
    omega

/-- As linhas da partição da primeira linha do grupo são as do grupo. -/
theorem rowsOf_grp (c : Column k n) (p : Parts n) (hp : ∀ i j, (p.g i == p.g j) = (c.get i == c.get j)) (j : Nat) (hj : j < (grp c).length) :
    p.rowsOf (p.g (grp c)[j].1) = (grp c)[j].2 := by
  rw [grp_rows c j hj]; unfold Parts.rowsOf; congr 1; funext i; exact hp _ _

def PerGroup.run (c : Column k n) (hn : KernelFits n) (h : n * 8 < USize.size) (X : GroupCtx c) (T : Nat) {t : DType} (v : Column t n) :
    {u : DType} → {f : List (Option t.Val × Nat) → Option u.Val} → PerGroup f → Option (GroupReader c f v)
  | _, _, .first => some ⟨fun b j => match firstOf b j with | some i => v.get i | none => none, fun b ⟨_, _, G⟩ j hj => by
      obtain ⟨ys, e⟩ := grp_head c _ (List.getElem_mem hj)
      simp only [firstOf_eq G hn.2 j hj, grpVals]
      rw [e]; rfl, some ⟨n, v, none⟩, fun b j _ e => by
        cases e
        show (match firstOf b j with | some i => v.get i | none => none) = _
        cases firstOf b j with
        | none => rfl
        | some i =>
          have e : (UInt32.ofNat i.val).toNat = i.val := UInt32.toNat_ofNat_of_lt' (by have := i.isLt; have := hn.2; show _ < 2 ^ 32; omega)
          show _ = if h : (UInt32.ofNat i.val).toNat < n then v.get ⟨_, h⟩ else none
          simp only [e, i.isLt, dite_true]⟩
  | _, _, .last => match X.last.get with
    | none => none
    | some ⟨g, hg⟩ => some ⟨fun _ j => let r := (g.raw j 3).toNat; if h : r < n then v.get ⟨r, h⟩ else none, fun _ _ j hj => by
        have e := hg j hj
        simp only [grpVals, List.getLast?_map]
        cases hl : (grp c)[j].2.getLast? with
        | none => rw [hl] at e; cases e
        | some i =>
          rw [hl] at e
          have e : (g.raw j 3).toNat = i.val := by simpa using e
          simp only [e]
          rw [dite_eq_left i.isLt]; rfl, none, fun _ _ _ e => by cases e⟩
  | _, _, .nUnique =>
    let presenca : Option (GroupReader c _ v) := match Parts.ofCol? v h T with
      | none => none
      | some q => match if muitasChaves c h q.1.ng then none else X.parts.get with
        | none => none
        | some ⟨p, hp⟩ => match p.nUniq v q h T with
          | none => none
          | some ⟨r, hr⟩ => some ⟨fun b j => match firstOf b j with | some i => some (r.get ⟨p.g i, p.lt i⟩).toInt64 | none => none, fun b ⟨_, _, G⟩ j hj => by
              simp only [firstOf_eq G hn.2 j hj, hr]
              rw [rowsOf_grp c p hp j hj]
              unfold grpVals
              rw [List.map_map]; rfl, none, fun _ _ _ e => by cases e⟩
    match presenca with
    | some r => some r
    | none => if hg : (k ≠ .utf8 ∧ t ≠ .utf8 ∧ k.prim ≠ .int128 ∧ t.prim ≠ .int128) ∧ gruposPequenos c h = true then
      let x := uniqCol c v h T
      some ⟨fun b j => match firstOf b j with | some i => x.get i | none => none, fun b ⟨_, _, G⟩ j hj => by
        simp only [firstOf_eq G hn.2 j hj, x]
        rw [get_uniqCol hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2 c v h (by have := hn.2; omega) T _ (grp_first c j hj), ← grp_rows c j hj]
        unfold grpVals
        rw [List.map_map]; rfl, some ⟨n, x, none⟩, fun b j _ e => by cases e; exact FirstPick.at_rows hn.2 x _⟩
    else match uniqueTab c hn h v T with
      | none => none
      | some ⟨g, hg⟩ => some ⟨fun _ j => some (g.raw j 4).toInt64, fun _ _ j hj => congrArg some (hg j hj), none, fun _ _ _ e => by cases e⟩
  | _, _, .moments sd conv hf => match X.parts.get with
    | none => none
    | some ⟨p, hp⟩ =>
      let m := momentsOf p sd conv v h T
      some ⟨fun b j => match firstOf b j with | some i => m.get ⟨p.g i, p.lt i⟩ | none => none, fun b ⟨_, _, G⟩ j hj => by
        simp only [firstOf_eq G hn.2 j hj, m]
        rw [momentsOf_eq p sd conv v h hn.2, hf]
        refine congrArg (cond sd stdL meanL) ?_
        show (p.rowsOf (p.g (grp c)[j].1)).filterMap _ = _
        rw [rowsOf_grp c p hp j hj]; exact filterMap_toF conv h v _, some ⟨p.ng, m, some p.gid⟩, fun b j _ e => by cases e; exact FirstPick.at_parts p _ _⟩
  | _, _, .quant q m conv hf => match X.parts.get with
    | none => none
    | some ⟨p, hp⟩ => match p.quantCol q m (conv.run h v) h hn.2 T with
      | none => none
      | some ⟨r, hr⟩ =>
        some ⟨fun b j => match firstOf b j with | some i => r.get ⟨p.g i, p.lt i⟩ | none => none, fun b ⟨_, _, G⟩ j hj => by
          simp only [firstOf_eq G hn.2 j hj]
          rw [hr, hf]
          refine congrArg (Quant.quantL q m) ?_
          show (p.rowsOf (p.g (grp c)[j].1)).filterMap _ = _
          rw [rowsOf_grp c p hp j hj]; exact filterMap_toF conv h v _, some ⟨p.ng, r, some p.gid⟩, fun b j _ e => by cases e; exact FirstPick.at_parts p _ _⟩
  | _, _, .best mx hf => match X.parts.get with
    | none => none
    | some ⟨p, hp⟩ =>
      let m := p.bestRows v mx h T
      some ⟨fun b j => match firstOf b j with | some i => bestVal v (m.get ⟨p.g i, p.lt i⟩) | none => none, fun b ⟨_, _, G⟩ j hj => by
        simp only [firstOf_eq G hn.2 j hj, m]
        rw [p.bestRows_eq v hn.2, hf]
        refine congrArg (GAgg.best (betterOf t mx) none) ?_
        show (p.rowsOf (p.g (grp c)[j].1)).filterMap _ = _
        rw [rowsOf_grp c p hp j hj, grpVals, List.filterMap_map]; rfl, none, fun _ _ _ e => by cases e⟩
end

/-! ## Todas as agregações de um `agg` -/

section
variable {σ : Schema} {k : DType} (df : DataFrame σ) (c : Column k df.nrows)

/-- As posições de `FirstPick`, uma por grupo. -/
def FirstPick.ids' {u : DType} {n : Nat} (s : FirstPick u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) : Buf UInt32 m :=
  have h4 : m * Word.width UInt32 < USize.size := by show m * 4 < _; omega
  match s.ids with
  | none => Buf.ofFnT m (fun j => match firstOf b j with | some i => UInt32.ofNat i.val | none => 0xFFFFFFFF) h4 T
  | some g => Buf.ofFnT m (fun j => match firstOf b j with | some i => g.get i | none => 0xFFFFFFFF) h4 T

theorem FirstPick.get_ids' {u : DType} {n : Nat} (s : FirstPick u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) (j : Fin m) :
    (s.ids' b m h T).get j = match firstOf b j with | some i => s.idx i | none => 0xFFFFFFFF := by
  unfold ids' idx
  simp only
  split <;> rename_i e <;> rw [Buf.get_ofFnT] <;> cases firstOf b j <;> simp only [e]

/-- A coluna de `FirstPick`, por cópia; `none` se um grupo não tem posição, o que não acontece. -/
def FirstPick.col {u : DType} {n : Nat} (s : FirstPick u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat) : Option (Column u m) :=
  let ix := s.ids' b m h T
  if hk : s.k ≤ 0xFFFFFFFF ∧ allRows (fun j => decide ((ix.get j).toNat < s.k)) T = true then
    some (s.x.pickB ix (fun j => of_decide_eq_true (allRows_spec _ _ hk.2 j)) h T)
  else none

theorem FirstPick.get_col {u : DType} {n : Nat} (s : FirstPick u n) (b : GroupAgg n) (m : Nat) (h : m * 8 < USize.size) (T : Nat)
    {c : Column u m} (e : s.col b m h T = some c) (j : Fin m) : c.get j = s.at (firstOf b j) := by
  unfold col at e
  simp only at e
  split at e
  · rename_i hk
    cases e
    have hj := of_decide_eq_true (allRows_spec _ _ hk.2 j)
    rw [Column.get_pickB]
    have g := s.get_ids' b m h T j
    cases hf : firstOf b j with
    | none =>
      rw [hf] at g
      have g : (s.ids' b m h T).get j = 0xFFFFFFFF := g
      rw [g] at hj
      have : (0xFFFFFFFF : UInt32).toNat = 0xFFFFFFFF := rfl
      omega
    | some i =>
      rw [hf] at g
      have g : (s.ids' b m h T).get j = s.idx i := g
      rw [g] at hj
      unfold FirstPick.at
      simp only [hj, dite_true]
      congr 1
      exact Fin.ext (congrArg UInt32.toNat g)
  · cases e

/-- A coluna dos `m` primeiros grupos. -/
def Reader.col {u : DType} {ev : List (Row σ × Nat) → Option u.Val} (r : Reader df c ev) (b : Tab df c) (m : Nat) (h : m * 8 < USize.size) (T : Nat) :
    Column u m :=
  match r.words with
  | some w => wordsCol w b.g m h T
  | none => match r.pick.bind fun s => s.col b.g m h T with
    | some c => c
    | none => Column.ofFn m (fun j => r.r b j) h

theorem Reader.get_col {u : DType} {ev : List (Row σ × Nat) → Option u.Val} (r : Reader df c ev) (b : Tab df c) (m : Nat) (h : m * 8 < USize.size)
    (T : Nat) (j : Fin m) : (r.col df c b m h T).get j = r.r b j.val := by
  unfold col
  split
  · rename_i w hw; rw [get_wordsCol, r.wok b j.val w hw]
  split
  · rename_i x hx
    obtain ⟨s, hs, hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [s.get_col b.g m h T hx, r.pok b j.val s hs]
  · rw [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id]; rfl

/-- Colunas de saída de `m` grupos: dadas as tabelas, a linha `j` são os agregados do grupo `j`. -/
def ColsReader {α : Schema} (as : Aggs σ α) : Type :=
  { r : Tab df c → (m : Nat) → m * 8 < USize.size → Cols α m //
    ∀ b m hm (j : Fin m) (h : j.val < (grp c).length), (r b m hm).row j = as.eval (grpRows df c j h) }

/-- Uma agregação fora do kernel, pelo seu cálculo por grupo. -/
def AggExpr.perGroup (hn : KernelFits df.nrows) (X : GroupCtx c) (T : Nat) {u : DType} (a : AggExpr σ u) : Option (Reader df c a.eval) :=
  match a.group with
  | none => none
  | some pg => match pg.run c hn df.small X T (a.e.evalCol df) with
    | none => none
    | some r => some ⟨fun b => r.1 b.g, fun b j hj => by
        refine (r.2 b.g b.ok.1 j hj).trans ?_
        show _ = a.f _
        unfold grpVals grpRows
        rw [List.map_map, evalCol_get]; rfl, none, (fun _ _ _ e => by cases e), r.pick, fun b j s e => r.pok b.g j s e⟩

/-- Todas as agregações por tabelas e cálculos por grupo; `none` se alguma não tiver um. -/
def Aggs.fast (hn : KernelFits df.nrows) (X : GroupCtx c) (T : Nat) : {α : Schema} → (as : Aggs σ α) → List (Tab df c) →
    Option (List (Tab df c) × ColsReader df c as)
  | [], .nil, tabs => some (tabs, ⟨fun _ _ _ => .nil, fun _ _ _ _ _ => rfl⟩)
  | (_, u) :: _, .cons nm a rest, tabs =>
    match (match a.fast df c hn (X.tabFor hn df.small T) tabs with | some r => some r | none => (a.perGroup df c hn X T).map (tabs, ·)) with
    | none => none
    | some (tabs, r) =>
      match rest.fast hn X T tabs with
      | none => none
      | some (tabs, rs) =>
        some (tabs, ⟨fun b m hm => .cons nm (r.col df c b m hm T) (rs.1 b m hm),
          fun b m hm j h => by
            show ((r.col df c b m hm T).get j, (rs.1 b m hm).row j) = _
            rw [r.get_col, r.ok b j h, rs.2 b m hm j h]
            rfl⟩)
end
end Tabulean
