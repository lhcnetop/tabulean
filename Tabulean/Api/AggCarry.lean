import Tabulean.Api.FirstIds
import Tabulean.Api.AggWhole
import Tabulean.Compute.Concat

/-! # O acumulador que continua no próximo pedaço

`groupAgg` acumula as linhas de um frame. Aqui o estado de cada grupo fica guardado, e as linhas de outro frame
continuam dele: cinco palavras por grupo, com o estado de `Op.step`: o bloco de linhas aberto, o par dos
blocos fechados e o par do bloco aberto. Por isso a soma de `float64` de um arquivo lido em pedaços tem os mesmos
bits da soma do arquivo inteiro, quaisquer que sejam os cortes (`carryGo`, `Op.blocks`). -/

namespace Tabulean.AggCarry
open GAgg (Op)

/-- Estado de um grupo: o de `Op.step`. -/
abbrev Cell := Op.St × Option (Nat × Op.St)

def cell0 : Cell := ((0, 0), none)

/-- O estado pelas cinco palavras. A primeira é o número do bloco aberto mais um, ou zero. -/
def ofWords (b s c os oc : UInt64) : Cell := ((s, c), if b = 0 then none else some (b.toNat - 1, (os, oc)))

/-- O estado do grupo `g`. -/
def cellAt (a : ByteArray) (g : Nat) : Cell :=
  ofWords (W64.read a (g * 5)) (W64.read a (g * 5 + 1)) (W64.read a (g * 5 + 2)) (W64.read a (g * 5 + 3)) (W64.read a (g * 5 + 4))

/-- Os cinco de `g`, mudados de uma vez. -/
@[inline] def put5 (a : ByteArray) (i : USize) (b s c os oc : UInt64) : ByteArray :=
  Raw.wr64 (Raw.wr64 (Raw.wr64 (Raw.wr64 (Raw.wr64 a i b) (i + 1) s) (i + 2) c) (i + 3) os) (i + 4) oc

theorem size_put5 (a : ByteArray) (i : USize) (b s c os oc : UInt64) : (put5 a i b s c os oc).size = a.size := by
  simp [put5]

theorem idx5 {i : USize} {g ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (h : ng * 40 < USize.size) :
    (i + 1).toNat = g * 5 + 1 ∧ (i + 2).toNat = g * 5 + 2 ∧ (i + 3).toNat = g * 5 + 3 ∧ (i + 4).toNat = g * 5 + 4 := by
  have : 5 < USize.size := Nat.lt_of_lt_of_le (by decide) USize.le_size
  have k : ∀ j : Nat, j < 5 → (USize.ofNat j).toNat = j := fun j hj => toNat_ofNat_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := k 1 (by omega); rw [usize_toNat_add_lt _ _ (by rw [hi]; show _ + (USize.ofNat 1).toNat < _; omega), hi]; exact congrArg _ this
  · have := k 2 (by omega); rw [usize_toNat_add_lt _ _ (by rw [hi]; show _ + (USize.ofNat 2).toNat < _; omega), hi]; exact congrArg _ this
  · have := k 3 (by omega); rw [usize_toNat_add_lt _ _ (by rw [hi]; show _ + (USize.ofNat 3).toNat < _; omega), hi]; exact congrArg _ this
  · have := k 4 (by omega); rw [usize_toNat_add_lt _ _ (by rw [hi]; show _ + (USize.ofNat 4).toNat < _; omega), hi]; exact congrArg _ this

theorem put5_eq {a : ByteArray} {i : USize} {g ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (hs : a.size = ng * 40)
    (hs' : a.size < USize.size) (b s c os oc : UInt64) : put5 a i b s c os oc =
      W64.write (W64.write (W64.write (W64.write (W64.write a (g * 5) b) (g * 5 + 1) s) (g * 5 + 2) c) (g * 5 + 3) os) (g * 5 + 4) oc := by
  obtain ⟨e1, e2, e3, e4⟩ := idx5 hi hg (by rw [← hs]; exact hs')
  unfold put5
  simp only [Raw.wr64_eq, W64.size_write, hs', hi, e1, e2, e3, e4]

theorem cell_put_self {a : ByteArray} {i : USize} {g ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (hs : a.size = ng * 40)
    (hs' : a.size < USize.size) (b s c os oc : UInt64) : cellAt (put5 a i b s c os oc) g = ofWords b s c os oc := by
  rw [put5_eq hi hg hs hs']
  unfold cellAt
  have S : ∀ (d : ByteArray) (j : Nat) (v : UInt64), d.size = a.size → j < g * 5 + 5 → W64.read (W64.write d j v) j = v := fun d j v h1 h2 =>
    W64.read_write_self d j v (by rw [h1, hs]; omega) (by rw [h1]; exact hs')
  have N : ∀ (d : ByteArray) (j l : Nat) (v : UInt64), j ≠ l → W64.read (W64.write d j v) l = W64.read d l := W64.read_write_ne
  rw [N _ (g * 5 + 4) (g * 5) _ (by omega), N _ (g * 5 + 3) (g * 5) _ (by omega), N _ (g * 5 + 2) (g * 5) _ (by omega),
    N _ (g * 5 + 1) (g * 5) _ (by omega), S _ (g * 5) _ rfl (by omega),
    N _ (g * 5 + 4) (g * 5 + 1) _ (by omega), N _ (g * 5 + 3) (g * 5 + 1) _ (by omega), N _ (g * 5 + 2) (g * 5 + 1) _ (by omega),
    S _ (g * 5 + 1) _ (by rw [W64.size_write]) (by omega),
    N _ (g * 5 + 4) (g * 5 + 2) _ (by omega), N _ (g * 5 + 3) (g * 5 + 2) _ (by omega),
    S _ (g * 5 + 2) _ (by rw [W64.size_write, W64.size_write]) (by omega),
    N _ (g * 5 + 4) (g * 5 + 3) _ (by omega), S _ (g * 5 + 3) _ (by rw [W64.size_write, W64.size_write, W64.size_write]) (by omega),
    S _ (g * 5 + 4) _ (by rw [W64.size_write, W64.size_write, W64.size_write, W64.size_write]) (by omega)]

theorem cell_put_ne {a : ByteArray} {i : USize} {g g' ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (hs : a.size = ng * 40)
    (hs' : a.size < USize.size) (hne : g ≠ g') (b s c os oc : UInt64) : cellAt (put5 a i b s c os oc) g' = cellAt a g' := by
  rw [put5_eq hi hg hs hs']
  unfold cellAt
  have N : ∀ (l : Nat), (∀ j < 5, g * 5 + j ≠ l) →
      W64.read (W64.write (W64.write (W64.write (W64.write (W64.write a (g * 5) b) (g * 5 + 1) s) (g * 5 + 2) c) (g * 5 + 3) os) (g * 5 + 4) oc) l =
        W64.read a l := fun l h => by
    rw [W64.read_write_ne _ _ _ _ (h 4 (by omega)), W64.read_write_ne _ _ _ _ (h 3 (by omega)), W64.read_write_ne _ _ _ _ (h 2 (by omega)),
      W64.read_write_ne _ _ _ _ (h 1 (by omega)), W64.read_write_ne _ _ _ _ (show g * 5 ≠ l from h 0 (by omega))]
  rw [N _ (fun j _ => by omega), N _ (fun j _ => by omega), N _ (fun j _ => by omega), N _ (fun j _ => by omega), N _ (fun j _ => by omega)]

/-- Um valor, ou nulo, entra no estado de `i / 5`, no bloco `b - 1`. -/
@[inline] def stepAt (op : Op) (a : ByteArray) (i : USize) (b : UInt64) (ok : Bool) (x : Unit → UInt64) : ByteArray :=
  let b' := Raw.rd64 a i
  let s := Raw.rd64 a (i + 1)
  let c := Raw.rd64 a (i + 2)
  let os := Raw.rd64 a (i + 3)
  let oc := Raw.rd64 a (i + 4)
  if b' == b then
    if ok then let v := x (); put5 a i b s c (op.addS os oc v) (op.addC os oc v) else a
  else
    let s' := if b' == 0 then s else op.mrgS s c os oc
    let c' := if b' == 0 then c else op.mrgC s c os oc
    if ok then let v := x (); put5 a i b s' c' (op.addS 0 0 v) (op.addC 0 0 v) else put5 a i b s' c' 0 0

theorem size_stepAt (op : Op) (a : ByteArray) (i : USize) (b : UInt64) (ok : Bool) (x : Unit → UInt64) :
    (stepAt op a i b ok x).size = a.size := by
  unfold stepAt; simp only; repeat' split
  all_goals simp only [size_put5]

theorem cell_stepAt_ne (op : Op) {a : ByteArray} {i : USize} {g g' ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (hs : a.size = ng * 40)
    (hs' : a.size < USize.size) (hne : g ≠ g') (b : UInt64) (ok : Bool) (x : Unit → UInt64) :
    cellAt (stepAt op a i b ok x) g' = cellAt a g' := by
  unfold stepAt; simp only; repeat' split
  all_goals first | exact cell_put_ne hi hg hs hs' hne .. | rfl

theorem cell_stepAt_self (op : Op) {a : ByteArray} {i : USize} {g ng : Nat} (hi : i.toNat = g * 5) (hg : g < ng) (hs : a.size = ng * 40)
    (hs' : a.size < USize.size) (b : UInt64) (ok : Bool) (x : Unit → UInt64) (pos : Nat) (hb : b.toNat = pos / blockSize + 1) :
    cellAt (stepAt op a i b ok x) g = op.step (cellAt a g) (if ok then some (x ()) else none, pos) := by
  obtain ⟨e1, e2, e3, e4⟩ := idx5 hi hg (by rw [← hs]; exact hs')
  have hb0 : b ≠ 0 := fun e => by rw [e] at hb; simp at hb
  have hbp : pos / blockSize = b.toNat - 1 := by rw [hb]; rfl
  unfold stepAt
  simp only [Raw.rd64_eq _ _ hs', hi, e1, e2, e3, e4]
  have hc : cellAt a g = ofWords (W64.read a (g * 5)) (W64.read a (g * 5 + 1)) (W64.read a (g * 5 + 2)) (W64.read a (g * 5 + 3)) (W64.read a (g * 5 + 4)) := rfl
  generalize W64.read a (g * 5) = b' at hc ⊢
  generalize W64.read a (g * 5 + 1) = s at hc ⊢
  generalize W64.read a (g * 5 + 2) = c at hc ⊢
  generalize W64.read a (g * 5 + 3) = os at hc ⊢
  generalize W64.read a (g * 5 + 4) = oc at hc ⊢
  by_cases h : b' = b
  · subst h
    rw [ite_eq_left (beq_self_eq_true _)]
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hc]; simp [ofWords, hb0, Op.step, hbp, Op.addO]
    | true =>
      simp only [ite_true]
      rw [cell_put_self hi hg hs hs', hc]; simp [ofWords, hb0, Op.step, hbp, Op.addO, Op.add]
  · rw [ite_eq_right (by simpa using h)]
    by_cases h0 : b' = 0
    · subst h0
      cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, beq_self_eq_true] <;>
        (rw [cell_put_self hi hg hs hs', hc]; simp [ofWords, hb0, Op.step, hbp, Op.addO, Op.add])
    · have hn : (b'.toNat - 1 == b.toNat - 1) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have h1 : b'.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
        have h2 : b.toNat ≠ 0 := by omega
        exact h (UInt64.toNat_inj.mp (by omega))
      have h0' : (b' == 0) = false := by simpa using h0
      cases ok <;> simp only [Bool.false_eq_true, ite_false, ite_true, h0'] <;>
        (rw [cell_put_self hi hg hs hs', hc]; simp [ofWords, hb0, h0, Op.step, hbp, hn, Op.addO, Op.add, Op.mrg])

/-- As linhas do grupo `g`, com a posição delas no total, como `Op.step` as recebe. -/
def feed {n : Nat} (grp : Fin n → Nat) (w : Fin n → Option UInt64) (base : Nat) (is : List (Fin n)) (g : Nat) : List (Option UInt64 × Nat) :=
  (is.filter (grp · == g)).map fun i => (w i, base + i.val)

theorem nat_beq_self (n : Nat) : (n == n) = true := beq_self_eq_true n

/-- O laço: cada linha, em ordem, continua o estado do grupo dela. -/
@[specialize op ok x] def carryGo {n ng : Nat} (op : Op) (ok : Fin n → Bool) (x : Fin n → UInt64) (ids : Buf UInt32 n)
    (hid : ∀ i, (ids.get i).toNat < ng) (base : Nat) (bU : UInt64) (hbU : bU.toNat = base) (hbn : base + n < 2 ^ 63)
    (nU : USize) (hn : nU.toNat = n) (s0 : Nat → Cell) (k : USize) (a : ByteArray) (hs : a.size = ng * 40) (hs' : a.size < USize.size)
    (hk : k.toNat ≤ n)
    (H : ∀ g < ng, cellAt a g = (feed (fun i => (ids.get i).toNat) (fun i => if ok i then some (x i) else none) base
      ((List.finRange n).take k.toNat) g).foldl op.step (s0 g)) :
    { r : ByteArray // r.size = ng * 40 ∧ ∀ g < ng, cellAt r g =
      (feed (fun i => (ids.get i).toNat) (fun i => if ok i then some (x i) else none) base (List.finRange n) g).foldl op.step (s0 g) } :=
  if h : k < nU then
    have hkn : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    have e1 := usize_toNat_succ k nU h
    let g := ids.get ⟨k.toNat, hkn⟩
    let i := g.toUSize * 5
    have hg := hid ⟨k.toNat, hkn⟩
    have hi : i.toNat = g.toNat * 5 := by
      have h5 : (5 : USize).toNat = 5 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
      have := UInt32.toNat_toUSize g
      rw [usize_toNat_mul_lt _ _ (by rw [this, h5]; show (ids.get _).toNat * 5 < _; omega), this, h5]
    let b := (bU + k.toUInt64) / 65536 + 1
    have hb : b.toNat = (base + k.toNat) / blockSize + 1 := by
      have h1 : (bU + k.toUInt64).toNat = base + k.toNat := by
        rw [UInt64.toNat_add, USize.toNat_toUInt64, hbU]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : ((bU + k.toUInt64) / 65536).toNat = (base + k.toNat) / 65536 := by rw [UInt64.toNat_div, h1]; rfl
      rw [UInt64.toNat_add, h2]
      exact Nat.mod_eq_of_lt (by show _ + 1 < 2 ^ 64; omega)
    carryGo op ok x ids hid base bU hbU hbn nU hn s0 (k + 1) (stepAt op a i b (ok ⟨k.toNat, hkn⟩) (fun _ => x ⟨k.toNat, hkn⟩))
      (by rw [size_stepAt]; exact hs) (by rw [size_stepAt]; exact hs') (by omega) (by
        intro g' hg'
        rw [e1, show (List.finRange n).take (k.toNat + 1) = _ from take_succ_finRange ⟨k.toNat, hkn⟩]
        unfold feed
        rw [List.filter_append, List.map_append, List.foldl_append]
        by_cases e : g.toNat = g'
        · subst e
          rw [cell_stepAt_self op hi hg hs hs' b _ _ _ hb, H _ hg']
          have : ((ids.get ⟨k.toNat, hkn⟩).toNat == g.toNat) = true := nat_beq_self _
          rw [List.filter_cons, ite_eq_left this]; rfl
        · rw [cell_stepAt_ne op hi hg hs hs' e, H _ hg']
          have : ((ids.get ⟨k.toNat, hkn⟩).toNat == g') = false := by simpa using e
          rw [List.filter_cons, this]; rfl)
  else ⟨a, hs, fun g hg => by
    have e : k.toNat = n := by
      have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
      omega
    rw [H g hg, e, List.take_of_length_le (by simp)]⟩
termination_by n - k.toNat
decreasing_by rw [usize_toNat_succ k nU h]; omega

/-- Estados para mais grupos: os novos começam do zero. -/
def grow (a : ByteArray) (ng : Nat) : ByteArray := a ++ ByteArray.replicate (ng * 40 - a.size) 0

theorem cell_grow {a : ByteArray} {n0 ng : Nat} (hs : a.size = n0 * 40) (hle : n0 ≤ ng) (h : ng * 40 < USize.size) :
    (grow a ng).size = ng * 40 ∧ ∀ g < ng, cellAt (grow a ng) g = if g < n0 then cellAt a g else cell0 := by
  have hsz : (grow a ng).size = ng * 40 := by unfold grow; rw [ByteArray.size_append, Buf.size_replicate, hs]; omega
  refine ⟨hsz, fun g hg => ?_⟩
  have hlt : (a ++ ByteArray.replicate (ng * 40 - a.size) 0).size < USize.size := by unfold grow at hsz; rw [hsz]; exact h
  split
  · rename_i hg0
    have L : ∀ i, i < n0 * 5 → W64.read (grow a ng) i = W64.read a i := fun i hi =>
      Cat.WordAppend.left (α := UInt64) a _ i (by show i * 8 + 8 ≤ _; omega) hlt
    unfold cellAt
    rw [L _ (by omega), L _ (by omega), L _ (by omega), L _ (by omega), L _ (by omega)]
  · rename_i hg0
    have R : ∀ i, n0 * 5 ≤ i → i < ng * 5 → W64.read (grow a ng) i = 0 := fun i h1 h2 => by
      have := Cat.WordAppend.right (α := UInt64) a (ByteArray.replicate (ng * 40 - a.size) 0) (n0 * 5) (i - n0 * 5)
        (by show _ = _ * 8; omega) (by show _ * 8 + 8 ≤ _; rw [Buf.size_replicate]; omega) hlt
      rw [show n0 * 5 + (i - n0 * 5) = i by omega] at this
      refine this.trans ?_
      have hz := Raw.rd64_zeros ((ng - n0) * 5) (USize.ofNat (i - n0 * 5)) (by omega)
      rw [Raw.rd64_eq _ _ (by rw [Raw.size_zeros64]; omega), toNat_ofNat_lt (by omega)] at hz
      rw [show ng * 40 - a.size = (ng - n0) * 5 * 8 by omega]; exact hz
    unfold cellAt
    rw [R _ (by omega) (by omega)]
    rw [R _ (by omega) (by omega), R _ (by omega) (by omega), R _ (by omega) (by omega), R _ (by omega) (by omega)]
    simp [ofWords, cell0]

/-! ## Colunas -/

section
variable {n : Nat} {t : DType}

/-- `carryGo` sobre os valores `w`: o estado de cada grupo, continuado de `a`. -/
def Carried (op : Op) (ng : Nat) (ids : Buf UInt32 n) (base : Nat) (a : ByteArray) (w : Fin n → Option UInt64) : Type :=
  { r : ByteArray // r.size = ng * 40 ∧
    ∀ g < ng, cellAt r g = (feed (fun i => (ids.get i).toNat) w base (List.finRange n) g).foldl op.step (cellAt a g) }

/-- Valores que a operação não distingue. -/
def Carried.congr {op : Op} {ng : Nat} {ids : Buf UInt32 n} {base : Nat} {a : ByteArray} {w w' : Fin n → Option UInt64}
    (h : ∀ i p j, op.addO p (w i, j) = op.addO p (w' i, j)) (r : Carried op ng ids base a w) : Carried op ng ids base a w' :=
  ⟨r.1, r.2.1, fun g hg => by
    rw [r.2.2 g hg]; unfold feed
    rw [List.foldl_map, List.foldl_map]
    congr 1; funext s i; simp only [Op.step, h]⟩

/-- O que as linhas do pedaço precisam: grupos que existem e posições que cabem em 64 bits. -/
structure Fits (n ng : Nat) (ids : Buf UInt32 n) (base : Nat) (a : ByteArray) : Prop where
  ids : ∀ i, (ids.get i).toNat < ng
  pos : base + n < 2 ^ 63
  rows : n * 8 < USize.size
  size : a.size = ng * 40
  small : a.size < USize.size

@[inline] def carry (op : Op) {ng : Nat} {ids : Buf UInt32 n} {base : Nat} {a : ByteArray} (F : Fits n ng ids base a) (ok : Fin n → Bool)
    (x : Fin n → UInt64) : Carried op ng ids base a (fun i => if ok i then some (x i) else none) :=
  have hr := F.rows; have hp := F.pos
  carryGo op ok x ids F.ids base (UInt64.ofNat base) (UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)) F.pos (USize.ofNat n)
    (toNat_ofNat_lt (by omega)) (cellAt a) 0 a F.size F.small (by simp) (fun g _ => by simp [feed])

/-- Um laço para coluna sem nulos e outro para coluna com nulos. -/
@[inline] def carryWith (v : Column t n) (op : Op) {ng : Nat} {ids : Buf UInt32 n} {base : Nat} {a : ByteArray} (F : Fits n ng ids base a)
    (x : Fin n → UInt64) : Carried op ng ids base a (fun i => if v.validAt i then some (x i) else none) :=
  match h : v.valid with
  | none => (carry op F (fun _ => true) x).congr fun i p j => by simp [Column.validAt, h]
  | some b => (carry op F (fun i => b.get i) x).congr fun i p j => by simp [Column.validAt, h]

/-- `min` e `max` de tipo exato: um laço por representação (`Prim.split`), sem falar de nenhuma em particular. -/
def carryExt (v : Column t n) (ht : t.prim.exact = true) (mx : Bool) {ng : Nat} {ids : Buf UInt32 n} {base : Nat} {a : ByteArray}
    (F : Fits n ng ids base a) :
    Carried (.extU mx) ng ids base a (fun i => if v.validAt i then some (t.prim.ordCode (t.layout.load v.data i)) else none) :=
  t.prim.split (C := fun p => p.exact = true → (d : p.layout.Store n) →
      Carried (.extU mx) ng ids base a (fun i => if v.validAt i then some (p.ordCode (p.layout.load d i)) else none))
    (fun p _ d => match mx with
      | true => carryWith v .maxU F (fun i => p.ordCode (p.layout.load d i))
      | false => carryWith v .minU F (fun i => p.ordCode (p.layout.load d i))) ht v.data

/-- `sum` dos outros inteiros, alargados para 64 bits: também um laço por representação. -/
def carryN (v : Column t n) {ng : Nat} {ids : Buf UInt32 n} {base : Nat} {a : ByteArray} (F : Fits n ng ids base a) :
    Carried .sumI ng ids base a (fun i => if v.validAt i then some (t.prim.wide (t.layout.load v.data i)) else none) :=
  t.prim.split (C := fun p => (d : p.layout.Store n) → Carried .sumI ng ids base a (fun i => if v.validAt i then some (p.wide (p.layout.load d i)) else none))
    (fun p d => carryWith v .sumI F (fun i => p.wide (p.layout.load d i))) v.data

/-- **Uma coluna de valores continua o estado de cada grupo.** -/
def carryCol : {t : DType} → (kd : KernIn t) → (v : Column t n) → {ng : Nat} → {ids : Buf UInt32 n} → {base : Nat} → {a : ByteArray} →
    Fits n ng ids base a → Carried kd.op ng ids base a (fun i => (v.get i).map kd.enc)
  | _, .sumF, v, _, _, _, _, F => (carryWith v .sumF F (fun i => Buf.get v.data i)).congr fun i p j => by
      rw [Column.get_eq_validAt]
      cases v.validAt i with
      | false => rfl
      | true =>
        show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data i)))
        simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  | _, .sum64, v, _, _, _, _, F => (carryWith v .sumI F (fun i => (DType.load .int64 v.data i).toUInt64)).congr fun i p j => by
      rw [Column.get_eq_validAt]; cases v.validAt i <;> rfl
  | _, .sum32, v, _, _, _, _, F => (carryWith v .sumI F (fun i => (DType.load .int32 v.data i).toInt64.toUInt64)).congr fun i p j => by
      rw [Column.get_eq_validAt]; cases v.validAt i <;> rfl
  | t, .sumN ht, v, _, _, _, _, F => (carryN v F).congr fun i p j => by
      rw [Column.get_eq_validAt]
      cases v.validAt i with
      | false => rfl
      | true =>
        show Op.add _ _ _ = Op.add _ _ (t.prim.wide (t.toRaw (t.load v.data i)))
        rw [t.load_eq, t.toRaw_ofRaw (Prim.exact_of_sums64 ht)]
  | t, .ext mx ht, v, _, _, _, _, F => (carryExt v ht mx F).congr fun i p j => by
      rw [Column.get_eq_validAt]
      cases v.validAt i with
      | false => rfl
      | true =>
        show Op.add _ _ _ = Op.add _ _ (t.prim.ordCode (t.toRaw (t.load v.data i)))
        rw [t.load_eq, t.toRaw_ofRaw ht]
  | _, .extF true, v, _, _, _, _, F => (carryWith v .maxF F (fun i => Buf.get v.data i)).congr fun i p j => by
      rw [Column.get_eq_validAt]
      cases v.validAt i with
      | false => rfl
      | true => exact GAgg.extF_add_bits true p _
  | _, .extF false, v, _, _, _, _, F => (carryWith v .minF F (fun i => Buf.get v.data i)).congr fun i p j => by
      rw [Column.get_eq_validAt]
      cases v.validAt i with
      | false => rfl
      | true => exact GAgg.extF_add_bits false p _
  | _, .valid, v, _, _, _, _, F | _, .none, v, _, _, _, _, F => (carryWith v .count F (fun _ => 0)).congr fun i p j => by
      rw [Column.get_eq_validAt]; cases v.validAt i <;> rfl

end

end Tabulean.AggCarry
