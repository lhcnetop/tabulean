import Tabulean.Api.WindowKern
import Tabulean.Api.SortFast
import Tabulean.Compute.BufPar

/-! # Janelas por pedaços do frame

`WinKern.split K` calcula uma janela pelo kernel `K`, mas em pedaços: junta as linhas de cada partição (ou
de várias partições pequenas) numa coluna própria, aplica `K` a cada uma e devolve os valores às linhas de
origem. Cada pedaço cabe no cache e roda numa tarefa. Serve aos kernels que leem e escrevem fora da ordem
das linhas, como o de `rank`.

A distribuição das linhas (`Split.plan`) não é provada. O que se confere:

* cada pedaço tem linhas em ordem crescente, todas de partições que são dele (`Split.piece`);
* toda linha `i` está na posição `dst i` dos pedaços colados.

Daí, as linhas do pedaço que têm a partição de `i` são exatamente as do frame (`Split.glue`), e o valor
que `K` dá no pedaço é o do frame, desde que a função da janela só use a ordem das posições, e não os
números (`PosFree`). -/

namespace Tabulean

/-- A função só depende da ordem das posições que acompanham os valores. -/
def PosFree {α β : Type} (f : List (Option α × Nat) → List β) : Prop :=
  ∀ {m : Nat} (L : List (Fin m)) (v : Fin m → Option α) (φ : Fin m → Nat), (∀ x y, x.val < y.val → φ x < φ y) →
    f (L.map fun r => (v r, φ r)) = f (L.map fun r => (v r, r.val))

namespace Split
variable {n m : Nat}

/-! ## As linhas de um pedaço -/

theorem pairwise_finRange (n : Nat) : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj h; simpa using h

/-- Duas listas em ordem estrita com os mesmos elementos são iguais. -/
theorem eq_of_sorted {a b : List (Fin n)} (ha : a.Pairwise (fun x y => x.val < y.val)) (hb : b.Pairwise (fun x y => x.val < y.val))
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have nd : ∀ {l : List (Fin n)}, l.Pairwise (fun x y => x.val < y.val) → l.Nodup := fun hl =>
    List.nodup_iff_pairwise_ne.mpr (hl.imp fun h e => by rw [e] at h; omega)
  refine List.Perm.eq_of_pairwise (le := fun x y => x.val < y.val) (fun x y _ _ h1 h2 => by omega) ha hb ?_
  exact (List.perm_ext_iff_of_nodup (nd ha) (nd hb)).mpr h

variable {s : Fin m → Fin n} {p : Parts n} {pl : Parts m}

/-- **As linhas da partição no pedaço são as do frame.** `s` diz de que linha veio cada uma. -/
theorem rows_eq (hs : ∀ x y, x.val < y.val → (s x).val < (s y).val) (hg : ∀ x y, pl.g x = pl.g y ↔ p.g (s x) = p.g (s y)) (l : Fin m)
    (cov : ∀ j, p.g j = p.g (s l) → ∃ x, s x = j) : (pl.rows l).map s = p.rows (s l) := by
  unfold Parts.rows
  refine eq_of_sorted ?_ ((pairwise_finRange n).filter _) fun j => ?_
  · rw [List.pairwise_map]; exact ((pairwise_finRange m).filter _).imp fun h => hs _ _ h
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hg x l).mp hx
    · intro h
      obtain ⟨x, rfl⟩ := cov j h
      exact ⟨x, (hg x l).mpr h, rfl⟩

theorem before_eq (hs : ∀ x y, x.val < y.val → (s x).val < (s y).val) (hg : ∀ x y, pl.g x = pl.g y ↔ p.g (s x) = p.g (s y)) (l : Fin m)
    (cov : ∀ j, p.g j = p.g (s l) → ∃ x, s x = j) : (pl.before l).length = (p.before (s l)).length := by
  have h1 : (p.rows (s l))[(pl.before l).length]? = some (s l) := by
    rw [← rows_eq hs hg l cov, List.getElem?_map, pl.getElem?_rows]; rfl
  have h2 := p.getElem?_rows (s l)
  have hp : (p.rows (s l)).Pairwise (fun x y => x.val < y.val) := (pairwise_finRange n).filter _
  obtain ⟨a1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨a2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  rcases Nat.lt_trichotomy (pl.before l).length (p.before (s l)).length with h | h | h
  · have := List.pairwise_iff_getElem.mp hp _ _ a1 a2 h; rw [e1, e2] at this; omega
  · exact h
  · have := List.pairwise_iff_getElem.mp hp _ _ a2 a1 h; rw [e1, e2] at this; omega

/-- O valor da janela no pedaço é o do frame. -/
theorem glue {α β : Type} {f : List (Option α × Nat) → List (Option β)} (hf : PosFree f) (v : Fin n → Option α)
    (hs : ∀ x y, x.val < y.val → (s x).val < (s y).val) (hg : ∀ x y, pl.g x = pl.g y ↔ p.g (s x) = p.g (s y)) (l : Fin m)
    (cov : ∀ j, p.g j = p.g (s l) → ∃ x, s x = j) :
    ((f ((pl.rows l).map fun r => (v (s r), r.val)))[(pl.before l).length]?).join =
      ((f ((p.rows (s l)).map fun r => (v r, r.val)))[(p.before (s l)).length]?).join := by
  rw [← before_eq hs hg l cov, ← rows_eq hs hg l cov, List.map_map]
  exact congrArg (fun x : List (Option β) => (x[(pl.before l).length]?).join) (hf (pl.rows l) (fun r => v (s r)) (fun r => (s r).val) hs).symm

/-! ## Um pedaço, conferido -/

/-- As linhas de um pedaço e os valores da janela nelas. -/
structure Piece (u : DType) where
  m : Nat
  src : Buf UInt32 m
  col : Column u m

/-- O pedaço `b`: linhas em ordem crescente, todas de partições dele, e os valores que `f` dá nas linhas do pedaço. -/
def Ok {t u : DType} (f : List (Option t.Val × Nat) → List (Option u.Val)) (c : Column t n) (p : Parts n) (bk : Fin n → UInt32) (b : UInt32)
    (q : Piece u) : Prop :=
  ∃ s : Fin q.m → Fin n, (∀ l, (s l).val = (q.src.get l).toNat) ∧ (∀ x y, x.val < y.val → (s x).val < (s y).val) ∧ (∀ l, bk (s l) = b) ∧
    ∃ pl : Parts q.m, (∀ x y, pl.g x = pl.g y ↔ p.g (s x) = p.g (s y)) ∧
      ∀ l, q.col.get l = ((f ((pl.rows l).map fun r => (c.get (s r), r.val)))[(pl.before l).length]?).join

/-- O pedaço da partição `i`, pela tabela `tab`. -/
@[inline] def bkOf (tab : ByteArray) (p : Parts n) (i : Fin n) : UInt32 := Raw.rd32 tab (p.gid.get i).toUSize

/-- Vizinhos em ordem dão todos em ordem. -/
theorem mono_of_next {a : Fin m → Nat} (h : ∀ q (hq : q + 1 < m), a ⟨q, by omega⟩ < a ⟨q + 1, hq⟩) (x y : Fin m) (hxy : x.val < y.val) : a x < a y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  simp only at hxy
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases e : x = y
    · subst e; exact h x hy
    · exact Nat.lt_trans (ih (by omega) (by omega)) (h y hy)

/-- A conferência das linhas de um pedaço: dentro do frame, crescentes, e `g` vale nelas. -/
@[specialize] def rowsOk (src : Buf UInt32 m) (g : Fin n → Bool) : Bool :=
  allFrom (fun l : Fin m =>
    let r := src.get l
    if h : r.toNat < n then g ⟨r.toNat, h⟩ && (if h' : l.val + 1 < m then r < src.get ⟨l.val + 1, h'⟩ else true) else false) m 0

theorem rowsOk_spec {src : Buf UInt32 m} {g : Fin n → Bool} (h : rowsOk src g = true) :
    ∃ hlt : ∀ l, (src.get l).toNat < n, (∀ l, g ⟨_, hlt l⟩ = true) ∧ ∀ x y, x.val < y.val → (src.get x).toNat < (src.get y).toNat := by
  have H := fun l : Fin m => allFrom_spec _ m 0 h l (Nat.zero_le _) l.isLt
  have hlt : ∀ l, (src.get l).toNat < n := fun l => by
    have := H l; simp only at this; split at this
    · assumption
    · cases this
  refine ⟨hlt, fun l => ?_, mono_of_next (a := fun l => (src.get l).toNat) fun q hq => ?_⟩
  · have := H l
    simp only [hlt l, dite_true, Bool.and_eq_true] at this
    exact this.1
  · have := H ⟨q, by omega⟩
    simp only [hlt, dite_true, hq, Bool.and_eq_true, decide_eq_true_eq] at this
    exact UInt32.lt_iff_toNat_lt.mp this.2

/-- `gather`, com um ramo por tipo. -/
def take {t : DType} (c : Column t n) (ix : Fin m → Fin n) (h : m * 8 < USize.size) : Column t m :=
  match t, c with
  | .bool, c => c.gather ix h
  | .int32, c => c.gather ix h
  | .int64, c => c.gather ix h
  | .float64, c => c.gather ix h
  | .float32, c => c.gather ix h
  | .timestamp, c => c.gather ix h
  | .date, c => c.gather ix h
  | .utf8, c => c.gather ix h

theorem get_take {t : DType} (c : Column t n) (ix : Fin m → Fin n) (h : m * 8 < USize.size) (l : Fin m) : (take c ix h).get l = c.get (ix l) := by
  cases t <;> exact Column.get_gather _ _ _ _

/-- Aplica `K` às linhas `src`. Com `one`, espera que sejam todas da mesma partição. `none` se algo não confere. -/
def piece {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)} (K : WinKern f) (c : Column t n) (p : Parts n) (tab : ByteArray)
    (b : UInt32) (one : Bool) (src : ByteArray) : Option { q : Piece u // Ok f c p (bkOf tab p) b q } :=
  let m := src.size / 4
  if h : src.size = m * 4 ∧ m * 8 < USize.size then
    let src : Buf UInt32 m := ⟨src, h.1, by rw [h.1]; omega⟩
    if hm : 0 < m then
      if one then
        let g0 := if h0 : (src.get ⟨0, hm⟩).toNat < n then p.gid.get ⟨_, h0⟩ else 0
        if hb : Raw.rd32 tab g0.toUSize = b then
          if ho : rowsOk src (fun r => p.gid.get r == g0) = true then
            have H := rowsOk_spec ho
            let s : Fin m → Fin n := fun l => ⟨(src.get l).toNat, H.1 l⟩
            let pl := Parts.one m h.2
            match e : K.run (fun _ => take c s h.2) pl h.2 1 with
            | none => none
            | some col => some ⟨⟨m, src, col⟩, s, fun _ => rfl, H.2.2, fun l => by
                have := beq_iff_eq.mp (H.2.1 l)
                show Raw.rd32 tab (p.gid.get (s l)).toUSize = b
                rw [this]; exact hb, pl, fun x y => by
                have hx := beq_iff_eq.mp (H.2.1 x)
                have hy := beq_iff_eq.mp (H.2.1 y)
                have h0 : ∀ i, pl.g i = 0 := fun i => by have := pl.lt i; show (pl.gid.get i).toNat = 0; have e : pl.ng = 1 := rfl; omega
                rw [h0, h0]
                exact ⟨fun _ => congrArg UInt32.toNat (hx.trans hy.symm), fun _ => rfl⟩, fun l => by
                rw [K.ok _ _ _ _ _ e l]; simp only [get_take]⟩
          else none
        else none
      else if ho : rowsOk src (fun r => bkOf tab p r == b) = true then
        have H := rowsOk_spec ho
        let s : Fin m → Fin n := fun l => ⟨(src.get l).toNat, H.1 l⟩
        let gid : Buf UInt32 m := Buf.ofFn m (fun l => p.gid.get (s l)) (by show m * 4 < _; omega)
        have hgid : ∀ l, gid.get l = p.gid.get (s l) := fun l => Buf.get_ofFn ..
        let pl : Parts m := { ng := p.ng, small := p.small, gid, lt := fun l => by rw [hgid]; exact p.lt _ }
        match e : K.run (fun _ => take c s h.2) pl h.2 1 with
        | none => none
        | some col => some ⟨⟨m, src, col⟩, s, fun _ => rfl, H.2.2, fun l => beq_iff_eq.mp (H.2.1 l), pl, fun x y => by
            show (gid.get x).toNat = (gid.get y).toNat ↔ _
            rw [hgid, hgid]; rfl, fun l => by
            rw [K.ok _ _ _ _ _ e l]; simp only [get_take]⟩
      else none
    else none
  else none

/-! ## Os pedaços colados -/

/-- Um par (linha, valor) dos pedaços colados vem de algum deles. -/
theorem mem_cat {u : DType} {T : Nat} {ps : List (Piece u)} {src : Buf UInt32 T} {col : Column u T}
    (h1 : Cat.bufL src = ps.flatMap fun q => Cat.bufL q.src) (h2 : col.toL = ps.flatMap fun q => q.col.toL) (j : Fin T) :
    ∃ q ∈ ps, ∃ l : Fin q.m, q.src.get l = src.get j ∧ q.col.get l = col.get j := by
  have hz : List.zip (Cat.bufL src) col.toL = ps.flatMap fun q => List.zip (Cat.bufL q.src) q.col.toL := by
    rw [h1, h2]; exact Cat.zipWith_flatMap _ _ _ _ (fun q => by simp [Cat.bufL])
  have hm : (src.get j, col.get j) ∈ List.zip (Cat.bufL src) col.toL := by
    rw [List.mem_iff_getElem]
    exact ⟨j.val, by simp [Cat.bufL], by simp [Cat.bufL, Column.toL]⟩
  rw [hz, List.mem_flatMap] at hm
  obtain ⟨q, hq, hm⟩ := hm
  obtain ⟨l, hl, e⟩ := List.mem_iff_getElem.mp hm
  have hl' : l < q.m := by simp [Cat.bufL] at hl; exact hl
  simp only [List.getElem_zip, Cat.bufL, Column.toL, List.getElem_ofFn, Prod.mk.injEq] at e
  exact ⟨q, hq, ⟨l, hl'⟩, e.1, e.2⟩

/-- `gather` pela posição `dst i`, com os valores em `T` tarefas. -/
def back {u : DType} (c : Column u n) (dst : ByteArray) (h : n * 8 < USize.size) (T : Nat) : Column u n :=
  match u, c with
  | .int64, ⟨d, v⟩ => ⟨Buf.ofFnT n (fun i => Buf.get d (permAt dst i)) (by show n * 8 < _; omega) T, v.map (·.gather (permAt dst) h)⟩
  | .float64, ⟨d, v⟩ => ⟨Buf.ofFnT n (fun i => Buf.get d (permAt dst i)) (by show n * 8 < _; omega) T, v.map (·.gather (permAt dst) h)⟩
  | _, c => take c (permAt dst) h

theorem get_back {u : DType} (c : Column u n) (dst : ByteArray) (h : n * 8 < USize.size) (T : Nat) (i : Fin n) :
    (back c dst h T).get i = c.get (permAt dst i) := by
  have key : ∀ (c : Column u n), take c (permAt dst) h = c.gather (permAt dst) h := fun c => by cases u <;> rfl
  cases u with
  | int64 =>
    obtain ⟨d, v⟩ := c
    cases v <;> simp [back, Column.get, DType.load]
  | float64 =>
    obtain ⟨d, v⟩ := c
    cases v <;> simp [back, Column.get, DType.load]
  | _ => exact get_take _ _ _ _

/-! ## A distribuição das linhas (nada aqui é provado) -/

section Plan
open Raw

/-- Linhas de cada partição em `[i, hi)`. -/
def countGo (gid : ByteArray) (i hi : USize) (cnt : ByteArray) : ByteArray :=
  Radix.foldU (fun cnt i => let g := (rd32 gid i).toUSize; wr64 cnt g (rd64 cnt g + 1)) i hi cnt

/-- Divide as partições em pedaços de pelo menos `alvo` linhas: o pedaço de cada uma, o começo de cada pedaço e, por pedaço, se
ele tem uma partição só. Uma partição com `alvo` linhas ou mais fica sozinha. -/
def cutParts (cnt : ByteArray) (ng : Nat) (alvo : UInt64) : ByteArray × Array UInt64 × Array Bool :=
  let rec go : Nat → USize → UInt64 → UInt64 → Nat → ByteArray → Array UInt64 → Array Bool → ByteArray × Array UInt64 × Array Bool
    | 0, _, pos, cur, k, tab, st, one => if k = 0 then (tab, st, one) else (tab, st.push (pos - cur), one.push (k == 1))
    | f + 1, g, pos, cur, k, tab, st, one =>
      let c := rd64 cnt g
      -- fecha o pedaço aberto se ele já basta, ou se esta partição fica sozinha
      if k ≠ 0 && (cur ≥ alvo || c ≥ alvo) then
        go f (g + 1) (pos + c) c 1 (wr32 tab g (UInt32.ofNat (st.size + 1))) (st.push (pos - cur)) (one.push (k == 1))
      else go f (g + 1) (pos + c) (cur + c) (k + 1) (wr32 tab g (UInt32.ofNat st.size)) st one
  go ng 0 0 0 0 (zeros32 ng) #[] #[]

/-- Linhas `[lo + j, lo + m)` separadas por pedaço: em `src`, a partir de `cur`; em `dst`, a posição de cada uma nos pedaços
colados, que é a de `src` mais `dl`. -/
def spreadGo (gid tab dl : ByteArray) (lo m j : USize) (cur src dst : ByteArray) : ByteArray × ByteArray :=
  if j < m then
    let i := lo + j
    let b := (rd32 tab (rd32 gid i).toUSize).toUSize
    let q := rd64 cur b
    spreadGo gid tab dl lo m (j + 1) (wr64 cur b (q + 1)) (wr32 src q.toUSize i.toUInt32) (wr32 dst j (q + rd64 dl b).toUInt32)
  else (src, dst)
termination_by m.toNat - j.toNat
decreasing_by
  have h : j < m := by assumption
  rw [usize_toNat_succ j m h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- O plano: tabela partição → pedaço; para cada pedaço, se tem uma partição só e as suas linhas (um trecho por tarefa); e a
posição de cada linha nos pedaços colados. `none` se não compensa. -/
structure Plan where
  tab : ByteArray
  one : Array Bool
  src : Nat → ByteArray
  dst : ByteArray

def plan (p : Parts n) (T : Nat) : Option Plan :=
  let gid := p.gid.bytes
  let cut (t : Nat) : USize := USize.ofNat (n * t / T)
  let run {β : Type} (f : Nat → β) : List β :=
    if T ≤ 1 then [f 0] else ((List.range T).map fun t => Task.spawn fun _ => f t).map (·.get)
  let cs := run fun t => countGo gid (cut t) (cut (t + 1)) (zeros64 p.ng)
  let ngU := USize.ofNat p.ng
  let cnt := match cs with
    | [c] => c
    | cs => cs.foldl (fun a c => Radix.foldU (fun a g => wr64 a g (rd64 a g + rd64 c g)) 0 ngU a) (zeros64 p.ng)
  let big := Radix.foldU (fun (a : UInt64) g => let c := rd64 cnt g; if c > a then c else a) 0 ngU 0
  -- uma partição com quase tudo: as tarefas rendem mais dentro do kernel
  if big.toNat * (if T ≤ 1 then 1 else 4) ≥ n then none
  else
    let (tab, starts, one) := cutParts cnt p.ng 16384
    let nb := starts.size
    let nbU := USize.ofNat nb
    -- por tarefa: onde começa cada pedaço em `src`, e a diferença até a posição nos pedaços colados
    let seen0 := starts.foldl (fun (a : ByteArray × USize) s => (wr64 a.1 a.2 s, a.2 + 1)) (zeros64 nb, 0) |>.1
    let (curs, _) := cs.foldl (fun (a : Array (ByteArray × ByteArray × ByteArray) × ByteArray) c =>
      let k := Radix.foldU (fun k g => let b := (rd32 tab g).toUSize; wr64 k b (rd64 k b + rd64 c g)) 0 ngU (zeros64 nb)
      let (cur, dl, seen, _) := Radix.foldU (fun (s : ByteArray × ByteArray × ByteArray × UInt64) b =>
        (wr64 s.1 b s.2.2.2, wr64 s.2.1 b (rd64 s.2.2.1 b - s.2.2.2), wr64 s.2.2.1 b (rd64 s.2.2.1 b + rd64 k b), s.2.2.2 + rd64 k b))
        0 nbU (zeros64 nb, zeros64 nb, a.2, 0)
      (a.1.push (cur, dl, k), seen)) (#[], seen0)
    let parts := (run fun t =>
      let (cur, dl, _) := curs.getD t (.empty, .empty, .empty)
      let m := cut (t + 1) - cut t
      spreadGo gid tab dl (cut t) m 0 cur (zeros32 m.toNat) (zeros32 m.toNat)).toArray
    let dst := if h : parts.size = 1 then parts[0].2 else
      parts.foldl (fun (a : ByteArray) x => a ++ x.2) (ByteArray.emptyWithCapacity (n * 4))
    some { tab, one, dst,
           src := fun b =>
             let bU := USize.ofNat b
             let len := (curs.foldl (fun a x => a + rd64 x.2.2 bU) 0).toNat
             (List.range curs.size).foldl (fun (a : ByteArray) t =>
               let (cur, _, k) := curs.getD t (.empty, .empty, .empty)
               (parts.getD t (.empty, .empty)).1.copySlice ((rd64 cur bU).toNat * 4) a a.size ((rd64 k bU).toNat * 4) false)
               (ByteArray.emptyWithCapacity (len * 4)) }

end Plan

/-! ## O kernel -/

/-- Todos os elementos, ou `none` se faltar algum. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => match allSome xs with | none => none | some ys => some (x :: ys)

theorem allSome_eq {α : Type} {l : List (Option α)} {ys : List α} (h : allSome l = some ys) : l = ys.map some := by
  induction l generalizing ys with
  | nil => cases h; rfl
  | cons o l ih =>
    cases o with
    | none => cases h
    | some x =>
      rw [allSome] at h
      split at h
      · cases h
      · rename_i zs hz
        cases h
        rw [ih hz]; rfl

/-- A janela em pedaços. `none` se não compensa ou se alguma conferência falhar. -/
def run {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)} (K : WinKern f) (c : Column t n) (p : Parts n)
    (h : n * 8 < USize.size) (T : Nat) : Option (Column u n) :=
  match plan p T with
  | none => none
  | some pn =>
    let nb := pn.one.size
    if nb ≥ 2 ^ 32 then none else
    let r : Fin nb → Option (Piece u) := fun b => (piece K c p pn.tab (UInt32.ofNat b.val) pn.one[b] (pn.src b.val)).map (·.1)
    match allSome (if T ≤ 1 then List.ofFn r else (lanes nb T r).map Task.get) with
    | none => none
    | some ps =>
      match Cat.cat? (ps.map fun q => (⟨q.m, q.src⟩ : (m : Nat) × Buf UInt32 m)) n, Column.cat? (ps.map fun q => (⟨q.m, q.col⟩ : (m : Nat) × Column u m)) n with
      | some src, some col =>
        if allRows (fun i => (src.get (permAt pn.dst i)).toNat == i.val) T then some (back col pn.dst h T) else none
      | _, _ => none

theorem run_ok {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)} (K : WinKern f) (hf : PosFree f) (c : Column t n) (p : Parts n)
    (h : n * 8 < USize.size) (T : Nat) (out : Column u n) (e : run K c p h T = some out) (i : Fin n) :
    out.get i = ((f ((p.rows i).map fun r => (c.get r, r.val)))[(p.before i).length]?).join := by
  unfold run at e
  split at e
  · cases e
  rename_i pn _
  simp only at e
  split at e
  · cases e
  rename_i hnb
  split at e
  · cases e
  rename_i ps hps
  split at e
  case h_2 => cases e
  rename_i src col hsrc hcol
  split at e
  case isFalse => cases e
  rename_i hall
  cases e
  -- cada pedaço tem o seu número
  have hok : ∀ q ∈ ps, ∃ b : Fin pn.one.size, (piece K c p pn.tab (UInt32.ofNat b.val) pn.one[b] (pn.src b.val)).map (·.1) = some q ∧
      Ok f c p (bkOf pn.tab p) (UInt32.ofNat b.val) q := by
    intro q hq
    have : some q ∈ List.ofFn fun b : Fin pn.one.size => (piece K c p pn.tab (UInt32.ofNat b.val) pn.one[b] (pn.src b.val)).map (·.1) := by
      have hm : some q ∈ ps.map some := List.mem_map.mpr ⟨q, hq, rfl⟩
      rw [← allSome_eq hps] at hm
      split at hm
      · exact hm
      · rwa [lanes_get] at hm
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp this
    obtain ⟨r, _, hr⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨b, hb, hr ▸ r.2⟩
  have h1 := (Cat.bufL_cat? hsrc).trans (List.flatMap_map ..)
  have h2 := (Column.toL_cat? h hcol).trans (List.flatMap_map ..)
  -- toda linha está em algum pedaço, com o valor da sua posição
  have key : ∀ j : Fin n, ∃ q ∈ ps, ∃ l : Fin q.m, (q.src.get l).toNat = j.val ∧ q.col.get l = col.get (permAt pn.dst j) := by
    intro j
    obtain ⟨q, hq, l, e1, e2⟩ := mem_cat h1 h2 (permAt pn.dst j)
    exact ⟨q, hq, l, by rw [e1]; exact beq_iff_eq.mp (allRows_spec _ _ hall j), e2⟩
  obtain ⟨q, hq, l, hl, hv⟩ := key i
  obtain ⟨b, hb, s, hs, hmono, hbk, pl, hg, hval⟩ := hok q hq
  have hsl : s l = i := Fin.ext ((hs l).trans hl)
  rw [get_back, ← hv, hval l, ← hsl]
  refine glue hf c.get hmono hg l fun j hj => ?_
  -- uma linha da mesma partição está num pedaço com o mesmo número, que é o mesmo pedaço
  obtain ⟨q', hq', l', hl', _⟩ := key j
  obtain ⟨b', hb', s', hs', _, hbk', _⟩ := hok q' hq'
  have hsl' : s' l' = j := Fin.ext ((hs' l').trans hl')
  have ebk : UInt32.ofNat b'.val = UInt32.ofNat b.val := by
    rw [← hbk' l', ← hbk l, hsl']
    unfold bkOf
    rw [show p.gid.get j = p.gid.get (s l) from UInt32.toNat_inj.mp hj]
  have eb : b' = b := by
    have e := congrArg UInt32.toNat ebk
    have := b.isLt; have := b'.isLt
    rw [UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega), UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)] at e
    exact Fin.ext e
  subst eb
  obtain rfl : q' = q := Option.some.inj (hb'.symm.trans hb)
  exact ⟨l', Fin.ext (by rw [hs, hl'])⟩

end Split

/-- O kernel `K`, em pedaços quando há partições que valham a pena separar. Texto fica com o `K` de sempre. -/
def WinKern.split {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)} (K : WinKern f) (hf : PosFree f) : WinKern f where
  run {n} c p h T :=
    if p.ng = 1 ∨ n < 65536 ∨ t = .utf8 then K.run c p h T
    else
      let c := c ()
      match Split.run K c p h (WinKern.tasks n T) with
      | some out => some out
      | none => K.run (fun _ => c) p h T
  ok c p h T out e i := by
    split at e
    · exact K.ok c p h T out e i
    · simp only at e
      split at e
      · rename_i hr; cases e; exact Split.run_ok K hf _ p h _ _ hr i
      · exact K.ok (fun _ => c ()) p h T out e i

end Tabulean
