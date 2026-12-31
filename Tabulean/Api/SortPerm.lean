import Tabulean.Api.SortFast
import Tabulean.Compute.TextFacts
import Tabulean.Proof.RadixText

/-! # A permutação do `sort`, por radix

`sortPerm` ordena pelas chaves, da última para a primeira. Cada passo (`SortCol.step`) separa os nulos, ordena o resto por uma chave de 64 bits
(`code`, ou o comprimento do texto) com um radix LSD estável, e, em textos, ordena depois pelos bytes, 8 por vez.

**Prova:** `sortPerm_spec`: o resultado é a permutação do `mergeSort` das linhas. Nada é conferido depois de ordenar. O que se confere antes,
só em textos, é que os bytes são UTF-8 válido e que cada linha é um trecho deles (`TextBuf.sortable`): sem isso a ordem dos bytes não
é a dos valores, e `sortPerm` ordena por uma cópia decodificada do texto. -/

namespace Tabulean

/-! ## A chave de cada linha -/

/-- Aplica `f` a `code`, com um ramo por tipo: cada um tem o seu laço. `none` em textos. -/
@[inline] def Prim.withCode {β : Type} {n : Nat} (p : Prim) (s : p.layout.Store n) (f : (Fin n → UInt64) → β) : Option β :=
  match p, s with
  | .bool, s => some (f fun i => Prim.ordCode .bool (Layout.load .bit s i))
  | .int32, s => some (f fun i => Prim.ordCode .int32 (Layout.load .w32 s i))
  | .int8, s => some (f fun i => Prim.ordCode .int8 (Layout.load .w8 s i))
  | .int16, s => some (f fun i => Prim.ordCode .int16 (Layout.load .w16 s i))
  | .uint8, s => some (f fun i => Prim.ordCode .uint8 (Layout.load .w8 s i))
  | .uint16, s => some (f fun i => Prim.ordCode .uint16 (Layout.load .w16 s i))
  | .uint32, s => some (f fun i => Prim.ordCode .uint32 (Layout.load .w32 s i))
  | .uint64, s => some (f fun i => Prim.ordCode .uint64 (Layout.load .w64 s i))
  | .int64, s => some (f fun i => Prim.ordCode .int64 (Layout.load .w64 s i))
  | .float64, s => some (f fun i => Prim.ordCode .float64 (Layout.load .w64 s i))
  | .float32, s => some (f fun i => Prim.ordCode .float32 (Layout.load .w32 s i))
  | .utf8, _ => none

theorem Prim.withCode_eq {β : Type} {n : Nat} (p : Prim) (hp : p ≠ .utf8) (s : p.layout.Store n) (f : (Fin n → UInt64) → β) :
    p.withCode s f = some (f fun i => p.ordCode (p.layout.load s i)) := by
  cases p <;> first | rfl | exact absurd rfl hp

/-- `f` aplicada a `code` e à validade de uma coluna. `none` em textos. -/
@[inline] def Column.withCode {β : Type} {t : DType} {n : Nat} (c : Column t n) (f : (Fin n → UInt64) → (Fin n → Bool) → β) : Option β :=
  match c.valid with
  | none => t.prim.withCode c.data fun key => f key fun _ => true
  | some v => t.prim.withCode c.data fun key => f key fun i => v.get i

theorem Column.withCode_eq {β : Type} {t : DType} {n : Nat} (ht : t ≠ .utf8) (c : Column t n) (f : (Fin n → UInt64) → (Fin n → Bool) → β) :
    c.withCode f = some (f (code t c.data) c.validAt) := by
  obtain ⟨s, v⟩ := c
  unfold withCode
  cases v <;> exact Prim.withCode_eq _ (DType.prim_utf8 ht) _ _

/-- Os bytes são UTF-8 válido, e o texto de cada linha não nula é um trecho deles que começa e termina entre caracteres? Em até `T` tarefas. -/
def TextBuf.sortable {n : Nat} (s : TextBuf n) (valid : Option (Bitmap n)) (T : Nat) : Bool :=
  s.cleanT T && match valid with
    | none => allRows (fun i => s.rowOk i) T
    | some v => allRows (fun i => !v.get i || s.rowOk i) T

theorem TextBuf.sortable_spec {n : Nat} {s : TextBuf n} {valid : Option (Bitmap n)} {T : Nat} (h : s.sortable valid T = true) :
    s.clean = true ∧ ∀ i, (match valid with | none => true | some v => v.get i) = true → s.rowOk i = true := by
  unfold sortable at h
  rw [Bool.and_eq_true] at h
  refine ⟨clean_of_cleanT h.1, fun i hi => ?_⟩
  cases valid with
  | none => exact allRows_spec _ _ h.2 i
  | some v =>
    have := allRows_spec _ _ h.2 i
    have hi : v.get i = true := hi
    simpa [hi] using this

/-! ## Um passo -/

namespace Radix
open Raw
variable {n : Nat}

/-- Separa válidos (chave, linha) e nulos (linha), percorrendo as linhas na ordem de `src`. -/
@[specialize] def buildVia (key : Fin n → UInt64) (valid : Fin n → Bool) (src : USize → UInt32) (flip : UInt64)
    (i nU : USize) (keys idx nulls : ByteArray) (nv nn : USize) : ByteArray × ByteArray × ByteArray × USize × USize :=
  if i < nU then
    let r := src i
    if h : r.toNat < n then
      let fi : Fin n := ⟨r.toNat, h⟩
      if valid fi then
        buildVia key valid src flip (i + 1) nU (wr64 keys nv (key fi ^^^ flip)) (wr32 idx nv r) nulls (nv + 1) nn
      else buildVia key valid src flip (i + 1) nU keys idx (wr32 nulls nn r) nv (nn + 1)
    else (keys, idx, nulls, nv, nn)
  else (keys, idx, nulls, nv, nn)
termination_by nU.toNat - i.toNat
decreasing_by
  all_goals
    have h : i < nU := by assumption
    rw [usize_toNat_succ i nU h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Um passo do sort por várias chaves: ordena `prev` (ou a ordem original) por uma chave, estável.
`post nv idx` ainda pode reordenar as `nv` linhas não nulas (chaves de texto). -/
@[specialize] def stepKey (key : Fin n → UInt64) (valid : Fin n → Bool) (descending nullsLast : Bool)
    (prev : Option ByteArray) (T : Nat) (post : Nat → ByteArray → ByteArray := fun _ idx => idx) : ByteArray :=
  let nU := USize.ofNat n
  let flip : UInt64 := if descending then 0xFFFFFFFFFFFFFFFF else 0
  let (keys, idx, nulls, nv, nn) := match prev with
    | none => buildVia key valid (fun i => i.toUInt32) flip 0 nU (zeros64 n) (zeros32 n) (zeros32 n) 0 0
    | some p => buildVia key valid (fun i => rd32 p i) flip 0 nU (zeros64 n) (zeros32 n) (zeros32 n) 0 0
  let sorted := post nv.toNat (sortPairs keys idx nv T)
  if nn == 0 then sorted
  else if nullsLast then appendNulls sorted nulls 0 nn nv
  else appendNulls nulls sorted 0 nv nn

theorem RowsAre.snoc {idx : ByteArray} {V : List (Fin n)} (h : RowsAre idx V) (hs : idx.size < USize.size) {p : USize} (hp : p.toNat = V.length)
    (h4 : V.length * 4 + 4 ≤ idx.size) (r : Fin n) : RowsAre (wr32 idx p (UInt32.ofNat r.val)) (V ++ [r]) := by
  intro k hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  rw [g32_wr hs (by omega) (by omega)]
  by_cases e : k < V.length
  · rw [ite_eq_right (by omega), List.getElem_append_left e, h k e]
  · have : k = V.length := by omega
    subst this
    rw [ite_eq_left hp.symm]; simp

theorem buildVia_spec {key : Fin n → UInt64} {valid : Fin n → Bool} {src : USize → UInt32} {flip : UInt64} (hn : n ≤ 2 ^ 32) {P : List (Fin n)} {nU : USize}
    (hl : P.length = nU.toNat) (h8 : P.length * 8 < USize.size) (hs : ∀ (i : USize) (h : i.toNat < P.length), src i = UInt32.ofNat P[i.toNat].val) :
    ∀ (i : USize) (keys idx nulls : ByteArray) (nv nn : USize), i.toNat ≤ nU.toNat → nv.toNat = ((P.take i.toNat).filter valid).length →
      nn.toNat = ((P.take i.toNat).filter (! valid ·)).length → keys.size = P.length * 8 → idx.size = P.length * 4 → nulls.size = P.length * 4 →
      (∀ k (h : k < ((P.take i.toNat).filter valid).length), g64 keys k = key ((P.take i.toNat).filter valid)[k] ^^^ flip) →
      RowsAre idx ((P.take i.toNat).filter valid) → RowsAre nulls ((P.take i.toNat).filter (! valid ·)) →
      let r := buildVia key valid src flip i nU keys idx nulls nv nn
      r.1.size = P.length * 8 ∧ r.2.1.size = P.length * 4 ∧ r.2.2.1.size = P.length * 4 ∧ r.2.2.2.1.toNat = (P.filter valid).length ∧
        r.2.2.2.2.toNat = (P.filter (! valid ·)).length ∧ (∀ k (h : k < (P.filter valid).length), g64 r.1 k = key (P.filter valid)[k] ^^^ flip) ∧
        RowsAre r.2.1 (P.filter valid) ∧ RowsAre r.2.2.1 (P.filter (! valid ·)) := by
  intro i keys idx nulls nv nn
  have cnt : ∀ (p : Fin n → Bool) (k : Nat), k ≤ P.length → ((P.take k).filter p).length ≤ k := fun p k hk =>
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  have one : (1 : USize).toNat = 1 := by simp
  fun_induction buildVia key valid src flip i nU keys idx nulls nv nn with
  | case1 i keys idx nulls nv nn hi r hr fi hv ih =>
    intro h1 h2 h3 h4 h5 h6 h7 h8' h9
    have hi := USize.lt_iff_toNat_lt.mp hi
    have hi' : i.toNat < P.length := by omega
    have e : fi = P[i.toNat] := Fin.ext (by show (src i).toNat = _; rw [hs i hi', row_nat hn])
    have re : r = UInt32.ofNat P[i.toNat].val := hs i hi'
    have s : (i + 1).toNat = i.toNat + 1 := usize_toNat_succ i nU (USize.lt_iff_toNat_lt.mpr hi)
    have c := cnt valid i.toNat (by omega)
    have tk : P.take (i.toNat + 1) = P.take i.toNat ++ [P[i.toNat]] := by rw [List.take_append_getElem]
    rw [e] at hv
    have f1 : (P.take (i.toNat + 1)).filter valid = (P.take i.toNat).filter valid ++ [P[i.toNat]] := by rw [tk, List.filter_append]; simp [hv]
    have f2 : (P.take (i.toNat + 1)).filter (! valid ·) = (P.take i.toNat).filter (! valid ·) := by rw [tk, List.filter_append]; simp [hv]
    have nv1 : (nv + 1).toNat = nv.toNat + 1 := by rw [usize_toNat_add_lt _ _ (by omega), one]
    simp only [s, f1, f2] at ih
    refine ih (by omega) (by rw [List.length_append, nv1, h2]; rfl) h3 (by simpa using h4) (by simpa using h5) h6 (fun k hk => ?_) ?_ h9
    · simp only [List.length_append, List.length_cons, List.length_nil] at hk
      rw [g64_wr (by omega) (by omega) (by omega)]
      by_cases k1 : k < ((P.take i.toNat).filter valid).length
      · rw [ite_eq_right (by omega), List.getElem_append_left k1, h7 k k1]
      · have : k = ((P.take i.toNat).filter valid).length := by omega
        subst this
        rw [ite_eq_left h2.symm, e]; simp
    · rw [re]; exact h8'.snoc (by omega) h2 (by omega) _
  | case2 i keys idx nulls nv nn hi r hr fi hv ih =>
    intro h1 h2 h3 h4 h5 h6 h7 h8' h9
    have hi := USize.lt_iff_toNat_lt.mp hi
    have hi' : i.toNat < P.length := by omega
    have e : fi = P[i.toNat] := Fin.ext (by show (src i).toNat = _; rw [hs i hi', row_nat hn])
    have re : r = UInt32.ofNat P[i.toNat].val := hs i hi'
    have s : (i + 1).toNat = i.toNat + 1 := usize_toNat_succ i nU (USize.lt_iff_toNat_lt.mpr hi)
    have c := cnt (! valid ·) i.toNat (by omega)
    have tk : P.take (i.toNat + 1) = P.take i.toNat ++ [P[i.toNat]] := by rw [List.take_append_getElem]
    rw [e] at hv
    have f1 : (P.take (i.toNat + 1)).filter valid = (P.take i.toNat).filter valid := by rw [tk, List.filter_append]; simp [hv]
    have f2 : (P.take (i.toNat + 1)).filter (! valid ·) = (P.take i.toNat).filter (! valid ·) ++ [P[i.toNat]] := by rw [tk, List.filter_append]; simp [hv]
    have nn1 : (nn + 1).toNat = nn.toNat + 1 := by rw [usize_toNat_add_lt _ _ (by omega), one]
    simp only [s, f1, f2] at ih
    refine ih (by omega) h2 (by rw [List.length_append, nn1, h3]; rfl) h4 h5 (by simpa using h6) h7 h8' ?_
    rw [re]; exact h9.snoc (by omega) h3 (by omega) _
  | case3 i keys idx nulls nv nn hi r hr =>
    intro h1
    have hi := USize.lt_iff_toNat_lt.mp hi
    exact absurd (by show (src i).toNat < n; rw [hs i (by omega), row_nat hn]; exact Fin.isLt _) hr
  | case4 i keys idx nulls nv nn hi =>
    intro h1 h2 h3 h4 h5 h6 h7 h8' h9
    have hi : ¬ i.toNat < nU.toNat := fun h => hi (USize.lt_iff_toNat_lt.mpr h)
    have t : P.take i.toNat = P := List.take_of_length_le (by omega)
    rw [t] at h2 h3 h8' h9
    simp only [t] at h7
    exact ⟨h4, h5, h6, h2, h3, h7, h8', h9⟩

theorem appendNulls_spec {nulls : ByteArray} {A N : List (Fin n)} {nn off : USize} (ho : off.toNat = A.length) (hN : nn.toNat = N.length)
    (h2 : RowsAre nulls N) : ∀ (dst : ByteArray) (j : USize), j.toNat ≤ nn.toNat → (A.length + N.length) * 4 ≤ dst.size → dst.size < USize.size →
      RowsAre dst (A ++ N.take j.toNat) → RowsAre (appendNulls dst nulls j nn off) (A ++ N) := by
  intro dst j
  fun_induction appendNulls dst nulls j nn off with
  | case1 dst j hj ih =>
    intro h1 h3 h4 h5
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have s : (j + 1).toNat = j.toNat + 1 := usize_toNat_succ j nn hj
    have hJ : j.toNat < N.length := by omega
    refine ih (by omega) (by simpa using h3) (by simpa using h4) ?_
    rw [s, ← List.take_append_getElem hJ, ← List.append_assoc, rd32_g, h2 _ hJ]
    exact h5.snoc h4 (by rw [usize_toNat_add_lt _ _ (by omega), List.length_append, List.length_take]; omega)
      (by rw [List.length_append, List.length_take]; omega) _
  | case2 dst j hj =>
    intro h1 h3 h4 h5
    have hj : ¬ j.toNat < nn.toNat := fun h => hj (USize.lt_iff_toNat_lt.mpr h)
    rwa [List.take_of_length_le (by omega)] at h5

/-- `P` são as linhas de `prev`, ou todas, na ordem original. -/
def From : Option ByteArray → List (Fin n) → Prop
  | none, P => P = List.finRange n
  | some p, P => RowsAre p P

/-- `Q` é `P` em ordem de `c`, e quem empata fica na ordem em que estava. -/
structure Sorted (c : Fin n → Fin n → Ordering) (P Q : List (Fin n)) : Prop where
  perm : Q.Perm P
  ord : ∀ R : Fin n → Fin n → Prop, P.Pairwise R → Q.Pairwise fun i j => c i j = .lt ∨ c i j = .eq ∧ R i j

/-- O que `stepKey` pede de uma chave: o que já vem ordenado por ela, `post` deixa em ordem de `c`. -/
def PostOk (key : Fin n → UInt64) (valid : Fin n → Bool) (d : Bool) (post : Nat → ByteArray → ByteArray) (c : Fin n → Fin n → Ordering) : Prop :=
  ∀ (W0 W : List (Fin n)) (idx : ByteArray), (∀ r ∈ W0, valid r = true) → W0.length ≤ n → W0.length * 4 ≤ idx.size → idx.size < USize.size →
    Stable (fun r => (key r ^^^ if d then 0xFFFFFFFFFFFFFFFF else 0).toNat) W0 W → RowsAre idx W →
    (post W0.length idx).size = idx.size ∧ ∃ W', RowsAre (post W0.length idx) W' ∧ Sorted c W0 W'

theorem stepKey_spec {key : Fin n → UInt64} {valid : Fin n → Bool} {d l : Bool} {prev : Option ByteArray} (T : Nat) {post : Nat → ByteArray → ByteArray}
    {c : Fin n → Fin n → Ordering} (hn : n < 2 ^ 32) (h8 : n * 8 < USize.size) {P : List (Fin n)} (hl : P.length = n)
    (hp : From prev P) (hpost : PostOk key valid d post c)
    (c1 : ∀ i j, valid i = false → valid j = false → c i j = .eq) (c2 : ∀ i j, valid i = true → valid j = false → l = true → c i j = .lt)
    (c3 : ∀ i j, valid i = false → valid j = true → l = false → c i j = .lt) :
    ∃ Q, RowsAre (stepKey key valid d l prev T post) Q ∧ Sorted c P Q := by
  have nu : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have B := fun src hs => buildVia_spec (key := key) (valid := valid) (src := src) (flip := if d then 0xFFFFFFFFFFFFFFFF else 0) (P := P) (nU := USize.ofNat n)
    (by omega) (by omega) (by omega) hs 0 (zeros64 n) (zeros32 n) (zeros32 n) 0 0 (by simp) (by simp) (by simp) (by simp [hl]) (by simp [hl]) (by simp [hl])
    (fun k h => by simp at h) (fun k h => by simp at h) (fun k h => by simp at h)
  unfold stepKey
  dsimp only
  generalize hr : (match prev with
    | none => buildVia key valid (fun i => i.toUInt32) (if d then 0xFFFFFFFFFFFFFFFF else 0) 0 (USize.ofNat n) (zeros64 n) (zeros32 n) (zeros32 n) 0 0
    | some p => buildVia key valid (fun i => rd32 p i) (if d then 0xFFFFFFFFFFFFFFFF else 0) 0 (USize.ofNat n) (zeros64 n) (zeros32 n) (zeros32 n) 0 0) = r
  have K : r.1.size = P.length * 8 ∧ r.2.1.size = P.length * 4 ∧ r.2.2.1.size = P.length * 4 ∧ r.2.2.2.1.toNat = (P.filter valid).length ∧
        r.2.2.2.2.toNat = (P.filter (! valid ·)).length ∧
        (∀ k (h : k < (P.filter valid).length), g64 r.1 k = key (P.filter valid)[k] ^^^ (if d then 0xFFFFFFFFFFFFFFFF else 0)) ∧
        RowsAre r.2.1 (P.filter valid) ∧ RowsAre r.2.2.1 (P.filter (! valid ·)) := by
    subst hr
    cases prev with
    | none =>
      refine B _ fun i h => ?_
      have hp : P = List.finRange n := hp
      subst hp
      simp only [List.getElem_finRange, Fin.val_cast]
      apply UInt32.toNat_inj.mp
      rw [USize.toNat_toUInt32]
      rfl
    | some p => have hp : RowsAre p P := hp; exact B _ fun i h => by rw [rd32_g]; exact hp _ h
  obtain ⟨keys, idx, nulls, nv, nn⟩ := r
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := K
  dsimp only at k1 k2 k3 k4 k5 k6 k7 k8 ⊢
  have tot : (P.filter valid).length + (P.filter (! valid ·)).length = n := by
    have := (List.filter_append_perm valid P).length_eq; rw [List.length_append] at this; omega
  obtain ⟨s1, W, s2, s3⟩ := sortRows_spec (keys := keys) (idx := idx) (by omega) nv T (by omega) (by omega) (by omega) (by omega) k4.symm
    (fun r => key r ^^^ if d then 0xFFFFFFFFFFFFFFFF else 0) k6 k7
  have hv : ∀ r ∈ P.filter valid, valid r = true := fun r h => (List.mem_filter.mp h).2
  have hu : ∀ r ∈ P.filter (! valid ·), valid r = false := fun r h => by simpa using (List.mem_filter.mp h).2
  obtain ⟨q1, W', q2, q3⟩ := hpost _ W (sortPairs keys idx nv T) hv (by omega) (by omega) (by omega) s2 s3
  rw [k4]
  generalize post (P.filter valid).length (sortPairs keys idx nv T) = sorted at q1 q2 ⊢
  have hW : ∀ r ∈ W', valid r = true := fun r h => hv r (q3.perm.mem_iff.mp h)
  have lW := q3.perm.length_eq
  have two : (P.filter valid ++ P.filter (! valid ·)).Perm P := List.filter_append_perm valid P
  have oN : ∀ R : Fin n → Fin n → Prop, P.Pairwise R → (P.filter (! valid ·)).Pairwise fun i j => c i j = .lt ∨ c i j = .eq ∧ R i j := by
    intro R hR
    refine List.Pairwise.imp_of_mem ?_ (hR.filter _)
    intro x y hx hy hxy
    exact .inr ⟨c1 _ _ (hu x hx) (hu y hy), hxy⟩
  have oW : ∀ R : Fin n → Fin n → Prop, P.Pairwise R → W'.Pairwise fun i j => c i j = .lt ∨ c i j = .eq ∧ R i j := fun R hR => q3.ord R (hR.filter _)
  split
  · rename_i h0
    have h0 : nn = 0 := by simpa using h0
    have h0 : (P.filter (! valid ·)) = [] := List.length_eq_zero_iff.mp (by rw [← k5, h0]; simp)
    rw [h0, List.append_nil] at two
    exact ⟨W', q2, q3.perm.trans two, oW⟩
  · split
    · rename_i hlast
      refine ⟨W' ++ P.filter (! valid ·), appendNulls_spec (by omega) k5 k8 sorted 0 (by simp) (by omega) (by omega) (by simpa using q2),
        (q3.perm.append_right _).trans two, fun R hR => ?_⟩
      rw [List.pairwise_append]
      exact ⟨oW R hR, oN R hR, fun x hx y hy => .inl (c2 _ _ (hW x hx) (hu y hy) hlast)⟩
    · rename_i hlast
      refine ⟨P.filter (! valid ·) ++ W', appendNulls_spec k5 (by omega) q2 nulls 0 (by simp) (by omega) (by omega) (by simpa using k8),
        (List.perm_append_comm.trans (q3.perm.append_right _)).trans two, fun R hR => ?_⟩
      rw [List.pairwise_append]
      exact ⟨oN R hR, oW R hR, fun x hx y hy => .inl (c3 _ _ (hu x hx) (hW y hy) (by simpa using hlast))⟩

end Radix

/-! ## Um passo por tipo -/

/-- Ordena por uma chave a partir da ordem `prev`. `none` num texto fora do layout Arrow, ou que não é UTF-8 válido. -/
def SortCol.step {n : Nat} (k : SortCol n) (prev : Option ByteArray) (T : Nat := 1) : Option ByteArray :=
  let d := k.descending
  let l := k.nullsLast
  match k with
  | ⟨(⟨s, v⟩ : Column .utf8 n), _, _⟩ =>
    match StrBuf.text? s with
    | none => none
    | some s =>
      if s.sortable v T then
        let offs := s.offsets.bytes
        let post := fun nv idx => Radix.textOrder offs s.data d nv idx T
        match v with
        | none => some (Radix.stepKey (n := n) (fun i => Radix.textLen offs (USize.ofNat i.val)) (fun _ => true) d l prev T post)
        | some v => some (Radix.stepKey (fun i => Radix.textLen offs (USize.ofNat i.val)) (fun i => v.get i) d l prev T post)
      else none
  | ⟨c, _, _⟩ => c.withCode fun key valid => Radix.stepKey key valid d l prev T

namespace SortCol
variable {n : Nat}
open Radix

theorem flip_nat (x : UInt64) (d : Bool) : (x ^^^ if d then 0xFFFFFFFFFFFFFFFF else 0).toNat = if d then 2 ^ 64 - 1 - x.toNat else x.toNat := by
  cases d
  · simp
  · have e : x ^^^ 0xFFFFFFFFFFFFFFFF = ~~~x := by
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_xor, UInt64.toBitVec_not]
      exact BitVec.xor_allOnes
    simp only [ite_true, e, UInt64.toNat_not]

/-- Os nulos ficam do lado pedido. -/
theorem cmp_nulls (k : SortCol n) : (∀ i j, k.col.validAt i = false → k.col.validAt j = false → k.cmp i j = .eq) ∧
    (∀ i j, k.col.validAt i = true → k.col.validAt j = false → k.nullsLast = true → k.cmp i j = .lt) ∧
    ∀ i j, k.col.validAt i = false → k.col.validAt j = true → k.nullsLast = false → k.cmp i j = .lt := by
  refine ⟨fun i j a b => ?_, fun i j a b l => ?_, fun i j a b l => ?_⟩ <;> rw [cmp_eq, k.col.get_eq_validAt, k.col.get_eq_validAt, a, b] <;> simp [cmpOpt, *]

/-- Nos tipos com `code`, ordenar pelo código basta. -/
theorem postOk_code (k : SortCol n) (ht : k.t ≠ .utf8) : PostOk (code k.t k.col.data) k.col.validAt k.descending (fun _ idx => idx) k.cmp := by
  intro W0 W idx hv _ _ _ S hW
  refine ⟨rfl, W, hW, S.perm, fun R hR => ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (S.ord R hR)
  intro x y hx hy hxy
  have hx := hv x (S.perm.mem_iff.mp hx)
  have hy := hv y (S.perm.mem_iff.mp hy)
  rw [← ccmp_eq k ht, hx, hy, flip_nat, flip_nat] at *
  have a := (code k.t k.col.data x).toNat_lt
  have b := (code k.t k.col.data y).toNat_lt
  simp only [ccmp, ite_true]
  generalize code k.t k.col.data x = u at *
  generalize code k.t k.col.data y = w at *
  generalize k.descending = d at *
  cases d
  · simp only [Bool.false_eq_true, ite_false, UInt64.lt_iff_toNat_lt] at hxy ⊢
    rcases hxy with h | ⟨h, h'⟩
    · left; rw [ite_eq_left h]
    · right; exact ⟨by rw [ite_eq_right (by omega), ite_eq_right (by omega)], h'⟩
  · simp only [ite_true, UInt64.lt_iff_toNat_lt] at hxy ⊢
    rcases hxy with h | ⟨h, h'⟩
    · left; rw [ite_eq_left (by omega)]
    · right; exact ⟨by rw [ite_eq_right (by omega), ite_eq_right (by omega)], h'⟩

end SortCol

theorem TextBuf.start_g {n : Nat} (s : TextBuf n) (i : Fin n) : s.start i = Radix.tA s.offsets.bytes i ∧ s.stop i = Radix.tE s.offsets.bytes i := by
  have h := s.offsets.size_eq
  have hU := s.offsets.lt_usize
  have w : Word.width UInt32 = 4 := rfl
  rw [w] at h
  have := i.isLt
  unfold start stop Radix.tA Radix.tE Radix.g32
  rw [Raw.rd32_eq _ _ hU, Raw.rd32_eq _ _ hU, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  exact ⟨rfl, rfl⟩

namespace SortCol
variable {n : Nat}
open Radix

/-- Em textos, ordenar pelo comprimento e depois pelos bytes basta. -/
theorem postOk_text {b : TextBuf n} {s : StrBuf n} {v : Option (Bitmap n)} (d l : Bool) (T : Nat) (hn : n < 2 ^ 32) (h8 : n * 8 < USize.size)
    (hs : StrBuf.text? s = some b) (hok : b.sortable v T = true) :
    PostOk (fun i => textLen b.offsets.bytes (USize.ofNat i.val)) (Column.validAt (t := .utf8) ⟨s, v⟩) d (fun nv idx => textOrder b.offsets.bytes b.data d nv idx T)
      (cmp ⟨(⟨s, v⟩ : Column .utf8 n), d, l⟩) := by
  intro W0 W idx hv hlen h4 his S hW
  obtain ⟨hc, hrow⟩ := TextBuf.sortable_spec hok
  have ok : ∀ r ∈ W0, b.rowOk r = true := fun r h => hrow r (hv r h)
  have fit : ∀ r ∈ W0, Fits b.offsets.bytes b.data r := fun r h => by
    have := TextBuf.rowOk_iff (ok r h)
    rw [(b.start_g r).1, (b.start_g r).2] at this
    exact ⟨this.1, this.2.1⟩
  have big := USize.le_size
  have len : ∀ r ∈ W0, (textLen b.offsets.bytes (USize.ofNat r.val)).toNat = tL b.offsets.bytes r := fun r h => by
    have := r.isLt
    exact textLen_nat (fit r h) (toNat_ofNat_lt (by omega)) (by omega)
  have lt64 : ∀ r : Fin n, tL b.offsets.bytes r < 2 ^ 32 := fun r => by
    have : tE b.offsets.bytes r < 2 ^ 32 := UInt32.toNat_lt _
    unfold tL; omega
  have mW : ∀ r ∈ W, r ∈ W0 := fun r => S.perm.mem_iff.mp
  have byLen : ∀ R : Fin n → Fin n → Prop, W0.Pairwise R → W.Pairwise fun i j =>
      (if d then tL b.offsets.bytes j < tL b.offsets.bytes i else tL b.offsets.bytes i < tL b.offsets.bytes j) ∨
        tL b.offsets.bytes i = tL b.offsets.bytes j ∧ R i j := by
    intro R hR
    refine List.Pairwise.imp_of_mem ?_ (S.ord R hR)
    intro x y hx hy hxy
    rw [flip_nat, flip_nat, len x (mW x hx), len y (mW y hy)] at hxy
    have := lt64 x; have := lt64 y
    cases d
    · simpa using hxy
    · simp only [ite_true] at hxy ⊢
      rcases hxy with h | ⟨h, h'⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, h'⟩
  have lW := S.perm.length_eq
  obtain ⟨p1, W', p2, p3, p4⟩ := textOrder_spec (offs := b.offsets.bytes) (data := b.data) (idx := idx) d (nv := W0.length) T (by omega) (by omega) (by omega)
    lW hW h4 his (fun r h => fit r (mW r h)) (by
      by_cases h0 : W0 = []
      · subst h0; rw [List.length_eq_zero_iff.mp lW]; exact .nil
      · refine (byLen (fun _ _ => True) (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)).imp fun {x y} h => ?_
        cases d
        · simp only [Bool.false_eq_true, ite_false, and_true] at h ⊢; omega
        · simp only [ite_true, and_true] at h ⊢; omega)
  refine ⟨p1, W', p3, p2.trans S.perm, fun R hR => ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (p4 R (byLen R hR))
  intro x y hx hy hxy
  have hx := mW x (p2.mem_iff.mp hx)
  have hy := mW y (p2.mem_iff.mp hy)
  have row : ∀ x ∈ W0, ∀ y ∈ W0, cq b.offsets.bytes b.data 0 x y = b.cmpRow b x y := by
    intro x hx y hy
    rw [TextBuf.cmpRow_eq hc hc]
    show _ = compare (b.load x).toByteArray (b.load y).toByteArray
    rw [TextBuf.toByteArray_load hc (ok x hx), TextBuf.toByteArray_load hc (ok y hy), (b.start_g x).1, (b.start_g x).2, (b.start_g y).1, (b.start_g y).2]
    rfl
  have e : cmp ⟨(⟨s, v⟩ : Column .utf8 n), d, l⟩ x y = if d then b.cmpRow b y x else b.cmpRow b x y := by
    rw [cmp_eq, Column.get_eq_validAt, Column.get_eq_validAt, hv x hx, hv y hy]
    have := cmpText_eq hs hc (fun _ => true) d l x y
    exact this.symm
  rw [e]
  rw [row x hx y hy, row y hy x hx] at hxy
  cases d
  · exact hxy
  · simp only [ite_true] at hxy ⊢
    refine hxy.imp id fun h => ⟨?_, h.2⟩
    have h1 := h.1
    rw [TextBuf.cmpRow_eq hc hc] at h1 ⊢
    rw [Std.OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering)), h1]; rfl

/-- **Um passo põe as linhas em ordem de uma chave, sem mexer nos empates.** -/
theorem step_spec (k : SortCol n) (prev : Option ByteArray) (T : Nat) (hn : n < 2 ^ 32) (h8 : n * 8 < USize.size) {P : List (Fin n)} (hl : P.length = n)
    (hp : From prev P) {r : ByteArray} (h : k.step prev T = some r) :
    ∃ Q, RowsAre r Q ∧ Sorted k.cmp P Q := by
  by_cases ht : k.t = .utf8
  · obtain ⟨c1, c2, c3⟩ := k.cmp_nulls
    obtain ⟨⟨s, v⟩, d, l⟩ := k
    cases ht
    unfold step at h
    dsimp only at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i hok
        have K := postOk_text d l T hn h8 hb hok
        cases v with
        | none => cases h; exact stepKey_spec T hn h8 hl hp K c1 c2 c3
        | some v => cases h; exact stepKey_spec T hn h8 hl hp K c1 c2 c3
      · cases h
  · have e : k.step prev T = some (stepKey (code k.t k.col.data) k.col.validAt k.descending k.nullsLast prev T) := by
      rw [← Column.withCode_eq ht k.col fun key valid => stepKey key valid k.descending k.nullsLast prev T]
      obtain ⟨⟨s, v⟩, d, l⟩ := k
      rename_i t
      cases t <;> first | exact absurd rfl ht | rfl
    rw [e] at h
    cases h
    obtain ⟨c1, c2, c3⟩ := k.cmp_nulls
    exact stepKey_spec T hn h8 hl hp (k.postOk_code ht) c1 c2 c3

end SortCol

/-! ## Todas as chaves -/

/-- Permutação que ordena pelas chaves, da última para a primeira, em até `T` tarefas. `none` se algum texto não é UTF-8 válido. -/
def sortValid {n : Nat} (ks : List (SortCol n)) (T : Nat := 1) : Option ByteArray :=
  if n < 2 ^ 32 then ks.foldr (fun k acc => match acc with | none => none | some p => (k.step p T).map some) (some none) |>.join
  else none

theorem sortValid_rows {n : Nat} (ks : List (SortCol n)) (T : Nat) (h8 : n * 8 < USize.size) {perm : ByteArray} (h : sortValid ks T = some perm) :
    ∃ Q : List (Fin n), Q.length = n ∧ Radix.RowsAre perm Q ∧ Q.Pairwise fun i j => before (lexCmp (ks.map (·.cmp))) i j = true := by
  unfold sortValid at h
  split at h
  · rename_i hn
    have key : ∀ (ks : List (SortCol n)) (a : Option ByteArray),
        ks.foldr (fun k acc => match acc with | none => none | some p => (k.step p T).map some) (some none) = some a →
        ∃ Q : List (Fin n), Q.length = n ∧ Radix.From a Q ∧
          Q.Pairwise fun i j => before (lexCmp (ks.map (·.cmp))) i j = true := by
      intro ks
      induction ks with
      | nil =>
        intro a h
        cases h
        refine ⟨List.finRange n, List.length_finRange, rfl, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [before_iff]
        exact .inr ⟨rfl, by simpa using hij⟩
      | cons k ks ih =>
        intro a h
        rw [List.foldr_cons] at h
        split at h
        · cases h
        · rename_i p hp
          obtain ⟨P, l, p1, p2⟩ := ih p hp
          obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨Q, q1, q2⟩ := k.step_spec p T hn h8 l p1 hr
          refine ⟨Q, q2.perm.length_eq.trans l, q1, (q2.ord _ p2).imp fun {i j} h => ?_⟩
          rw [before_iff] at h ⊢
          simp only [List.map_cons, lexCmp]
          rcases h with h | ⟨h, h'⟩
          · exact .inl (by rw [h])
          · rw [h]; exact h'
    exact key ks (some perm) (Option.join_eq_some_iff.mp h)
  · cases h

/-- **Cada linha da permutação vem estritamente antes da seguinte**: pelas chaves ou, se empatam, pela posição original. -/
theorem sortValid_before {n : Nat} (ks : List (SortCol n)) (T : Nat) (h8 : n * 8 < USize.size) {perm : ByteArray} (h : sortValid ks T = some perm)
    (j : Nat) (hj : j + 1 < n) : before (lexCmp (ks.map (·.cmp))) (permAt perm ⟨j, by omega⟩) (permAt perm ⟨j + 1, hj⟩) = true := by
  have hn : n < 2 ^ 32 := by unfold sortValid at h; split at h; assumption; cases h
  obtain ⟨Q, q1, q2, q3⟩ := sortValid_rows ks T h8 h
  have at_ : ∀ i (h : i < n), permAt perm ⟨i, h⟩ = Q[i]'(by omega) := by
    intro i h
    have e : Raw.rd32 perm (USize.ofNat i) = UInt32.ofNat (Q[i]'(by omega)).val := q2 i (by omega)
    apply Fin.ext
    unfold permAt permN
    simp only [e, Radix.row_nat (Nat.le_of_lt hn), Fin.isLt, dite_true]
  rw [at_, at_]
  exact List.pairwise_iff_getElem.mp q3 j (j + 1) _ _ (by omega)

/-- A mesma chave, com os textos decodificados e copiados: bytes fora de UTF-8 viram U+FFFD, e a cópia é UTF-8 válido. -/
def SortCol.decoded {n : Nat} (k : SortCol n) (h : n * 8 < USize.size) : SortCol n :=
  match k with
  | ⟨(⟨s, v⟩ : Column .utf8 n), d, l⟩ => ⟨(⟨StrBuf.build n (fun i => DType.load .utf8 s i) h, v⟩ : Column .utf8 n), d, l⟩
  | k => k

theorem SortCol.cmp_decoded {n : Nat} (k : SortCol n) (h : n * 8 < USize.size) : (k.decoded h).cmp = k.cmp := by
  obtain ⟨⟨s, v⟩, d, l⟩ := k
  rename_i t
  cases t <;> try rfl
  funext i j
  have e : ∀ i, (⟨StrBuf.build n (fun i => DType.load .utf8 s i) h, v⟩ : Column .utf8 n).get i = (⟨s, v⟩ : Column .utf8 n).get i := fun i => by
    have := StrBuf.load_build n (fun i => DType.load .utf8 s i) h i
    simp only [Column.get]
    cases v with
    | none => exact congrArg some this
    | some v => show (if v.get i then some _ else none) = if v.get i then some _ else none; exact ite_congr rfl (fun _ => congrArg some this) fun _ => rfl
  show SortCol.cmp ⟨_, d, l⟩ i j = _
  rw [SortCol.cmp_eq, SortCol.cmp_eq]
  exact congr (congrArg _ (e i)) (e j)

/-- Permutação que ordena pelas chaves, em até `T` tarefas. Se algum texto não é UTF-8 válido, ordena por uma cópia decodificada dele. `none` se
nem assim o radix serve, por exemplo com 2³² linhas ou mais. -/
def sortPerm {n : Nat} (ks : List (SortCol n)) (T : Nat := 1) : Option ByteArray :=
  match sortValid ks T with
  | some p => some p
  | none => if h : n * 8 < USize.size ∧ n < 2 ^ 32 then sortValid (ks.map (·.decoded h.1)) T else none

theorem sortPerm_before {n : Nat} (ks : List (SortCol n)) (T : Nat) (h8 : n * 8 < USize.size) {perm : ByteArray} (h : sortPerm ks T = some perm)
    (j : Nat) (hj : j + 1 < n) : before (lexCmp (ks.map (·.cmp))) (permAt perm ⟨j, by omega⟩) (permAt perm ⟨j + 1, hj⟩) = true := by
  unfold sortPerm at h
  split at h
  · rename_i p e
    cases h
    exact sortValid_before ks T h8 e j hj
  · split at h
    · rename_i hn
      have := sortValid_before _ T h8 h j hj
      rwa [List.map_map, show ((·.cmp) ∘ (·.decoded hn.1) : SortCol n → _) = (·.cmp) from funext fun k => k.cmp_decoded hn.1] at this
    · cases h

/-- **A permutação de `sortPerm` é a do merge sort.** -/
theorem sortPerm_spec {n : Nat} (ks : List (SortCol n)) [Std.TransCmp (lexCmp (ks.map (·.cmp)))] (T : Nat) (h8 : n * 8 < USize.size) {perm : ByteArray}
    (h : sortPerm ks T = some perm) :
    List.ofFn (permAt (n := n) perm) = (List.finRange n).mergeSort fun i j => lexCmp (ks.map (·.cmp)) i j != .gt :=
  ofFn_eq_mergeSort _ _ (sortPerm_before ks T h8 h)

end Tabulean
