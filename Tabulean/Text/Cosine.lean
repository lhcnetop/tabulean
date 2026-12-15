import Tabulean.Text.Grams
import Tabulean.Text.Pair

/-! # Cosseno e Jaccard dos trigramas

As quatro funções sobre `String` (`cosine`, `cosineAtLeast`, `jaccard`, `jaccardAtLeast`) e por coluna. Na coluna, os trigramas são
contados num rascunho (`measure`), em tempo linear e sem alocar por linha. Nos textos com mais de 4096 bytes, e sobre `String`, os
trigramas dos dois textos são postos em ordem e percorridos juntos uma vez (`dots`, `shares`). -/

namespace Tabulean
open Utf8 Text

namespace Text

/-! ## As medidas -/

/-- Os códigos dos trigramas de `l`, em ordem. -/
def TriOk (a : Array Nat) (l : List Char) : Prop := a.toList.Perm (triCodes l) ∧ Up a.toList

/-- Os códigos dos trigramas de `d[p, e)`, em ordem. -/
def triSorted (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) : Array Nat := sortCodes (triGo d e he p (Array.emptyWithCapacity (e - p).toNat))

theorem triSorted_ok {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) : TriOk (triSorted d p e h.size) l := by
  obtain ⟨h1, h2⟩ := sortCodes_ok (triGo d e h.size p (Array.emptyWithCapacity (e - p).toNat))
  refine ⟨h1.trans ?_, h2⟩
  rw [toList_triGo h]; exact .refl _

/-- O mesmo, de uma lista. -/
def triSlow (l : List Char) : Array Nat := sortCodes (triCodes l).toArray

theorem triSlow_ok (l : List Char) : TriOk (triSlow l) l := sortCodes_ok _

/-- Os três produtos `dot a a`, `dot a b` e `dot b b`. -/
structure Dots where
  aa : Nat
  ab : Nat
  bb : Nat

def dots (a b : Array Nat) : Dots :=
  mergeGo (fun s r t => ⟨s.aa + r * r, s.ab + r * t, s.bb + t * t⟩) a b 0 0 ⟨0, 0, 0⟩ (a.size + b.size)

/-- Trigramas distintos em comum, e os que estão em algum dos dois. -/
def shares (a b : Array Nat) : Nat × Nat :=
  mergeGo (fun s r t => (if 0 < r ∧ 0 < t then s.1 + 1 else s.1, s.2 + 1)) a b 0 0 (0, 0) (a.size + b.size)

theorem TriOk.merge {a b : Array Nat} {l m : List Char} (ha : TriOk a l) (hb : TriOk b m) {σ : Type} (f : σ → Nat → Nat → σ) (s : σ) :
    ∃ rs, Runs a.toList b.toList rs ∧ mergeGo f a b 0 0 s (a.size + b.size) = rs.foldl (fun s r => f s r.1 r.2) s := by
  have lt : ∀ {a : Array Nat} {l}, TriOk a l → ∀ x ∈ a.toList, x < last := by
    intro a l h x hx
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
    exact triCode_lt g
  have := mergeGo_ok f a b ha.2 hb.2 (lt ha) (lt hb) 0 0 (by omega) (by omega) s (a.size + b.size) (by omega)
  simpa using this

theorem dotL_perm {α : Type} [BEq α] [LawfulBEq α] {u u' v v' : List α} (hu : u.Perm u') (hv : v.Perm v') : dotL u v = dotL u' v' := by
  unfold dotL
  rw [show (fun x => v.count x) = fun x => v'.count x from funext fun x => hv.count_eq x]
  exact (hu.map _).sum_nat

theorem dotL_codes (l m : List Char) : dotL (triCodes l) (triCodes m) = dot l m := by
  rw [dot_eq]; exact dot_map triCode _ _ (triCodes_inj l m)

theorem dots_ok {a b : Array Nat} {l m : List Char} (ha : TriOk a l) (hb : TriOk b m) : dots a b = ⟨dot l l, dot l m, dot m m⟩ := by
  obtain ⟨rs, h1, h2⟩ := ha.merge hb (fun s r t => Dots.mk (s.aa + r * r) (s.ab + r * t) (s.bb + t * t)) ⟨0, 0, 0⟩
  unfold dots
  rw [h2]
  obtain ⟨e1, e2, e3⟩ := dot_runs h1
  rw [dotL_perm ha.1 ha.1, dotL_codes] at e1
  rw [dotL_perm ha.1 hb.1, dotL_codes] at e2
  rw [dotL_perm hb.1 hb.1, dotL_codes] at e3
  rw [e1, e2, e3]
  have key : ∀ (rs : List (Nat × Nat)) (s : Dots), rs.foldl (fun s r => Dots.mk (s.aa + r.1 * r.1) (s.ab + r.1 * r.2) (s.bb + r.2 * r.2)) s =
      ⟨s.aa + (rs.map fun r => r.1 * r.1).sum, s.ab + (rs.map fun r => r.1 * r.2).sum, s.bb + (rs.map fun r => r.2 * r.2).sum⟩ := by
    intro rs
    induction rs with
    | nil => intro s; rfl
    | cons r rs ih => intro s; rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [key]; simp

theorem card_congr {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) (u : List α) (v : List β) (hf : ∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y)
    (hv : ∀ y, y ∈ v ↔ ∃ x ∈ u, f x = y) : card v = card u := by
  have nd : (u.eraseDups.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (nodup_dups u).imp_of_mem fun {x y} hx hy hne e => hne (hf _ (List.mem_eraseDups.mp hx) _ (List.mem_eraseDups.mp hy) e)
  unfold card
  rw [← List.length_map (as := u.eraseDups) f]
  apply Nat.le_antisymm
  · exact nodup_length_le (nodup_dups v) fun y hy => by simpa [hv] using hy
  · exact nodup_length_le nd fun y hy => by simpa [hv] using hy

theorem card_filter {α : Type} [BEq α] [LawfulBEq α] (u v : List α) : common u v = card (u.filter (v.contains ·)) := by
  unfold common card
  apply Nat.le_antisymm
  · exact nodup_length_le ((nodup_dups u).filter _) fun y hy => by simpa using hy
  · exact nodup_length_le (nodup_dups _) fun y hy => by simpa using hy

theorem common_congr {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) {u v : List α} {a b : List β}
    (hu : ∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y) (hv : ∀ x ∈ u, ∀ y ∈ v, f x = f y → x = y)
    (ha : ∀ y, y ∈ a ↔ ∃ x ∈ u, f x = y) (hb : ∀ y, y ∈ b ↔ ∃ x ∈ v, f x = y) : common a b = common u v := by
  rw [card_filter, card_filter]
  refine card_congr f _ _ (fun x hx y hy => hu x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1) fun y => ?_
  simp only [List.mem_filter, List.contains_iff_mem, ha, hb]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', e⟩⟩
    have := hv x hx x' hx' e.symm
    subst this; exact ⟨x, ⟨hx, hx'⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, ⟨x, hx', rfl⟩⟩

theorem shares_ok {a b : Array Nat} {l m : List Char} (ha : TriOk a l) (hb : TriOk b m) : shares a b = jaccParts l m := by
  obtain ⟨rs, h1, h2⟩ := ha.merge hb (fun (s : Nat × Nat) r t => (if 0 < r ∧ 0 < t then s.1 + 1 else s.1, s.2 + 1)) (0, 0)
  unfold shares
  rw [h2]
  obtain ⟨e1, e2⟩ := card_runs h1
  have mem : ∀ {a : Array Nat} {l}, TriOk a l → ∀ y, y ∈ a.toList ↔ ∃ x ∈ trigrams l, triCode x = y := by
    intro a l h y; rw [h.1.mem_iff]; exact List.mem_map
  have c1 := card_congr triCode (trigrams l) a.toList (triCodes_inj l l) (mem ha)
  have c2 := card_congr triCode (trigrams m) b.toList (triCodes_inj m m) (mem hb)
  have c3 : common a.toList b.toList = common (trigrams l) (trigrams m) :=
    common_congr triCode (triCodes_inj l l) (triCodes_inj l m) (mem ha) (mem hb)
  have key : ∀ (rs : List (Nat × Nat)) (s : Nat × Nat), rs.foldl (fun s r => (if 0 < r.1 ∧ 0 < r.2 then s.1 + 1 else s.1, s.2 + 1)) s =
      (s.1 + (rs.map fun r => if 0 < r.1 ∧ 0 < r.2 then 1 else 0).sum, s.2 + rs.length) := by
    intro rs
    induction rs with
    | nil => intro s; rfl
    | cons r rs ih =>
      intro s; rw [List.foldl_cons, ih]; simp only [List.map_cons, List.sum_cons, List.length_cons, Prod.mk.injEq]
      split <;> omega
  rw [key, ← e1, c3]
  rw [c1, c2, c3] at e2
  simp only [jaccParts, Nat.zero_add, Prod.mk.injEq, true_and]; omega

/-! ## No rascunho -/

theorem dotL_le (u v : List Nat) : dotL u v ≤ u.length * v.length := by
  unfold dotL
  induction u with
  | nil => simp
  | cons x u ih =>
    have := List.count_le_length (a := x) (l := v)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem dot_le (l m : List Char) : dot l m ≤ l.length * m.length := by
  have h := dotL_le (triCodes l) (triCodes m)
  rw [dotL_codes] at h
  unfold triCodes at h
  rw [List.length_map, List.length_map, trigrams_length, trigrams_length] at h
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))

theorem codes64_length (l : List Char) : (codes64 l).length ≤ l.length := by
  rw [← List.length_map (as := codes64 l) UInt64.toNat, codes64_eq, triCodes, List.length_map, trigrams_length]; omega

/-- Três contagens de um par de textos, com a forma de obtê-las no rascunho (`acc`) e dos trigramas em ordem (`slow`). -/
structure Measure (V : List Char → List Char → Nat × Nat × Nat) where
  acc : Acc
  slow : Array Nat → Array Nat → Nat × Nat × Nat
  slowOk : ∀ {a b l m}, TriOk a l → TriOk b m → slow a b = V l m
  ok : ∀ l m : List Char, l.length ≤ 4096 → m.length ≤ 4096 → Acc.sumA acc.a (codes64 l).reverse = UInt64.ofNat (V l m).1 ∧
    Acc.sumAB acc.ab (codes64 l).reverse (codes64 m).reverse = UInt64.ofNat (V l m).2.1 ∧ Acc.sumA acc.b (codes64 m).reverse = UInt64.ofNat (V l m).2.2

abbrev ZPad := {t : ByteArray // ∃ h : t.size = 24581 * 8, Pad.Zero ⟨t, h⟩}

/-- As três contagens que ficaram no rascunho. -/
@[inline] def ZPad.out {β : Type} (t : ZPad) (f : UInt64 → UInt64 → UInt64 → β) : β :=
  have h : t.1.size = 24581 * 8 := t.2.1
  let t : Pad := ⟨t.1, h⟩
  f (t.rd 24578 (by rw [k2]; decide)) (t.rd 24580 (by rw [k4]; decide)) (t.rd 24579 (by rw [k3]; decide))

/-- Conta no rascunho os trigramas de dois textos de até 4096 bytes. -/
@[inline] def padRun (A : Acc) (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (t : Pad) : Pad :=
  let t := triFold (stepA A) a pe ha p 0 0 (start t)
  let t := triFold (stepB A) b qe hb q 0 0 t
  finish t

theorem padRun_ok {A : Acc} {a b : ByteArray} {p pe q qe : USize} {l m : List Char} (ha : Span a p pe l) (hb : Span b q qe m) (hl : l.length ≤ 4096)
    (hm : m.length ≤ 4096) {t : Pad} (ht : t.Zero) :
    let t' := padRun A a b p pe q qe ha.size hb.size t
    t'.Zero ∧ t'.at 24578 = Acc.sumA A.a (codes64 l).reverse ∧ t'.at 24579 = Acc.sumA A.b (codes64 m).reverse ∧
      t'.at 24580 = Acc.sumAB A.ab (codes64 l).reverse (codes64 m).reverse := by
  have h1 := codes64_length l; have h2 := codes64_length m
  unfold padRun
  simp only [ha.triFold, hb.triFold]
  refine finish_ok (A := A) ?_
  have s1 := foldA_ok (codes64 l) (start_ok ht A) (by simp only [List.length_nil]; omega)
  have s2 := foldB_ok (codes64 m) s1 (by simp only [List.length_nil]; omega)
  simpa using s2

theorem length_triL (w : UInt64) (k : Nat) (u : List UInt8) : (triL w k u).length ≤ u.length := by
  induction u generalizing w k with
  | nil => exact Nat.le_refl _
  | cons z u ih =>
    have one : ∀ (k : Nat) (x : UInt64), (if 2 ≤ k then [x] else []).length ≤ 1 := by intro k x; split <;> simp
    unfold triL
    split
    · have := ih (roll w z.toUInt64) (k + 1); have := one k (roll w z.toUInt64)
      simp only [List.length_append, List.length_cons]; omega
    · split
      · have := ih (roll w (decChar z (u.getD 0 0) (u.getD 1 0) (u.getD 2 0)).val.toUInt64) (k + 1)
        have := one k (roll w (decChar z (u.getD 0 0) (u.getD 1 0) (u.getD 2 0)).val.toUInt64)
        simp only [List.length_append, List.length_cons]; omega
      · have := ih w k; simp only [List.length_cons]; omega

/-- O rascunho sai limpo, sejam quais forem os bytes. -/
theorem padRun_zero {A : Acc} {a b : ByteArray} {p pe q qe : USize} (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (hp : p.toNat ≤ pe.toNat)
    (hq : q.toNat ≤ qe.toNat) (h : pe - p ≤ 4096 ∧ qe - q ≤ 4096) {t : Pad} (ht : t.Zero) : (padRun A a b p pe q qe ha hb t).Zero := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hp), k4096] at h1
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hq), k4096] at h2
  have l1 := length_triL 0 0 (bs a p.toNat pe.toNat)
  have l2 := length_triL 0 0 (bs b q.toNat qe.toNat)
  rw [length_bs ha] at l1
  rw [length_bs hb] at l2
  unfold padRun
  simp only [triFold_eq]
  exact (finish_ok (A := A) (foldB_ok _ (foldA_ok _ (start_ok ht A) (by simp only [List.length_nil]; omega)) (by simp only [List.length_nil]; omega))).1

theorem small_len {d : ByteArray} {p e : USize} {l : List Char} (h : Span d p e l) (k : e - p ≤ 4096) : l.length ≤ 4096 := by
  have k := USize.le_iff_toNat_le.mp k
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h.le), k4096] at k
  exact Nat.le_trans h.length_le k

@[inline] def Pad.put3 (t : Pad) (v : Nat × Nat × Nat) : Pad :=
  ((t.wr 24578 (by rw [k2]; decide) (UInt64.ofNat v.1)).wr 24579 (by rw [k3]; decide) (UInt64.ofNat v.2.2)).wr 24580 (by rw [k4]; decide) (UInt64.ofNat v.2.1)

theorem Pad.at_put3 (t : Pad) (v : Nat × Nat × Nat) (i : Nat) : (t.put3 v).at i =
    if 24580 = i then UInt64.ofNat v.2.1 else if 24579 = i then UInt64.ofNat v.2.2 else if 24578 = i then UInt64.ofNat v.1 else t.at i := by
  unfold put3; simp only [Pad.at_wr, k2, k3, k4]

theorem Pad.Zero.put3 {t : Pad} (z : t.Zero) (v : Nat × Nat × Nat) : (t.put3 v).Zero := by
  have key : ∀ i, i < 24578 → (t.put3 v).at i = t.at i := fun i hi => by
    rw [Pad.at_put3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨fun k hk => by rw [key _ (by omega)]; exact z.ha k hk, fun k hk => by rw [key _ (by omega)]; exact z.hb k hk,
    by rw [key _ (by decide)]; exact z.na, by rw [key _ (by decide)]; exact z.nb⟩

/-- Guarda três contagens num rascunho limpo. -/
@[inline] def ZPad.put (t : ZPad) (v : Nat × Nat × Nat) : ZPad :=
  ⟨(Pad.put3 ⟨t.1, t.2.1⟩ v).1, (Pad.put3 ..).2, Pad.Zero.put3 t.2.2 v⟩

theorem ZPad.out_put {β : Type} (t : ZPad) (v : Nat × Nat × Nat) (f : UInt64 → UInt64 → UInt64 → β) :
    ZPad.out (ZPad.put t v) f = f (UInt64.ofNat v.1) (UInt64.ofNat v.2.1) (UInt64.ofNat v.2.2) := by
  unfold out put
  simp only [Pad.rd_eq, k2, k3, k4]
  show f ((Pad.put3 _ v).at 24578) ((Pad.put3 _ v).at 24580) ((Pad.put3 _ v).at 24579) = _
  simp only [Pad.at_put3]; rfl

/-- As três contagens de uma linha: no rascunho, ou pondo os trigramas em ordem se um dos textos passa de 4096 bytes. -/
@[inline] def measure {V : List Char → List Char → Nat × Nat × Nat} (M : Measure V) (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size)
    (hb : qe.toNat ≤ b.size) (hp : p.toNat ≤ pe.toNat) (hq : q.toNat ≤ qe.toNat) (t : ZPad) : ZPad :=
  if h : pe - p ≤ 4096 ∧ qe - q ≤ 4096 then
    ⟨(padRun M.acc a b p pe q qe ha hb ⟨t.1, t.2.1⟩).1, (padRun ..).2, padRun_zero ha hb hp hq h t.2.2⟩
  else ZPad.put t (M.slow (triSorted a p pe ha) (triSorted b q qe hb))

theorem measure_ok {V : List Char → List Char → Nat × Nat × Nat} (M : Measure V) {a b : ByteArray} {p pe q qe : USize} {l m : List Char}
    (ha : Span a p pe l) (hb : Span b q qe m) (hp hq) (t : ZPad) {β : Type} (f : UInt64 → UInt64 → UInt64 → β) :
    (measure M a b p pe q qe ha.size hb.size hp hq t).out f = f (UInt64.ofNat (V l m).1) (UInt64.ofNat (V l m).2.1) (UInt64.ofNat (V l m).2.2) := by
  unfold measure
  split
  · rename_i h
    obtain ⟨_, h1, h2, h3⟩ := padRun_ok (A := M.acc) ha hb (small_len ha h.1) (small_len hb h.2) t.2.2
    obtain ⟨e1, e2, e3⟩ := M.ok l m (small_len ha h.1) (small_len hb h.2)
    unfold ZPad.out
    simp only [Pad.rd_eq, k2, k3, k4, h1, h2, h3, e1, e2, e3]
  · rw [ZPad.out_put, M.slowOk (triSorted_ok ha) (triSorted_ok hb)]

/-! ### As contagens do cosseno -/

theorem sum64 (u : List UInt64) : Acc.sumA (fun c => c + c + 1) u = UInt64.ofNat (dotL u u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have e : dotL (x :: u) (x :: u) = dotL u u + (u.count x + u.count x + 1) := by
      have k : ∀ v : List UInt64, dotL (x :: u) v = v.count x + dotL u v := fun v => by simp [dotL]
      rw [k, dot_comm u, k, List.count_cons_self]; omega
    rw [e, UInt64.ofNat_add, ← ih, UInt64.ofNat_add, UInt64.ofNat_add]; rfl

theorem sum64ab (u v : List UInt64) : Acc.sumAB (fun _ c => c) u v = UInt64.ofNat (dotL v u) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    have e : dotL (x :: v) u = dotL v u + u.count x := by simp [dotL, Nat.add_comm]
    rw [e, UInt64.ofNat_add, ← ih]; rfl

theorem dotL_64 (l m : List Char) : dotL (codes64 l).reverse (codes64 m).reverse = dot l m := by
  rw [← dotL_codes, ← codes64_eq, ← codes64_eq, dot_map _ _ _ fun _ _ _ _ => UInt64.toNat_inj.mp]
  exact dotL_perm (List.reverse_perm _) (List.reverse_perm _)

def cosCounts (l m : List Char) : Nat × Nat × Nat := (dot l l, dot l m, dot m m)

@[inline] def cosMeasure : Measure cosCounts where
  acc := ⟨fun c => c + c + 1, fun c => c + c + 1, fun _ c => c⟩
  slow a b := let d := dots a b; (d.aa, d.ab, d.bb)
  slowOk ha hb := by simp only [dots_ok ha hb]; rfl
  ok l m _ _ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [sum64, dotL_64]; rfl
    · rw [sum64ab, dot_comm, dotL_64]; rfl
    · rw [sum64, dotL_64]; rfl

/-! ### As contagens do Jaccard -/

theorem card_cons {α : Type} [BEq α] [LawfulBEq α] (x : α) (u : List α) : card (x :: u) = card u + if x ∈ u then 0 else 1 := by
  unfold card
  split
  · rename_i h
    apply Nat.le_antisymm
    · exact nodup_length_le (nodup_dups _) fun y hy => by
        rw [List.mem_eraseDups] at hy ⊢
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · exact hy
    · exact nodup_length_le (nodup_dups _) fun y hy => by
        rw [List.mem_eraseDups] at hy ⊢; exact List.mem_cons_of_mem _ hy
  · rename_i h
    rw [← List.length_cons (a := x)]
    apply Nat.le_antisymm
    · exact nodup_length_le (nodup_dups _) fun y hy => by simpa using hy
    · exact nodup_length_le (List.nodup_cons.mpr ⟨by simpa using h, nodup_dups u⟩) fun y hy => by simpa using hy

theorem count_zero {u : List UInt64} (x : UInt64) (h : u.length ≤ 4096) : (UInt64.ofNat (u.count x) == 0) = decide (x ∉ u) := by
  have := List.count_le_length (a := x) (l := u)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← List.count_eq_zero, ← UInt64.toNat_inj, ofNat_toNat (by omega)]; rfl

theorem sumCard (u : List UInt64) (h : u.length ≤ 4096) : Acc.sumA (fun c => if c == 0 then 1 else 0) u = UInt64.ofNat (card u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [List.length_cons] at h
    rw [card_cons, UInt64.ofNat_add, ← ih (by omega)]
    simp only [Acc.sumA, count_zero x (show u.length ≤ 4096 by omega), decide_eq_true_eq]
    by_cases e : x ∈ u <;> simp [e]

theorem sumCommon (u v : List UInt64) (hu : u.length ≤ 4096) (hv : v.length ≤ 4096) :
    Acc.sumAB (fun c d => if c == 0 && d != 0 then 1 else 0) u v = UInt64.ofNat (common v u) := by
  rw [card_filter]
  induction v with
  | nil => rfl
  | cons x v ih =>
    simp only [List.length_cons] at hv
    have e1 : Acc.sumAB (fun c d => if c == 0 && d != 0 then 1 else 0) u (x :: v) =
        Acc.sumAB (fun c d => if c == 0 && d != 0 then 1 else 0) u v + if x ∉ v ∧ x ∈ u then 1 else 0 := by
      rw [Acc.sumAB, bne, count_zero x (show v.length ≤ 4096 by omega), count_zero x hu]
      congr 1
      by_cases e : x ∈ u <;> by_cases e' : x ∈ v <;> simp [e, e']
    rw [e1, ih (by omega)]
    by_cases e : x ∈ u
    · rw [List.filter_cons_of_pos (by simpa using e), card_cons, UInt64.ofNat_add]
      by_cases e' : x ∈ v <;> simp [e, e']
    · rw [List.filter_cons_of_neg (by simpa using e)]; simp [e]

theorem mem_codes64 (l : List Char) (y : UInt64) : y ∈ (codes64 l).reverse ↔ ∃ g ∈ trigrams l, UInt64.ofNat (triCode g) = y := by
  have e : codes64 l = (triCodes l).map UInt64.ofNat := by rw [← codes64_eq, List.map_map]; simp [Function.comp_def]
  rw [List.mem_reverse, e, triCodes, List.map_map]; exact List.mem_map

theorem codes_inj64 (l m : List Char) : ∀ x ∈ trigrams l, ∀ y ∈ trigrams m, UInt64.ofNat (triCode x) = UInt64.ofNat (triCode y) → x = y := by
  intro x hx y hy e
  have h1 := triCode_lt x; have h2 := triCode_lt y
  have := congrArg UInt64.toNat e
  rw [ofNat_toNat (by omega), ofNat_toNat (by omega)] at this
  exact triCodes_inj l m x hx y hy this

def jaccCounts (l m : List Char) : Nat × Nat × Nat := (card (trigrams l), common (trigrams l) (trigrams m), card (trigrams m))

@[inline] def jaccMeasure : Measure jaccCounts where
  acc := ⟨fun c => if c == 0 then 1 else 0, fun c => if c == 0 then 1 else 0, fun c d => if c == 0 && d != 0 then 1 else 0⟩
  slow a b := ((shares a a).1, (shares a b).1, (shares b b).1)
  slowOk ha hb := by simp only [shares_ok ha hb, shares_ok ha ha, shares_ok hb hb, jaccParts, common_self]; rfl
  ok l m hl hm := by
    have h1 := codes64_length l; have h2 := codes64_length m
    have c1 : ∀ l, card (codes64 l).reverse = card (trigrams l) := fun l => card_congr _ _ _ (codes_inj64 l l) (mem_codes64 l)
    refine ⟨?_, ?_, ?_⟩
    · rw [sumCard _ (by rw [List.length_reverse]; omega), c1]; rfl
    · rw [sumCommon _ _ (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega), common_comm,
        common_congr _ (codes_inj64 l l) (codes_inj64 l m) (mem_codes64 l) (mem_codes64 m)]; rfl
    · rw [sumCard _ (by rw [List.length_reverse]; omega), c1]; rfl

/-! ## Sobre `String` -/

/-- O cosseno, em `Float`: `dot a b / √(dot a a · dot b b)`. `none` se um dos textos tem menos de 3 caracteres. -/
def cosValue (a b : List Char) : Option Float :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (toF (dot a b) / (toF (dot a a) * toF (dot b b)).sqrt)

/-- O Jaccard, em `Float`. `none` se um dos textos tem menos de 3 caracteres. -/
def jaccValue (a b : List Char) : Option Float :=
  if trigrams a = [] ∨ trigrams b = [] then none else some (toF (jaccParts a b).1 / toF (jaccParts a b).2)

/-- Uma função dos trigramas em ordem, sobre `String`. `none` se um dos textos tem menos de 3 caracteres. -/
@[inline] def ofTri {β : Type} (f : Array Nat → Array Nat → β) (x y : String) : Option β :=
  let l := x.toList
  let m := y.toList
  if 3 ≤ l.length ∧ 3 ≤ m.length then some (f (triSlow l) (triSlow m)) else none

theorem ofTri_eq {β : Type} {f : Array Nat → Array Nat → β} {g : List Char → List Char → β} (h : ∀ {a b l m}, TriOk a l → TriOk b m → f a b = g l m) (x y : String) :
    ofTri f x y = if trigrams x.toList = [] ∨ trigrams y.toList = [] then none else some (g x.toList y.toList) := by
  unfold ofTri
  simp only [h (triSlow_ok _) (triSlow_ok _), trigrams_nil]
  split <;> split <;> first | rfl | omega

/-- `d[p, e)` tem pelo menos 3 caracteres? -/
@[inline] def three (d : ByteArray) (p e : USize) (he : e.toNat ≤ d.size) : Bool := advU d p e he 2 != e

theorem three_ok {d : ByteArray} {p e : USize} {l : List Char} (s : Span d p e l) : three d p e s.size = decide (3 ≤ l.length) := by
  obtain ⟨h1, h2, h3⟩ := advU_spec d p e s.size 2 s.le
  have sp : Span d (advU d p e s.size 2) e (l.drop 2) := ⟨h2, s.size, by rw [h3, ← s.enc, advL_enc]⟩
  have := sp.nil_iff
  rw [List.drop_eq_nil_iff] at this
  unfold three
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, this]; omega

@[inline] def threeRow : PairRow Bool (fun l m => decide (3 ≤ l.length ∧ 3 ≤ m.length)) where
  run a b _ p pe q qe ha hb := three a p pe ha.size && three b q qe hb.size
  ok ha hb hl hm := by rw [three_ok hl, three_ok hm]; simp

/-- O que falta para ler das três contagens o valor da função: `fin`, que concorda com `g` enquanto elas cabem em 64 bits. -/
structure Final (v : DType) (V : List Char → List Char → Nat × Nat × Nat) (g : List Char → List Char → v.Val) where
  fin : UInt64 → UInt64 → UInt64 → v.Val
  finOk : ∀ l m, l.length < 2 ^ 30 → m.length < 2 ^ 30 → fin (UInt64.ofNat (V l m).1) (UInt64.ofNat (V l m).2.1) (UInt64.ofNat (V l m).2.2) = g l m
  dec : UInt64 → v.Val
  enc : v.Val → UInt64
  dec_enc : ∀ x, dec (enc x) = x

@[inline] def Measure.row {v : DType} {V : List Char → List Char → Nat × Nat × Nat} {g : List Char → List Char → v.Val} (M : Measure V) (N : Final v V g) :
    PairScratch v g where
  Clean t := ∃ h : t.size = 24581 * 8, Pad.Zero ⟨t, h⟩
  init := ⟨pad0.1, pad0.2, pad0_zero⟩
  run a b _ p pe q qe ha hb t := measure M a b p pe q qe ha.size hb.size ha.le hb.le t
  out t := N.enc (ZPad.out t N.fin)
  dec := N.dec
  enc := N.enc
  dec_enc := N.dec_enc
  ok ha hb t hl hm := by
    have h1 := hl.length_le; have h2 := hm.length_le
    have s1 := ha.small; have s2 := hb.small; have z1 := hl.size; have z2 := hm.size
    rw [N.dec_enc, measure_ok M hl hm, N.finOk _ _ (by omega) (by omega)]

/-- Uma função das contagens, por coluna; `f` é a mesma, dos trigramas em ordem. -/
@[inline] def triKern {v : DType} {V : List Char → List Char → Nat × Nat × Nat} {f : Array Nat → Array Nat → v.Val} {g : List Char → List Char → v.Val}
    (M : Measure V) (N : Final v V g) (h : ∀ {a b l m}, TriOk a l → TriOk b m → f a b = g l m) : Kern2 (t := .utf8) (u := .utf8) (v := v) (ofTri f) :=
  .pairOpt (threeRow.col (v := .bool) _ fun _ _ => rfl) ((M.row N).col (fun x y => f (triSlow x.toList) (triSlow y.toList)) fun x y => h (triSlow_ok _) (triSlow_ok _))
    (ofTri f) fun x y => by
      unfold ofTri
      simp only [h (triSlow_ok _) (triSlow_ok _), decide_eq_true_eq]

theorem counts_lt {l m : List Char} (hl : l.length < 2 ^ 30) (hm : m.length < 2 ^ 30) : dot l m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (dot_le l m) (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt hm)) (by decide))

theorem card_lt {l : List Char} (hl : l.length < 2 ^ 30) : card (trigrams l) < 2 ^ 62 := by
  have := nodup_length_le (nodup_dups (trigrams l)) fun x hx => List.mem_eraseDups.mp hx
  rw [trigrams_length] at this
  unfold card; omega

theorem bool_word (b : Bool) : ((if b then 1 else 0 : UInt64) != 0) = b := by cases b <;> rfl

@[inline] def cosNum (a b : Array Nat) : Float := let d := dots a b; toF d.ab / (toF d.aa * toF d.bb).sqrt
@[inline] def jaccNum (a b : Array Nat) : Float := let d := shares a b; toF d.1 / toF d.2
@[inline] def cosTest (p q : Nat) (a b : Array Nat) : Bool := let d := dots a b; decide (p ^ 2 * (d.aa * d.bb) ≤ d.ab ^ 2 * q ^ 2)
@[inline] def jaccTest (p q : Nat) (a b : Array Nat) : Bool := let d := shares a b; decide (p * d.2 ≤ d.1 * q)

theorem cosNum_ok {a b l m} (ha : TriOk a l) (hb : TriOk b m) : cosNum a b = toF (dot l m) / (toF (dot l l) * toF (dot m m)).sqrt := by
  unfold cosNum; rw [dots_ok ha hb]
theorem jaccNum_ok {a b l m} (ha : TriOk a l) (hb : TriOk b m) : jaccNum a b = toF (jaccParts l m).1 / toF (jaccParts l m).2 := by
  unfold jaccNum; rw [shares_ok ha hb]
theorem cosTest_ok (p q : Nat) {a b l m} (ha : TriOk a l) (hb : TriOk b m) : cosTest p q a b = decide (p ^ 2 * (dot l l * dot m m) ≤ dot l m ^ 2 * q ^ 2) := by
  unfold cosTest; rw [dots_ok ha hb]
theorem jaccTest_ok (p q : Nat) {a b l m} (ha : TriOk a l) (hb : TriOk b m) : jaccTest p q a b = decide (p * (jaccParts l m).2 ≤ (jaccParts l m).1 * q) := by
  unfold jaccTest; rw [shares_ok ha hb]

@[inline] def cosFinal : Final .float64 cosCounts (fun l m => toF (dot l m) / (toF (dot l l) * toF (dot m m)).sqrt) where
  fin a c b := c.toFloat / (a.toFloat * b.toFloat).sqrt
  finOk l m hl hm := by rw [toF_eq (counts_lt hl hm), toF_eq (counts_lt hl hl), toF_eq (counts_lt hm hm)]; rfl
  dec := Float.ofBits
  enc := Float.toBits
  dec_enc := float_bits

/-- `P · (a · b) ≤ c² · Q`, em 64 bits quando os números são pequenos. `s` diz que `P` e `Q` têm até 24 bits; `pw` e `qw` são os dois em
64 bits. -/
@[inline] def leW (P Q : Nat) (pw qw : UInt64) (s : Bool) (a b c d : UInt64) : Bool :=
  if s && a < 0x100000 && b < 0x100000 && c < 0x100000 && d < 0x100000 then decide (pw * (a * b) ≤ c * d * qw)
  else decide (P * (a.toNat * b.toNat) ≤ c.toNat * d.toNat * Q)

@[inline] def small24 (P Q : Nat) : Bool := decide (P < 2 ^ 24 ∧ Q < 2 ^ 24)

theorem leW_ok (P Q : Nat) (a b c d : UInt64) :
    leW P Q (UInt64.ofNat P) (UInt64.ofNat Q) (small24 P Q) a b c d = decide (P * (a.toNat * b.toNat) ≤ c.toNat * d.toNat * Q) := by
  unfold leW small24
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hP, hQ⟩, ha⟩, hb⟩, hc⟩, hd⟩ := h
    have ha : a.toNat < 2 ^ 20 := UInt64.lt_iff_toNat_lt.mp ha
    have hb : b.toNat < 2 ^ 20 := UInt64.lt_iff_toNat_lt.mp hb
    have hc : c.toNat < 2 ^ 20 := UInt64.lt_iff_toNat_lt.mp hc
    have hd : d.toNat < 2 ^ 20 := UInt64.lt_iff_toNat_lt.mp hd
    have m : ∀ {x y A B : Nat}, x < A → y < B → 0 < B → x * y < A * B := fun h1 h2 h3 => Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt h2) h3
    have h1 := m ha hb (by decide)
    have h2 := m hc hd (by decide)
    have h3 := m hP h1 (by decide)
    have h4 := m h2 hQ (by decide)
    rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.toNat_mul, UInt64.toNat_mul a b, UInt64.toNat_mul _ (UInt64.ofNat Q), UInt64.toNat_mul c d,
      ofNat_toNat (show P < 2 ^ 64 by omega), ofNat_toNat (show Q < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a.toNat * b.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.toNat * d.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show P * (a.toNat * b.toNat) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.toNat * d.toNat * Q < 2 ^ 64 by omega)]
  · rfl

@[inline] def cosTestFinal (p q P Q : Nat) (pw qw : UInt64) (s : Bool) (h : P = p ^ 2 ∧ Q = q ^ 2 ∧ pw = UInt64.ofNat P ∧ qw = UInt64.ofNat Q ∧ s = small24 P Q) :
    Final .bool cosCounts (fun l m => decide (p ^ 2 * (dot l l * dot m m) ≤ dot l m ^ 2 * q ^ 2)) where
  fin a c b := leW P Q pw qw s a b c c
  finOk l m hl hm := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [leW_ok]
    simp only [cosCounts, ofNat_toNat (counts_lt hl hm), ofNat_toNat (counts_lt hl hl), ofNat_toNat (counts_lt hm hm)]
    rw [Nat.pow_two (dot l m)]
  dec := (· != 0)
  enc b := if b then 1 else 0
  dec_enc := bool_word

theorem jacc_union {l m : List Char} (hl : l.length < 2 ^ 30) (hm : m.length < 2 ^ 30) :
    UInt64.ofNat (card (trigrams l)) + UInt64.ofNat (card (trigrams m)) - UInt64.ofNat (common (trigrams l) (trigrams m)) = UInt64.ofNat (jaccParts l m).2 ∧
      (jaccParts l m).1 < 2 ^ 64 ∧ (jaccParts l m).2 < 2 ^ 64 := by
  have h1 := card_lt hl; have h2 := card_lt hm
  have h3 := common_le (trigrams l) (trigrams m)
  refine ⟨?_, by simp only [jaccParts]; omega, by simp only [jaccParts]; omega⟩
  apply UInt64.toNat_inj.mp
  rw [← UInt64.ofNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega),
    ofNat_toNat (by omega), ofNat_toNat (by omega), ofNat_toNat (by simp only [jaccParts]; omega)]
  rfl

@[inline] def jaccFinal : Final .float64 jaccCounts (fun l m => toF (jaccParts l m).1 / toF (jaccParts l m).2) where
  fin a c b := c.toFloat / (a + b - c).toFloat
  finOk l m hl hm := by
    obtain ⟨h1, h2, h3⟩ := jacc_union hl hm
    simp only [jaccCounts]
    rw [h1, toF_eq h2, toF_eq h3]; rfl
  dec := Float.ofBits
  enc := Float.toBits
  dec_enc := float_bits

@[inline] def jaccTestFinal (p q : Nat) (pw qw : UInt64) (s : Bool) (h : pw = UInt64.ofNat p ∧ qw = UInt64.ofNat q ∧ s = small24 p q) :
    Final .bool jaccCounts (fun l m => decide (p * (jaccParts l m).2 ≤ (jaccParts l m).1 * q)) where
  fin a c b := leW p q pw qw s (a + b - c) 1 c 1
  finOk l m hl hm := by
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := jacc_union hl hm
    have h4 : (UInt64.ofNat (jaccCounts l m).1 + UInt64.ofNat (jaccCounts l m).2.2 - UInt64.ofNat (jaccCounts l m).2.1).toNat = (jaccParts l m).2 :=
      (congrArg UInt64.toNat h1).trans (ofNat_toNat h3)
    have h5 : (UInt64.ofNat (jaccCounts l m).2.1).toNat = (jaccParts l m).1 := ofNat_toNat h2
    rw [leW_ok, decide_eq_decide, h4, h5, show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one, Nat.mul_one]
  dec := (· != 0)
  enc b := if b then 1 else 0
  dec_enc := bool_word

/-- Cosseno dos trigramas, entre 0 e 1. `none` se um dos textos tem menos de 3 caracteres. -/
def cosine (x y : String) : Option Float := ofTri cosNum x y
theorem cosine_spec (x y : String) : cosine x y = cosValue x.toList y.toList := ofTri_eq cosNum_ok x y

/-- `cosseno ≥ p / q`, só com inteiros. -/
def cosineAtLeast (p q : Nat) (x y : String) : Option Bool := ofTri (cosTest p q) x y
/-- **Especificação de `cosineAtLeast`**. -/
theorem cosineAtLeast_spec (p q : Nat) (x y : String) : cosineAtLeast p q x y = cosGe p q x.toList y.toList := ofTri_eq (cosTest_ok p q) x y

/-- Jaccard dos trigramas distintos, entre 0 e 1. `none` se um dos textos tem menos de 3 caracteres. -/
def jaccard (x y : String) : Option Float := ofTri jaccNum x y
theorem jaccard_spec (x y : String) : jaccard x y = jaccValue x.toList y.toList := ofTri_eq jaccNum_ok x y

/-- `jaccard ≥ p / q`, só com inteiros. -/
def jaccardAtLeast (p q : Nat) (x y : String) : Option Bool := ofTri (jaccTest p q) x y
/-- **Especificação de `jaccardAtLeast`**. -/
theorem jaccardAtLeast_spec (p q : Nat) (x y : String) : jaccardAtLeast p q x y = jaccGe p q x.toList y.toList := ofTri_eq (jaccTest_ok p q) x y

def cosineK : Kern2 (t := .utf8) (u := .utf8) (v := .float64) cosine := triKern cosMeasure cosFinal cosNum_ok
def cosineAtLeastK (p q : Nat) : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (cosineAtLeast p q) :=
  let P := p ^ 2
  let Q := q ^ 2
  let pw := UInt64.ofNat P
  let qw := UInt64.ofNat Q
  let s := small24 P Q
  triKern cosMeasure (cosTestFinal p q P Q pw qw s ⟨rfl, rfl, rfl, rfl, rfl⟩) (cosTest_ok p q)
def jaccardK : Kern2 (t := .utf8) (u := .utf8) (v := .float64) jaccard := triKern jaccMeasure jaccFinal jaccNum_ok
def jaccardAtLeastK (p q : Nat) : Kern2 (t := .utf8) (u := .utf8) (v := .bool) (jaccardAtLeast p q) :=
  let pw := UInt64.ofNat p
  let qw := UInt64.ofNat q
  let s := small24 p q
  triKern jaccMeasure (jaccTestFinal p q pw qw s ⟨rfl, rfl, rfl⟩) (jaccTest_ok p q)

#guard cosineAtLeast 1 1 "aaaa" "aaaaa" = some true
#guard cosineAtLeast 1 2 "ab" "abc" = none
#guard cosineAtLeast 2 3 "abcd" "abce" = some false
#guard cosineAtLeast 1 2 "abcd" "abce" = some true
#guard jaccardAtLeast 1 3 "abcd" "bcde" = some true
#guard jaccardAtLeast 34 100 "abcd" "bcde" = some false

end Text
end Tabulean
