import Tabulean.Guarantees.World

/-! # The engine for several tables

Tries each small number of rows per table. When the links between the tables have no cycle, the numbers of `World` are
enough, and "nothing found" is a proof. -/

namespace Tabulean.Guarantees

variable {k : Nat} {Δ : Fin k → Schema} {b : Fin k}

/-! ## Rows of several tables, side by side -/

def pack : (L : List (Any Δ)) → Row (Joint Δ (L.map (·.1)))
  | [] => ()
  | x :: L => Row.append x.2 (pack L)

theorem worldOf_pack (L : List (Any Δ)) (i : Fin k) :
    worldOf _ (pack L) i = L.flatMap fun x => if h : x.1 = i then [h ▸ x.2] else [] := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    refine (worldOf_cons (j := x.1) (l := L.map (·.1)) (pack (x :: L)) i).trans ?_
    rw [List.flatMap_cons]
    congr 1
    · split
      · next h => subst h; exact congrArg (fun r => [r]) (splitL_append _ _)
      · rfl
    · exact (congrArg (worldOf (L.map (·.1)) · i) (splitR_append x.2 (pack L))).trans ih

/-- The rows of these tables. -/
def rowsOf (V : World Δ) (is : List (Fin k)) : List (Any Δ) := is.flatMap fun i => (V i).map (⟨i, ·⟩)

theorem rowsOf_at (V : World Δ) {is : List (Fin k)} (hn : is.Nodup) (i : Fin k) :
    ((rowsOf V is).flatMap fun x => if h : x.1 = i then [h ▸ x.2] else []) = if i ∈ is then V i else [] := by
  have one : ∀ j, (((V j).map fun r => (⟨j, r⟩ : Any Δ)).flatMap fun x => if h : x.1 = i then [h ▸ x.2] else []) = if h : j = i then V i else [] := by
    intro j
    by_cases h : j = i
    · subst h
      simp only [dite_true, List.flatMap_map]
      induction V j with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons, ih]; rfl
    · simp only [h, dite_false, List.flatMap_map]
      induction V j with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  induction is with
  | nil => rfl
  | cons j is ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    have := ih hn
    unfold rowsOf at this ⊢
    rw [List.flatMap_cons, List.flatMap_append, one, this]
    by_cases h : j = i
    · subst h; simp [hj]
    · have h' : ¬ i = j := fun e => h e.symm
      simp [h, h']

/-- Each way to have at most `N.count i` rows of each table `i`. -/
def layouts (N : List (Fin k)) : List (Fin k) → List (List (Fin k))
  | [] => [[]]
  | i :: is => (List.range (N.count i + 1)).flatMap fun n => (layouts N is).map (List.replicate n i ++ ·)

theorem mem_layouts {N : List (Fin k)} {V : World Δ} {is : List (Fin k)} (h : ∀ i ∈ is, (V i).length ≤ N.count i) :
    (rowsOf V is).map (·.1) ∈ layouts N is := by
  induction is with
  | nil => exact List.mem_singleton.mpr rfl
  | cons i is ih =>
    refine List.mem_flatMap.mpr ⟨(V i).length, List.mem_range.mpr (Nat.lt_succ_of_le (h i List.mem_cons_self)), List.mem_map.mpr ⟨_, ih fun j hj => h j (List.mem_cons_of_mem _ hj), ?_⟩⟩
    simp [rowsOf, List.map_append, Function.comp_def, List.map_const']

theorem Cond.eval_perm {w w' : World Δ} (h : ∀ i, (w i).Perm (w' i)) (r : Row (Δ b)) (c : Cond Δ b) : c.eval w r = c.eval w' r := by
  induction c with
  | row => rfl
  | atLeast n i A e => simp only [eval, (h i).countP_eq]
  | and p q hp hq | or p q hp hq => simp only [eval, hp, hq]
  | not p hp => simp only [eval, hp]

/-! ## The search -/

/-- The counts that the assumptions about table `i` need. -/
def countsAbout (as : List ((b : Fin k) × Cond Δ b)) (i : Fin k) : List (Count Δ i) :=
  as.flatMap fun a => if h : a.1 = i then h ▸ a.2.needed true else []

theorem mem_countsAbout {as : List ((b : Fin k) × Cond Δ b)} {a : (b : Fin k) × Cond Δ b} (ha : a ∈ as) {g : Count Δ a.1} (hg : g ∈ a.2.needed true) :
    g ∈ countsAbout as a.1 := List.mem_flatMap.mpr ⟨a, ha, by simpa using hg⟩

/-- The tables of the rows that may be needed, besides the first row. -/
def enough (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) : Option (List (Fin k)) :=
  levels (fun i => merge (countsAbout as i)) k
    (needs (merge (countsAbout as b ++ (must.flatMap (·.needed true) ++ no.flatMap (·.needed false)))))

/-- **A few rows are enough**: the same row, with some of the rows of the other tables, meets the same conditions, and no new one of `no`. -/
theorem enough_ok {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {N : List (Fin k)} (hN : enough as must no = some N)
    {w : World Δ} (m : MeetsAll as w) {r : Row (Δ b)} (hr : r ∈ w b) :
    ∃ l ∈ layouts N (List.finRange k), ∃ R : Row (Joint Δ (b :: l)), MeetsAll as (worldOf _ R) ∧
      (∀ c ∈ must, c.holds w r = true → c.holds (worldOf _ R) (Slot.here.get R) = true) ∧
      ∀ c ∈ no, c.holds (worldOf _ R) (Slot.here.get R) = true → c.holds w r = true := by
  -- the rows that are needed
  let w0 : World Δ := fun i => if h : b = i then [h ▸ r] else []
  have p0 : Part w0 w := by
    intro i; simp only [w0]; split
    · next h => subst h; exact List.singleton_sublist.mpr hr
    · exact List.nil_sublist _
  obtain ⟨w1, new, g, e, s1⟩ := grow_all p0 (merge (countsAbout as b ++ (must.flatMap (·.needed true) ++ no.flatMap (·.needed false)))) r
  have sb : Settled (merge (countsAbout as b)) w w1 r :=
    settled_of_merge fun y hy => settled_merge s1 y (List.mem_append.mpr (.inl hy))
  obtain ⟨u, q1, q2, q3, q4, q5⟩ := grow_levels (fun i => merge (countsAbout as i)) (D := new.map (·.1)) (N := N) (by rw [e]; exact hN) g.part new rfl fun i x hx => by
    rcases g.mem i x hx with hx | hx
    · simp only [w0] at hx; split at hx
      · next h => subst h; cases List.mem_singleton.mp hx; exact .inl sb
      · cases hx
    · exact .inr hx
  have hru : r ∈ u b := ((g.up b).trans (q1 b)).subset (by simp [w0])
  obtain ⟨s, t, hst⟩ := List.append_of_mem hru
  -- the same rows, with `r` first
  let V : World Δ := fun i => if h : b = i then h ▸ (s ++ t) else u i
  let L := rowsOf V (List.finRange k)
  have hp : ∀ i, (worldOf _ (pack (⟨b, r⟩ :: L)) i).Perm (u i) := by
    intro i
    rw [worldOf_pack, List.flatMap_cons, rowsOf_at V (List.nodup_finRange k) i, ite_eq_left (List.mem_finRange i)]
    by_cases h : b = i
    · subst h
      simp only [dite_true, V, hst]
      exact (List.perm_middle (l₁ := s) (l₂ := t) (a := r)).symm
    · simp [h, V]
  have hsize : ∀ i ∈ List.finRange k, (V i).length ≤ N.count i := by
    intro i _
    have h1 := q3 i; have h2 := q4 i; have h3 := g.size i
    by_cases h : b = i
    · subst h
      have : (w0 b).length = 1 := by simp [w0]
      have h4 : (u b).length = (s ++ t).length + 1 := by rw [hst]; simp; omega
      simp only [V, dite_true]; omega
    · have : (w0 i).length = 0 := by simp [w0, h]
      simp only [V, h, dite_false]; omega
  have hget : Slot.here.get (pack (⟨b, r⟩ :: L)) = r := splitL_append r (pack L)
  let R : Row (Joint Δ (b :: L.map (·.1))) := pack (⟨b, r⟩ :: L)
  have back : ∀ {i : Fin k} (x : Row (Δ i)) (c : Cond Δ i), c.holds (worldOf _ R) x = c.holds u x := fun x c =>
    congrArg (· == some true) (Cond.eval_perm hp x c)
  have done := fun y hy => (settled_merge s1).mono q1 y (List.mem_append.mpr (.inr hy))
  refine ⟨L.map (·.1), mem_layouts hsize, R, fun a ha x hx => ?_, fun c hc h => ?_, fun c hc h => ?_⟩
  · have hx := (hp a.1).subset hx
    rw [back]
    exact holds_up q2 (fun y hy => settled_merge (q5 a.1 x hx) y (mem_countsAbout ha hy)) (m a ha x ((q2 a.1).subset hx))
  · rw [back, hget]
    exact holds_up q2 (fun y hy => done y (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨c, hc, hy⟩)))) h
  · rw [back, hget] at h
    exact holds_down q2 (fun y hy => done y (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c, hc, hy⟩)))) h

/-- The answer for a question about a row of table `b`. -/
inductive Seen (Δ : Fin k → Schema) (b : Fin k) where
  | none
  | some (w : World Δ) (r : Row (Δ b))
  | unsure

/-- One number of rows per table: the first row, and one for each position of `l`. -/
def seekIn (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) (l : List (Fin k)) : Seen Δ b :=
  match findGap (allOn as (b :: l) ++ must.map (·.on (b :: l) .here)) (no.map (·.on (b :: l) .here)) with
  | .closed => .none
  | .hit R => .some (worldOf _ R) (Slot.here.get R)
  | .maybe _ => .unsure

def seekAll (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) : List (List (Fin k)) → Seen Δ b
  | [] => .none
  | l :: ls => match seekIn as must no l with
    | .none => seekAll as must no ls
    | .some w r => .some w r
    | .unsure => match seekAll as must no ls with
      | .some w r => .some w r
      | _ => .unsure

/-- The most related rows tried at once: the time grows fast with each one. -/
def maxRelated : Nat := 6

/-- The numbers of rows to try, and whether they are enough. With a cycle, or too many of them, only some small ones. -/
def toTry (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) : List (List (Fin k)) × Bool :=
  let sorted (N : List (Fin k)) := (layouts N (List.finRange k)).mergeSort fun l m => l.length ≤ m.length
  let some_ (_ : Unit) := (((sorted ((List.finRange k).flatMap (List.replicate 2 ·))).filter (·.length ≤ 3)).take 40, false)
  match enough as must no with
  | some N => if N.length ≤ maxRelated then (sorted N, true) else some_ ()
  | none => some_ ()

/-- A row of table `b` that meets `must` and none of `no`, in tables that meet the assumptions. -/
def seekWorld (as : List ((b : Fin k) × Cond Δ b)) (must no : List (Cond Δ b)) : Seen Δ b :=
  let T := toTry as must no
  match seekAll as must no T.1 with
  | .none => if T.2 then .none else .unsure
  | x => x

theorem seekIn_none {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {l : List (Fin k)} (h : seekIn as must no l = .none)
    (R : Row (Joint Δ (b :: l))) (m : MeetsAll as (worldOf _ R)) (hm : ∀ c ∈ must, c.holds (worldOf _ R) (Slot.here.get R) = true) :
    ∃ c ∈ no, c.holds (worldOf _ R) (Slot.here.get R) = true := by
  unfold seekIn at h; split at h
  · next e =>
    obtain ⟨c, hc, hr⟩ := findGap_closed e R fun e he => (List.mem_append.mp he).elim (meets_allOn.mpr m e) fun he => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      rw [Cond.holds_on]; exact hm c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨d, hd, by rw [← Cond.holds_on]; exact hr⟩
  · cases h
  · cases h

theorem seekIn_some {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {l : List (Fin k)} {w : World Δ} {r : Row (Δ b)}
    (h : seekIn as must no l = .some w r) :
    MeetsAll as w ∧ r ∈ w b ∧ (∀ c ∈ must, c.holds w r = true) ∧ ∀ c ∈ no, c.holds w r = false := by
  unfold seekIn at h; split at h
  · cases h
  · next R e =>
    cases h
    obtain ⟨m, n⟩ := findGap_hit e
    refine ⟨meets_allOn.mp fun e he => m e (List.mem_append.mpr (.inl he)), ?_, fun c hc => ?_, fun c hc => ?_⟩
    · exact List.mem_map.mpr ⟨.here, by simp [slots], rfl⟩
    · rw [← Cond.holds_on]; exact m _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)))
    · rw [← Cond.holds_on, ← Bool.not_eq_true]; exact fun k => n ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, k⟩
  · cases h

theorem seekAll_none {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {ls : List (List (Fin k))} (h : seekAll as must no ls = .none) :
    ∀ l ∈ ls, seekIn as must no l = .none := by
  induction ls with
  | nil => intro l hl; cases hl
  | cons x ls ih =>
    unfold seekAll at h; split at h
    · next e => exact fun l hl => (List.mem_cons.mp hl).elim (fun k => k ▸ e) (ih h l)
    · cases h
    · split at h <;> cases h

theorem seekAll_some {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {ls : List (List (Fin k))} {w : World Δ} {r : Row (Δ b)}
    (h : seekAll as must no ls = .some w r) : ∃ l, seekIn as must no l = .some w r := by
  induction ls with
  | nil => cases h
  | cons x ls ih =>
    unfold seekAll at h; split at h
    · exact ih h
    · next e => cases h; exact ⟨_, e⟩
    · split at h
      · next e => cases h; exact ih e
      · cases h

theorem seekWorld_some {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} {w : World Δ} {r : Row (Δ b)}
    (h : seekWorld as must no = .some w r) :
    MeetsAll as w ∧ r ∈ w b ∧ (∀ c ∈ must, c.holds w r = true) ∧ ∀ c ∈ no, c.holds w r = false := by
  unfold seekWorld at h; dsimp only at h; split at h
  · split at h <;> cases h
  · obtain ⟨l, h⟩ := seekAll_some h; exact seekIn_some h

theorem toTry_ok {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} (h : (toTry as must no).2 = true) :
    ∃ N, enough as must no = some N ∧ ∀ l ∈ layouts N (List.finRange k), l ∈ (toTry as must no).1 := by
  unfold toTry at h ⊢; dsimp only at h ⊢
  split at h
  · next N e =>
    split at h
    · next hc => refine ⟨N, e, fun l hl => ?_⟩; simp only [hc, ite_true]; exact List.mem_mergeSort.mpr hl
    · cases h
  · cases h

/-- **Nothing found, nothing exists**, in tables of any size. -/
theorem seekWorld_none {as : List ((b : Fin k) × Cond Δ b)} {must no : List (Cond Δ b)} (h : seekWorld as must no = .none)
    {w : World Δ} (m : MeetsAll as w) {r : Row (Δ b)} (hr : r ∈ w b) (hm : ∀ c ∈ must, c.holds w r = true) : ∃ c ∈ no, c.holds w r = true := by
  unfold seekWorld at h; dsimp only at h; split at h
  · next e =>
    split at h
    · next ht =>
      obtain ⟨N, hN, hl⟩ := toTry_ok ht
      obtain ⟨l, hm', R, mR, up, down⟩ := enough_ok hN m hr
      obtain ⟨c, hc, k⟩ := seekIn_none (seekAll_none e l (hl l hm')) R mR fun c hc => up c hc (hm c hc)
      exact ⟨c, hc, down c hc k⟩
    · cases h
  · next hn => exact absurd h hn

end Tabulean.Guarantees
