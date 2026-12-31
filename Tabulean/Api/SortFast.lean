import Tabulean.Api.SortCode
import Tabulean.Compute.Par
import Tabulean.Compute.SortText
import Tabulean.Compute.TextCmp

/-! # As chaves do `sort`

`SortCol` é uma chave já avaliada, com a comparação de duas linhas (`cmp`) e, para várias chaves, `lexCmp`. `ofFn_eq_mergeSort` diz quando uma
sequência de posições é a permutação do `mergeSort`: basta que cada linha venha estritamente antes da seguinte, com a posição original como
desempate. Daí saem o `sort` por radix (`Api/SortPerm.lean`) e o de linhas já em ordem (`Api/SortSkip.lean`). -/

namespace Tabulean

/-! ## Da ordem estrita ao merge sort -/

section Spec
variable {n : Nat}

/-- `i` vem estritamente antes de `j`: pela chave, ou pela posição se as chaves empatam. -/
@[inline] def before (cmp : Fin n → Fin n → Ordering) (i j : Fin n) : Bool :=
  match cmp i j with | .lt => true | .eq => i.val < j.val | .gt => false

theorem before_iff (cmp : Fin n → Fin n → Ordering) (i j : Fin n) :
    before cmp i j = true ↔ cmp i j = .lt ∨ cmp i j = .eq ∧ i.val < j.val := by
  unfold before; cases cmp i j <;> simp

theorem before_trans (cmp : Fin n → Fin n → Ordering) [Std.TransCmp cmp] {i j k : Fin n}
    (h1 : before cmp i j = true) (h2 : before cmp j k = true) : before cmp i k = true := by
  rw [before_iff] at *
  rcases h1 with h1 | ⟨h1, a⟩ <;> rcases h2 with h2 | ⟨h2, b⟩
  · exact .inl (Std.TransCmp.lt_trans h1 h2)
  · exact .inl (Std.TransCmp.lt_of_lt_of_eq h1 h2)
  · exact .inl (Std.TransCmp.lt_of_eq_of_lt h1 h2)
  · exact .inr ⟨Std.TransCmp.eq_trans h1 h2, by omega⟩

/-- **A permutação estável ordenada é única.** -/
theorem ofFn_eq_mergeSort (cmp : Fin n → Fin n → Ordering) [Std.TransCmp cmp] (idx : Fin n → Fin n)
    (h : ∀ j (hj : j + 1 < n), before cmp (idx ⟨j, by omega⟩) (idx ⟨j + 1, hj⟩) = true) :
    List.ofFn idx = (List.finRange n).mergeSort fun i j => cmp i j != .gt := by
  -- ordem total nas posições: a das chaves, com a posição de desempate
  let le : Fin n → Fin n → Bool := fun i j => i == j || before cmp i j
  have hlt : ∀ a b (ha : a < n) (hb : b < n), a < b → before cmp (idx ⟨a, ha⟩) (idx ⟨b, hb⟩) = true := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b
      · subst e; exact h a hb
      · exact before_trans cmp (ih (by omega) (by omega)) (h b hb)
  have hirr : ∀ i, before cmp i i = false := by
    intro i; unfold before; rw [Std.ReflCmp.compare_self (cmp := cmp)]; simp
  have hP : (List.ofFn idx).Pairwise fun i j => before cmp i j = true := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact hlt a b _ _ hab
  have hnd : (List.ofFn idx).Nodup := hP.imp fun {a b} hab e => by subst e; rw [hirr] at hab; cases hab
  have hperm : (List.ofFn idx).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
    intro a
    refine ⟨fun _ => List.mem_finRange a, fun _ => Classical.byContradiction fun hn => ?_⟩
    have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, hnd⟩) (l₂ := List.finRange n)
      (fun x _ => List.mem_finRange x)
    simp at this; omega
  have hswap : ∀ i j, cmp j i = (cmp i j).swap := fun i j => Std.OrientedCmp.eq_swap
  have htot : ∀ i j, (le i j || le j i) = true := by
    intro i j
    show (_ || before cmp i j || (_ || before cmp j i)) = true
    unfold before; rw [hswap i j]
    by_cases e : i = j
    · simp [e]
    · have : i.val ≠ j.val := fun h => e (Fin.ext h)
      cases cmp i j <;> simp <;> omega
  have htr : ∀ i j k, le i j = true → le j k = true → le i k = true := by
    intro i j k h1 h2
    simp only [le, Bool.or_eq_true, beq_iff_eq] at *
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact .inr h1
      · exact .inr (before_trans cmp h1 h2)
  -- o merge sort estável pela chave é o merge sort por essa ordem
  have hst : (List.finRange n).mergeSort (fun i j => cmp i j != .gt) = (List.finRange n).mergeSort le := by
    rw [← List.mergeSort_zipIdx]
    have hz : (List.finRange n).zipIdx = (List.finRange n).map fun i => (i, i.val) := by
      apply List.ext_getElem <;> simp
    rw [hz, ← List.map_mergeSort (r := le), List.map_map]
    · exact List.map_id _
    · intro i _ j _
      show le i j = List.zipIdxLE _ (i, i.val) (j, j.val)
      simp only [List.zipIdxLE, le]
      unfold before; rw [hswap i j]
      by_cases e : i = j
      · subst e; have := Std.ReflCmp.compare_self (cmp := cmp) (a := i); simp [this]
      · have : i.val ≠ j.val := fun h => e (Fin.ext h)
        have e' : (i == j) = false := by simpa using e
        cases cmp i j <;> simp [e'] <;> omega
  rw [hst]
  refine List.Perm.eq_of_pairwise (le := fun i j => le i j = true) ?_ ?_ (List.pairwise_mergeSort htr htot _)
    (hperm.trans (List.mergeSort_perm _ _).symm)
  · intro a b _ _ h1 h2
    simp only [le, Bool.or_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · have := before_trans cmp h1 h2; rw [hirr] at this; cases this
  · exact hP.imp fun h => by simp [le, h]

end Spec

/-! ## Comparação pelas colunas -/

/-- Uma chave já avaliada: coluna, direção e posição dos nulos. -/
structure SortCol (n : Nat) where
  {t : DType}
  col : Column t n
  descending : Bool
  nullsLast : Bool

namespace SortCol
variable {n : Nat} {t : DType}

/-- Comparação de dois valores, com nulos. -/
def cmpOpt (t : DType) (descending nullsLast : Bool) : Option t.Val → Option t.Val → Ordering
  | none, none => .eq
  | none, some _ => if nullsLast then .gt else .lt
  | some _, none => if nullsLast then .lt else .gt
  | some a, some b =>
    if (if descending then t.ordLt b a else t.ordLt a b) then .lt
    else if (if descending then t.ordLt a b else t.ordLt b a) then .gt else .eq

@[inline] def cmpAt (t : DType) (s : t.Store n) (valid : Fin n → Bool) (descending nullsLast : Bool) (i j : Fin n) :
    Ordering :=
  if valid i then
    if valid j then
      if (if descending then t.ordLt (t.load s j) (t.load s i) else t.ordLt (t.load s i) (t.load s j)) then .lt
      else if (if descending then t.ordLt (t.load s i) (t.load s j) else t.ordLt (t.load s j) (t.load s i)) then .gt
      else .eq
    else if nullsLast then .lt else .gt
  else if valid j then (if nullsLast then .gt else .lt) else .eq

/-- Aplica `f` à comparação de duas linhas pela chave. Um ramo por tipo e validade: num laço
especializado `f`, a comparação não passa por `Option`, por caixas nem por closures (cujos contadores
de referência, atômicos entre tarefas, anulariam o paralelismo). -/
@[inline] def withCmp {β : Type} (k : SortCol n) (f : (Fin n → Fin n → Ordering) → β) : β :=
  let d := k.descending
  let l := k.nullsLast
  match k.col.valid with
  | none => k.t.splitOn (F := fun t => t.Store n) k.col.data fun t s => f fun i j => cmpAt t s (fun _ => true) d l i j
  | some v => k.t.splitOn (F := fun t => t.Store n) k.col.data fun t s => f fun i j => cmpAt t s (fun i => v.get i) d l i j

/-- Comparação de duas linhas pela chave. -/
def cmp (k : SortCol n) : Fin n → Fin n → Ordering := k.withCmp fun c => c

theorem withCmp_eq {β : Type} (k : SortCol n) (f : (Fin n → Fin n → Ordering) → β) : k.withCmp f = f k.cmp := by
  obtain ⟨⟨s, v⟩, d, l⟩ := k
  rename_i t
  cases v <;> cases t <;> rfl

theorem cmp_eq (k : SortCol n) (i j : Fin n) :
    k.cmp i j = cmpOpt k.t k.descending k.nullsLast (k.col.get i) (k.col.get j) := by
  obtain ⟨⟨s, v⟩, d, l⟩ := k
  have h1 : ∀ (t : DType) (s : t.Store n), cmpAt t s (fun _ => true) d l i j = cmpOpt t d l (some (t.load s i)) (some (t.load s j)) := by
    intro t s; rfl
  have h2 : ∀ (t : DType) (s : t.Store n) (v : Bitmap n), cmpAt t s (fun i => v.get i) d l i j =
      cmpOpt t d l (if v.get i then some (t.load s i) else none) (if v.get j then some (t.load s j) else none) := by
    intro t s v; cases e1 : v.get i <;> cases e2 : v.get j <;> simp [cmpAt, cmpOpt, e1, e2]
  rename_i t
  cases v with
  | none => cases t <;> exact h1 _ s
  | some v => cases t <;> exact h2 _ s v

/-- **`ccmp` é a comparação das linhas.** -/
theorem ccmp_eq (k : SortCol n) (ht : k.t ≠ .utf8) (i j : Fin n) :
    ccmp k.descending k.nullsLast (k.col.validAt i) (k.col.validAt j) (code k.t k.col.data i) (code k.t k.col.data j) = k.cmp i j := by
  rw [cmp_eq, k.col.get_eq_validAt, k.col.get_eq_validAt]
  cases k.col.validAt i <;> cases k.col.validAt j <;>
    simp only [ccmp, cmpOpt, ite_true, ite_false, Bool.false_eq_true, ordLt_code ht]
  cases k.descending <;> simp

/-- O texto da chave pode ser comparado pelos bytes? (`true` nos outros tipos.) Percorre a coluna toda. -/
def clean (k : SortCol n) : Bool :=
  match k.t, k.col.data with
  | .utf8, s => match StrBuf.text? s with
    | some b => b.clean
    | none => false
  | _, _ => true

/-- `cmpAt` de textos, sem criar as `String`. -/
@[inline] def cmpText (s : TextBuf n) (valid : Fin n → Bool) (descending nullsLast : Bool) (i j : Fin n) : Ordering :=
  if valid i then
    if valid j then (if descending then s.cmpRow s j i else s.cmpRow s i j)
    else if nullsLast then .lt else .gt
  else if valid j then (if nullsLast then .gt else .lt) else .eq

theorem cmpText_eq {t : StrBuf n} {s : TextBuf n} (ht : t.text? = some s) (hs : s.clean = true) (valid : Fin n → Bool) (d l : Bool) (i j : Fin n) :
    cmpText s valid d l i j = cmpAt .utf8 t valid d l i j := by
  have key : ∀ x y : String, compare x y = if decide (x < y) then .lt else if decide (y < x) then .gt else .eq := by
    intro x y
    cases h : compare x y with
    | lt => rw [Std.compare_eq_lt] at h; simp [h]
    | gt => rw [Std.compare_eq_gt] at h; simp [h, Std.not_lt.mpr (Std.le_of_lt h)]
    | eq => rw [Std.compare_eq_iff_eq] at h; subst h; simp [Std.lt_irrefl]
  unfold cmpText cmpAt
  rw [TextBuf.cmpRow_eq hs hs, TextBuf.cmpRow_eq hs hs, key, key, StrBuf.load_text? ht, StrBuf.load_text? ht]
  cases d <;> rfl

/-- `withCmp`, com o texto comparado pelos bytes se `cl`. -/
@[inline] def withCmpT {β : Type} (k : SortCol n) (cl : Bool) (f : (Fin n → Fin n → Ordering) → β) : β :=
  if cl then
    let d := k.descending
    let l := k.nullsLast
    match k.t, k.col.data, k.col.valid with
    | .utf8, s, v => match StrBuf.text? s, v with
      | some s, none => f fun i j => cmpText s (fun _ => true) d l i j
      | some s, some v => f fun i j => cmpText s (fun i => v.get i) d l i j
      | none, _ => k.withCmp f
    | _, _, _ => k.withCmp f
  else k.withCmp f

theorem withCmpT_eq {β : Type} (k : SortCol n) (cl : Bool) (h : cl = true → k.clean = true) (f : (Fin n → Fin n → Ordering) → β) :
    k.withCmpT cl f = f k.cmp := by
  cases cl with
  | false => exact k.withCmp_eq f
  | true =>
    replace h := h rfl
    rw [← k.withCmp_eq f]
    obtain ⟨⟨s, v⟩, d, l⟩ := k
    rename_i t
    cases t with
    | utf8 =>
      have h : (match StrBuf.text? s with | some b => b.clean | none => false) = true := h
      unfold withCmpT
      simp only [ite_true]
      cases hs : StrBuf.text? s with
      | none => cases v <;> rfl
      | some b =>
        rw [hs] at h
        have e := cmpText_eq hs h
        cases v with
        | none => exact congrArg f (funext fun i => funext fun j => e _ d l i j)
        | some v => exact congrArg f (funext fun i => funext fun j => e _ d l i j)
    | _ => rfl

end SortCol

/-- Comparação lexicográfica por várias chaves. -/
def lexCmp {n : Nat} : List (Fin n → Fin n → Ordering) → Fin n → Fin n → Ordering
  | [], _, _ => .eq
  | f :: fs, i, j => match f i j with | .eq => lexCmp fs i j | o => o

/-! ## Linhas por posição, e trechos por tarefa -/

section Pos
variable {n : Nat}

/-- `p` vale em `[k, hi)`. -/
@[specialize] def allFrom (p : Fin n → Bool) (hi : Nat) (k : Nat) : Bool :=
  if h : k < n then if k < hi then (if p ⟨k, h⟩ then allFrom p hi (k + 1) else false) else true else true
termination_by n - k

theorem allFrom_spec (p : Fin n → Bool) (hi k : Nat) (h : allFrom p hi k = true) (i : Fin n) (h1 : k ≤ i.val)
    (h2 : i.val < hi) : p i = true := by
  induction k using allFrom.induct (p := p) (hi := hi) with
  | case1 k hk hh hp ih =>
    rw [allFrom] at h; simp only [hk, hh, hp, dite_true, ite_true] at h
    by_cases e : k = i.val
    · subst e; exact hp
    · exact ih h (by omega)
  | case2 k hk hh hp => rw [allFrom] at h; simp [hk, hh, hp] at h
  | case3 k hk hh => omega
  | case4 k hk => have := i.isLt; omega

/-- Posição `j` da permutação (`UInt32`); fora de faixa vira 0. -/
@[inline] def permN (perm : ByteArray) (h0 : 0 < n) (j : Nat) : Fin n :=
  let v := (Raw.rd32 perm (USize.ofNat j)).toNat
  if h : v < n then ⟨v, h⟩ else ⟨0, h0⟩

@[inline] def permAt (perm : ByteArray) (j : Fin n) : Fin n := permN perm (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) j.val

/-- O par `j` do trecho ainda está empatado nas chaves anteriores? -/
@[inline] def tied {m : Nat} : Option (Bitmap m) → Fin m → Bool
  | none, _ => true
  | some b, j => b.get j

/-- `r lo hi` vale em trechos que cobrem `[0, n)`, um por tarefa. -/
def allT (n T : Nat) (r : Nat → Nat → Bool) : Bool :=
  if T ≤ 1 then r 0 n
  else (Array.ofFn (n := T) fun t => Task.spawn fun _ => r (cut n T t.val) (cut n T (t.val + 1))).all (·.get)

theorem allT_spec (n T : Nat) (r : Nat → Nat → Bool) (h : allT n T r = true) (i : Nat) (hi : i < n) :
    ∃ lo hi, r lo hi = true ∧ lo ≤ i ∧ i < hi := by
  unfold allT at h
  split at h
  · exact ⟨0, n, h, Nat.zero_le _, hi⟩
  · rename_i hT
    rw [Array.all_eq_true] at h
    have key : ∀ t, t ≤ T → i < cut n T t → ∃ lo hi, r lo hi = true ∧ lo ≤ i ∧ i < hi := by
      intro t
      induction t with
      | zero => intro _ h; simp [cut] at h
      | succ t ih =>
        intro ht hi
        by_cases hlt : i < cut n T t
        · exact ih (by omega) hlt
        · have := h t (by simp; omega)
          simp only [Array.getElem_ofFn] at this
          exact ⟨_, _, this, by omega, hi⟩
    exact key T (Nat.le_refl _) (by rw [cut, Nat.mul_div_cancel_left _ (by omega)]; exact hi)

end Pos

end Tabulean
