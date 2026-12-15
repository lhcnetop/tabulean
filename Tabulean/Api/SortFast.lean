import Tabulean.Api.SortCode
import Tabulean.Compute.Par
import Tabulean.Compute.SortText
import Tabulean.Compute.TextCmp

/-! # `sort` por radix, com o resultado conferido

A permutação vem de um radix sort LSD estável (`sortPerm`), sobre o qual **nada se supõe**. Uma
passada linear, em paralelo, confere que cada linha está estritamente antes da seguinte na ordem
das chaves, com a posição original como desempate (`checkPerm`). Isso basta: `n` posições em ordem
estrita são todas diferentes, logo são uma permutação, e só há uma permutação estável ordenada
(`ofFn_eq_mergeSort`). Se a conferência falhasse, o `sort` usaria o merge sort de referência. -/

namespace Tabulean

/-! ## Da conferência ao merge sort -/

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
  match k.t, k.col.data, k.col.valid with
  | .bool, s, none => f fun i j => cmpAt .bool s (fun _ => true) d l i j
  | .bool, s, some v => f fun i j => cmpAt .bool s (fun i => v.get i) d l i j
  | .int32, s, none => f fun i j => cmpAt .int32 s (fun _ => true) d l i j
  | .int32, s, some v => f fun i j => cmpAt .int32 s (fun i => v.get i) d l i j
  | .int64, s, none => f fun i j => cmpAt .int64 s (fun _ => true) d l i j
  | .int64, s, some v => f fun i j => cmpAt .int64 s (fun i => v.get i) d l i j
  | .float64, s, none => f fun i j => cmpAt .float64 s (fun _ => true) d l i j
  | .float64, s, some v => f fun i j => cmpAt .float64 s (fun i => v.get i) d l i j
  | .float32, s, none => f fun i j => cmpAt .float32 s (fun _ => true) d l i j
  | .float32, s, some v => f fun i j => cmpAt .float32 s (fun i => v.get i) d l i j
  | .timestamp, s, none => f fun i j => cmpAt .timestamp s (fun _ => true) d l i j
  | .date, s, none => f fun i j => cmpAt .date s (fun _ => true) d l i j
  | .timestamp, s, some v => f fun i j => cmpAt .timestamp s (fun i => v.get i) d l i j
  | .date, s, some v => f fun i j => cmpAt .date s (fun i => v.get i) d l i j
  | .utf8, s, none => f fun i j => cmpAt .utf8 s (fun _ => true) d l i j
  | .utf8, s, some v => f fun i j => cmpAt .utf8 s (fun i => v.get i) d l i j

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
  | .utf8, s => StrBuf.clean s
  | _, _ => true

/-- `cmpAt` de textos, sem criar as `String`. -/
@[inline] def cmpText (s : StrBuf n) (valid : Fin n → Bool) (descending nullsLast : Bool) (i j : Fin n) : Ordering :=
  if valid i then
    if valid j then (if descending then s.cmpRow s j i else s.cmpRow s i j)
    else if nullsLast then .lt else .gt
  else if valid j then (if nullsLast then .gt else .lt) else .eq

theorem cmpText_eq {s : StrBuf n} (hs : s.clean = true) (valid : Fin n → Bool) (d l : Bool) (i j : Fin n) :
    cmpText s valid d l i j = cmpAt .utf8 s valid d l i j := by
  have key : ∀ x y : String, compare x y = if decide (x < y) then .lt else if decide (y < x) then .gt else .eq := by
    intro x y
    cases h : compare x y with
    | lt => rw [Std.compare_eq_lt] at h; simp [h]
    | gt => rw [Std.compare_eq_gt] at h; simp [h, Std.not_lt.mpr (Std.le_of_lt h)]
    | eq => rw [Std.compare_eq_iff_eq] at h; subst h; simp [Std.lt_irrefl]
  unfold cmpText cmpAt
  rw [StrBuf.cmpRow_eq hs hs, StrBuf.cmpRow_eq hs hs, key, key]
  cases d <;> rfl

/-- `withCmp`, com o texto comparado pelos bytes se `cl`. -/
@[inline] def withCmpT {β : Type} (k : SortCol n) (cl : Bool) (f : (Fin n → Fin n → Ordering) → β) : β :=
  if cl then
    let d := k.descending
    let l := k.nullsLast
    match k.t, k.col.data, k.col.valid with
    | .utf8, s, none => f fun i j => cmpText s (fun _ => true) d l i j
    | .utf8, s, some v => f fun i j => cmpText s (fun i => v.get i) d l i j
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
      have e := cmpText_eq (s := s) h
      cases v with
      | none => exact congrArg f (funext fun i => funext fun j => e _ d l i j)
      | some v => exact congrArg f (funext fun i => funext fun j => e _ d l i j)
    | _ => rfl

end SortCol

/-- Comparação lexicográfica por várias chaves. -/
def lexCmp {n : Nat} : List (Fin n → Fin n → Ordering) → Fin n → Fin n → Ordering
  | [], _, _ => .eq
  | f :: fs, i, j => match f i j with | .eq => lexCmp fs i j | o => o

/-! ## A conferência -/

section Check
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

/-- Aplica `f` à comparação das linhas das posições `lo + j` e `lo + j + 1`. Lê antes os códigos do trecho, um por linha; textos são
comparados nas linhas de origem. -/
@[inline] def SortCol.withPairs {β : Type} (k : SortCol n) (cl : Bool) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm : (m + 1) * 8 < USize.size)
    (f : (Fin m → Ordering) → β) : β :=
  let d := k.descending
  let l := k.nullsLast
  match k.t, k.col.data, k.col.valid with
  | .bool, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .bool s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .bool, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .bool s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .int32, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .int32 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .int32, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .int32 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .int64, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .int64 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .int64, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .int64 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .timestamp, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .timestamp s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .date, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .date s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .timestamp, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .timestamp s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .date, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .date s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .float64, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .float64 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .float64, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .float64 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .float32, s, none =>
    let K := Buf.ofFn (m + 1) (fun q => code .float32 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .float32, s, some v =>
    let K := Buf.ofFn (m + 1) (fun q => code .float32 s (permN perm h0 (lo + q.val))) hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | .utf8, s, none =>
    if cl then f fun j => cmpText s (fun _ => true) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    else f fun j => cmpAt .utf8 s (fun _ => true) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
  | .utf8, s, some v =>
    if cl then f fun j => cmpText s (fun i => v.get i) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    else f fun j => cmpAt .utf8 s (fun i => v.get i) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))

theorem SortCol.withPairs_eq {β : Type} (k : SortCol n) (cl : Bool) (h : cl = true → k.clean = true) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat)
    (hm : (m + 1) * 8 < USize.size) (f : (Fin m → Ordering) → β) :
    k.withPairs cl perm h0 lo m hm f = f fun j => k.cmp (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1)) := by
  by_cases ht : k.t = .utf8
  · obtain ⟨⟨s, v⟩, d, l⟩ := k
    cases ht
    have e := withCmpT_eq ⟨⟨s, v⟩, d, l⟩ cl h fun c => f fun j => c (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    cases v <;> cases cl <;> exact e
  · have key := k.ccmp_eq ht
    obtain ⟨⟨s, v⟩, d, l⟩ := k
    rename_i t
    cases t <;> first
      | exact absurd rfl ht
      | (cases v <;> (refine congrArg f (funext fun j => ?_); rw [← key]; simp only [Buf.get_ofFn]; rfl))

/-- Última chave: os pares ainda empatados estão em ordem estrita. `c` compara as linhas do par `j`. -/
@[specialize] def lastKey (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (tie : Option (Bitmap m)) (c : Fin m → Ordering) : Bool :=
  let ok (j : Fin m) : Bool := match c j with
    | .lt => true
    | .eq => (permN perm h0 (lo + j.val)).val < (permN perm h0 (lo + j.val + 1)).val
    | .gt => false
  match tie with
  | none => allFrom (n := m) (fun j => ok j) m 0
  | some b => allFrom (n := m) (fun j => !b.get j || ok j) m 0

/-- Outra chave: `none` se algum par empatado está fora de ordem; senão, os que continuam empatados. -/
@[specialize] def midKey (m : Nat) (hm : m * 8 < USize.size) (tie : Option (Bitmap m)) (c : Fin m → Ordering) : Option (Bitmap m) :=
  if allFrom (n := m) (fun j => !tied tie j || c j != .gt) m 0 then some (Bitmap.ofFn m (fun j => tied tie j && c j == .eq) hm)
  else none

/-- Confere um trecho de `m` pares consecutivos a partir de `lo`, uma chave por vez. Com `cl`, os textos
são comparados pelos bytes. -/
def checkRange {cl : Bool} (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm : (m + 1) * 8 < USize.size) :
    (ks : List (SortCol n)) → Option (Bitmap m) → (hcl : cl = true → ∀ k ∈ ks, k.clean = true) → Bool
  | [], _, _ => false
  | [k], tie, _ => k.withPairs cl perm h0 lo m hm (lastKey perm h0 lo m tie)
  | k :: k' :: ks, tie, hcl => match k.withPairs cl perm h0 lo m hm (midKey m (by omega) tie) with
    | none => false
    | some b => checkRange perm h0 lo m hm (k' :: ks) (some b) fun h k hk => hcl h k (List.mem_cons_of_mem _ hk)

theorem checkRange_spec {cl : Bool} (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm : (m + 1) * 8 < USize.size) (ks : List (SortCol n))
    (tie : Option (Bitmap m)) {hcl : cl = true → ∀ k ∈ ks, k.clean = true} (h : checkRange perm h0 lo m hm ks tie hcl = true) (j : Fin m) (hj : tied tie j = true) :
    before (lexCmp (ks.map (·.cmp))) (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1)) = true := by
  induction ks generalizing tie with
  | nil => cases h
  | cons k ks ih =>
    cases ks with
    | nil =>
      rw [checkRange, SortCol.withPairs_eq _ _ fun e => hcl e k List.mem_cons_self] at h
      have h1 : before k.cmp (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1)) = true := by
        cases tie with
        | none => have := allFrom_spec _ m 0 h j (Nat.zero_le _) j.isLt; unfold before; exact this
        | some b =>
          have := allFrom_spec _ m 0 h j (Nat.zero_le _) j.isLt
          have hj : b.get j = true := hj
          simp only [hj, Bool.not_true, Bool.false_or] at this
          unfold before; exact this
      rw [before_iff] at h1 ⊢
      simp only [List.map_cons, List.map_nil, lexCmp]
      rcases h1 with h1 | ⟨h1, h2⟩
      · left; rw [h1]
      · right; rw [h1]; exact ⟨rfl, h2⟩
    | cons k' ks =>
      rw [checkRange, SortCol.withPairs_eq _ _ fun e => hcl e k List.mem_cons_self] at h
      unfold midKey at h
      split at h
      · cases h
      · rename_i b hb
        split at hb
        · rename_i hall
          have h1 := allFrom_spec _ m 0 hall j (Nat.zero_le _) j.isLt
          simp only [hj, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h1
          cases hb
          rw [before_iff]
          simp only [List.map_cons, lexCmp]
          cases hc : k.cmp (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1)) with
          | gt => exact absurd hc h1
          | lt => left; rfl
          | eq =>
            have := ih _ h (by show Bitmap.get _ j = true; rw [Bitmap.get_ofFn, hj]; show (true && k.cmp _ _ == .eq) = true; rw [hc]; rfl)
            rw [before_iff] at this
            simpa only [List.map_cons, lexCmp] using this
        · cases hb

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

/-- Cada linha da permutação está estritamente antes da seguinte? Conferido por `T` tarefas. -/
def checkPerm (ks : List (SortCol n)) (perm : ByteArray) (T : Nat) : Bool :=
  if h0 : 0 < n then
    let cl := ks.all (·.clean)
    allT (n - 1) T fun lo hi =>
      if hm : (hi - lo + 1) * 8 < USize.size then
        checkRange (cl := cl) perm h0 lo (hi - lo) hm ks none (fun h => List.all_eq_true.mp h)
      else false
  else true

/-- **Permutação conferida é a do merge sort.** Nada se supõe sobre `perm`. -/
theorem checkPerm_spec (ks : List (SortCol n)) [Std.TransCmp (lexCmp (ks.map (·.cmp)))] (perm : ByteArray) (T : Nat)
    (h : checkPerm ks perm T = true) :
    List.ofFn (permAt (n := n) perm) = (List.finRange n).mergeSort fun i j => lexCmp (ks.map (·.cmp)) i j != .gt := by
  apply ofFn_eq_mergeSort
  intro j hj
  rw [checkPerm, dif_pos (by omega)] at h
  obtain ⟨lo, hi, h, h1, h2⟩ := allT_spec _ _ _ h j (by omega)
  split at h
  · have := checkRange_spec _ _ _ _ _ _ _ h ⟨j - lo, by omega⟩ rfl
    simp only [Nat.add_sub_cancel' h1] at this
    exact this
  · cases h

end Check

/-! ## A permutação -/

namespace Radix
open Raw

/-- Separa válidos (chave, linha) e nulos (linha), percorrendo as linhas na ordem de `src`. -/
@[specialize] def buildVia {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (src : USize → UInt32) (flip : UInt64)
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
@[specialize] def stepKey {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (descending nullsLast : Bool)
    (prev : Option ByteArray) (T : Nat) (post : Nat → ByteArray → ByteArray := fun _ idx => idx) : ByteArray :=
  let nU := USize.ofNat n
  let flip : UInt64 := if descending then 0xFFFFFFFFFFFFFFFF else 0
  let (keys, idx, nulls, nv, nn) := match prev with
    | none => buildVia key valid (fun i => i.toUInt32) flip 0 nU (zeros64 n) (zeros32 n) (zeros32 n) 0 0
    | some p => buildVia key valid (fun i => rd32 p i) flip 0 nU (zeros64 n) (zeros32 n) (zeros32 n) 0 0
  let sorted := post nv.toNat (sortPairs keys idx nv T)
  if nn == 0 then sorted
  else if nullsLast then argsort.appendNulls sorted nulls 0 nn nv
  else argsort.appendNulls nulls sorted 0 nv nn

end Radix

/-- Ordena por uma chave a partir da ordem `prev`. `none` num texto fora do layout Arrow (`StrBuf.boxed`). -/
def SortCol.step {n : Nat} (k : SortCol n) (prev : Option ByteArray) (T : Nat := 1) : Option ByteArray :=
  let d := k.descending
  let l := k.nullsLast
  match k.t, k.col.data, k.col.valid with
  | .bool, s, none => some (Radix.stepKey (fun i => DType.keyBool s i) (fun _ => true) d l prev T)
  | .bool, s, some v => some (Radix.stepKey (fun i => DType.keyBool s i) (fun i => v.get i) d l prev T)
  | .int32, s, none | .date, s, none => some (Radix.stepKey (fun i => DType.keyI32 s i) (fun _ => true) d l prev T)
  | .int32, s, some v | .date, s, some v => some (Radix.stepKey (fun i => DType.keyI32 s i) (fun i => v.get i) d l prev T)
  | .int64, s, none | .timestamp, s, none => some (Radix.stepKey (fun i => DType.keyI64 s i) (fun _ => true) d l prev T)
  | .int64, s, some v | .timestamp, s, some v =>
    some (Radix.stepKey (fun i => DType.keyI64 s i) (fun i => v.get i) d l prev T)
  | .float64, s, none => some (Radix.stepKey (fun i => DType.keyF64 s i) (fun _ => true) d l prev T)
  | .float64, s, some v => some (Radix.stepKey (fun i => DType.keyF64 s i) (fun i => v.get i) d l prev T)
  | .float32, s, none => some (Radix.stepKey (fun i => DType.keyF32 s i) (fun _ => true) d l prev T)
  | .float32, s, some v => some (Radix.stepKey (fun i => DType.keyF32 s i) (fun i => v.get i) d l prev T)
  | .utf8, s, v =>
    if s.boxed.isSome then none else
      let offs := s.offsets.bytes
      let post := fun nv idx => Radix.textOrder offs s.data d nv idx T
      match v with
      | none => some (Radix.stepKey (n := n) (fun i => Radix.textLen offs (USize.ofNat i.val)) (fun _ => true) d l prev T post)
      | some v => some (Radix.stepKey (fun i => Radix.textLen offs (USize.ofNat i.val)) (fun i => v.get i) d l prev T post)

/-- Permutação que ordena pelas chaves, da última para a primeira, em até `T` tarefas; `none` se não houver caminho rápido. -/
def sortPerm {n : Nat} (ks : List (SortCol n)) (T : Nat := 1) : Option ByteArray :=
  if n < 2 ^ 32 then ks.foldr (fun k acc => match acc with | none => none | some p => (k.step p T).map some) (some none) |>.join
  else none

end Tabulean
