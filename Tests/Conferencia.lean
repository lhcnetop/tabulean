import Tabulean

/-! # Conferir uma permutação de `sort`

O `sort` da biblioteca não confere a ordem que calcula: `sortPerm_spec` a prova. Uma permutação que vem de fora, como a da GPU em
`Tests/GpuPerfil.lean`, tem de ser conferida. `checkPerm` faz isso numa passada em paralelo, sem supor nada sobre ela (`checkPerm_spec`), e os
testes a usam também contra `sortPerm`. -/

namespace Tabulean
section Check
variable {n : Nat}

/-- Os códigos das linhas das posições `lo`, `lo + 1`, …, `lo + m`. -/
def pairCodes (t : DType) (s : t.Store n) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm : (m + 1) * 8 < USize.size) : Buf UInt64 (m + 1) :=
  go t.prim s
where
  go : (p : Prim) → p.layout.Store n → Buf UInt64 (m + 1)
  | .bool, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .bool (Layout.load .bit s (permN perm h0 (lo + q.val)))) hm
  | .int32, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .int32 (Layout.load .w32 s (permN perm h0 (lo + q.val)))) hm
  | .int8, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .int8 (Layout.load .w8 s (permN perm h0 (lo + q.val)))) hm
  | .int16, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .int16 (Layout.load .w16 s (permN perm h0 (lo + q.val)))) hm
  | .uint8, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .uint8 (Layout.load .w8 s (permN perm h0 (lo + q.val)))) hm
  | .uint16, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .uint16 (Layout.load .w16 s (permN perm h0 (lo + q.val)))) hm
  | .uint32, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .uint32 (Layout.load .w32 s (permN perm h0 (lo + q.val)))) hm
  | .uint64, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .uint64 (Layout.load .w64 s (permN perm h0 (lo + q.val)))) hm
  | .int64, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .int64 (Layout.load .w64 s (permN perm h0 (lo + q.val)))) hm
  | .float64, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .float64 (Layout.load .w64 s (permN perm h0 (lo + q.val)))) hm
  | .float32, s => Buf.ofFn (m + 1) (fun q => Prim.ordCode .float32 (Layout.load .w32 s (permN perm h0 (lo + q.val)))) hm
  | .utf8, _ => Buf.ofFn (m + 1) (fun _ => 0) hm

theorem get_pairCodes (t : DType) (s : t.Store n) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm) (q : Fin (m + 1)) :
    (pairCodes t s perm h0 lo m hm).get q = code t s (permN perm h0 (lo + q.val)) := by
  have : ∀ (p : Prim) (s : p.layout.Store n),
      (pairCodes.go perm h0 lo m hm p s).get q = p.ordCode (p.layout.load s (permN perm h0 (lo + q.val))) := fun p s => by
    cases p <;> exact Buf.get_ofFn _ _ hm _
  exact this _ s

/-- Aplica `f` à comparação das linhas das posições `lo + j` e `lo + j + 1`. Lê antes os códigos do trecho, um por linha; textos são
comparados nas linhas de origem. -/
@[inline] def SortCol.withPairs {β : Type} (k : SortCol n) (cl : Bool) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat) (hm : (m + 1) * 8 < USize.size)
    (f : (Fin m → Ordering) → β) : β :=
  let d := k.descending
  let l := k.nullsLast
  match k.t, k.col.data, k.col.valid with
  | .utf8, s, none => match if cl then StrBuf.text? s else none with
    | some b => f fun j => cmpText b (fun _ => true) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    | none => f fun j => cmpAt .utf8 s (fun _ => true) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
  | .utf8, s, some v => match if cl then StrBuf.text? s else none with
    | some b => f fun j => cmpText b (fun i => v.get i) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    | none => f fun j => cmpAt .utf8 s (fun i => v.get i) d l (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
  | t, s, none =>
    let K := pairCodes t s perm h0 lo m hm
    f fun j => ccmp d l true true (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)
  | t, s, some v =>
    let K := pairCodes t s perm h0 lo m hm
    f fun j => ccmp d l (v.get (permN perm h0 (lo + j.val))) (v.get (permN perm h0 (lo + j.val + 1))) (K.get ⟨j.val, by omega⟩) (K.get ⟨j.val + 1, by omega⟩)

theorem SortCol.withPairs_eq {β : Type} (k : SortCol n) (cl : Bool) (h : cl = true → k.clean = true) (perm : ByteArray) (h0 : 0 < n) (lo m : Nat)
    (hm : (m + 1) * 8 < USize.size) (f : (Fin m → Ordering) → β) :
    k.withPairs cl perm h0 lo m hm f = f fun j => k.cmp (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1)) := by
  by_cases ht : k.t = .utf8
  · obtain ⟨⟨s, v⟩, d, l⟩ := k
    cases ht
    have e := withCmpT_eq ⟨⟨s, v⟩, d, l⟩ cl h fun c => f fun j => c (permN perm h0 (lo + j.val)) (permN perm h0 (lo + j.val + 1))
    rw [← e]
    cases cl with
    | false => cases v <;> rfl
    | true =>
      simp only [withPairs, withCmpT, ite_true]
      cases v <;> dsimp only <;> cases StrBuf.text? s <;> rfl
  · have key := k.ccmp_eq ht
    obtain ⟨⟨s, v⟩, d, l⟩ := k
    rename_i t
    cases t <;> first
      | exact absurd rfl ht
      | (cases v <;> (refine congrArg f (funext fun j => ?_); rw [← key]; simp only [get_pairCodes]; rfl))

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
end Tabulean
