import Tabulean.Api.RankKern

/-! # Conferir a ordem e achar os empates numa passada só

Na ordem de `sortPerm`, linhas vizinhas estão longe uma da outra na memória. Comparar cada par pelas linhas de origem lê cada valor
quatro vezes, e duas vezes mais para separar os empates. Aqui:

* `codes` traz o valor de cada posição, como um inteiro que cresce com ele (`code`, em `Api/SortCode.lean`): uma leitura por linha;
* `marks` compara as posições vizinhas e grava um byte: empate, só a mesma partição, outra partição ou **fora de ordem**;
* `ordered` ordena, confere que nenhum byte é o último e devolve a permutação com as ligações (`Links`).

Textos não têm código, e são comparados pelos bytes nas linhas de origem. -/

namespace Tabulean
namespace RankKern
variable {n : Nat} {t : DType}

/-- O código da linha de cada posição. -/
def codes (t : DType) (s : t.Store n) (perm : ByteArray) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 n :=
  go t.prim s
where
  go : (p : Prim) → p.layout.Store n → Buf UInt64 n
  | .bool, s => Buf.ofFnT n (fun q => Prim.ordCode .bool (Layout.load .bit s (permAt perm q))) h T
  | .int32, s => Buf.ofFnT n (fun q => Prim.ordCode .int32 (Layout.load .w32 s (permAt perm q))) h T
  | .int8, s => Buf.ofFnT n (fun q => Prim.ordCode .int8 (Layout.load .w8 s (permAt perm q))) h T
  | .int16, s => Buf.ofFnT n (fun q => Prim.ordCode .int16 (Layout.load .w16 s (permAt perm q))) h T
  | .uint8, s => Buf.ofFnT n (fun q => Prim.ordCode .uint8 (Layout.load .w8 s (permAt perm q))) h T
  | .uint16, s => Buf.ofFnT n (fun q => Prim.ordCode .uint16 (Layout.load .w16 s (permAt perm q))) h T
  | .uint32, s => Buf.ofFnT n (fun q => Prim.ordCode .uint32 (Layout.load .w32 s (permAt perm q))) h T
  | .uint64, s => Buf.ofFnT n (fun q => Prim.ordCode .uint64 (Layout.load .w64 s (permAt perm q))) h T
  | .int64, s => Buf.ofFnT n (fun q => Prim.ordCode .int64 (Layout.load .w64 s (permAt perm q))) h T
  | .float64, s => Buf.ofFnT n (fun q => Prim.ordCode .float64 (Layout.load .w64 s (permAt perm q))) h T
  | .float32, s => Buf.ofFnT n (fun q => Prim.ordCode .float32 (Layout.load .w32 s (permAt perm q))) h T
  | .utf8, _ => Buf.ofFnT n (fun _ => 0) h T
  | .int128, _ => Buf.ofFnT n (fun _ => 0) h T

theorem get_codes (s : t.Store n) (perm : ByteArray) (h : n * 8 < USize.size) (T : Nat) (q : Fin n) :
    (codes t s perm h T).get q = code t s (permAt perm q) := by
  have : ∀ (p : Prim) (s : p.layout.Store n), (codes.go perm h T p s).get q = p.ordCode (p.layout.load s (permAt perm q)) := fun p s => by
    cases p <;> exact Buf.get_ofFnT _ _ _ _ _
  exact this _ s

theorem ccmp_eq (ht : t ≠ .utf8) (h128 : t.prim ≠ .int128) (c : Column t n) (d : Bool) (i j : Fin n) :
    ccmp d true (validOf c.valid i) (validOf c.valid j) (code t c.data i) (code t c.data j) = (vkey c d).cmp i j := by
  rw [validOf_eq]; exact SortCol.ccmp_eq (vkey c d) ht h128 i j

/-- A ligação entre duas linhas seguidas: 0 no mesmo empate, 1 na mesma partição, 2 em outra, e 3 se estão fora de ordem. -/
@[inline] def mark (g v : Ordering) (i j : Fin n) : UInt8 :=
  match g with
  | .lt => 2
  | .gt => 3
  | .eq => match v with
    | .lt => 1
    | .gt => 3
    | .eq => if i.val < j.val then 0 else 3

/-- Um byte por posição, um bloco por vez em `T` tarefas; 2 na última. -/
@[inline] def bytesOf (n : Nat) (f : (q : Nat) → q + 1 < n → UInt8) (T : Nat) : ByteArray :=
  parCombine (nBlocks n) (fun b => foldR (n := n) (fun acc q => acc.push (if h : q.val + 1 < n then f q.val h else 2))
    (b.val * blockSize) ((b.val + 1) * blockSize) .empty) (· ++ ·) .empty T

theorem get_bytesOf (f : (q : Nat) → q + 1 < n → UInt8) (T : Nat) (q : Nat) (h : q + 1 < n) : Bytes.get (bytesOf n f T) q = f q h := by
  unfold bytesOf
  rw [parCombine_eq, foldR_blocks _ ByteArray.empty blockSize (nBlocks n) (nBlocks_cover n) (· ++ ·) (fun acc lo hi => (Bytes.foldR_push _ lo hi acc).symm),
    (Bytes.get_foldR _ n (Nat.le_refl _)).2 q (by omega)]
  simp only [h, dite_true]

/-- As ligações de textos. A comparação é escolhida dentro de cada tarefa: criada fora, os contadores de referência dela seriam disputados. -/
def marksText (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (T : Nat) : ByteArray :=
  let cl := (vkey c d).clean
  let um := p.ng == 1
  parCombine (nBlocks n) (fun b => (vkey c d).withCmpT cl fun v => foldR (n := n) (fun acc q => acc.push (if h : q.val + 1 < n then
      let i := permAt perm q
      let j := permAt perm ⟨q.val + 1, h⟩
      mark (if um then .eq else gcmp p i j) (v i j) i j else 2))
    (b.val * blockSize) ((b.val + 1) * blockSize) .empty) (· ++ ·) .empty T

/-- As ligações das linhas em ordem. Com uma partição só, os números delas não são lidos. -/
def marks (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (h8 : n * 8 < USize.size) (T : Nat) : ByteArray :=
  if t = .utf8 ∨ t.prim = .int128 then
    marksText c d p perm T
  else
    let K := codes t c.data perm h8 T
    match c.valid with
    | none =>
      if p.ng = 1 then bytesOf n (fun q h =>
        mark .eq (ccmp d true true true (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩)) T
      else bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark (gcmp p i j) (ccmp d true true true (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T
    | some w =>
      if p.ng = 1 then bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark .eq (ccmp d true (w.get i) (w.get j) (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T
      else bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark (gcmp p i j) (ccmp d true (w.get i) (w.get j) (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T

theorem get_marks (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (h8 : n * 8 < USize.size) (T : Nat) (q : Nat) (h : q + 1 < n) :
    Bytes.get (marks c d p perm h8 T) q = mark (gcmp p (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩))
      ((vkey c d).cmp (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩)) (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩) := by
  have one : p.ng = 1 → ∀ i j, gcmp p i j = .eq := fun h1 i j =>
    (gcmp_eq p i j).mpr (by have := p.lt i; have := p.lt j; unfold Parts.g; omega)
  unfold marks
  split
  · unfold marksText
    simp only [SortCol.withCmpT_eq _ _ id]
    refine (get_bytesOf (fun q h => mark (if p.ng == 1 then .eq else gcmp p (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩))
      ((vkey c d).cmp (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩)) (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩)) T q h).trans ?_
    by_cases h1 : p.ng = 1
    · simp only [h1, beq_self_eq_true, ite_true, one h1]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ite_false]
  · rename_i ht
    have key := fun i j => ccmp_eq (fun e => ht (.inl e)) (fun e => ht (.inr e)) c d i j
    simp only [get_codes]
    split
    · rename_i hv
      simp only [hv, validOf] at key
      split
      · rename_i h1; rw [get_bytesOf _ _ _ h, one h1, key]
      · rw [get_bytesOf _ _ _ h]; simp only [key]
    · rename_i w hv
      simp only [hv, validOf] at key
      split
      · rename_i h1; rw [get_bytesOf _ _ _ h]; simp only [key, one h1]
      · rw [get_bytesOf _ _ _ h]; simp only [key]

/-- A ordem de uma permutação, com as ligações. -/
structure Ordered (c : Column t n) (d : Bool) (p : Parts n) where
  perm : ByteArray
  links : ByteArray
  before : ∀ j (hj : j + 1 < n), before (vcmp p (vkey c d).cmp) (permAt perm ⟨j, by omega⟩) (permAt perm ⟨j + 1, hj⟩) = true
  ok : Links (vcmp p (vkey c d).cmp) (gcmp p) (permAt perm) (Bytes.get links)

/-- As linhas ordenadas por partição e valor, com a ordem conferida. `none` se a conferência recusar. -/
def ordered (c : Column t n) (d : Bool) (p : Parts n) (h8 : n * 8 < USize.size) (T : Nat) : Option (Ordered c d p) :=
  match sortPerm (if p.ng = 1 then [vkey c d] else [gkey p, vkey c d]) T with
  | none => none
  | some a =>
    let k := marks c d p a h8 T
    if hk : allRows (fun q : Fin n => Bytes.get k q.val != 3) T = true then
      have h3 : ∀ q (h : q + 1 < n), mark (gcmp p (permAt a ⟨q, by omega⟩) (permAt a ⟨q + 1, h⟩))
          ((vkey c d).cmp (permAt a ⟨q, by omega⟩) (permAt a ⟨q + 1, h⟩)) (permAt a ⟨q, by omega⟩) (permAt a ⟨q + 1, h⟩) ≠ 3 := fun q h => by
        rw [← get_marks c d p a h8 T q h]
        simpa using allRows_spec _ _ hk ⟨q, by omega⟩
      some
        { perm := a
          links := k
          before := fun q h => by
            have := h3 q h
            rw [before_iff]; unfold mark at this; unfold vcmp
            revert this
            cases gcmp p _ _ <;> cases (vkey c d).cmp _ _ <;> simp
          ok := by
            constructor
            · intro q h
              have := h3 q h
              rw [get_marks c d p a h8 T q h]; unfold mark at this ⊢; unfold vcmp
              revert this
              cases gcmp p _ _ <;> cases (vkey c d).cmp _ _ <;> simp <;> split <;> simp_all
            · intro q h
              have := h3 q h
              rw [get_marks c d p a h8 T q h]; unfold mark at this ⊢
              revert this
              cases gcmp p _ _ <;> cases (vkey c d).cmp _ _ <;> simp <;> split <;> simp_all }
    else none

end RankKern
end Tabulean
