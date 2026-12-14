import Tabulean.Api.RankKern
import Tabulean.Api.AggCore

/-! # Conferir a ordem e achar os empates numa passada só

Na ordem de `sortPerm`, linhas vizinhas estão longe uma da outra na memória. Comparar cada par pelas linhas de origem lê cada valor
quatro vezes, e duas vezes mais para separar os empates. Aqui:

* `codes` traz o valor de cada posição, como um inteiro que cresce com ele (`code`, `ordLt_code`): uma leitura por linha;
* `marks` compara as posições vizinhas e grava um byte: empate, só a mesma partição, outra partição ou **fora de ordem**;
* `ordered` ordena, confere que nenhum byte é o último e devolve a permutação com as ligações (`Links`).

Textos não têm código, e são comparados pelos bytes nas linhas de origem. -/

namespace Tabulean
namespace RankKern
variable {n : Nat} {t : DType}

/-- Um inteiro que cresce com o valor (0 em textos). `NaN` fica no topo, e `-0.0` e `0.0` são iguais. -/
@[inline] def code : (t : DType) → {n : Nat} → t.Store n → Fin n → UInt64
  | .bool, _, s, i => if Bitmap.get s i then 1 else 0
  | .int32, _, s, i => (Buf.get s i).toInt32.toInt64.toUInt64 + 0x8000000000000000
  | .int64, _, s, i => Buf.get s i + 0x8000000000000000
  | .timestamp, _, s, i => Buf.get s i + 0x8000000000000000
  | .float64, _, s, i => Float64Key.okey 0xFFFFFFFFFFFFFFFF (Buf.get s i)
  | .float32, _, s, i => (Float32Key.okey 0xFFFFFFFF (Buf.get s i)).toUInt64
  | .utf8, _, _, _ => 0

/-- **A ordem dos códigos é a do tipo.** -/
theorem ordLt_code (ht : t ≠ .utf8) (s : t.Store n) (i j : Fin n) :
    t.ordLt (t.load s i) (t.load s j) = decide (code t s i < code t s j) := by
  have h64 : ∀ a b : UInt64, decide (a.toInt64 < b.toInt64) = decide (a + 0x8000000000000000 < b + 0x8000000000000000) := fun a b => by
    have := off64_lt a.toInt64 b.toInt64
    rw [UInt64.toUInt64_toInt64, UInt64.toUInt64_toInt64] at this
    exact decide_eq_decide.mpr this.symm
  cases t with
  | bool => show (!Bitmap.get s i && Bitmap.get s j) = decide ((if Bitmap.get s i then 1 else 0 : UInt64) < if Bitmap.get s j then 1 else 0)
            cases Bitmap.get s i <;> cases Bitmap.get s j <;> decide
  | int32 => exact decide_eq_decide.mpr (off32_lt _ _).symm
  | int64 => exact h64 _ _
  | timestamp => exact h64 _ _
  | float64 => exact (Float64Key.okey_lt _ _).symm
  | float32 =>
    refine (Float32Key.okey_lt _ _).symm.trans (decide_eq_decide.mpr ?_)
    show _ ↔ UInt32.toUInt64 _ < UInt32.toUInt64 _
    rw [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  | utf8 => exact absurd rfl ht

/-- O código da linha de cada posição. -/
def codes (t : DType) (s : t.Store n) (perm : ByteArray) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 n :=
  match t, s with
  | .bool, s => Buf.ofFnT n (fun q => code .bool s (permAt perm q)) h T
  | .int32, s => Buf.ofFnT n (fun q => code .int32 s (permAt perm q)) h T
  | .int64, s => Buf.ofFnT n (fun q => code .int64 s (permAt perm q)) h T
  | .timestamp, s => Buf.ofFnT n (fun q => code .timestamp s (permAt perm q)) h T
  | .float64, s => Buf.ofFnT n (fun q => code .float64 s (permAt perm q)) h T
  | .float32, s => Buf.ofFnT n (fun q => code .float32 s (permAt perm q)) h T
  | .utf8, _ => Buf.ofFnT n (fun _ => 0) h T

theorem get_codes (s : t.Store n) (perm : ByteArray) (h : n * 8 < USize.size) (T : Nat) (q : Fin n) :
    (codes t s perm h T).get q = code t s (permAt perm q) := by
  cases t <;> exact Buf.get_ofFnT _ _ _ _ _

/-- Comparação pelos códigos, com os nulos no fim. -/
@[inline] def ccmp (d vi vj : Bool) (a b : UInt64) : Ordering :=
  if vi then if vj then (if (if d then b < a else a < b) then .lt else if (if d then a < b else b < a) then .gt else .eq) else .lt
  else if vj then .gt else .eq

theorem ccmp_eq (ht : t ≠ .utf8) (c : Column t n) (d : Bool) (i j : Fin n) :
    ccmp d (validOf c.valid i) (validOf c.valid j) (code t c.data i) (code t c.data j) = (vkey c d).cmp i j := by
  rw [SortCol.cmp_eq]
  show _ = SortCol.cmpOpt t d true (c.get i) (c.get j)
  rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq]
  cases validOf c.valid i <;> cases validOf c.valid j <;>
    simp only [ccmp, SortCol.cmpOpt, ite_true, ite_false, Bool.false_eq_true, ordLt_code ht]
  cases d <;> simp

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
  if t = .utf8 then
    marksText c d p perm T
  else
    let K := codes t c.data perm h8 T
    match c.valid with
    | none =>
      if p.ng = 1 then bytesOf n (fun q h =>
        mark .eq (ccmp d true true (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩)) T
      else bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark (gcmp p i j) (ccmp d true true (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T
    | some w =>
      if p.ng = 1 then bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark .eq (ccmp d (w.get i) (w.get j) (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T
      else bytesOf n (fun q h => let i := permAt perm ⟨q, by omega⟩; let j := permAt perm ⟨q + 1, h⟩
        mark (gcmp p i j) (ccmp d (w.get i) (w.get j) (K.get ⟨q, by omega⟩) (K.get ⟨q + 1, h⟩)) i j) T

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
    have key := fun i j => ccmp_eq ht c d i j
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
