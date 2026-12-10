import Frame.Word

/-! Buffer de `n` palavras de largura fixa (o "values buffer" do Arrow).

A única operação de construção é `ofFn`; todo o resto (gather, map, zip) é definido por
ela, então as especificações saem de um único lema: `get_ofFn`. -/

namespace Frame

structure Buf (α : Type) [Word α] (n : Nat) where
  bytes : ByteArray
  size_eq : bytes.size = n * Word.width α
  lt_usize : bytes.size < USize.size

namespace Buf
variable {α : Type} [Word α]

@[inline] def get {n : Nat} (b : Buf α n) (i : Fin n) : α := Word.read b.bytes i.val

/-- Escreve `f i` para `i ∈ [k, n)`. Recursão de cauda (vira laço em C). -/
@[specialize] def fill {n : Nat} (f : Fin n → α) (k : Nat) (a : ByteArray)
    (ha : a.size = n * Word.width α) : {a' : ByteArray // a'.size = n * Word.width α} :=
  if h : k < n then
    fill f (k + 1) (Word.write a k (f ⟨k, h⟩)) (by rw [Word.size_write]; exact ha)
  else ⟨a, ha⟩
termination_by n - k

theorem fill_spec {n : Nat} (f : Fin n → α) (k : Nat) (a : ByteArray)
    (ha : a.size = n * Word.width α) (hus : a.size < USize.size) (j : Nat) (hj : j < n) :
    Word.read (fill f k a ha).1 j = if k ≤ j then f ⟨j, hj⟩ else Word.read a j := by
  induction k, a, ha using fill.induct (f := f) with
  | case1 k a ha hk ih =>
    rw [fill, dif_pos hk]
    rw [ih (by rw [Word.size_write]; exact hus)]
    by_cases hkj : k = j
    · subst hkj
      simp only [Nat.le_refl, if_true, Nat.not_succ_le_self, if_false]
      apply Word.read_write_self _ _ _ _ hus
      rw [ha]; exact Nat.mul_le_mul_right _ hk
    · rw [Word.read_write_ne _ _ _ _ hkj]
      by_cases h1 : k + 1 ≤ j
      · simp [h1, show k ≤ j by omega]
      · simp [h1, show ¬ k ≤ j by omega]
  | case2 k a ha hk =>
    rw [fill, dif_neg hk]
    simp [show ¬ k ≤ j by omega]

theorem size_replicate (n : Nat) (v : UInt8) : (ByteArray.replicate n v).size = n := by
  simp [ByteArray.replicate, ByteArray.size]

/-- Constrói um buffer a partir de uma função. -/
@[inline] def ofFn (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) : Buf α n :=
  let r := fill f 0 (ByteArray.replicate (n * Word.width α) 0) (size_replicate _ _)
  ⟨r.1, r.2, by rw [r.2]; exact h⟩

@[simp] theorem get_ofFn (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) (i : Fin n) :
    (ofFn n f h).get i = f i := by
  simp only [get, ofFn]
  rw [fill_spec _ _ _ _ (by rw [size_replicate]; exact h) _ i.isLt]
  simp

/-- Leitura por índices (o `take` do Arrow / `gather` do polars). -/
@[inline] def gather {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n) (h : m * Word.width α < USize.size) :
    Buf α m :=
  ofFn m (fun i => b.get (idx i)) h

@[simp] theorem get_gather {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    (b.gather idx h).get i = b.get (idx i) := by
  simp [gather]

end Buf
end Frame
