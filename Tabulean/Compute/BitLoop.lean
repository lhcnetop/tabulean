import Tabulean.Column

/-! # Bitmap a partir de uma função, com menos testes de limite

`Bitmap.ofFn` testa se cada uma das 8 linhas de um byte existe. `Bitmap.ofFnB` é igual a ela (`ofFnB_eq`), mas
faz o teste uma vez por byte. `DType.buildB` é o `DType.build` que a usa nas colunas `bool`. -/

namespace Tabulean

/-- `Bitmap.ofFn` com um teste de limite por byte. -/
@[inline] def Bitmap.ofFnB (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) : Bitmap n :=
  Buf.ofFn ((n + 7) / 8) (fun q =>
    let j := 8 * q.val
    if hj : j + 7 < n then
      pack8 (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) (f ⟨j + 2, by omega⟩) (f ⟨j + 3, by omega⟩)
        (f ⟨j + 4, by omega⟩) (f ⟨j + 5, by omega⟩) (f ⟨j + 6, by omega⟩) (f ⟨j + 7, hj⟩)
    else tail f j)
    (by show (n + 7) / 8 * 1 < USize.size; omega)
where
  /-- O último byte. -/
  @[specialize] tail {n : Nat} (f : Fin n → Bool) (j : Nat) : UInt8 :=
    pack8 (Bitmap.ext f j) (Bitmap.ext f (j+1)) (Bitmap.ext f (j+2)) (Bitmap.ext f (j+3))
      (Bitmap.ext f (j+4)) (Bitmap.ext f (j+5)) (Bitmap.ext f (j+6)) (Bitmap.ext f (j+7))

theorem Bitmap.ofFnB_eq (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) : ofFnB n f h = ofFn n f h := by
  unfold ofFnB ofFn
  congr 1; funext q
  simp only
  split
  · rename_i hj
    have e : ∀ k (hk : k < n), Bitmap.ext f k = f ⟨k, hk⟩ := fun k hk => by unfold Bitmap.ext; rw [dif_pos hk]
    rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega), e _ hj]
  · rfl

/-- `DType.build`, com `Bitmap.ofFnB` nas colunas `bool`. -/
@[inline] def DType.buildB : (t : DType) → (n : Nat) → (Fin n → t.Val) → n * 8 < USize.size → t.Store n
  | .bool, n, f, h => Bitmap.ofFnB n f h
  | t, n, f, h => t.build n f h

theorem DType.buildB_eq (t : DType) (n : Nat) (f : Fin n → t.Val) (h) : t.buildB n f h = t.build n f h := by
  cases t <;> first | rfl | exact Bitmap.ofFnB_eq n f h

@[simp] theorem DType.load_buildB (t : DType) (n : Nat) (f : Fin n → t.Val) (h) (i : Fin n) :
    t.load (t.buildB n f h) i = t.canon (f i) := by rw [t.buildB_eq, t.load_build]

end Tabulean
