import Tabulean.Compute.BufIx

/-! # Bitmap a partir de uma função, com menos testes de limite

`Bitmap.ofFn` testa se cada uma das 8 linhas de um byte existe. `Bitmap.ofFnB` é igual a ela (`ofFnB_eq`), mas
faz o teste uma vez por byte. `DType.buildB` é o `DType.build` que a usa nas colunas `bool`. `Bitmap.ofFnIx` também é igual a
ela (`ofFnIx_eq`), e dá a cada linha o contador `USize` em vez de um `Fin n`, que é um `Nat`: sem as conversões, o laço de uma
comparação leva menos da metade do tempo. -/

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

/-- `Bitmap.ofFnB`, com a função recebendo o contador. -/
@[inline] def Bitmap.ofFnIx (n : Nat) (f : (k : USize) → k.toNat < n → Bool) (h : n * 8 < USize.size) : Bitmap n :=
  let nU := USize.ofNat n
  have hn : nU.toNat = n := toNat_ofNat_lt (by omega)
  Buf.ofFnIx ((n + 7) / 8) (fun q hq =>
    let j := q * 8
    have hj : j.toNat = q.toNat * 8 := usize_toNat_mulc q 8 (by decide) (by omega)
    have a : ∀ r : Nat, r < 8 → (j + USize.ofNat r).toNat = j.toNat + r := fun r hr => by
      have hr' : (USize.ofNat r).toNat = r := toNat_ofNat_lt (by omega)
      rw [usize_toNat_add_lt _ _ (by omega), hr']
    if h7 : j + 7 < nU then
      have h7 : j.toNat + 7 < n := by have := USize.lt_iff_toNat_lt.mp h7; rw [hn] at this; rw [← a 7 (by decide)]; exact this
      pack8 (f j (by omega)) (f (j + 1) (by rw [show (j + 1).toNat = _ from a 1 (by decide)]; omega))
        (f (j + 2) (by rw [show (j + 2).toNat = _ from a 2 (by decide)]; omega)) (f (j + 3) (by rw [show (j + 3).toNat = _ from a 3 (by decide)]; omega))
        (f (j + 4) (by rw [show (j + 4).toNat = _ from a 4 (by decide)]; omega)) (f (j + 5) (by rw [show (j + 5).toNat = _ from a 5 (by decide)]; omega))
        (f (j + 6) (by rw [show (j + 6).toNat = _ from a 6 (by decide)]; omega)) (f (j + 7) (by rw [show (j + 7).toNat = _ from a 7 (by decide)]; omega))
    else last f h j)
    (by show (n + 7) / 8 * 1 < USize.size; omega)
where
  /-- O último byte. -/
  @[specialize] last {n : Nat} (f : (k : USize) → k.toNat < n → Bool) (h : n * 8 < USize.size) (j : USize) : UInt8 :=
    Bitmap.ofFnB.tail (fun i : Fin n => f (USize.ofNat i.val) (by rw [toNat_ofNat_lt (by omega)]; exact i.isLt)) j.toNat

theorem Bitmap.ofFnIx_eq (n : Nat) (f : (k : USize) → k.toNat < n → Bool) (g : Fin n → Bool) (e : ∀ k h, f k h = g ⟨k.toNat, h⟩)
    (h : n * 8 < USize.size) : ofFnIx n f h = ofFn n g h := by
  rw [← ofFnB_eq]
  unfold ofFnIx ofFnB
  refine Buf.ofFnIx_eq _ _ _ (fun q hq => ?_) _
  have hj : (q * 8).toNat = q.toNat * 8 := usize_toNat_mulc q 8 (by decide) (by omega)
  have a : ∀ r : Nat, r < 8 → (q * 8 + USize.ofNat r).toNat = 8 * q.toNat + r := fun r hr => by
    have hr' : (USize.ofNat r).toNat = r := toNat_ofNat_lt (by omega)
    rw [usize_toNat_add_lt _ _ (by omega), hr']; omega
  have hn : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have c : q * 8 + 7 < USize.ofNat n ↔ 8 * q.toNat + 7 < n := by
    rw [USize.lt_iff_toNat_lt, hn, show (q * 8 + 7).toNat = _ from a 7 (by decide)]
  have g' : ∀ (k : USize) (h : k.toNat < n) (i : Nat) (hi : i < n), k.toNat = i → f k h = g ⟨i, hi⟩ := fun k h i hi x => by
    subst x; exact e k h
  simp only
  split
  · rename_i h7
    have h7' := c.mp h7
    rw [dite_eq_left h7']
    rw [g' _ _ (8 * q.toNat) (by omega) (by omega), g' (q * 8 + 1) _ (8 * q.toNat + 1) (by omega) (a 1 (by decide)), g' (q * 8 + 2) _ (8 * q.toNat + 2) (by omega) (a 2 (by decide)),
      g' (q * 8 + 3) _ (8 * q.toNat + 3) (by omega) (a 3 (by decide)), g' (q * 8 + 4) _ (8 * q.toNat + 4) (by omega) (a 4 (by decide)), g' (q * 8 + 5) _ (8 * q.toNat + 5) (by omega) (a 5 (by decide)),
      g' (q * 8 + 6) _ (8 * q.toNat + 6) (by omega) (a 6 (by decide)), g' (q * 8 + 7) _ (8 * q.toNat + 7) (by omega) (a 7 (by decide))]
  · rename_i h7
    rw [dite_eq_right (mt c.mpr h7)]
    unfold ofFnIx.last
    rw [hj, Nat.mul_comm]
    congr 1; funext i
    exact g' _ _ i.val i.isLt (toNat_ofNat_lt (by omega))

theorem Bitmap.get_ofFnIx (n : Nat) (f : (k : USize) → k.toNat < n → Bool) (g : Fin n → Bool) (e : ∀ k h, f k h = g ⟨k.toNat, h⟩)
    (h : n * 8 < USize.size) (i : Fin n) : (ofFnIx n f h).get i = g i := by rw [ofFnIx_eq n f g e, get_ofFn]

end Tabulean
