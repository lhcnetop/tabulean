import Tabulean.Word

/-! Buffer de `n` palavras de largura fixa (o "values buffer" do Arrow).

A única operação de construção é `ofFn`; todo o resto (gather, map, zip) é definido por
ela, então as especificações saem de um único lema: `get_ofFn`. -/

namespace Tabulean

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

/-! ### Caminho rápido (ligado à especificação por `@[csimp]`)

Os laços acima usam `Nat` e `Word.read`/`write` com teste de limites em runtime. Abaixo as
mesmas escritas, na mesma ordem, com contador `USize` e `Word.uread`/`uwrite` (limites
provados). Como são *as mesmas escritas*, a igualdade é por indução direta e o compilador
troca a versão de especificação pela rápida em todo o programa. -/

theorem idx_bound {n w : Nat} {a : ByteArray} (ha : a.size = n * w) (i : Nat) (hi : i < n) :
    i * w + w ≤ a.size := by
  rw [ha, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi

theorem lt_usize_of {n w : Nat} (hw : 0 < w) (h : n * w < USize.size) : n < USize.size :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n hw) h

/-- `get` sem teste de limites. -/
@[inline] def getU {n : Nat} (b : Buf α n) (i : Fin n) : α :=
  Word.uread b.bytes (USize.ofNat i.val)
    ⟨by
      rw [toNat_ofNat_lt (Nat.lt_trans i.isLt (lt_usize_of Word.width_pos (b.size_eq ▸ b.lt_usize)))]
      exact idx_bound b.size_eq _ i.isLt, b.lt_usize⟩

@[csimp] theorem get_eq_getU : @get = @getU := by
  funext α _ n b i
  simp only [get, getU, Word.uread_eq]
  rw [toNat_ofNat_lt (Nat.lt_trans i.isLt (lt_usize_of Word.width_pos (b.size_eq ▸ b.lt_usize)))]

/-- `fill` com contador `USize` e escrita sem teste de limites. -/
@[specialize] def ufill {n : Nat} (f : Fin n → α) (nU : USize) (hn : nU.toNat = n) (k : USize)
    (a : ByteArray) (ha : a.size = n * Word.width α) (hus : a.size < USize.size) :
    {a' : ByteArray // a'.size = n * Word.width α} :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    ufill f nU hn (k + 1) (Word.uwrite a k (f ⟨k.toNat, hk⟩) ⟨idx_bound ha _ hk, hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ha)
      (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨a, ha⟩
termination_by n - k.toNat
decreasing_by rw [usize_toNat_succ k nU h]; omega

theorem ufill_eq {n : Nat} (f : Fin n → α) (nU : USize) (hn : nU.toNat = n) (k : USize)
    (a : ByteArray) (ha : a.size = n * Word.width α) (hus : a.size < USize.size) :
    ufill f nU hn k a ha hus = fill f k.toNat a ha := by
  induction k, a, ha, hus using ufill.induct (f := f) (hn := hn) with
  | case1 k a ha hus h hk ih =>
    rw [ufill, dif_pos h, ih]
    conv => rhs; rw [fill, dif_pos hk]
    congr 1
    · exact usize_toNat_succ k nU h
    · exact Word.uwrite_eq ..
  | case2 k a ha hus h =>
    rw [ufill, dif_neg h]
    conv => rhs; rw [fill, dif_neg (by rw [← hn]; exact fun h' => h (USize.lt_iff_toNat_lt.mpr h'))]

@[inline] def ofFnU (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) : Buf α n :=
  let r := ufill f (USize.ofNat n) (toNat_ofNat_lt (lt_usize_of Word.width_pos h)) 0
    (ByteArray.replicate (n * Word.width α) 0) (size_replicate _ _) (by rw [size_replicate]; exact h)
  ⟨r.1, r.2, by rw [r.2]; exact h⟩

@[csimp] theorem ofFn_eq_ofFnU : @ofFn = @ofFnU := by
  funext α _ n f h
  simp only [ofFn, ofFnU, ufill_eq]
  rfl

/-- Leitura por índices (o `take` do Arrow / `gather` do polars). -/
@[inline] def gather {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n) (h : m * Word.width α < USize.size) :
    Buf α m :=
  ofFn m (fun i => b.get (idx i)) h

@[simp] theorem get_gather {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    (b.gather idx h).get i = b.get (idx i) := by
  simp [gather]

end Buf
end Tabulean
