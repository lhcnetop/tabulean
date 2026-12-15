import Tabulean.Column

/-! # Construir e ler por índice `USize`

`DType.build` dá ao laço a linha como `Fin n`, que é um `Nat`: cada leitura converte o contador para `Nat`, soma
o começo do trecho e converte de volta, com um teste em cada passo. `buildIx` dá o próprio contador, e `loadOff`
lê a partir de um começo já convertido. São as mesmas leituras e escritas: `load_buildIx` e `loadOff_eq`. -/

namespace Tabulean
namespace Buf
variable {α : Type} [Word α]

/-- `ufill`, com a função recebendo o contador. -/
@[specialize] def fillIx {n : Nat} (nU : USize) (hn : nU.toNat = n) (f : (k : USize) → k.toNat < n → α) (k : USize)
    (a : ByteArray) (ha : a.size = n * Word.width α) (hus : a.size < USize.size) :
    {a' : ByteArray // a'.size = n * Word.width α} :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    fillIx nU hn f (k + 1) (Word.uwrite a k (f k hk) ⟨idx_bound ha _ hk, hus⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ha)
      (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else ⟨a, ha⟩
termination_by n - k.toNat
decreasing_by rw [usize_toNat_succ k nU h]; omega

theorem fillIx_eq {n : Nat} (nU : USize) (hn : nU.toNat = n) (f : (k : USize) → k.toNat < n → α) (g : Fin n → α)
    (e : ∀ k h, f k h = g ⟨k.toNat, h⟩) (k : USize) (a : ByteArray) (ha : a.size = n * Word.width α) (hus : a.size < USize.size) :
    fillIx nU hn f k a ha hus = ufill g nU hn k a ha hus := by
  induction k, a, ha, hus using ufill.induct (f := g) (hn := hn) with
  | case1 k a ha hus h hk ih => rw [fillIx, dite_eq_left h, ufill, dite_eq_left h]; simp only [e]; exact ih
  | case2 k a ha hus h => rw [fillIx, dite_eq_right h, ufill, dite_eq_right h]

/-- `ofFn`, com a função recebendo o contador. -/
@[inline] def ofFnIx (n : Nat) (f : (k : USize) → k.toNat < n → α) (h : n * Word.width α < USize.size) : Buf α n :=
  let r := fillIx (USize.ofNat n) (toNat_ofNat_lt (lt_usize_of Word.width_pos h)) f 0
    (ByteArray.replicate (n * Word.width α) 0) (size_replicate _ _) (by rw [size_replicate]; exact h)
  ⟨r.1, r.2, by rw [r.2]; exact h⟩

theorem ofFnIx_eq (n : Nat) (f : (k : USize) → k.toNat < n → α) (g : Fin n → α) (e : ∀ k h, f k h = g ⟨k.toNat, h⟩) (h) :
    ofFnIx n f h = ofFn n g h := by
  rw [ofFn_eq_ofFnU]; simp only [ofFnIx, ofFnU, fillIx_eq _ _ f g e]

/-- O valor `o + k`, com `o` já convertido. -/
@[inline] def getOff {N : Nat} (b : Buf α N) (o : Nat) (oU : USize) (ho : oU = USize.ofNat o) (k : USize) (h : o + k.toNat < N) : α :=
  Word.uread b.bytes (oU + k)
    ⟨by
      have hN := lt_usize_of Word.width_pos (b.size_eq ▸ b.lt_usize)
      have e : oU.toNat = o := by rw [ho]; exact toNat_ofNat_lt (by omega)
      rw [usize_toNat_add_lt _ _ (by omega), e]
      exact idx_bound b.size_eq _ h, b.lt_usize⟩

theorem getOff_eq {N : Nat} (b : Buf α N) (o : Nat) (oU : USize) (ho : oU = USize.ofNat o) (k : USize) (h : o + k.toNat < N) :
    b.getOff o oU ho k h = b.get ⟨o + k.toNat, h⟩ := by
  have hN := lt_usize_of Word.width_pos (b.size_eq ▸ b.lt_usize)
  have e : oU.toNat = o := by rw [ho]; exact toNat_ofNat_lt (by omega)
  simp only [getOff, get, Word.uread_eq]
  rw [usize_toNat_add_lt _ _ (by omega), e]

end Buf

namespace DType

/-- `build`, com a função recebendo o contador. -/
@[inline] def buildIx : (t : DType) → (n : Nat) → ((k : USize) → k.toNat < n → t.Val) → n * 8 < USize.size → t.Store n
  | .bool, n, f, h => Bitmap.ofFn n (fun i => f (USize.ofNat i.val) (by rw [toNat_ofNat_lt (by omega)]; exact i.isLt)) h
  | .int32, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).toUInt32) (by show _ * 4 < _; omega)
  | .int64, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).toUInt64) (by show _ * 8 < _; omega)
  | .float64, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).toBits) (by show _ * 8 < _; omega)
  | .utf8, n, f, h => StrBuf.build n (fun i => f (USize.ofNat i.val) (by rw [toNat_ofNat_lt (by omega)]; exact i.isLt)) h
  | .float32, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).toBits) (by show _ * 4 < _; omega)
  | .timestamp, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).micros.toUInt64) (by show _ * 8 < _; omega)
  | .date, n, f, h => Buf.ofFnIx n (fun k hk => (f k hk).days.toUInt32) (by show _ * 4 < _; omega)

theorem buildIx_eq (t : DType) (n : Nat) (f : (k : USize) → k.toNat < n → t.Val) (g : Fin n → t.Val)
    (e : ∀ k h, f k h = g ⟨k.toNat, h⟩) (h : n * 8 < USize.size) : t.buildIx n f h = t.build n g h := by
  have e' : ∀ (i : Fin n) (h' : (USize.ofNat i.val).toNat < n), f (USize.ofNat i.val) h' = g i := fun i h' => by
    rw [e]; congr 1; exact Fin.ext (toNat_ofNat_lt (by omega))
  cases t
  case bool => simp only [buildIx, build, e']
  case utf8 => simp only [buildIx, build, e']
  all_goals
    simp only [buildIx, build]
    exact Buf.ofFnIx_eq _ _ _ (fun k h => by rw [e]) _

theorem load_buildIx (t : DType) (n : Nat) (f : (k : USize) → k.toNat < n → t.Val) (g : Fin n → t.Val)
    (e : ∀ k h, f k h = g ⟨k.toNat, h⟩) (h : n * 8 < USize.size) (i : Fin n) : t.load (t.buildIx n f h) i = t.canon (g i) := by
  rw [buildIx_eq t n f g e, load_build]

/-- O valor da linha `o + k`, com `o` já convertido. -/
@[inline] def loadOff : (t : DType) → {N : Nat} → t.Store N → (o : Nat) → (oU : USize) → oU = USize.ofNat o → (k : USize) → o + k.toNat < N → t.Val
  | .bool, _, s, o, _, _, k, h => Bitmap.get s ⟨o + k.toNat, h⟩
  | .int32, _, s, o, oU, ho, k, h => (Buf.getOff s o oU ho k h).toInt32
  | .int64, _, s, o, oU, ho, k, h => (Buf.getOff s o oU ho k h).toInt64
  | .float64, _, s, o, oU, ho, k, h => Float.ofBits (Buf.getOff s o oU ho k h)
  | .utf8, _, s, o, _, _, k, h => StrBuf.load s ⟨o + k.toNat, h⟩
  | .float32, _, s, o, oU, ho, k, h => Float32.ofBits (Buf.getOff s o oU ho k h)
  | .timestamp, _, s, o, oU, ho, k, h => ⟨(Buf.getOff s o oU ho k h).toInt64⟩
  | .date, _, s, o, oU, ho, k, h => ⟨(Buf.getOff s o oU ho k h).toInt32⟩

theorem loadOff_eq (t : DType) {N : Nat} (s : t.Store N) (o : Nat) (oU : USize) (ho : oU = USize.ofNat o) (k : USize) (h : o + k.toNat < N) :
    t.loadOff s o oU ho k h = t.load s ⟨o + k.toNat, h⟩ := by
  cases t <;> first | rfl | simp only [loadOff, load, Buf.getOff_eq]

end DType
end Tabulean
