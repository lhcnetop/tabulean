import Tabulean.Compute.Concat
import Tabulean.Compute.Agg

/-! # Colunas calculadas por blocos de linhas, em paralelo

`Column.slice c q len` é o trecho de `len` linhas a partir da linha `8 * q`. O começo é múltiplo de 8
para que os bitmaps também sejam cortados por bytes: nada é deslocado nem lido valor a valor.

`Column.blocks f T seq` calcula uma coluna de `n` linhas em blocos de `blockSize`, em `T` tarefas, e
junta os resultados com `Column.cat?`. `f q len` deve dar as linhas `8 * q … 8 * q + len - 1` de `seq`,
a mesma coluna calculada de uma vez. `seq` só é usada se `cat?` recusar (texto de 2 GiB ou mais).
`get_blocks`: o resultado tem os valores de `seq`. -/

namespace Tabulean

theorem extract_parts (a : ByteArray) {i j : Nat} (h : i ≤ j) (hj : j ≤ a.size) :
    a = a.extract 0 i ++ (a.extract i j ++ a.extract j a.size) := by
  rw [← ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right h,
    ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hj, ByteArray.extract_zero_size]

theorem ofFn_fun {β : Type} {n : Nat} {f g : Fin n → β} (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have e := congrArg (fun l : List β => l[i.val]?) h
  simpa using e

instance : Cat.WordAppend UInt8 where
  left a b i h _ := by
    show W8.read _ _ = W8.read _ _
    have h : i * 1 + 1 ≤ a.size := h
    rw [Cat.read_append, if_pos (by omega)]
  right a b k i ha _ _ := by
    show W8.read _ _ = W8.read _ _
    have ha : a.size = k * 1 := ha
    rw [Cat.read_append, if_neg (by omega)]; congr 1; omega

namespace Buf
variable {α : Type} [Word α]

/-- As palavras `lo … lo + len - 1`, por cópia de bytes. -/
def slice {n : Nat} (b : Buf α n) (lo len : Nat) (h : lo + len ≤ n) : Buf α len where
  bytes := b.bytes.extract (lo * Word.width α) ((lo + len) * Word.width α)
  size_eq := by
    have := Nat.mul_le_mul_right (Word.width α) h
    rw [ByteArray.size_extract, b.size_eq, Nat.min_eq_left this, Nat.add_mul, Nat.add_sub_cancel_left]
  lt_usize := by
    have := b.lt_usize
    rw [ByteArray.size_extract]; omega

theorem get_slice [Cat.WordAppend α] {n : Nat} (b : Buf α n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (b.slice lo len h).get i = b.get ⟨lo + i.val, by omega⟩ := by
  have hw := Nat.mul_le_mul_right (Word.width α) h
  have e := extract_parts b.bytes (i := lo * Word.width α) (j := (lo + len) * Word.width α)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (by rw [b.size_eq]; exact hw)
  have hs := b.lt_usize
  have hi : i.val * Word.width α + Word.width α ≤ (b.slice lo len h).bytes.size := by
    rw [(b.slice lo len h).size_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt
  show Word.read (b.slice lo len h).bytes i.val = Word.read b.bytes (lo + i.val)
  have hs' := hs
  rw [e] at hs' ⊢
  have h0 : (b.bytes.extract 0 (lo * Word.width α)).size = lo * Word.width α := by
    have := Nat.mul_le_mul_right (Word.width α) (Nat.le_trans (Nat.le_add_right lo len) h)
    rw [ByteArray.size_extract, b.size_eq]; omega
  have hs2 := hs'
  rw [ByteArray.size_append] at hs2
  rw [Cat.WordAppend.right _ _ lo i.val h0 (by
      rw [ByteArray.size_append]; exact Nat.le_trans hi (Nat.le_add_right _ _)) hs']
  exact (Cat.WordAppend.left _ _ _ hi (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hs2)).symm

end Buf

/-- Os bits `8 * q … 8 * q + len - 1`. -/
def Bitmap.slice {n : Nat} (b : Bitmap n) (q len : Nat) (h : 8 * q + len ≤ n) : Bitmap len :=
  Buf.slice b q ((len + 7) / 8) (by omega)

theorem Bitmap.get_slice {n : Nat} (b : Bitmap n) (q len : Nat) (h : 8 * q + len ≤ n) (i : Fin len) :
    (b.slice q len h).get i = b.get ⟨8 * q + i.val, by omega⟩ := by
  unfold Bitmap.get Bitmap.slice
  rw [Buf.get_slice]
  congr 1
  · congr 2; show q + i.val / 8 = (8 * q + i.val) / 8; omega
  · show i.val % 8 = (8 * q + i.val) % 8; omega

namespace StrBuf

/-- O trecho com os bytes do original, sem cópia do texto. -/
def view {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) : StrBuf len where
  offsets := s.offsets.slice lo (len + 1) (by omega)
  data := s.data
  boxed := s.boxed.map fun a => Array.ofFn (n := len) fun i => a.getD (lo + i.val) ""

theorem load_view {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.view lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  unfold load view
  cases s.boxed with
  | some a => simp [Array.getD]
  | none =>
    show loadArrow _ _ = loadArrow _ _
    unfold loadArrow start stop
    simp only [Buf.get_slice]; rfl

/-- O trecho com os próprios bytes. Assim, o que se faz com o texto inteiro (`StrBuf.clean`) custa o
tamanho do trecho. -/
def sub {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) : StrBuf len :=
  (Cat.catStr? [⟨len, s.view lo len h⟩] len).getD (s.view lo len h)

theorem load_sub {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.sub lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  rw [← load_view s lo len h i]
  unfold sub
  cases hc : Cat.catStr? [⟨len, s.view lo len h⟩] len with
  | none => rfl
  | some b =>
    have hm : (len + 1) * 4 < USize.size := by
      have h1 : s.offsets.bytes.size = (n + 1) * 4 := s.offsets.size_eq
      have := s.offsets.lt_usize
      omega
    have e := Cat.strL_catStr? hm hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Cat.strL] at e
    exact ofFn_fun e i

end StrBuf

/-- Os valores `8 * q … 8 * q + len - 1`. -/
def DType.slice : (t : DType) → {n : Nat} → t.Store n → (q len : Nat) → 8 * q + len ≤ n → t.Store len
  | .bool, _, s, q, len, h => Bitmap.slice s q len h
  | .int32, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .int64, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .float64, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .utf8, _, s, q, len, h => StrBuf.sub s (8 * q) len h
  | .float32, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .timestamp, _, s, q, len, h => Buf.slice s (8 * q) len h

theorem DType.load_slice (t : DType) {n : Nat} (s : t.Store n) (q len : Nat) (h : 8 * q + len ≤ n) (i : Fin len) :
    t.load (t.slice s q len h) i = t.load s ⟨8 * q + i.val, by omega⟩ := by
  cases t
  case bool => exact Bitmap.get_slice s q len h i
  case utf8 => exact StrBuf.load_sub s _ len h i
  case int32 => exact congrArg UInt32.toInt32 (Buf.get_slice (α := UInt32) s _ len h i)
  case int64 => exact congrArg UInt64.toInt64 (Buf.get_slice (α := UInt64) s _ len h i)
  case float64 => exact congrArg Float.ofBits (Buf.get_slice (α := UInt64) s _ len h i)
  case float32 => exact congrArg Float32.ofBits (Buf.get_slice (α := UInt32) s _ len h i)
  case timestamp => exact congrArg (fun x : UInt64 => (⟨x.toInt64⟩ : Timestamp)) (Buf.get_slice (α := UInt64) s _ len h i)

namespace Column
variable {t : DType} {n : Nat}

/-- As linhas `8 * q … 8 * q + len - 1`, por cópia de bytes. -/
def slice (c : Column t n) (q len : Nat) (h : 8 * q + len ≤ n) : Column t len where
  data := t.slice c.data q len h
  valid := c.valid.map fun v => v.slice q len h

/-- **Especificação de `slice`**. -/
theorem get_slice (c : Column t n) (q len : Nat) (h : 8 * q + len ≤ n) (i : Fin len) :
    (c.slice q len h).get i = c.get ⟨8 * q + i.val, by omega⟩ := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none => simp only [slice, get, Option.map_none, DType.load_slice]
  | some v => simp only [slice, get, Option.map_some, DType.load_slice, Bitmap.get_slice]

/-- Linhas do bloco `b`. -/
@[inline] def blockLen (n b : Nat) : Nat := min blockSize (n - 8 * (b * 8192))

theorem blockLen_le {n : Nat} (b : Fin (nBlocks n)) : 8 * (b.val * 8192) + blockLen n b.val ≤ n := by
  have := b.isLt; unfold nBlocks blockSize at this; unfold blockLen blockSize; omega

/-- Os blocos, em ordem, calculados em `T` tarefas. -/
def pieces (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat) : Pieces (Column t) :=
  (parCombine (nBlocks n) (fun b => (⟨blockLen n b.val, f (b.val * 8192) _ (blockLen_le b)⟩ : (m : Nat) × Column t m))
    Array.push #[] T).toList

theorem toL_pieces (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat) (g : Fin n → Option t.Val)
    (hf : ∀ q len h i, (f q len h).get i = g ⟨8 * q + i.val, by omega⟩) :
    (pieces f T).flatMap (fun p => p.2.toL) = List.ofFn g := by
  unfold pieces
  rw [parCombine_eq]
  have key : ∀ b, b ≤ nBlocks n →
      (foldR (n := nBlocks n) (fun (acc : Array ((m : Nat) × Column t m)) b =>
        acc.push ⟨blockLen n b.val, f (b.val * 8192) _ (blockLen_le b)⟩) 0 b #[]).toList.flatMap (fun p => p.2.toL)
        = (List.ofFn g).take (b * 65536) := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; simp
    | succ b ih =>
      rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), foldR_step _ b (b + 1) _ (by omega) (by omega),
        foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega), Array.toList_push, List.flatMap_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hb' := hb
      unfold nBlocks blockSize at hb'
      apply List.ext_getElem
      · simp [blockLen, blockSize]; omega
      · intro i h1 h2
        simp only [List.length_take, List.length_ofFn] at h2
        rw [List.getElem_append]
        split
        · simp
        · rename_i hi
          simp only [List.length_take, List.length_ofFn] at hi
          simp only [toL, List.getElem_ofFn, List.getElem_take, List.length_take, List.length_ofFn, hf]
          congr 2; omega
  rw [key _ (Nat.le_refl _), List.take_of_length_le]
  rw [List.length_ofFn]; exact nBlocks_cover n

/-- A coluna `seq ()` calculada por blocos, em `T` tarefas. -/
def blocks (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat) (seq : Unit → Column t n) : Column t n :=
  if T ≤ 1 ∨ n ≤ blockSize then seq ()
  else (cat? (pieces f T) n).getD (seq ())

/-- **Especificação de `blocks`**. -/
theorem get_blocks (hn : n * 8 < USize.size) (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat)
    (seq : Unit → Column t n) (hf : ∀ q len h i, (f q len h).get i = (seq ()).get ⟨8 * q + i.val, by omega⟩) (i : Fin n) :
    (blocks f T seq).get i = (seq ()).get i := by
  unfold blocks
  split
  · rfl
  · cases hc : cat? (pieces f T) n with
    | none => rfl
    | some c =>
      have e := (toL_cat? hn hc).trans (toL_pieces f T _ hf)
      exact ofFn_fun e i

end Column
end Tabulean
