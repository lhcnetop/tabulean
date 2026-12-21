import Tabulean.Compute.Lanes

/-! # Colunas calculadas por blocos de linhas, em paralelo

`Column.slice c q len` é o trecho de `len` linhas a partir da linha `8 * q`. O começo é múltiplo de 8
para que os bitmaps também sejam cortados por bytes: nada é deslocado nem lido valor a valor.

`Column.blocks f T seq` calcula uma coluna de `n` linhas em blocos de `blockSize`, em `T` filas
(`Compute/Lanes.lean`), e junta os resultados com `Column.catT?`. `f q len` deve dar as linhas `8 * q … 8 * q + len - 1` de `seq`,
a mesma coluna calculada de uma vez. `seq` só é usada se `catT?` recusar (texto de 2 GiB ou mais).
`get_blocks`: o resultado tem os valores de `seq`. -/

namespace Tabulean

theorem extract_parts (a : ByteArray) {i j : Nat} (h : i ≤ j) (hj : j ≤ a.size) :
    a = a.extract 0 i ++ (a.extract i j ++ a.extract j a.size) := by
  rw [← ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right h,
    ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hj, ByteArray.extract_zero_size]

theorem ofFn_fun {β : Type} {n : Nat} {f g : Fin n → β} (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have e := congrArg (fun l : List β => l[i.val]?) h
  simpa using e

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

/-- O trecho com os bytes do original, sem cópia do texto. -/
def TextBuf.view {n : Nat} (s : TextBuf n) (lo len : Nat) (h : lo + len ≤ n) : TextBuf len where
  offsets := s.offsets.slice lo (len + 1) (by omega)
  data := s.data
  facts := s.facts

theorem TextBuf.load_view {n : Nat} (s : TextBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.view lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  unfold load view start stop
  simp only [Buf.get_slice]; rfl

/-- O trecho com os próprios bytes. Assim, o que se faz com o texto inteiro (`TextBuf.clean`) custa o
tamanho do trecho. -/
def TextBuf.sub {n : Nat} (s : TextBuf n) (lo len : Nat) (h : lo + len ≤ n) : TextBuf len :=
  (Cat.catF? [⟨len, s.view lo len h⟩] len).getD (s.view lo len h)

theorem TextBuf.load_sub {n : Nat} (s : TextBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.sub lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  rw [← load_view s lo len h i]
  unfold sub
  cases hc : Cat.catF? [⟨len, s.view lo len h⟩] len with
  | none => rfl
  | some b =>
    have hm : (len + 1) * 4 < USize.size := by
      have h1 : s.offsets.bytes.size = (n + 1) * 4 := s.offsets.size_eq
      have := s.offsets.lt_usize
      omega
    have e := Cat.strL_catF? hm hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Cat.strL] at e
    exact ofFn_fun e i

namespace StrBuf

/-- `TextBuf.view`, em qualquer forma. -/
def view {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) : StrBuf len :=
  match s with
  | .plain b => .plain (b.view lo len h)
  | .dict codes vals u => .dict (codes.slice lo len h) vals u
  | .boxed a => .boxed (Array.ofFn (n := len) fun i => a.getD (lo + i.val) "")

theorem load_view {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.view lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  cases s with
  | plain b => exact b.load_view lo len h i
  | dict codes vals u =>
    show codeText vals _ = codeText vals _
    rw [Buf.get_slice]
  | boxed a => simp [load, view, Array.getD]

/-- `TextBuf.sub`, em qualquer forma. -/
def sub {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) : StrBuf len :=
  match s with
  | .plain b => .plain (b.sub lo len h)
  | .dict .. | .boxed _ => s.view lo len h

theorem load_sub {n : Nat} (s : StrBuf n) (lo len : Nat) (h : lo + len ≤ n) (i : Fin len) :
    (s.sub lo len h).load i = s.load ⟨lo + i.val, by omega⟩ := by
  cases s with
  | plain b => exact b.load_sub lo len h i
  | dict codes vals u => exact load_view (.dict codes vals u) lo len h i
  | boxed a => exact load_view (.boxed a) lo len h i

end StrBuf

/-- Os valores `8 * q … 8 * q + len - 1`. -/
def Layout.slice : (l : Layout) → {n : Nat} → l.Store n → (q len : Nat) → 8 * q + len ≤ n → l.Store len
  | .bit, _, s, q, len, h => Bitmap.slice s q len h
  | .w8, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .w16, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .w32, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .w64, _, s, q, len, h => Buf.slice s (8 * q) len h
  | .str, _, s, q, len, h => StrBuf.sub s (8 * q) len h

theorem Layout.load_slice (l : Layout) {n : Nat} (s : l.Store n) (q len : Nat) (h : 8 * q + len ≤ n) (i : Fin len) :
    l.load (l.slice s q len h) i = l.load s ⟨8 * q + i.val, by omega⟩ := by
  cases l
  case bit => exact Bitmap.get_slice s q len h i
  case str => exact StrBuf.load_sub s _ len h i
  all_goals exact Buf.get_slice s _ len h i

def DType.slice (t : DType) {n : Nat} (s : t.Store n) (q len : Nat) (h : 8 * q + len ≤ n) : t.Store len := t.layout.slice s q len h

theorem DType.load_slice (t : DType) {n : Nat} (s : t.Store n) (q len : Nat) (h : 8 * q + len ≤ n) (i : Fin len) :
    t.load (t.slice s q len h) i = t.load s ⟨8 * q + i.val, by omega⟩ := by
  rw [load_eq, load_eq, slice, Layout.load_slice]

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

/-- As linhas do bloco `b`. -/
@[inline] def piece (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (b : Fin (nBlocks n)) : (m : Nat) × Column t m :=
  ⟨blockLen n b.val, f (b.val * 8192) _ (blockLen_le b)⟩

theorem toL_pieces (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat) (g : Fin n → Option t.Val)
    (hf : ∀ q len h i, (f q len h).get i = g ⟨8 * q + i.val, by omega⟩) :
    ((lanes (nBlocks n) T (piece f)).map Task.get).flatMap (fun p => p.2.toL) = List.ofFn g := by
  rw [lanes_get]
  refine flatMap_ofFn_blocks _ _ _ (by simp) fun b => ?_
  have := blockLen_le b
  apply List.ext_getElem
  · simp [piece, blockLen, blockSize]; omega
  · intro i h1 h2
    simp only [toL, piece, List.getElem_ofFn, hf, List.getElem_take, List.getElem_drop]
    congr 2; unfold blockSize; omega

/-- A coluna `seq ()` calculada por blocos, em `T` tarefas. -/
def blocks (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat) (seq : Unit → Column t n) : Column t n :=
  if T ≤ 1 ∨ n ≤ blockSize then seq ()
  else (catT? (lanes (nBlocks n) T (piece f)) n).getD (seq ())

/-- **Especificação de `blocks`**. -/
theorem get_blocks (hn : n * 8 < USize.size) (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (T : Nat)
    (seq : Unit → Column t n) (hf : ∀ q len h i, (f q len h).get i = (seq ()).get ⟨8 * q + i.val, by omega⟩) (i : Fin n) :
    (blocks f T seq).get i = (seq ()).get i := by
  unfold blocks
  split
  · rfl
  · rw [catT?_eq]
    cases hc : cat? ((lanes (nBlocks n) T (piece f)).map Task.get) n with
    | none => rfl
    | some c =>
      have e := (toL_cat? hn hc).trans (toL_pieces f T _ hf)
      exact ofFn_fun e i

/-! ## Cortes escolhidos por quem chama -/

/-- As linhas `8 * q … 8 * q + len - 1`. -/
structure Span8 (n : Nat) where
  q : Nat
  len : Nat
  h : 8 * q + len ≤ n

/-- Trechos que cobrem as linhas a partir de `8 * q`. `next q` diz onde termina o trecho que começa em `q`; todo trecho tem de 8 a
`blockSize` linhas (o último pode ter menos), seja qual for a resposta. -/
def spans (n : Nat) (next : Nat → Nat) (q : Nat) : List (Span8 n) :=
  if h : n ≤ 8 * q then []
  else
    let q' := max (q + 1) (min (next q) (q + 8192))
    if h' : n ≤ 8 * q' then [⟨q, n - 8 * q, by omega⟩]
    else ⟨q, 8 * (q' - q), by omega⟩ :: spans n next q'
termination_by n - 8 * q

theorem spans_cover {β : Type} {n : Nat} (g : Fin n → β) (next : Nat → Nat) (q : Nat) :
    (spans n next q).flatMap (fun p => List.ofFn fun i : Fin p.len => g ⟨8 * p.q + i.val, by have := p.h; omega⟩) = (List.ofFn g).drop (8 * q) := by
  induction q using spans.induct (n := n) (next := next) with
  | case1 q h => unfold spans; rw [dite_eq_left h]; symm; simpa using h
  | case2 q h q' h' =>
    unfold spans; rw [dite_eq_right h]
    simp only
    rw [dite_eq_left h']
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  | case3 q h q' h' ih =>
    unfold spans; rw [dite_eq_right h]
    simp only
    rw [dite_eq_right h', List.flatMap_cons, ih]
    have hq : q < q' := by simp only [q']; omega
    have e : (List.ofFn fun i : Fin (8 * (q' - q)) => g ⟨8 * q + i.val, by omega⟩) = ((List.ofFn g).drop (8 * q)).take (8 * (q' - q)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2; simp
    show List.ofFn (fun i : Fin (8 * (q' - q)) => g ⟨8 * q + i.val, _⟩) ++ _ = _
    rw [e, show 8 * q' = 8 * q + 8 * (q' - q) by omega, ← List.drop_drop, List.take_append_drop]

/-- Um trecho calculado. -/
@[inline] def spanCol (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (p : Span8 n) : (m : Nat) × Column t m := ⟨p.len, f p.q p.len p.h⟩

/-- A coluna `seq ()` calculada em `T` filas, nos trechos de `spans`. -/
def blocksAt (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (next : Nat → Nat) (T : Nat) (seq : Unit → Column t n) : Column t n :=
  if T ≤ 1 then seq ()
  else
    let ps := (spans n next 0).toArray
    (catT? (lanes ps.size T fun b => spanCol f ps[b]) n).getD (seq ())

theorem lanes_spans {β : Type} (ps : Array (Span8 n)) (T : Nat) (r : Span8 n → β) : (lanes ps.size T fun b => r ps[b]).map Task.get = ps.toList.map r := by
  rw [lanes_get]
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

/-- **Especificação de `blocksAt`**: nem os cortes nem o número de tarefas mudam os valores. -/
theorem get_blocksAt (hn : n * 8 < USize.size) (f : (q len : Nat) → 8 * q + len ≤ n → Column t len) (next : Nat → Nat) (T : Nat)
    (seq : Unit → Column t n) (hf : ∀ q len h i, (f q len h).get i = (seq ()).get ⟨8 * q + i.val, by omega⟩) (i : Fin n) :
    (blocksAt f next T seq).get i = (seq ()).get i := by
  unfold blocksAt
  split
  · rfl
  · simp only
    rw [catT?_eq, lanes_spans]
    cases hc : cat? ((spans n next 0).toArray.toList.map (spanCol f)) n with
    | none => rfl
    | some c =>
      have e := toL_cat? hn hc
      rw [List.flatMap_map] at e
      have k := spans_cover (seq ()).get next 0
      rw [Nat.mul_zero, List.drop_zero] at k
      refine ofFn_fun (e.trans (Eq.trans ?_ k)) i
      congr 1
      funext p
      exact congrArg List.ofFn (funext fun j => hf p.q p.len p.h j)

/-- O menor `q` de `lo` a `hi` com `goal ≤ w (8 * q)`, para `w` crescente; `hi` se nenhum serve. -/
def seek (w : Nat → Nat) (goal : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | k + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if goal ≤ w (8 * m) then seek w goal k lo m else seek w goal k (m + 1) hi
    else hi

end Column
end Tabulean
