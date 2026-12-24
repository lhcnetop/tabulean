import Tabulean.Compute.Blocks
import Tabulean.Compute.Filter
import Tabulean.Compute.WholeAgg

/-! # Linhas escolhidas, num buffer de 32 bits

`selBuf? n p T` dá os índices das linhas em que `p` vale, como `selIdxT`, mas num `Buf UInt32` em vez de um
`Array`. Cada bloco escreve os seus índices num rascunho, e os pedaços são juntados por cópia de bytes. Um
`Array` de 3 milhões de índices ocupa 8 bytes por linha, e entregá-lo a uma tarefa percorre todos os elementos
para marcá-los como compartilhados; um buffer passa sem ser lido.

`selBuf?_spec`: quando há resultado, ele tem os índices de `selIdx`, na ordem. -/

set_option linter.deprecated false

namespace Tabulean

/-- Índice escolhido acrescentado ao rascunho `s.1`, que já tem `s.2` índices. O índice é escrito sempre, e só conta se `p i`:
assim não há salto, que num filtro o processador erra muito. -/
@[inline] def selStep {n : Nat} (p : Fin n → Bool) (s : ByteArray × USize) (i : Fin n) : ByteArray × USize :=
  (Raw.wr32 s.1 s.2 (UInt32.ofNat i.val), s.2 + (p i).toUSize)

/-- O laço de `selStep`, com o rascunho e a conta em argumentos separados, para não alocar um par por linha. -/
@[specialize] def selFill {n : Nat} (p : Fin n → Bool) (lo hi : USize) (hhi : hi.toNat ≤ n) (a : ByteArray) (c : USize) : ByteArray × USize :=
  if h : lo < hi then
    let i : Fin n := ⟨lo.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    selFill p (lo + 1) hi hhi (Raw.wr32 a c lo.toUInt32) (c + (p i).toUSize)
  else (a, c)
termination_by hi.toNat - lo.toNat
decreasing_by rw [usize_toNat_succ lo hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem selFill_eq {n : Nat} (p : Fin n → Bool) (lo hi : USize) (hhi : hi.toNat ≤ n) (a : ByteArray) (c : USize) :
    selFill p lo hi hhi a c = foldR (selStep p) lo.toNat hi.toNat (a, c) := by
  induction q : hi.toNat - lo.toNat generalizing lo a c with
  | zero =>
    have h : ¬ lo < hi := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [selFill, dite_eq_right h, foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ q ih =>
    have h : lo < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have e : UInt32.ofNat lo.toNat = lo.toUInt32 := by
      apply UInt32.toNat_inj.mp; simp
    rw [selFill, dite_eq_left h, foldR_step _ lo.toNat _ _ (by omega) (by omega)]
    simp only
    rw [ih _ _ _ (by rw [usize_toNat_succ lo hi h]; omega), usize_toNat_succ lo hi h, selStep, e]

/-- O rascunho guarda os índices `a`. -/
structure SelOk {n : Nat} (s : ByteArray × USize) (a : Array (Fin n)) : Prop where
  size : s.1.size = blockSize * 4
  len : s.2.toNat = a.size
  vals : ∀ j (h : j < a.size), W32.read s.1 j = UInt32.ofNat a[j].val

theorem small_block : blockSize * 4 < USize.size := by
  have := USize.le_size; unfold blockSize; omega

theorem selStep_ok {n : Nat} (p : Fin n → Bool) {s : ByteArray × USize} {a : Array (Fin n)} (i : Fin n)
    (h : SelOk s a) (hb : a.size < blockSize) : SelOk (selStep p s i) (if p i then a.push i else a) := by
  have hs : s.1.size < USize.size := by rw [h.size]; exact small_block
  have hw : (Raw.wr32 s.1 s.2 (UInt32.ofNat i.val)).size = blockSize * 4 := by rw [Raw.size_wr32]; exact h.size
  have hold : ∀ j (hj : j < a.size), W32.read (Raw.wr32 s.1 s.2 (UInt32.ofNat i.val)) j = UInt32.ofNat a[j].val := fun j hj => by
    rw [Raw.wr32_eq _ _ _ hs, h.len, W32.read_write_ne _ _ _ _ (by omega)]; exact h.vals j hj
  unfold selStep
  cases p i with
  | true =>
    refine ⟨hw, ?_, fun j hj => ?_⟩
    · have := small_block
      have h1 : (true.toUSize).toNat = 1 := by show (1 : USize).toNat = 1; simp
      simp only [ite_true, USize.toNat_add, h1, h.len, Array.size_push]
      exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
    · simp only [ite_true, Array.size_push] at hj
      simp only [ite_true]
      rw [Array.getElem_push]
      split
      · rename_i hj'; exact hold j hj'
      · rename_i hj'
        have e : a.size = j := by omega
        rw [Raw.wr32_eq _ _ _ hs, h.len, e, W32.read_write_self _ _ _ (by rw [h.size]; omega) hs]
  | false =>
    refine ⟨hw, ?_, hold⟩
    show (s.2 + 0).toNat = _
    rw [USize.add_zero]; exact h.len

theorem selLoop_ok {n : Nat} (p : Fin n → Bool) (hi : Nat) : ∀ (k lo : Nat) (s : ByteArray × USize) (a : Array (Fin n)),
    hi - lo = k → SelOk s a → a.size + (hi - lo) ≤ blockSize →
    SelOk (foldR (selStep p) lo hi s) (foldR (fun arr i => if p i then arr.push i else arr) lo hi a) := by
  intro k
  induction k with
  | zero => intro lo s a hk h _; rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]; exact h
  | succ k ih =>
    intro lo s a hk h hb
    by_cases hn : lo < n
    · rw [foldR_step _ lo hi s (by omega) hn, foldR_step _ lo hi a (by omega) hn]
      refine ih (lo + 1) _ _ (by omega) (selStep_ok p ⟨lo, hn⟩ h (by omega)) ?_
      split
      · rw [Array.size_push]; omega
      · omega
    · rw [foldR_stop _ lo hi s (by omega), foldR_stop _ lo hi a (by omega)]; exact h

/-- Os índices escritos no rascunho. -/
def selPrefix (s : ByteArray × USize) : (m : Nat) × Buf UInt32 m :=
  if h : s.1.size = blockSize * Word.width UInt32 ∧ s.1.size < USize.size ∧ s.2.toNat ≤ blockSize then
    ⟨s.2.toNat, (⟨s.1, h.1, h.2.1⟩ : Buf UInt32 blockSize).slice 0 s.2.toNat (by omega)⟩
  else ⟨0, Buf.ofFn 0 (fun _ => 0) (by rw [Nat.zero_mul]; exact USize.size_pos)⟩

theorem bufL_selPrefix {n : Nat} {s : ByteArray × USize} {a : Array (Fin n)} (ok : SelOk s a) (hle : a.size ≤ blockSize) :
    Cat.bufL (selPrefix s).2 = a.toList.map (fun i => UInt32.ofNat i.val) := by
  unfold selPrefix
  rw [dif_pos ⟨ok.size, by rw [ok.size]; exact small_block, by rw [ok.len]; exact hle⟩]
  apply List.ext_getElem
  · simp [Cat.bufL, ok.len]
  · intro j h1 h2
    have hj : j < a.size := by simpa using h2
    simp only [Cat.bufL, List.getElem_ofFn, Buf.get_slice, List.getElem_map, Array.getElem_toList, Nat.zero_add]
    exact ok.vals j hj

/-- Os índices escolhidos do bloco `b`. -/
@[inline] def selBlock {n : Nat} (p : Fin n → Bool) (b : Nat) : (m : Nat) × Buf UInt32 m :=
  if h : n < USize.size ∧ b * blockSize < USize.size then
    selPrefix (selFill p (USize.ofNat (b * blockSize)) (USize.ofNat (min ((b + 1) * blockSize) n))
      (by rw [toNat_ofNat_lt (by omega)]; omega) (Raw.zeros32 blockSize) 0)
  else selPrefix (foldR (selStep p) (b * blockSize) ((b + 1) * blockSize) (Raw.zeros32 blockSize, (0 : USize)))

private theorem foldR_min {β : Type} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (a : β) : foldR f lo (min hi n) a = foldR f lo hi a := by
  rw [foldR_seg, foldR_seg]
  by_cases h : hi ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

theorem selBlock_eq {n : Nat} (p : Fin n → Bool) (b : Nat) :
    selBlock p b = selPrefix (foldR (selStep p) (b * blockSize) ((b + 1) * blockSize) (Raw.zeros32 blockSize, (0 : USize))) := by
  unfold selBlock
  split
  · rename_i h
    rw [selFill_eq, toNat_ofNat_lt h.2, toNat_ofNat_lt (by omega), foldR_min]
  · rfl

theorem bufL_selBlock {n : Nat} (p : Fin n → Bool) (b : Nat) :
    Cat.bufL (selBlock p b).2 = (foldR (fun (arr : Array (Fin n)) i => if p i then arr.push i else arr)
      (b * blockSize) ((b + 1) * blockSize) #[]).toList.map (fun i => UInt32.ofNat i.val) := by
  have hm : (b + 1) * blockSize - b * blockSize = blockSize := by rw [Nat.succ_mul]; omega
  have ok := selLoop_ok p ((b + 1) * blockSize) _ (b * blockSize) (Raw.zeros32 blockSize, (0 : USize)) #[] rfl
    ⟨Buf.size_replicate _ _, by simp, fun j h => by simp at h⟩ (by rw [hm]; simp)
  have hl : ∀ (k lo : Nat) (a : Array (Fin n)), (b + 1) * blockSize - lo = k →
      (foldR (fun (arr : Array (Fin n)) i => if p i then arr.push i else arr) lo ((b + 1) * blockSize) a).size ≤ a.size + k := by
    intro k
    induction k with
    | zero => intro lo a hk; rw [foldR_stop_of_ge _ _ _ _ (by omega)]; omega
    | succ k ih =>
      intro lo a hk
      by_cases hn : lo < n
      · rw [foldR_step _ lo _ a (by omega) hn]
        refine Nat.le_trans (ih (lo + 1) _ (by omega)) ?_
        split <;> simp <;> omega
      · rw [foldR_stop _ lo _ a (by omega)]; omega
  have hle := hl _ (b * blockSize) #[] rfl
  rw [hm] at hle
  rw [selBlock_eq]
  exact bufL_selPrefix ok (by simpa using hle)

/-- Os índices escolhidos, calculados em `T` tarefas. -/
@[inline] def selPieces {n : Nat} (p : Fin n → Bool) (T : Nat) : Pieces (Buf UInt32) :=
  (parCombine (nBlocks n) (fun b => selBlock p b.val) Array.push #[] T).toList

theorem bufL_selPieces {n : Nat} (p : Fin n → Bool) (T : Nat) :
    (selPieces p T).flatMap (fun q => Cat.bufL q.2) = (DataFrame.selIdx n p).toList.map (fun i => UInt32.ofNat i.val) := by
  rw [← DataFrame.selIdxT_eq n p 1, DataFrame.selIdxT, selPieces, parCombine_eq, parCombine_eq]
  have key : ∀ b, b ≤ nBlocks n →
      (foldR (n := nBlocks n) (fun (acc : Array ((m : Nat) × Buf UInt32 m)) b => acc.push (selBlock p b.val)) 0 b #[]).toList.flatMap
        (fun q => Cat.bufL q.2)
      = (foldR (n := nBlocks n) (fun acc b => acc ++ foldR (fun (arr : Array (Fin n)) i => if p i then arr.push i else arr)
          (b.val * blockSize) ((b.val + 1) * blockSize) #[]) 0 b #[]).toList.map (fun i => UInt32.ofNat i.val) := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]; rfl
    | succ b ih =>
      rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), foldR_step _ b (b + 1) _ (by omega) (by omega),
        foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega), foldR_split _ 0 b (b + 1) #[] (by omega) (by omega),
        foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega)]
      simp only [Array.toList_push, List.flatMap_append, Array.toList_append, List.map_append, ih (by omega),
        List.flatMap_cons, List.flatMap_nil, List.append_nil, bufL_selBlock]
  exact key _ (Nat.le_refl _)

/-- Os índices das linhas em que `p` vale. `none` quando não cabem em 32 bits. -/
@[inline] def selBuf? (n : Nat) (p : Fin n → Bool) (T : Nat) : Option ((m : Nat) × Buf UInt32 m) :=
  if n < 4294967296 then
    let ps := selPieces p T
    let m := ps.foldl (fun a q => a + q.1) 0
    match Cat.cat? ps m with
    | some b => some ⟨m, b⟩
    | none => none
  else none

/-- O índice `j` do buffer; um valor fora de `n` (não acontece) vira 0. -/
@[inline] def selAt {n m : Nat} (hn : 0 < n) (b : Buf UInt32 m) (j : Fin m) : Fin n :=
  let v := (Raw.rd32 b.bytes (USize.ofNat j.val)).toNat
  if h : v < n then ⟨v, h⟩ else ⟨0, hn⟩

/-- **Especificação de `selBuf?`**: os índices lidos são os de `selIdx`. -/
theorem selBuf?_spec {n : Nat} {p : Fin n → Bool} {T : Nat} (hn : 0 < n) {m : Nat} {b : Buf UInt32 m}
    (h : selBuf? n p T = some ⟨m, b⟩) : List.ofFn (selAt hn b) = (DataFrame.selIdx n p).toList := by
  unfold selBuf? at h
  split at h
  · rename_i h32
    simp only at h
    split at h
    · rename_i b' hb
      cases h
      have e := (Cat.bufL_cat? hb).trans (bufL_selPieces p T)
      have e' := congrArg (List.map fun v : UInt32 => if h : v.toNat < n then (⟨v.toNat, h⟩ : Fin n) else ⟨0, hn⟩) e
      rw [Cat.bufL, List.map_ofFn, List.map_map] at e'
      have hid : ∀ l : List (Fin n), l.map ((fun v : UInt32 => if h : v.toNat < n then (⟨v.toNat, h⟩ : Fin n) else ⟨0, hn⟩) ∘
          fun i => UInt32.ofNat i.val) = l := by
        intro l
        conv => rhs; rw [← List.map_id l]
        apply List.map_congr_left
        intro i _
        have : (UInt32.ofNat i.val).toNat = i.val := UInt32.toNat_ofNat_of_lt' (Nat.lt_trans i.isLt h32)
        simp only [Function.comp, this, i.isLt, dite_true, id]
      rw [hid] at e'
      rw [← e']
      congr 1; funext j
      have hj := j.isLt
      have hs : b'.bytes.size = _ * 4 := b'.size_eq
      have hu := b'.lt_usize
      have : (USize.ofNat j.val).toNat = j.val := toNat_ofNat_lt (by omega)
      simp only [selAt, Function.comp]
      rw [Raw.rd32_eq _ _ hu, this]; rfl
    · cases h
  · cases h

end Tabulean
