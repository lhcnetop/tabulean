import Tabulean.Compute.Blocks
import Tabulean.Compute.BufIx

/-! # Escolher linhas de uma coluna em paralelo

`Buf.ofFnBy B n f h T` é `Buf.ofFn n f h` feito em blocos de `B` palavras, em `T` filas de tarefas, e junto por cópia de
bytes. Com `B` pequeno, a memória de um bloco já copiado serve ao seguinte. `Bitmap.gatherT` e `Column.gatherT` são
`gather` sobre ele: os valores não dependem de `T` (`Column.get_gatherT`). -/

namespace Tabulean

/-- `n` linhas em `nb` blocos de `B`: os blocos, em ordem, são a lista toda. -/
theorem flatMap_ofFn_by {n nb B : Nat} (hcov : n ≤ nb * B) {β γ : Type} (r : Fin nb → β) (L : β → List γ) (l : List γ) (hl : l.length = n)
    (h : ∀ b, L (r b) = (l.drop (b.val * B)).take B) : (List.ofFn r).flatMap L = l := by
  have key : ∀ b, b ≤ nb → ((List.ofFn r).take b).flatMap L = l.take (b * B) := by
    intro b hb
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.take_add_one, List.flatMap_append, ih (by omega), List.getElem?_ofFn, dite_eq_left (by omega), Nat.succ_mul, List.take_add]
      simp [h]
  have := key _ (Nat.le_refl _)
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [hl]; exact hcov)] at this
  exact this

namespace Buf
variable {α : Type} [Word α]

/-- As palavras `f o, …, f (o + len - 1)`. A soma com `o` é feita em `USize`. -/
@[inline] def ofFnAt {m : Nat} (f : Fin m → α) (o len : Nat) (ho : o + len ≤ m) (h : m * Word.width α < USize.size) : Buf α len :=
  let oU := USize.ofNat o
  ofFnIx len (fun k hk => f ⟨(oU + k).toNat, by
    have hm := lt_usize_of Word.width_pos h
    have e : oU.toNat = o := toNat_ofNat_lt (by omega)
    rw [usize_toNat_add_lt _ _ (by omega), e]; omega⟩) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)

theorem get_ofFnAt {m : Nat} (f : Fin m → α) (o len : Nat) (ho : o + len ≤ m) (h) (i : Fin len) :
    (ofFnAt f o len ho h).get i = f ⟨o + i.val, by omega⟩ := by
  unfold ofFnAt
  rw [ofFnIx_eq _ _ (fun i : Fin len => f ⟨o + i.val, by omega⟩), get_ofFn]
  intro k hk
  congr 1
  apply Fin.ext
  have hm := lt_usize_of Word.width_pos h
  have e : (USize.ofNat o).toNat = o := toNat_ofNat_lt (by omega)
  show (USize.ofNat o + k).toNat = _
  rw [usize_toNat_add_lt _ _ (by omega), e]

theorem by_le {n B : Nat} (hB : 0 < B) (b : Fin ((n + B - 1) / B)) : b.val * B + min B (n - b.val * B) ≤ n := by
  have h := (Nat.le_div_iff_mul_le hB).mp (show b.val + 1 ≤ _ from b.isLt)
  rw [Nat.succ_mul] at h; omega

/-- `ofFn` em blocos de `B` palavras, com `T` tarefas. -/
@[specialize] def ofFnBy [Cat.WordAppend α] (B n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) (T : Nat) : Buf α n :=
  if hB : 1 < T ∧ B < n ∧ 0 < B then
    match Cat.catT? (lanes ((n + B - 1) / B) T fun b => (⟨_, ofFnAt f (b.val * B) _ (by_le hB.2.2 b) h⟩ : (m : Nat) × Buf α m)) n with
    | some b => b
    | none => ofFn n f h
  else ofFn n f h

/-- **Especificação de `ofFnBy`**. -/
@[simp] theorem get_ofFnBy [Cat.WordAppend α] (B n : Nat) (f : Fin n → α) (h) (T : Nat) (i : Fin n) : (ofFnBy B n f h T).get i = f i := by
  unfold ofFnBy
  split
  · rename_i hB
    split
    · rename_i b hb
      rw [Cat.catT?_eq, lanes_get] at hb
      have cov : n ≤ (n + B - 1) / B * B := by
        have := Nat.div_add_mod (n + B - 1) B
        have := Nat.mod_lt (n + B - 1) hB.2.2
        rw [Nat.mul_comm]; omega
      have e := (Cat.bufL_cat? hb).trans
        (flatMap_ofFn_by cov _ (fun p : (m : Nat) × Buf α m => Cat.bufL p.2) (List.ofFn f) (by simp) fun b => by
          apply List.ext_getElem
          · simp [Cat.bufL]
          · intro i h1 h2
            simp only [Cat.bufL, List.getElem_ofFn, get_ofFnAt, List.getElem_take, List.getElem_drop])
      have e := congrArg (fun l : List α => l[i.val]?) e
      simpa [Cat.bufL] using e
    · exact get_ofFn n f h i
  · exact get_ofFn n f h i

end Buf

/-- Linhas por bloco. -/
def gatherBlock : Nat := 8192

/-- `Bitmap.ofFn` em `T` tarefas. -/
@[inline] def Bitmap.ofFnT (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) (T : Nat) : Bitmap n :=
  Buf.ofFnBy (gatherBlock / 8) ((n + 7) / 8) (fun q =>
    let j := 8 * q.val
    pack8 (ext f j) (ext f (j+1)) (ext f (j+2)) (ext f (j+3)) (ext f (j+4)) (ext f (j+5)) (ext f (j+6)) (ext f (j+7)))
    (by show (n + 7) / 8 * 1 < USize.size; omega) T

@[simp] theorem Bitmap.get_ofFnT (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) (T : Nat) (i : Fin n) : (ofFnT n f h T).get i = f i := by
  rw [← get_ofFn n f h i]
  simp only [get, ofFnT, ofFn, Buf.get_ofFnBy, Buf.get_ofFn]

/-- `DType.gather` em `T` tarefas. O texto tem o seu próprio caminho (`Column.gatherT`). -/
@[inline] def DType.gatherT : (t : DType) → {n m : Nat} → t.Store n → (Fin m → Fin n) → m * 8 < USize.size → Nat → t.Store m
  | .bool, _, m, s, idx, h, T => Bitmap.ofFnT m (fun i => Bitmap.get s (idx i)) h T
  | .int32, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 4 < _; omega) T
  | .int64, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 8 < _; omega) T
  | .float64, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 8 < _; omega) T
  | .float32, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 4 < _; omega) T
  | .timestamp, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 8 < _; omega) T
  | .date, _, m, s, idx, h, T => Buf.ofFnBy gatherBlock m (fun i => Buf.get s (idx i)) (by show _ * 4 < _; omega) T
  | .utf8, _, _, s, idx, h, _ => DType.gather .utf8 s idx h

theorem DType.load_gatherT (t : DType) {n m : Nat} (s : t.Store n) (idx : Fin m → Fin n) (h) (T : Nat) (i : Fin m) :
    t.load (t.gatherT s idx h T) i = t.load s (idx i) := by
  cases t
  case utf8 => exact DType.load_gather .utf8 s idx h i
  case bool => exact Bitmap.get_ofFnT _ _ h _ _
  case int32 => exact congrArg UInt32.toInt32 (Buf.get_ofFnBy (α := UInt32) ..)
  case int64 => exact congrArg UInt64.toInt64 (Buf.get_ofFnBy (α := UInt64) ..)
  case float64 => exact congrArg Float.ofBits (Buf.get_ofFnBy (α := UInt64) ..)
  case float32 => exact congrArg Float32.ofBits (Buf.get_ofFnBy (α := UInt32) ..)
  case timestamp => exact congrArg (fun x : UInt64 => (⟨x.toInt64⟩ : Timestamp)) (Buf.get_ofFnBy (α := UInt64) ..)
  case date => exact congrArg (fun x : UInt32 => (⟨x.toInt32⟩ : Date)) (Buf.get_ofFnBy (α := UInt32) ..)

/-- `gather` em `T` tarefas, para tipos de largura fixa. -/
@[specialize] def Column.gatherT {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  { data := t.gatherT c.data idx h T, valid := c.valid.map fun v => Bitmap.ofFnT m (fun i => v.get (idx i)) h T }

/-- **Especificação de `gatherT`**: o número de tarefas não muda os valores. -/
@[simp] theorem Column.get_gatherT {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) (j : Fin m) :
    (c.gatherT idx h T).get j = c.get (idx j) := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none => simp [gatherT, get, DType.load_gatherT]
  | some v => simp [gatherT, get, DType.load_gatherT]

end Tabulean
