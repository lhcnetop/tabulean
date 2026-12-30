import Tabulean.Compute.BitFold

/-! # Agregar as linhas ligadas de um bitmap, sem copiá-las

A soma de `float64` é definida em blocos de `blockSize` linhas **já filtradas** (`GAgg.Op.blocks`). Com um bitmap `m` sobre a tabela
original, o bloco `b` são as linhas ligadas entre dois cortes: `Cuts.start b` é a primeira linha com `b * blockSize` linhas ligadas
antes dela. `cuts` acha os cortes numa passada, contando os bits de cada palavra.

`cutAgg op m w vx C T` acumula em cada bloco as linhas ligadas em `w` (as escolhidas que não são nulas) e funde os blocos em ordem.

**Prova:** `cutAgg_eq`: é a 1ª palavra da especificação sobre as linhas escolhidas, com as posições que elas teriam na tabela filtrada.
A soma sai igual bit a bit, com qualquer número de tarefas. -/

set_option linter.deprecated false

namespace Tabulean
open IO.K (bitAt)
open Parquet (cnt cnt_add cnt_mono)

namespace Bitmap
variable {n : Nat}

/-- As linhas ligadas, em ordem. -/
def rows (m : Bitmap n) : List (Fin n) := (List.finRange n).filter m.get

theorem length_take_rows (m : Bitmap n) : ∀ a, a ≤ n → (((List.finRange n).take a).filter m.get).length = cnt (bitAt m.bytes) 0 a := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro h
    rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega), List.filter_append, List.length_append, ih (by omega)]
    simp only [cnt, Nat.zero_add, List.getElem_finRange, List.filter_cons, List.filter_nil]
    rw [m.get_bitAt]
    simp only [Fin.val_cast]
    split <;> rfl

theorem length_rows (m : Bitmap n) : m.rows.length = cnt (bitAt m.bytes) 0 n := by
  rw [← m.length_take_rows n (Nat.le_refl _), List.take_of_length_le (by simp)]; rfl

end Bitmap

/-- Os cortes em blocos das linhas ligadas de `m`. -/
structure Cuts {n : Nat} (m : Bitmap n) where
  /-- Quantas linhas estão ligadas. -/
  total : Nat
  /-- O fim de cada bloco cheio. -/
  ends : Array Nat
  total_eq : total = m.rows.length
  size_ge : total < (ends.size + 1) * blockSize
  ends_ok : ∀ j (h : j < ends.size), ends[j] ≤ n ∧ cnt (bitAt m.bytes) 0 ends[j] = (j + 1) * blockSize

/-- Uma passada pelos bits, palavra a palavra; na palavra em que um bloco enche, linha a linha. -/
def cutsGo (b : ByteArray) (n i rank next : Nat) (acc : Array Nat) : Nat × Array Nat :=
  if i % 64 = 0 ∧ i + 64 ≤ n ∧ rank + IO.K.popcount64 (IO.rd64 b (i / 8)) < next then
    cutsGo b n (i + 64) (rank + IO.K.popcount64 (IO.rd64 b (i / 8))) next acc
  else if i < n then
    let rank := if bitAt b i then rank + 1 else rank
    if rank = next then cutsGo b n (i + 1) rank (next + blockSize) (acc.push (i + 1)) else cutsGo b n (i + 1) rank next acc
  else (rank, acc)
termination_by n - i

theorem cutsGo_ok (b : ByteArray) (n i rank next : Nat) (acc : Array Nat) (hi : i ≤ n) (hr : rank = cnt (bitAt b) 0 i) (hn : rank < next)
    (hx : next = (acc.size + 1) * blockSize) (ha : ∀ j (h : j < acc.size), acc[j] ≤ n ∧ cnt (bitAt b) 0 acc[j] = (j + 1) * blockSize) :
    let r := cutsGo b n i rank next acc
    r.1 = cnt (bitAt b) 0 n ∧ r.1 < (r.2.size + 1) * blockSize ∧
      ∀ j (h : j < r.2.size), r.2[j] ≤ n ∧ cnt (bitAt b) 0 r.2[j] = (j + 1) * blockSize := by
  have hB : 0 < blockSize := by decide
  fun_induction cutsGo b n i rank next acc with
  | case1 i rank next acc h ih =>
    refine ih (by omega) ?_ h.2.2 hx ha
    rw [Parquet.popcount64_rd64, hr, show 8 * (i / 8) = i by omega, cnt_add, Nat.zero_add]
  | case2 i rank0 acc h2 rank h ih =>
    have hr' : rank = cnt (bitAt b) 0 (i + 1) := by
      show (if _ then _ else _) = _
      simp only [cnt, Nat.zero_add, ← hr]; split <;> rfl
    refine ih (by omega) hr' (by omega) (by rw [Array.size_push, Nat.succ_mul (acc.size + 1), hx]) fun j hj => ?_
    rw [Array.size_push] at hj
    rw [Array.getElem_push]
    split
    · rename_i hj'; exact ha j hj'
    · have : j = acc.size := by omega
      subst this
      exact ⟨h2, by rw [← hr', hx]⟩
  | case3 i rank0 next acc h h2 rank h3 ih =>
    have hr' : rank = cnt (bitAt b) 0 (i + 1) := by
      show (if _ then _ else _) = _
      simp only [cnt, Nat.zero_add, ← hr]; split <;> rfl
    refine ih (by omega) hr' ?_ hx ha
    have h4 : rank ≤ rank0 + 1 := by
      by_cases hb : bitAt b i = true
      · exact Nat.le_of_eq (dif_pos hb)
      · exact Nat.le_trans (Nat.le_of_eq (dif_neg hb)) (Nat.le_succ _)
    have h5 : rank ≠ next := h3
    exact Nat.lt_of_le_of_ne (Nat.le_trans h4 hn) h5
  | case4 i rank next acc h h2 =>
    have : i = n := by omega
    subst this
    exact ⟨hr, by rw [← hx]; exact hn, ha⟩

/-- Os cortes de `m`. -/
def cuts {n : Nat} (m : Bitmap n) : Cuts m :=
  let r := cutsGo m.bytes n 0 0 blockSize #[]
  have h := cutsGo_ok m.bytes n 0 0 blockSize #[] (Nat.zero_le _) rfl (by decide) (by simp) (fun j h => by simp at h)
  { total := r.1, ends := r.2, total_eq := by rw [m.length_rows]; exact h.1, size_ge := h.2.1, ends_ok := h.2.2 }

namespace Cuts
variable {n : Nat} {m : Bitmap n} (C : Cuts m)

/-- A primeira linha do bloco `b`; depois do último bloco, `n`. -/
@[inline] def start (b : Nat) : Nat := if b = 0 then 0 else if b < nBlocks C.total then C.ends.getD (b - 1) n else n

theorem start_ok (b : Nat) (hb : b < nBlocks C.total) :
    C.start b ≤ n ∧ (((List.finRange n).take (C.start b)).filter m.get).length = b * blockSize := by
  unfold start
  split
  · rename_i h; subst h; exact ⟨Nat.zero_le _, by simp⟩
  · rename_i h
    have h1 := C.size_ge
    have h2 : b - 1 < C.ends.size := by
      unfold nBlocks blockSize at hb; unfold blockSize at h1; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    obtain ⟨h3, h4⟩ := C.ends_ok _ h2
    exact ⟨h3, by rw [m.length_take_rows _ h3, h4]; congr 1; omega⟩

theorem start_le (b : Nat) : C.start b ≤ n := by
  by_cases h : b < nBlocks C.total
  · exact (C.start_ok b h).1
  · unfold start; split <;> omega

/-- Filtrar até o corte são as primeiras linhas ligadas. -/
theorem take_rows (b : Nat) (hb : b < nBlocks C.total) :
    m.rows.take (b * blockSize) = ((List.finRange n).take (C.start b)).filter m.get ∧
      m.rows.drop (b * blockSize) = ((List.finRange n).drop (C.start b)).filter m.get := by
  have h := (C.start_ok b hb).2
  have e : m.rows = ((List.finRange n).take (C.start b)).filter m.get ++ ((List.finRange n).drop (C.start b)).filter m.get := by
    rw [← List.filter_append, List.take_append_drop]; rfl
  exact ⟨by rw [e, List.take_left' h], by rw [e, List.drop_left' h]⟩

theorem start_mono (b : Nat) (hb : b < nBlocks C.total) : C.start b ≤ C.start (b + 1) := by
  by_cases h : b + 1 < nBlocks C.total
  · obtain ⟨_, h1⟩ := C.start_ok b hb
    obtain ⟨_, h2⟩ := C.start_ok (b + 1) h
    have hB : 0 < blockSize := by decide
    apply Nat.le_of_not_lt
    intro hlt
    have := (List.Sublist.filter m.get (List.take_sublist_take_left (l := List.finRange n) (Nat.le_of_lt hlt))).length_le
    rw [h1, h2, Nat.succ_mul] at this; omega
  · have : C.start (b + 1) = n := by unfold start; rw [ite_eq_right (by omega), ite_eq_right h]
    rw [this]; exact C.start_le b

/-- **O bloco `b` das linhas escolhidas são as linhas ligadas entre dois cortes.** -/
theorem rows_block (b : Nat) (hb : b < nBlocks C.total) : (m.rows.drop (b * blockSize)).take blockSize =
    (((List.finRange n).drop (C.start b)).take (C.start (b + 1) - C.start b)).filter m.get := by
  have hB : 0 < blockSize := by decide
  have hm := C.start_mono b hb
  by_cases h : b + 1 < nBlocks C.total
  · have e := (C.take_rows (b + 1) h).1
    have e1 : (m.rows.drop (b * blockSize)).take blockSize = (m.rows.take ((b + 1) * blockSize)).drop (b * blockSize) := by
      rw [List.drop_take]; congr 1; rw [Nat.succ_mul]; omega
    have hs : (List.finRange n).take (C.start (b + 1)) =
        (List.finRange n).take (C.start b) ++ ((List.finRange n).drop (C.start b)).take (C.start (b + 1) - C.start b) := by
      rw [← List.take_add]; congr 1; omega
    rw [e1, e, hs, List.filter_append, List.drop_left' (C.start_ok b hb).2]
  · have e : C.start (b + 1) = n := by unfold start; rw [ite_eq_right (by omega), ite_eq_right h]
    rw [e, (C.take_rows b hb).2, List.take_of_length_le (l := (List.finRange n).drop _) (by simp), List.take_of_length_le]
    rw [← (C.take_rows b hb).2, List.length_drop, ← C.total_eq]
    unfold nBlocks at h hb; unfold blockSize at *; omega

end Cuts

namespace GAgg
variable {n : Nat}

/-- 1ª palavra do par das linhas ligadas em `w` entre `lo` e `hi`, a partir de zero. -/
@[inline] def rowsW (op : Op) (w : Bitmap n) (vx : (k : USize) → k.toNat < n → UInt64) (lo hi : Nat) (hhi : hi ≤ n) (hn : n < USize.size) : UInt64 :=
  match op with
  | .count => 0
  | .sumF => (bitFold w (fun (a : Float) k h => a + FloatDecode.decode (vx k h)) lo hi hhi hn (Float.ofBits 0)).toBits
  | .sumI => bitFold w (fun s k h => Op.sumI.addS s 0 (vx k h)) lo hi hhi hn 0
  | .maxU => bitFold w (fun s k h => Op.maxU.addS s 0 (vx k h)) lo hi hhi hn 0
  | .minU => bitFold w (fun s k h => Op.minU.addS s 0 (vx k h)) lo hi hhi hn 0
  | .minF => bitFold w (fun s k h => Op.minF.addS s 0 (vx k h)) lo hi hhi hn 0
  | .maxF => bitFold w (fun s k h => Op.maxF.addS s 0 (vx k h)) lo hi hhi hn 0

theorem rowsW_eq (op : Op) (w : Bitmap n) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64) (e : ∀ k h, vx k h = g ⟨k.toNat, h⟩)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : n < USize.size) : rowsW op w vx lo hi hhi hn = rowsS op (fun i => w.get i) g lo hi := by
  unfold rowsW rowsS
  cases op with
  | count => rfl
  | sumF => simp only; rw [bitFold_eq w _ (fun (a : Float) i => a + FloatDecode.decode (g i)) (fun a k h => by rw [e]) lo hi hlo]
  | sumI => simp only; rw [bitFold_eq w _ (fun s i => Op.sumI.addS s 0 (g i)) (fun a k h => by rw [e]) lo hi hlo]
  | maxU => simp only; rw [bitFold_eq w _ (fun s i => Op.maxU.addS s 0 (g i)) (fun a k h => by rw [e]) lo hi hlo]
  | minU => simp only; rw [bitFold_eq w _ (fun s i => Op.minU.addS s 0 (g i)) (fun a k h => by rw [e]) lo hi hlo]
  | minF => simp only; rw [bitFold_eq w _ (fun s i => Op.minF.addS s 0 (g i)) (fun a k h => by rw [e]) lo hi hlo]
  | maxF => simp only; rw [bitFold_eq w _ (fun s i => Op.maxF.addS s 0 (g i)) (fun a k h => by rw [e]) lo hi hlo]

/-- 1ª palavra do par das linhas ligadas em `w`, que são algumas das de `m`, nos blocos de `m`, com até `T` tarefas. -/
@[inline] def cutAgg (op : Op) {m : Bitmap n} (w : Bitmap n) (vx : (k : USize) → k.toNat < n → UInt64) (C : Cuts m) (hn : n < USize.size) (T : Nat) :
    UInt64 :=
  parCombine (nBlocks C.total) (fun b => rowsW op w vx (C.start b.val) (C.start (b.val + 1)) (C.start_le _) hn) (fun s s' => op.mrgS s 0 s' 0) 0 T

/-- O valor da linha `i`, com a posição `j` dela entre as escolhidas. -/
def selEnt (v : Fin n → Option UInt64) (r : Fin n × Nat) : Option UInt64 × Nat := (v r.1, r.2)

/-- **`cutAgg` é a 1ª palavra da especificação sobre as linhas escolhidas**, para qualquer número de tarefas. -/
theorem cutAgg_eq (op : Op) {m : Bitmap n} (w : Bitmap n) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64)
    (e : ∀ k h, vx k h = g ⟨k.toNat, h⟩) (v : Fin n → Option UInt64)
    (hw : ∀ i, w.get i = (m.get i && (v i).isSome)) (hv : ∀ i x, v i = some x → x = g i) (C : Cuts m) (hn : n < USize.size) (T : Nat) :
    cutAgg op w vx C hn T = (op.blocks (m.rows.zipIdx.map (selEnt v))).1 := by
  have hB : 0 < blockSize := by decide
  -- só as escolhidas não nulas contam
  have hrun : ∀ (l : List (Fin n)) (s : Nat) (p : Op.St),
      ((l.map fun i => (if w.get i then some (g i) else none, i.val)).foldl op.addO p) = (((l.filter m.get).zipIdx s).map (selEnt v)).foldl op.addO p := by
    intro l
    induction l with
    | nil => intro s p; rfl
    | cons i l ih =>
      intro s p
      rw [List.map_cons, List.foldl_cons, List.filter_cons]
      cases hm : m.get i with
      | false =>
        simp only [hw, hm, Bool.false_and, Bool.false_eq_true, ite_false]
        have := ih s p
        simp only [hw] at this
        exact this
      | true =>
        simp only [ite_true, List.zipIdx_cons, List.map_cons, List.foldl_cons]
        rw [← ih (s + 1)]
        congr 1
        simp only [hw, hm, Bool.true_and, selEnt]
        cases h : v i with
        | none => rfl
        | some x => rw [hv i x h]; rfl
  have hblk : ∀ b, b < nBlocks C.total → rowsW op w vx (C.start b) (C.start (b + 1)) (C.start_le _) hn =
      (op.run (((m.rows.drop (b * blockSize)).take blockSize).zipIdx (b * blockSize) |>.map (selEnt v))).1 := by
    intro b hb
    rw [rowsW_eq op w vx g e _ _ (C.start_mono b hb), rowsS_eq op _ g (fun i => if w.get i then some (g i) else none) (fun i => rfl), Op.run,
      hrun _ (b * blockSize), C.rows_block b hb]; rfl
  have hlen : (m.rows.zipIdx.map (selEnt v)).length = C.total := by rw [List.length_map, List.length_zipIdx, C.total_eq]
  have hget : ∀ j (h : j < (m.rows.zipIdx.map (selEnt v)).length), ((m.rows.zipIdx.map (selEnt v))[j]).2 = j := fun j h => by simp [selEnt]
  unfold cutAgg
  rw [parCombine_eq]
  have key : ∀ b, b ≤ nBlocks C.total →
      foldR (n := nBlocks C.total) (fun s b => op.mrgS s 0
        (rowsW op w vx (C.start b.val) (C.start (b.val + 1)) (C.start_le _) hn) 0) 0 b 0 =
        (op.blocks ((m.rows.zipIdx.map (selEnt v)).take (b * blockSize))).1 := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), Nat.zero_mul]; rfl
    | succ b ih =>
      have hlt : b * blockSize < C.total := by unfold nBlocks at hb; unfold blockSize at *; omega
      rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), ih (by omega),
        foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega),
        Nat.succ_mul, List.take_add, Op.blocks_append op _ _ b]
      · rw [hblk b (by omega)]
        have : ((m.rows.zipIdx.map (selEnt v)).drop (b * blockSize)).take blockSize =
            (((m.rows.drop (b * blockSize)).take blockSize).zipIdx (b * blockSize)).map (selEnt v) := by
          rw [← List.map_drop, ← List.map_take]
          congr 1
          apply List.ext_getElem <;> simp
        rw [this]
        cases op <;> rfl
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_take] at hj
        rw [List.getElem_take, hget]
        exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hB).mpr (by omega))
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_take, List.length_drop] at hj
        rw [List.getElem_take, List.getElem_drop, hget, Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega)]; rfl
      · intro h
        have := congrArg List.length h
        rw [List.length_take, List.length_drop, hlen, List.length_nil] at this; omega
  rw [key _ (Nat.le_refl _), List.take_of_length_le (by rw [hlen]; exact nBlocks_cover _)]

end GAgg
end Tabulean
