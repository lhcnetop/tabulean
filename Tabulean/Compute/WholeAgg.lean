import Tabulean.Compute.GroupOp
import Tabulean.Compute.FloatDecode

/-! # Agregação do frame todo, sem tabela de grupos

`whole op vv vx T` acumula as `n` linhas como se fossem um grupo só: cada bloco de `blockSize`
linhas dá uma palavra e `parCombine` funde as palavras em ordem. É a 1ª palavra do par de
`Op.blocks`, a mesma definição do `groupAgg`: a soma de `float64` é igual bit a bit. A 2ª palavra,
os não nulos, não depende da operação e sai do bitmap de validade, um byte por vez (`Bitmap.ones`).

Cada operação tem seu laço, com um acumulador fora de caixa (`Float` na soma, `UInt64` no resto).

**Prova:** `whole_eq` e `Bitmap.ones_eq`. -/

namespace Tabulean

/-- O laço sobre `[lo, hi)` como lista. -/
theorem foldR_seg {β : Type} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) :
    foldR f lo hi acc = (((List.finRange n).drop lo).take (hi - lo)).foldl f acc := by
  induction h : hi - lo generalizing lo acc with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; rfl
  | succ k ih =>
    by_cases hn : lo < n
    · rw [foldR_step f lo hi acc (by omega) hn, ih (lo + 1) _ (by omega),
        List.drop_eq_getElem_cons (l := List.finRange n) (i := lo) (by simp; omega)]
      simp
    · rw [foldR_stop f lo hi acc (by omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl

/-! ## Bits ligados de um bitmap -/

/-- Bits ligados de um byte. -/
@[inline] def pop8 (x : UInt8) : UInt8 :=
  let x : UInt8 := x - ((x >>> (1 : UInt8)) &&& (0x55 : UInt8))
  let x : UInt8 := (x &&& (0x33 : UInt8)) + ((x >>> (2 : UInt8)) &&& (0x33 : UInt8))
  (x + (x >>> (4 : UInt8))) &&& (0x0F : UInt8)

theorem pop8_eq (x : UInt8) : (pop8 x).toUInt64 =
    (List.finRange 8).foldl (fun a r => a + (bit8 x r.val).toUInt64) 0 := by
  have : ∀ k : Fin 256, (pop8 (UInt8.ofNat k.val)).toUInt64 =
      (List.finRange 8).foldl (fun a r => a + (bit8 (UInt8.ofNat k.val) r.val).toUInt64) 0 := by decide +kernel
  have h := this ⟨x.toNat, x.toNat_lt⟩
  simpa using h

namespace Bitmap
variable {n : Nat}

/-- Quantos dos `n` bits estão ligados. -/
def ones (b : Bitmap n) : UInt64 :=
  let s := foldR (fun s q => s + (pop8 (Buf.get b q)).toUInt64) 0 (n / 8) (0 : UInt64)
  foldR (n := n) (fun s i => s + (b.get i).toUInt64) (n / 8 * 8) n s

theorem ones_eq (b : Bitmap n) :
    b.ones = UInt64.ofNat ((List.finRange n).filter fun i => b.get i).length := by
  have hseq : ∀ q, q ≤ n / 8 → foldR (fun s q => s + (pop8 (Buf.get b q)).toUInt64) 0 q (0 : UInt64) =
      foldR (n := n) (fun s i => s + (b.get i).toUInt64) 0 (q * 8) 0 := by
    intro q hq
    induction q with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]
    | succ q ih =>
      rw [foldR_split _ 0 q (q + 1) _ (by omega) (by omega), ih (by omega),
        foldR_step _ q (q + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (q + 1) (q + 1) _ (by omega),
        foldR_split _ 0 (q * 8) ((q + 1) * 8) _ (by omega) (by omega), pop8_eq]
      generalize foldR (n := n) (fun s i => s + (b.get i).toUInt64) 0 (q * 8) 0 = s
      rw [foldR_step _ (q * 8) _ _ (by omega) (by omega), foldR_step _ (q * 8 + 1) _ _ (by omega) (by omega),
        foldR_step _ (q * 8 + 1 + 1) _ _ (by omega) (by omega), foldR_step _ (q * 8 + 1 + 1 + 1) _ _ (by omega) (by omega),
        foldR_step _ (q * 8 + 1 + 1 + 1 + 1) _ _ (by omega) (by omega),
        foldR_step _ (q * 8 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by omega),
        foldR_step _ (q * 8 + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by omega),
        foldR_step _ (q * 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1) _ _ (by omega) (by omega),
        foldR_stop_of_ge _ _ _ _ (by omega)]
      have hg : ∀ r (hr : r < 8), b.get ⟨q * 8 + r, by omega⟩ = bit8 (Buf.get b ⟨q, by omega⟩) r := by
        intro r hr
        have e1 : (q * 8 + r) / 8 = q := by omega
        have e2 : (q * 8 + r) % 8 = r := by omega
        unfold Bitmap.get
        simp only [e1, e2]
      have h0 := hg 0 (by omega); have h1 := hg 1 (by omega); have h2 := hg 2 (by omega); have h3 := hg 3 (by omega)
      have h4 := hg 4 (by omega); have h5 := hg 5 (by omega); have h6 := hg 6 (by omega); have h7 := hg 7 (by omega)
      simp only [Nat.add_zero] at h0
      simp only [Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]
      rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
      simp only [List.foldl_cons, List.foldl_nil, UInt64.zero_add, UInt64.add_assoc]
      rfl
  unfold ones
  simp only
  rw [hseq _ (Nat.le_refl _), ← foldR_split _ 0 (n / 8 * 8) n _ (by omega) (by omega), foldR_full]
  have : ∀ (l : List (Fin n)) (a : UInt64), l.foldl (fun s i => s + (b.get i).toUInt64) a =
      a + UInt64.ofNat (l.filter fun i => b.get i).length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons i l ih =>
      intro a
      rw [List.foldl_cons, ih, List.filter_cons]
      cases b.get i with
      | false => simp [Bool.toUInt64]
      | true => simp [Bool.toUInt64, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm]
  rw [this, UInt64.zero_add]

end Bitmap

namespace GAgg
variable {n : Nat}

/-- 1ª palavra do par das linhas `[lo, hi)`, a partir de zero. -/
@[inline] def rowsS (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64) (lo hi : Nat) : UInt64 :=
  match op with
  | .count => 0
  | .sumF => (foldR (fun (a : Float) i => if vv i then a + FloatDecode.decode (vx i) else a) lo hi (Float.ofBits 0)).toBits
  | .sumI => foldR (fun s i => if vv i then Op.sumI.addS s 0 (vx i) else s) lo hi 0
  | .maxU => foldR (fun s i => if vv i then Op.maxU.addS s 0 (vx i) else s) lo hi 0
  | .minU => foldR (fun s i => if vv i then Op.minU.addS s 0 (vx i) else s) lo hi 0
  | .minF => foldR (fun s i => if vv i then Op.minF.addS s 0 (vx i) else s) lo hi 0
  | .maxF => foldR (fun s i => if vv i then Op.maxF.addS s 0 (vx i) else s) lo hi 0

/-- 1ª palavra do par de todas as linhas, com até `T` tarefas. -/
@[inline] def whole (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64) (T : Nat) : UInt64 :=
  parCombine (nBlocks n) (fun b => rowsS op vv vx (b.val * blockSize) (min ((b.val + 1) * blockSize) n))
    (fun s s' => op.mrgS s 0 s' 0) 0 T

theorem toBits_zero : (Float.ofBits 0).toBits = 0 := by decide +kernel

theorem rowsS_eq (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64) (w : Fin n → Option UInt64)
    (hw : ∀ i, w i = if vv i then some (vx i) else none) (lo hi : Nat) :
    rowsS op vv vx lo hi = (op.run ((((List.finRange n).drop lo).take (hi - lo)).map fun i => (w i, i.val))).1 := by
  have hgen : ∀ l : List (Fin n), ∀ p : Op.St,
      (l.foldl (fun p i => op.addO p (w i, i.val)) p).1 =
        l.foldl (fun s i => if vv i then op.addS s 0 (vx i) else s) p.1 := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons i l ih =>
      intro p
      rw [List.foldl_cons, List.foldl_cons, ih]
      congr 1
      rw [hw]; unfold Op.addO
      cases vv i with
      | false => rfl
      | true => cases op <;> rfl
  rw [Op.run, List.foldl_map, hgen]
  cases op with
  | count =>
    have : ∀ (l : List (Fin n)) (s : UInt64), l.foldl (fun s i => if vv i then Op.count.addS s 0 (vx i) else s) s = s := by
      intro l; induction l with
      | nil => intro s; rfl
      | cons i l ih => intro s; rw [List.foldl_cons, ih]; cases vv i <;> rfl
    exact (this _ _).symm
  | sumF =>
    unfold rowsS
    simp only [FloatDecode.decode_eq]
    rw [foldR_seg]
    have : ∀ (l : List (Fin n)) (a : Float),
        (l.foldl (fun (a : Float) i => if vv i then a + Float.ofBits (vx i) else a) a).toBits =
          l.foldl (fun s i => if vv i then Op.sumF.addS s 0 (vx i) else s) a.toBits := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons i l ih =>
        intro a
        rw [List.foldl_cons, List.foldl_cons, ih]
        congr 1
        cases vv i with
        | false => rfl
        | true => simp [Op.addS, Float.ofBits_toBits]
    rw [this, toBits_zero]
  | sumI | maxU | minU | minF | maxF => unfold rowsS; simp only; rw [foldR_seg]

/-- **A redução é a 1ª palavra da especificação**, para qualquer número de tarefas. -/
theorem whole_eq (op : Op) (vv : Fin n → Bool) (vx : Fin n → UInt64) (w : Fin n → Option UInt64)
    (hw : ∀ i, w i = if vv i then some (vx i) else none) (T : Nat) :
    whole op vv vx T = (op.blocks ((List.finRange n).map fun i => (w i, i.val))).1 := by
  unfold whole
  rw [parCombine_eq]
  have key : ∀ b, b ≤ nBlocks n →
      foldR (n := nBlocks n) (fun s b => op.mrgS s 0
        (rowsS op vv vx (b.val * blockSize) (min ((b.val + 1) * blockSize) n)) 0) 0 b 0 =
        (op.blocks (((List.finRange n).take (b * blockSize)).map fun i => (w i, i.val))).1 := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), Nat.zero_mul]; rfl
    | succ b ih =>
      have hlt : b * blockSize < n := by unfold nBlocks at hb; unfold blockSize at *; omega
      have hB : 0 < blockSize := by decide
      rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), ih (by omega),
        foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega),
        Nat.succ_mul, List.take_add, List.map_append, Op.blocks_append op _ _ b]
      · rw [rowsS_eq op vv vx w hw]
        have : ((List.finRange n).drop (b * blockSize)).take (min (b * blockSize + blockSize) n - b * blockSize) =
            ((List.finRange n).drop (b * blockSize)).take blockSize := by
          by_cases h : b * blockSize + blockSize ≤ n
          · rw [Nat.min_eq_left h, Nat.add_sub_cancel_left]
          · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
        simp only
        rw [this]
        cases op <;> rfl
      · intro e he
        simp only [List.mem_map, List.mem_take_iff_getElem, List.getElem_finRange] at he
        obtain ⟨i, ⟨j, hj, rfl⟩, rfl⟩ := he
        have : j < b * blockSize := by omega
        simp only [Fin.val_cast]
        exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hB).mpr this)
      · intro e he
        simp only [List.mem_map, List.mem_take_iff_getElem, List.getElem_drop, List.getElem_finRange] at he
        obtain ⟨i, ⟨j, hj, rfl⟩, rfl⟩ := he
        have : j < blockSize := by omega
        simp only [Fin.val_cast]
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt this]; rfl
      · intro h
        have := congrArg List.length h
        simp at this; omega
  rw [key _ (Nat.le_refl _), List.take_of_length_le (by simpa using nBlocks_cover n)]

end GAgg
end Tabulean
