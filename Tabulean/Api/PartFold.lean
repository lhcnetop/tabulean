import Tabulean.Api.Partition
import Tabulean.Compute.Cells

/-! # Dobra por partição, em paralelo e na ordem das linhas

`Parts.foldP` dobra as linhas de cada partição, em ordem, a partir do mesmo estado inicial. Serve para
acumular quando a ordem das linhas importa, como numa soma em sequência de ponto flutuante:
dividir as linhas em blocos mudaria o arredondamento. O trabalho se divide pelas partições: com `2^k`
tarefas, cada uma lê o número de todas as linhas e acumula só as das partições que são suas, as de
resto `t` por `2^k`. Os resultados das tarefas se juntam também em paralelo. `Api/PartClass.lean` faz o mesmo sem reler as linhas, para várias dobras seguidas.

`Parts.sumVals` é para somas de inteiros, que não dependem da ordem: cada tarefa lê um bloco de linhas (`Cells.fold`). -/

namespace Tabulean
namespace Parts
variable {n : Nat} {α : Type} [Word α]

/-- Linhas da partição `k`, em ordem. -/
def rowsOf (p : Parts n) (k : Nat) : List (Fin n) := (List.finRange n).filter (p.g · == k)

/-- O estado da partição `k` depois das primeiras `m` linhas. -/
def upTo (p : Parts n) (step : α → Fin n → α) (init : α) (m k : Nat) : α :=
  (((List.finRange n).take m).filter (p.g · == k)).foldl step init

omit [Word α] in
theorem upTo_succ (p : Parts n) (step : α → Fin n → α) (init : α) (i : Fin n) (k : Nat) :
    p.upTo step init (i.val + 1) k = if p.g i = k then step (p.upTo step init i.val k) i else p.upTo step init i.val k := by
  unfold upTo
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length), List.filter_append, List.foldl_append]
  by_cases h : p.g i = k <;> simp [h]

/-- Parte `t` de `2^sh`: a partição `g` é dela se `g % 2^sh = t`, e mora na posição `g / 2^sh`. -/
@[specialize] def foldGo (p : Parts n) (step : α → Fin n → α) (mask t sh : UInt32) (m : Nat)
    (hm : ∀ i, (p.gid.get i >>> sh).toNat < m) (nU : USize) (hn : nU.toNat = n) (k : USize) (st : ByteArray)
    (hs : st.size = m * Word.width α) (hs' : st.size < USize.size) : Buf α m :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    let g := p.gid.get ⟨k.toNat, hk⟩
    if g &&& mask == t then
      let q := (g >>> sh).toUSize
      have hq : q.toNat < m := Nat.lt_of_le_of_lt (Nat.le_of_eq (UInt32.toNat_toUSize _)) (hm ⟨k.toNat, hk⟩)
      let s := step (Word.uread st q ⟨Buf.idx_bound hs _ hq, hs'⟩) ⟨k.toNat, hk⟩
      foldGo p step mask t sh m hm nU hn (k + 1) (Word.uwrite st q s ⟨Buf.idx_bound hs _ hq, hs'⟩)
        (by rw [Word.uwrite_eq, Word.size_write]; exact hs) (by rw [Word.uwrite_eq, Word.size_write]; exact hs')
    else foldGo p step mask t sh m hm nU hn (k + 1) st hs hs'
  else ⟨st, hs, hs'⟩
termination_by n - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k nU h]; omega)

theorem foldGo_spec (p : Parts n) (step : α → Fin n → α) (init : α) (mask t sh : UInt32) (P : Nat) (hP : 0 < P) (ht : t.toNat < P)
    (hmask : ∀ g : UInt32, (g &&& mask).toNat = g.toNat % P) (hsh : ∀ g : UInt32, (g >>> sh).toNat = g.toNat / P) (m : Nat)
    (hm) (nU : USize) (hn : nU.toNat = n) (k : USize) (st : ByteArray) (hs hs') (hk : k.toNat ≤ n)
    (H : ∀ q < m, Word.read st q = p.upTo step init k.toNat (q * P + t.toNat)) (q : Fin m) :
    (p.foldGo step mask t sh m hm nU hn k st hs hs').get q = (p.rowsOf (q.val * P + t.toNat)).foldl step init := by
  induction k, st, hs, hs' using foldGo.induct (p := p) (step := step) (mask := mask) (t := t) (sh := sh) (m := m) (hn := hn) with
  | hm => exact hm _
  | case1 k st hs hs' h hk' g hg q' hq' s ih =>
    rw [foldGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have hg : g.toNat % P = t.toNat := by rw [← hmask, beq_iff_eq.mp hg]
    have eq : q'.toNat = g.toNat / P := (UInt32.toNat_toUSize _).trans (hsh g)
    have eg : p.g ⟨k.toNat, hk'⟩ = q'.toNat * P + t.toNat := by
      rw [eq, ← hg, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    simp only [show (p.gid.get ⟨k.toNat, hk'⟩ &&& mask == t) = true from ‹_›, ite_true]
    apply ih (by omega)
    intro r hr
    rw [Word.uwrite_eq, e1, p.upTo_succ step init ⟨k.toNat, hk'⟩, eg]
    by_cases e : q'.toNat = r
    · subst e
      rw [ite_eq_left rfl, Word.read_write_self _ _ _ (by rw [hs]; exact Nat.mul_le_mul_right _ hr) hs', ← H _ hr]
      exact congrArg (step · _) (Word.uread_eq ..)
    · rw [Word.read_write_ne _ _ _ _ e, H r hr, ite_eq_right]
      intro e'
      exact e (Nat.eq_of_mul_eq_mul_right hP (by omega))
  | case2 k st hs hs' h hk' g hg ih =>
    rw [foldGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    rw [ite_eq_right (show ¬ (p.gid.get ⟨k.toNat, hk'⟩ &&& mask == t) = true from hg)]
    apply ih (by omega)
    intro r hr
    rw [e1, p.upTo_succ step init ⟨k.toNat, hk'⟩, H r hr, ite_eq_right]
    intro e
    apply hg
    rw [beq_iff_eq, ← UInt32.toNat_inj, hmask]
    show p.g ⟨k.toNat, hk'⟩ % P = _
    rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  | case3 k st hs hs' h =>
    rw [foldGo, dite_eq_right h]
    have e : k.toNat = n := by
      have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
      omega
    show Word.read st q.val = _
    rw [H _ q.isLt, e]
    unfold upTo rowsOf
    rw [List.take_of_length_le (by simp)]

/-- Tarefas de `foldP`: a maior potência de 2 até `T`, no máximo `2^10`. -/
def foldBits (T : Nat) : Nat := min T.log2 10

omit [Word α] in
theorem toNat_shift (g : UInt32) (b : Nat) (hb : b < 32) : (g >>> UInt32.ofNat b).toNat = g.toNat / 2 ^ b := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by show b < 2 ^ 32; omega), Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]

omit [Word α] in
theorem shift_lt (p : Parts n) (b : Nat) (hb : b ≤ 10) (i : Fin n) : (p.gid.get i >>> UInt32.ofNat b).toNat < p.ng / 2 ^ b + 1 := by
  rw [toNat_shift _ _ (by omega)]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (p.lt i)))

/-- `foldP` com `2^b` tarefas. -/
@[inline] def foldB [Cat.WordAppend α] (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (b : Nat) (hb : b ≤ 10) :
    Buf α p.ng :=
  let P := 2 ^ b
  have hP : 0 < P := Nat.two_pow_pos b
  let sh := UInt32.ofNat b
  let mask := UInt32.ofNat (P - 1)
  let m := p.ng / P + 1
  have h1 : p.ng * Word.width α < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) p.small
  if h2 : m * Word.width α < USize.size then
    let ts : Array (Buf α m) := (Array.ofFn (n := P) fun t => Task.spawn fun _ =>
      let st : Buf α m := Buf.ofFn m (fun _ => init) h2
      p.foldGo step mask (UInt32.ofNat t.val) sh m (shift_lt p b hb) (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0
        st.bytes st.size_eq st.lt_usize).map (·.get)
    Buf.ofFnT p.ng (fun g => (ts[g.val % P]'(by simp [ts]; exact Nat.mod_lt _ hP)).get
      ⟨g.val / P, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt g.isLt))⟩) h1 P
  else Buf.ofFn p.ng (fun g => (p.rowsOf g.val).foldl step init) h1

theorem get_foldB [Cat.WordAppend α] (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (b : Nat) (hb : b ≤ 10)
    (g : Fin p.ng) : (p.foldB step init hw h b hb).get g = (p.rowsOf g.val).foldl step init := by
  unfold foldB
  simp only
  split
  · have hP : 0 < 2 ^ b := Nat.two_pow_pos b
    have hP' : 2 ^ b ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hb
    have ht : g.val % 2 ^ b < 2 ^ b := Nat.mod_lt _ hP
    have et : (UInt32.ofNat (g.val % 2 ^ b)).toNat = g.val % 2 ^ b := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
    rw [Buf.get_ofFnT]
    simp only [Array.getElem_map, Array.getElem_ofFn]
    show (p.foldGo step _ _ _ _ _ _ _ _ _ _ _).get _ = _
    rw [p.foldGo_spec step init _ _ _ (2 ^ b) hP (by rw [et]; exact ht)
      (fun g => by
        rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega), Nat.and_two_pow_sub_one_eq_mod])
      (fun g => toNat_shift g b (by omega)) _ _ _ _ _ _ _ _ (by simp)
      (fun q hq => by
        rw [show ((0 : USize).toNat) = 0 by simp]
        exact (Buf.get_ofFn _ (fun _ => init) _ ⟨q, hq⟩).trans rfl), et]
    show (p.rowsOf (g.val / 2 ^ b * 2 ^ b + g.val % 2 ^ b)).foldl step init = _
    rw [Nat.mul_comm, Nat.div_add_mod]
  · rw [Buf.get_ofFn]

/-- **Estado de cada partição no fim**, com até `T` tarefas. -/
@[inline] def foldP [Cat.WordAppend α] (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (T : Nat) :
    Buf α p.ng := p.foldB step init hw h (foldBits T) (Nat.min_le_right ..)

theorem get_foldP [Cat.WordAppend α] (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (T : Nat)
    (g : Fin p.ng) : (p.foldP step init hw h T).get g = (p.rowsOf g.val).foldl step init := p.get_foldB ..

/-! ## Valores de uma coluna -/

omit [Word α] in
/-- Dobra dos bits dos valores não nulos de `d` por partição. -/
@[inline] def foldVals (p : Parts n) (d : Column .float64 n) (g : UInt64 → UInt64 → Fin n → UInt64) (h : n * 8 < USize.size)
    (T : Nat) : Buf UInt64 p.ng :=
  match d.valid with
  | none => p.foldP (fun a i => g a (Buf.get d.data i) i) 0 (Nat.le_refl 8) h T
  | some b => p.foldP (fun a i => if b.get i then g a (Buf.get d.data i) i else a) 0 (Nat.le_refl 8) h T

omit [Word α] in
theorem foldVals_eq (p : Parts n) (d : Column .float64 n) (g : UInt64 → UInt64 → Fin n → UInt64) (h : n * 8 < USize.size)
    (T : Nat) {β : Type} (dec : UInt64 → β) (G : β → Float → β) (x : Fin p.ng)
    (hg : ∀ a w i, p.g i = x.val → dec (g a w i) = G (dec a) (Float.ofBits w)) :
    dec ((p.foldVals d g h T).get x) = ((p.rowsOf x.val).filterMap d.get).foldl G (dec 0) := by
  have e : (p.foldVals d g h T).get x =
      (p.rowsOf x.val).foldl (fun a i => if d.validAt i then g a (Buf.get d.data i) i else a) 0 := by
    unfold foldVals
    cases hv : d.valid with
    | none => simp only; rw [p.get_foldP]; simp [Column.validAt, hv]
    | some b => simp only; rw [p.get_foldP]; simp [Column.validAt, hv]
  rw [e]
  have hm : ∀ i ∈ p.rowsOf x.val, p.g i = x.val := fun i hi => by simpa [Parts.rowsOf] using hi
  generalize p.rowsOf x.val = l at hm
  clear e
  generalize (0 : UInt64) = a
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih (fun i hi => hm i (List.mem_cons_of_mem _ hi)), List.filterMap_cons, Column.get_eq_validAt]
    cases d.validAt i with
    | false => rfl
    | true => exact congrArg (List.foldl G · _) (hg _ _ _ (hm i (List.mem_cons_self ..)))

omit [Word α] in
theorem foldl_count64 (l : List Float) (a : Nat) : l.foldl (fun (b : UInt64) _ => b + 1) (UInt64.ofNat a) = UInt64.ofNat (a + l.length) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, show UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) from (UInt64.ofNat_add ..).symm, ih, List.length_cons]
    congr 1; omega

omit [Word α] in
theorem length_rowsOf_filterMap_lt (p : Parts n) (d : Column .float64 n) (hn : n < 2 ^ 31) (x : Nat) :
    ((p.rowsOf x).filterMap d.get).length < 2 ^ 31 := by
  have h1 := List.length_filterMap_le d.get (p.rowsOf x)
  have h2 := List.length_filter_le (p.g · == x) (List.finRange n)
  rw [List.length_finRange] at h2
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hn

omit [Word α] in
/-- Quantos valores não nulos há em cada partição. -/
theorem get_foldVals_count (p : Parts n) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) (x : Fin p.ng) :
    ((p.foldVals d (fun a _ _ => a + 1) h T).get x).toNat = ((p.rowsOf x.val).filterMap d.get).length := by
  have hlen := p.length_rowsOf_filterMap_lt d hn x.val
  have e := p.foldVals_eq d (fun a _ _ => a + 1) h T (fun a => a) (fun a _ => a + 1) x (fun _ _ _ _ => rfl)
  rw [show (p.foldVals d (fun a _ _ => a + 1) h T).get x = _ from e, show (0 : UInt64) = UInt64.ofNat 0 from rfl, foldl_count64, Nat.zero_add]
  exact UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)

/-! ## Somas de inteiros -/

omit [Word α] in
/-- Soma de `f` dos valores não nulos de `d`, por partição. Por blocos de linhas, se as tabelas das tarefas couberem no número de linhas. -/
@[inline] def sumVals (p : Parts n) (d : Column .float64 n) (f : UInt64 → Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  if T * p.ng ≤ n then
    match d.valid with
    | none => Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) (· + ·) 0
        (fun i => f (Buf.get d.data i) i) p.small (by omega) T
    | some b => Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) (· + ·) 0
        (fun i => if b.get i then f (Buf.get d.data i) i else 0) p.small (by omega) T
  else p.foldVals d (fun a w i => a + f w i) h T

omit [Word α] in
/-- **É a dobra das linhas em sequência.** -/
theorem get_sumVals (p : Parts n) (d : Column .float64 n) (f : UInt64 → Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) (x : Fin p.ng) :
    (p.sumVals d f h T).get x = (p.foldVals d (fun a w i => a + f w i) h T).get x := by
  have hr : ∀ c : Nat, ((List.finRange n).filter fun i => (p.gid.get i).toUSize.toNat == c) = p.rowsOf c := by
    intro c; unfold rowsOf g; simp only [UInt32.toNat_toUSize]
  unfold sumVals
  split
  · unfold foldVals
    cases d.valid with
    | none =>
      simp only
      rw [Cells.get_fold _ _ _ _ _ _ _ _ UInt64.add_assoc UInt64.zero_add UInt64.add_zero, p.get_foldP, hr]
    | some b =>
      simp only
      rw [Cells.get_fold _ _ _ _ _ _ _ _ UInt64.add_assoc UInt64.zero_add UInt64.add_zero, p.get_foldP, hr]
      congr 1; funext a i
      split
      · rfl
      · exact UInt64.add_zero a
  · rfl

omit [Word α] in
/-- Quantos valores não nulos há em cada partição. -/
theorem get_sumVals_count (p : Parts n) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) (x : Fin p.ng) :
    ((p.sumVals d (fun _ _ => 1) h T).get x).toNat = ((p.rowsOf x.val).filterMap d.get).length := by
  rw [get_sumVals]; exact p.get_foldVals_count d h hn T x

end Parts
end Tabulean
