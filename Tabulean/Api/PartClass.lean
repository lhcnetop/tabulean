import Tabulean.Api.PartFold

/-! # As linhas separadas por classe de partição

`Parts.foldP` divide o trabalho pelas partições, e cada tarefa lê o número de todas as linhas para achar as suas. Aqui as linhas são
separadas uma vez: cada tarefa lê um bloco e põe cada linha na lista da sua classe, que é o resto do número da partição por `2^b`. Depois a
tarefa `t` dobra as listas da classe `t`, bloco a bloco, e as linhas de cada partição chegam na ordem do frame. Por isso uma soma de
`float64` dá os mesmos bits que a soma em sequência. A separação serve para várias dobras seguidas. -/

namespace Tabulean
namespace Parts
variable {n : Nat}

/-- As linhas de cada classe, por blocos. `rows[b][t]` são as da classe `t` no bloco `b`. -/
structure Classes (p : Parts n) where
  b : Nat
  hb : b ≤ 10
  rows : Array (Array (Array (Fin n)))
  ok : ∀ t < 2 ^ b, (rows.toList.flatMap fun a => (a.getD t #[]).toList) = (List.finRange n).filter fun i => p.g i % 2 ^ b == t

/-- As linhas `[lo, hi)` em `P` listas. -/
@[inline] def separa (p : Parts n) (mask : UInt32) (P lo hi : Nat) : Array (Array (Fin n)) :=
  foldR (fun a i => a.modify (p.gid.get i &&& mask).toNat (·.push i)) lo hi
    (Array.ofFn (n := P) fun _ => Array.emptyWithCapacity ((hi - lo) / P * 5 / 4 + 4))

theorem separa_spec (p : Parts n) (mask : UInt32) (P : Nat) (hmask : ∀ g : UInt32, (g &&& mask).toNat = g.toNat % P) (t : Nat) (ht : t < P)
    (lo : Nat) : ∀ hi, lo ≤ hi → hi ≤ n → ∀ c : Nat, (((List.finRange n).take lo).filter fun i => p.g i % P == t) ++
      ((foldR (fun a i => a.modify (p.gid.get i &&& mask).toNat (·.push i)) lo hi
        (Array.ofFn (n := P) fun _ => (Array.emptyWithCapacity c : Array (Fin n)))).getD t #[]).toList =
      ((List.finRange n).take hi).filter fun i => p.g i % P == t := by
  intro hi hlo
  suffices ∀ hi, lo ≤ hi → hi ≤ n → ∀ c : Nat, let r := (foldR (fun a i => a.modify (p.gid.get i &&& mask).toNat (·.push i)) lo hi
      (Array.ofFn (n := P) fun _ => (Array.emptyWithCapacity c : Array (Fin n)))); r.size = P ∧
      (((List.finRange n).take lo).filter fun i => p.g i % P == t) ++ (r.getD t #[]).toList = ((List.finRange n).take hi).filter fun i => p.g i % P == t from
    fun hn c => (this hi hlo hn c).2
  intro hi
  induction hi with
  | zero => intro hlo _ c; simp only; rw [foldR_stop_of_ge _ _ _ _ (Nat.zero_le _), Nat.le_zero.mp hlo]; simp [Array.getD, ht]
  | succ hi ih =>
    intro hlo hn c
    rcases Nat.eq_or_lt_of_le hlo with e | hlo
    · simp only; rw [foldR_stop_of_ge _ _ _ _ (Nat.le_of_eq e.symm), e]; simp [Array.getD, ht]
    have hlo : lo ≤ hi := by omega
    obtain ⟨h1, h2⟩ := ih hlo (by omega) c
    simp only at h1 h2 ⊢
    rw [foldR_split _ lo hi (hi + 1) _ hlo (by omega), foldR_step _ hi (hi + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (hi + 1) (hi + 1) _ (by omega)]
    generalize foldR (fun a i => a.modify (p.gid.get i &&& mask).toNat (·.push i)) lo hi
      (Array.ofFn (n := P) fun _ => (Array.emptyWithCapacity c : Array (Fin n))) = r at h1 h2 ⊢
    refine ⟨by simpa using h1, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.filter_append, ← h2, List.append_assoc]
    congr 1
    simp only [List.getElem_finRange, Option.toList_some, hmask, Fin.cast_mk]
    have ht' : t < r.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    show _ = _ ++ List.filter (fun i => p.g i % P == t) [⟨hi, by omega⟩]
    by_cases e : p.g ⟨hi, by omega⟩ % P = t
    · rw [show ((p.gid.get ⟨hi, by omega⟩).toNat % P) = t from e]
      simp [e, Array.getElem?_eq_getElem ht']
    · rw [ite_eq_right (show ¬ (p.gid.get ⟨hi, by omega⟩).toNat % P = t from e)]
      simp [e]

/-- Separa as linhas, com um bloco por tarefa. -/
def classes (p : Parts n) (T : Nat) : p.Classes :=
  let b := foldBits T
  have hb : b ≤ 10 := Nat.min_le_right ..
  let T := max T 1
  let mask := UInt32.ofNat (2 ^ b - 1)
  { b, hb, rows := parCombine T (fun k => p.separa mask (2 ^ b) (cut n T k.val) (cut n T (k.val + 1))) Array.push #[] T
    ok := fun t ht => by
      have hmask : ∀ g : UInt32, (g &&& mask).toNat = g.toNat % 2 ^ b := fun g => by
        have : 2 ^ b ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hb
        rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega), Nat.and_two_pow_sub_one_eq_mod]
      rw [parCombine_eq]
      have key : ∀ k, k ≤ T → ((foldR (n := T) (fun acc k => acc.push (p.separa mask (2 ^ b) (cut n T k.val) (cut n T (k.val + 1)))) 0 k #[]).toList.flatMap
          fun a => (a.getD t #[]).toList) = ((List.finRange n).take (cut n T k)).filter fun i => p.g i % 2 ^ b == t := by
        intro k hk
        induction k with
        | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; simp [cut]
        | succ k ih =>
          rw [foldR_split _ 0 k (k + 1) _ (by omega) (by omega), foldR_step _ k (k + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (k + 1) (k + 1) _ (by omega),
            Array.toList_push, List.flatMap_append, ih (by omega), List.flatMap_singleton]
          exact p.separa_spec mask _ hmask t ht _ _ (cut_mono n T k) (Cells.cut_le T (k + 1) hk) _
      rw [key T (Nat.le_refl _), show cut n T T = n by unfold cut; exact Nat.mul_div_cancel_left _ (by omega), List.take_of_length_le (by simp)] }

variable {α : Type} [Word α]

/-- Troca a palavra `q` de `st`. -/
@[inline] def upd {m : Nat} (st : Buf α m) (q : USize) (hq : q.toNat < m) (f : α → α) : Buf α m :=
  have hb : q.toNat * Word.width α + Word.width α ≤ st.bytes.size ∧ st.bytes.size < USize.size := ⟨Buf.idx_bound st.size_eq _ hq, st.lt_usize⟩
  ⟨Word.uwrite st.bytes q (f (Word.uread st.bytes q hb)) hb, by rw [Word.uwrite_eq, Word.size_write]; exact st.size_eq,
    by rw [Word.uwrite_eq, Word.size_write]; exact st.lt_usize⟩

theorem get_upd {m : Nat} (st : Buf α m) (q : USize) (hq) (f : α → α) (x : Fin m) : (upd st q hq f).get x = if q.toNat = x.val then f (st.get x) else st.get x := by
  unfold upd Buf.get
  simp only
  rw [Word.uwrite_eq]
  split
  · rename_i e
    rw [← e, Word.read_write_self _ _ _ (by rw [st.size_eq]; exact Nat.mul_le_mul_right _ hq) st.lt_usize, Word.uread_eq]
  · rename_i e; exact Word.read_write_ne _ _ _ _ e

/-- Estado de cada partição no fim, com as linhas já separadas e uma tarefa por classe. -/
@[inline] def foldC (p : Parts n) (c : p.Classes) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) : Buf α p.ng :=
  let m := p.ng / 2 ^ c.b + 1
  let sh := UInt32.ofNat c.b
  have h1 : p.ng * Word.width α < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) p.small
  if h2 : m * Word.width α < USize.size then
    let rs : Array (Buf α m) := parCombine (2 ^ c.b) (fun t => c.rows.foldl (fun st a => (a.getD t.val #[]).foldl
      (fun st i => upd st (p.gid.get i >>> sh).toUSize (by rw [UInt32.toNat_toUSize]; exact shift_lt p c.b c.hb i) (step · i)) st)
      (Buf.ofFn m (fun _ => init) h2)) Array.push #[] (2 ^ c.b)
    Buf.ofFn p.ng (fun g => match rs[g.val % 2 ^ c.b]? with
      | some r => r.get ⟨g.val / 2 ^ c.b, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt g.isLt))⟩
      | none => init) h1
  else Buf.ofFn p.ng (fun g => (p.rowsOf g.val).foldl step init) h1

theorem getElem?_parPush {β : Type} {nb : Nat} (r : Fin nb → β) (T : Nat) (t : Nat) (ht : t < nb) : (parCombine nb r Array.push #[] T)[t]? = some (r ⟨t, ht⟩) := by
  rw [parCombine_eq, foldR_full]
  have : ∀ (l : List (Fin nb)) (a : Array β), l.foldl (fun acc b => acc.push (r b)) a = a ++ (l.map r).toArray := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih]; simp
  rw [this]; simp [ht]

/-- **É a dobra das linhas de cada partição, em ordem.** -/
theorem get_foldC (p : Parts n) (c : p.Classes) (step : α → Fin n → α) (init : α) (hw) (g : Fin p.ng) :
    (p.foldC c step init hw).get g = (p.rowsOf g.val).foldl step init := by
  unfold foldC
  simp only
  split
  · rw [Buf.get_ofFn]
    have hP : 0 < 2 ^ c.b := Nat.two_pow_pos _
    rw [getElem?_parPush _ _ _ (Nat.mod_lt _ hP)]
    simp only
    have inner : ∀ (l : List (Fin n)) (st : Buf α (p.ng / 2 ^ c.b + 1)) (x : Fin (p.ng / 2 ^ c.b + 1)),
        (l.foldl (fun st i => upd st (p.gid.get i >>> UInt32.ofNat c.b).toUSize (by rw [UInt32.toNat_toUSize]; exact shift_lt p c.b c.hb i) (step · i)) st).get x =
          (l.filter fun i => p.g i / 2 ^ c.b == x.val).foldl step (st.get x) := by
      intro l
      induction l with
      | nil => intro st x; rfl
      | cons i l ih =>
        intro st x
        rw [List.foldl_cons, ih, get_upd, UInt32.toNat_toUSize, toNat_shift _ _ (by have := c.hb; omega), List.filter_cons]
        by_cases e : p.g i / 2 ^ c.b = x.val
        · rw [ite_eq_left (show (p.gid.get i).toNat / 2 ^ c.b = x.val from e)]; simp [e]
        · rw [ite_eq_right (show ¬ (p.gid.get i).toNat / 2 ^ c.b = x.val from e)]; simp [e]
    have outer : ∀ (bs : List (Array (Array (Fin n)))) (t : Nat) (st : Buf α (p.ng / 2 ^ c.b + 1)) (x : Fin (p.ng / 2 ^ c.b + 1)),
        (bs.foldl (fun st a => (a.getD t #[]).foldl (fun st i => upd st (p.gid.get i >>> UInt32.ofNat c.b).toUSize
          (by rw [UInt32.toNat_toUSize]; exact shift_lt p c.b c.hb i) (step · i)) st) st).get x =
          ((bs.flatMap fun a => (a.getD t #[]).toList).filter fun i => p.g i / 2 ^ c.b == x.val).foldl step (st.get x) := by
      intro bs t
      induction bs with
      | nil => intro st x; rfl
      | cons a bs ih => intro st x; rw [List.foldl_cons, ih, ← Array.foldl_toList, inner, List.flatMap_cons, List.filter_append, List.foldl_append]
    rw [← Array.foldl_toList, outer, c.ok _ (Nat.mod_lt _ hP), Buf.get_ofFn, List.filter_filter]
    congr 1
    unfold rowsOf
    apply List.filter_congr; intro i _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨e1, e2⟩; rw [← Nat.div_add_mod (p.g i) (2 ^ c.b), e1, e2, Nat.div_add_mod]
    · intro e; rw [e]; exact ⟨rfl, rfl⟩
  · rw [Buf.get_ofFn]

omit [Word α] in
/-- `foldVals`, com as linhas já separadas, se houver. -/
@[inline] def foldCols (p : Parts n) (c : Option p.Classes) (d : Column .float64 n) (g : UInt64 → UInt64 → Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) :
    Buf UInt64 p.ng :=
  match c with
  | none => p.foldVals d g h T
  | some c => match d.valid with
    | none => p.foldC c (fun a i => g a (Buf.get d.data i) i) 0 (Nat.le_refl 8)
    | some b => p.foldC c (fun a i => if b.get i then g a (Buf.get d.data i) i else a) 0 (Nat.le_refl 8)

omit [Word α] in
theorem get_foldCols (p : Parts n) (c : Option p.Classes) (d : Column .float64 n) (g : UInt64 → UInt64 → Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat)
    (x : Fin p.ng) : (p.foldCols c d g h T).get x = (p.foldVals d g h T).get x := by
  unfold foldCols
  split
  · rfl
  · unfold foldVals
    cases d.valid with
    | none => simp only; rw [p.get_foldC, p.get_foldP]
    | some b => simp only; rw [p.get_foldC, p.get_foldP]

omit [Word α] in
/-- Quantos valores não nulos há em cada partição: por blocos de linhas, se as tabelas das tarefas couberem no número de linhas. -/
def contaVals (p : Parts n) (c : Option p.Classes) (d : Column .float64 n) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  if T * p.ng ≤ n then p.sumVals d (fun _ _ => 1) h T else p.foldCols c d (fun a _ _ => a + 1) h T

omit [Word α] in
theorem get_contaVals (p : Parts n) (c : Option p.Classes) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) (x : Fin p.ng) :
    ((p.contaVals c d h T).get x).toNat = ((p.rowsOf x.val).filterMap d.get).length := by
  unfold contaVals
  split
  · exact p.get_sumVals_count d h hn T x
  · rw [p.get_foldCols]; exact p.get_foldVals_count d h hn T x

end Parts
end Tabulean
