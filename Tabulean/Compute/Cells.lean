import Tabulean.Compute.BufPar

/-! # Dobra por célula, em blocos de linhas

`Cells.fold` tem uma tabela de `m` células. A linha `i` junta `val i` à célula `cell i`, com `op`. Em paralelo, cada bloco de linhas
enche a sua tabela, e as tabelas se juntam em ordem, célula a célula. Como cada linha é lida por uma tarefa só, o trabalho total não
cresce com o número de tarefas, a não ser pelas `m` células de cada tabela. Precisa de uma operação associativa com neutro: serve
para contar, somar inteiros e marcar presença, e não para somar `float64`. -/

namespace Tabulean
namespace Cells
variable {α : Type} [Word α] {n m : Nat}

/-- As linhas `[k, hi)` na tabela `st`. -/
@[specialize] def go (cell : Fin n → USize) (hc : ∀ i, (cell i).toNat < m) (op : α → α → α) (val : Fin n → α) (hi : USize) (hhi : hi.toNat ≤ n)
    (k : USize) (st : ByteArray) (hs : st.size = m * Word.width α) (hs' : st.size < USize.size) : Buf α m :=
  if h : k < hi then
    let i : Fin n := ⟨k.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    let c := cell i
    have hb := Buf.idx_bound hs _ (hc i)
    go cell hc op val hi hhi (k + 1) (Word.uwrite st c (op (Word.uread st c ⟨hb, hs'⟩) (val i)) ⟨hb, hs'⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact hs) (by rw [Word.uwrite_eq, Word.size_write]; exact hs')
  else ⟨st, hs, hs'⟩
termination_by hi.toNat - k.toNat
decreasing_by rw [usize_toNat_succ k hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- O que a linha `i` faz na célula `c`. -/
def step (cell : Fin n → USize) (op : α → α → α) (val : Fin n → α) (c : Nat) (a : α) (i : Fin n) : α :=
  if (cell i).toNat = c then op a (val i) else a

theorem go_spec (cell : Fin n → USize) (hc) (op : α → α → α) (val : Fin n → α) (hi : USize) (hhi) (c : Fin m) :
    ∀ (r : Nat) (k : USize) (st : ByteArray) (hs : st.size = m * Word.width α) (hs'), hi.toNat - k.toNat = r →
      (go cell hc op val hi hhi k st hs hs').get c = foldR (step cell op val c.val) k.toNat hi.toNat (Word.read st c.val) := by
  intro r
  induction r with
  | zero =>
    intro k st hs hs' hr
    rw [go, dite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega), foldR_stop _ _ _ _ (by omega)]; rfl
  | succ r ih =>
    intro k st hs hs' hr
    have h : k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have e := usize_toNat_succ k hi h
    rw [go, dite_eq_left h]
    refine (ih (k + 1) _ _ _ (by omega)).trans ?_
    rw [e, foldR_step _ k.toNat _ _ (by omega) (by omega), Word.uwrite_eq]
    congr 1
    unfold step
    by_cases hq : (cell ⟨k.toNat, by omega⟩).toNat = c.val
    · rw [ite_eq_left hq, hq, Word.read_write_self _ _ _ (by rw [hs]; exact Nat.mul_le_mul_right _ c.isLt) hs', Word.uread_eq, hq]
    · rw [ite_eq_right hq, Word.read_write_ne _ _ _ _ hq]

/-- A tabela das linhas `[lo, hi)`. -/
@[inline] def block (cell : Fin n → USize) (hc : ∀ i, (cell i).toNat < m) (op : α → α → α) (e : α) (val : Fin n → α) (hm : m * Word.width α < USize.size)
    (hn : n < USize.size) (lo hi : Nat) (hhi : hi ≤ n) : Buf α m :=
  let st : Buf α m := Buf.ofFn m (fun _ => e) hm
  go cell hc op val (USize.ofNat hi) (by rw [toNat_ofNat_lt (by omega)]; exact hhi) (USize.ofNat lo) st.bytes st.size_eq st.lt_usize

theorem get_block (cell : Fin n → USize) (hc) (op : α → α → α) (e : α) (val : Fin n → α) (hm : m * Word.width α < USize.size) (hn)
    (lo hi : Nat) (hhi : hi ≤ n) (hlo : lo ≤ hi) (c : Fin m) :
    (block cell hc op e val hm hn lo hi hhi).get c = foldR (step cell op val c.val) lo hi e := by
  unfold block
  rw [go_spec cell hc op val _ _ c _ _ _ _ _ rfl, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  congr 1
  exact Buf.get_ofFn m (fun _ => e) hm c

theorem cut_le (nb t : Nat) (h : t ≤ nb) : cut n nb t ≤ n := by
  unfold cut
  rcases Nat.eq_zero_or_pos nb with rfl | h0
  · simp
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/-- A tabela de todas as linhas, com uma tabela por tarefa. -/
@[inline] def fold (cell : Fin n → USize) (hc : ∀ i, (cell i).toNat < m) (op : α → α → α) (e : α) (val : Fin n → α) (hm : m * Word.width α < USize.size)
    (hn : n < USize.size) (T : Nat) : Buf α m :=
  if T ≤ 1 then block cell hc op e val hm hn 0 n (Nat.le_refl _) else
    parCombine T (fun b => block cell hc op e val hm hn (cut n T b.val) (cut n T (b.val + 1)) (cut_le _ _ b.isLt))
      (fun a t => Buf.ofFn m (fun c => op (a.get c) (t.get c)) hm) (Buf.ofFn m (fun _ => e) hm) T

/-- **A célula `c` junta, em ordem, os valores das linhas dela**, com qualquer número de tarefas. -/
theorem get_fold (cell : Fin n → USize) (hc) (op : α → α → α) (e : α) (val : Fin n → α) (hm : m * Word.width α < USize.size) (hn) (T : Nat)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (lid : ∀ a, op e a = a) (rid : ∀ a, op a e = a) (c : Fin m) :
    (fold cell hc op e val hm hn T).get c = ((List.finRange n).filter fun i => (cell i).toNat == c.val).foldl (fun a i => op a (val i)) e := by
  have main : (fold cell hc op e val hm hn T).get c = foldR (step cell op val c.val) 0 n e := by
    unfold fold
    split
    · exact get_block _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) c
    rename_i hT
    rw [parCombine_eq]
    have hstep : step cell op val c.val = fun a i => op a (if (cell i).toNat = c.val then val i else e) := by
      funext a i; unfold step; split
      · rfl
      · exact (rid a).symm
    have key : ∀ b, b ≤ T → (foldR (n := T) (fun a b => Buf.ofFn m (fun c => op (a.get c) ((block cell hc op e val hm hn (cut n T b.val)
        (cut n T (b.val + 1)) (cut_le _ _ b.isLt)).get c)) hm) 0 b (Buf.ofFn m (fun _ => e) hm)).get c = foldR (step cell op val c.val) 0 (cut n T b) e := by
      intro b hb
      induction b with
      | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by simp [cut]), Buf.get_ofFn]
      | succ b ih =>
        rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega),
          Buf.get_ofFn, ih (by omega), get_block _ _ _ _ _ _ _ _ _ _ (cut_mono n T b),
          foldR_split _ 0 (cut n T b) (cut n T (b + 1)) e (Nat.zero_le _) (cut_mono n T b)]
        rw [hstep]
        exact (foldR_hom op e _ assoc lid rid _ _ _).symm
    rw [key T (Nat.le_refl _), show cut n T T = n by unfold cut; exact Nat.mul_div_cancel_left _ (by omega)]
  rw [main, foldR_full, List.foldl_filter]
  unfold step
  simp only [beq_iff_eq]

end Cells
end Tabulean
