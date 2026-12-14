import Tabulean.Compute.BufPar

/-! # Uma passada com estado, em paralelo

`Buf.scanT` percorre as linhas com um estado (`step`) e escreve uma palavra por linha (`out`). Em paralelo, cada bloco precisa do
estado com que começa. Esses estados são um **palpite**: um resumo de cada bloco, calculado antes, e a junção deles em ordem. Depois
que os blocos rodam, confere-se que cada um terminou no estado com que o seguinte começou. Se algum não bater, refaz em série. Por
isso o resultado (`get_scanT`) vale para qualquer `resumo` e qualquer `junta`, sem supor nada deles. -/

namespace Tabulean
namespace Buf
variable {α S : Type} [Word α] {n : Nat}

/-- As linhas `[k, hi)`, com o estado `s`; a linha `lo` fica na palavra `0` de `o`. -/
@[specialize] def scanGo (step : S → Fin n → S) (out : S → Fin n → α) {m : Nat} (lo hi : USize) (hhi : hi.toNat ≤ n) (hm : hi.toNat ≤ lo.toNat + m)
    (k : USize) (hk : lo ≤ k) (o : ByteArray) (ho : o.size = m * Word.width α) (ho' : o.size < USize.size) (s : S) : Buf α m × S :=
  if h : k < hi then
    have h1 := USize.lt_iff_toNat_lt.mp h
    let i : Fin n := ⟨k.toNat, Nat.lt_of_lt_of_le h1 hhi⟩
    let s := step s i
    scanGo step out lo hi hhi hm (k + 1) (by rw [USize.le_iff_toNat_le] at hk ⊢; rw [usize_toNat_succ k hi h]; omega)
      (Word.uwrite o (k - lo) (out s i) ⟨Buf.idx_bound ho _ (by rw [USize.toNat_sub_of_le _ _ hk]; have := USize.le_iff_toNat_le.mp hk; omega), ho'⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ho) (by rw [Word.uwrite_eq, Word.size_write]; exact ho') s
  else (⟨o, ho, ho'⟩, s)
termination_by hi.toNat - k.toNat
decreasing_by rw [usize_toNat_succ k hi h]; omega

theorem scanGo_spec (step : S → Fin n → S) (out : S → Fin n → α) {m : Nat} (lo hi : USize) (hhi : hi.toNat ≤ n) (hm : hi.toNat = lo.toNat + m) :
    ∀ (r : Nat) (k : USize) (hk : lo ≤ k) (o : ByteArray) (ho ho') (s : S), hi.toNat - k.toNat = r →
      (scanGo step out lo hi hhi (Nat.le_of_eq hm) k hk o ho ho' s).2 = foldR step k.toNat hi.toNat s ∧
      ∀ j : Fin m, (scanGo step out lo hi hhi (Nat.le_of_eq hm) k hk o ho ho' s).1.get j =
        if lo.toNat + j.val < k.toNat then Word.read o j.val
        else out (foldR step k.toNat (lo.toNat + j.val + 1) s) ⟨lo.toNat + j.val, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro k hk o ho ho' s hr
    have hlt : ¬ k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    rw [scanGo, dite_eq_right hlt]
    refine ⟨(foldR_stop _ _ _ _ (by omega)).symm, fun j => ?_⟩
    rw [ite_eq_left (by omega)]; rfl
  | succ r ih =>
    intro k hk o ho ho' s hr
    have hlt : k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have hs := usize_toNat_succ k hi hlt
    have hk' := USize.le_iff_toNat_le.mp hk
    rw [scanGo, dite_eq_left hlt]
    obtain ⟨i1, i2⟩ := ih (k + 1) (by rw [USize.le_iff_toNat_le, hs]; omega)
      (Word.uwrite o (k - lo) (out (step s ⟨k.toNat, by omega⟩) ⟨k.toNat, by omega⟩) ⟨Buf.idx_bound ho _ (by rw [USize.toNat_sub_of_le _ _ hk]; omega), ho'⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact ho) (by rw [Word.uwrite_eq, Word.size_write]; exact ho') (step s ⟨k.toNat, by omega⟩) (by omega)
    refine ⟨i1.trans ?_, fun j => (i2 j).trans ?_⟩
    · rw [hs, ← foldR_step step _ _ _ (by omega) (by omega)]
    · rw [hs, Word.uwrite_eq, USize.toNat_sub_of_le _ _ hk]
      by_cases e : lo.toNat + j.val < k.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e, Word.read_write_ne _ _ _ _ (by omega)]
      · by_cases e2 : lo.toNat + j.val = k.toNat
        · rw [ite_eq_left (by omega), ite_eq_right e, show k.toNat - lo.toNat = j.val by omega,
            Word.read_write_self _ _ _ (by rw [ho]; exact Nat.mul_le_mul_right _ j.isLt) ho', foldR_step step _ _ _ (by omega) (by omega),
            foldR_stop step _ _ _ (by omega)]
          congr 1
          exact Fin.ext e2.symm
        · rw [ite_eq_right (by omega), ite_eq_right e, foldR_step step k.toNat _ _ (by omega) (by omega)]

/-- As `m` linhas a partir de `lo`, com o estado `s`. -/
@[inline] def scanBlock (step : S → Fin n → S) (out : S → Fin n → α) (h : n * Word.width α < USize.size) (lo m : Nat) (hm : lo + m ≤ n) (s : S) : Buf α m × S :=
  have hn : n < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Word.width_pos (α := α))) h
  scanGo step out (USize.ofNat lo) (USize.ofNat (lo + m)) (by rw [toNat_ofNat_lt (by omega)]; exact hm)
    (by rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (USize.ofNat lo) (USize.le_refl _)
    (ByteArray.replicate (m * Word.width α) 0) (size_replicate _ _)
    (by rw [size_replicate]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h) s

theorem scanBlock_spec (step : S → Fin n → S) (out : S → Fin n → α) (h) (lo m : Nat) (hm : lo + m ≤ n) (s : S) :
    (scanBlock step out h lo m hm s).2 = foldR step lo (lo + m) s ∧
    ∀ j : Fin m, (scanBlock step out h lo m hm s).1.get j = out (foldR step lo (lo + j.val + 1) s) ⟨lo + j.val, by omega⟩ := by
  have hn : n < USize.size := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Word.width_pos (α := α))) h
  have e1 : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  have e2 : (USize.ofNat (lo + m)).toNat = lo + m := toNat_ofNat_lt (by omega)
  obtain ⟨a, b⟩ := scanGo_spec step out (USize.ofNat lo) (USize.ofNat (lo + m)) (by rw [e2]; exact hm) (by rw [e1, e2]) _ (USize.ofNat lo) (USize.le_refl _)
    (ByteArray.replicate (m * Word.width α) 0) (size_replicate _ _) (by rw [size_replicate]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h) s rfl
  refine ⟨a.trans (by rw [e1, e2]), fun j => (b j).trans ?_⟩
  rw [ite_eq_right (by omega)]
  simp only [e1]

/-- O bloco `b`, com o estado `s`. -/
@[inline] def scanB (step : S → Fin n → S) (out : S → Fin n → α) (h : n * Word.width α < USize.size) (s : S) (b : Fin (nBlocks n)) : ((m : Nat) × Buf α m) × S :=
  let r := scanBlock step out h (b.val * blockSize) (min blockSize (n - b.val * blockSize))
    (by have := b.isLt; unfold nBlocks blockSize at this; unfold blockSize; omega) s
  (⟨_, r.1⟩, r.2)

variable [DecidableEq S]

/-- Os estados de começo, um por bloco, e o do fim. -/
def comecos (s0 : S) (junta : S → S → S) (rs : List S) : Array S := (rs.foldl (fun (a : Array S × S) r => let s := junta a.2 r; (a.1.push s, s)) (#[s0], s0)).1

/-- Cada bloco terminou no estado com que o seguinte começou? -/
def confere (A : Array S) (s0 : S) (rs : List S) : Bool := decide (A.getD 0 s0 = s0) && (rs.zipIdx.all fun p => decide (p.1 = A.getD (p.2 + 1) s0))

/-- A passada com estado, em até `T` tarefas. `resumo b` e `junta` só servem para adivinhar os estados de começo. -/
@[specialize] def scanT [Cat.WordAppend α] (step : S → Fin n → S) (out : S → Fin n → α) (s0 : S) (resumo : Fin (nBlocks n) → S) (junta : S → S → S)
    (h : n * Word.width α < USize.size) (T : Nat) : Buf α n :=
  if T ≤ 1 ∨ n ≤ blockSize then (scanBlock step out h 0 n (by omega) s0).1
  else
    let A := comecos s0 junta ((lanes (nBlocks n) T resumo).map Task.get)
    let rs := (lanes (nBlocks n) T (fun b => scanB step out h (A.getD b.val s0) b)).map Task.get
    match if confere A s0 (rs.map (·.2)) then Cat.catT? (rs.map fun r => Task.pure r.1) n else none with
    | some b => b
    | none => (scanBlock step out h 0 n (by omega) s0).1

omit [DecidableEq S] in
theorem scanBlock_all (step : S → Fin n → S) (out : S → Fin n → α) (h) (s0 : S) (i : Fin n) :
    (scanBlock step out h 0 n (by omega) s0).1.get i = out (foldR step 0 (i.val + 1) s0) i := by
  rw [(scanBlock_spec step out h 0 n (by omega) s0).2 i]
  simp only [Nat.zero_add]

/-- **A palavra `i` é `out` do estado depois da linha `i`**, para todo `resumo`, `junta` e número de tarefas. -/
theorem get_scanT [Cat.WordAppend α] (step : S → Fin n → S) (out : S → Fin n → α) (s0 : S) (resumo : Fin (nBlocks n) → S) (junta : S → S → S) (h) (T : Nat) (i : Fin n) :
    (scanT step out s0 resumo junta h T).get i = out (foldR step 0 (i.val + 1) s0) i := by
  unfold scanT
  split
  · exact scanBlock_all step out h s0 i
  · simp only [lanes_get]
    generalize comecos s0 junta (List.ofFn resumo) = A
    split
    · rename_i b hb
      split at hb
      case isFalse => cases hb
      rename_i hc
      simp only [confere, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨c0, c1⟩ := hc
      have nx : ∀ b : Fin (nBlocks n), (scanB step out h (A.getD b.val s0) b).2 = A.getD (b.val + 1) s0 := fun b => by
        have := c1 ((scanB step out h (A.getD b.val s0) b).2, b.val) (by
          rw [List.mem_zipIdx_iff_getElem?]; simp)
        simpa using this
      have st : ∀ b, b < nBlocks n → A.getD b s0 = foldR step 0 (b * blockSize) s0 := by
        intro b
        induction b with
        | zero => intro _; rw [c0, foldR_stop _ _ _ _ (by omega)]
        | succ b ih =>
          intro hb
          have hb' : (b + 1) * blockSize < n := by unfold nBlocks blockSize at hb; unfold blockSize; omega
          have hm : b * blockSize + min blockSize (n - b * blockSize) = (b + 1) * blockSize := by
            rw [Nat.succ_mul] at hb' ⊢; omega
          refine (nx ⟨b, by omega⟩).symm.trans (((scanBlock_spec step out h (b * blockSize) _ _ (A.getD b s0)).1).trans ?_)
          rw [hm, ih (by omega), ← foldR_split step 0 (b * blockSize) _ s0 (Nat.zero_le _) (by rw [Nat.succ_mul]; omega)]
      rw [Cat.catT?_eq] at hb
      have e := (Cat.bufL_cat? hb).trans ((congrArg (List.flatMap _) (by simp [Function.comp_def])).trans
        (flatMap_ofFn_blocks (fun b => (scanB step out h (A.getD b.val s0) b).1) (fun p : (m : Nat) × Buf α m => Cat.bufL p.2)
          (List.ofFn fun i : Fin n => out (foldR step 0 (i.val + 1) s0) i) (by simp) (fun b => by
            apply List.ext_getElem
            · simp [Cat.bufL, scanB]
            · intro j h1 h2
              simp only [Cat.bufL, scanB, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
              refine ((scanBlock_spec step out h _ _ _ (A.getD b.val s0)).2 _).trans (congrArg (fun s => out s _) ?_)
              refine (congrArg (foldR step _ _) (st b.val b.isLt)).trans ?_
              exact (foldR_split step 0 (b.val * blockSize) _ s0 (Nat.zero_le _) (by omega)).symm)))
      have e := congrArg (fun l : List α => l[i.val]?) e
      simpa [Cat.bufL] using e
    · exact scanBlock_all step out h s0 i

end Buf
end Tabulean
