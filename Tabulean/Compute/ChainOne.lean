import Tabulean.Proof.Chain
import Tabulean.Compute.BufPar

/-! # Join com no máximo um par por linha

Num join por chave única do outro lado, cada linha da esquerda tem um par ou nenhum, e o resultado cabe num
`u32` por linha: `0` é nenhum, `r + 1` é a linha direita `r`. Não é preciso montar as listas de pares, e as
linhas da esquerda saem na ordem em que já estão.

`look?` procura todas as linhas em blocos e devolve `none` se alguma tiver dois pares. Uma amostra de
1024 linhas é testada antes, para que um join de muitos para muitos desista cedo; com `all`, também desiste se alguma
delas não tiver par (um join interno que descarta linhas não ganha com este caminho). `look?_spec` liga o buffer à
definição (`matchesOf`). -/

namespace Tabulean
open Raw

namespace Chain
variable {K : Type} {nl nr : Nat}

/-- Mais de um par. -/
def DUP : UInt32 := 0xFFFFFFFF

/-- O par único na cadeia `s`: `0` se não há, `r + 1` se é a linha `r`, `DUP` se há mais de um. `acc` é o que
já foi achado. -/
@[specialize] def oneGo (R : Right) (p : Fin nr → Bool) (nU : USize) (hn : nU.toNat ≤ nr) (s : USize) (acc : UInt32) : UInt32 :=
  let r := nU - s
  if hr : r < nU then
    if p ⟨r.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn⟩ then
      if acc == 0 then oneGo R p nU hn (R.step r s) (r.toUInt32 + 1) else DUP
    else oneGo R p nU hn (R.step r s) acc
  else acc
termination_by s.toNat
decreasing_by all_goals exact R.step_lt _ _ (pos_of_sub_lt nU s hr)

/-- A linha que o código guarda. -/
def rowsOf (nr : Nat) (c : UInt32) : List (Fin nr) :=
  let v := (c - 1).toNat
  if h : v < nr then [⟨v, h⟩] else []

theorem code_eq (hr : nr < 2 ^ 32 - 1) (r : Fin nr) : (UInt32.ofNat r.val + 1) ≠ 0 ∧ (UInt32.ofNat r.val + 1) ≠ DUP ∧
    rowsOf nr (UInt32.ofNat r.val + 1) = [r] := by
  have hl := r.isLt
  have e0 : (UInt32.ofNat r.val).toNat = r.val := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
  have e1 : (UInt32.ofNat r.val + 1).toNat = r.val + 1 := by
    rw [UInt32.toNat_add, e0]; show (r.val + 1) % 2 ^ 32 = _; omega
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg UInt32.toNat h; rw [e1] at this; simp at this
  · have := congrArg UInt32.toNat h
    rw [e1] at this
    have e : DUP.toNat = 2 ^ 32 - 1 := rfl
    omega
  · simp only [rowsOf, UInt32.add_sub_cancel, e0, hl, dite_true]

theorem rowsOf_of_lt {c : UInt32} (h : (c - 1).toNat < nr) : rowsOf nr c = [⟨_, h⟩] := by simp only [rowsOf, h, dite_true]
theorem rowsOf_of_ge {c : UInt32} (h : ¬ (c - 1).toNat < nr) : rowsOf nr c = [] := by simp only [rowsOf, h, dite_false]

theorem rowsOf_zero (hr : nr < 2 ^ 32 - 1) : rowsOf nr 0 = [] := by
  have : ((0 : UInt32) - 1).toNat = 2 ^ 32 - 1 := rfl
  simp only [rowsOf, this]
  rw [dite_eq_right (by omega)]

theorem oneGo_spec (R : Right) (p : Fin nr → Bool) (nU : USize) (hn : nU.toNat = nr) (hn' : nU.toNat ≤ nr) (hns : nr < USize.size)
    (hr32 : nr < 2 ^ 32 - 1) (s : USize) (hs : s.toNat ≤ nr) (acc : UInt32) (h : oneGo R p nU hn' s acc ≠ DUP) :
    if acc = 0 then (R.rows nr s.toNat).filter p = rowsOf nr (oneGo R p nU hn' s acc)
    else (R.rows nr s.toNat).filter p = [] ∧ oneGo R p nU hn' s acc = acc := by
  induction e : s.toNat using Nat.strongRecOn generalizing s acc with
  | _ m ih =>
    subst e
    rw [oneGo] at h ⊢
    by_cases hc : nU - s < nU
    · have hr : (nU - s).toNat < nr := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hc) hn'
      have hlt := R.step_lt (nU - s) s (pos_of_sub_lt nU s hc)
      rw [rows_step R nU s hn hns hs hc hr]
      simp only [hc, dite_true, List.filter_cons] at h ⊢
      cases hp : p ⟨(nU - s).toNat, hr⟩ with
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
        exact ih _ hlt _ (by omega) acc h rfl
      | true =>
        simp only [hp, ite_true] at h ⊢
        have hu : (nU - s).toUInt32 = UInt32.ofNat (nU - s).toNat := by
          apply UInt32.toNat_inj.mp; simp
        obtain ⟨c0, c1, c2⟩ := code_eq hr32 ⟨(nU - s).toNat, hr⟩
        by_cases ha : acc = 0
        · subst ha
          simp only [beq_self_eq_true, ite_true, hu] at h ⊢
          have := ih _ hlt _ (by omega) _ h rfl
          rw [ite_eq_right c0] at this
          rw [this.1, this.2, c2]
        · have hb : (acc == 0) = false := beq_eq_false_iff_ne.mpr ha
          simp only [hb, Bool.false_eq_true, ite_false] at h
          exact absurd rfl h
    · rw [rows_end R nU s hn hs hc]
      simp only [hc, dite_false, List.filter_nil]
      split
      · rename_i ha; rw [ha, rowsOf_zero hr32]
      · simp

/-- Código da linha esquerda `i`. -/
@[inline] def oneAt (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K) (hash : K → UInt64) (same : K → Fin nr → Bool)
    (hr : nr < USize.size) (i : Fin nl) : UInt32 :=
  let k := key i
  oneGo R (fun r => same k r) (USize.ofNat nr) (Nat.le_of_eq (toNat_ofNat_lt hr)) (R.start (valid i) (hash k)) 0

/-- `p` vale nas linhas `[lo, hi)`. -/
@[specialize] def allGo (p : Fin nl → Bool) (lo hi : Nat) : Bool := foldR (fun ok i => ok && p i) lo hi true

/-- `p` vale em todas as linhas, em `T` tarefas. -/
@[specialize] def allT (p : Fin nl → Bool) (T : Nat) : Bool :=
  parCombine (nBlocks nl) (fun j => allGo p (j.val * blockSize) ((j.val + 1) * blockSize)) (fun x y => x && y) true T

theorem allT_iff (p : Fin nl → Bool) (T : Nat) : allT p T = true ↔ ∀ i, p i = true := by
  unfold allT allGo
  rw [parCombine_eq, foldR_blocks (fun ok i => ok && p i) true blockSize (nBlocks nl) (nBlocks_cover nl) (fun a b => a && b)
    (fun acc lo hi => (foldR_hom (fun a b => a && b) true p Bool.and_assoc Bool.true_and Bool.and_true lo hi acc).symm),
    foldR_full]
  have key : ∀ (l : List (Fin nl)) (a : Bool), l.foldl (fun ok i => ok && p i) a = (a && l.all p) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  rw [key, Bool.true_and, List.all_eq_true]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

/-- Os códigos de todas as linhas, em `T` tarefas; `none` se alguma tem mais de um par. -/
@[specialize] def look? (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K) (hash : K → UInt64) (same : K → Fin nr → Bool)
    (hr : nr < USize.size) (hl : nl * 8 < USize.size) (all : Bool) (T : Nat) : Option (Buf UInt32 nl) :=
  let step := nl / 1024
  if allGo (nl := 1024) (fun i =>
      if h : i.val * step < nl then
        let c := oneAt R valid key hash same hr ⟨i.val * step, h⟩
        c != DUP && !(all && c == 0)
      else true) 0 1024 then
    let b := Buf.ofFnT nl (oneAt R valid key hash same hr) (by show nl * 4 < _; omega) T
    if allT (fun i => b.get i != DUP) T then some b
    else none
  else none

/-- **Os códigos são os pares da definição.** -/
theorem look?_spec {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (hr32 : nr < 2 ^ 32 - 1) (validL : Fin nl → Bool) (key : Fin nl → K)
    (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size) (hr : nr < USize.size) (hl : nl * 8 < USize.size) (all : Bool) (T : Nat) {b : Buf UInt32 nl}
    (h : look? (build validR hashR M hr) validL key hash same hr hl all T = some b) (i : Fin nl) :
    matchesOf validL key validR same i = rowsOf nr (b.get i) := by
  unfold look? at h
  simp only at h
  split at h
  · split at h
    · rename_i hd
      cases h
      have hi := bne_iff_ne.mp ((allT_iff _ _).mp hd i)
      rw [Buf.get_ofFnT] at hi ⊢
      obtain ⟨h1, h2⟩ := start_spec S hr M hM hMs (validL i) (key i)
      have := oneGo_spec _ _ _ (toNat_ofNat_lt hr) (Nat.le_of_eq (toNat_ofNat_lt hr)) hr hr32 _ h1 0 hi
      rw [ite_eq_left rfl] at this
      exact h2.symm.trans this
    · cases h
  · cases h

end Chain
end Tabulean
