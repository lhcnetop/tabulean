import Tabulean.Api.Verbs
import Tabulean.Api.WindowKern
import Tabulean.Api.Take

/-! # Postos numa passada

`rank` ordena as linhas por (partição, valor), com os nulos no fim e a ordem original como desempate, pelo
radix conferido do `sort` (`Api/SortFast.lean`). Na ordem obtida, cada partição é um trecho contíguo, e
cada empate um bloco dentro dele. O posto sai das posições onde o trecho e o bloco começam e acabam:

* `blockStart` e `blockEnd`: os limites do bloco de uma posição, e a prova de que separam as linhas menores,
  iguais e maiores (`blockStart_spec`, `blockEnd_spec`);
* `links`: em paralelo, um byte por posição com o resultado das comparações entre vizinhas;
* `fwdGo`: a passada que escreve o posto na linha de origem, lendo só esses bytes;
* `countP_interval`: contar as linhas de um trecho é medir o trecho.

A ligação com `rankSpec` está em `Api/Rank.lean`. -/

namespace Tabulean

section Blocks
variable {n : Nat} (C : Fin n → Fin n → Ordering) (a : Fin n → Fin n)

/-- Começo do bloco de empate da posição `q`. -/
def blockStart : (q : Nat) → q < n → Nat
  | 0, _ => 0
  | q + 1, h => if C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .eq then blockStart q (by omega) else q + 1

/-- Fim (exclusivo) do bloco da posição `q`. -/
def blockEnd (q : Nat) (h : q < n) : Nat :=
  if h' : q + 1 < n then if C (a ⟨q, h⟩) (a ⟨q + 1, h'⟩) = .eq then blockEnd (q + 1) h' else q + 1 else q + 1
termination_by n - q

variable {C a}

theorem blockStart_le (q : Nat) (h : q < n) : blockStart C a q h ≤ q := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    unfold blockStart
    split
    · have := ih (by omega); omega
    · exact Nat.le_refl _

/-- Antes do bloco, estritamente menores; dentro dele, iguais. -/
theorem blockStart_spec [Std.TransCmp C] (H : ∀ q (h : q + 1 < n), C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) ≠ .gt)
    (q : Nat) (h : q < n) (k : Nat) (hk : k ≤ q) :
    C (a ⟨k, by omega⟩) (a ⟨q, h⟩) = if k < blockStart C a q h then .lt else .eq := by
  induction q with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [blockStart, Std.ReflCmp.compare_self]
  | succ q ih =>
    unfold blockStart
    by_cases e : k = q + 1
    · subst e
      have := blockStart_le (C := C) (a := a) q (by omega)
      rw [Std.ReflCmp.compare_self (cmp := C)]
      split <;> rw [ite_eq_right (by omega)]
    · have hi := ih (by omega) (by omega)
      split
      · rename_i he
        rw [← hi]
        cases hc : C (a ⟨k, by omega⟩) (a ⟨q, by omega⟩) with
        | lt => exact Std.TransCmp.lt_of_lt_of_eq hc he
        | eq => exact Std.TransCmp.eq_trans hc he
        | gt => rw [hi] at hc; split at hc <;> cases hc
      · rename_i he
        rw [ite_eq_left (by omega)]
        have hl : C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .lt := by
          have := H q h
          cases hc : C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) <;> simp_all
        cases hc : C (a ⟨k, by omega⟩) (a ⟨q, by omega⟩) with
        | lt => exact Std.TransCmp.lt_trans hc hl
        | eq => exact Std.TransCmp.lt_of_eq_of_lt hc hl
        | gt => rw [hi] at hc; split at hc <;> cases hc

theorem blockEnd_bounds (q : Nat) (h : q < n) : q < blockEnd C a q h ∧ blockEnd C a q h ≤ n := by
  induction q, h using blockEnd.induct (C := C) (a := a) with
  | case1 q h h' he ih => rw [blockEnd, dite_eq_left h', ite_eq_left he]; omega
  | case2 q h h' he => rw [blockEnd, dite_eq_left h', ite_eq_right he]; omega
  | case3 q h h' => rw [blockEnd, dite_eq_right h']; omega

/-- Dentro do bloco, iguais; depois dele, estritamente maiores. -/
theorem blockEnd_spec [Std.TransCmp C] (H : ∀ q (h : q + 1 < n), C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) ≠ .gt)
    (q : Nat) (h : q < n) (k : Nat) (hk : k < n) (hqk : q ≤ k) :
    C (a ⟨q, h⟩) (a ⟨k, hk⟩) = if k < blockEnd C a q h then .eq else .lt := by
  have hs := blockStart_spec H k hk q hqk
  induction q, h using blockEnd.induct (C := C) (a := a) with
  | case1 q h h' he ih =>
    have hb := blockEnd_bounds (C := C) (a := a) (q + 1) h'
    rw [blockEnd, dite_eq_left h', ite_eq_left he]
    by_cases e : q = k
    · subst e; rw [Std.ReflCmp.compare_self (cmp := C), ite_eq_left (by omega)]
    · have := ih (by omega) (blockStart_spec H k hk (q + 1) (by omega))
      rw [← this]
      cases hc : C (a ⟨q + 1, h'⟩) (a ⟨k, hk⟩) with
      | lt => exact Std.TransCmp.lt_of_eq_of_lt he hc
      | eq => exact Std.TransCmp.eq_trans he hc
      | gt => rw [this] at hc; split at hc <;> cases hc
  | case2 q h h' he =>
    rw [blockEnd, dite_eq_left h', ite_eq_right he]
    by_cases e : q = k
    · subst e; rw [Std.ReflCmp.compare_self (cmp := C), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]
      have hl : C (a ⟨q, h⟩) (a ⟨q + 1, h'⟩) = .lt := by
        have := H q h'
        cases hc : C (a ⟨q, h⟩) (a ⟨q + 1, h'⟩) <;> simp_all
      have h2 := blockStart_spec H k hk (q + 1) (by omega)
      cases hc : C (a ⟨q + 1, h'⟩) (a ⟨k, hk⟩) with
      | lt => exact Std.TransCmp.lt_trans hl hc
      | eq => exact Std.TransCmp.lt_of_lt_of_eq hl hc
      | gt => rw [h2] at hc; split at hc <;> cases hc
  | case3 q h h' =>
    obtain rfl : q = k := by omega
    rw [blockEnd, dite_eq_right h', Std.ReflCmp.compare_self (cmp := C), ite_eq_left (by omega)]

variable (C) in
/-- Quantos blocos o trecho (bloco de `G`) tem até o da posição `q`, contando com ele. -/
def blockIdx (G : Fin n → Fin n → Ordering) (a : Fin n → Fin n) : (q : Nat) → q < n → Nat
  | 0, _ => 1
  | q + 1, h => if C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .eq then blockIdx G a q (by omega)
      else if G (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .eq then blockIdx G a q (by omega) + 1 else 1

/-! ## A passada -/

/-- `k q` diz como a posição `q + 1` se liga à `q`: 0 no mesmo empate, 1 só no mesmo trecho, 2 em outro. -/
structure Links (C G : Fin n → Fin n → Ordering) (a : Fin n → Fin n) (k : Nat → UInt8) : Prop where
  tie : ∀ q (h : q + 1 < n), k q = 0 ↔ C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .eq
  same : ∀ q (h : q + 1 < n), k q ≠ 0 → (k q = 1 ↔ G (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) = .eq)

/-- `blockEnd` pelas ligações. -/
@[specialize] def endGo (n : Nat) (k : Nat → UInt8) (q : Nat) : Nat :=
  if q + 1 < n then if k q = 0 then endGo n k (q + 1) else q + 1 else q + 1
termination_by n - q

theorem endGo_eq {G : Fin n → Fin n → Ordering} {k : Nat → UInt8} (K : Links C G a k) (q : Nat) (h : q < n) :
    endGo n k q = blockEnd C a q h := by
  induction q, h using blockEnd.induct (C := C) (a := a) with
  | case1 q h h' he ih => rw [endGo, ite_eq_left h', ite_eq_left ((K.tie q h').mpr he), ih, blockEnd.eq_def C a q, dite_eq_left h', ite_eq_left he]
  | case2 q h h' he => rw [endGo, ite_eq_left h', ite_eq_right (fun x => he ((K.tie q h').mp x)), blockEnd, dite_eq_left h', ite_eq_right he]
  | case3 q h h' => rw [endGo, ite_eq_right h', blockEnd, dite_eq_right h']

/-- Escreve `w s b e d q` na linha da posição `q`: `s` é o começo do trecho (bloco de `G`), `b` e `e` os
limites do empate (bloco de `C`, mais fino) e `d` o número de empates do trecho até ali. -/
@[specialize] def fwdGo (k : Nat → UInt8) (a : Fin n → Fin n) (w : Nat → Nat → Nat → Nat → Nat → UInt64)
    (q : Nat) (h : q < n) (s b e d : Nat) (out : ByteArray) : ByteArray :=
  let out := Word.write out (a ⟨q, h⟩).val (w s b e d q)
  if h' : q + 1 < n then
    let c := k q
    if c = 0 then fwdGo k a w (q + 1) h' s b e d out
    else
      let e := endGo n k (q + 1)
      if c = 1 then fwdGo k a w (q + 1) h' s (q + 1) e (d + 1) out
      else fwdGo k a w (q + 1) h' (q + 1) (q + 1) e 1 out
  else out
termination_by n - q

theorem fwdGo_spec {C G : Fin n → Fin n → Ordering} {a : Fin n → Fin n} {k : Nat → UInt8} (K : Links C G a k)
    (hCG : ∀ i j, C i j = .eq → G i j = .eq) (ha : ∀ i j, a i = a j → i = j) (w : Nat → Nat → Nat → Nat → Nat → UInt64)
    (q : Nat) (h : q < n) (s b e d : Nat) (out : ByteArray)
    (hz : out.size = n * 8) (hu : out.size < USize.size) (hs : s = blockStart G a q h) (hb : b = blockStart C a q h)
    (he : e = blockEnd C a q h) (hd : d = blockIdx C G a q h)
    (H : ∀ j (hj : j < n), j < q → (Word.read out (a ⟨j, hj⟩).val : UInt64) =
      w (blockStart G a j hj) (blockStart C a j hj) (blockEnd C a j hj) (blockIdx C G a j hj) j) :
    (fwdGo k a w q h s b e d out).size = n * 8 ∧
    ∀ j (hj : j < n), (Word.read (fwdGo k a w q h s b e d out) (a ⟨j, hj⟩).val : UInt64) =
      w (blockStart G a j hj) (blockStart C a j hj) (blockEnd C a j hj) (blockIdx C G a j hj) j := by
  induction hm : n - q generalizing q s b e d out with
  | zero => omega
  | succ m ih =>
    have step : ∀ j (hj : j < n), j < q + 1 →
        (Word.read (Word.write out (a ⟨q, h⟩).val (w s b e d q)) (a ⟨j, hj⟩).val : UInt64) =
          w (blockStart G a j hj) (blockStart C a j hj) (blockEnd C a j hj) (blockIdx C G a j hj) j := by
      intro j hj hjq
      by_cases e' : j = q
      · subst e'
        rw [Word.read_write_self _ _ _ (by rw [hz]; exact Nat.mul_le_mul_right _ (a ⟨j, hj⟩).isLt) hu, hs, hb, he, hd]
      · rw [Word.read_write_ne _ _ _ _ (fun e'' => e' (by have := ha _ _ (Fin.ext e''); simpa using this.symm)), H j hj (by omega)]
    have hz' : (Word.write out (a ⟨q, h⟩).val (w s b e d q)).size = n * 8 := by rw [Word.size_write]; exact hz
    have hu' : (Word.write out (a ⟨q, h⟩).val (w s b e d q)).size < USize.size := by rw [Word.size_write]; exact hu
    rw [fwdGo]
    by_cases h' : q + 1 < n
    · simp only [h', dite_true]
      by_cases hc : k q = 0
      · have hc' := (K.tie q h').mp hc
        rw [ite_eq_left hc]
        exact ih (q + 1) h' s b e d _ hz' hu' (by rw [hs, blockStart, ite_eq_left (hCG _ _ hc')]) (by rw [hb, blockStart, ite_eq_left hc'])
          (by rw [he, blockEnd, dite_eq_left h', ite_eq_left hc']) (by rw [hd, blockIdx, ite_eq_left hc']) step (by omega)
      · have hc' := fun x => hc ((K.tie q h').mpr x)
        rw [ite_eq_right hc]
        by_cases hg : k q = 1
        · have hg' := (K.same q h' hc).mp hg
          rw [ite_eq_left hg]
          exact ih (q + 1) h' s _ _ _ _ hz' hu' (by rw [hs, blockStart, ite_eq_left hg']) (by rw [blockStart, ite_eq_right hc'])
            (endGo_eq K _ h') (by rw [hd, blockIdx, ite_eq_right hc', ite_eq_left hg']) step (by omega)
        · have hg' := fun x => hg ((K.same q h' hc).mpr x)
          rw [ite_eq_right hg]
          exact ih (q + 1) h' _ _ _ _ _ hz' hu' (by rw [blockStart, ite_eq_right hg']) (by rw [blockStart, ite_eq_right hc'])
            (endGo_eq K _ h') (by rw [blockIdx, ite_eq_right hc', ite_eq_right hg']) step (by omega)
    · simp only [h', dite_false]
      exact ⟨hz', fun j hj => step j hj (by omega)⟩

end Blocks

/-! ## Um byte por posição, em paralelo -/

namespace Bytes
variable {n : Nat}

theorem foldR_push (f : Fin n → UInt8) (lo hi : Nat) (acc : ByteArray) :
    foldR (fun a j => a.push (f j)) lo hi acc = acc ++ foldR (fun a j => a.push (f j)) lo hi .empty := by
  have e : ∀ a : ByteArray, ∀ x, a.push x = a ++ ByteArray.empty.push x := fun a x => by ext1; simp
  have e' : (fun (a : ByteArray) (j : Fin n) => a.push (f j)) = fun a j => a ++ ByteArray.empty.push (f j) := by
    funext a j; exact e _ _
  rw [e']; exact Slices.foldR_append _ _ _ _

/-- O byte `q`, ou 2 depois do fim. -/
@[inline] def get (b : ByteArray) (q : Nat) : UInt8 := if h : q < b.size then b[q] else 2

theorem get_foldR (f : Fin n → UInt8) (m : Nat) (hm : m ≤ n) :
    (foldR (fun a j => a.push (f j)) 0 m ByteArray.empty).size = m ∧
    ∀ q (h : q < m), get (foldR (fun a j => a.push (f j)) 0 m ByteArray.empty) q = f ⟨q, by omega⟩ := by
  induction m with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]; exact ⟨rfl, fun q h => by omega⟩
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [foldR_split _ 0 m (m + 1) _ (by omega) (by omega), foldR_step _ m (m + 1) _ (by omega) (by omega),
      foldR_stop_of_ge _ _ _ _ (Nat.le_refl _)]
    refine ⟨by rw [ByteArray.size_push, i1], fun q h => ?_⟩
    unfold get
    rw [dite_eq_left (by rw [ByteArray.size_push, i1]; exact h)]
    by_cases e : q < m
    · have := i2 q e
      unfold get at this
      rw [dite_eq_left (by rw [i1]; exact e)] at this
      rw [← this]; exact Array.getElem_push_lt _
    · obtain rfl : q = m := by omega
      have : ∀ (b : ByteArray) (x : UInt8) (h : b.size < (b.push x).size), (b.push x)[b.size] = x := fun b x h => by
        exact Array.getElem_push_eq (xs := b.data)
      have := this (foldR (fun a j => a.push (f j)) 0 q .empty) (f ⟨q, by omega⟩) (by rw [ByteArray.size_push]; omega)
      simp only [i1] at this
      exact this

end Bytes

/-- Quantas posições há em `[s, e)`. -/
theorem countP_interval (n s e : Nat) (he : e ≤ n) :
    (List.finRange n).countP (fun k => decide (s ≤ k.val ∧ k.val < e)) = e - s := by
  have h1 : (List.finRange n).countP (fun k => decide (s ≤ k.val ∧ k.val < e)) =
      (List.range n).countP (fun k => decide (s ≤ k ∧ k < e)) := by
    have : List.range n = (List.finRange n).map Fin.val := by apply List.ext_getElem <;> simp
    rw [this, List.countP_map]; rfl
  rw [h1]
  have : ∀ n, (List.range n).countP (fun k => decide (s ≤ k ∧ k < e)) = min n e - s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, ih]
      by_cases h : s ≤ n ∧ n < e <;> simp [h] <;> omega
  rw [this, Nat.min_eq_right he]

/-! ## A ordem das linhas -/

section Order
variable {n : Nat} {t : DType}

/-- O que `checkPerm` confere: cada linha vem estritamente antes da seguinte. -/
theorem checkPerm_before (ks : List (SortCol n)) (perm : ByteArray) (T : Nat) (h : checkPerm ks perm T = true) (j : Nat) (hj : j + 1 < n) :
    before (lexCmp (ks.map (·.cmp))) (permAt perm ⟨j, by omega⟩) (permAt perm ⟨j + 1, hj⟩) = true := by
  rw [checkPerm, dite_eq_left (by omega)] at h
  obtain ⟨lo, hi, h, h1, h2⟩ := allT_spec _ _ _ h j (by omega)
  split at h
  · have := checkRange_spec _ _ _ _ _ _ _ h ⟨j - lo, by omega⟩ rfl
    simp only [Nat.add_sub_cancel' h1] at this
    exact this
  · cases h

namespace RankKern

/-- Comparação dos números de partição. -/
@[inline] def gcmp (p : Parts n) (i j : Fin n) : Ordering := SortCol.cmpAt .int32 p.gid (fun _ => true) false false i j

/-- Partição primeiro, depois a comparação `v` dos valores. -/
@[inline] def vcmp (p : Parts n) (v : Fin n → Fin n → Ordering) (i j : Fin n) : Ordering :=
  match gcmp p i j with | .eq => v i j | o => o

/-- A chave dos valores, com os nulos no fim. -/
def vkey (c : Column t n) (d : Bool) : SortCol n := ⟨c, d, true⟩
def gkey (p : Parts n) : SortCol n := ⟨WinKern.gidCol p, false, false⟩

theorem gkey_cmp (p : Parts n) : (gkey p).cmp = gcmp p := rfl

theorem gcmp_eq (p : Parts n) (i j : Fin n) : gcmp p i j = .eq ↔ p.g i = p.g j := by
  have h : gcmp p i j = if (p.gid.get i).toInt32 < (p.gid.get j).toInt32 then .lt
      else if (p.gid.get j).toInt32 < (p.gid.get i).toInt32 then .gt else .eq := by
    unfold gcmp SortCol.cmpAt; simp only [ite_true, Bool.false_eq_true, ite_false, DType.ordLt, decide_eq_true_eq]; rfl
  rw [h]
  have e : p.g i = p.g j ↔ (p.gid.get i).toInt32 = (p.gid.get j).toInt32 :=
    ⟨fun e => by rw [UInt32.toNat_inj.mp e], fun e => by
      have := congrArg (fun x : Int32 => x.toUInt32.toNat) e; simpa [Parts.g] using this⟩
  rw [e, ← Int32.toInt_inj]
  simp only [Int32.lt_iff_toInt_lt]
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

theorem lex_pair (p : Parts n) (c : Column t n) (d : Bool) :
    lexCmp ([gkey p, vkey c d].map (·.cmp)) = vcmp p (vkey c d).cmp := by
  funext i j
  show (match (gkey p).cmp i j with | .eq => (match (vkey c d).cmp i j with | .eq => Ordering.eq | o => o) | o => o) = _
  rw [gkey_cmp]; unfold vcmp
  cases gcmp p i j <;> simp only
  cases (vkey c d).cmp i j <;> rfl

theorem lex_single (p : Parts n) (c : Column t n) (d : Bool) (h1 : p.ng = 1) :
    lexCmp ([vkey c d].map (·.cmp)) = vcmp p (vkey c d).cmp := by
  funext i j
  show (match (vkey c d).cmp i j with | .eq => Ordering.eq | o => o) = _
  have : gcmp p i j = .eq := (gcmp_eq p i j).mpr (by have := p.lt i; have := p.lt j; unfold Parts.g; omega)
  unfold vcmp; rw [this]
  cases (vkey c d).cmp i j <;> rfl

theorem vcmp_trans [O : OrdT t] (p : Parts n) (c : Column t n) (d : Bool) (h : n * 8 < USize.size) :
    Std.TransCmp (vcmp p (vkey c d).cmp) ∧ Std.TransCmp (gcmp p) := by
  let df : DataFrame [("g", .int32), ("v", t)] := ⟨n, .cons "g" (WinKern.gidCol p) (.cons "v" c .nil), h⟩
  let kg : DataFrame.SortKey [("g", .int32), ("v", t)] := { e := .col .here }
  let kv : DataFrame.SortKey [("g", .int32), ("v", t)] := { e := .col (.there .here), descending := d, nullsLast := true }
  have key : ∀ ks : List (DataFrame.SortKey [("g", .int32), ("v", t)]), Std.TransCmp (lexCmp (ks.map fun k => (k.col df).cmp)) := fun ks => by
    have e : lexCmp (ks.map fun k => (k.col df).cmp) = fun i j => DataFrame.SortKey.cmpRows ks (df.row i) (df.row j) := by
      funext i j; exact DataFrame.SortKey.lexCmp_cols ks df i j
    rw [e]
    exact { eq_swap := Std.OrientedCmp.eq_swap (cmp := DataFrame.SortKey.cmpRows ks)
            isLE_trans := Std.TransCmp.isLE_trans (cmp := DataFrame.SortKey.cmpRows ks) }
  constructor
  · rw [← lex_pair]; exact key [kg, kv]
  · have e : lexCmp ([kg].map fun k => (k.col df).cmp) = gcmp p := by
      funext i j
      show (match gcmp p i j with | .eq => Ordering.eq | o => o) = _
      cases gcmp p i j <;> rfl
    rw [← e]; exact key [kg]

/-- As linhas ordenadas por partição e valor, com a ordem conferida. `none` se a conferência recusar. -/
def perm (c : Column t n) (d : Bool) (p : Parts n) (T : Nat) :
    Option { perm : ByteArray // ∀ j (hj : j + 1 < n), before (vcmp p (vkey c d).cmp) (permAt perm ⟨j, by omega⟩) (permAt perm ⟨j + 1, hj⟩) = true } :=
  if h1 : p.ng = 1 then
    match sortPerm [vkey c d] T with
    | none => none
    | some a => if h : checkPerm [vkey c d] a T = true then some ⟨a, fun j hj => by rw [← lex_single p c d h1]; exact checkPerm_before _ _ _ h j hj⟩ else none
  else
    match sortPerm [gkey p, vkey c d] T with
    | none => none
    | some a => if h : checkPerm [gkey p, vkey c d] a T = true then some ⟨a, fun j hj => by rw [← lex_pair p c d]; exact checkPerm_before _ _ _ h j hj⟩ else none

/-- A ligação entre duas linhas seguidas. -/
@[inline] def link (p : Parts n) (v : Fin n → Fin n → Ordering) (i j : Fin n) : UInt8 :=
  match gcmp p i j with
  | .eq => (match v i j with | .eq => 0 | _ => 1)
  | _ => 2

/-- As ligações das linhas em ordem, um bloco por vez em `T` tarefas. -/
def links (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (T : Nat) : ByteArray :=
  parCombine (nBlocks n) (fun b => (vkey c d).withCmp fun v =>
    foldR (fun acc q => acc.push (if h : q.val + 1 < n then link p v (permAt perm q) (permAt perm ⟨q.val + 1, h⟩) else 2))
      (b.val * blockSize) ((b.val + 1) * blockSize) .empty) (· ++ ·) .empty T

theorem links_ok (c : Column t n) (d : Bool) (p : Parts n) (perm : ByteArray) (T : Nat) :
    Links (vcmp p (vkey c d).cmp) (gcmp p) (permAt perm) (Bytes.get (links c d p perm T)) := by
  have key : ∀ q (h : q + 1 < n), Bytes.get (links c d p perm T) q = link p (vkey c d).cmp (permAt perm ⟨q, by omega⟩) (permAt perm ⟨q + 1, h⟩) := by
    intro q h
    unfold links
    simp only [SortCol.withCmp_eq]
    rw [parCombine_eq, foldR_blocks _ ByteArray.empty blockSize (nBlocks n) (nBlocks_cover n) (· ++ ·) (fun acc lo hi => (Bytes.foldR_push _ lo hi acc).symm),
      (Bytes.get_foldR _ n (Nat.le_refl _)).2 q (by omega)]
    simp only [h, dite_true]
  constructor
  · intro q h
    rw [key q h]; unfold link vcmp
    cases gcmp p _ _ <;> simp only <;> try decide
    cases (vkey c d).cmp _ _ <;> decide
  · intro q h
    rw [key q h]; unfold link
    cases gcmp p _ _ <;> simp only <;> try decide
    cases (vkey c d).cmp _ _ <;> decide

/-- Linhas em ordem estrita: `a` é uma permutação, e a ordem das posições é a das linhas. -/
structure Sorted (C G : Fin n → Fin n → Ordering) (a : Fin n → Fin n) : Prop where
  lt : ∀ i j : Fin n, i.val < j.val → before C (a i) (a j) = true
  inj : ∀ i j, a i = a j → i = j
  perm : (List.ofFn a).Perm (List.finRange n)
  nextC : ∀ q (h : q + 1 < n), C (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) ≠ .gt
  nextG : ∀ q (h : q + 1 < n), G (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) ≠ .gt

theorem sorted (p : Parts n) (v : Fin n → Fin n → Ordering) [Std.TransCmp (vcmp p v)] {a : Fin n → Fin n}
    (H : ∀ j (hj : j + 1 < n), before (vcmp p v) (a ⟨j, by omega⟩) (a ⟨j + 1, hj⟩) = true) : Sorted (vcmp p v) (gcmp p) a := by
  have hlt : ∀ x y (hx : x < n) (hy : y < n), x < y → before (vcmp p v) (a ⟨x, hx⟩) (a ⟨y, hy⟩) = true := by
    intro x y hx hy hxy
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases e : x = y
      · subst e; exact H x hy
      · exact before_trans _ (ih (by omega) (by omega)) (H y hy)
  have hirr : ∀ i, before (vcmp p v) i i = false := by
    intro i; unfold before; rw [Std.ReflCmp.compare_self (cmp := vcmp p v)]; simp
  have inj : ∀ i j, a i = a j → i = j := by
    intro i j e
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · have := hlt _ _ i.isLt j.isLt h; rw [e, hirr] at this; cases this
    · exact Fin.ext h
    · have := hlt _ _ j.isLt i.isLt h; rw [e, hirr] at this; cases this
  have nextC : ∀ q (h : q + 1 < n), vcmp p v (a ⟨q, by omega⟩) (a ⟨q + 1, h⟩) ≠ .gt := fun q h e => by
    have := H q h; unfold before at this; rw [e] at this; cases this
  refine ⟨fun i j h => hlt _ _ _ _ h, inj, ?_, nextC, fun q h e => nextC q h (by unfold vcmp; rw [e])⟩
  have hnd : (List.ofFn a).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro x y hx hy hxy e
    simp only [List.getElem_ofFn] at e
    have := congrArg Fin.val (inj _ _ e); simp at this; omega
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
  intro x
  refine ⟨fun _ => List.mem_finRange x, fun _ => Classical.byContradiction fun hn => ?_⟩
  have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, hnd⟩) (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simp at this; omega

/-- Contar linhas de um trecho é medir o trecho. -/
theorem count_interval {C G : Fin n → Fin n → Ordering} {a : Fin n → Fin n} (S : Sorted C G a) (P : Fin n → Bool) (s e : Nat) (he : e ≤ n)
    (H : ∀ k, P (a k) = true ↔ s ≤ k.val ∧ k.val < e) : (List.finRange n).countP P = e - s := by
  rw [← S.perm.countP_eq, ← countP_interval n s e he, show List.ofFn a = (List.finRange n).map a by simp [List.finRange, List.map_ofFn, Function.comp_def], List.countP_map]
  apply List.countP_congr
  intro k _
  simp only [Function.comp_apply, H, decide_eq_true_eq]

end RankKern
end Order

end Tabulean
