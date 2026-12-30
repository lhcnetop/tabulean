import Tabulean.Compute.WholeAgg
import Tabulean.Compute.BufIx
import Tabulean.Proof.Float64Key

/-! # Soma, máximo e mínimo de `float64` do frame todo

As mesmas contas de `GAgg.whole`, com laços que recebem o contador `USize`:

* `sumIx`: a soma, na mesma ordem, idêntica bit a bit (`sumIx_eq`);
* `bestIx`: o maior ou o menor. O laço carrega o melhor valor, nos bits, e a chave dele (`Float64Key.okey`), então cada linha custa
  uma chave e uma comparação de inteiros, sem chamada de função (`bestIx_eq`). -/

namespace Tabulean

/-- `foldRU`, com a função recebendo o contador. -/
@[specialize] def foldIx {β : Type} {n : Nat} (f : β → (k : USize) → k.toNat < n → β) (lo hi : USize) (hhi : hi.toNat ≤ n) (acc : β) : β :=
  if h : lo < hi then
    foldIx f (lo + 1) hi hhi (f acc lo (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi))
  else acc
termination_by hi.toNat - lo.toNat
decreasing_by rw [usize_toNat_succ lo hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem foldIx_eq {β : Type} {n : Nat} (f : β → (k : USize) → k.toNat < n → β) (g : β → Fin n → β) (e : ∀ a k h, f a k h = g a ⟨k.toNat, h⟩)
    (lo hi : USize) (hhi : hi.toNat ≤ n) (acc : β) : foldIx f lo hi hhi acc = foldR g lo.toNat hi.toNat acc := by
  induction q : hi.toNat - lo.toNat generalizing lo acc with
  | zero =>
    have h : ¬ lo < hi := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [foldIx, dite_eq_right h, foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ q ih =>
    have h : lo < hi := by rw [USize.lt_iff_toNat_lt]; omega
    rw [foldIx, dite_eq_left h, ih _ _ (by rw [usize_toNat_succ lo hi h]; omega), foldR_step g lo.toNat _ _ (by omega) (by omega), usize_toNat_succ lo hi h, e]

namespace GAgg
variable {n : Nat}

/-- Do melhor valor `b`, de chave `kb`, e das linhas `lo … hi`, o melhor; no empate fica o primeiro. -/
@[specialize] def bestIx (key : UInt64 → UInt64) (gt : UInt64 → UInt64 → Bool) (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64)
    (lo hi : USize) (hhi : hi.toNat ≤ n) (b kb : UInt64) : UInt64 :=
  if h : lo < hi then
    have hl := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let x := vx lo hl
    let kx := key x
    if vv ⟨lo.toNat, hl⟩ && gt kx kb then bestIx key gt vv vx (lo + 1) hi hhi x kx else bestIx key gt vv vx (lo + 1) hi hhi b kb
  else b
termination_by hi.toNat - lo.toNat
decreasing_by all_goals rw [usize_toNat_succ lo hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem bestIx_eq (key : UInt64 → UInt64) (gt : UInt64 → UInt64 → Bool) (mx : Bool) (hg : ∀ a b, gt (key b) (key a) = betterF mx a b)
    (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64) (e : ∀ k h, vx k h = g ⟨k.toNat, h⟩)
    (lo hi : USize) (hhi : hi.toNat ≤ n) (b : UInt64) :
    ~~~(bestIx key gt vv vx lo hi hhi b (key b)) = foldR (fun s i => if vv i then ~~~(pickF mx (~~~s) (g i)) else s) lo.toNat hi.toNat (~~~b) := by
  induction q : hi.toNat - lo.toNat generalizing lo b with
  | zero =>
    have h : ¬ lo < hi := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [bestIx, dite_eq_right h, foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ q ih =>
    have h : lo < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have h1 := usize_toNat_succ lo hi h
    rw [bestIx, dite_eq_left h, foldR_step _ lo.toNat _ _ (by omega) (by omega)]
    simp only [e, hg, UInt64.not_not]
    unfold pickF at ih ⊢
    cases hv : vv ⟨lo.toNat, by omega⟩ <;> cases hb : betterF mx b (g ⟨lo.toNat, by omega⟩) <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false] <;>
      rw [ih _ _ (by omega), h1]

/-- As linhas do bloco `b`, em `USize`. -/
theorem block_toNat {n : Nat} (hn : n < USize.size) (b : Fin (nBlocks n)) :
    (USize.ofNat (b.val * blockSize)).toNat = b.val * blockSize ∧
      (USize.ofNat (min ((b.val + 1) * blockSize) n)).toNat = min ((b.val + 1) * blockSize) n := by
  have hb := b.isLt
  have : b.val * blockSize < n := by unfold nBlocks at hb; unfold blockSize at *; omega
  exact ⟨toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)⟩

/-- A soma de `float64`: a de `whole .sumF`. -/
@[inline] def sumIx (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64) (hn : n < USize.size) (T : Nat) : UInt64 :=
  parCombine (nBlocks n) (fun b =>
      (foldIx (fun (a : Float) k h => if vv ⟨k.toNat, h⟩ then a + FloatDecode.decode (vx k h) else a)
        (USize.ofNat (b.val * blockSize)) (USize.ofNat (min ((b.val + 1) * blockSize) n)) (by rw [(block_toNat hn b).2]; omega) (Float.ofBits 0)).toBits)
    (fun s s' => Op.sumF.mrgS s 0 s' 0) 0 T

theorem sumIx_eq (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64) (e : ∀ k h, vx k h = g ⟨k.toNat, h⟩)
    (hn : n < USize.size) (T : Nat) : sumIx vv vx hn T = whole .sumF vv g T := by
  unfold sumIx whole rowsS
  congr 1; funext b
  rw [foldIx_eq _ (fun (a : Float) i => if vv i then a + FloatDecode.decode (g i) else a) (fun a k h => by rw [e]), (block_toNat hn b).1, (block_toNat hn b).2]

/-- O maior (`mx`) ou o menor `float64`: o de `whole .maxF` ou `whole .minF`. O começo é o `NaN` de bits todos ligados, que perde de todos. -/
@[inline] def extIx (mx : Bool) (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64) (hn : n < USize.size) (T : Nat) : UInt64 :=
  if mx then
    parCombine (nBlocks n) (fun b => ~~~(bestIx (Float64Key.okey 0) (fun x b => decide (b < x)) vv vx
      (USize.ofNat (b.val * blockSize)) (USize.ofNat (min ((b.val + 1) * blockSize) n)) (by rw [(block_toNat hn b).2]; omega)
      0xFFFFFFFFFFFFFFFF (Float64Key.okey 0 0xFFFFFFFFFFFFFFFF))) (fun s s' => Op.maxF.mrgS s 0 s' 0) 0 T
  else
    parCombine (nBlocks n) (fun b => ~~~(bestIx (Float64Key.okey 0xFFFFFFFFFFFFFFFF) (fun x b => decide (x < b)) vv vx
      (USize.ofNat (b.val * blockSize)) (USize.ofNat (min ((b.val + 1) * blockSize) n)) (by rw [(block_toNat hn b).2]; omega)
      0xFFFFFFFFFFFFFFFF (Float64Key.okey 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF))) (fun s s' => Op.minF.mrgS s 0 s' 0) 0 T

theorem extIx_eq (mx : Bool) (vv : Fin n → Bool) (vx : (k : USize) → k.toNat < n → UInt64) (g : Fin n → UInt64) (e : ∀ k h, vx k h = g ⟨k.toNat, h⟩)
    (hn : n < USize.size) (T : Nat) : extIx mx vv vx hn T = whole (if mx then .maxF else .minF) vv g T := by
  cases mx
  · show parCombine _ _ _ _ _ = parCombine _ _ _ _ _
    congr 1; funext b
    rw [bestIx_eq _ _ false (fun _ _ => rfl) vv vx g e, (block_toNat hn b).1, (block_toNat hn b).2]; rfl
  · show parCombine _ _ _ _ _ = parCombine _ _ _ _ _
    congr 1; funext b
    rw [bestIx_eq _ _ true (fun _ _ => rfl) vv vx g e, (block_toNat hn b).1, (block_toNat hn b).2]; rfl

end GAgg
end Tabulean
