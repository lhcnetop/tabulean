import Tabulean.Api.PartQuantile
import Tabulean.Proof.FloatInt

/-! # Média de inteiros por partição

A definição soma os valores em `Float`, um a um, na ordem das linhas. Se nenhuma soma pode chegar a `2^53`, nada é arredondado
(`FloatInt.foldl_ofInt`), e a soma em `Int64`, por blocos de linhas, dá o mesmo resultado. Assim não é preciso separar as linhas por partição.
`Parts.meanInt` confere esse limite pelos valores, e devolve `none` se ele não valer. -/

namespace Tabulean
namespace Parts
variable {n : Nat}

/-- `|y| ≤ B`? -/
@[inline] def within (B : UInt64) (y : Int64) : Bool := y.toUInt64 + B ≤ B + B

theorem within_spec (B : UInt64) (hB : B.toNat < 2 ^ 53) (y : Int64) (h : within B y = true) : y.toInt.natAbs ≤ B.toNat := by
  have h3 : (y.toUInt64.toNat : Int) = y.toInt % 2 ^ 64 := by
    show (y.toBitVec.toNat : Int) = y.toBitVec.toInt % 2 ^ 64
    rw [BitVec.toInt_eq_toNat_cond]; have := y.toBitVec.isLt; split <;> omega
  have h1 := y.le_toInt
  have h2 := y.toInt_lt
  have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  rw [UInt64.toNat_add, UInt64.toNat_add] at h
  omega

theorem foldl_i64 (l : List (Fin n)) (ok : Fin n → Bool) (x : Fin n → Int64) (a : Int) :
    l.foldl (fun acc i => acc + if ok i then (x i).toUInt64 else 0) (Int64.ofInt a).toUInt64 =
      (Int64.ofInt (a + (l.filterMap fun i => if ok i then some (x i).toInt else none).sum)).toUInt64 := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    cases ok i with
    | false => simp only [Bool.false_eq_true, ite_false, UInt64.add_zero]; exact ih a
    | true =>
      have e : (Int64.ofInt a).toUInt64 + (x i).toUInt64 = (Int64.ofInt (a + (x i).toInt)).toUInt64 := by
        rw [Int64.ofInt_add, Int64.ofInt_toInt]; rfl
      simp only [ite_true, e, ih, List.sum_cons, Int.add_assoc]

theorem foldl_cnt (l : List (Fin n)) (ok : Fin n → Bool) (x : Fin n → Int64) (a : Nat) :
    l.foldl (fun (acc : UInt64) i => acc + if ok i then 1 else 0) (UInt64.ofNat a) =
      UInt64.ofNat (a + (l.filterMap fun i => if ok i then some (x i).toInt else none).length) := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    cases ok i with
    | false => simp only [Bool.false_eq_true, ite_false, UInt64.add_zero]; exact ih a
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, show UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) from (UInt64.ofNat_add ..).symm, ih]
      simp only [List.length_cons]; congr 1; omega

theorem natAbs_sum_le (l : List Int) (B : Nat) (h : ∀ x ∈ l, x.natAbs ≤ B) : l.sum.natAbs ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- Média dos `x i` válidos de cada partição, com até `T` tarefas. `none` se uma soma pode passar de `2^53`, ou se há partições demais para
uma tabela por tarefa. -/
@[inline] def meanInt (p : Parts n) (ok : Fin n → Bool) (x : Fin n → Int64) (h : n * 8 < USize.size) (T : Nat) : Option (Column .float64 p.ng) :=
  let B := UInt64.ofNat ((2 ^ 53 - 1) / n)
  let T := min T p.ng
  if T * p.ng ≤ n && allRows (fun i => !ok i || within B (x i)) T then
    let sum := Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) (· + ·) 0
      (fun i => if ok i then (x i).toUInt64 else 0) p.small (by omega) T
    let cnt := Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) (· + ·) 0
      (fun i => if ok i then (1 : UInt64) else 0) p.small (by omega) T
    some (Column.ofFnF64 p.ng (fun g => if (cnt.get g).toNat = 0 then none else
      some (f64OfI64 (sum.get g).toInt64 / (cnt.get g).toNat.toFloat)) p.small T)
  else none

/-- **É a média em sequência dos valores convertidos para `Float`.** -/
theorem get_meanInt (p : Parts n) (ok : Fin n → Bool) (x : Fin n → Int64) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat)
    {m : Column .float64 p.ng} (e : p.meanInt ok x h T = some m) (g : Fin p.ng) :
    m.get g = meanL (((p.rowsOf g.val).filterMap fun i => if ok i then some (x i).toInt else none).map Float.ofInt) := by
  have hr : ∀ c : Nat, ((List.finRange n).filter fun i => (p.gid.get i).toUSize.toNat == c) = p.rowsOf c := by
    intro c; unfold rowsOf Parts.g; simp only [UInt32.toNat_toUSize]
  unfold meanInt at e
  simp only at e
  split at e
  case isFalse => cases e
  rename_i hc
  cases e
  have hb := allRows_spec _ _ (Bool.and_eq_true_iff.mp hc).2
  have hB : (UInt64.ofNat ((2 ^ 53 - 1) / n)).toNat = (2 ^ 53 - 1) / n :=
    UInt64.toNat_ofNat_of_lt' (by have := Nat.div_le_self (2 ^ 53 - 1) n; show _ < 2 ^ 64; omega)
  have hB2 : (2 ^ 53 - 1) / n < 2 ^ 53 := by have := Nat.div_le_self (2 ^ 53 - 1) n; omega
  rw [Column.get_ofFnF64, Cells.get_fold _ _ _ _ _ _ _ _ UInt64.add_assoc UInt64.zero_add UInt64.add_zero,
    Cells.get_fold _ _ _ _ _ _ _ _ UInt64.add_assoc UInt64.zero_add UInt64.add_zero, hr]
  have s1 := foldl_i64 (p.rowsOf g.val) ok x 0
  have s2 := foldl_cnt (p.rowsOf g.val) ok x 0
  rw [show (Int64.ofInt 0).toUInt64 = 0 from rfl, Int.zero_add] at s1
  rw [show UInt64.ofNat 0 = 0 from rfl, Nat.zero_add] at s2
  rw [s1, s2]
  have hx : ∀ y ∈ (p.rowsOf g.val).filterMap (fun i => if ok i then some (x i).toInt else none), y.natAbs ≤ (2 ^ 53 - 1) / n := by
    intro y hy
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hy
    split at hi
    · rename_i ho
      cases hi
      have := hb i
      rw [ho, Bool.not_true, Bool.false_or] at this
      have := within_spec _ (by rw [hB]; exact hB2) _ this
      rwa [hB] at this
    · cases hi
  have hl : ((p.rowsOf g.val).filterMap (fun i => if ok i then some (x i).toInt else none)).length ≤ n := by
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    have := List.length_filter_le (p.g · == g.val) (List.finRange n)
    rwa [List.length_finRange] at this
  generalize (p.rowsOf g.val).filterMap (fun i => if ok i then some (x i).toInt else none) = l at hx hl
  have hlt : l.length * ((2 ^ 53 - 1) / n) < 2 ^ 53 := by
    have h1 := Nat.mul_le_mul_right ((2 ^ 53 - 1) / n) hl
    have h2 := Nat.mul_div_le (2 ^ 53 - 1) n
    omega
  have hs := natAbs_sum_le l _ hx
  have hk : (UInt64.ofNat l.length).toNat = l.length := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  unfold meanL
  rw [FloatInt.foldl_ofInt l _ hx hlt, List.length_map, hk, f64OfI64_eq, Int64.toInt64_toUInt64,
    Int64.toInt_ofInt_of_le (by omega) (by omega)]

end Parts
end Tabulean
