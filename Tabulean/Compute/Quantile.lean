import Tabulean.Compute.Raw
import Tabulean.Proof.FloatKey

/-! # Quantis: definição, escolha do `k`-ésimo valor e a conferência que a prova

`quantL q m ys` é a definição: ordena `ys` e lê um ou dois valores, com as contas do polars 2.2.0
(`quantile_idx`, `linear_interpol`, `midpoint_interpol`).

Os kernels não ordenam. `selecionar` acha o `k`-ésimo valor por partição, sem prova. Depois uma
passada conta quantos valores são menores que o candidato e quantos são iguais, e essas duas contagens
bastam: `sorted_of_counts`. Se a conferência falhasse, valeria o caminho da definição. -/

namespace Tabulean

/-- Como escolher o valor quando o quantil cai entre duas posições (os nomes do polars). -/
inductive QuantileMethod where
  | nearest | lower | higher | midpoint | linear | equiprobable
  deriving Repr, DecidableEq, Inhabited

namespace Quant
open Raw FloatKey

/-! ## Definição -/

/-- Inverte os bits dos negativos: a ordem de `UInt64` vira a dos números. -/
@[inline] def flip (b : UInt64) : UInt64 := if b >>> 63 == 1 then ~~~b else b ||| 0x8000000000000000

/-- Chave de ordem: a dos números, com `NaN` maior que todos e `-0.0` antes de `0.0`. -/
def key (x : Float) : UInt64 := flip x.toBits

/-- A chave a partir dos bits guardados na coluna, sem passar por `Float`. -/
@[inline] def keyB (b : UInt64) : UInt64 :=
  flip (if b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000 then 0x7FF8000000000000 else b)

theorem keyB_eq (b : UInt64) : keyB b = key (Float.ofBits b) := by
  classical
  unfold keyB key
  rw [bits_ofBits64]
  simp only [nanTest64]

theorem key_inj {x y : Float} (h : key x = key y) : x = y := by
  rw [← Float.ofBits_toBits x, ← Float.ofBits_toBits y, flip_inj64 _ _ h]

/-- Os valores em ordem crescente. -/
def sorted (ys : List Float) : List Float := ys.mergeSort fun a b => decide (key a ≤ key b)

/-- Posições lidas, entre `c` valores ordenados (`c > 0`). -/
def idx (q : Float) (m : QuantileMethod) (c : Nat) : Nat × Nat :=
  let p := (c.toFloat - 1) * q
  let at' (x : Float) : Nat := min x.toUInt64.toNat (c - 1)
  match m with
  | .nearest => let i := at' p.round; (i, i)
  | .lower => let i := at' p; (i, i)
  | .higher => let i := at' p.ceil; (i, i)
  | .equiprobable => let i := at' ((c.toFloat * q).ceil - 1); (i, i)
  | .midpoint | .linear => (at' p, at' p.ceil)

/-- O resultado, dados os valores nas duas posições. -/
def interp (q : Float) (m : QuantileMethod) (c : Nat) (lo hi : Float) : Float :=
  match m with
  | .midpoint => if lo == hi then lo else (lo + hi) / 2
  | .linear => if lo == hi then lo else ((c.toFloat - 1) * q - (idx q m c).1.toFloat) * (hi - lo) + lo
  | _ => lo

/-- **Quantil `q`** de uma lista. Nulo se ela é vazia ou se `q` não está entre 0 e 1. -/
def quantL (q : Float) (m : QuantileMethod) (ys : List Float) : Option Float :=
  if ys.length = 0 || !(0 ≤ q && q ≤ 1) then none else
    let s := sorted ys
    let (i, j) := idx q m ys.length
    some (interp q m ys.length (s[i]?.getD 0) (s[j]?.getD 0))

/-! ## As contagens determinam o valor -/

theorem pairwise_sorted (ys : List Float) : (sorted ys).Pairwise (fun a b => key a ≤ key b) := by
  have := List.pairwise_mergeSort (le := fun a b : Float => decide (key a ≤ key b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact UInt64.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total _ _) ys
  exact this.imp (by simp)

/-- Se `v` tem `a` valores menores e `e` iguais, e `a ≤ k < a + e`, o `k`-ésimo valor é `v`. -/
theorem sorted_of_counts (ys : List Float) (v : Float) (k : Nat)
    (h1 : ys.countP (fun x => decide (key x < key v)) ≤ k)
    (h2 : k < ys.countP (fun x => decide (key x < key v)) + ys.countP (fun x => key x == key v)) :
    (sorted ys)[k]? = some v := by
  have hp := List.mergeSort_perm ys fun a b => decide (key a ≤ key b)
  have hs := pairwise_sorted ys
  rw [← hp.countP_eq, ← hp.countP_eq] at h2
  rw [← hp.countP_eq] at h1
  change (sorted ys).countP _ ≤ k at h1
  change k < (sorted ys).countP _ + (sorted ys).countP _ at h2
  generalize sorted ys = s at hs h1 h2
  have hle : ∀ l : List Float, l.countP (fun x => decide (key x < key v)) + l.countP (fun x => key x == key v) =
      l.countP (fun x => decide (key x ≤ key v)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ← ih]
      have : (if decide (key x < key v) = true then 1 else 0) + (if (key x == key v) = true then 1 else 0) =
          if decide (key x ≤ key v) = true then 1 else 0 := by
        simp only [decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
        split <;> split <;> split <;> omega
      omega
  rw [hle] at h2
  have hk : k < s.length := Nat.lt_of_lt_of_le h2 List.countP_le_length
  rw [List.getElem?_eq_getElem hk]
  have hg := List.pairwise_iff_getElem.mp hs
  congr 1
  apply key_inj
  rcases Nat.lt_trichotomy (key s[k]).toNat (key v).toNat with h | h | h
  · exfalso
    have e : s.countP (fun x => decide (key x < key v)) = (s.take (k + 1)).countP (fun x => decide (key x < key v)) +
        (s.drop (k + 1)).countP (fun x => decide (key x < key v)) := by rw [← List.countP_append, List.take_append_drop]
    have : (s.take (k + 1)).countP (fun x => decide (key x < key v)) = (s.take (k + 1)).length := by
      rw [List.countP_eq_length]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take] at hi
      rw [List.getElem_take, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      by_cases hik : i = k
      · subst hik; exact h
      · exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp (hg i k (by omega) hk (by omega))) h
    rw [this, List.length_take] at e
    omega
  · exact UInt64.toNat_inj.mp h
  · exfalso
    have e : s.countP (fun x => decide (key x ≤ key v)) = (s.take k).countP (fun x => decide (key x ≤ key v)) +
        (s.drop k).countP (fun x => decide (key x ≤ key v)) := by rw [← List.countP_append, List.take_append_drop]
    have : (s.drop k).countP (fun x => decide (key x ≤ key v)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_drop] at hi
      rw [List.getElem_drop, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      by_cases hi0 : i = 0
      · subst hi0; simp only [Nat.add_zero]; omega
      · have := UInt64.le_iff_toNat_le.mp (hg k (k + i) hk (by omega) (by omega)); omega
    have := List.countP_le_length (p := fun x => decide (key x ≤ key v)) (l := s.take k)
    rw [List.length_take] at this
    omega

/-! ## As duas contagens numa palavra -/

/-- Menores na metade baixa, iguais na alta. -/
@[inline] def cntStep (v : UInt64) (a x : UInt64) : UInt64 := if x < v then a + 1 else if x == v then a + 0x100000000 else a

/-- O que `cntStep` soma, sem desvio: perto da mediana, metade das linhas cairia em cada lado dele. -/
@[inline] def cntVal (v x : UInt64) : UInt64 := (decide (x < v)).toUInt64 + (x == v).toUInt64 <<< 32

theorem add_cntVal (v a x : UInt64) : a + cntVal v x = cntStep v a x := by
  unfold cntVal cntStep
  by_cases h : x < v
  · have h2 : (x == v) = false := by rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact UInt64.lt_irrefl _ h
    rw [ite_eq_left h, decide_eq_true h, h2]; rfl
  · rw [ite_eq_right h, decide_eq_false h]
    cases x == v
    · exact UInt64.add_zero a
    · rfl

/-- A posição `k` está entre os iguais ao candidato. -/
@[inline] def cntOk (a : UInt64) (k : Nat) : Bool :=
  let lt := (a &&& 0xFFFFFFFF).toNat
  lt ≤ k && k < lt + (a >>> 32).toNat

theorem cntStep_lt (v w : UInt64) (m : Nat) (h : w < v) : cntStep v (UInt64.ofNat m) w = UInt64.ofNat (m + 1) := by
  unfold cntStep; rw [ite_eq_left h]; exact (UInt64.ofNat_add m 1).symm

theorem cntStep_eq (v : UInt64) (m : Nat) : cntStep v (UInt64.ofNat m) v = UInt64.ofNat (m + 2 ^ 32) := by
  unfold cntStep; rw [ite_eq_right (UInt64.lt_irrefl v), ite_eq_left (beq_self_eq_true v),
    show (0x100000000 : UInt64) = UInt64.ofNat (2 ^ 32) from by decide]
  exact (UInt64.ofNat_add m (2 ^ 32)).symm

theorem foldl_cntStep (v : UInt64) (ys : List Float) (m : Nat) :
    ys.foldl (fun s x => cntStep v s (key x)) (UInt64.ofNat m) =
      UInt64.ofNat (m + ys.countP (fun x => decide (key x < v)) + ys.countP (fun x => key x == v) * 2 ^ 32) := by
  induction ys generalizing m with
  | nil => simp
  | cons x ys ih =>
    rw [List.foldl_cons, List.countP_cons, List.countP_cons]
    by_cases h1 : key x < v
    · have h2 : (key x == v) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [beq_iff_eq.mp h] at h1; exact UInt64.lt_irrefl _ h1
      rw [cntStep_lt _ _ _ h1, ih, h2, decide_eq_true h1, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      congr 1; omega
    · by_cases h2 : key x = v
      · rw [h2, cntStep_eq, ih, beq_self_eq_true, decide_eq_false (UInt64.lt_irrefl v), ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
        congr 1; omega
      · have e : cntStep v (UInt64.ofNat m) (key x) = UInt64.ofNat m := by
          unfold cntStep; rw [ite_eq_right h1, ite_eq_right (fun h => h2 (beq_iff_eq.mp h))]
        rw [e, ih, beq_eq_false_iff_ne.mpr h2, decide_eq_false h1, ite_eq_right Bool.false_ne_true]; rfl

/-- **A conferência aprova só o valor certo.** -/
theorem of_cntOk (ys : List Float) (hl : ys.length < 2 ^ 31) (v : Float) (k : Nat)
    (h : cntOk (ys.foldl (fun s x => cntStep (key v) s (key x)) 0) k = true) : (sorted ys)[k]? = some v := by
  have e := foldl_cntStep (key v) ys 0
  rw [show UInt64.ofNat 0 = 0 from rfl] at e
  rw [e, Nat.zero_add] at h
  have h1 := List.countP_le_length (p := fun x => decide (key x < key v)) (l := ys)
  have h2 := List.countP_le_length (p := fun x => key x == key v) (l := ys)
  have hs := sorted_of_counts ys v k
  generalize ys.countP (fun x => decide (key x < key v)) = a at *
  generalize ys.countP (fun x => key x == key v) = b at *
  have hw : (UInt64.ofNat (a + b * 2 ^ 32)).toNat = a + b * 2 ^ 32 := UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)
  unfold cntOk at h
  have ea : (UInt64.ofNat (a + b * 2 ^ 32) &&& 0xFFFFFFFF).toNat = a := by
    rw [UInt64.toNat_and, hw, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have eb : (UInt64.ofNat (a + b * 2 ^ 32) >>> 32).toNat = b := by
    rw [UInt64.toNat_shiftRight, hw, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega
  simp only [ea, eb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hs h.1 h.2

/-! ## Escolha do `k`-ésimo, sem prova -/

/-- Desfaz `flip`. -/
@[inline] def unflip (k : UInt64) : UInt64 := if k >>> 63 == 1 then k ^^^ 0x8000000000000000 else ~~~k

/-- Põe no começo de `[i, hi)` as chaves menores que `p` (ou `≤ p`, com `eq`), sem desvio que dependa delas. -/
@[specialize] def partGo (a : ByteArray) (p : UInt64) (eq : Bool) (i hi s : USize) : ByteArray × USize :=
  if h : i < hi then
    let x := rd64 a i
    let a := wr64 a i (rd64 a s)
    let a := wr64 a s x
    partGo a p eq (i + 1) hi (s + (if eq then decide (x ≤ p) else decide (x < p)).toUInt64.toUSize)
  else (a, s)
termination_by hi.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega

@[inline] def med3 (a b c : UInt64) : UInt64 :=
  if a < b then (if b < c then b else if a < c then c else a) else (if a < c then a else if b < c then c else b)

/-- `quickselect`: no fim, `a[k]` é o `k`-ésimo de `[lo, hi)`, e à direita dele não há menores. -/
def selGo (a : ByteArray) (lo hi k : USize) : Nat → ByteArray
  | 0 => a
  | fuel + 1 =>
    if hi - lo < 2 then a else
      let m := hi - lo
      let x (i : USize) := rd64 a (lo + i)
      let p := if m < 64 then med3 (x 0) (x (m / 2)) (x (m - 1)) else
        let e := m / 9
        med3 (med3 (x 0) (x e) (x (2 * e))) (med3 (x (3 * e)) (x (4 * e)) (x (5 * e))) (med3 (x (6 * e)) (x (7 * e)) (x (8 * e)))
      let (a, s) := partGo a p false lo hi lo
      if k < s then selGo a lo s k fuel else
        let (a, s) := partGo a p true s hi s
        if k < s then a else selGo a s hi k fuel

/-- A menor chave de `[i, hi)`. -/
def minGo (a : ByteArray) (i hi : USize) (m : UInt64) : UInt64 :=
  if h : i < hi then let x := rd64 a i; minGo a (i + 1) hi (if x < m then x else m) else m
termination_by hi.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega

end Quant
end Tabulean
