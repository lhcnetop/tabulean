import Tabulean.Api.Partition

/-! # 1ª ocorrência por tabela, para colunas inteiras de faixa pequena

Cada coluna é numerada por `Parts.ofCol?`, e os números das colunas se combinam num só (`Parts.prod`). Uma tabela guarda a primeira
linha de cada número (`Cells.fold`), e ficam as linhas que são a primeira do seu. Sem hash e sem comparar linhas. Se alguma coluna não
tem numeração direta, ou se há combinações demais, `firstRows`. -/

namespace Tabulean
namespace Parts
open Raw
variable {n : Nat}

/-- Uma partição para cada par de partições. `none` se os pares possíveis passarem de um dezesseis avos das linhas. -/
def prod (p q : Parts n) (h : n * 8 < USize.size) (T : Nat) :
    Option { r : Parts n // ∀ i j, (r.g i == r.g j) = ((p.g i == p.g j) && (q.g i == q.g j)) } :=
  if hR : n < 2 ^ 32 ∧ 16 * (p.ng * q.ng) ≤ n then
    let m := UInt32.ofNat q.ng
    have key : ∀ i, (p.gid.get i * m + q.gid.get i).toNat = p.g i * q.ng + q.g i ∧ p.g i * q.ng + q.g i < p.ng * q.ng := fun i => by
      have h1 := p.lt i
      have h2 := q.lt i
      have h3 : p.g i * q.ng + q.g i < p.ng * q.ng := by
        have : (p.g i + 1) * q.ng ≤ p.ng * q.ng := Nat.mul_le_mul_right _ h1
        rw [Nat.succ_mul] at this
        have h2 : q.g i < q.ng := h2
        omega
      have h4 : q.ng ≤ p.ng * q.ng := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : m.toNat = q.ng := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
      refine ⟨?_, h3⟩
      rw [UInt32.toNat_add, UInt32.toNat_mul, h5, Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (by show p.g i * q.ng + q.g i < _; omega)
    some ⟨{ ng := p.ng * q.ng, small := by omega
            gid := Buf.ofFnT n (fun i => p.gid.get i * m + q.gid.get i) (by show n * 4 < _; omega) T
            lt := fun i => by rw [Buf.get_ofFnT, (key i).1]; exact (key i).2 }, fun i j => by
      unfold g
      simp only [Buf.get_ofFnT]
      rw [(key i).1, (key j).1, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
      have hi : q.g i < q.ng := q.lt i
      have hj : q.g j < q.ng := q.lt j
      constructor
      · intro e
        have e1 := congrArg (· % q.ng) e
        have e2 := congrArg (· / q.ng) e
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e1
        have hp : 0 < q.ng := by omega
        simp only [Nat.mul_comm _ q.ng, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at e2
        exact ⟨e2, e1⟩
      · rintro ⟨e1, e2⟩
        show p.g i * q.ng + q.g i = p.g j * q.ng + q.g j
        rw [show p.g i = p.g j from e1, show q.g i = q.g j from e2]⟩
  else none

/-- A numeração das linhas de `cs` por tabelas, sem hash. -/
def ofCols? : {κ : Schema} → {n : Nat} → (cs : Cols κ n) → n * 8 < USize.size → Nat → Option { p : Parts n // p.For cs }
  | _, _, .nil, _, _ => none
  | _, _, .cons _ c .nil, h, T => (ofCol? c h T).map fun p => ⟨p.1, fun i j => (p.2 i j).trans (Bool.and_true _).symm⟩
  | _, _, .cons _ c (.cons nm d rest), h, T =>
    match ofCol? c h T with
    | none => none
    | some p => match ofCols? (.cons nm d rest) h T with
      | none => none
      | some q => (p.1.prod q.1 h T).map fun r => ⟨r.1, fun i j => by rw [r.2, p.2, q.2]; rfl⟩

/-- A primeira linha (mais um) de cada partição. -/
@[inline] def firstRow (p : Parts n) (h : n * 8 < USize.size) (T : Nat) : Buf UInt32 p.ng :=
  Cells.fold (fun i => (p.gid.get i).toUSize) (fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i) firstNZ 0 (fun i => UInt32.ofNat (i.val + 1))
    (by have := p.small; show p.ng * 4 < _; omega) (by omega) T

/-- As linhas que são a primeira da sua partição. -/
def firsts (p : Parts n) (h : n * 8 < USize.size) (T : Nat) : Array (Fin n) :=
  let f := p.firstRow h T
  DataFrame.selIdxT n (fun i => f.get ⟨p.g i, p.lt i⟩ == UInt32.ofNat (i.val + 1)) T

theorem foldl_firstNZ_of_ne (l : List (Fin n)) (f : Fin n → UInt32) (a : UInt32) (h : a ≠ 0) : l.foldl (fun a i => firstNZ a (f i)) a = a := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, show firstNZ a (f x) = a by unfold firstNZ; rw [beq_eq_false_iff_ne.mpr h]; rfl, ih]

theorem firsts_eq (p : Parts n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) :
    p.firsts h T = DataFrame.selIdx n (Chain.isFirst fun i j => p.g i == p.g j) := by
  unfold firsts
  simp only [DataFrame.selIdxT_eq]
  congr 1; funext i
  unfold firstRow
  rw [Cells.get_fold _ _ _ _ _ _ _ _ (fun a b c => by unfold firstNZ; by_cases h : a == 0 <;> simp [h]) (fun a => rfl)
    (fun a => by unfold firstNZ; split <;> simp_all)]
  have hu : ∀ x : Fin n, (UInt32.ofNat (x.val + 1)).toNat = x.val + 1 := fun x =>
    UInt32.toNat_ofNat_of_lt' (by have := x.isLt; show _ < 2 ^ 32; omega)
  have hs : ((List.finRange n).filter fun x => (p.gid.get x).toUSize.toNat == p.g i).Pairwise (·.val < ·.val) :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun {a b} h => h) (List.pairwise_lt_finRange n))
  have hm : ∀ x, x ∈ ((List.finRange n).filter fun x => (p.gid.get x).toUSize.toNat == p.g i) ↔ p.g x = p.g i := fun x => by
    simp [UInt32.toNat_toUSize, g]
  generalize ((List.finRange n).filter fun x => (p.gid.get x).toUSize.toNat == p.g i) = l at hs hm
  cases l with
  | nil => exact absurd ((hm i).mpr rfl) (List.not_mem_nil)
  | cons x l =>
    have hx : UInt32.ofNat (x.val + 1) ≠ 0 := fun e => by have := congrArg UInt32.toNat e; rw [hu] at this; simp at this
    have hlt := (List.pairwise_cons.mp hs).1
    rw [List.foldl_cons, show firstNZ 0 (UInt32.ofNat (x.val + 1)) = UInt32.ofNat (x.val + 1) from rfl, foldl_firstNZ_of_ne _ _ _ hx,
      Bool.eq_iff_iff, beq_iff_eq, Chain.isFirst_iff]
    constructor
    · intro e r hr
      have e := congrArg UInt32.toNat e
      rw [hu, hu] at e
      rw [beq_eq_false_iff_ne]
      intro e'
      rcases List.mem_cons.mp ((hm r).mpr e') with rfl | h'
      · omega
      · have := hlt _ h'; omega
    · intro hf
      rcases List.mem_cons.mp ((hm i).mpr rfl) with rfl | h'
      · rfl
      · have h1 := hf x (hlt _ h')
        rw [(hm x).mp (List.mem_cons_self ..)] at h1; simp at h1

end Parts

/-- Linhas que são a 1ª ocorrência de seu valor, em ordem: pela tabela, se as colunas deixam, e senão por hash. -/
def firstRowsD {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) : Array (Fin n) :=
  match if κ.all (fun s => s.2 matches .int64 | .int32 | .timestamp | .bool) then Parts.ofCols? cs h T else none with
  | some p => p.1.firsts h T
  | none => firstRows cs h T

theorem firstRowsD_eq {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) :
    firstRowsD cs h T = firstRows cs h T := by
  unfold firstRowsD
  split
  · rename_i p _
    rw [p.1.firsts_eq h h32, firstRows_eq cs h h32]
    congr 2; funext i j
    exact p.2 i j
  · rfl

end Tabulean
