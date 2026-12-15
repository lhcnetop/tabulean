import Tabulean.Api.Partition

/-! # 1ª ocorrência por tabela, para colunas inteiras de faixa pequena

Cada coluna é numerada por `Parts.ofCol?`, e os números das colunas se combinam num só (`Parts.prod`). Uma tabela guarda a primeira
linha de cada número (`Cells.fold`), e ficam as linhas que são a primeira do seu. Sem hash e sem comparar linhas. Se alguma coluna não
tem numeração direta, ou se há combinações demais, `firstRows`. -/

namespace Tabulean
namespace Parts
open Raw
variable {n : Nat}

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
  match Parts.ofCols? cs h T true with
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
