import Tabulean.Compute.GroupBy

/-! Escolha de linhas com índice opcional, para os joins da API (`Api/Join.lean`): uma linha sem par sai nula. -/

namespace Tabulean

namespace Column
variable {t : DType} {n : Nat}

/-- Gather com índice opcional: linha `j` é `c[idx j]` se `ok j`, senão nula. -/
@[specialize] def gatherOpt {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (ok : Fin m → Bool)
    (h : m * 8 < USize.size) : Column t m :=
  { data := t.gather c.data idx h,
    valid := some (Bitmap.ofFn m (fun j => ok j && c.validAt (idx j)) h) }

theorem get_gatherOpt {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (ok : Fin m → Bool) (h) (j : Fin m) :
    (c.gatherOpt idx ok h).get j = if ok j then c.get (idx j) else none := by
  rw [get_eq_validAt (c := c)]
  simp only [gatherOpt, get, Bitmap.get_ofFn, DType.load_gather]
  cases ok j <;> cases c.validAt (idx j) <;> rfl

end Column
end Tabulean
