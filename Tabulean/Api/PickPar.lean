import Tabulean.Api.TextBest
import Tabulean.Api.TakeFrame

/-! # As chaves dos grupos, copiadas em paralelo

`Cols.pickT` é `Cols.pick` com até `T` tarefas. Os textos são copiados em bytes, sem criar uma `String` por linha, mas só
depois de conferir que o UTF-8 é válido e que os trechos existem: assim a coluna que sai é bem formada qualquer que seja a
que entra, como em `pick`. -/

namespace Tabulean

/-- Vale a pena conferir o texto todo para copiar `m` linhas dele? -/
def pickBytes {n : Nat} (s : StrBuf n) (m : Nat) : Bool := 4096 ≤ m && s.data.size ≤ 256 * m

/-- Os textos `ix 0, ix 1, …`. -/
def Column.pickText {m n : Nat} (c : Column .utf8 n) (ix : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : Column .utf8 m :=
  let s : StrBuf n := c.data
  if pickBytes s m && TextBest.cleanT s T && allRows (fun j => !c.validAt (ix j) || s.rowOk (ix j)) T then c.takeText ix h T
  else Column.ofFn m (fun j => c.get (ix j)) h

/-- As linhas `ix 0, ix 1, …` de uma coluna. -/
@[inline] def Column.pickT {t : DType} {m n : Nat} (c : Column t n) (ix : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  match t, c with
  | .utf8, c => c.pickText ix h T
  | .bool, c => c.gatherT ix h T
  | .int32, c => c.gatherT ix h T
  | .int64, c => c.gatherT ix h T
  | .float64, c => c.gatherT ix h T
  | .float32, c => c.gatherT ix h T
  | .timestamp, c => c.gatherT ix h T

theorem Column.get_pickT {t : DType} {m n : Nat} (c : Column t n) (ix : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) (j : Fin m) :
    (c.pickT ix h T).get j = c.get (ix j) := by
  cases t
  case utf8 =>
    show (c.pickText ix h T).get j = _
    unfold pickText
    simp only
    split
    · exact get_takeText ..
    · rw [get_ofFn, show DType.canon .utf8 = id from funext (DType.canon_id .utf8), Option.map_id]; rfl
  all_goals exact get_gatherT ..

/-- `Cols.pick` com até `T` tarefas. -/
def Cols.pickT {m n : Nat} (ix : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) : {κ : Schema} → Cols κ n → Cols κ m
  | [], .nil => .nil
  | _ :: _, .cons nm c rest => .cons nm (c.pickT ix h T) (rest.pickT ix h T)

/-- **As linhas são as de `Cols.pick`.** -/
theorem Cols.row_pickT {m n : Nat} (ix : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) {κ : Schema} (cs : Cols κ n) (j : Fin m) :
    (cs.pickT ix h T).row j = cs.row (ix j) := by
  induction cs with
  | nil => rfl
  | @cons n σ nm t c rest ih =>
    show ((c.pickT ix h T).get j, (rest.pickT ix h T).row j) = (c.get (ix j), rest.row (ix j))
    rw [c.get_pickT, ih]

end Tabulean
