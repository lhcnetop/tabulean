import Tabulean.Api.TextBest
import Tabulean.Api.TakeFrame

/-! # As chaves dos grupos, copiadas em paralelo

`Cols.pickT` é `Cols.pick` com até `T` tarefas. Os textos são copiados em bytes, sem criar uma `String` por linha, mas só
depois de conferir que o UTF-8 é válido e que os trechos existem: assim a coluna que sai é bem formada qualquer que seja a
que entra, como em `pick`. -/

namespace Tabulean

/-- Vale a pena conferir o texto todo para copiar `m` linhas dele? -/
def pickBytes {n : Nat} (s : StrBuf n) (m : Nat) : Bool := 4096 ≤ m && s.data.size ≤ 256 * m

section
variable {m n : Nat}

/-- A linha que `b[j]` guarda. -/
@[inline] def pickRow (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (j : Fin m) : Fin n := ⟨(b.get j).toNat, hb j⟩

/-- Os textos das linhas `b[0], b[1], …`. -/
def Column.pickText (c : Column .utf8 n) (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) : Column .utf8 m :=
  let s : StrBuf n := c.data
  if pickBytes s m && TextBest.cleanT s T && allRows (fun j => !c.validAt (pickRow b hb j) || s.rowOk (pickRow b hb j)) T then
    c.takeText (fun j => pickRow b hb j) h T
  else Column.ofFn m (fun j => c.get (pickRow b hb j)) h

/-- As linhas `b[0], b[1], …` de uma coluna. Os índices vêm num buffer porque uma função que guarda um objeto teria o contador de
referências disputado pelas tarefas a cada linha: com 16, a cópia ficava oito vezes mais lenta do que com uma. -/
def Column.pickB {t : DType} (c : Column t n) (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  match t, c with
  | .utf8, c => c.pickText b hb h T
  | .bool, c => c.gatherT (fun j => pickRow b hb j) h T
  | .int32, c => c.gatherT (fun j => pickRow b hb j) h T
  | .int64, c => c.gatherT (fun j => pickRow b hb j) h T
  | .float64, c => c.gatherT (fun j => pickRow b hb j) h T
  | .float32, c => c.gatherT (fun j => pickRow b hb j) h T
  | .timestamp, c => c.gatherT (fun j => pickRow b hb j) h T
  | .date, c => c.gatherT (fun j => pickRow b hb j) h T

theorem Column.get_pickB {t : DType} (c : Column t n) (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat)
    (j : Fin m) : (c.pickB b hb h T).get j = c.get (pickRow b hb j) := by
  cases t
  case utf8 =>
    show (c.pickText b hb h T).get j = _
    unfold pickText
    simp only
    split
    · exact get_takeText ..
    · rw [get_ofFn, show DType.canon .utf8 = id from funext (DType.canon_id .utf8), Option.map_id]; rfl
  all_goals exact get_gatherT ..

/-- As linhas `b[0], b[1], …` de todas as colunas. -/
def Cols.pickB (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) : {κ : Schema} → Cols κ n → Cols κ m
  | [], .nil => .nil
  | _ :: _, .cons nm c rest => .cons nm (c.pickB b hb h T) (rest.pickB b hb h T)

theorem Cols.row_pickB (b : Buf UInt32 m) (hb : ∀ j, (b.get j).toNat < n) (h : m * 8 < USize.size) (T : Nat) {κ : Schema} (cs : Cols κ n)
    (j : Fin m) : (cs.pickB b hb h T).row j = cs.row (pickRow b hb j) := by
  induction cs with
  | nil => rfl
  | @cons n σ nm t c rest ih =>
    show ((c.pickB b hb h T).get j, (rest.pickB b hb h T).row j) = (c.get (pickRow b hb j), rest.row (pickRow b hb j))
    rw [c.get_pickB, ih]

/-- `Cols.pick` com até `T` tarefas, para menos de `2^32` linhas. -/
@[inline] def Cols.pickT (ix : Fin m → Fin n) (h : m * 8 < USize.size) (hn : n < 2 ^ 32) (T : Nat) {κ : Schema} (cs : Cols κ n) : Cols κ m :=
  cs.pickB (Buf.ofFnT m (fun j => UInt32.ofNat (ix j).val) (by show m * 4 < _; omega) T)
    (fun j => by rw [Buf.get_ofFnT, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (ix j).isLt hn)]; exact (ix j).isLt) h T

/-- **As linhas são as de `Cols.pick`.** -/
theorem Cols.row_pickT (ix : Fin m → Fin n) (h : m * 8 < USize.size) (hn : n < 2 ^ 32) (T : Nat) {κ : Schema} (cs : Cols κ n) (j : Fin m) :
    (cs.pickT ix h hn T).row j = cs.row (ix j) := by
  unfold pickT
  rw [row_pickB]
  congr 1
  apply Fin.ext
  show (Buf.get _ j : UInt32).toNat = _
  rw [Buf.get_ofFnT, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (ix j).isLt hn)]

end
end Tabulean
