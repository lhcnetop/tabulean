import Tabulean.Compute.Filter
import Tabulean.Compute.Join
import Tabulean.Api.Core
import Tabulean.Proof.FloatKey

/-! # Escolher linhas depressa (`take`)

`Cols.takeIx cs ix` monta as linhas `ix[0], ix[1], …` de `cs`, uma coluna por tarefa. É o
`Cols.gather` de sempre (`Cols.row_takeIx`), com duas diferenças:

* **Texto é copiado em bytes** (`TextBuf.slices?`), sem criar uma `String` por linha. Vale também
  para texto com UTF-8 inválido: cada trecho decodifica para o mesmo valor (`Utf8.decode_extract`).
* Se `ix` é `0, 1, …, n-1`, **a coluna sai sem cópia** (`Cols.takeAll`).

`Cols.takeOpt cs ix` aceita índices fora de `cs`, que viram linhas nulas: é o lado direito do
`join` à esquerda. -/

set_option linter.deprecated false

namespace Tabulean

namespace StrBuf
variable {n m : Nat}

/-- Os textos `idx j`. Onde `ok j` é falso, o valor não importa. -/
@[specialize] def take (s : StrBuf n) (idx : Fin m → Fin n) (ok : Fin m → Bool) (h : m * 8 < USize.size) (T : Nat) : StrBuf m :=
  let aVoltas := fun (_ : Unit) => build m (fun j => s.load (idx j)) h
  match s.text? with
  | none => aVoltas ()
  | some s =>
    match hs : TextBuf.slices? s.data (fun j => if ok j then s.start (idx j) else 0) (fun j => if ok j then s.stop (idx j) else 0) h T with
    | some r => .plain (r.carry s.facts (TextBuf.ascii_slices hs))
    | none => aVoltas ()

theorem load_take (s : StrBuf n) (idx : Fin m → Fin n) (ok : Fin m → Bool) (h : m * 8 < USize.size) (T : Nat) (j : Fin m)
    (hj : ok j = true) : (s.take idx ok h T).load j = s.load (idx j) := by
  unfold take
  simp only
  split
  · exact load_build _ _ h j
  · rename_i b hb
    split
    · rename_i r e
      rw [← load_text? hb]
      show r.load j = _
      rw [TextBuf.load_slices? e j, hj]; rfl
    · exact load_build _ _ h j

end StrBuf

/-! ## Colunas -/

namespace Column
variable {t : DType} {n m : Nat}

/-- As linhas `ix[0], ix[1], …`. -/
def takeIx (c : Column t n) (ix : Array (Fin n)) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  match t, c with
  | .utf8, c => { data := StrBuf.take c.data (fun j => ix[j.val]'(hm ▸ j.isLt)) (fun _ => true) h T,
                  valid := c.valid.map (·.gather (fun j => ix[j.val]'(hm ▸ j.isLt)) h) }
  | _, c => c.gather (fun j => ix[j.val]'(hm ▸ j.isLt)) h

theorem get_takeIx (c : Column t n) (ix : Array (Fin n)) (hm : ix.size = m) (h) (T : Nat) (j : Fin m) :
    (c.takeIx ix hm h T).get j = c.get (ix[j.val]'(hm ▸ j.isLt)) := by
  cases t with
  | utf8 =>
    obtain ⟨d, v⟩ := c
    have := StrBuf.load_take d (fun j => ix[j.val]'(hm ▸ j.isLt)) (fun _ => true) h T j rfl
    cases v with
    | none => exact congrArg some this
    | some v =>
      show (if (v.gather _ h).get j then some (StrBuf.load _ j) else none) = _
      rw [Bitmap.get_gather]
      exact congrArg (fun x => if v.get (ix[j.val]'(hm ▸ j.isLt)) = true then some x else none) this
  | _ => exact get_gather c _ h j

/-- Linha `ix[j]`, ou a linha 0 se não existir. -/
@[inline] def orZero (hn : 0 < n) (v : Nat) : Fin n := if h : v < n then ⟨v, h⟩ else ⟨0, hn⟩

/-- Uma coluna de `Cols.takeOpt`. -/
def takeOpt (c : Column t n) (ix : Array Nat) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  if hn : 0 < n then
    match t, c with
    | .utf8, c =>
      { data := StrBuf.take c.data (fun j => orZero hn (ix[j.val]'(hm ▸ j.isLt))) (fun j => ix[j.val]'(hm ▸ j.isLt) < n) h T,
        valid := some (Bitmap.ofFn m (fun j => ix[j.val]'(hm ▸ j.isLt) < n && c.validAt (orZero hn (ix[j.val]'(hm ▸ j.isLt)))) h) }
    | _, c => c.gatherOpt (fun j => orZero hn (ix[j.val]'(hm ▸ j.isLt))) (fun j => ix[j.val]'(hm ▸ j.isLt) < n) h
  else ofFn m (fun _ => none) h

theorem get_takeOpt (c : Column t n) (ix : Array Nat) (hm : ix.size = m) (h) (T : Nat) (j : Fin m) :
    (c.takeOpt ix hm h T).get j = if hv : ix[j.val]'(hm ▸ j.isLt) < n then c.get ⟨_, hv⟩ else none := by
  unfold takeOpt
  split
  · rename_i hn
    have key : (c.gatherOpt (fun j => orZero hn (ix[j.val]'(hm ▸ j.isLt))) (fun j => ix[j.val]'(hm ▸ j.isLt) < n) h).get j =
        if hv : ix[j.val]'(hm ▸ j.isLt) < n then c.get ⟨_, hv⟩ else none := by
      rw [get_gatherOpt]
      by_cases hv : ix[j.val]'(hm ▸ j.isLt) < n <;> simp [hv, orZero]
    cases t with
    | utf8 =>
      rw [← key, get_gatherOpt, get_eq_validAt]
      simp only [validAt, Bitmap.get_ofFn]
      by_cases hv : ix[j.val]'(hm ▸ j.isLt) < n
      · simp only [hv, decide_true, Bool.true_and, ite_true]
        rw [get_eq_validAt]
        exact congrArg (fun x => if c.validAt (orZero hn (ix[j.val]'(hm ▸ j.isLt))) = true then some x else none)
          (StrBuf.load_take c.data (fun j => orZero hn (ix[j.val]'(hm ▸ j.isLt))) (fun j => ix[j.val]'(hm ▸ j.isLt) < n) h T j (by simp [hv]))
      · simp [hv]
    | _ => exact key
  · rw [get_ofFn, dite_eq_right (by omega)]; rfl

end Column

/-! ## Todas as colunas -/

namespace Cols

/-- `ix` a partir de `k` é `k, k+1, …`? -/
def isIdGo {n : Nat} (ix : Array (Fin n)) (mU : USize) (hm : mU.toNat ≤ ix.size) (k : USize) : Bool :=
  if h : k < mU then
    if (ix[k.toNat]'(Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hm)).val == k.toNat then isIdGo ix mU hm (k + 1) else false
  else true
termination_by mU.toNat - k.toNat
decreasing_by rw [usize_toNat_succ k mU h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem isIdGo_spec {n : Nat} (ix : Array (Fin n)) (mU : USize) (hm : mU.toNat ≤ ix.size) (k : USize) (e : isIdGo ix mU hm k = true)
    (j : Nat) (h1 : k.toNat ≤ j) (h2 : j < mU.toNat) : (ix[j]'(by omega)).val = j := by
  induction k using isIdGo.induct (ix := ix) (hm := hm) with
  | case1 k h hk ih =>
    rw [isIdGo, dif_pos h, if_pos hk] at e
    by_cases hj : k.toNat = j
    · subst hj; exact beq_iff_eq.mp hk
    · exact ih e (by rw [usize_toNat_succ k mU h]; omega)
  | case2 k h hk => rw [isIdGo, dif_pos h, if_neg hk] at e; cases e
  | case3 k h => exact absurd (USize.lt_iff_toNat_lt.mpr (by omega)) h

/-- `ix` é `0, 1, …, n-1`? -/
def isId {n : Nat} (ix : Array (Fin n)) (h : n < USize.size) : Bool :=
  if e : ix.size = n then isIdGo ix (USize.ofNat n) (by rw [toNat_ofNat_lt h]; omega) 0 else false

theorem isId_spec {n : Nat} {ix : Array (Fin n)} {h : n < USize.size} (e : isId ix h = true) :
    ∃ hs : ix.size = n, ∀ j : Fin n, ix[j.val]'(by omega) = j := by
  unfold isId at e
  split at e
  · rename_i hs
    exact ⟨hs, fun j => Fin.ext (isIdGo_spec ix _ _ 0 e j.val (by simp) (by rw [toNat_ofNat_lt h]; exact j.isLt))⟩
  · cases e

/-- Uma tarefa por coluna se `T > 1`. O texto é cortado em blocos, e quem chama cuida dele. -/
def takeEach : {σ : Schema} → {n m : Nat} → Cols σ n → (ix : Array (Fin n)) → ix.size = m → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _, _ => .nil
  | (_, t) :: _, _, _, .cons nm c rest, ix, hm, h, T =>
    if T ≤ 1 ∨ t = .utf8 then
      let c' := c.takeIx ix hm h T
      .cons nm c' (rest.takeEach ix hm h T)
    else
      let tk := Task.spawn fun _ => c.takeIx ix hm h 1
      let rest' := rest.takeEach ix hm h T
      .cons nm tk.get rest'

theorem row_takeEach {σ : Schema} {n m : Nat} (cs : Cols σ n) (ix : Array (Fin n)) (hm : ix.size = m) (h) (T : Nat) (j : Fin m) :
    (cs.takeEach ix hm h T).row j = cs.row (ix[j.val]'(hm ▸ j.isLt)) := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    rw [takeEach.eq_def]
    simp only
    split <;> (show (_, _) = _; rw [ih]; simp only [Task.spawn, Column.get_takeIx]; rfl)

/-- As linhas `ix[0], ix[1], …`; sem copiar nada se forem todas, em ordem. -/
def takeIx {σ : Schema} {n m : Nat} (cs : Cols σ n) (ix : Array (Fin n)) (hm : ix.size = m) (h : m * 8 < USize.size) (T : Nat) : Cols σ m :=
  if hi : n = m then
    if isId ix (by omega) then hi ▸ cs else cs.takeEach ix hm h T
  else cs.takeEach ix hm h T

/-- **`takeIx` é a escolha das linhas.** -/
theorem row_takeIx {σ : Schema} {n m : Nat} (cs : Cols σ n) (ix : Array (Fin n)) (hm : ix.size = m) (h) (T : Nat) (j : Fin m) :
    (cs.takeIx ix hm h T).row j = cs.row (ix[j.val]'(hm ▸ j.isLt)) := by
  unfold takeIx
  split
  · rename_i hi
    subst hi
    split
    · rename_i e
      obtain ⟨_, hs⟩ := isId_spec e
      rw [hs j]
    · exact row_takeEach ..
  · exact row_takeEach ..

/-- Linha `j` é a linha `ix[j]` de `cs`, ou toda nula se `ix[j] ≥ n`. -/
def takeOpt : {σ : Schema} → {n m : Nat} → Cols σ n → (ix : Array Nat) → ix.size = m → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _, _ => .nil
  | (_, t) :: _, _, _, .cons nm c rest, ix, hm, h, T =>
    if T ≤ 1 ∨ t = .utf8 then
      let c' := c.takeOpt ix hm h T
      .cons nm c' (rest.takeOpt ix hm h T)
    else
      let tk := Task.spawn fun _ => c.takeOpt ix hm h 1
      let rest' := rest.takeOpt ix hm h T
      .cons nm tk.get rest'

theorem row_takeOpt {σ : Schema} {n m : Nat} (cs : Cols σ n) (ix : Array Nat) (hm : ix.size = m) (h) (T : Nat) (j : Fin m) :
    (cs.takeOpt ix hm h T).row j = if hv : ix[j.val]'(hm ▸ j.isLt) < n then cs.row ⟨_, hv⟩ else Row.nulls σ := by
  induction cs with
  | nil => split <;> rfl
  | cons nm c rest ih =>
    rw [takeOpt.eq_def]
    simp only
    split <;> (show (_, _) = _; rw [ih]; simp only [Task.spawn, Column.get_takeOpt]; split <;> rfl)

end Cols
end Tabulean
