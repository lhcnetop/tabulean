import Tabulean.Api.Agg
import Tabulean.Api.Take

/-! # A partição de cada linha

`partsOf cs` numera as linhas: duas têm o mesmo número exatamente quando são iguais em `cs`
(`Parts.For`). Os números são os de `Cols.gidCol`, que confere a numeração numa passada. Aqui entram o
limite `ng`, para guardar um estado por partição num buffer, e o caso sem chaves, em que há uma
partição só. -/

namespace Tabulean

/-- Número da partição de cada linha, de `0` a `ng - 1`. -/
structure Parts (n : Nat) where
  ng : Nat
  small : ng * 8 < USize.size
  gid : Buf UInt32 n
  lt : ∀ i, (gid.get i).toNat < ng

namespace Parts
variable {n : Nat}

@[inline] def g (p : Parts n) (i : Fin n) : Nat := (p.gid.get i).toNat

/-- Mesmo número, mesma linha. -/
def For {κ : Schema} (p : Parts n) (cs : Cols κ n) : Prop := ∀ i j, (p.g i == p.g j) = (cs.row i == cs.row j)

/-- Uma partição só. -/
def one (n : Nat) (h : n * 8 < USize.size) : Parts n :=
  { ng := 1, small := Nat.lt_of_lt_of_le (by decide) USize.le_size
    gid := Buf.ofFn n (fun _ => 0) (by show n * 4 < _; omega), lt := fun i => by simp }

/-- O maior número. -/
def maxId (gid : Buf UInt32 n) (T : Nat) : UInt32 :=
  parCombine (nBlocks n) (fun b => foldR (fun (a : UInt32) i => let x := gid.get i; if a < x then x else a)
    (b.val * blockSize) ((b.val + 1) * blockSize) 0) (fun a b => if a < b then b else a) 0 T

/-- A partir dos números, com o limite conferido. -/
def ofGid (gid : Buf UInt32 n) (T : Nat) : Option (Parts n) :=
  let ng := (maxId gid T).toNat + 1
  if hs : ng * 8 < USize.size then
    if h : allRows (fun i => (gid.get i).toNat < ng) T = true then
      some { ng, small := hs, gid, lt := fun i => by simpa using allRows_spec _ _ h i }
    else none
  else none

theorem gid_ofGid {gid : Buf UInt32 n} {T : Nat} {p : Parts n} (e : ofGid gid T = some p) : p.gid = gid := by
  unfold ofGid at e
  simp only at e
  split at e
  · split at e
    · cases e; rfl
    · cases e
  · cases e

end Parts

/-- Numera as partições de `cs`, com até `T` tarefas. `none` se alguma conferência falhar. -/
def partsOf {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) : Option (Parts n) :=
  match κ with
  | [] => some (Parts.one n h)
  | _ :: _ =>
    let T := if n < GroupBy.minParRows then 1 else T
    match cs.gidCol h T with
    | some ⟨⟨gid, none⟩, _⟩ => Parts.ofGid gid T
    | _ => none

/-- **A numeração separa as linhas pela chave.** -/
theorem partsOf_spec {κ : Schema} {n : Nat} {cs : Cols κ n} {h : n * 8 < USize.size} {T : Nat} {p : Parts n}
    (e : partsOf cs h T = some p) : p.For cs := by
  cases κ with
  | nil =>
    cases e; intro i j
    have h0 : ∀ i, (Parts.one n h).g i = 0 := fun i => by simp [Parts.one, Parts.g]
    rw [h0, h0]; rfl
  | cons _ _ =>
    unfold partsOf at e
    simp only at e
    generalize (if n < GroupBy.minParRows then 1 else T) = T at e
    split at e
    · rename_i gid hg _
      intro i j
      rw [← hg i j]
      show ((p.gid.get i).toNat == (p.gid.get j).toNat) = ((gid.get i).toInt32 == (gid.get j).toInt32)
      rw [Parts.gid_ofGid e, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun e => by rw [UInt32.toNat_inj.mp e], fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e⟩
    · cases e

end Tabulean
