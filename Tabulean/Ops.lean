import Tabulean.DataFrame

/-! Construção, exibição e operações básicas (head, withColumn, sortBy, map). -/

namespace Tabulean

namespace DType
/-- Ordem total para ordenação (Float: `<` IEEE; NaN fica onde cair). -/
def le : (t : DType) → t.Val → t.Val → Bool
  | .bool, a, b => !a || b
  | .int32, a, b => a ≤ b
  | .int8, a, b => a ≤ b
  | .int16, a, b => a ≤ b
  | .uint8, a, b => a ≤ b
  | .uint16, a, b => a ≤ b
  | .uint32, a, b => a ≤ b
  | .uint64, a, b => a ≤ b
  | .int64, a, b => a ≤ b
  | .float64, a, b => a ≤ b
  | .utf8, a, b => !(b < a)
  | .float32, a, b => a ≤ b
  | .timestamp, a, b => a ≤ b
  | .date, a, b => a ≤ b
  | .timestampMs, a, b => a ≤ b
  | .timestampNs, a, b => a ≤ b
  | .time, a, b => a ≤ b
  | .decimal _ _ _, a, b => a ≤ b
  | .decimal128 _ _ _, a, b => a ≤ b
end DType

namespace Column
variable {t : DType}

def ofArray (t : DType) (xs : Array (Option t.Val)) (h : xs.size * 8 < USize.size) : Column t xs.size :=
  ofFn xs.size (fun i => xs[i]) h

def ofArrayDense (t : DType) (xs : Array t.Val) (h : xs.size * 8 < USize.size) : Column t xs.size :=
  ofFnDense xs.size (fun i => xs[i]) h

/-- Versão rápida de `map` (sem `Option` por elemento; a validade é testada fora do laço). -/
@[inline] def mapF {n : Nat} {u : DType} (c : Column t n) (f : t.Val → u.Val) (h : n * 8 < USize.size) : Column u n :=
  match c.valid with
  | none => { data := u.build n (fun i => f (t.load c.data i)) h, valid := some (Bitmap.ofFn n (fun _ => true) h) }
  | some v => { data := u.build n (fun i => if v.get i then f (t.load c.data i) else default) h,
                valid := some (Bitmap.ofFn n (fun i => v.get i) h) }

/-- Versão rápida de `zipWith`. -/
@[inline] def zipWithF {n : Nat} {u v : DType} (a : Column t n) (b : Column u n) (f : t.Val → u.Val → v.Val)
    (h : n * 8 < USize.size) : Column v n :=
  match a.valid, b.valid with
  | none, none =>
    { data := v.build n (fun i => f (t.load a.data i) (u.load b.data i)) h,
      valid := some (Bitmap.ofFn n (fun _ => true) h) }
  | some va, none =>
    { data := v.build n (fun i => if va.get i then f (t.load a.data i) (u.load b.data i) else default) h,
      valid := some (Bitmap.ofFn n (fun i => va.get i) h) }
  | none, some vb =>
    { data := v.build n (fun i => if vb.get i then f (t.load a.data i) (u.load b.data i) else default) h,
      valid := some (Bitmap.ofFn n (fun i => vb.get i) h) }
  | some va, some vb =>
    { data := v.build n (fun i => if va.get i && vb.get i then f (t.load a.data i) (u.load b.data i) else default) h,
      valid := some (Bitmap.ofFn n (fun i => va.get i && vb.get i) h) }

/-- Mapa elemento a elemento (nulo ↦ nulo). -/
def map {n : Nat} {u : DType} (c : Column t n) (f : t.Val → u.Val) (h : n * 8 < USize.size) : Column u n :=
  ofFn n (fun i => (c.get i).map f) h

@[simp] theorem get_map {n : Nat} {u : DType} (c : Column t n) (f : t.Val → u.Val) (h) (i : Fin n) :
    (c.map f h).get i = ((c.get i).map f).map u.canon := by simp [map]

/-- Combinação de duas colunas (nulo se qualquer lado for nulo). -/
def zipWith {n : Nat} {u v : DType} (a : Column t n) (b : Column u n) (f : t.Val → u.Val → v.Val)
    (h : n * 8 < USize.size) : Column v n :=
  ofFn n (fun i => match a.get i, b.get i with
    | some x, some y => some (f x y)
    | _, _ => none) h

@[csimp] theorem map_eq_mapF : @map = @mapF := by
  funext t n u c f h
  cases c with
  | mk d vl =>
    cases vl with
    | none => simp [map, mapF, ofFn, get]
    | some vb =>
      simp only [map, mapF, ofFn, get]
      congr 2 <;> first
        | (funext i; by_cases hv : vb.get i <;> simp [hv])
        | (congr 1; funext i; by_cases hv : vb.get i <;> simp [hv])

@[csimp] theorem zipWith_eq_zipWithF : @zipWith = @zipWithF := by
  funext t n u v a b f h
  have key : ∀ i, (match a.get i, b.get i with
      | some x, some y => some (f x y)
      | _, _ => none) = if a.validAt i && b.validAt i then some (f (t.load a.data i) (u.load b.data i)) else none := by
    intro i; rw [get_eq_validAt, get_eq_validAt]
    cases a.validAt i <;> cases b.validAt i <;> rfl
  unfold zipWith zipWithF ofFn
  simp only [key]
  cases a with
  | mk ad av =>
  cases b with
  | mk bd bv =>
  cases av <;> cases bv <;> simp only [validAt, Bool.true_and, Bool.and_true] <;> (try simp) <;>
    (refine ⟨?_, ?_⟩ <;> congr 1 <;> funext i <;> split <;> simp_all)

def toList {n : Nat} (c : Column t n) : List (Option t.Val) := List.ofFn c.get

end Column

namespace Row
def toStrings : {σ : Schema} → Row σ → List String
  | [], _ => []
  | (_, _) :: _, (v, rest) => (match v with | some x => toString x | none => "null") :: toStrings rest
end Row

namespace DataFrame
variable {σ : Schema}

def empty (n : Nat) (h : n * 8 < USize.size := by frame_small) : DataFrame [] := { nrows := n, cols := .nil, small := h }

/-- Acrescenta uma coluna ao final (como `with_columns` do polars). -/
def withColumn (df : DataFrame σ) (nm : String) {t : DType} (c : Column t df.nrows) : DataFrame (σ ++ [(nm, t)]) :=
  { nrows := df.nrows, cols := df.cols.snoc nm c, small := df.small }

/-- Acrescenta uma coluna a partir de um array; falha se o tamanho não bater. -/
def withArray (df : DataFrame σ) (nm : String) (t : DType) (xs : Array (Option t.Val)) :
    Except String (DataFrame (σ ++ [(nm, t)])) :=
  if h : xs.size = df.nrows then
    .ok (df.withColumn nm (h ▸ Column.ofArray t xs (h ▸ df.small)))
  else .error s!"coluna {nm}: {xs.size} valores, esperado {df.nrows}"

def head (df : DataFrame σ) (k : Nat := 5) : DataFrame σ :=
  df.take (m := min k df.nrows) (fun j => ⟨j.val, by have := j.isLt; omega⟩)
    (by have := df.small; have : min k df.nrows ≤ df.nrows := Nat.min_le_right _ _; omega)

/-- Comparador de `sortBy` sem `Option` (igual ponto a ponto; ver `sortBy_eq_sortByF`). -/
@[inline] def sortLe {n : Nat} {t : DType} (c : Column t n) (descending : Bool) (i j : Fin n) : Bool :=
  if c.validAt i then
    if c.validAt j then (if descending then t.le (t.load c.data j) (t.load c.data i)
                         else t.le (t.load c.data i) (t.load c.data j))
    else true
  else !c.validAt j

/-- `sortBy` com o comparador sem `Option`. -/
def sortByF (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (descending : Bool := false) :
    DataFrame σ :=
  let c := df.col nm
  let idx := ((List.finRange df.nrows).mergeSort (sortLe c descending)).toArray
  have hs : idx.size = df.nrows := by simp [idx, List.length_mergeSort]
  df.take (m := idx.size) (fun j => idx[j]) (by rw [hs]; exact df.small)

/-- Ordenação estável por uma coluna; nulos por último. Usa `List.mergeSort` (estável e
com lemas de permutação/ordenação no core). -/
def sortBy (df : DataFrame σ) (nm : String) {t : DType} [HasCol σ nm t] (descending : Bool := false) :
    DataFrame σ :=
  let c := df.col nm
  let le : Fin df.nrows → Fin df.nrows → Bool := fun i j =>
    match c.get i, c.get j with
    | some a, some b => if descending then t.le b a else t.le a b
    | some _, none => true
    | none, some _ => false
    | none, none => true
  let idx := ((List.finRange df.nrows).mergeSort le).toArray
  have hs : idx.size = df.nrows := by simp [idx, List.length_mergeSort]
  df.take (m := idx.size) (fun j => idx[j]) (by rw [hs]; exact df.small)

theorem take_list_congr (df : DataFrame σ) (l1 l2 : List (Fin df.nrows)) (e : l1 = l2) (h1 h2) :
    df.take (m := l1.toArray.size) (fun j => l1.toArray[j]) h1
      = df.take (m := l2.toArray.size) (fun j => l2.toArray[j]) h2 := by
  subst e; rfl

@[csimp] theorem sortBy_eq_sortByF : @sortBy = @sortByF := by
  funext σ df nm t inst descending
  have : (fun i j : Fin df.nrows =>
      match (df.col nm).get i, (df.col nm).get j with
      | some a, some b => if descending then t.le b a else t.le a b
      | some _, none => true
      | none, some _ => false
      | none, none => true) = sortLe (df.col nm) descending := by
    funext i j
    rw [Column.get_eq_validAt, Column.get_eq_validAt, sortLe]
    cases (df.col nm).validAt i <;> cases (df.col nm).validAt j <;> rfl
  simp only [sortBy, sortByF]
  exact take_list_congr df _ _ (by rw [this]) _ _

def columnNames (df : DataFrame σ) : List String := σ.map (·.1)

def schemaString (σ : Schema) : String :=
  ", ".intercalate (σ.map fun (k, t) => s!"{k}: {repr t}")

/-- Tabela de texto com as primeiras `k` linhas. -/
def show' (df : DataFrame σ) (k : Nat := 10) : String := Id.run do
  let hdr := df.columnNames
  let rows := (df.head k).toRows.map Row.toStrings
  let all := hdr :: rows
  let ncol := hdr.length
  let widths := (List.range ncol).map fun j => all.foldl (fun m r => max m ((r.getD j "").length)) 0
  let fmt (r : List String) : String :=
    "│ " ++ " │ ".intercalate ((List.range ncol).map fun j =>
      let s := r.getD j ""; s.pushn ' ' (widths.getD j 0 - s.length)) ++ " │"
  let sep := "├" ++ "┼".intercalate (widths.map fun w => "".pushn '─' (w + 2)) ++ "┤"
  let mut out := s!"shape: ({df.nrows}, {ncol})\n" ++ fmt hdr ++ "\n" ++ sep ++ "\n"
  for r in rows do out := out ++ fmt r ++ "\n"
  if df.nrows > k then out := out ++ s!"… {df.nrows - k} linhas a mais\n"
  return out

end DataFrame
end Tabulean
