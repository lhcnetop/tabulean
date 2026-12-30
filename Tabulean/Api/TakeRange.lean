import Tabulean.Api.TakeFrame

/-! # Linhas seguidas

`DataFrame.takeRange` copia as linhas `lo … lo + len - 1` por faixas de bytes, e não linha a linha: `slice`, `head` e `tail` terminam aqui.
Um bitmap que não começa em múltiplo de 8 é refeito bit a bit, e um texto fora do layout Arrow segue por `takeText`. -/

namespace Tabulean

/-- Os bits `lo … lo + len - 1`. -/
def Bitmap.range {n : Nat} (b : Bitmap n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) : Bitmap len :=
  if h8 : 8 * (lo / 8) = lo then Bitmap.slice b (lo / 8) len (by omega)
  else Bitmap.ofFn len (fun i => b.get ⟨lo + i.val, by omega⟩) (by omega)

theorem Bitmap.get_range {n : Nat} (b : Bitmap n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) (i : Fin len) :
    (b.range lo len h hn).get i = b.get ⟨lo + i.val, by omega⟩ := by
  unfold range
  split
  · rename_i h8
    rw [Bitmap.get_slice]
    congr 1; apply Fin.ext; show 8 * (lo / 8) + i.val = lo + i.val; omega
  · exact Bitmap.get_ofFn ..

/-- Os valores `lo … lo + len - 1` de um tipo de largura fixa. -/
def Layout.range? : (l : Layout) → {n : Nat} → l.Store n → (lo len : Nat) → lo + len ≤ n → n * 8 < USize.size → Option (l.Store len)
  | .bit, _, s, lo, len, h, hn => some (Bitmap.range s lo len h hn)
  | .w8, _, s, lo, len, h, _ => some (Buf.slice s lo len h)
  | .w16, _, s, lo, len, h, _ => some (Buf.slice s lo len h)
  | .w32, _, s, lo, len, h, _ => some (Buf.slice s lo len h)
  | .w64, _, s, lo, len, h, _ => some (Buf.slice s lo len h)
  | .str, _, .plain b, lo, len, h, _ => some (.plain (b.sub lo len h))
  | .str, _, _, _, _, _, _ => none

theorem Layout.load_range? (l : Layout) {n : Nat} (s : l.Store n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) (r : l.Store len)
    (e : l.range? s lo len h hn = some r) (i : Fin len) : l.load r i = l.load s ⟨lo + i.val, by omega⟩ := by
  cases l
  case bit => cases e; exact Bitmap.get_range s lo len h hn i
  case str =>
    cases s with
    | plain b => cases e; exact b.load_sub lo len h i
    | dict => cases e
    | boxed => cases e
  all_goals cases e; exact Buf.get_slice s lo len h i

/-- As linhas `lo … lo + len - 1` de uma coluna. -/
def Column.range {t : DType} {n : Nat} (c : Column t n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) : Column t len :=
  match t.layout.range? c.data lo len h hn with
  | some d => { data := d, valid := c.valid.map fun v => v.range lo len h hn }
  | none => c.takeFn (fun j => ⟨lo + j.val, by omega⟩) (by omega) 1

/-- **Especificação de `Column.range`.** -/
theorem Column.get_range {t : DType} {n : Nat} (c : Column t n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) (i : Fin len) :
    (c.range lo len h hn).get i = c.get ⟨lo + i.val, by omega⟩ := by
  unfold range
  split
  · rename_i d hd
    have e : t.load (n := len) d i = t.load c.data ⟨lo + i.val, by omega⟩ := by
      rw [DType.load_eq, DType.load_eq, Layout.load_range? _ _ _ _ _ _ _ hd]
    obtain ⟨cd, v⟩ := c
    cases v with
    | none => simp only [get, Option.map_none]; rw [e]
    | some v => simp only [get, Option.map_some, Bitmap.get_range]; rw [e]
  · exact get_takeFn ..

/-- Quando `par`, uma tarefa por coluna. -/
def Cols.range : {σ : Schema} → {n : Nat} → Cols σ n → (lo len : Nat) → lo + len ≤ n → n * 8 < USize.size → (par : Bool) → Cols σ len
  | [], _, .nil, _, _, _, _, _ => .nil
  | _ :: _, _, .cons nm c rest, lo, len, h, hn, par =>
    if par then
      let tk := Task.spawn fun _ => c.range lo len h hn
      let rest' := rest.range lo len h hn par
      .cons nm tk.get rest'
    else .cons nm (c.range lo len h hn) (rest.range lo len h hn par)

theorem Cols.row_range {σ : Schema} {n : Nat} (cs : Cols σ n) (lo len : Nat) (h : lo + len ≤ n) (hn : n * 8 < USize.size) (par : Bool) (j : Fin len) :
    (cs.range lo len h hn par).row j = cs.row ⟨lo + j.val, by omega⟩ := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    rw [range.eq_def]
    simp only
    split <;> (show (_, _) = _; rw [ih]; simp only [Task.spawn, Column.get_range]; rfl)

/-- As linhas `lo … lo + len - 1`. Com muitas linhas, uma tarefa por coluna. -/
def DataFrame.takeRange {σ : Schema} (df : DataFrame σ) (lo len : Nat) (h : lo + len ≤ df.nrows) : DataFrame σ :=
  { nrows := len, cols := df.cols.range lo len h df.small (65536 ≤ len), small := by have := df.small; omega }

/-- **`takeRange` tem as linhas da faixa.** -/
theorem DataFrame.toRows_takeRange {σ : Schema} (df : DataFrame σ) (lo len : Nat) (h : lo + len ≤ df.nrows) :
    (df.takeRange lo len h).toRows = (df.toRows.drop lo).take len := by
  apply List.ext_getElem
  · simp [length_toRows, takeRange]; omega
  · intro i h1 h2
    simp only [toRows, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    exact Cols.row_range ..

end Tabulean
