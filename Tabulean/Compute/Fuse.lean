import Tabulean.Compute.VecOps
import Tabulean.Compute.FloatDecode

/-! # Duas contas de `float64` num laço só

Em `a - b * 0.5`, avaliar um nó de cada vez grava uma coluna com `b * 0.5` e a lê de volta: uma passagem a mais pela memória, e duas conversões
a mais entre bits e `Float` por linha. `FOp` diz quais contas se juntam, e `FOp.fuse` faz as duas no mesmo laço, com o resultado do meio em
registrador. O resultado é o mesmo, bit a bit (`FOp.fuse_ok`), porque guardar um `Float` como bits e lê-lo de volta não o muda. -/

namespace Tabulean

namespace Fuse
variable {n : Nat}

/-- `g` de três operandos, num laço. Só com duas colunas ou mais entre os operandos: nos outros casos (`none`), a conta de dentro já dá um literal ou é feita à parte. -/
@[inline] def run3 (g : Float → Float → Float → Float) (h : n * 8 < USize.size) : (x a b : Opd .float64 n) → Option (Column .float64 n)
  | .win x qx hx, .win a qa ha, .win b qb hb =>
    let ox := USize.ofNat (8 * qx)
    let oa := USize.ofNat (8 * qa)
    let ob := USize.ofNat (8 * qb)
    some { data := Buf.ofFnIx (α := UInt64) n (fun k hk => (g (FloatDecode.decode (Buf.getOff x.data (8 * qx) ox rfl k (by omega)))
              (FloatDecode.decode (Buf.getOff a.data (8 * qa) oa rfl k (by omega))) (FloatDecode.decode (Buf.getOff b.data (8 * qb) ob rfl k (by omega)))).toBits) h
           valid := andValid h (winValid x.valid qx n hx) (andValid h (winValid a.valid qa n ha) (winValid b.valid qb n hb)) }
  | .win x qx hx, .win a qa ha, .lit (some b) =>
    let ox := USize.ofNat (8 * qx)
    let oa := USize.ofNat (8 * qa)
    some { data := Buf.ofFnIx (α := UInt64) n (fun k hk => (g (FloatDecode.decode (Buf.getOff x.data (8 * qx) ox rfl k (by omega)))
              (FloatDecode.decode (Buf.getOff a.data (8 * qa) oa rfl k (by omega))) b).toBits) h
           valid := andValid h (winValid x.valid qx n hx) (winValid a.valid qa n ha) }
  | .win x qx hx, .lit (some a), .win b qb hb =>
    let ox := USize.ofNat (8 * qx)
    let ob := USize.ofNat (8 * qb)
    some { data := Buf.ofFnIx (α := UInt64) n (fun k hk => (g (FloatDecode.decode (Buf.getOff x.data (8 * qx) ox rfl k (by omega)))
              a (FloatDecode.decode (Buf.getOff b.data (8 * qb) ob rfl k (by omega)))).toBits) h
           valid := andValid h (winValid x.valid qx n hx) (winValid b.valid qb n hb) }
  | .lit (some x), .win a qa ha, .win b qb hb =>
    let oa := USize.ofNat (8 * qa)
    let ob := USize.ofNat (8 * qb)
    some { data := Buf.ofFnIx (α := UInt64) n (fun k hk => (g x (FloatDecode.decode (Buf.getOff a.data (8 * qa) oa rfl k (by omega)))
              (FloatDecode.decode (Buf.getOff b.data (8 * qb) ob rfl k (by omega)))).toBits) h
           valid := andValid h (winValid a.valid qa n ha) (winValid b.valid qb n hb) }
  | _, _, _ => none

theorem load64 {N : Nat} (d : DType.Store .float64 N) (i : Fin N) : DType.load .float64 d i = Float.ofBits (Buf.get (α := UInt64) d i) := rfl

theorem run3_ok (g : Float → Float → Float → Float) (h : n * 8 < USize.size) (x a b : Opd .float64 n) (c : Column .float64 n)
    (e : run3 g h x a b = some c) (i : Fin n) :
    c.get i = (match x.get i, a.get i, b.get i with | some x, some a, some b => some (g x a b) | _, _, _ => none : Option Float) := by
  unfold run3 at e
  split at e
  · rename_i Nx x qx hx Na a qa ha Nb b qb hb
    cases e
    rw [Opd.get_win, Opd.get_win, Opd.get_win, Column.get_eq_vget]
    simp only [vget_andValid, load64]
    rw [Buf.ofFnIx_eq _ _ (fun i => (g (Float.ofBits (Buf.get (α := UInt64) x.data ⟨8 * qx + i.val, by omega⟩))
      (Float.ofBits (Buf.get (α := UInt64) a.data ⟨8 * qa + i.val, by omega⟩)) (Float.ofBits (Buf.get (α := UInt64) b.data ⟨8 * qb + i.val, by omega⟩))).toBits)
      (fun k hk => by simp only [Buf.getOff_eq, FloatDecode.decode_eq]), Buf.get_ofFn, Float.ofBits_toBits]
    cases vget (winValid x.valid qx n hx) i <;> cases vget (winValid a.valid qa n ha) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
  · rename_i Nx x qx hx Na a qa ha b
    cases e
    rw [Opd.get_win, Opd.get_win, Column.get_eq_vget]
    simp only [vget_andValid, load64, Opd.get]
    rw [Buf.ofFnIx_eq _ _ (fun i => (g (Float.ofBits (Buf.get (α := UInt64) x.data ⟨8 * qx + i.val, by omega⟩))
      (Float.ofBits (Buf.get (α := UInt64) a.data ⟨8 * qa + i.val, by omega⟩)) b).toBits)
      (fun k hk => by simp only [Buf.getOff_eq, FloatDecode.decode_eq]), Buf.get_ofFn, Float.ofBits_toBits]
    cases vget (winValid x.valid qx n hx) i <;> cases vget (winValid a.valid qa n ha) i <;> rfl
  · rename_i Nx x qx hx a Nb b qb hb
    cases e
    rw [Opd.get_win, Opd.get_win, Column.get_eq_vget]
    simp only [vget_andValid, load64, Opd.get]
    rw [Buf.ofFnIx_eq _ _ (fun i => (g (Float.ofBits (Buf.get (α := UInt64) x.data ⟨8 * qx + i.val, by omega⟩))
      a (Float.ofBits (Buf.get (α := UInt64) b.data ⟨8 * qb + i.val, by omega⟩))).toBits)
      (fun k hk => by simp only [Buf.getOff_eq, FloatDecode.decode_eq]), Buf.get_ofFn, Float.ofBits_toBits]
    cases vget (winValid x.valid qx n hx) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
  · rename_i x Na a qa ha Nb b qb hb
    cases e
    rw [Opd.get_win, Opd.get_win, Column.get_eq_vget]
    simp only [vget_andValid, load64, Opd.get]
    rw [Buf.ofFnIx_eq _ _ (fun i => (g x (Float.ofBits (Buf.get (α := UInt64) a.data ⟨8 * qa + i.val, by omega⟩))
      (Float.ofBits (Buf.get (α := UInt64) b.data ⟨8 * qb + i.val, by omega⟩))).toBits)
      (fun k hk => by simp only [Buf.getOff_eq, FloatDecode.decode_eq]), Buf.get_ofFn, Float.ofBits_toBits]
    cases vget (winValid a.valid qa n ha) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
  · cases e

/-- `x ∘ (a • b)`. -/
def right {f g : Float → Float → Option Float} (p : FOp f) (q : FOp g) (h : n * 8 < USize.size) (x a b : Opd .float64 n) : Option (Column .float64 n) :=
  match p, q with
  | .add, .add => run3 (fun x a b => x + (a + b)) h x a b
  | .add, .sub => run3 (fun x a b => x + (a - b)) h x a b
  | .add, .mul => run3 (fun x a b => x + a * b) h x a b
  | .sub, .add => run3 (fun x a b => x - (a + b)) h x a b
  | .sub, .sub => run3 (fun x a b => x - (a - b)) h x a b
  | .sub, .mul => run3 (fun x a b => x - a * b) h x a b
  | .mul, .add => run3 (fun x a b => x * (a + b)) h x a b
  | .mul, .sub => run3 (fun x a b => x * (a - b)) h x a b
  | .mul, .mul => run3 (fun x a b => x * (a * b)) h x a b

/-- `(a • b) ∘ x`. -/
def left {f g : Float → Float → Option Float} (p : FOp f) (q : FOp g) (h : n * 8 < USize.size) (x a b : Opd .float64 n) : Option (Column .float64 n) :=
  match p, q with
  | .add, .add => run3 (fun x a b => (a + b) + x) h x a b
  | .add, .sub => run3 (fun x a b => (a - b) + x) h x a b
  | .add, .mul => run3 (fun x a b => a * b + x) h x a b
  | .sub, .add => run3 (fun x a b => (a + b) - x) h x a b
  | .sub, .sub => run3 (fun x a b => (a - b) - x) h x a b
  | .sub, .mul => run3 (fun x a b => a * b - x) h x a b
  | .mul, .add => run3 (fun x a b => (a + b) * x) h x a b
  | .mul, .sub => run3 (fun x a b => (a - b) * x) h x a b
  | .mul, .mul => run3 (fun x a b => a * b * x) h x a b

/-- Conta com nulo se um dos lados for nulo. -/
def l2 (f : Float → Float → Option Float) : Option Float → Option Float → Option Float
  | some x, some y => f x y
  | _, _ => none

theorem right_ok {f g : Float → Float → Option Float} (p : FOp f) (q : FOp g) (h : n * 8 < USize.size) (x a b : Opd .float64 n)
    (c : Column .float64 n) (e : right p q h x a b = some c) (i : Fin n) : c.get i = l2 f (x.get i) (l2 g (a.get i) (b.get i)) := by
  cases p <;> cases q <;>
    (simp only [right] at e
     refine (run3_ok _ h x a b c e i).trans ?_
     generalize (x.get i : Option Float) = x; generalize (a.get i : Option Float) = a; generalize (b.get i : Option Float) = b
     cases x <;> cases a <;> cases b <;> rfl)

theorem left_ok {f g : Float → Float → Option Float} (p : FOp f) (q : FOp g) (h : n * 8 < USize.size) (x a b : Opd .float64 n)
    (c : Column .float64 n) (e : left p q h x a b = some c) (i : Fin n) : c.get i = l2 f (l2 g (a.get i) (b.get i)) (x.get i) := by
  cases p <;> cases q <;>
    (simp only [left] at e
     refine (run3_ok _ h x a b c e i).trans ?_
     generalize (x.get i : Option Float) = x; generalize (a.get i : Option Float) = a; generalize (b.get i : Option Float) = b
     cases x <;> cases a <;> cases b <;> rfl)

end Fuse

/-- Resultado de um nó, talvez por calcular: uma conta de `float64` espera para ver se o nó de cima se junta a ela. -/
inductive Pend : DType → Nat → Type where
  | done {t : DType} {n : Nat} (a : Opd t n) : Pend t n
  | bin {n : Nat} {f : Float → Float → Option Float} (K : Kern2 (t := .float64) (u := .float64) (v := .float64) f) (p : FOp f)
      (a b : Opd .float64 n) : Pend .float64 n

namespace Pend
variable {t u v : DType} {n : Nat}

def get : Pend t n → Fin n → Option t.Val
  | .done a, i => a.get i
  | .bin (f := f) _ _ a b, i => Fuse.l2 f (a.get i) (b.get i)

/-- O resultado, calculado. -/
def force (h : n * 8 < USize.size) : Pend t n → Opd t n
  | .done a => a
  | .bin K _ a b => .col (K.run h a b)

theorem get_run (h : n * 8 < USize.size) {f : Float → Float → Option Float} (K : Kern2 (t := .float64) (u := .float64) (v := .float64) f)
    (a b : Opd .float64 n) (i : Fin n) : (Opd.col (K.run h a b)).get i = Fuse.l2 f (a.get i) (b.get i) := by
  refine (Opd.get_col _ i).trans ((K.ok h a b i).trans ?_)
  generalize (a.get i : Option Float) = x; generalize (b.get i : Option Float) = y
  cases x <;> cases y <;> rfl

theorem get_force (h : n * 8 < USize.size) (a : Pend t n) (i : Fin n) : (a.force h).get i = a.get i := by
  cases a with
  | done a => rfl
  | bin K p a b => exact get_run h K a b i

/-- Uma conta de `float64` sobre resultados talvez pendentes: junta-se à da direita, ou à da esquerda, ou fica ela mesma pendente. -/
def join (h : n * 8 < USize.size) {f : Float → Float → Option Float} (K : Kern2 (t := .float64) (u := .float64) (v := .float64) f) (p : FOp f)
    (a b : Pend .float64 n) : Pend .float64 n :=
  match b with
  | .bin K' q c d =>
    let x := a.force h
    match Fuse.right p q h x c d with
    | some r => .done (.col r)
    | none => .bin K p x (.col (K'.run h c d))
  | .done b => match a with
    | .bin K' q c d => match Fuse.left p q h b c d with
      | some r => .done (.col r)
      | none => .bin K p (.col (K'.run h c d)) b
    | .done a => .bin K p a b

theorem get_join (h : n * 8 < USize.size) {f : Float → Float → Option Float} (K : Kern2 (t := .float64) (u := .float64) (v := .float64) f)
    (p : FOp f) (a b : Pend .float64 n) (i : Fin n) : (join h K p a b).get i = Fuse.l2 f (a.get i) (b.get i) := by
  unfold join
  split
  · rename_i K' q c d
    simp only
    split
    · rename_i r e
      refine (Opd.get_col r i).trans ((Fuse.right_ok p q h _ c d r e i).trans ?_)
      rw [get_force]; rfl
    · show Fuse.l2 f ((a.force h).get i) ((Opd.col (K'.run h c d)).get i) = _
      rw [get_force, get_run]; rfl
  · split
    · rename_i K' q c d
      split
      · rename_i r e
        exact (Opd.get_col r i).trans (Fuse.left_ok p q h _ c d r e i)
      · show Fuse.l2 f ((Opd.col (K'.run h c d)).get i) _ = _
        rw [get_run]; rfl
    · rfl

def joinT (h : n * 8 < USize.size) : {t u v : DType} → {f : t.Val → u.Val → Option v.Val} → FOpT f → Kern2 f → Pend t n → Pend u n → Pend v n
  | .float64, .float64, .float64, _, .mk p, K, a, b => join h K p a b

/-- `f` sobre dois resultados. Só as contas com etiqueta (`Kern2.fop`) ficam pendentes. -/
def zip (h : n * 8 < USize.size) {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) (a : Pend t n) (b : Pend u n) : Pend v n :=
  match K.fop with
  | none => .done (.col (K.run h (a.force h) (b.force h)))
  | some g => joinT h g K a b

theorem get_zip (h : n * 8 < USize.size) {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) (a : Pend t n) (b : Pend u n) (i : Fin n) :
    (zip h K a b).get i = match a.get i, b.get i with | some x, some y => f x y | _, _ => none := by
  unfold zip
  split
  · refine (Opd.get_col _ i).trans ((K.ok h _ _ i).trans ?_); simp only [get_force]
    cases a.get i <;> cases b.get i <;> rfl
  · rename_i g _
    cases g with
    | mk p =>
      refine (get_join h K p a b i).trans ?_
      generalize (a.get i : Option Float) = x; generalize (b.get i : Option Float) = y
      cases x <;> cases y <;> rfl

end Pend
end Tabulean
