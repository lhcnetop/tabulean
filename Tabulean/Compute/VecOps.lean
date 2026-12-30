import Tabulean.Proof.FloatKey
import Tabulean.Compute.Blocks
import Tabulean.Compute.BitLoop
import Tabulean.Compute.BufIx

/-! # Operações sobre colunas inteiras

Cada operação elemento a elemento das expressões tem aqui uma versão por coluna: um laço
especializado no tipo e na função, que lê e escreve os buffers sem `Option` nem valores em caixa.
Os nulos são tratados à parte, um byte do bitmap (8 linhas) por vez.

* `Kern1 f` e `Kern2 f`: versões por coluna de `f`, com a prova de que dão `f` em cada linha;
* `kandCol`, `korCol`, `isNullCol`: lógica de Kleene sobre bitmaps;
* `pickCol`: escolhe entre duas colunas por uma máscara (`when/then/otherwise`, `fill_null`).

O valor guardado numa linha nula é qualquer: só o bitmap de validade conta. -/

namespace Tabulean

/-! ## Bits de um byte -/

theorem bit8_and (x y : UInt8) (r : Nat) (hr : r < 8) : bit8 (x &&& y) r = (bit8 x r && bit8 y r) := by
  simp [Cat.bit8_eq _ _ hr]

theorem bit8_or (x y : UInt8) (r : Nat) (hr : r < 8) : bit8 (x ||| y) r = (bit8 x r || bit8 y r) := by
  simp [Cat.bit8_eq _ _ hr]

theorem bit8_not (x : UInt8) (r : Nat) (hr : r < 8) : bit8 (~~~x) r = !bit8 x r := by
  simp [Cat.bit8_eq _ _ hr, hr]

namespace Bitmap
variable {n : Nat}

/-- Bitmap a partir dos bytes. -/
@[inline] def ofBytes (n : Nat) (h : n * 8 < USize.size) (g : Fin ((n + 7) / 8) → UInt8) : Bitmap n :=
  Buf.ofFn ((n + 7) / 8) g (by show (n + 7) / 8 * 1 < USize.size; omega)

/-- O byte da linha `i`. -/
@[inline] def byteOf (i : Fin n) : Fin ((n + 7) / 8) := ⟨i.val / 8, by omega⟩

theorem get_eq (b : Bitmap n) (i : Fin n) : b.get i = bit8 (Buf.get b (byteOf i)) (i.val % 8) := rfl

theorem get_ofBytes (h : n * 8 < USize.size) (g : Fin ((n + 7) / 8) → UInt8) (i : Fin n) :
    (ofBytes n h g).get i = bit8 (g (byteOf i)) (i.val % 8) := by
  rw [get_eq, ofBytes, Buf.get_ofFn]

theorem mod8 (i : Nat) : i % 8 < 8 := Nat.mod_lt _ (by decide)

end Bitmap

/-- O "e" de dois bitmaps, um byte por vez, com o contador do próprio laço. -/
def Bitmap.and {n : Nat} (a b : Bitmap n) : Bitmap n :=
  Buf.ofFnIx _ (fun k hk => a.getOff 0 0 rfl k (by omega) &&& b.getOff 0 0 rfl k (by omega)) (a.size_eq ▸ a.lt_usize)

theorem Bitmap.get_and {n : Nat} (a b : Bitmap n) (i : Fin n) : (a.and b).get i = (a.get i && b.get i) := by
  unfold Bitmap.and
  rw [get_eq, Buf.ofFnIx_eq _ _ (fun q => Buf.get a q &&& Buf.get b q) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]), Buf.get_ofFn,
    bit8_and _ _ _ (mod8 _)]; rfl

/-- Bits de validade: linhas válidas nas duas colunas. -/
@[inline] def andValid {n : Nat} (_ : n * 8 < USize.size) : Option (Bitmap n) → Option (Bitmap n) → Option (Bitmap n)
  | none, v => v
  | v, none => v
  | some a, some b => some (a.and b)

/-- Validade como função: sem bitmap, todas as linhas valem. -/
@[inline] def vget {n : Nat} (v : Option (Bitmap n)) (i : Fin n) : Bool := match v with | none => true | some b => b.get i

theorem vget_andValid {n : Nat} (h : n * 8 < USize.size) (a b : Option (Bitmap n)) (i : Fin n) :
    vget (andValid h a b) i = (vget a i && vget b i) := by
  cases a <;> cases b
  · rfl
  · rfl
  · exact (Bool.and_true _).symm
  · simp only [andValid, vget]
    exact Bitmap.get_and _ _ i

theorem Column.get_eq_vget {t : DType} {n : Nat} (c : Column t n) (i : Fin n) :
    c.get i = if vget c.valid i then some (t.load c.data i) else none := by
  cases c with
  | mk d v => cases v <;> rfl

/-! ## Operandos -/

/-- Bits de validade das linhas `8 * q … 8 * q + n - 1`. -/
def winValid {N : Nat} (v : Option (Bitmap N)) (q n : Nat) (h : 8 * q + n ≤ N) : Option (Bitmap n) :=
  if e : q = 0 ∧ n = N then e.2 ▸ v else v.map fun v => v.slice q n h

theorem vget_winValid {N : Nat} (v : Option (Bitmap N)) (q n : Nat) (h : 8 * q + n ≤ N) (i : Fin n) :
    vget (winValid v q n h) i = vget v ⟨8 * q + i.val, by omega⟩ := by
  unfold winValid
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    simp only [Nat.mul_zero, Nat.zero_add]
  · cases v with
    | none => rfl
    | some v => exact Bitmap.get_slice v q n h i

/-- Trecho de uma coluna ou literal. O trecho é lido direto da coluna, sem cópia, e o literal não vira
coluna. -/
inductive Opd (t : DType) (n : Nat) where
  /-- As linhas `8 * q … 8 * q + n - 1` de `c`. -/
  | win {N : Nat} (c : Column t N) (q : Nat) (h : 8 * q + n ≤ N)
  | lit (v : Option t.Val)

namespace Opd
variable {t : DType} {n : Nat}

/-- A coluna inteira. -/
@[inline] def col (c : Column t n) : Opd t n := .win c 0 (by omega)

def get : Opd t n → Fin n → Option t.Val
  | .win c q h => fun i => c.get ⟨8 * q + i.val, by omega⟩
  | .lit v => fun _ => v

@[simp] theorem get_col (c : Column t n) (i : Fin n) : (Opd.col c).get i = c.get i := by
  simp only [col, get, Nat.mul_zero, Nat.zero_add]

theorem get_win {N : Nat} (c : Column t N) (q : Nat) (h : 8 * q + n ≤ N) (i : Fin n) :
    (Opd.win c q h).get i =
      if vget (winValid c.valid q n h) i then some (t.load c.data ⟨8 * q + i.val, by omega⟩) else none := by
  rw [vget_winValid, ← Column.get_eq_vget]; rfl

/-- O trecho como coluna: cópia, a não ser que seja a coluna toda. -/
def winCol {N : Nat} (c : Column t N) (q : Nat) (h : 8 * q + n ≤ N) : Column t n :=
  if e : q = 0 ∧ n = N then e.2 ▸ c else c.slice q n h

theorem get_winCol {N : Nat} (c : Column t N) (q : Nat) (h : 8 * q + n ≤ N) (i : Fin n) :
    (winCol c q h).get i = (Opd.win c q h).get i := by
  unfold winCol
  split
  · rename_i e
    obtain ⟨rfl, rfl⟩ := e
    exact (get_col c i).symm
  · exact Column.get_slice c q n h i

/-- Coluna toda nula. -/
def nulls (t : DType) (n : Nat) (h : n * 8 < USize.size) : Column t n :=
  { data := t.build n (fun _ => default) h, valid := some (Bitmap.ofBytes n h fun _ => 0) }

theorem get_nulls (h : n * 8 < USize.size) (i : Fin n) : (nulls t n h).get i = none := by
  rw [Column.get_eq_vget]
  simp [nulls, vget, Bitmap.get_ofBytes, Cat.bit8_eq _ _ (Bitmap.mod8 _)]

def toCol (h : n * 8 < USize.size) : Opd t n → Column t n
  | .win c q h => winCol c q h
  | .lit none => nulls t n h
  | .lit (some x) => Column.ofFnDense n (fun _ => x) h

theorem get_toCol (h : n * 8 < USize.size) (a : Opd t n) (i : Fin n) : (a.toCol h).get i = a.get i := by
  match a with
  | .win c q h => exact get_winCol c q h i
  | .lit none => exact get_nulls h i
  | .lit (some x) => simp [toCol, get, t.canon_id]

end Opd

/-! ## Núcleos de uma função -/

/-- Funções que o motor de casos (`Guarantees/`) reconhece. `f` é uma função qualquer do Lean, que não se pode olhar por
dentro; a etiqueta diz qual é, e o tipo garante que não mente. Não muda a execução. -/
inductive Tag1 : {t u : DType} → (t.Val → Option u.Val) → Type where
  | isIn {t : DType} (vs : List t.Val) : Tag1 (t := t) (u := .bool) (fun x => some (vs.contains x))
  | isNaN : Tag1 (t := .float64) (u := .bool) (fun x => some (Float.isNaN x))
  | isNotNaN : Tag1 (t := .float64) (u := .bool) (fun x => some (!Float.isNaN x))
  | contains (p : String) : Tag1 (t := .utf8) (u := .bool) (fun x => some ((x : String).contains p))
  | startsWith (p : String) : Tag1 (t := .utf8) (u := .bool) (fun x => some ((x : String).startsWith p))
  | endsWith (p : String) : Tag1 (t := .utf8) (u := .bool) (fun x => some ((x : String).endsWith p))
  | lenChars : Tag1 (t := .utf8) (u := .int64) (fun x => some (Int64.ofNat (x : String).length))

/-- O mesmo para funções de dois operandos. `totalDays`: dias inteiros entre dois instantes, na direção do zero. -/
inductive Tag2 : {t u v : DType} → (t.Val → u.Val → Option v.Val) → Type where
  | add64 : Tag2 (t := .int64) (u := .int64) (v := .int64) (fun x y => some ((x : Int64) + y))
  | sub64 : Tag2 (t := .int64) (u := .int64) (v := .int64) (fun x y => some ((x : Int64) - y))
  | mul64 : Tag2 (t := .int64) (u := .int64) (v := .int64) (fun x y => some ((x : Int64) * y))
  | add32 : Tag2 (t := .int32) (u := .int32) (v := .int32) (fun x y => some ((x : Int32) + y))
  | sub32 : Tag2 (t := .int32) (u := .int32) (v := .int32) (fun x y => some ((x : Int32) - y))
  | mul32 : Tag2 (t := .int32) (u := .int32) (v := .int32) (fun x y => some ((x : Int32) * y))
  | totalDays : Tag2 (t := .timestamp) (u := .timestamp) (v := .int64)
      (fun x y => some (((x : Timestamp).micros - (y : Timestamp).micros) / 86400000000))

/-- As contas de `float64` que se juntam num laço só (`Compute/Fuse.lean`). O tipo garante que a etiqueta não mente. -/
inductive FOp : (Float → Float → Option Float) → Type where
  | add : FOp fun x y => some (x + y)
  | sub : FOp fun x y => some (x - y)
  | mul : FOp fun x y => some (x * y)

/-- `f` é uma conta de `FOp`, e os três tipos são `float64`. -/
inductive FOpT : {t u v : DType} → (t.Val → u.Val → Option v.Val) → Type where
  | mk {f : Float → Float → Option Float} (p : FOp f) : FOpT (t := .float64) (u := .float64) (v := .float64) f

/-- Versão por coluna de `f` (nulo ↦ nulo). -/
structure Kern1 {t u : DType} (f : t.Val → Option u.Val) where
  run : {n : Nat} → n * 8 < USize.size → Column t n → Column u n
  ok : ∀ {n : Nat} (h : n * 8 < USize.size) (c : Column t n) (i : Fin n), (run h c).get i = (c.get i).bind f
  /-- Que função é `f`, se ela é uma das conhecidas. -/
  tag : Option (Tag1 f) := none

/-- Versão por coluna de `f` com dois operandos (nulo se um deles for nulo). -/
structure Kern2 {t u v : DType} (f : t.Val → u.Val → Option v.Val) where
  run : {n : Nat} → n * 8 < USize.size → Opd t n → Opd u n → Column v n
  ok : ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n) (i : Fin n),
    (run h a b).get i = match a.get i, b.get i with | some x, some y => f x y | _, _ => none
  /-- Só os valores: a linha `i` de `a` com a linha `i - up` de `b`, lidas direto. `none`: use `run`. -/
  lag : {n : Nat} → n * 8 < USize.size → t.Store n → u.Store n → Nat → Option (v.Store n) := fun _ _ _ _ => none
  lagOk : ∀ {n : Nat} (h : n * 8 < USize.size) (a : t.Store n) (b : u.Store n) (up : Nat) (d : v.Store n), lag h a b up = some d →
    ∀ (i : Fin n) (_ : up ≤ i.val), f (t.load a i) (u.load b ⟨i.val - up, by omega⟩) = some (v.load d i) := by intro _ _ _ _ _ _ e; cases e
  /-- Que função é `f`, se ela é uma das conhecidas. -/
  tag : Option (Tag2 f) := none
  /-- `f` junta-se a outra conta de `float64` num laço só? Só muda o tempo. -/
  fop : Option (FOpT f) := none
  /-- Contra um valor fixo à direita, a conta sobre esta coluna ganha com blocos grandes, de `len` linhas? Só muda o tempo. -/
  wide : {n : Nat} → Column t n → (len : Nat) → Bool := fun _ _ => false

/-- Qualquer `f`, valor a valor. -/
def Kern1.slow {t u : DType} (f : t.Val → Option u.Val) : Kern1 f where
  run h c := Column.ofFn _ (fun i => (c.get i).bind f) h
  ok h c i := by rw [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id]; rfl

def Kern2.slow {t u v : DType} (f : t.Val → u.Val → Option v.Val) : Kern2 f where
  run h a b :=
    let fa := a.get
    let fb := b.get
    Column.ofFn _ (fun i => match fa i, fb i with | some x, some y => f x y | _, _ => none) h
  ok h a b i := by rw [Column.get_ofFn, show v.canon = id from funext v.canon_id, Option.map_id]; rfl

/-- Função total: um laço sobre os valores e o mesmo bitmap de nulos. -/
@[inline] def Kern1.total {t u : DType} (g : t.Val → u.Val) : Kern1 (t := t) (u := u) (fun x => some (g x)) where
  run h c := { data := u.buildIx _ (fun k hk => g (t.loadOff c.data 0 0 rfl k (by omega))) h, valid := c.valid }
  ok h c i := by
    rw [Column.get_eq_vget, Column.get_eq_vget]
    simp only
    rw [DType.load_buildIx (g := fun i => g (t.load c.data i)), u.canon_id]
    · cases vget c.valid i <;> rfl
    · intro k hk; simp only [DType.loadOff_eq, Nat.zero_add]

/-- Função de `Float` feita nos bits guardados (`w`), sem converter cada valor. -/
@[inline] def Kern1.bits64 (w : UInt64 → UInt64) (g : Float → Float) (e : ∀ b, Float.ofBits (w b) = g (Float.ofBits b)) :
    Kern1 (t := .float64) (u := .float64) (fun x => some (g x)) where
  run h c := { data := Buf.ofFnIx _ (fun k hk => w (Buf.getOff c.data 0 0 rfl k (by omega))) (by show _ * 8 < _; omega), valid := c.valid }
  ok h c i := by
    rw [Column.get_eq_vget, Column.get_eq_vget]
    simp only
    rw [Buf.ofFnIx_eq _ _ (fun i => w (Buf.get c.data i)) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add])]
    simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, Buf.get_ofFn, e]
    cases vget c.valid i <;> rfl

/-- `bits64` para `float32`. -/
@[inline] def Kern1.bits32 (w : UInt32 → UInt32) (g : Float32 → Float32) (e : ∀ b, Float32.ofBits (w b) = g (Float32.ofBits b)) :
    Kern1 (t := .float32) (u := .float32) (fun x => some (g x)) where
  run h c := { data := Buf.ofFnIx _ (fun k hk => w (Buf.getOff c.data 0 0 rfl k (by omega))) (by show _ * 4 < _; omega), valid := c.valid }
  ok h c i := by
    rw [Column.get_eq_vget, Column.get_eq_vget]
    simp only
    rw [Buf.ofFnIx_eq _ _ (fun i => w (Buf.get c.data i)) (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add])]
    simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, Buf.get_ofFn, e]
    cases vget c.valid i <;> rfl

/-- Função total de dois operandos: um laço por forma (coluna com coluna, coluna com literal, …). -/
@[inline] def Kern2.total {t u v : DType} (g : t.Val → u.Val → v.Val) :
    Kern2 (t := t) (u := u) (v := v) (fun x y => some (g x y)) where
  run {n} h a b := match a, b with
    | .win a qa ha, .win b qb hb =>
      let oa := USize.ofNat (8 * qa)
      let ob := USize.ofNat (8 * qb)
      { data := v.buildIx n (fun k hk => g (t.loadOff a.data (8 * qa) oa rfl k (by omega)) (u.loadOff b.data (8 * qb) ob rfl k (by omega))) h
        valid := andValid h (winValid a.valid qa n ha) (winValid b.valid qb n hb) }
    | .win a qa ha, .lit (some y) =>
      let oa := USize.ofNat (8 * qa)
      { data := v.buildIx n (fun k hk => g (t.loadOff a.data (8 * qa) oa rfl k (by omega)) y) h, valid := winValid a.valid qa n ha }
    | .lit (some x), .win b qb hb =>
      let ob := USize.ofNat (8 * qb)
      { data := v.buildIx n (fun k hk => g x (u.loadOff b.data (8 * qb) ob rfl k (by omega))) h, valid := winValid b.valid qb n hb }
    | .lit (some x), .lit (some y) => Column.ofFnDense _ (fun _ => g x y) h
    | .lit none, _ => Opd.nulls v _ h
    | _, .lit none => Opd.nulls v _ h
  ok {n} h a b i := by
    match a, b with
    | .win a qa ha, .win b qb hb =>
      rw [Opd.get_win, Opd.get_win, Column.get_eq_vget]
      simp only [vget_andValid]
      rw [DType.load_buildIx (g := fun i => g (t.load a.data ⟨8 * qa + i.val, by omega⟩) (u.load b.data ⟨8 * qb + i.val, by omega⟩)), v.canon_id]
      · cases vget (winValid a.valid qa n ha) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
      · intro k hk; simp only [DType.loadOff_eq]
    | .win a qa ha, .lit (some y) =>
      rw [Opd.get_win, Column.get_eq_vget]
      simp only [Opd.get]
      rw [DType.load_buildIx (g := fun i => g (t.load a.data ⟨8 * qa + i.val, by omega⟩) y), v.canon_id]
      · cases vget (winValid a.valid qa n ha) i <;> rfl
      · intro k hk; simp only [DType.loadOff_eq]
    | .lit (some x), .win b qb hb =>
      rw [Opd.get_win, Column.get_eq_vget]
      simp only [Opd.get]
      rw [DType.load_buildIx (g := fun i => g x (u.load b.data ⟨8 * qb + i.val, by omega⟩)), v.canon_id]
      · cases vget (winValid b.valid qb n hb) i <;> rfl
      · intro k hk; simp only [DType.loadOff_eq]
    | .lit (some x), .lit (some y) => simp [Opd.get, v.canon_id]
    | .lit none, _ => simp only [Opd.get, Opd.get_nulls]
    | .win a qa ha, .lit none => simp only [Opd.get, Opd.get_nulls]; cases a.get _ <;> rfl
    | .lit (some x), .lit none => simp only [Opd.get, Opd.get_nulls]
  lag {n} h a b up :=
    let uU := USize.ofNat (min up n)
    have hu : uU.toNat = min up n := toNat_ofNat_lt (by omega)
    some (v.buildIx n (fun k hk =>
      if hc : uU ≤ k then
        have e := USize.toNat_sub_of_le _ _ hc
        g (t.loadOff a 0 0 rfl k (by omega)) (u.loadOff b 0 0 rfl (k - uU) (by omega))
      else default) h)
  lagOk {n} h a b up d e i hi := by
    cases e
    have hu : (USize.ofNat (min up n)).toNat = min up n := toNat_ofNat_lt (by omega)
    rw [DType.load_buildIx (g := fun i => if hi : up ≤ i.val then g (t.load a i) (u.load b ⟨i.val - up, by omega⟩) else default), v.canon_id, dite_eq_left hi]
    intro k hk
    by_cases hc : USize.ofNat (min up n) ≤ k
    · have e := USize.toNat_sub_of_le _ _ hc
      have hc' := USize.le_iff_toNat_le.mp hc
      rw [dite_eq_left hc, dite_eq_left (show up ≤ k.toNat by omega)]
      simp only [DType.loadOff_eq, Nat.zero_add]
      congr 2; apply Fin.ext; show (k - USize.ofNat (min up n)).toNat = k.toNat - up; omega
    · have hc' : ¬ min up n ≤ k.toNat := fun x => hc (USize.le_iff_toNat_le.mpr (by rw [hu]; exact x))
      rw [dite_eq_right hc, dite_eq_right (show ¬ up ≤ k.toNat by omega)]

/-- Teste de dois operandos. Como `Kern2.total`, mas um trecho de coluna é copiado antes: no laço que monta o
bitmap, 8 linhas por vez, somar o começo do trecho a cada índice custa mais do que a cópia. -/
@[inline] def Kern2.test {t u : DType} (g : t.Val → u.Val → Bool) : Kern2 (t := t) (u := u) (v := .bool) (fun x y => some (g x y)) where
  run {n} h a b := match a, b with
    | .win a qa ha, .win b qb hb =>
      let a := Opd.winCol a qa ha
      let b := Opd.winCol b qb hb
      { data := Bitmap.ofFnB n (fun i => g (t.load a.data i) (u.load b.data i)) h, valid := andValid h a.valid b.valid }
    | .win a qa ha, .lit (some y) =>
      let a := Opd.winCol a qa ha
      { data := Bitmap.ofFnB n (fun i => g (t.load a.data i) y) h, valid := a.valid }
    | .lit (some x), .win b qb hb =>
      let b := Opd.winCol b qb hb
      { data := Bitmap.ofFnB n (fun i => g x (u.load b.data i)) h, valid := b.valid }
    | .lit (some x), .lit (some y) => Column.ofFnDense (t := .bool) _ (fun _ => g x y) h
    | .lit none, _ => Opd.nulls .bool _ h
    | _, .lit none => Opd.nulls .bool _ h
  ok {n} h a b i := by
    have key : ∀ (v : Option (Bitmap n)) (p : Fin n → Bool), (⟨Bitmap.ofFnB n p h, v⟩ : Column .bool n).get i =
        if vget v i then some (p i) else none := by
      intro v p
      rw [Column.get_eq_vget]
      show (if vget v i then some (Bitmap.get (Bitmap.ofFnB n p h) i) else none) = _
      rw [Bitmap.ofFnB_eq, Bitmap.get_ofFn]
    match a, b with
    | .win a qa ha, .win b qb hb =>
      refine (key _ _).trans ?_
      rw [← Opd.get_winCol a, ← Opd.get_winCol b, Column.get_eq_vget (Opd.winCol a qa ha), Column.get_eq_vget (Opd.winCol b qb hb), vget_andValid]
      cases vget (Opd.winCol a qa ha).valid i <;> cases vget (Opd.winCol b qb hb).valid i <;> rfl
    | .win a qa ha, .lit (some y) =>
      refine (key _ _).trans ?_
      rw [← Opd.get_winCol a, Column.get_eq_vget (Opd.winCol a qa ha)]
      cases vget (Opd.winCol a qa ha).valid i <;> rfl
    | .lit (some x), .win b qb hb =>
      refine (key _ _).trans ?_
      rw [← Opd.get_winCol b, Column.get_eq_vget (Opd.winCol b qb hb)]
      cases vget (Opd.winCol b qb hb).valid i <;> rfl
    | .lit (some x), .lit (some y) => simp [Opd.get, DType.canon_id]
    | .lit none, _ => simp only [Opd.get, Opd.get_nulls]
    | .win a qa ha, .lit none => simp only [Opd.get, Opd.get_nulls]; cases a.get _ <;> rfl
    | .lit (some x), .lit none => simp only [Opd.get, Opd.get_nulls]

/-- `f` com os operandos trocados. -/
def Kern2.flip {t u v : DType} {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) : Kern2 (fun y x => f x y) where
  run h a b := K.run h b a
  ok h a b i := by rw [K.ok]; cases a.get i <;> cases b.get i <;> rfl

/-- O mesmo núcleo, com a etiqueta. -/
@[inline] def Kern2.tagged {t u v : DType} {f : t.Val → u.Val → Option v.Val} (K : Kern2 f) (g : Tag2 f) : Kern2 f := { K with tag := some g }

/-- O mesmo núcleo, com a etiqueta. -/
@[inline] def Kern1.tagged {t u : DType} {f : t.Val → Option u.Val} (K : Kern1 f) (g : Tag1 f) : Kern1 f := { K with tag := some g }

/-- O mesmo núcleo, que se junta a outras contas de `float64`. -/
@[inline] def Kern2.fused {f : Float → Float → Option Float} (K : Kern2 (t := .float64) (u := .float64) (v := .float64) f) (p : FOp f) :
    Kern2 (t := .float64) (u := .float64) (v := .float64) f := { K with fop := some (.mk p) }

/-- O mesmo núcleo para uma função igual. -/
def Kern1.congr {t u : DType} {f g : t.Val → Option u.Val} (K : Kern1 f) (e : ∀ x, f x = g x) : Kern1 g where
  run h c := K.run h c
  ok h c i := by rw [K.ok, show f = g from funext e]

def Kern2.congr {t u v : DType} {f g : t.Val → u.Val → Option v.Val} (K : Kern2 f) (e : ∀ x y, f x y = g x y) : Kern2 g where
  run h a b := K.run h a b
  ok h a b i := by rw [K.ok, show f = g from funext fun x => funext (e x)]

/-- Função que pode falhar: `bad` diz onde o resultado é nulo, `g` dá o valor nas outras linhas. -/
@[inline] def Kern1.partial {t u : DType} (bad : t.Val → Bool) (g : t.Val → u.Val) :
    Kern1 (t := t) (u := u) (fun x => if bad x then none else some (g x)) where
  run h c :=
    { data := u.build _ (fun i => g (t.load c.data i)) h
      valid := match c.valid with
        | none => some (Bitmap.ofFn _ (fun i => !bad (t.load c.data i)) h)
        | some v => some (Bitmap.ofFn _ (fun i => v.get i && !bad (t.load c.data i)) h) }
  ok h c i := by
    obtain ⟨d, v⟩ := c
    cases v <;> simp only [Column.get, Bitmap.get_ofFn, DType.load_build, u.canon_id]
    · cases hb : bad (t.load d i) <;> simp [hb]
    · rename_i v
      cases hv : v.get i <;> cases hb : bad (t.load d i) <;> simp [hb]

/-! ## Colunas booleanas -/

section
variable {n : Nat}

/-- Negação: inverte os bits dos valores. -/
def notCol (h : n * 8 < USize.size) (c : Column .bool n) : Column .bool n :=
  { data := Bitmap.ofBytes n h (fun q => ~~~(Buf.get c.data q)), valid := c.valid }

theorem get_notCol (h : n * 8 < USize.size) (c : Column .bool n) (i : Fin n) :
    (notCol h c).get i = (c.get i).map (!·) := by
  rw [Column.get_eq_vget, Column.get_eq_vget]
  have : DType.load .bool (notCol h c).data i = !DType.load .bool c.data i := by
    show (Bitmap.ofBytes n h _).get i = !Bitmap.get c.data i
    rw [Bitmap.get_ofBytes, bit8_not _ _ (Bitmap.mod8 _), Bitmap.get_eq]
  rw [this]
  show (if vget c.valid i then _ else _) = _
  cases vget c.valid i <;> rfl

def Kern1.not : Kern1 (t := .bool) (u := .bool) (fun b => some (!b)) where
  run h c := notCol h c
  ok h c i := by rw [get_notCol]; cases c.get i <;> rfl

/-- Comparação negada. -/
def Kern2.not {t u : DType} {p : t.Val → u.Val → Bool} (K : Kern2 (t := t) (u := u) (v := .bool) fun x y => some (p x y)) :
    Kern2 (t := t) (u := u) (v := .bool) fun x y => some (!p x y) where
  run h a b := notCol h (K.run h a b)
  ok h a b i := by rw [get_notCol, K.ok]; cases a.get i <;> cases b.get i <;> rfl

/-- Byte de validade. -/
@[inline] def vbyte (v : Option (Bitmap n)) (q : Fin ((n + 7) / 8)) : UInt8 := match v with | none => 0xFF | some b => Buf.get b q

theorem bit8_vbyte (v : Option (Bitmap n)) (i : Fin n) : bit8 (vbyte v (Bitmap.byteOf i)) (i.val % 8) = vget v i := by
  cases v with
  | none =>
    have : ∀ r : Fin 8, bit8 0xFF r.val = true := by decide
    exact this ⟨i.val % 8, Bitmap.mod8 _⟩
  | some b => rfl

/-- `isNull`: os bits de validade invertidos. -/
def isNullCol {t : DType} (h : n * 8 < USize.size) (c : Column t n) : Column .bool n :=
  { data := match c.valid with
      | none => Bitmap.ofBytes n h fun _ => 0
      | some b => Bitmap.ofBytes n h fun q => ~~~(Buf.get b q)
    valid := none }

theorem get_isNullCol {t : DType} (h : n * 8 < USize.size) (c : Column t n) (i : Fin n) :
    (isNullCol h c).get i = some (c.get i).isNone := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none =>
    show some (Bitmap.get (Bitmap.ofBytes n h _) i) = _
    rw [Bitmap.get_ofBytes]; simp [Cat.bit8_eq _ _ (Bitmap.mod8 _), Column.get]
  | some b =>
    show some (Bitmap.get (Bitmap.ofBytes n h _) i) = _
    rw [Bitmap.get_ofBytes, bit8_not _ _ (Bitmap.mod8 _), ← Bitmap.get_eq]
    simp only [Column.get]; cases b.get i <;> rfl

/-- E de Kleene por bytes: verdadeiro se os dois são verdadeiros, falso se um deles é falso. -/
def kandCol (h : n * 8 < USize.size) (a b : Column .bool n) : Column .bool n :=
  match a.valid, b.valid with
  | none, none => { data := Bitmap.ofBytes n h (fun q => Buf.get a.data q &&& Buf.get b.data q), valid := none }
  | va, vb =>
    { data := Bitmap.ofBytes n h (fun q => Buf.get a.data q &&& Buf.get b.data q)
      valid := some (Bitmap.ofBytes n h fun q =>
        (vbyte va q &&& vbyte vb q) ||| (vbyte va q &&& ~~~(Buf.get a.data q)) ||| (vbyte vb q &&& ~~~(Buf.get b.data q))) }

/-- OU de Kleene por bytes. -/
def korCol (h : n * 8 < USize.size) (a b : Column .bool n) : Column .bool n :=
  match a.valid, b.valid with
  | none, none => { data := Bitmap.ofBytes n h (fun q => Buf.get a.data q ||| Buf.get b.data q), valid := none }
  | va, vb =>
    { data := Bitmap.ofBytes n h (fun q => (vbyte va q &&& Buf.get a.data q) ||| (vbyte vb q &&& Buf.get b.data q))
      valid := some (Bitmap.ofBytes n h fun q =>
        (vbyte va q &&& vbyte vb q) ||| (vbyte va q &&& Buf.get a.data q) ||| (vbyte vb q &&& Buf.get b.data q)) }

/-- `get` de uma coluna booleana por dois bits: validade e valor. -/
theorem get_bool (c : Column .bool n) (i : Fin n) :
    c.get i = if vget c.valid i then some (Bitmap.get c.data i) else none := Column.get_eq_vget c i

theorem get_kandCol (h : n * 8 < USize.size) (a b : Column .bool n) (i : Fin n) :
    (kandCol h a b).get i = match a.get i, b.get i with
      | some false, _ => some false | _, some false => some false | some true, some true => some true | _, _ => none := by
  have hr := Bitmap.mod8 i.val
  obtain ⟨da, va⟩ := a
  obtain ⟨db, vb⟩ := b
  have gen : ∀ va vb : Option (Bitmap n),
      (if bit8 ((vbyte va (Bitmap.byteOf i) &&& vbyte vb (Bitmap.byteOf i)) |||
          (vbyte va (Bitmap.byteOf i) &&& ~~~(Buf.get da (Bitmap.byteOf i))) |||
          (vbyte vb (Bitmap.byteOf i) &&& ~~~(Buf.get db (Bitmap.byteOf i)))) (i.val % 8)
        then some (bit8 (Buf.get da (Bitmap.byteOf i) &&& Buf.get db (Bitmap.byteOf i)) (i.val % 8)) else none) =
      match (if vget va i then some (Bitmap.get da i) else none), (if vget vb i then some (Bitmap.get db i) else none) with
        | some false, _ => some false | _, some false => some false | some true, some true => some true | _, _ => none := by
    intro va vb
    simp only [bit8_or _ _ _ hr, bit8_and _ _ _ hr, bit8_not _ _ hr, bit8_vbyte, ← Bitmap.get_eq]
    cases vget va i <;> cases vget vb i <;> cases Bitmap.get da i <;> cases Bitmap.get db i <;> rfl
  rw [get_bool, get_bool, get_bool]
  refine Eq.trans ?_ (gen va vb)
  cases va <;> cases vb <;> simp only [kandCol, vget, Bitmap.get_ofBytes]
  · have := bit8_vbyte (none : Option (Bitmap n)) i
    simp only [bit8_or _ _ _ hr, bit8_and _ _ _ hr, this, vget]; simp

theorem get_korCol (h : n * 8 < USize.size) (a b : Column .bool n) (i : Fin n) :
    (korCol h a b).get i = match a.get i, b.get i with
      | some true, _ => some true | _, some true => some true | some false, some false => some false | _, _ => none := by
  have hr := Bitmap.mod8 i.val
  obtain ⟨da, va⟩ := a
  obtain ⟨db, vb⟩ := b
  have gen : ∀ va vb : Option (Bitmap n),
      (if bit8 ((vbyte va (Bitmap.byteOf i) &&& vbyte vb (Bitmap.byteOf i)) |||
          (vbyte va (Bitmap.byteOf i) &&& Buf.get da (Bitmap.byteOf i)) |||
          (vbyte vb (Bitmap.byteOf i) &&& Buf.get db (Bitmap.byteOf i))) (i.val % 8)
        then some (bit8 ((vbyte va (Bitmap.byteOf i) &&& Buf.get da (Bitmap.byteOf i)) |||
          (vbyte vb (Bitmap.byteOf i) &&& Buf.get db (Bitmap.byteOf i))) (i.val % 8)) else none) =
      match (if vget va i then some (Bitmap.get da i) else none), (if vget vb i then some (Bitmap.get db i) else none) with
        | some true, _ => some true | _, some true => some true | some false, some false => some false | _, _ => none := by
    intro va vb
    simp only [bit8_or _ _ _ hr, bit8_and _ _ _ hr, bit8_vbyte, ← Bitmap.get_eq]
    cases vget va i <;> cases vget vb i <;> cases Bitmap.get da i <;> cases Bitmap.get db i <;> rfl
  rw [get_bool, get_bool, get_bool]
  refine Eq.trans ?_ (gen va vb)
  cases va <;> cases vb <;> simp only [korCol, vget, Bitmap.get_ofBytes]
  · have := bit8_vbyte (none : Option (Bitmap n)) i
    simp only [bit8_or _ _ _ hr, bit8_and _ _ _ hr, this, vget]; simp

/-! ## Escolha por máscara -/

/-- Linhas em que a coluna é `true` (nulo conta como falso). -/
def trueBits (h : n * 8 < USize.size) (c : Column .bool n) : Bitmap n :=
  match c.valid with
  | none => c.data
  | some v => Bitmap.ofBytes n h fun q => Buf.get v q &&& Buf.get c.data q

theorem get_trueBits (h : n * 8 < USize.size) (c : Column .bool n) (i : Fin n) :
    (trueBits h c).get i = (c.get i == some true) := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none => show Bitmap.get d i = (some (Bitmap.get d i) == some true); cases Bitmap.get d i <;> rfl
  | some v =>
    show (Bitmap.ofBytes n h _).get i = _
    rw [Bitmap.get_ofBytes, bit8_and _ _ _ (Bitmap.mod8 _), ← Bitmap.get_eq, ← Bitmap.get_eq, get_bool]
    have : ∀ a b : Bool, (a && b) = ((if a then some b else none) == some true) := by decide
    exact this _ _

@[inline] def pickData (t : DType) (h : n * 8 < USize.size) (m : Bitmap n) (a b : t.Store n) : t.Store n :=
  go t.layout a b
where
  go : (l : Layout) → l.Store n → l.Store n → l.Store n
  | .bit, a, b => Bitmap.ofFn n (fun i => if m.get i then Bitmap.get a i else Bitmap.get b i) h
  | .w8, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (by show _ * 1 < _; omega)
  | .w16, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (by show _ * 2 < _; omega)
  | .w32, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (by show _ * 4 < _; omega)
  | .w64, a, b => Buf.ofFn n (fun i => if m.get i then Buf.get a i else Buf.get b i) (by show _ * 8 < _; omega)
  | .str, a, b => StrBuf.build n (fun i => if m.get i then StrBuf.load a i else StrBuf.load b i) h

theorem load_pickData (t : DType) (h : n * 8 < USize.size) (m : Bitmap n) (a b : t.Store n) (i : Fin n) :
    t.load (pickData t h m a b) i = if m.get i then t.load a i else t.load b i := by
  have go : ∀ (l : Layout) (a b : l.Store n), l.load (pickData.go h m l a b) i = if m.get i then l.load a i else l.load b i := fun l a b => by
    cases l
    case bit => exact Bitmap.get_ofFn _ _ h _
    case w8 => exact Buf.get_ofFn _ _ (by show _ * 1 < _; omega) _
    case w16 => exact Buf.get_ofFn _ _ (by show _ * 2 < _; omega) _
    case w32 => exact Buf.get_ofFn _ _ (by show _ * 4 < _; omega) _
    case w64 => exact Buf.get_ofFn _ _ (by show _ * 8 < _; omega) _
    case str => exact StrBuf.load_build _ _ h _
  rw [DType.load_eq, DType.load_eq, DType.load_eq, pickData, go]; split <;> rfl

/-- `a` onde a máscara vale, `b` no resto: um laço por forma. -/
def pickCol (h : n * 8 < USize.size) (m : Bitmap n) {t : DType} (a b : Column t n) : Column t n :=
  ⟨pickData t h m a.data b.data, vs a.valid b.valid⟩
where
  vs : Option (Bitmap n) → Option (Bitmap n) → Option (Bitmap n)
    | none, none => none
    | va, vb => some (Bitmap.ofBytes n h fun q => (Buf.get m q &&& vbyte va q) ||| (~~~(Buf.get m q) &&& vbyte vb q))

theorem vget_vs (h : n * 8 < USize.size) (m : Bitmap n) (va vb : Option (Bitmap n)) (i : Fin n) :
    vget (pickCol.vs h m va vb) i = if m.get i then vget va i else vget vb i := by
  have hr := Bitmap.mod8 i.val
  have gen : ∀ va vb : Option (Bitmap n),
      vget (some (Bitmap.ofBytes n h fun q => (Buf.get m q &&& vbyte va q) ||| (~~~(Buf.get m q) &&& vbyte vb q))) i =
        if m.get i then vget va i else vget vb i := by
    intro va vb
    simp only [vget, Bitmap.get_ofBytes, bit8_or _ _ _ hr, bit8_and _ _ _ hr, bit8_not _ _ hr, bit8_vbyte, ← Bitmap.get_eq]
    cases m.get i <;> simp [vget]
  cases va <;> cases vb
  · simp [pickCol.vs, vget]
  all_goals exact gen _ _

theorem get_pickCol (h : n * 8 < USize.size) (m : Bitmap n) {t : DType} (a b : Column t n) (i : Fin n) :
    (pickCol h m a b).get i = if m.get i then a.get i else b.get i := by
  rw [Column.get_eq_vget, Column.get_eq_vget, Column.get_eq_vget]
  simp only [pickCol, vget_vs, load_pickData]
  cases m.get i <;> rfl

end
end Tabulean
