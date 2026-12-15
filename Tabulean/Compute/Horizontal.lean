import Tabulean.Compute.VecOps

/-! # Duas colunas em que o nulo não apaga o resultado

`KernOpt f` é a versão por coluna de uma `f` que recebe os dois valores com os nulos. `KernOpt.pick g` é a de `pickOpt g`: `g x y`
quando há os dois, o que houver quando falta um, e nulo só quando faltam os dois. É o nulo de `min_horizontal` e `max_horizontal` no
polars. -/

namespace Tabulean

/-- Versão por coluna de `f`, que também recebe os nulos. -/
structure KernOpt {t u v : DType} (f : Option t.Val → Option u.Val → Option v.Val) where
  run : {n : Nat} → n * 8 < USize.size → Opd t n → Opd u n → Column v n
  ok : ∀ {n : Nat} (h : n * 8 < USize.size) (a : Opd t n) (b : Opd u n) (i : Fin n), (run h a b).get i = f (a.get i) (b.get i)

/-- O mesmo núcleo para uma função igual. -/
def KernOpt.congr {t u v : DType} {f g : Option t.Val → Option u.Val → Option v.Val} (K : KernOpt f) (e : ∀ x y, f x y = g x y) : KernOpt g where
  run h a b := K.run h a b
  ok h a b i := by rw [K.ok, e]

/-! Escolha sem desvio: em dados sem ordem, o processador erra metade dos desvios de um mínimo. -/

@[inline] def selI64 (c : Bool) (x y : Int64) : Int64 := y ^^^ ((x ^^^ y) &&& (-c.toInt64))
@[inline] def selI32 (c : Bool) (x y : Int32) : Int32 := y ^^^ ((x ^^^ y) &&& (-c.toInt32))

theorem selI64_eq (c : Bool) (x y : Int64) : selI64 c x y = if c then x else y := by
  unfold selI64
  cases c
  · rw [show -(false.toInt64) = 0 by decide]; simp
  · rw [show -(true.toInt64) = -1 by decide, Int64.and_neg_one, Int64.xor_comm x y, ← Int64.xor_assoc, Int64.xor_self, Int64.zero_xor]; rfl

theorem selI32_eq (c : Bool) (x y : Int32) : selI32 c x y = if c then x else y := by
  unfold selI32
  cases c
  · rw [show -(false.toInt32) = 0 by decide]; simp
  · rw [show -(true.toInt32) = -1 by decide, Int32.and_neg_one, Int32.xor_comm x y, ← Int32.xor_assoc, Int32.xor_self, Int32.zero_xor]; rfl

/-- `g x y` com os dois valores; com um só, ele. -/
@[inline] def pickOpt {α : Type} (g : α → α → α) : Option α → Option α → Option α
  | some x, some y => some (g x y)
  | some x, none => some x
  | none, y => y

/-- Linhas válidas em alguma das duas colunas. -/
@[inline] def orValid {n : Nat} (h : n * 8 < USize.size) : Option (Bitmap n) → Option (Bitmap n) → Option (Bitmap n)
  | some a, some b => some (Bitmap.ofBytes n h fun q => Buf.get a q ||| Buf.get b q)
  | _, _ => none

theorem vget_orValid {n : Nat} (h : n * 8 < USize.size) (a b : Option (Bitmap n)) (i : Fin n) : vget (orValid h a b) i = (vget a i || vget b i) := by
  cases a <;> cases b
  · rfl
  · rfl
  · exact (Bool.or_true _).symm
  · simp only [orValid, vget]
    rw [Bitmap.get_ofBytes, bit8_or _ _ _ (Bitmap.mod8 _)]; rfl

/-- O kernel de `pickOpt g`. Sem nulos é o laço de `Kern2.total`; com nulos, cada linha olha os dois bits de validade. -/
@[inline] def KernOpt.pick {t : DType} (g : t.Val → t.Val → t.Val) : KernOpt (t := t) (u := t) (v := t) (pickOpt g) where
  run {n} h a b :=
    let K := Kern2.total (t := t) (u := t) (v := t) g
    match a, b with
    | .win a qa ha, .win b qb hb =>
      let va := winValid a.valid qa n ha
      let vb := winValid b.valid qb n hb
      if va.isNone && vb.isNone then K.run h (.win a qa ha) (.win b qb hb)
      else
        let oa := USize.ofNat (8 * qa)
        let ob := USize.ofNat (8 * qb)
        { data := t.buildIx n (fun k hk =>
            let x := t.loadOff a.data (8 * qa) oa rfl k (by omega)
            let y := t.loadOff b.data (8 * qb) ob rfl k (by omega)
            if vget vb ⟨k.toNat, hk⟩ then if vget va ⟨k.toNat, hk⟩ then g x y else y else x) h
          valid := orValid h va vb }
    | .win a qa ha, .lit (some y) =>
      let va := winValid a.valid qa n ha
      if va.isNone then K.run h (.win a qa ha) (.lit (some y))
      else
        let oa := USize.ofNat (8 * qa)
        { data := t.buildIx n (fun k hk =>
            let x := t.loadOff a.data (8 * qa) oa rfl k (by omega)
            if vget va ⟨k.toNat, hk⟩ then g x y else y) h
          valid := none }
    | .lit (some x), .win b qb hb =>
      let vb := winValid b.valid qb n hb
      if vb.isNone then K.run h (.lit (some x)) (.win b qb hb)
      else
        let ob := USize.ofNat (8 * qb)
        { data := t.buildIx n (fun k hk =>
            let y := t.loadOff b.data (8 * qb) ob rfl k (by omega)
            if vget vb ⟨k.toNat, hk⟩ then g x y else x) h
          valid := none }
    | .lit (some x), .lit (some y) => Column.ofFnDense n (fun _ => g x y) h
    | a, .lit none => a.toCol h
    | .lit none, b => b.toCol h
  ok {n} h a b i := by
    have total := fun a b => (Kern2.total (t := t) (u := t) (v := t) g).ok h a b i
    match a, b with
    | .win a qa ha, .win b qb hb =>
      have wa := Opd.get_win a qa ha i
      have wb := Opd.get_win b qb hb i
      dsimp only
      split
      · rename_i hn
        rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hn
        rw [total, wa, wb, hn.1, hn.2]; rfl
      · rw [Column.get_eq_vget, wa, wb]
        dsimp only
        rw [vget_orValid, DType.load_buildIx (g := fun i => if vget (winValid b.valid qb n hb) i then
            if vget (winValid a.valid qa n ha) i then g (t.load a.data ⟨8 * qa + i.val, by omega⟩) (t.load b.data ⟨8 * qb + i.val, by omega⟩)
            else t.load b.data ⟨8 * qb + i.val, by omega⟩ else t.load a.data ⟨8 * qa + i.val, by omega⟩), t.canon_id]
        · cases vget (winValid a.valid qa n ha) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
        · intro k hk; simp only [DType.loadOff_eq]
    | .win a qa ha, .lit (some y) =>
      have wa := Opd.get_win a qa ha i
      dsimp only
      split
      · rename_i hn
        rw [Option.isNone_iff_eq_none] at hn
        rw [total, wa, hn]; rfl
      · rw [Column.get_eq_vget, wa]
        dsimp only
        rw [DType.load_buildIx (g := fun i => if vget (winValid a.valid qa n ha) i then g (t.load a.data ⟨8 * qa + i.val, by omega⟩) y else y), t.canon_id]
        · cases vget (winValid a.valid qa n ha) i <;> rfl
        · intro k hk; simp only [DType.loadOff_eq]
    | .lit (some x), .win b qb hb =>
      have wb := Opd.get_win b qb hb i
      dsimp only
      split
      · rename_i hn
        rw [Option.isNone_iff_eq_none] at hn
        rw [total, wb, hn]; rfl
      · rw [Column.get_eq_vget, wb]
        dsimp only
        rw [DType.load_buildIx (g := fun i => if vget (winValid b.valid qb n hb) i then g x (t.load b.data ⟨8 * qb + i.val, by omega⟩) else x), t.canon_id]
        · cases vget (winValid b.valid qb n hb) i <;> rfl
        · intro k hk; simp only [DType.loadOff_eq]
    | .lit (some x), .lit (some y) => simp [Opd.get, pickOpt, t.canon_id]
    | .win a qa ha, .lit none =>
      refine (Opd.get_toCol h _ i).trans ?_
      show _ = pickOpt g _ none
      cases (Opd.win a qa ha).get i <;> rfl
    | .lit (some x), .lit none => refine (Opd.get_toCol h _ i).trans ?_; rfl
    | .lit none, .lit none => refine (Opd.get_toCol h _ i).trans ?_; rfl
    | .lit none, .lit (some y) => refine (Opd.get_toCol h _ i).trans ?_; rfl
    | .lit none, .win b qb hb => refine (Opd.get_toCol h _ i).trans ?_; rfl

end Tabulean
