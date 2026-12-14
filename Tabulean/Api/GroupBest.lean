import Tabulean.Api.AggCore
import Tabulean.Api.PartFold
import Tabulean.Compute.TextCmp

/-! # `min` e `max` de texto e de `float32`, com prova

O kernel `groupAgg` guarda o melhor valor numa palavra de 64 bits. Um texto não cabe nela, e dois
`float32` iguais (`0.0` e `-0.0`) têm bits diferentes: vale o primeiro. Aqui o estado de cada grupo é a
**linha** do melhor valor até agora, e o valor só é lido no fim. O texto é comparado pelos bytes. -/

namespace Tabulean

section
variable {t : DType} {n : Nat}

/-- Linha `i` contra a melhor até agora: `0` é nenhuma, `r + 1` é a linha `r`. -/
@[inline] def bestStep (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (a : UInt32) (i : Fin n) : UInt32 :=
  if valid i then
    if a = 0 then i.val.toUInt32 + 1
    else
      let r := (a - 1).toNat
      if h : r < n then if bet ⟨r, h⟩ i then i.val.toUInt32 + 1 else a else a
  else a

/-- O valor da linha guardada. -/
@[inline] def bestVal (v : Column t n) (a : UInt32) : Option t.Val :=
  if a = 0 then none else
    let r := (a - 1).toNat
    if h : r < n then v.get ⟨r, h⟩ else none

/-- O valor da linha `j` é melhor que o da linha `i`? -/
@[inline] def betAt (t : DType) (s : t.Store n) (mx : Bool) (i j : Fin n) : Bool := betterOf t mx (t.load s i) (t.load s j)

/-- `betAt` de `float32`, sem caixas: `DType.ordLt` recebe os valores como objetos. -/
@[inline] def betF32 (s : Buf UInt32 n) (mx : Bool) (i j : Fin n) : Bool :=
  let m := Float32.ofBits (Buf.get s i)
  let x := Float32.ofBits (Buf.get s j)
  if mx then !x.isNaN && (m.isNaN || DType.float32Lt m x) else DType.float32Lt x m

/-- `betAt` de textos, pelos bytes. -/
@[inline] def betText (s : StrBuf n) (mx : Bool) (i j : Fin n) : Bool :=
  if mx then s.cmpRow s i j == .lt else s.cmpRow s j i == .lt

theorem betText_eq {s : StrBuf n} (hs : s.clean = true) (mx : Bool) : betText s mx = betAt .utf8 s mx := by
  have key : ∀ x y : String, (compare x y == .lt) = decide (x < y) := fun x y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, Std.compare_eq_lt]
  funext i j
  unfold betText betAt
  rw [StrBuf.cmpRow_eq hs hs, StrBuf.cmpRow_eq hs hs, key, key]
  cases mx <;> rfl

/-- `f` com a validade e a comparação da coluna. Um ramo para cada laço que importa. -/
@[inline] def Column.withBest {β : Type} (v : Column t n) (mx : Bool) (f : (Fin n → Bool) → (Fin n → Fin n → Bool) → β) : β :=
  let geral := fun (_ : Unit) => f v.validAt (betAt t v.data mx)
  match t, v with
  | .float32, ⟨s, none⟩ => f (fun _ => true) (fun i j => betF32 s mx i j)
  | .float32, ⟨s, some b⟩ => f (fun i => b.get i) (fun i j => betF32 s mx i j)
  | .utf8, ⟨s, none⟩ => if StrBuf.clean s then f (fun _ => true) (fun i j => betText s mx i j) else geral ()
  | .utf8, ⟨s, some b⟩ => if StrBuf.clean s then f (fun i => b.get i) (fun i j => betText s mx i j) else geral ()
  | _, _ => geral ()

theorem Column.withBest_eq {β : Type} (v : Column t n) (mx : Bool) (f : (Fin n → Bool) → (Fin n → Fin n → Bool) → β) :
    v.withBest mx f = f v.validAt (betAt t v.data mx) := by
  obtain ⟨s, b⟩ := v
  cases t with
  | float32 => cases b <;> rfl
  | utf8 =>
    cases b <;>
    · simp only [Column.withBest]
      split
      · rename_i h; rw [betText_eq h]; rfl
      · rfl
  | _ => rfl

theorem bestStep_val (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (a : UInt32) (i : Fin n)
    (ha : a = 0 ∨ ∃ r : Fin n, a.toNat = r.val + 1 ∧ v.validAt r = true) :
    let a' := bestStep v.validAt (betAt t v.data mx) a i
    (a' = 0 ∨ ∃ r : Fin n, a'.toNat = r.val + 1 ∧ v.validAt r = true) ∧
      bestVal v a' = match v.get i with
        | none => bestVal v a
        | some x => match bestVal v a with
          | none => some x
          | some m => if betterOf t mx m x then some x else some m := by
  have hi := i.isLt
  have e1 : (i.val.toUInt32 + 1).toNat = i.val + 1 := by
    rw [UInt32.toNat_add, show i.val.toUInt32.toNat = i.val from UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
    show (i.val + 1) % 2 ^ 32 = _; omega
  have read : ∀ (b : UInt32) (r : Fin n), b.toNat = r.val + 1 → b ≠ 0 ∧ (b - 1).toNat = r.val := by
    intro b r h
    have h0 : b ≠ 0 := fun e => by rw [e] at h; simp at h
    refine ⟨h0, ?_⟩
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, h]; show 1 ≤ _; omega), h]; rfl
  have val : ∀ (b : UInt32) (r : Fin n), b.toNat = r.val + 1 → bestVal v b = v.get r := by
    intro b r h
    obtain ⟨h0, h1⟩ := read b r h
    simp only [bestVal, h0, ite_false, h1, r.isLt, dite_true]
  intro a'
  by_cases hv : v.validAt i = true
  · have hg : v.get i = some (t.load v.data i) := by rw [Column.get_eq_validAt, hv]; rfl
    have new : a' = i.val.toUInt32 + 1 → (a' = 0 ∨ ∃ r : Fin n, a'.toNat = r.val + 1 ∧ v.validAt r = true) ∧
        bestVal v a' = some (t.load v.data i) := fun e => by
      rw [e]; exact ⟨.inr ⟨i, e1, hv⟩, (val _ i e1).trans hg⟩
    rw [hg]
    rcases ha with rfl | ⟨r, hr, hvr⟩
    · exact new (by simp [a', bestStep, hv])
    · obtain ⟨h0, h1⟩ := read a r hr
      have hgr : v.get r = some (t.load v.data r) := by rw [Column.get_eq_validAt, hvr]; rfl
      have e : a' = if betterOf t mx (t.load v.data r) (t.load v.data i) then i.val.toUInt32 + 1 else a := by
        simp only [a', bestStep, hv, ite_true, h0, ite_false, h1, r.isLt, dite_true, betAt]
      rw [val a r hr, hgr]
      simp only
      split
      · rename_i hb; rw [ite_eq_left hb] at e; exact new e
      · rename_i hb; rw [ite_eq_right hb] at e; rw [e]; exact ⟨.inr ⟨r, hr, hvr⟩, (val a r hr).trans hgr⟩
  · have e : a' = a := by simp [a', bestStep, hv]
    have hg : v.get i = none := by rw [Column.get_eq_validAt, Bool.eq_false_iff.mpr hv]; rfl
    rw [e, hg]; exact ⟨ha, rfl⟩

/-- **A linha guardada tem o melhor valor**, o primeiro entre os iguais. -/
theorem bestVal_foldl (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (l : List (Fin n)) :
    bestVal v (l.foldl (bestStep v.validAt (betAt t v.data mx)) 0) = GAgg.best (betterOf t mx) none (l.filterMap v.get) := by
  have key : ∀ (l : List (Fin n)) (a : UInt32), (a = 0 ∨ ∃ r : Fin n, a.toNat = r.val + 1 ∧ v.validAt r = true) →
      bestVal v (l.foldl (bestStep v.validAt (betAt t v.data mx)) a) = GAgg.best (betterOf t mx) (bestVal v a) (l.filterMap v.get) := by
    intro l
    induction l with
    | nil => intro a _; rfl
    | cons i l ih =>
      intro a ha
      obtain ⟨h1, h2⟩ := bestStep_val v hn mx a i ha
      rw [List.foldl_cons, ih _ h1, h2, List.filterMap_cons]
      cases v.get i with
      | none => rfl
      | some x => simp only [GAgg.best, List.foldl_cons]; cases bestVal v a <;> rfl
  exact key l 0 (.inl rfl)

/-- Definições próprias, e não funções locais: assim o compilador gera um laço para cada ramo de
`withBest`, sem closures. -/
@[specialize] def Parts.foldBest (p : Parts n) (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (h : n * 8 < USize.size) (T : Nat) :
    Buf UInt32 p.ng := p.foldP (fun a i => bestStep valid bet a i) 0 (by decide) h T

@[specialize] def foldBest (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) : UInt32 :=
  foldR (fun a i => bestStep valid bet a i) 0 n 0

/-- Linha do melhor valor de cada partição. -/
def Parts.bestRows (p : Parts n) (v : Column t n) (mx : Bool) (h : n * 8 < USize.size) (T : Nat) : Buf UInt32 p.ng :=
  v.withBest mx fun valid bet => p.foldBest valid bet h T

theorem Parts.bestRows_eq (p : Parts n) (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (h) (T : Nat) (x : Fin p.ng) :
    bestVal v ((p.bestRows v mx h T).get x) = GAgg.best (betterOf t mx) none ((p.rowsOf x.val).filterMap v.get) := by
  rw [Parts.bestRows, Column.withBest_eq, Parts.foldBest, p.get_foldP, bestVal_foldl v hn]

/-- Linha do melhor valor da coluna. -/
def Column.bestRow (v : Column t n) (mx : Bool) : UInt32 :=
  v.withBest mx fun valid bet => foldBest valid bet

theorem Column.bestRow_eq (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) :
    bestVal v (v.bestRow mx) = GAgg.best (betterOf t mx) none ((List.finRange n).filterMap v.get) := by
  rw [Column.bestRow, Column.withBest_eq, foldBest, foldR_full, bestVal_foldl v hn]

end
end Tabulean
