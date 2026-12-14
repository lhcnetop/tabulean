import Tabulean.Api.AggCore
import Tabulean.Api.PartFold
import Tabulean.Compute.TextCmp
import Tabulean.Compute.WholeAgg
import Tabulean.Proof.Float32Key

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

/-- `betAt` de `float32`, por chaves inteiras: sem caixas e sem chamadas de função. -/
@[inline] def betF32 (s : Buf UInt32 n) (mx : Bool) (i j : Fin n) : Bool :=
  if mx then decide (Float32Key.okey 0 (Buf.get s i) < Float32Key.okey 0 (Buf.get s j))
  else decide (Float32Key.okey 0xFFFFFFFF (Buf.get s j) < Float32Key.okey 0xFFFFFFFF (Buf.get s i))

theorem betF32_eq (s : Buf UInt32 n) (mx : Bool) : betF32 s mx = betAt .float32 s mx := by
  funext i j
  cases mx
  · exact Float32Key.okey_lt _ _
  · exact Float32Key.okey_gt _ _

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
  | float32 =>
    cases b
    · exact congrArg (f _) (betF32_eq s mx)
    · exact congrArg (f _) (betF32_eq s mx)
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

/-- Linha do melhor valor de cada partição. -/
def Parts.bestRows (p : Parts n) (v : Column t n) (mx : Bool) (h : n * 8 < USize.size) (T : Nat) : Buf UInt32 p.ng :=
  v.withBest mx fun valid bet => p.foldBest valid bet h T

theorem Parts.bestRows_eq (p : Parts n) (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (h) (T : Nat) (x : Fin p.ng) :
    bestVal v ((p.bestRows v mx h T).get x) = GAgg.best (betterOf t mx) none ((p.rowsOf x.val).filterMap v.get) := by
  rw [Parts.bestRows, Column.withBest_eq, Parts.foldBest, p.get_foldP, bestVal_foldl v hn]

/-! ## A coluna toda, em blocos

Cada bloco guarda sua melhor linha, e as dos blocos se juntam pela mesma comparação. Vale porque "ser melhor" é
uma ordem: se `m` não perde para `y`, e `y` não perde para `x`, `m` não perde para `x`. -/

theorem betterOf_asymm (t : DType) (mx : Bool) {a b : t.Val} (h : betterOf t mx a b = true) : betterOf t mx b a = false := by
  cases mx with
  | false => exact t.ordLt_asymm h
  | true =>
    simp only [betterOf, ite_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [betterOf, ite_true]
    rcases h with ⟨hb, ha | h⟩
    · simp [ha]
    · simp [hb, t.ordLt_asymm h]

theorem betterOf_trans_false (t : DType) (mx : Bool) {a b c : t.Val} (h1 : betterOf t mx a b = false) (h2 : betterOf t mx b c = false) :
    betterOf t mx a c = false := by
  cases mx with
  | false => exact t.ordLt_trans_false h2 h1
  | true =>
    simp only [betterOf, ite_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at *
    rcases h2 with h | ⟨hb, h2⟩
    · exact .inl h
    · rcases h1 with h | ⟨ha, h1⟩
      · rw [h] at hb; cases hb
      · exact .inr ⟨ha, t.ordLt_trans_false h1 h2⟩

/-- Junta a melhor linha de um bloco (`b`) à melhor até agora (`a`). -/
@[inline] def bestMerge (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (a b : UInt32) : UInt32 :=
  if b = 0 then a else
    let r := (b - 1).toNat
    if h : r < n then bestStep valid bet a ⟨r, h⟩ else a

/-- A linha `i` como estado. -/
theorem code_row (hn : n < 2 ^ 31) (i : Fin n) : i.val.toUInt32 + 1 ≠ 0 ∧ (i.val.toUInt32 + 1 - 1).toNat = i.val := by
  have hi := i.isLt
  have e0 : i.val.toUInt32.toNat = i.val := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
  refine ⟨fun h => ?_, by rw [UInt32.add_sub_cancel, e0]⟩
  have := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, e0] at this
  have this : (i.val + 1) % 2 ^ 32 = 0 := this
  omega

theorem bestStep_row (hn : n < 2 ^ 31) (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (r i : Fin n) (hv : valid i = true) :
    bestStep valid bet (r.val.toUInt32 + 1) i = if bet r i then i.val.toUInt32 + 1 else r.val.toUInt32 + 1 := by
  obtain ⟨h0, h1⟩ := code_row hn r
  simp only [bestStep, hv, ite_true, h0, ite_false, h1, r.isLt, dite_true]

theorem bestMerge_row (hn : n < 2 ^ 31) (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (a : UInt32) (i : Fin n) :
    bestMerge valid bet a (i.val.toUInt32 + 1) = bestStep valid bet a i := by
  obtain ⟨h0, h1⟩ := code_row hn i
  simp only [bestMerge, h0, ite_false, h1, i.isLt, dite_true]

/-- Continuar de `a` é o mesmo que começar do zero e juntar no fim. -/
theorem bestMerge_foldl (hn : n < 2 ^ 31) (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool)
    (asymm : ∀ i j, bet i j = true → bet j i = false)
    (trans : ∀ i j k, bet i j = false → bet j k = false → bet i k = false) (a : UInt32) (l : List (Fin n)) :
    bestMerge valid bet a (l.foldl (bestStep valid bet) 0) = l.foldl (bestStep valid bet) a := by
  suffices h : ∀ (l : List (Fin n)), let y := l.reverse.foldl (bestStep valid bet) 0
      (y = 0 ∨ ∃ j : Fin n, y = j.val.toUInt32 + 1 ∧ valid j = true) ∧
        bestMerge valid bet a y = l.reverse.foldl (bestStep valid bet) a by
    have := (h l.reverse).2
    rwa [List.reverse_reverse] at this
  intro l
  induction l with
  | nil => exact ⟨.inl rfl, by simp [bestMerge]⟩
  | cons x l ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    obtain ⟨hy, e⟩ := ih
    rw [← e]
    generalize l.reverse.foldl (bestStep valid bet) 0 = y at hy ⊢
    clear e
    cases hv : valid x with
    | false =>
      have id : ∀ b, bestStep valid bet b x = b := fun b => by simp [bestStep, hv]
      rw [id, id]; exact ⟨hy, rfl⟩
    | true =>
      rcases hy with rfl | ⟨j, rfl, hj⟩
      · have e0 : bestStep valid bet 0 x = x.val.toUInt32 + 1 := by simp [bestStep, hv]
        rw [e0, bestMerge_row hn]
        exact ⟨.inr ⟨x, rfl, hv⟩, by simp [bestMerge]⟩
      · rw [bestStep_row hn _ _ _ _ hv]
        refine ⟨?_, ?_⟩
        · split
          · exact .inr ⟨x, rfl, hv⟩
          · exact .inr ⟨j, rfl, hj⟩
        · by_cases ha : a = 0
          · subst ha
            have z : ∀ i, valid i = true → bestStep valid bet 0 i = i.val.toUInt32 + 1 := fun i h => by simp [bestStep, h]
            rw [bestMerge_row hn, z j hj, bestStep_row hn _ _ _ _ hv]
            split
            · rw [bestMerge_row hn, z x hv]
            · rw [bestMerge_row hn, z j hj]
          · by_cases hr : (a - 1).toNat < n
            · have st : ∀ i, valid i = true → bestStep valid bet a i = if bet ⟨_, hr⟩ i then i.val.toUInt32 + 1 else a := fun i h => by
                simp only [bestStep, h, ite_true, ha, ite_false, hr, dite_true]
              rw [bestMerge_row hn, st j hj]
              cases hjx : bet j x with
              | true =>
                rw [ite_eq_left rfl, bestMerge_row hn, st x hv]
                cases hrj : bet ⟨_, hr⟩ j with
                | true =>
                  rw [ite_eq_left rfl, bestStep_row hn _ _ _ _ hv, hjx]
                  have : bet ⟨_, hr⟩ x = true := by
                    cases h : bet ⟨_, hr⟩ x with
                    | true => rfl
                    | false => rw [trans _ _ _ h (asymm _ _ hjx)] at hrj; cases hrj
                  simp [this]
                | false => simp only [Bool.false_eq_true, ite_false]; rw [st x hv]
              | false =>
                rw [ite_eq_right (by simp), bestMerge_row hn, st j hj]
                cases hrj : bet ⟨_, hr⟩ j with
                | true => rw [ite_eq_left rfl, bestStep_row hn _ _ _ _ hv, hjx]; rfl
                | false => simp only [Bool.false_eq_true, ite_false]; rw [st x hv, trans _ _ _ hrj hjx]; rfl
            · have id : ∀ i, bestStep valid bet a i = a := fun i => by
                simp only [bestStep, ha, ite_false, hr, dite_false, ite_self]
              rw [bestMerge_row hn, id, id]
              split
              · rw [bestMerge_row hn, id]
              · rw [bestMerge_row hn, id]

/-- Melhor linha de `[lo, hi)`. Definição própria para o compilador gerar um laço por tipo. -/
@[specialize] def bestRange (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) (lo hi : Nat) : UInt32 :=
  foldR (fun a i => bestStep valid bet a i) lo hi 0

/-- `bestMerge` sobre a coluna: só roda uma vez por bloco. -/
@[noinline] def Column.mergeBest (v : Column t n) (mx : Bool) (a b : UInt32) : UInt32 := bestMerge v.validAt (betAt t v.data mx) a b

/-- Linha do melhor valor, em blocos e com até `T` tarefas. -/
@[specialize] def foldBestT (v : Column t n) (mx : Bool) (T : Nat) (valid : Fin n → Bool) (bet : Fin n → Fin n → Bool) : UInt32 :=
  parCombine (nBlocks n) (fun b => bestRange valid bet (b.val * blockSize) ((b.val + 1) * blockSize)) (fun a b => v.mergeBest mx a b) 0 T

/-- Linha do melhor valor da coluna. -/
def Column.bestRow (v : Column t n) (mx : Bool) (T : Nat) : UInt32 :=
  v.withBest mx fun valid bet => foldBestT v mx T valid bet

theorem Column.bestRow_eq (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (T : Nat) :
    bestVal v (v.bestRow mx T) = GAgg.best (betterOf t mx) none ((List.finRange n).filterMap v.get) := by
  rw [Column.bestRow, Column.withBest_eq, foldBestT, parCombine_eq]
  simp only [bestRange, Column.mergeBest]
  rw [
    foldR_blocks _ 0 blockSize (nBlocks n) (nBlocks_cover n) _ (fun acc lo hi => by
      rw [foldR_seg, foldR_seg]
      exact bestMerge_foldl hn v.validAt (betAt t v.data mx) (fun _ _ => betterOf_asymm t mx) (fun _ _ _ => betterOf_trans_false t mx) acc _),
    foldR_full, bestVal_foldl v hn]

end
end Tabulean
