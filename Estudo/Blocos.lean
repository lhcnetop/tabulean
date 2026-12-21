import Tabulean
open Tabulean DataFrame

/-! # Estudo A: mínimo e máximo por bloco de linhas (protótipo, fora da biblioteca)

`Zone df` guarda as estatísticas de um trecho de linhas de `df` e a prova de que elas o descrevem (`ColStats.Sound`, a mesma
propriedade do rodapé do Parquet). Como a própria biblioteca calcula os valores, não há hipótese sobre arquivo nenhum:
`Expr.mayPass` e `Expr.safe_mayPass` servem sem mudança (`Zone.skip`, `filterZones_spec`).

`filtraZ` é o caminho rápido que se mede; ele não está provado, e `Estudo/BenchBS.lean` confere o resultado com `filterE`. -/

namespace Estudo
open Parquet

/-! ## O laço -/

section
variable {n : Nat} {α : Type}

/-- Menor e maior `x i`, para `i` em `[i, hi)` com `ok i`, a partir de `a` e `b`. -/
@[specialize] def limites (lt : α → α → Bool) (x : Fin n → α) (ok : Fin n → Bool) (hi : USize) (hn : hi.toNat ≤ n) (i : USize) (a b : α) : α × α :=
  if h : i < hi then
    have hk : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
    let v := x ⟨i.toNat, hk⟩
    if ok ⟨i.toNat, hk⟩ then limites lt x ok hi hn (i + 1) (if lt v a then v else a) (if lt b v then v else b)
    else limites lt x ok hi hn (i + 1) a b
  else (a, b)
termination_by hi.toNat - i.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega)

/-- A primeira posição de `[i, hi)` com `ok`. -/
@[specialize] def primeiro (ok : Fin n → Bool) (hi : USize) (hn : hi.toNat ≤ n) (i : USize) : Option (Fin n) :=
  if h : i < hi then
    have hk : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
    if ok ⟨i.toNat, hk⟩ then some ⟨i.toNat, hk⟩ else primeiro ok hi hn (i + 1)
  else none
termination_by hi.toNat - i.toNat
decreasing_by (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega)

/-- Os limites valem para `a`, `b` e todo valor contado, e cada um é `a`, `b` ou um valor contado. -/
theorem limites_spec (lt : α → α → Bool) (asymm : ∀ a b, lt a b = true → lt b a = false)
    (trans : ∀ a b c, lt a b = false → lt b c = false → lt a c = false) (x : Fin n → α) (ok : Fin n → Bool) (hi : USize)
    (hn : hi.toNat ≤ n) (i : USize) (a b : α) :
    let r := limites lt x ok hi hn i a b
    lt a r.1 = false ∧ lt r.2 b = false ∧
    (∀ j : Fin n, i.toNat ≤ j.val → j.val < hi.toNat → ok j = true → lt (x j) r.1 = false ∧ lt r.2 (x j) = false) ∧
    (r.1 = a ∨ ∃ j : Fin n, i.toNat ≤ j.val ∧ j.val < hi.toNat ∧ ok j = true ∧ x j = r.1) ∧
    (r.2 = b ∨ ∃ j : Fin n, i.toNat ≤ j.val ∧ j.val < hi.toNat ∧ ok j = true ∧ x j = r.2) := by
  have irr : ∀ a, lt a a = false := fun a => by
    cases h : lt a a with
    | false => rfl
    | true => have := asymm a a h; rw [h] at this; exact this
  induction i, a, b using limites.induct (lt := lt) (x := x) (ok := ok) (hi := hi) (hn := hn) with
  | case1 i a b h hk v hok ih =>
    rw [limites, dite_eq_left h]
    simp only [hok, ite_true]
    simp only [dite_eq_ite] at ih
    rw [usize_toNat_succ i hi h] at ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hlt := USize.lt_iff_toNat_lt.mp h
    have ea : lt a (if lt v a then v else a) = false := by split <;> rename_i q; exact asymm _ _ q; exact irr a
    have ev : lt v (if lt v a then v else a) = false := by split <;> rename_i q; exact irr v; simpa using q
    have eb : lt (if lt b v then v else b) b = false := by split <;> rename_i q; exact asymm _ _ q; exact irr b
    have ew : lt (if lt b v then v else b) v = false := by split <;> rename_i q; exact irr v; simpa using q
    refine ⟨trans _ _ _ ea h1, trans _ _ _ h2 eb, fun j hj1 hj2 hj => ?_, ?_, ?_⟩
    · by_cases e : j.val = i.toNat
      · have : j = ⟨i.toNat, hk⟩ := Fin.ext e
        subst this
        exact ⟨trans _ _ _ ev h1, trans _ _ _ h2 ew⟩
      · exact h3 j (by omega) hj2 hj
    · rcases h4 with h4 | ⟨j, j1, j2, j3, j4⟩
      · by_cases q : lt v a = true
        · exact .inr ⟨⟨i.toNat, hk⟩, Nat.le_refl _, hlt, hok, by rw [h4, ite_eq_left q]⟩
        · exact .inl (by rw [h4, ite_eq_right q])
      · exact .inr ⟨j, by omega, j2, j3, j4⟩
    · rcases h5 with h5 | ⟨j, j1, j2, j3, j4⟩
      · by_cases q : lt b v = true
        · exact .inr ⟨⟨i.toNat, hk⟩, Nat.le_refl _, hlt, hok, by rw [h5, ite_eq_left q]⟩
        · exact .inl (by rw [h5, ite_eq_right q])
      · exact .inr ⟨j, by omega, j2, j3, j4⟩
  | case2 i a b h hk hok ih =>
    rw [limites, dite_eq_left h]
    simp only [hok]
    rw [usize_toNat_succ i hi h] at ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨h1, h2, fun j hj1 hj2 hj => ?_, ?_, ?_⟩
    · by_cases e : j.val = i.toNat
      · have : j = ⟨i.toNat, hk⟩ := Fin.ext e
        subst this; exact absurd hj hok
      · exact h3 j (by omega) hj2 hj
    · rcases h4 with h4 | ⟨j, j1, j2⟩
      · exact .inl h4
      · exact .inr ⟨j, by omega, j2⟩
    · rcases h5 with h5 | ⟨j, j1, j2⟩
      · exact .inl h5
      · exact .inr ⟨j, by omega, j2⟩
  | case3 i a b h =>
    rw [limites, dite_eq_right h]
    have : ¬ i.toNat < hi.toNat := fun q => h (USize.lt_iff_toNat_lt.mpr q)
    exact ⟨irr a, irr b, fun j h1 h2 => by omega, .inl rfl, .inl rfl⟩

theorem primeiro_some (ok : Fin n → Bool) (hi : USize) (hn : hi.toNat ≤ n) (i : USize) (j : Fin n) (h : primeiro ok hi hn i = some j) :
    i.toNat ≤ j.val ∧ j.val < hi.toNat ∧ ok j = true := by
  induction i using primeiro.induct (ok := ok) (hi := hi) (hn := hn) with
  | case1 i hlt hk hok =>
    rw [primeiro, dite_eq_left hlt, ite_eq_left hok] at h; cases h
    exact ⟨Nat.le_refl _, USize.lt_iff_toNat_lt.mp hlt, hok⟩
  | case2 i hlt hk hok ih =>
    rw [primeiro, dite_eq_left hlt, ite_eq_right hok] at h
    have := ih h; rw [usize_toNat_succ i hi hlt] at this
    exact ⟨by omega, this.2⟩
  | case3 i hlt => rw [primeiro, dite_eq_right hlt] at h; cases h

theorem primeiro_none (ok : Fin n → Bool) (hi : USize) (hn : hi.toNat ≤ n) (i : USize) (h : primeiro ok hi hn i = none) (j : Fin n)
    (h1 : i.toNat ≤ j.val) (h2 : j.val < hi.toNat) : ok j = false := by
  induction i using primeiro.induct (ok := ok) (hi := hi) (hn := hn) with
  | case1 i hlt hk hok => rw [primeiro, dite_eq_left hlt, ite_eq_left hok] at h; cases h
  | case2 i hlt hk hok ih =>
    rw [primeiro, dite_eq_left hlt, ite_eq_right hok] at h
    by_cases e : j.val = i.toNat
    · have : j = ⟨i.toNat, hk⟩ := Fin.ext e
      subst this; simpa using hok
    · exact ih h (by rw [usize_toNat_succ i hi hlt]; omega)
  | case3 i hlt => exact absurd (USize.lt_iff_toNat_lt.mpr (by omega)) hlt

/-- Quantas das `len` posições a partir de `lo` cumprem `p`. -/
@[specialize] def conta (p : Fin n → Bool) (lo : Nat) : (len : Nat) → lo + len ≤ n → Nat → Nat
  | 0, _, acc => acc
  | len + 1, h, acc => conta p lo len (by omega) (if p ⟨lo + len, by omega⟩ then acc + 1 else acc)

theorem conta_eq (p : Fin n → Bool) (lo len : Nat) (h : lo + len ≤ n) (acc : Nat) :
    conta p lo len h acc = (List.ofFn fun j : Fin len => p ⟨lo + j.val, by omega⟩).countP id + acc := by
  induction len generalizing acc with
  | zero => simp [conta]
  | succ k ih =>
    rw [conta, ih, List.ofFn_succ_last]
    simp only [List.countP_append, List.countP_cons, List.countP_nil, id, Fin.val_last, Fin.val_castSucc]
    split <;> omega
end

/-! ## Estatísticas de uma coluna -/

/-- `ordLt` do tipo, com o tipo já conhecido. -/
@[inline] def limitesDe (t : DType) {n : Nat} (s : t.Store n) (ok : Fin n → Bool) (lo hi : USize) (hn : hi.toNat ≤ n) : Option (t.Val × t.Val) :=
  match primeiro ok hi hn lo with
  | none => none
  | some i => some (limites t.ordLt (fun i => t.load s i) ok hi hn lo (t.load s i) (t.load s i))

/-- Conta a linha? NaN fica fora, como nas estatísticas do Parquet. -/
@[inline] def conta? (t : DType) {n : Nat} (s : t.Store n) (v : Option (Bitmap n)) (i : Fin n) : Bool :=
  (match v with | none => true | some b => b.get i) && !(t.isFloat && t.isNaNV (t.load s i))

/-- `limitesDe` com o tipo escrito: sem isso o compilador faz um objeto por valor. -/
@[inline] def limitesEm {n : Nat} {α : Type} (lt : α → α → Bool) (x : Fin n → α) (ok : Fin n → Bool) (lo hi : USize) (hn : hi.toNat ≤ n) : Option (α × α) :=
  match primeiro ok hi hn lo with
  | none => none
  | some i => some (limites lt x ok hi hn lo (x i) (x i))

/-- Estatísticas das linhas `[lo, hi)`. Um laço para cada tipo comum, com e sem nulos. -/
def limitesCol {t : DType} {n : Nat} (c : Column t n) (lo hi : USize) (hn : hi.toNat ≤ n) : Option (t.Val × t.Val) :=
  match t, c with
  | .int64, ⟨d, none⟩ => limitesEm (α := Int64) (fun a b => decide (a < b)) (fun i => (Buf.get d i).toInt64) (fun _ => true) lo hi hn
  | .int64, ⟨d, some v⟩ => limitesEm (α := Int64) (fun a b => decide (a < b)) (fun i => (Buf.get d i).toInt64) (fun i => v.get i) lo hi hn
  | .int32, ⟨d, none⟩ => limitesEm (α := Int32) (fun a b => decide (a < b)) (fun i => (Buf.get d i).toInt32) (fun _ => true) lo hi hn
  | .date, ⟨d, none⟩ => (limitesEm (α := Int32) (fun a b => decide (a < b)) (fun i => (Buf.get d i).toInt32) (fun _ => true) lo hi hn).map fun r => (⟨r.1⟩, ⟨r.2⟩)
  | .float64, ⟨d, none⟩ => limitesEm (α := Float) DType.floatLt (fun i => Float.ofBits (Buf.get d i)) (fun i => !(Float.ofBits (Buf.get d i)).isNaN) lo hi hn
  | t, c => limitesDe t c.data (conta? t c.data c.valid) lo hi hn

theorem limites_map {n : Nat} {α β : Type} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool) (hl : ∀ a b, lt' (f a) (f b) = lt a b) (x : Fin n → α)
    (ok : Fin n → Bool) (hi : USize) (hn : hi.toNat ≤ n) (i : USize) (a b : α) :
    limites lt' (fun i => f (x i)) ok hi hn i (f a) (f b) = ((limites lt x ok hi hn i a b).1 |> f, (limites lt x ok hi hn i a b).2 |> f) := by
  induction i, a, b using limites.induct (lt := lt) (x := x) (ok := ok) (hi := hi) (hn := hn) with
  | case1 i a b h hk v hok ih =>
    rw [limites, dite_eq_left h]
    conv => rhs; rw [limites, dite_eq_left h]
    simp only [hok, ite_true, hl]
    simp only [dite_eq_ite] at ih
    rw [← ih]
    congr 1 <;> split <;> rfl
  | case2 i a b h hk hok ih =>
    rw [limites, dite_eq_left h]
    conv => rhs; rw [limites, dite_eq_left h]
    simp only [hok]; exact ih
  | case3 i a b h =>
    rw [limites, dite_eq_right h]
    conv => rhs; rw [limites, dite_eq_right h]

theorem limitesCol_eq {t : DType} {n : Nat} (c : Column t n) (lo hi : USize) (hn : hi.toNat ≤ n) :
    limitesCol c lo hi hn = limitesDe t c.data (conta? t c.data c.valid) lo hi hn := by
  obtain ⟨d, v⟩ := c
  cases t <;> cases v
  case int64.some v =>
    have : (fun i => v.get i) = conta? .int64 d (some v) := funext fun i => by
      show v.get i = (v.get i && !(false && _)); simp
    show limitesEm _ _ (fun i => v.get i) lo hi hn = _
    rw [this]; rfl
  case date.none =>
    show Option.map _ (limitesEm _ _ (fun _ => true) lo hi hn) = _
    simp only [limitesEm, limitesDe]
    have : conta? .date d none = fun _ => true := rfl
    rw [this]
    cases primeiro (fun _ => true) hi hn lo with
    | none => rfl
    | some i => exact congrArg some (limites_map (β := Date) Date.mk (fun a b => decide (a < b)) (DType.ordLt .date) (fun _ _ => rfl)
        (fun i => (Buf.get d i).toInt32) _ hi hn lo _ _).symm
  all_goals rfl

def nulosDe {t : DType} {n : Nat} (c : Column t n) (lo len : Nat) (h : lo + len ≤ n) : Nat :=
  match c.valid with
  | none => 0
  | some v => conta (fun i => !v.get i) lo len h 0

/-- As linhas `[lo, lo + len)` da coluna. -/
def trecho {t : DType} {n : Nat} (c : Column t n) (lo len : Nat) (h : lo + len ≤ n) : List (Option t.Val) :=
  List.ofFn fun j : Fin len => c.get ⟨lo + j.val, by omega⟩

theorem nulosDe_eq {t : DType} {n : Nat} (c : Column t n) (lo len : Nat) (h : lo + len ≤ n) :
    (trecho c lo len h).countP (·.isNone) = nulosDe c lo len h := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none =>
    simp only [nulosDe, List.countP_eq_zero, trecho, List.mem_ofFn]
    rintro _ ⟨j, rfl⟩; simp [Column.get]
  | some v =>
    simp only [nulosDe, conta_eq, Nat.add_zero, trecho]
    show List.countP (id ∘ fun o : Option t.Val => o.isNone) _ = _
    rw [← List.countP_map, List.map_ofFn]
    congr 2; funext j
    simp only [Function.comp, Column.get]
    cases v.get ⟨lo + j.val, _⟩ <;> rfl

/-- Estatísticas calculadas do trecho. -/
def estat {t : DType} {n : Nat} (c : Column t n) (hs : n * 8 < USize.size) (lo len : Nat) (h : lo + len ≤ n) : ColStats t :=
  let r := limitesCol c (USize.ofNat lo) (USize.ofNat (lo + len)) (by rw [toNat_ofNat_lt (by omega)]; exact h)
  { nulls := some (nulosDe c lo len h), lo := r.map (·.1), hi := r.map (·.2) }

/-- **As estatísticas calculadas descrevem o trecho.** Nada é suposto. -/
theorem estat_sound {t : DType} {n : Nat} (c : Column t n) (hs : n * 8 < USize.size) (lo len : Nat) (h : lo + len ≤ n) :
    (estat c hs lo len h).Sound (trecho c lo len h) := by
  have hlo : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  have hhi : (USize.ofNat (lo + len)).toNat = lo + len := toNat_ofNat_lt (by omega)
  -- uma linha do trecho com valor que não é NaN é contada
  have hc : ∀ v, some v ∈ trecho c lo len h → t.isNaNV v = false →
      ∃ i : Fin n, lo ≤ i.val ∧ i.val < lo + len ∧ conta? t c.data c.valid i = true ∧ t.load c.data i = v := by
    intro v hv hnan
    simp only [trecho, List.mem_ofFn] at hv
    obtain ⟨j, hj⟩ := hv
    refine ⟨⟨lo + j.val, by omega⟩, by simp, by simp, ?_⟩
    rw [Column.get_eq_vget] at hj
    split at hj
    · rename_i hvv
      cases hj
      refine ⟨?_, rfl⟩
      simp only [conta?, Bool.and_eq_true]
      refine ⟨?_, by rw [hnan]; simp⟩
      unfold vget at hvv; exact hvv
    · cases hj
  have as := fun a b => t.ordLt_asymm (a := a) (b := b)
  have tr := fun a b c => t.ordLt_trans_false (a := a) (b := b) (c := c)
  refine ⟨fun k hk => ?_, fun l hl v hv hnan => ?_, fun u hu v hv hnan => ?_⟩
  · simp only [estat] at hk; cases hk; exact nulosDe_eq c lo len h
  · obtain ⟨i, i1, i2, i3, rfl⟩ := hc v hv hnan
    simp only [estat, limitesCol_eq, limitesDe] at hl
    split at hl
    · cases hl
    · rename_i i0 _
      cases hl
      have := (limites_spec t.ordLt as tr (fun i => t.load c.data i) (conta? t c.data c.valid) (USize.ofNat (lo + len))
        (by rw [hhi]; exact h) (USize.ofNat lo) (t.load c.data i0) (t.load c.data i0)).2.2.1 i
        (by rw [hlo]; exact i1) (by rw [hhi]; exact i2) i3
      simp only [DType.statLe, this.1, Bool.not_false]
  · obtain ⟨i, i1, i2, i3, rfl⟩ := hc v hv hnan
    simp only [estat, limitesCol_eq, limitesDe] at hu
    split at hu
    · cases hu
    · rename_i i0 _
      cases hu
      have := (limites_spec t.ordLt as tr (fun i => t.load c.data i) (conta? t c.data c.valid) (USize.ofNat (lo + len))
        (by rw [hhi]; exact h) (USize.ofNat lo) (t.load c.data i0) (t.load c.data i0)).2.2.1 i
        (by rw [hlo]; exact i1) (by rw [hhi]; exact i2) i3
      simp only [DType.statLe, this.2, Bool.not_false]

/-- **O mínimo e o máximo calculados aparecem na coluna**: por isso servem para `min` e `max`, e não só para pular. `filter` e `take`
não mantêm esta propriedade, só `Sound`. -/
theorem estat_exato {t : DType} {n : Nat} (c : Column t n) (hs : n * 8 < USize.size) (lo len : Nat) (h : lo + len ≤ n) (x : t.Val)
    (hx : (estat c hs lo len h).lo = some x ∨ (estat c hs lo len h).hi = some x) : some x ∈ trecho c lo len h := by
  have hlo : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
  have hhi : (USize.ofNat (lo + len)).toNat = lo + len := toNat_ofNat_lt (by omega)
  have hm : ∀ i : Fin n, lo ≤ i.val → i.val < lo + len → conta? t c.data c.valid i = true → t.load c.data i = x →
      some x ∈ trecho c lo len h := by
    intro i i1 i2 i3 i4
    simp only [trecho, List.mem_ofFn]
    refine ⟨⟨i.val - lo, by omega⟩, ?_⟩
    have e : (⟨lo + (i.val - lo), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    rw [e, Column.get_eq_vget, i4]
    have : vget c.valid i = true := by
      simp only [conta?, Bool.and_eq_true] at i3; unfold vget; exact i3.1
    rw [ite_eq_left this]
  have as := fun a b => t.ordLt_asymm (a := a) (b := b)
  have tr := fun a b c => t.ordLt_trans_false (a := a) (b := b) (c := c)
  simp only [estat, limitesCol_eq, limitesDe] at hx
  split at hx
  · rcases hx with hx | hx <;> cases hx
  · rename_i i0 h0
    have p0 := primeiro_some _ _ _ _ _ h0
    rw [hlo, hhi] at p0
    have sp := limites_spec t.ordLt as tr (fun i => t.load c.data i) (conta? t c.data c.valid) (USize.ofNat (lo + len))
      (by rw [hhi]; exact h) (USize.ofNat lo) (t.load c.data i0) (t.load c.data i0)
    rcases hx with hx | hx <;> cases hx
    · rcases sp.2.2.2.1 with e | ⟨j, j1, j2, j3, j4⟩
      · exact hm i0 p0.1 p0.2.1 p0.2.2 e.symm
      · exact hm j (by rw [hlo] at j1; exact j1) (by rw [hhi] at j2; exact j2) j3 j4
    · rcases sp.2.2.2.2 with e | ⟨j, j1, j2, j3, j4⟩
      · exact hm i0 p0.1 p0.2.1 p0.2.2 e.symm
      · exact hm j (by rw [hlo] at j1; exact j1) (by rw [hhi] at j2; exact j2) j3 j4

/-! ## Estatísticas de um dataframe -/

variable {σ : Schema}

/-- As estatísticas das colunas de `quais`; das outras, "não sei". -/
def estats (quais : String → Bool) {n : Nat} (hs : n * 8 < USize.size) (lo len : Nat) (h : lo + len ≤ n) : {σ : Schema} → Cols σ n → StatsRow σ
  | [], .nil => ()
  | _ :: _, .cons nm c cs => (if quais nm then estat c hs lo len h else {}, estats quais hs lo len h cs)

theorem estats_sound (quais : String → Bool) {n : Nat} (hs : n * 8 < USize.size) (lo len : Nat) (h : lo + len ≤ n) (cs : Cols σ n) :
    (estats quais hs lo len h cs).Sound (List.ofFn fun j : Fin len => cs.row ⟨lo + j.val, by omega⟩) := by
  induction cs with
  | nil => trivial
  | cons nm c cs ih =>
    refine ⟨?_, ?_⟩
    · rw [List.map_ofFn]
      simp only [estats]
      split
      · exact estat_sound c hs lo len h
      · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [List.map_ofFn]; exact ih hs h

/-- Um trecho de linhas e o que se sabe dele, com a prova. -/
structure Zone (df : DataFrame σ) where
  lo : Nat
  len : Nat
  h : lo + len ≤ df.nrows
  g : GroupStats σ
  rows : g.rows = len
  sound : g.cols.Sound (List.ofFn fun j : Fin len => df.row ⟨lo + j.val, by omega⟩)

def Zone.linhas {df : DataFrame σ} (z : Zone df) : List (Row σ) := List.ofFn fun j : Fin z.len => df.row ⟨z.lo + j.val, by have := z.h; omega⟩

def Zone.de (df : DataFrame σ) (quais : String → Bool) (lo len : Nat) (h : lo + len ≤ df.nrows) : Zone df :=
  { lo, len, h, g := { rows := len, cols := estats quais df.small lo len h df.cols }, rows := rfl,
    sound := estats_sound quais df.small lo len h df.cols }

/-- **Trecho pulado não tem linha que passe no filtro**, para qualquer expressão. É `Expr.safe_mayPass`, sem mudança. -/
theorem Zone.skip {df : DataFrame σ} (z : Zone df) (e : Expr σ .bool) (hz : e.mayPass z.g = false) : ∀ r ∈ z.linhas, e.holds r = false :=
  e.safe_mayPass z.g z.linhas (by rw [z.rows]; simp [linhas]) z.sound hz

/-- Trechos que cobrem as linhas, na ordem. -/
def Cobre {df : DataFrame σ} (zs : List (Zone df)) : Prop := zs.flatMap Zone.linhas = df.toRows

/-- **Filtrar só os trechos que `mayPass` deixa é filtrar tudo.** Compare com `Parquet.readWhereBytes_filter`, que precisa de `StatsCorrect`. -/
theorem filterZones_spec {df : DataFrame σ} (zs : List (Zone df)) (hz : Cobre zs) (e : Expr σ .bool) :
    ((zs.filter (e.mayPass ·.g)).flatMap Zone.linhas).filter e.holds = (df.filterE e).toRows := by
  have := filter_skip e.safe_mayPass (zs.map fun z => (z.g, z.linhas)) (by
    intro b hb; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb; simp [Zone.linhas, z.rows]) (by
    intro b hb; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb; exact z.sound)
  rw [List.filter_map, List.flatMap_map, List.flatMap_map] at this
  rw [toRows_filterE, ← hz]; exact this

/-! ### Trechos em que toda linha passa

`k ≥ x` é a negação de `k < x`, menos nos nulos. Se nenhuma linha do trecho cumpre a negação e não há nulos, todas passam. -/

/-- Uma decisão segura para a negação de `p`, num trecho sem linha "nem uma coisa nem outra", diz que toda linha passa. -/
theorem todas_passam {keep : GroupStats σ → Bool} {p q : Row σ → Bool} (hs : Safe keep q) (g : GroupStats σ) (rows : List (Row σ))
    (hn : g.rows = rows.length) (hg : g.cols.Sound rows) (hk : keep g = false) (hpq : ∀ r ∈ rows, p r = false → q r = true) :
    ∀ r ∈ rows, p r = true := by
  intro r hr
  cases h : p r with
  | true => rfl
  | false => have := hs g rows hn hg hk r hr; rw [hpq r hr h] at this; cases this

/-! ## O caminho rápido (medido, sem prova) -/

/-- Estatísticas de trechos de `B` linhas, em `T` tarefas. -/
def zonas (df : DataFrame σ) (quais : String → Bool) (B T : Nat) : Array (Zone df) :=
  let nb := (df.nrows + B - 1) / B
  parCombine nb (fun b : Fin nb => if h : b.val * B + min B (df.nrows - b.val * B) ≤ df.nrows then some (Zone.de df quais (b.val * B) _ h) else none)
    (fun a z => match z with | some z => a.push z | none => a) #[] T

/-- A negação de um filtro feito de comparações, para achar trechos em que tudo passa. `none`: não sei. -/
def nega : {t : DType} → Expr σ t → GroupStats σ → Bool   -- `true`: toda linha do trecho passa com certeza
  | _, .and a b, g => nega a g && nega b g
  | _, .or a b, g => nega a g || nega b g
  | _, .cmp _ op _ _ (.col ix) (.lit (some x)), g => nunca op (g.cols.getIdx ix) x
  | _, .cmp _ op _ _ (.lit (some x)) (.col ix), g => nunca op.flip (g.cols.getIdx ix) x
  | _, _, _ => false
where
  nunca (op : CmpOp) {t : DType} (s : ColStats t) (x : t.Val) : Bool :=
    s.nulls == some 0 && !(match op with
      | .lt => s.mayGe x | .le => s.mayGt x | .gt => s.mayLe x | .ge => s.mayLt x
      | .eq => true | .ne => s.mayEq x)

/-- Índices `base + i` dos bits ligados. -/
def bitsGo (m : ByteArray) (base : UInt32) (len : USize) (i : USize) (out : ByteArray) (k : USize) : ByteArray × USize :=
  if h : i < len then
    let w := if h : i.toNat / 8 < m.size then m[i.toNat / 8] else 0
    if w == 0 && i &&& 7 == 0 && i + 8 ≤ len then
      if h8 : i < i + 8 then
        bitsGo m base len (i + 8) out k
      else (out, k)
    else
      if (w >>> (i &&& 7).toUInt8) &&& 1 != 0 then bitsGo m base len (i + 1) (Raw.wr32 out k (base + i.toUInt32)) (k + 1)
      else bitsGo m base len (i + 1) out k
  else (out, k)
termination_by len.toNat - i.toNat
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp h; have := USize.lt_iff_toNat_lt.mp h8; omega
  all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i len h]; omega)

def seqGo (base : UInt32) (len i : USize) (out : ByteArray) (k : USize) : ByteArray :=
  if h : i < len then
    seqGo base len (i + 1) (Raw.wr32 out (k + i) (base + i.toUInt32)) k
  else out
termination_by len.toNat - i.toNat
decreasing_by (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i len h]; omega)

/-- O que sobra de um trecho: um intervalo inteiro, ou índices. -/
inductive Peca where
  | tudo (lo len : Nat)
  | linhas (ix : ByteArray) (m : Nat)

def Peca.m : Peca → Nat
  | .tudo _ len => len
  | .linhas _ m => m

def pecaDe {df : DataFrame σ} (e : Expr σ .bool) (z : Zone df) : Peca :=
  if !e.mayPass z.g then .linhas .empty 0
  else if nega e z.g then .tudo z.lo z.len
  else if h : 8 * (z.lo / 8) + z.len ≤ df.nrows then
    let c := e.evalBlock df (z.lo / 8) z.len h
    let bits := trueBits (by have := df.small; omega) c
    let r := bitsGo (Buf.bytes bits) (UInt32.ofNat z.lo) z.len.toUSize 0 (Raw.zeros32 z.len) 0
    .linhas r.1 r.2.toNat
  else .linhas .empty 0

/-- `w` bytes por valor: as linhas `ix[i..m)` de `a`, a partir da posição `k` de `out`. -/
def copiaIx (w : Nat) (a ix : ByteArray) (m i : USize) (out : ByteArray) (k : USize) : ByteArray :=
  if h : i < m then
    let r := (Raw.rd32 ix i).toUSize
    copiaIx w a ix m (i + 1) (if w == 8 then Raw.wr64 out (k + i) (Raw.rd64 a r) else Raw.wr32 out (k + i) (Raw.rd32 a r)) k
  else out
termination_by m.toNat - i.toNat
decreasing_by (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i m h]; omega)

/-- Junta pedaços prontos num buffer só. -/
def junta (ps : List (Nat × Task ByteArray)) (bytes : Nat) : ByteArray :=
  (ps.foldl (fun (o, k) (b, t) => (t.get.copySlice 0 o k b false, k + b)) (ByteArray.replicate bytes 0, 0)).1

/-- Os bytes de um buffer de 4 ou 8 bytes por valor. -/
def brutos : (l : Layout) → {n : Nat} → l.Store n → ByteArray
  | .w64, _, d => Buf.bytes (α := UInt64) d
  | .w32, _, d => Buf.bytes (α := UInt32) d
  | _, _, _ => .empty

/-- As linhas das peças, coluna a coluna, intervalos inteiros por `memcpy`. Só colunas de 4 e 8 bytes sem nulos. -/
def colsZ (grupos : Array (Array Peca × Nat)) (m : Nat) (T : Nat) : {σ : Schema} → {n : Nat} → Cols σ n → Except String (Cols σ m)
  | [], _, .nil => .ok .nil
  | (_, t) :: _, _, .cons nm c cs => do
    let w := match t.layout with | .w64 => 8 | .w32 => 4 | _ => 0
    if w == 0 || c.valid.isSome then throw "protótipo: só 4 e 8 bytes, sem nulos"
    let a : ByteArray := brutos t.layout c.data
    let faz := fun (ps : Array Peca) (mm : Nat) =>
      (ps.foldl (fun (o, k) p => match p with
        | .tudo lo len => (a.copySlice (lo * w) o (k * w) (len * w) false, k + len)
        | .linhas ix m => (if m == 0 then o else copiaIx w a ix m.toUSize 0 o k.toUSize, k + m)) (ByteArray.replicate (mm * w) 0, 0)).1
    let vals := match T, grupos[0]? with
      | 1, some (ps, mm) => faz ps mm
      | _, _ => junta (grupos.toList.map fun (ps, mm) => (mm * w, Task.spawn fun _ => faz ps mm)) (m * w)
    pure (.cons nm (← mkColumn t m { vals, offs := .empty, valid := none }) (← colsZ grupos m T cs))

/-- `filterE` com os trechos `zs`. -/
def filtraZ (df : DataFrame σ) (e : Expr σ .bool) (zs : Array (Zone df)) (T : Nat) : Except String (DataFrame σ) := do
  -- o trabalho está nos trechos que `mayPass` deixa: são eles que se dividem entre as tarefas
  let vivos := zs.filter fun z => e.mayPass z.g
  let T := if vivos.foldl (fun s z => s + z.len) 0 < 65536 then 1 else T
  let grupo := fun t => (((vivos.extract (cut vivos.size T t) (cut vivos.size T (t + 1))).map (pecaDe e)))
  let ts : List (Task (Array Peca × Nat)) := (List.range T).map fun t =>
    let f := fun (_ : Unit) => let ps := grupo t; (ps, ps.foldl (· + ·.m) 0)
    if T == 1 then Task.pure (f ()) else Task.spawn f
  let gs := (ts.map (·.get)).toArray
  let m := gs.foldl (· + ·.2) 0
  if h : m * 8 < USize.size then pure ⟨m, ← colsZ gs m T df.cols, h⟩ else throw "grande demais"

/-- Mínimo e máximo de uma coluna, dos trechos. -/
def minMaxZ {df : DataFrame σ} (zs : Array (Zone df)) {t : DType} (ix : Idx σ t) : Option (t.Val × t.Val) :=
  zs.foldl (fun r z => let s := z.g.cols.getIdx ix
    match r, s.lo, s.hi with
    | none, some a, some b => some (a, b)
    | some (a, b), some a', some b' => some (if t.ordLt a' a then a' else a, if t.ordLt b b' then b' else b)
    | r, _, _ => r) none

/-! ### Ordem -/

/-- `x i ≤ x (i + 1)` para `i` em `[i, hi)`; para na primeira falha. -/
def ordGo (a : ByteArray) (hi i : USize) (ant : UInt64) : Bool :=
  if h : i < hi then
    let v := Raw.rd64 a i
    if v.toInt64 < ant.toInt64 then false else ordGo a hi (i + 1) v
  else true
termination_by hi.toNat - i.toNat
decreasing_by (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega)

/-- A coluna de 64 bits está em ordem? -/
def emOrdem (a : ByteArray) (n T : Nat) : Bool :=
  if T ≤ 1 then ordGo a n.toUSize 1 (Raw.rd64 a 0)
  else
    let ts := (List.range T).map fun t => Task.spawn fun _ =>
      let lo := cut n T t
      ordGo a (cut n T (t + 1)).toUSize lo.toUSize (Raw.rd64 a (lo - 1).toUSize)
    ts.all (·.get)

/-- Os trechos permitem a ordem? Se o máximo de um passa do mínimo do seguinte, a coluna não está em ordem. -/
def trechosEmOrdem {df : DataFrame σ} (zs : Array (Zone df)) {t : DType} (ix : Idx σ t) : Bool :=
  (List.range (zs.size - 1)).all fun i => match zs[i]?, zs[i + 1]? with
    | some a, some b => match (a.g.cols.getIdx ix).hi, (b.g.cols.getIdx ix).lo with
      | some x, some y => !t.ordLt y x
      | _, _ => false
    | _, _ => false

end Estudo
