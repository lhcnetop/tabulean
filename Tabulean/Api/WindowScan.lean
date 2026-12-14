import Tabulean.Api.Window

/-! # Mais janelas: `diff`, `pct_change`, `cum_max`, `cum_min`, `cum_count`, `forward_fill`, `backward_fill`

* `diff` e `pct_change` são uma conta entre cada linha e a `n` antes dela (`diffList`): o kernel é o de `shift`
  seguido da versão por coluna da conta.
* As outras são uma passada com estado (`scanList`). O kernel de `cum_max`, `cum_min` e `forward_fill` guarda, para cada
  partição, **qual linha** tem o valor escolhido até ali, e no fim copia essas linhas. Vale para todo tipo de coluna.
* `backward_fill` e `reverse := true` são a mesma passada do fim para o começo (`WinKern.rev`). -/

namespace Tabulean

/-! ## As funções sobre listas -/

section
variable {α β γ S : Type}

/-- `g x y` entre cada valor `x` e o valor `y` que está `n` posições antes; nulo se faltar um dos dois. -/
def diffList (g : α → α → Option β) (n : Int) (xs : List (Option α)) : List (Option β) :=
  List.zipWith (fun a b => match a, b with | some x, some y => g x y | _, _ => none) xs (shiftList n xs)

/-- **Especificação de `diff`**: a posição `i` recebe `g x y`, com `x` na posição `i` e `y` na posição `i - n`. -/
theorem getElem?_diffList (g : α → α → Option β) (n : Int) (xs : List (Option α)) (i : Nat) (hi : i < xs.length) :
    (diffList g n xs)[i]? = some (match xs[i]?.join, (if 0 ≤ (i : Int) - n then xs[((i : Int) - n).toNat]?.join else none) with
      | some x, some y => g x y | _, _ => none) := by
  unfold diffList
  rw [List.getElem?_zipWith, getElem?_shiftList n xs i hi, List.getElem?_eq_getElem hi]; rfl

/-- Uma passada com estado: `step` junta cada valor ao estado, e `out` dá o resultado da posição. -/
def scanGoL (step : S → Option α → S) (out : S → Option α → Option β) : S → List (Option α) → Array (Option β) → Array (Option β)
  | _, [], r => r
  | s, o :: xs, r => let s := step s o; scanGoL step out s xs (r.push (out s o))

/-- `scanGoL` como lista. -/
def scanList (step : S → Option α → S) (out : S → Option α → Option β) (s : S) (xs : List (Option α)) : List (Option β) :=
  (scanGoL step out s xs #[]).toList

theorem toList_scanGoL (step : S → Option α → S) (out : S → Option α → Option β) (s : S) (xs : List (Option α)) (r : Array (Option β)) :
    (scanGoL step out s xs r).toList = r.toList ++ scanList step out s xs := by
  unfold scanList
  induction xs generalizing s r with
  | nil => simp [scanGoL]
  | cons o xs ih => simp only [scanGoL]; rw [ih, ih _ (#[].push _)]; simp

/-- **A posição `i` depende dos valores até ela**: o estado depois deles, e o próprio valor. -/
theorem getElem?_scanList (step : S → Option α → S) (out : S → Option α → Option β) (s : S) (xs : List (Option α)) (i : Nat) :
    (scanList step out s xs)[i]? = xs[i]?.map fun o => out ((xs.take (i + 1)).foldl step s) o := by
  induction xs generalizing s i with
  | nil => simp [scanList, scanGoL]
  | cons o xs ih =>
    unfold scanList; simp only [scanGoL]; rw [toList_scanGoL]
    cases i <;> simp [ih]

theorem length_scanList (step : S → Option α → S) (out : S → Option α → Option β) (s : S) (xs : List (Option α)) :
    (scanList step out s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => simp [scanList, scanGoL]
  | cons o xs ih => unfold scanList; simp only [scanGoL]; rw [toList_scanGoL]; simp [ih]

/-- O escolhido entre o de antes e o novo: `better a x` diz se `x` toma o lugar de `a`. Nulo não toma. -/
def pick (better : α → α → Bool) : Option α → Option α → Option α
  | a, none => a
  | none, some x => some x
  | some a, some x => if better a x then some x else some a

/-- O valor escolhido até cada posição. Com `keep`, onde a entrada é nula o resultado é nulo. -/
def pickList (better : α → α → Bool) (keep : Bool) (xs : List (Option α)) : List (Option α) :=
  scanList (pick better) (fun s o => if keep && o.isNone then none else s) none xs

/-- Quantos valores não nulos até cada posição. -/
def countList (xs : List (Option α)) : List (Option Int64) :=
  scanList (fun (s : Int64) o => if o.isSome then s + 1 else s) (fun s _ => some s) 0 xs

/-- **Especificação de `forward_fill`**: o último valor não nulo até a posição. -/
theorem getElem?_fill (xs : List (Option α)) (i : Nat) (hi : i < xs.length) :
    (pickList (fun _ _ => true) false xs)[i]? = some ((xs.take (i + 1)).filterMap id).getLast? := by
  have key : ∀ (l : List (Option α)) (s : Option α), l.foldl (pick fun _ _ => true) s = (l.filterMap id).getLast?.or s := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons o l ih =>
      intro s
      rw [List.foldl_cons, ih]
      cases o with
      | none => simp [pick]
      | some x =>
        have : pick (fun _ _ => true) s (some x) = some x := by cases s <;> rfl
        rw [this, List.filterMap_cons]
        simp only [id, List.getLast?_cons]
        cases (l.filterMap id).getLast? <;> rfl
  unfold pickList
  rw [getElem?_scanList, List.getElem?_eq_getElem hi, key]; simp

/-- **Especificação de `cum_count`**. -/
theorem getElem?_countList (xs : List (Option α)) (i : Nat) (hi : i < xs.length) :
    (countList xs)[i]? = some (some (Int64.ofNat ((xs.take (i + 1)).filterMap id).length)) := by
  have key : ∀ (l : List (Option α)) (s : Int64), l.foldl (fun (s : Int64) o => if o.isSome then s + 1 else s) s =
      s + Int64.ofNat (l.filterMap id).length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons o l ih =>
      intro s
      rw [List.foldl_cons, ih]
      cases o with
      | none => simp
      | some x => simp [Int64.ofNat_add, Int64.add_assoc, Int64.add_comm 1]
  unfold countList
  rw [getElem?_scanList, List.getElem?_eq_getElem hi, key]; simp

/-- O escolhido é um dos valores, e nenhum dos outros o venceria, se `better` for uma ordem: `worse a x` quer dizer que `a` é
pior que `x`, e quem não é trocado não é pior. -/
theorem foldl_pick (better worse : α → α → Bool) (htrans : ∀ a b c, worse a b = false → worse b c = false → worse a c = false)
    (hrefl : ∀ a, worse a a = false) (h1 : ∀ a x, better a x = true → worse x a = false) (h2 : ∀ a x, better a x = false → worse a x = false)
    (l : List (Option α)) (s : Option α) :
    (∀ m, l.foldl (pick better) s = some m → (some m = s ∨ some m ∈ l) ∧ (∀ a, s = some a → worse m a = false) ∧ ∀ x, some x ∈ l → worse m x = false) ∧
    (l.foldl (pick better) s = none → s = none ∧ ∀ x, some x ∉ l) := by
  induction l generalizing s with
  | nil => refine ⟨fun m h => ⟨.inl h.symm, fun a ha => ?_, by simp⟩, fun h => ⟨h, by simp⟩⟩; cases h.symm.trans ha; exact hrefl _
  | cons o l ih =>
    rw [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (pick better s o)
    cases o with
    | none =>
      have e : pick better s none = s := by cases s <;> rfl
      rw [e] at i1 i2 ⊢
      refine ⟨fun m h => ?_, fun h => ?_⟩
      · obtain ⟨a1, a2, a3⟩ := i1 m h
        exact ⟨a1.imp id (List.mem_cons_of_mem _), a2, fun x hx => a3 x (by simpa using hx)⟩
      · obtain ⟨a1, a2⟩ := i2 h
        exact ⟨a1, fun x hx => a2 x (by simpa using hx)⟩
    | some x =>
      obtain ⟨y, hy, hy1, hy2, hy3⟩ : ∃ y, pick better s (some x) = some y ∧ (some y = s ∨ y = x) ∧ worse y x = false ∧ ∀ a, s = some a → worse y a = false := by
        cases s with
        | none => exact ⟨x, rfl, .inr rfl, hrefl _, by simp⟩
        | some a =>
          by_cases hb : better a x = true
          · exact ⟨x, by simp [pick, hb], .inr rfl, hrefl _, fun b hb' => by cases hb'; exact h1 _ _ hb⟩
          · exact ⟨a, by simp [pick, hb], .inl rfl, h2 _ _ (by simpa using hb), fun b hb' => by cases hb'; exact hrefl _⟩
      rw [hy] at i1 i2 ⊢
      refine ⟨fun m h => ?_, fun h => by have := (i2 h).1; cases this⟩
      obtain ⟨a1, a2, a3⟩ := i1 m h
      have hm := a2 y rfl
      refine ⟨?_, fun a ha => htrans _ _ _ hm (hy3 a ha), fun z hz => ?_⟩
      · rcases a1 with a1 | a1
        · cases a1
          rcases hy1 with hy1 | hy1
          · exact .inl hy1
          · exact .inr (by rw [hy1]; exact List.mem_cons_self ..)
        · exact .inr (List.mem_cons_of_mem _ a1)
      · rcases List.mem_cons.mp hz with hz | hz
        · cases hz; exact htrans _ _ _ hm hy2
        · exact a3 z hz

end

/-! ## De trás para a frente -/

namespace Parts
variable {n : Nat}

/-- As mesmas partições, com as linhas na ordem inversa. -/
def rev (p : Parts n) : Parts n :=
  { ng := p.ng, small := p.small
    gid := Buf.ofFn n (fun i => p.gid.get i.rev) (by rw [← p.gid.size_eq]; exact p.gid.lt_usize)
    lt := fun i => by rw [Buf.get_ofFn]; exact p.lt _ }

theorem g_rev (p : Parts n) (i : Fin n) : p.rev.g i = p.g i.rev := by unfold g rev; simp

theorem rows_rev (p : Parts n) (i : Fin n) : p.rev.rows i.rev = (p.rows i).reverse.map Fin.rev := by
  have e : List.finRange n = (List.finRange n).reverse.map Fin.rev := by
    rw [List.finRange_reverse, List.map_map]; simp [Function.comp_def]
  unfold rows
  conv => lhs; rw [e]
  rw [List.filter_map, ← List.filter_reverse]
  congr 1
  apply List.filter_congr
  intro x _
  simp [g_rev]

theorem length_before_rev (p : Parts n) (i : Fin n) : (p.rev.before i.rev).length = (p.rows i).length - 1 - (p.before i).length := by
  have h1 := p.rev.length_before_lt i.rev
  have h2 := p.length_before_lt i
  have e1 := p.rev.getElem?_rows i.rev
  have e2 := p.getElem?_rows i
  rw [rows_rev] at e1 h1
  simp only [List.length_map, List.length_reverse] at h1
  have nd : (p.rows i).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  rw [List.getElem?_map, List.getElem?_reverse h1] at e1
  obtain ⟨x, hx, hx2⟩ := Option.map_eq_some_iff.mp e1
  have hx2 : x = i := by rw [← Fin.rev_rev x, hx2, Fin.rev_rev]
  subst hx2
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨b3, b4⟩ := List.getElem?_eq_some_iff.mp e2
  have := (List.Nodup.getElem_inj nd).mp (b2.trans b4.symm)
  omega

end Parts

/-- A coluna de trás para a frente. -/
def Column.revd {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) : Column t n :=
  WinKern.takeBy c (fun i => n - 1 - i.val) h T

theorem Column.get_revd {t : DType} {n : Nat} (c : Column t n) (h) (T : Nat) (i : Fin n) : (c.revd h T).get i = c.get i.rev := by
  unfold revd
  rw [WinKern.get_takeBy, dite_eq_left (show n - 1 - i.val < n by omega)]
  congr 1; apply Fin.ext; rw [Fin.val_rev]; show n - 1 - i.val = _; omega

namespace WinKern

/-- O kernel de `g` de trás para a frente. -/
def rev {t u : DType} {g : List (Option t.Val) → List (Option u.Val)} (hg : ∀ xs, (g xs).length = xs.length)
    (K : WinKern (t := t) (u := u) fun vs => g (vs.map (·.1))) : WinKern (t := t) (u := u) fun vs => (g (vs.map (·.1)).reverse).reverse where
  run {n} c p h T := (K.run (fun _ => (c ()).revd h (tasks n T)) p.rev h T).map (·.revd h (tasks n T))
  ok {n} c p h T out e i := by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    have hb := p.length_before_lt i
    have hv : ((p.rev.rows i.rev).map fun r => (((c ()).revd h (tasks n T)).get r, r.val)).map (·.1) =
        (((p.rows i).map fun r => ((c ()).get r, r.val)).map (·.1)).reverse := by
      rw [p.rows_rev, List.map_map, List.map_map, List.map_map, ← List.map_reverse]
      congr 1; funext r
      simp [Column.get_revd]
    rw [Column.get_revd, K.ok _ _ _ _ _ ho i.rev]
    rw [hv, p.length_before_rev, List.getElem?_reverse (by rw [hg]; simpa using hb), hg]
    simp

/-! ## `diff` -/

/-- `shift` e depois a conta, por coluna. -/
def diff {t u : DType} {g : t.Val → t.Val → Option u.Val} (K : Kern2 (t := t) (u := t) (v := u) g) (k : Int) :
    WinKern (t := t) (u := u) (fun vs => diffList g k (vs.map (·.1))) where
  run c p h T := let a := c (); (shiftRun k a p h T).map fun b => K.run h (.col a) (.col b)
  ok c p h T out e i := by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    have s := shiftRun_ok k (c ()) p h T b hb i
    have hlt := p.length_before_lt i
    rw [List.map_map, getElem?_shiftList _ _ _ (by simpa using hlt)] at s
    rw [K.ok, List.map_map, getElem?_diffList _ _ _ _ (by simpa using hlt), List.getElem?_map, p.getElem?_rows]
    rw [(Opd.get_col b i).trans s, Opd.get_col (c ()) i]
    simp only [Option.map_some, Function.comp_apply, Option.join_some]
    split <;> split <;> simp_all
  one {n} c h _ := some (K.shifted (c ()) k.toNat (-k).toNat h)
  oneOk {n} c h _ out e i := by
    cases e
    have hm : ((List.finRange n).map fun r => ((c ()).get r, r.val)).map (·.1) = (List.finRange n).map (c ()).get := by rw [List.map_map]; rfl
    rw [K.get_shifted, hm, getElem?_diffList _ _ _ _ (by simp), get_shiftOne]
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < (List.finRange n).length by simp), Option.map_some, List.getElem_finRange,
      Function.comp_apply, Option.join_some]
    split <;> split <;> simp_all

/-! ## Uma passada com estado -/

theorem scan_at {S : Type} {t : DType} {β : Type} {n : Nat} (step : S → Option t.Val → S) (out : S → Option t.Val → Option β) (s : S)
    (c : Column t n) (p : Parts n) (i : Fin n) :
    ((scanList step out s (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join =
      out ((p.before i ++ [i]).foldl (fun s r => step s (c.get r)) s) (c.get i) := by
  rw [getElem?_scanList, List.map_map, List.getElem?_map, p.getElem?_rows, ← List.map_take, p.take_rows, List.foldl_map]; rfl

theorem foldl_dec {A S ι : Type} (dec : A → S) (f : A → ι → A) (g : S → ι → S) (h : ∀ a x, dec (f a x) = g (dec a) x) (l : List ι) (a : A) :
    dec (l.foldl f a) = l.foldl g (dec a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, h]

/-- O estado `s` é a linha `s - 1` (`0`: nenhuma ainda). -/
@[inline] def pickStep {t : DType} {n : Nat} (c : Column t n) (better : t.Val → t.Val → Bool) (s : UInt32) (i : Fin n) : UInt32 :=
  if c.validAt i then
    let k := s.toNat - 1
    if h : s ≠ 0 ∧ k < n then
      if c.validAt ⟨k, h.2⟩ then
        if better (t.load c.data ⟨k, h.2⟩) (t.load c.data i) then UInt32.ofNat (i.val + 1) else s
      else UInt32.ofNat (i.val + 1)
    else UInt32.ofNat (i.val + 1)
  else s

/-- O valor do estado. -/
def pickDec {t : DType} {n : Nat} (c : Column t n) (s : UInt32) : Option t.Val :=
  if h : s ≠ 0 ∧ s.toNat - 1 < n then c.get ⟨s.toNat - 1, h.2⟩ else none

theorem pickDec_step {t : DType} {n : Nat} (hn : n < 2 ^ 32) (c : Column t n) (better : t.Val → t.Val → Bool) (s : UInt32) (i : Fin n) :
    pickDec c (pickStep c better s i) = pick better (pickDec c s) (c.get i) := by
  have hi : (UInt32.ofNat (i.val + 1)).toNat = i.val + 1 := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
  have new : pickDec c (UInt32.ofNat (i.val + 1)) = c.get i := by
    unfold pickDec
    have : UInt32.ofNat (i.val + 1) ≠ 0 := fun h => by rw [h] at hi; cases hi
    simp only [hi, Nat.add_sub_cancel]
    rw [dite_eq_left ⟨this, i.isLt⟩]
  unfold pickStep
  rw [Column.get_eq_validAt (i := i)] at new ⊢
  cases hv : c.validAt i
  · simp only [Bool.false_eq_true, ite_false]; cases pickDec c s <;> rfl
  · simp only [hv, ite_true] at new ⊢
    by_cases h : s ≠ 0 ∧ s.toNat - 1 < n
    · have ds : pickDec c s = if c.validAt ⟨s.toNat - 1, h.2⟩ then some (t.load c.data ⟨s.toNat - 1, h.2⟩) else none := by
        unfold pickDec; rw [dite_eq_left h, Column.get_eq_validAt]
      rw [dite_eq_left h, ds]
      cases hw : c.validAt ⟨s.toNat - 1, h.2⟩
      · simp only [Bool.false_eq_true, ite_false]; exact new
      · simp only [hw, ite_true] at ds ⊢
        unfold pick; simp only
        split
        · exact new
        · exact ds
    · rw [dite_eq_right h, new, show pickDec c s = none from dite_eq_right h]; rfl

@[inline] def pickRun {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size)
    (T : Nat) : Option (Column t n) :=
  if n < 2 ^ 32 then
    let src := (p.scan (pickStep c better) 0 (by decide : 4 ≤ 8) h).2
    some (takeBy c (fun i => let s := src.get i; if s == 0 || (keep && !c.validAt i) then n else s.toNat - 1) h (tasks n T))
  else none

theorem pickRun_ok {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size)
    (T : Nat) (out : Column t n) (e : pickRun better keep c p h T = some out) (i : Fin n) :
    out.get i = ((pickList better keep (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join := by
  unfold pickRun at e
  split at e
  case isFalse => cases e
  rename_i hn
  cases e
  unfold pickList
  rw [scan_at, ← show pickDec c 0 = none from dite_eq_right (by simp), ← foldl_dec (pickDec c) _ _ (pickDec_step hn c better), ← p.get_scan _ _ (by decide : 4 ≤ 8) h,
    get_takeBy]
  have key : ∀ s : UInt32, (if hv : (if s == 0 || (keep && !c.validAt i) then n else s.toNat - 1) < n then c.get ⟨_, hv⟩ else none) =
      if keep && (c.get i).isNone then none else pickDec c s := by
    intro s
    have hnull : (c.get i).isNone = !c.validAt i := by rw [Column.get_eq_validAt]; cases c.validAt i <;> rfl
    rw [hnull]
    cases hk : (keep && !c.validAt i)
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false]
      unfold pickDec
      by_cases h0 : s = 0
      · subst h0; simp
      · have : (s == 0) = false := by simpa using h0
        simp only [this, Bool.false_eq_true, ite_false, ne_eq, h0, not_false_eq_true, true_and]
    · simp
  rw [← show pickDec c 0 = none from dite_eq_right (by simp)] at key
  exact key _

/-- `cum_max`, `cum_min` e `forward_fill`. -/
@[inline] def pickK {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) : WinKern (t := t) (u := t) (fun vs => pickList better keep (vs.map (·.1))) where
  run c p h T := pickRun better keep (c ()) p h T
  ok c p h T out e i := pickRun_ok better keep (c ()) p h T out e i

/-- `cum_count`. -/
def countK {t : DType} : WinKern (t := t) (u := .int64) (fun vs => countList (vs.map (·.1))) where
  run {n} c p h _ :=
    let c := c ()
    some (Column.mk (t := .int64) (p.scan (fun (s : UInt64) i => if c.validAt i then s + 1 else s) 0 (Nat.le_refl 8) h).2 none)
  ok c p h _ out e i := by
    cases e
    unfold countList
    rw [scan_at]
    show some (UInt64.toInt64 (Buf.get _ i)) = some _
    rw [p.get_scan]
    congr 1
    refine foldl_dec UInt64.toInt64 _ _ (fun a x => ?_) _ _
    have : ((c ()).get x).isSome = (c ()).validAt x := by rw [Column.get_eq_validAt]; cases (c ()).validAt x <;> rfl
    simp only [this]
    split
    · exact UInt64.toInt64_add ..
    · rfl

end WinKern

/-! ## Máximo e mínimo -/

/-- `x` toma o lugar de `a` como máximo: não é menor, e `NaN` só vale se não há outro. No empate fica o último, como no polars. -/
@[inline] def OrdT.maxBetter {t : DType} [OrdT t] (a x : t.Val) : Bool := isNaN a || (!lt x a && !isNaN x)
/-- O mesmo para o mínimo. -/
@[inline] def OrdT.minBetter {t : DType} [OrdT t] (a x : t.Val) : Bool := isNaN a || (!lt a x && !isNaN x)

/-- `a` é pior que `x` como máximo (`max := true`) ou mínimo: `x` não é `NaN`, e `a` é `NaN` ou fica do lado errado. -/
def OrdT.worse {t : DType} [OrdT t] (max : Bool) (a x : t.Val) : Bool := !isNaN x && (isNaN a || if max then lt a x else lt x a)

theorem OrdT.pick_spec {t : DType} [OrdT t] (max : Bool) (better : t.Val → t.Val → Bool)
    (hb : ∀ a x, better a x = (isNaN a || (!(if max then lt x a else lt a x) && !isNaN x))) (xs : List (Option t.Val)) (m : t.Val)
    (h : xs.foldl (pick better) none = some m) : some m ∈ xs ∧ ∀ x, some x ∈ xs → worse max m x = false := by
  have irr : ∀ a : t.Val, lt a a = false := fun a => by
    cases e : lt a a with
    | false => rfl
    | true => exact absurd (OrdT.asymm e) (by simp [e])
  have := (foldl_pick better (worse max) (fun a b c h1 h2 => ?_) (fun a => ?_) (fun a x h1 => ?_) (fun a x h1 => ?_) xs none).1 m h
  · exact ⟨this.1.resolve_left (by simp), this.2.2⟩
  · unfold worse at *
    cases hc : isNaN c
    · cases hB : isNaN b
      · cases ha : isNaN a
        · cases max
          · simp only [hc, hB, ha, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ite_false] at h1 h2 ⊢; exact OrdT.trans_false h2 h1
          · simp only [hc, hB, ha, Bool.not_false, Bool.true_and, Bool.false_or, ite_true] at h1 h2 ⊢; exact OrdT.trans_false h1 h2
        · simp [hB, ha] at h1
      · simp [hc, hB] at h2
    · rfl
  · unfold worse; cases max <;> simp [irr]
  · rw [hb] at h1
    unfold worse
    cases hA : isNaN a
    · simp only [hA, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
      cases max <;> simp_all
    · rfl
  · rw [hb] at h1
    unfold worse
    cases hX : isNaN x
    · simp only [hX, Bool.or_eq_false_iff, Bool.not_false, Bool.and_true, Bool.not_eq_false'] at h1
      cases max
      · have := h1.2; simp only [Bool.false_eq_true, ite_false] at this; simp [h1.1, OrdT.asymm this]
      · have := h1.2; simp only [ite_true] at this; simp [h1.1, OrdT.asymm this]
    · rfl

/-- **Especificação de `cum_max`**: onde a entrada não é nula, o resultado é um dos valores até a posição, e nenhum deles é maior
(`NaN` só se todos são `NaN`). -/
theorem cumMax_spec {t : DType} [OrdT t] (xs : List (Option t.Val)) (i : Nat) (m : t.Val) (h : (pickList OrdT.maxBetter true xs)[i]? = some (some m)) :
    some m ∈ xs.take (i + 1) ∧ ∀ x, some x ∈ xs.take (i + 1) → OrdT.worse true m x = false := by
  unfold pickList at h
  rw [getElem?_scanList] at h
  obtain ⟨o, _, h⟩ := Option.map_eq_some_iff.mp h
  split at h
  · cases h
  · exact OrdT.pick_spec true _ (fun _ _ => rfl) _ _ h

/-- **Especificação de `cum_min`**. -/
theorem cumMin_spec {t : DType} [OrdT t] (xs : List (Option t.Val)) (i : Nat) (m : t.Val) (h : (pickList OrdT.minBetter true xs)[i]? = some (some m)) :
    some m ∈ xs.take (i + 1) ∧ ∀ x, some x ∈ xs.take (i + 1) → OrdT.worse false m x = false := by
  unfold pickList at h
  rw [getElem?_scanList] at h
  obtain ⟨o, _, h⟩ := Option.map_eq_some_iff.mp h
  split at h
  · cases h
  · exact OrdT.pick_spec false _ (fun _ _ => rfl) _ _ h

/-- O kernel com um laço por tipo. -/
class CumPickT (t : DType) [OrdT t] where
  maxK : WinKern (t := t) (u := t) (fun vs => pickList OrdT.maxBetter true (vs.map (·.1)))
  minK : WinKern (t := t) (u := t) (fun vs => pickList OrdT.minBetter true (vs.map (·.1)))

instance : CumPickT .bool := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .int32 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .int64 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .float64 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .float32 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .utf8 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .timestamp := ⟨.pickK _ _, .pickK _ _⟩

/-! ## Em `Expr` -/

namespace Expr
variable {σ : Schema} {t : DType}

/-- `.diff(n)`: cada valor menos o que está `n` linhas antes; nulo se faltar um dos dois. Inteiros dão a volta no tipo. -/
def diff [NumT t] (e : Expr σ t) (n : Int := 1) : WinExpr σ t :=
  { name := s!"diff[{n}]", e, f := fun vs => diffList (fun x y => some (NumT.sub x y)) n (vs.map (·.1)), P := .nil, kern := some (.diff NumT.subK n) }

/-- `.pct_change(n)`: `(x - y) / y`, com `y` o valor de `n` linhas antes. Sempre `float64`. -/
def pctChange [CastT t .float64] (e : Expr σ t) (n : Int := 1) : WinExpr σ .float64 :=
  { name := s!"pct_change[{n}]", e := e.cast .float64,
    f := fun vs => diffList (α := Float) (β := Float) (fun x y => some ((x - y) / y)) n (vs.map (·.1)), P := .nil,
    kern := some (.diff (t := .float64) (u := .float64) (.total (t := .float64) (u := .float64) (v := .float64) (fun x y => (x - y) / y)) n) }

/-- Uma janela de passada, do começo ou do fim. -/
def scanWin {u : DType} (e : Expr σ t) (nome : String) (g : List (Option t.Val) → List (Option u.Val)) (hg : ∀ xs, (g xs).length = xs.length)
    (K : WinKern (t := t) (u := u) fun vs => g (vs.map (·.1))) (reverse : Bool) : WinExpr σ u :=
  match reverse with
  | false => { name := nome, e, f := fun vs => g (vs.map (·.1)), P := .nil, kern := some K }
  | true => { name := nome ++ "[reverse]", e, f := fun vs => (g (vs.map (·.1)).reverse).reverse, P := .nil, kern := some (K.rev hg) }

/-- `.cum_max(reverse)`: o maior valor até a linha; nulo onde a entrada é nula. `NaN` só aparece enquanto não há outro valor. -/
def cumMax [OrdT t] [C : CumPickT t] (e : Expr σ t) (reverse : Bool := false) : WinExpr σ t :=
  e.scanWin "cum_max" (pickList OrdT.maxBetter true) (fun _ => length_scanList ..) C.maxK reverse
/-- `.cum_min(reverse)`. -/
def cumMin [OrdT t] [C : CumPickT t] (e : Expr σ t) (reverse : Bool := false) : WinExpr σ t :=
  e.scanWin "cum_min" (pickList OrdT.minBetter true) (fun _ => length_scanList ..) C.minK reverse
/-- `.cum_count(reverse)`: quantos valores não nulos até a linha. -/
def cumCount (e : Expr σ t) (reverse : Bool := false) : WinExpr σ .int64 :=
  e.scanWin "cum_count" countList (fun _ => length_scanList ..) .countK reverse
/-- `.forward_fill()`: cada nulo recebe o último valor não nulo antes dele. -/
def forwardFill (e : Expr σ t) : WinExpr σ t :=
  e.scanWin "forward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _) false
/-- `.backward_fill()`: cada nulo recebe o próximo valor não nulo. -/
def backwardFill (e : Expr σ t) : WinExpr σ t :=
  e.scanWin "backward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _) true

end Expr
end Tabulean
