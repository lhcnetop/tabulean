import Tabulean.Api.Window
import Tabulean.Compute.ScanPar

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
  one {n} c h T := (K.one (fun _ => (c ()).revd h (tasks n T)) h T).map (·.revd h (tasks n T))
  oneOk {n} c h T out e i := by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp e
    have hv : ((List.finRange n).map fun r => (((c ()).revd h (tasks n T)).get r, r.val)).map (·.1) =
        (((List.finRange n).map fun r => ((c ()).get r, r.val)).map (·.1)).reverse := by
      rw [List.map_map, List.map_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
      congr 1; funext r
      simp [Column.get_revd]
    rw [Column.get_revd, K.oneOk _ _ _ _ ho i.rev, hv, List.getElem?_reverse (by rw [hg]; simp), hg]
    simp only [List.length_reverse, List.length_map, List.length_finRange, Fin.val_rev]
    congr 2; omega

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

/-- O estado `s` é a linha `s - 1` (`0`: nenhuma ainda). `cmp k i`: a linha `i` toma o lugar da linha `k`? -/
@[inline] def pickStepC {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (s : UInt32) (i : Fin n) : UInt32 :=
  if c.validAt i then
    let k := s.toNat - 1
    if h : s ≠ 0 ∧ k < n then
      if c.validAt ⟨k, h.2⟩ then
        if cmp ⟨k, h.2⟩ i then UInt32.ofNat (i.val + 1) else s
      else UInt32.ofNat (i.val + 1)
    else UInt32.ofNat (i.val + 1)
  else s

/-- `pickStepC` que compara os valores. -/
@[inline] def pickStep {t : DType} {n : Nat} (c : Column t n) (better : t.Val → t.Val → Bool) (s : UInt32) (i : Fin n) : UInt32 :=
  pickStepC c (fun k i => better (t.load c.data k) (t.load c.data i)) s i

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
  unfold pickStep pickStepC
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

theorem pickDec_stepC {t : DType} {n : Nat} (hn : n < 2 ^ 32) (c : Column t n) (better : t.Val → t.Val → Bool) (cmp : Fin n → Fin n → Bool)
    (hc : ∀ k i, cmp k i = better (t.load c.data k) (t.load c.data i)) (s : UInt32) (i : Fin n) :
    pickDec c (pickStepC c cmp s i) = pick better (pickDec c s) (c.get i) := by
  obtain rfl : cmp = fun k i => better (t.load c.data k) (t.load c.data i) := funext fun k => funext fun i => hc k i
  exact pickDec_step hn c better s i

/-- As linhas escolhidas `src`, copiadas. -/
@[inline] def pickTake {t : DType} (keep : Bool) {n : Nat} (c : Column t n) (src : Buf UInt32 n) (h : n * 8 < USize.size) (T : Nat) : Column t n :=
  takeBy c (fun i => let s := src.get i; if s == 0 || (keep && !c.validAt i) then n else s.toNat - 1) h T

theorem get_pickTake {t : DType} (keep : Bool) {n : Nat} (c : Column t n) (src : Buf UInt32 n) (h) (T : Nat) (i : Fin n) :
    (pickTake keep c src h T).get i = if keep && (c.get i).isNone then none else pickDec c (src.get i) := by
  unfold pickTake
  rw [get_takeBy]
  generalize src.get i = s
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

@[inline] def pickRun {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size)
    (T : Nat) : Option (Column t n) :=
  if n < 2 ^ 32 then
    let src := (p.scan (pickStep c better) 0 (by decide : 4 ≤ 8) h).2
    some (pickTake keep c src h (tasks n T))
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
    get_pickTake, show pickDec c 0 = none from dite_eq_right (by simp)]

/-! ### Sem partições: em paralelo, e direto para a saída -/

/-- A última linha com valor antes de `k`, a partir de `lo`, mais um. -/
def ultimo {n : Nat} (valid : Fin n → Bool) (lo : Nat) : (k : Nat) → k ≤ n → UInt32
  | 0, _ => 0
  | k + 1, h => if k < lo then 0 else if valid ⟨k, h⟩ then UInt32.ofNat (k + 1) else ultimo valid lo k (by omega)

/-- O estado depois da linha `r - 1`, se `r` não é zero. -/
@[inline] def pickJunta {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (s r : UInt32) : UInt32 :=
  if h : r ≠ 0 ∧ r.toNat - 1 < n then pickStepC c cmp s ⟨r.toNat - 1, h.2⟩ else s

/-- O resumo de um bloco: com `fim`, a última linha com valor; sem, a passada que começa vazia. Só serve de palpite (`Buf.scanT`). -/
@[inline] def pickResumo {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (b : Fin (nBlocks n)) : UInt32 :=
  if fim then ultimo c.validAt (b.val * blockSize) (min n ((b.val + 1) * blockSize)) (Nat.min_le_left ..)
  else foldR (pickStepC c cmp) (b.val * blockSize) ((b.val + 1) * blockSize) 0

/-- A palavra da linha escolhida. Sem escolhida, uma palavra qualquer. -/
@[inline] def pickWord {α : Type} [Word α] {n : Nat} (b : Buf α n) (s : UInt32) (i : Fin n) : α :=
  if h : s.toNat - 1 < n then b.get ⟨s.toNat - 1, h⟩ else b.get i

/-- As palavras escolhidas, escritas na própria passada. -/
@[inline] def pickBuf {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (h : n * 8 < USize.size) (T : Nat)
    {α : Type} [Word α] [Cat.WordAppend α] (hw : Word.width α ≤ 8) (b : Buf α n) : Buf α n :=
  Buf.scanT (pickStepC c cmp) (pickWord b) 0 (pickResumo c cmp fim) (pickJunta c cmp) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) h) T

/-- `pickBuf` para os valores que são palavras; `none` para os outros. -/
@[inline] def pickStore {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (h : n * 8 < USize.size) (T : Nat) :
    (l : Layout) → l.Store n → Option (l.Store n)
  | .w8, d => some (pickBuf c cmp fim h T (α := UInt8) (by decide) d)
  | .w16, d => some (pickBuf c cmp fim h T (α := UInt16) (by decide) d)
  | .w32, d => some (pickBuf c cmp fim h T (α := UInt32) (by decide) d)
  | .w64, d => some (pickBuf c cmp fim h T (α := UInt64) (by decide) d)
  | _, _ => none

@[inline] def pickData {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (h : n * 8 < USize.size) (T : Nat) :
    Option (t.Store n) := pickStore c cmp fim h T t.layout c.data

theorem load_pickStore {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (h) (T : Nat) (l : Layout) (s d : l.Store n)
    (e : pickStore c cmp fim h T l s = some d) (i : Fin n) (hk : (foldR (pickStepC c cmp) 0 (i.val + 1) 0).toNat - 1 < n) :
    l.load d i = l.load s ⟨_, hk⟩ := by
  have key : ∀ {α : Type} [Word α] [Cat.WordAppend α] (b : Buf α n) (hw : n * Word.width α < USize.size),
      (Buf.scanT (pickStepC c cmp) (pickWord b) 0 (pickResumo c cmp fim) (pickJunta c cmp) hw T).get i = b.get ⟨_, hk⟩ := by
    intro α _ _ b hw
    rw [Buf.get_scanT]; exact dite_eq_left hk
  unfold pickStore at e
  cases l <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e
  · exact key (α := UInt8) s _
  · exact key (α := UInt16) s _
  · exact key (α := UInt32) s _
  · exact key (α := UInt64) s _

theorem load_pickData {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (fim : Bool) (h) (T : Nat) (d : t.Store n)
    (e : pickData c cmp fim h T = some d) (i : Fin n) (hk : (foldR (pickStepC c cmp) 0 (i.val + 1) 0).toNat - 1 < n) :
    t.load d i = t.load c.data ⟨_, hk⟩ := by
  rw [t.load_eq, t.load_eq, load_pickStore c cmp fim h T t.layout c.data d e i hk]

/-- A primeira linha tem valor? -/
@[inline] def comeca {t : DType} {n : Nat} (c : Column t n) : Bool := if h0 : 0 < n then c.validAt ⟨0, h0⟩ else false

/-- A janela sobre a tabela inteira. Se cada linha com resultado tem de onde tirar o valor, uma passada só; senão, as linhas e depois a cópia. -/
@[inline] def pickOne {t : DType} {n : Nat} (c : Column t n) (cmp : Fin n → Fin n → Bool) (keep fim : Bool) (h : n * 8 < USize.size)
    (T : Nat) : Option (Column t n) :=
  if n < 2 ^ 32 then
    let T := tasks n T
    match if keep || comeca c then pickData c cmp fim h T else none with
    | some d => some ⟨d, if keep then c.valid else none⟩
    | none => some (pickTake keep c (Buf.scanT (pickStepC c cmp) (fun s _ => s) 0 (pickResumo c cmp fim) (pickJunta c cmp) (by show _ * 4 < _; omega) T) h T)
  else none

theorem foldR_take {β : Type} {n : Nat} (f : β → Fin n → β) (m : Nat) (hm : m ≤ n) (a : β) : foldR f 0 m a = ((List.finRange n).take m).foldl f a := by
  induction m with
  | zero => rw [foldR_stop _ _ _ _ (by omega)]; simp
  | succ m ih =>
    rw [foldR_split f 0 m (m + 1) a (Nat.zero_le _) (by omega), ih (by omega), foldR_step f m _ _ (by omega) (by omega), foldR_stop _ _ _ _ (by omega),
      List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by rw [List.length_finRange]; omega)]
    simp

theorem pickOne_ok {t : DType} {n : Nat} (c : Column t n) (better : t.Val → t.Val → Bool) (cmp : Fin n → Fin n → Bool)
    (hc : ∀ k i, cmp k i = better (t.load c.data k) (t.load c.data i)) (keep fim : Bool) (h : n * 8 < USize.size)
    (T : Nat) (out : Column t n) (e : pickOne c cmp keep fim h T = some out) (i : Fin n) :
    out.get i = ((pickList better keep (((List.finRange n).map fun r => (c.get r, r.val)).map (·.1)))[i.val]?).join := by
  unfold pickOne at e
  split at e
  case isFalse => cases e
  rename_i hn
  have d0 : pickDec c 0 = none := dite_eq_right (by simp)
  have dec : ∀ m ≤ n, pickDec c (foldR (pickStepC c cmp) 0 m 0) = ((List.finRange n).take m).foldl (fun s r => pick better s (c.get r)) none := by
    intro m hm
    rw [foldR_take _ _ hm, foldl_dec (pickDec c) (pickStepC c cmp) (fun s r => pick better s (c.get r)) (pickDec_stepC hn c better cmp hc), d0]
  have rhs : ((pickList better keep (((List.finRange n).map fun r => (c.get r, r.val)).map (·.1)))[i.val]?).join =
      if keep && (c.get i).isNone then none else pickDec c (foldR (pickStepC c cmp) 0 (i.val + 1) 0) := by
    unfold pickList
    rw [getElem?_scanList, List.map_map, List.getElem?_map, List.getElem?_eq_getElem (by simp), ← List.map_take, List.foldl_map, dec _ i.isLt]
    simp
  rw [rhs]
  simp only at e
  split at e
  · rename_i d hd
    split at hd
    case isFalse => cases hd
    rename_i hk
    cases e
    -- onde há resultado, o estado é uma linha
    have done : ∀ s, (foldR (pickStepC c cmp) 0 (i.val + 1) 0) = s → (pickDec c s).isSome = true → some (t.load d i) = pickDec c s := by
      intro s hs hsome
      have e1 : s ≠ 0 ∧ s.toNat - 1 < n := by
        by_cases h1 : s ≠ 0 ∧ s.toNat - 1 < n
        · exact h1
        · rw [show pickDec c s = none from dite_eq_right h1] at hsome; cases hsome
      have e2 : pickDec c s = c.get ⟨s.toNat - 1, e1.2⟩ := dite_eq_left e1
      rw [load_pickData c cmp fim h _ d hd i (by rw [hs]; exact e1.2)]
      subst hs
      rw [e2] at hsome ⊢
      rw [Column.get_eq_validAt] at hsome ⊢
      split at hsome
      · rename_i hv; rw [ite_eq_left hv]
      · cases hsome
    have hlast : pickDec c (foldR (pickStepC c cmp) 0 (i.val + 1) 0) = pick better (pickDec c (foldR (pickStepC c cmp) 0 i.val 0)) (c.get i) := by
      rw [foldR_split _ 0 i.val (i.val + 1) 0 (Nat.zero_le _) (by omega), foldR_step _ i.val _ _ (by omega) i.isLt, foldR_stop _ _ _ _ (by omega), pickDec_stepC hn c better cmp hc]
    have psome : ∀ (a : Option t.Val) x, (pick better a x).isSome = (a.isSome || x.isSome) := by
      intro a x; cases a <;> cases x <;> simp only [pick] <;> first | rfl | (split <;> rfl)
    cases keep with
    | true =>
      simp only [Bool.true_and, ite_true]
      rw [Column.get_eq_validAt]
      have hv : (Column.mk d c.valid).validAt i = c.validAt i := rfl
      rw [hv]
      cases hc : c.validAt i with
      | false => rw [Column.get_eq_validAt, hc]; rfl
      | true =>
        have hg : (c.get i).isSome = true := by rw [Column.get_eq_validAt, hc]; rfl
        rw [ite_eq_left rfl, ite_eq_right (by cases hx : c.get i <;> simp_all)]
        exact done _ rfl (by rw [hlast, psome, hg, Bool.or_true])
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      simp only [Bool.false_or, comeca] at hk
      split at hk
      case isFalse => cases hk
      rename_i h0
      have hall : ∀ m, m < n → (pickDec c (foldR (pickStepC c cmp) 0 (m + 1) 0)).isSome = true := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [foldR_step _ 0 _ _ (by omega) h0, foldR_stop _ _ _ _ (by omega), pickDec_stepC hn c better cmp hc, psome, Column.get_eq_validAt, hk]; simp
        | succ m ih =>
          intro hm
          rw [foldR_split _ 0 (m + 1) (m + 2) 0 (Nat.zero_le _) (by omega), foldR_step _ (m + 1) _ _ (by omega) hm, foldR_stop _ _ _ _ (by omega),
            pickDec_stepC hn c better cmp hc, psome, ih (by omega)]; rfl
      exact done _ rfl (hall _ i.isLt)
  · cases e
    rw [get_pickTake, Buf.get_scanT]

/-- `cum_max`, `cum_min` e `forward_fill`. `cmp` compara duas linhas como `better` compara os valores delas, e só é usado sem partições. -/
@[inline] def pickK {t : DType} (better : t.Val → t.Val → Bool) (keep : Bool) (fim : Bool := false)
    (cmp : {n : Nat} → Column t n → Fin n → Fin n → Bool := fun c k i => better (t.load c.data k) (t.load c.data i))
    (hc : ∀ {n : Nat} (c : Column t n) (k i : Fin n), cmp c k i = better (t.load c.data k) (t.load c.data i) := by intros; rfl) : WinKern (t := t) (u := t) (fun vs => pickList better keep (vs.map (·.1))) where
  run c p h T := pickRun better keep (c ()) p h T
  ok c p h T out e i := pickRun_ok better keep (c ()) p h T out e i
  one c h T := let c := c (); pickOne c (cmp c) keep fim h T
  oneOk c h T out e i := pickOne_ok (c ()) better (cmp (c ())) (hc (c ())) keep fim h T out e i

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
instance : CumPickT .int8 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .int16 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .uint8 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .uint16 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .uint32 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .uint64 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .float64 where
  maxK := .pickK _ _ (cmp := fun c k i => decide (Float64Key.okey 0 (Buf.get c.data k) ≤ Float64Key.okey 0 (Buf.get c.data i)))
    (hc := fun _ _ _ => Float64Key.okey_max _ _)
  minK := .pickK _ _ (cmp := fun c k i => decide (Float64Key.okey 0xFFFFFFFFFFFFFFFF (Buf.get c.data i) ≤ Float64Key.okey 0xFFFFFFFFFFFFFFFF (Buf.get c.data k)))
    (hc := fun _ _ _ => Float64Key.okey_min _ _)
instance : CumPickT .float32 where
  maxK := .pickK _ _ (cmp := fun c k i => decide (Float32Key.okey 0 (Buf.get c.data k) ≤ Float32Key.okey 0 (Buf.get c.data i)))
    (hc := fun _ _ _ => Float32Key.okey_max _ _)
  minK := .pickK _ _ (cmp := fun c k i => decide (Float32Key.okey 0xFFFFFFFF (Buf.get c.data i) ≤ Float32Key.okey 0xFFFFFFFF (Buf.get c.data k)))
    (hc := fun _ _ _ => Float32Key.okey_min _ _)
instance : CumPickT .utf8 := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .timestamp := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .date := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .timestampMs := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .timestampNs := ⟨.pickK _ _, .pickK _ _⟩
instance : CumPickT .time := ⟨.pickK _ _, .pickK _ _⟩
instance {p s ok} : CumPickT (.decimal p s ok) := ⟨.pickK _ _, .pickK _ _⟩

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
  e.scanWin "forward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _ true) false
/-- `.backward_fill()`: cada nulo recebe o próximo valor não nulo. -/
def backwardFill (e : Expr σ t) : WinExpr σ t :=
  e.scanWin "backward_fill" (pickList (fun _ _ => true) false) (fun _ => length_scanList ..) (.pickK _ _ true) true

end Expr
end Tabulean
