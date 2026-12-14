import Tabulean.Api.WindowScan

/-! # Janelas rolantes: `rolling_sum`, `rolling_mean`, `rolling_min`, `rolling_max`

Cada linha recebe a conta sobre os valores não nulos das últimas `w` linhas da sua partição (`rollList`). O kernel liga cada
linha à anterior da mesma partição (`prevs`) e anda `w` passos para trás; as linhas são independentes, e rodam em blocos. -/

namespace Tabulean

section
variable {α β : Type}

/-- Na posição `i`: os valores não nulos das últimas `w` posições, **do mais novo para o mais velho**, e a conta `agg` sobre eles;
nulo se forem menos que `m`. -/
def rollList (agg : List α → Option β) (w m : Nat) (xs : List (Option α)) : List (Option β) :=
  scanList (fun s o => (o :: s).take w) (fun s _ => let vs := s.filterMap id; if vs.length < m then none else agg vs) [] xs

/-- **Especificação das janelas rolantes**. -/
theorem getElem?_rollList (agg : List α → Option β) (w m : Nat) (xs : List (Option α)) (i : Nat) :
    (rollList agg w m xs)[i]? = xs[i]?.map fun _ =>
      let vs := ((xs.take (i + 1)).reverse.take w).filterMap id
      if vs.length < m then none else agg vs := by
  have key : ∀ (l s : List (Option α)), l.foldl (fun s o => (o :: s).take w) (s.take w) = (l.reverse ++ s).take w := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons o l ih =>
      intro s
      have : (o :: s.take w).take w = (o :: s).take w := by cases w <;> simp [List.take_take]
      rw [List.foldl_cons, this, ih]; simp
  unfold rollList
  rw [getElem?_scanList]
  have := key (xs.take (i + 1)) []
  simp only [List.take_nil, List.append_nil] at this
  rw [this]

theorem length_rollList (agg : List α → Option β) (w m : Nat) (xs : List (Option α)) : (rollList agg w m xs).length = xs.length := length_scanList ..

end

/-! ## A linha anterior na partição -/

namespace Parts
variable {n : Nat}

/-- Em cada linha, a anterior da mesma partição mais um (`0` se não há), nos 32 bits altos. -/
def prevs (p : Parts n) (h : n * 8 < USize.size) : Buf UInt64 n :=
  (p.scan (fun (s : UInt64) i => s * 4294967296 + UInt64.ofNat (i.val + 1)) 0 (Nat.le_refl 8) h).2

theorem g_of_mem (p : Parts n) {i r : Fin n} (h : r ∈ p.rows i) : p.g r = p.g i := by
  unfold rows at h; simpa using (List.mem_filter.mp h).2

/-- A posição de uma linha da partição é o número de linhas antes dela. -/
theorem length_before_of (p : Parts n) {i r : Fin n} {q : Nat} (h : (p.rows i)[q]? = some r) : (p.before r).length = q := by
  have e := p.getElem?_rows r
  rw [p.rows_congr (p.g_of_mem (List.mem_of_getElem? h))] at e
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨b3, b4⟩ := List.getElem?_eq_some_iff.mp e
  exact (List.Nodup.getElem_inj (List.Pairwise.filter _ (List.nodup_finRange n))).mp (b4.trans b2.symm)

/-- `pv` dá a linha anterior mais um. -/
def IsPrev (p : Parts n) (pv : Fin n → Nat) : Prop :=
  ∀ i, pv i = match (p.before i).getLast? with | none => 0 | some r => r.val + 1

theorem isPrev_prevs (p : Parts n) (h) (h32 : n < 2 ^ 32) : p.IsPrev fun i => ((p.prevs h).get i >>> 32).toNat := by
  intro i
  have st : ∀ (s : UInt64) (i : Fin n), (s * 4294967296 + UInt64.ofNat (i.val + 1)).toNat = s.toNat % 2 ^ 32 * 2 ^ 32 + (i.val + 1) := by
    intro s i
    have : (UInt64.ofNat (i.val + 1)).toNat = i.val + 1 := UInt64.toNat_ofNat_of_lt' (by have := i.isLt; show _ < 2 ^ 64; omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, this]
    have := i.isLt
    show (s.toNat * 4294967296 % 2 ^ 64 + (i.val + 1)) % 2 ^ 64 = _
    omega
  show ((p.prevs h).get i >>> 32).toNat = _
  unfold prevs
  rw [p.get_scan, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toNat_shiftRight, st]
  have : ∀ x, x >>> ((32 : UInt64).toNat % 64) = x / 2 ^ 32 := fun x => Nat.shiftRight_eq_div_pow x 32
  rw [this]
  rcases List.eq_nil_or_concat (p.before i) with e | ⟨l, r, e⟩ <;> try rw [List.concat_eq_append] at e
  · rw [e]; have := i.isLt; simp; omega
  · rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil, st, List.getLast?_concat]
    have := i.isLt; have := r.isLt
    simp only; omega

theorem isPrev_one {p : Parts n} (h1 : p.ng = 1) : p.IsPrev fun i => i.val := by
  intro i
  have hb : p.before i = (List.finRange n).take i.val := by
    have e : ∀ j, p.g j = p.g i := fun j => by have := p.lt j; have := p.lt i; unfold Parts.g; omega
    unfold before
    rw [List.filter_eq_self.mpr fun x _ => by rw [e x]; simp]
  show i.val = _
  rw [hb]
  by_cases h0 : i.val = 0
  · rw [h0]; simp
  · have hl : ((List.finRange n).take i.val).getLast? = some ⟨i.val - 1, by omega⟩ := by
      rw [List.getLast?_eq_getElem?, List.length_take, List.length_finRange, Nat.min_eq_left (by omega), List.getElem?_take_of_lt (by omega)]
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp
    rw [hl]; simp only; omega

/-- As `w` linhas até `j - 1`, andando para trás. -/
def walk (pv : Fin n → Nat) : Nat → Nat → List (Fin n)
  | 0, _ => []
  | w + 1, j => if h : 0 < j ∧ j - 1 < n then ⟨j - 1, h.2⟩ :: walk pv w (pv ⟨j - 1, h.2⟩) else []

theorem walk_eq (p : Parts n) {pv : Fin n → Nat} (hp : p.IsPrev pv) (w : Nat) (i : Fin n) : walk pv w (i.val + 1) = (p.before i ++ [i]).reverse.take w := by
  induction w generalizing i with
  | zero => simp [walk]
  | succ w ih =>
    unfold walk
    rw [dite_eq_left ⟨by omega, by simp⟩]
    simp only [Nat.add_sub_cancel, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.take_succ_cons]
    congr 1
    rw [hp i]
    rcases List.eq_nil_or_concat (p.before i) with e | ⟨l, r, e⟩ <;> try rw [List.concat_eq_append] at e
    · rw [e]; cases w <;> simp [walk]
    · rw [e, List.getLast?_concat]
      simp only
      rw [ih, ← e]
      congr 2
      have hb : (p.before i).length = l.length + 1 := by rw [e]; simp
      have hr : (p.rows i)[l.length]? = some r := by
        have := congrArg (fun x => x[l.length]?) (p.take_rows i)
        simp only [hb] at this
        rw [List.getElem?_take_of_lt (by omega), e] at this
        rw [this]; simp
      have hlen := p.length_before_of hr
      have hrows := p.rows_congr (p.g_of_mem (List.mem_of_getElem? hr))
      have t1 := p.take_rows r
      have t2 := p.take_rows i
      rw [hlen, hrows] at t1
      rw [hb] at t2
      have := congrArg (List.take (l.length + 1)) t2
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' hb, t1] at this
      exact this

end Parts

/-! ## O kernel -/

/-- Uma conta feita com um acumulador: `add k a x` junta o valor `x`, com `k` dizendo se é o primeiro; `some? c` diz se `c` valores
bastam para haver resultado. -/
structure RollAgg {α β : Type} (agg : List α → Option β) (A : Type) where
  ini : A
  add : Bool → A → α → A
  some? : Nat → Bool
  fin : Nat → A → β
  ok : ∀ vs, agg vs = if some? vs.length then some (fin vs.length (vs.foldl (fun s x => (s.1 + 1, add (s.1 == 0) s.2 x)) ((0 : Nat), ini)).2) else none

namespace WinKern
variable {t u : DType} {n : Nat} {A α : Type} {agg : List t.Val → Option u.Val}

/-- Anda até `w` linhas para trás a partir de `j - 1`, e entrega a contagem e o acumulador a `k`. Com `j = 0`, `j - 1` dá a volta
e passa do fim. -/
@[specialize] def rollGo {R : Type} (nU : USize) (hn : nU.toNat = n) (val : Fin n → α) (ok : Fin n → Bool) (pv : Fin n → USize)
    (add : Bool → A → α → A) (k : Nat → A → R) (w j m : USize) (a : A) : R :=
  if hw : w = 0 then k m.toNat a
  else if h : j - 1 < nU then
    let i : Fin n := ⟨(j - 1).toNat, hn ▸ USize.lt_iff_toNat_lt.mp h⟩
    if ok i then rollGo nU hn val ok pv add k (w - 1) (pv i) (m + 1) (add (m == 0) a (val i))
    else rollGo nU hn val ok pv add k (w - 1) (pv i) m a
  else k m.toNat a
termination_by w.toNat
decreasing_by
  all_goals
    have h0 : w.toNat ≠ 0 := fun e => hw (USize.toNat_inj.mp e)
    have h1 : (1 : USize).toNat = 1 := Nat.mod_eq_of_lt (by have := USize.le_size; show 1 < USize.size; omega)
    have : (w - 1).toNat = w.toNat - 1 := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; omega), h1]
    omega

theorem rollGo_eq {R : Type} (nU : USize) (hn : nU.toNat = n) (val : Fin n → α) (ok : Fin n → Bool) (pv : Fin n → USize)
    (add : Bool → A → α → A) (k : Nat → A → R) (w j m : USize) (a : A) (hm : m.toNat + w.toNat < USize.size) (hj : j.toNat ≤ n) :
    (∀ i, (pv i).toNat ≤ n) →
    rollGo nU hn val ok pv add k w j m a = (fun s : Nat × A => k s.1 s.2)
      (((Parts.walk (fun i => (pv i).toNat) w.toNat j.toNat).filterMap fun i => if ok i then some (val i) else none).foldl
        (fun s x => (s.1 + 1, add (s.1 == 0) s.2 x)) (m.toNat, a)) := by
  intro hp
  have hs : 1 < USize.size := by have := USize.le_size; omega
  have h1 : (1 : USize).toNat = 1 := Nat.mod_eq_of_lt hs
  generalize hk : w.toNat = q at *
  induction q generalizing w j m a with
  | zero =>
    have : w = 0 := USize.toNat_inj.mp hk
    unfold rollGo; rw [dite_eq_left this]; simp [Parts.walk]
  | succ q ih =>
    have hw : ¬ w = 0 := fun e => by rw [e] at hk; cases hk
    have hw1 : (w - 1).toNat = q := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; omega), h1]; omega
    unfold rollGo
    rw [dite_eq_right hw]
    by_cases hj0 : j = 0
    · subst hj0
      have hng : ¬ ((0 : USize) - 1 < nU) := by
        rw [USize.lt_iff_toNat_lt, USize.toNat_sub, h1, hn]
        have := nU.toNat_lt_size; rw [hn] at this
        show ¬ ((USize.size - 1 + 0) % USize.size < n)
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [dite_eq_right hng]; simp [Parts.walk]
    · have hj1 : 0 < j.toNat := Nat.pos_of_ne_zero fun e => hj0 (USize.toNat_inj.mp e)
      have hjs : (j - 1).toNat = j.toNat - 1 := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; omega), h1]
      have hlt : j - 1 < nU := by rw [USize.lt_iff_toNat_lt, hjs, hn]; omega
      have hm1 : (m + 1).toNat = m.toNat + 1 := by rw [USize.toNat_add, h1]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
      have hm0 : (m == 0) = (m.toNat == 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun e => by rw [e]; rfl, fun e => USize.toNat_inj.mp e⟩
      rw [dite_eq_left hlt]
      unfold Parts.walk
      rw [dite_eq_left ⟨hj1, by omega⟩]
      have hi : (⟨(j - 1).toNat, hn ▸ USize.lt_iff_toNat_lt.mp hlt⟩ : Fin n) = ⟨j.toNat - 1, by omega⟩ := Fin.ext hjs
      simp only [hi, List.filterMap_cons]
      by_cases ho : ok ⟨j.toNat - 1, by omega⟩ = true
      · simp only [ho, ite_true, List.foldl_cons]
        rw [ih (w - 1) _ _ _ (hp _) hw1 (by omega), hm1, hm0]
      · simp only [ho, Bool.false_eq_true, ite_false]
        rw [ih (w - 1) _ _ _ (hp _) hw1 (by omega)]

/-- O valor e a validade da linha `i`, cada um na sua passada. -/
@[inline] def rollCol (K : RollAgg agg A) (w : USize) (m : Nat) (nU : USize) (hn : nU.toNat = n) (val : Fin n → t.Val) (ok : Fin n → Bool)
    (pv : Fin n → USize) (T : Nat) (h : n * 8 < USize.size) : Column u n :=
  let blk : (q len : Nat) → 8 * q + len ≤ n → Column u len := fun q len hq =>
    { data := u.build len (fun j => rollGo nU hn val ok pv K.add K.fin w (USize.ofNat (8 * q + j.val + 1)) 0 K.ini) (by omega)
      valid := some (Bitmap.ofFn len (fun j => rollGo nU hn (fun _ => ()) ok pv (fun _ a _ => a) (fun k _ => decide (m ≤ k) && K.some? k) w (USize.ofNat (8 * q + j.val + 1)) 0 ()) (by omega)) }
  Column.blocks blk T fun _ => (blk 0 n (by omega))

theorem foldl_len {α A : Type} (add : Nat → A → α → A) (l : List α) (s : Nat × A) :
    (l.foldl (fun s x => (s.1 + 1, add s.1 s.2 x)) s).1 = s.1 + l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; simp; omega

theorem get_rollCol (K : RollAgg agg A) (w : USize) (m : Nat) (c : Column t n) (nU : USize) (hn : nU.toNat = n) (ok : Fin n → Bool)
    (hok : ∀ i, ok i = c.validAt i) (pv : Fin n → USize) (T : Nat) (h : n * 8 < USize.size) (p : Parts n)
    (hp : p.IsPrev fun i => (pv i).toNat) (i : Fin n) :
    (rollCol K w m nU hn (fun i => t.load c.data i) ok pv T h).get i =
      ((rollList agg w.toNat m (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join := by
  have hpn : ∀ i, (pv i).toNat ≤ n := fun i => by
    rw [show (pv i).toNat = _ from hp i]
    split
    · omega
    · rename_i r _; exact r.isLt
  have hws := w.toNat_lt_size
  have z : (0 : USize).toNat = 0 := rfl
  have one : ∀ (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) (i : Fin n), i.val = 8 * q + j.val →
      ({ data := u.build len (fun j => rollGo nU hn (fun i => t.load c.data i) ok pv K.add K.fin w (USize.ofNat (8 * q + j.val + 1)) 0 K.ini) (by omega)
         valid := some (Bitmap.ofFn len (fun j => rollGo nU hn (fun _ => ()) ok pv (fun _ a _ => a) (fun k _ => decide (m ≤ k) && K.some? k) w (USize.ofNat (8 * q + j.val + 1)) 0 ()) (by omega)) } : Column u len).get j =
      ((rollList agg w.toNat m (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join := by
    intro q len hq j i hi
    have hjn : (USize.ofNat (8 * q + j.val + 1)).toNat = i.val + 1 := by
      rw [hi]; exact USize.toNat_ofNat_of_lt' (by omega)
    have hjl : (USize.ofNat (8 * q + j.val + 1)).toNat ≤ n := by rw [hjn]; exact i.isLt
    have hc : (fun i => if ok i then some (t.load c.data i) else none) = c.get := by
      funext i; rw [hok, Column.get_eq_validAt]
    simp only [Column.get, Bitmap.get_ofFn, DType.load_build, u.canon_id]
    rw [rollGo_eq _ _ _ _ _ _ _ _ _ _ _ (by rw [z]; omega) hjl hpn, rollGo_eq _ _ _ _ _ _ _ _ _ _ _ (by rw [z]; omega) hjl hpn, hc, hjn, p.walk_eq hp]
    rw [getElem?_rollList, List.map_map, List.getElem?_map, p.getElem?_rows, ← List.map_take, p.take_rows, ← List.map_reverse, ← List.map_take,
      List.filterMap_map]
    simp only [Option.map_some, Option.join_some]
    show _ = if (((p.before i ++ [i]).reverse.take w.toNat).filterMap c.get).length < m then none else agg (((p.before i ++ [i]).reverse.take w.toNat).filterMap c.get)
    generalize (p.before i ++ [i]).reverse.take w.toNat = l
    have hl : (l.filterMap fun i => if ok i then some () else none).length = (l.filterMap c.get).length := by
      rw [← hc]
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.filterMap_cons, List.filterMap_cons]; cases ok x <;> simp [ih]
    rw [foldl_len (fun _ a _ => a), foldl_len (fun k a x => K.add (k == 0) a x), hl, K.ok, z]
    simp only [Nat.zero_add]
    by_cases h1 : (l.filterMap c.get).length < m
    · rw [ite_eq_left h1, ite_eq_right (by simp; omega)]
    · rw [ite_eq_right h1]
      simp only [show m ≤ (l.filterMap c.get).length by omega, decide_true, Bool.true_and]
  unfold rollCol
  simp only
  rw [Column.get_blocks h _ T _ (fun q len hq j => by rw [one q len hq j ⟨8 * q + j.val, by omega⟩ rfl, one 0 n (by omega) ⟨8 * q + j.val, by omega⟩ ⟨8 * q + j.val, by omega⟩ (by simp)]),
    one 0 n (by omega) i i (by simp)]

/-- O kernel de uma janela rolante. -/
@[inline] def rollRun (K : RollAgg agg A) (w m : Nat) (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) : Option (Column u n) :=
  if hw : w < USize.size ∧ n < 2 ^ 32 then
    let T := tasks n T
    let nU := USize.ofNat n
    have hn : nU.toNat = n := USize.toNat_ofNat_of_lt' (by omega)
    let wU := USize.ofNat w
    if p.ng = 1 then
      match c.valid with
      | none => some (rollCol K wU m nU hn (fun i => t.load c.data i) (fun _ => true) (fun i => USize.ofNat i.val) T h)
      | some v => some (rollCol K wU m nU hn (fun i => t.load c.data i) (fun i => v.get i) (fun i => USize.ofNat i.val) T h)
    else
      let b := p.prevs h
      match c.valid with
      | none => some (rollCol K wU m nU hn (fun i => t.load c.data i) (fun _ => true) (fun i => (b.get i >>> 32).toUSize) T h)
      | some v => some (rollCol K wU m nU hn (fun i => t.load c.data i) (fun i => v.get i) (fun i => (b.get i >>> 32).toUSize) T h)
  else none

theorem rollRun_ok (K : RollAgg agg A) (w m : Nat) (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) (out : Column u n)
    (e : rollRun K w m c p h T = some out) (i : Fin n) :
    out.get i = ((rollList agg w m (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join := by
  unfold rollRun at e
  split at e
  case isFalse => cases e
  rename_i hw
  have hwU : (USize.ofNat w).toNat = w := USize.toNat_ofNat_of_lt' hw.1
  conv => rhs; rw [← hwU]
  have hv : ∀ i, c.validAt i = match c.valid with | none => true | some v => v.get i := fun i => by unfold Column.validAt; cases c.valid <;> rfl
  simp only at e
  split at e
  · rename_i h1
    have hp : p.IsPrev fun i => (USize.ofNat i.val).toNat := by
      have : (fun i : Fin n => (USize.ofNat i.val).toNat) = fun i => i.val := funext fun i => USize.toNat_ofNat_of_lt' (by omega)
      rw [this]; exact Parts.isPrev_one h1
    split at e <;> cases e <;> rename_i hc
    · exact get_rollCol K _ m c _ _ _ (fun i => by rw [hv, hc]) _ _ h p hp i
    · exact get_rollCol K _ m c _ _ _ (fun i => by rw [hv, hc]) _ _ h p hp i
  · have hp : p.IsPrev fun i => ((p.prevs h).get i >>> 32).toUSize.toNat := by
      have h0 := p.isPrev_prevs h hw.2
      intro i
      show ((p.prevs h).get i >>> 32).toUSize.toNat = _
      rw [← h0 i, UInt64.toNat_toUSize]
      apply Nat.mod_eq_of_lt
      rw [show ((p.prevs h).get i >>> 32).toNat = _ from h0 i]
      split
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 4294967296) USize.le_size
      · rename_i r _; have := r.isLt; have := USize.le_size; show r.val + 1 < USize.size; omega
    split at e <;> cases e <;> rename_i hc
    · exact get_rollCol K _ m c _ _ _ (fun i => by rw [hv, hc]) _ _ h p hp i
    · exact get_rollCol K _ m c _ _ _ (fun i => by rw [hv, hc]) _ _ h p hp i

@[inline] def roll (K : RollAgg agg A) (w m : Nat) : WinKern (t := t) (u := u) (fun vs => rollList agg w m (vs.map (·.1))) where
  run c p h T := rollRun K w m (c ()) p h T
  ok c p h T out e i := rollRun_ok K w m (c ()) p h T out e i

end WinKern

/-! ## As contas -/

/-- Soma; `0` sem nenhum valor. -/
def rollSum {t : DType} [NumT t] (vs : List t.Val) : Option t.Val := some (vs.foldl NumT.add NumT.zero)
/-- Média; nula sem nenhum valor. -/
def rollMean (vs : List Float) : Option Float := if vs.isEmpty then none else some (vs.foldl (· + ·) 0 / vs.length.toFloat)
/-- O melhor valor por `better`, do mais novo para o mais velho; nulo sem nenhum valor. -/
def rollBest {α : Type} (better : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun a x => if better a x then x else a) x)

/-- Maior, com `NaN` acima de todos, como em `rolling_max`. -/
@[inline] def OrdT.rollMax {t : DType} [OrdT t] (a x : t.Val) : Bool := lt a x
/-- Menor, mas `NaN` se houver algum na janela, como em `rolling_min`. -/
@[inline] def OrdT.rollMin {t : DType} [OrdT t] (a x : t.Val) : Bool := !isNaN a && (isNaN x || lt x a)

theorem foldl_pair {α A : Type} (add : A → α → A) (vs : List α) (k : Nat) (a : A) :
    vs.foldl (fun (s : Nat × A) x => (s.1 + 1, add s.2 x)) (k, a) = (k + vs.length, vs.foldl add a) := by
  induction vs generalizing k a with
  | nil => rfl
  | cons x vs ih => rw [List.foldl_cons, ih, List.foldl_cons, List.length_cons]; congr 1; omega

@[inline] def RollAgg.sum {t : DType} [NumT t] (A : Type) (add : A → t.Val → A) (ini : A) (out : A → t.Val)
    (h0 : out ini = NumT.zero) (h1 : ∀ a x, out (add a x) = NumT.add (out a) x) : RollAgg (rollSum (t := t)) A where
  ini := ini
  add _ a x := add a x
  some? _ := true
  fin _ a := out a
  ok vs := by
    rw [foldl_pair]; unfold rollSum
    simp only [ite_true]
    rw [← h0]; clear h0
    congr 1
    induction vs generalizing ini with
    | nil => rfl
    | cons x vs ih => rw [List.foldl_cons, List.foldl_cons, ← ih, h1]

@[inline] def RollAgg.mean : RollAgg rollMean Float where
  ini := 0
  add _ a x := a + x
  some? k := k != 0
  fin k a := a / k.toFloat
  ok vs := by rw [foldl_pair]; unfold rollMean; cases vs <;> simp

@[inline] def RollAgg.best {α : Type} (better : α → α → Bool) (ini : α) : RollAgg (rollBest better) α where
  ini := ini
  add first a x := if first || better a x then x else a
  some? k := k != 0
  fin _ a := a
  ok vs := by
    cases vs with
    | nil => rfl
    | cons x vs =>
      have : ∀ (vs : List α) (k : Nat) (a : α), (vs.foldl (fun (s : Nat × α) x => (s.1 + 1, if (s.1 == 0) || better s.2 x then x else s.2)) (k + 1, a)).2 =
          vs.foldl (fun a x => if better a x then x else a) a := by
        intro vs
        induction vs with
        | nil => intros; rfl
        | cons y vs ih => intro k a; rw [List.foldl_cons, List.foldl_cons, ← ih (k + 1)]; simp
      have h2 := this vs 0 x
      simp only [List.length_cons, List.foldl_cons, rollBest]
      simp only [Nat.zero_add] at h2 ⊢
      simp [← h2]

/-! Um laço por tipo. Ficam fora das instâncias porque o compilador não especializa o código delas. -/

def RollK.mean (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (α := Float) (β := Float) rollMean w m (vs.map (·.1))) :=
  .roll (t := .float64) (u := .float64) .mean w m

/-- Os kernels de cada tipo. -/
class RollSumT (t : DType) [NumT t] where
  sumK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList rollSum w m (vs.map (·.1)))

def RollK.sumKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList rollSum w m (vs.map (·.1))) := .roll (.sum (t := .int64) Int64 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .int64 := ⟨RollK.sumKInt64⟩
def RollK.sumKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList rollSum w m (vs.map (·.1))) := .roll (.sum (t := .int32) Int32 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .int32 := ⟨RollK.sumKInt32⟩
def RollK.sumKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList rollSum w m (vs.map (·.1))) := .roll (.sum (t := .float64) Float (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .float64 := ⟨RollK.sumKFloat64⟩

class RollBestT (t : DType) [OrdT t] where
  maxK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1)))
  minK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1)))

def RollK.maxKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) := .roll (A := Int64) (.best (α := Int64) _ 0) w m
def RollK.minKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) := .roll (A := Int64) (.best (α := Int64) _ 0) w m
instance : RollBestT .int64 := ⟨RollK.maxKInt64, RollK.minKInt64⟩
def RollK.maxKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) := .roll (A := Int32) (.best (α := Int32) _ 0) w m
def RollK.minKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) := .roll (A := Int32) (.best (α := Int32) _ 0) w m
instance : RollBestT .int32 := ⟨RollK.maxKInt32, RollK.minKInt32⟩
def RollK.maxKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) := .roll (A := Float) (.best (α := Float) _ 0) w m
def RollK.minKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) := .roll (A := Float) (.best (α := Float) _ 0) w m
instance : RollBestT .float64 := ⟨RollK.maxKFloat64, RollK.minKFloat64⟩
def RollK.maxKFloat32 (w m : Nat) : WinKern (t := .float32) (u := .float32) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) := .roll (A := Float32) (.best (α := Float32) _ 0) w m
def RollK.minKFloat32 (w m : Nat) : WinKern (t := .float32) (u := .float32) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) := .roll (A := Float32) (.best (α := Float32) _ 0) w m
instance : RollBestT .float32 := ⟨RollK.maxKFloat32, RollK.minKFloat32⟩

namespace Expr
variable {σ : Schema} {t : DType}

/-- `.rolling_sum(window_size, min_samples)`: soma dos valores não nulos das últimas `windowSize` linhas, contando a própria; nula se
forem menos que `minSamples`. Inteiros dão a volta no tipo. -/
def rollingSum [NumT t] [R : RollSumT t] (e : Expr σ t) (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ t :=
  { name := s!"rolling_sum[{windowSize}, {minSamples}]", e, f := fun vs => rollList rollSum windowSize minSamples (vs.map (·.1)), P := .nil,
    kern := some (R.sumK windowSize minSamples) }

/-- `.rolling_mean(window_size, min_samples)`. Sempre `float64`. -/
def rollingMean [CastT t .float64] (e : Expr σ t) (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ .float64 :=
  { name := s!"rolling_mean[{windowSize}, {minSamples}]", e := e.cast .float64,
    f := fun vs => rollList (α := Float) (β := Float) rollMean windowSize minSamples (vs.map (·.1)), P := .nil,
    kern := some (RollK.mean windowSize minSamples) }

/-- `.rolling_max(window_size, min_samples)`. Com `NaN` na janela, `NaN`. -/
def rollingMax [OrdT t] [R : RollBestT t] (e : Expr σ t) (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ t :=
  { name := s!"rolling_max[{windowSize}, {minSamples}]", e, f := fun vs => rollList (rollBest OrdT.rollMax) windowSize minSamples (vs.map (·.1)), P := .nil,
    kern := some (R.maxK windowSize minSamples) }

/-- `.rolling_min(window_size, min_samples)`. Com `NaN` na janela, `NaN`. -/
def rollingMin [OrdT t] [R : RollBestT t] (e : Expr σ t) (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ t :=
  { name := s!"rolling_min[{windowSize}, {minSamples}]", e, f := fun vs => rollList (rollBest OrdT.rollMin) windowSize minSamples (vs.map (·.1)), P := .nil,
    kern := some (R.minK windowSize minSamples) }

end Expr

end Tabulean
