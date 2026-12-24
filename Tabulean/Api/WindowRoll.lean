import Tabulean.Api.WindowScan
import Tabulean.Compute.RollBest
import Tabulean.Compute.RollSum

/-! # Janelas rolantes: `rolling_sum`, `rolling_mean`, `rolling_min`, `rolling_max`

Cada linha recebe a conta sobre os valores não nulos das últimas `w` linhas da sua partição (`rollList`). O kernel liga cada
linha à anterior da mesma partição (`prevs`) e anda `w` passos para trás; as linhas são independentes, e rodam em blocos.
Sem `over`, o maior, o menor e a soma de inteiros saem em tempo linear, seja qual for a janela (`Compute/RollBest.lean`); a soma e a
média de `Float` continuam a somar a janela toda, oito janelas por vez (`Compute/RollSum.lean`). -/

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

/-! ## O maior e o menor do frame todo, em tempo linear -/

theorem rollBest_eq {V : Type} {better : V → V → Bool} {e : V} (L : RollLaw better e) (vs : List V) :
    rollBest better vs = if vs.length = 0 then none else some (RollLaw.fold better e vs.reverse) := by
  cases vs with
  | nil => rfl
  | cons x xs =>
    rw [ite_eq_right (by simp), List.reverse_cons, ← L.foldl_rev]; rfl

/-- A janela rolante, pelas posições de `Roll.item`. -/
theorem rollList_item {V β : Type} {n : Nat} (agg : List V → Option β) (c : Fin n → Option V) (w m lo k : Nat) (i : Fin n) (hi : i.val = lo + k) :
    ((rollList agg w m ((List.finRange n).map c))[i.val]?).join =
      let vs := (((List.range' (k + 1) (min w n)).map (Roll.item c lo (min w n))).filterMap id)
      if vs.length < m then none else agg vs.reverse := by
  have ht : (((List.finRange n).map c).take (i.val + 1)).reverse.take w = (((List.finRange n).map c).take (i.val + 1)).reverse.take (min w n) := by
    rw [List.take_eq_take_iff]; simp; omega
  rw [getElem?_rollList, List.getElem?_map, List.getElem?_eq_getElem (by simp), ht]
  have := Roll.window_eq c lo (min w n) k i.val hi i.isLt
  simp only [← this, Option.map_some, Option.join_some, List.length_reverse, List.reverse_reverse]

namespace WinKern
variable {t : DType} {α : Type} [Word α]

/-- Como um tipo de coluna guarda os valores: palavras `α`, lidas por `dec`. -/
structure RollRep (t : DType) (α : Type) [Word α] where
  dec : α → t.Val
  ofBuf : {n : Nat} → Buf α n → t.Store n
  val : {n : Nat} → t.Store n → Fin n → α
  load_mk : ∀ {n : Nat} (b : Buf α n) (i : Fin n), t.load (ofBuf b) i = dec (b.get i)
  dec_val : ∀ {n : Nat} (s : t.Store n) (i : Fin n), dec (val s i) = t.load s i
  width : Word.width α ≤ 8

@[inline] def bestBlk {n : Nat} (R : RollRep t α) (g g' : α → α → α) (e : α) (c : Column t n) (ok : Fin n → Bool) (m : Nat) (nU w1 : USize) (hn : nU.toNat = n)
    (hw : w1.toNat + 1 ≤ n) (h : n * 8 < USize.size) (q len : Nat) (hq : 8 * q + len ≤ n) : Column t len :=
  let oU := USize.ofNat (8 * q)
  let dU := oU - w1
  { data := R.ofBuf (Roll.bestWin len (fun k => Roll.rowAt nU hn (R.val c.data) ok e (k + dU)) (fun k => Roll.rowAt nU hn (R.val c.data) ok e (k + oU)) g g' e w1
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (show len ≤ n by omega) R.width) h))
    valid := Roll.valid c.valid false w1 m q len nU hn h hq hw }

theorem get_bestBlk {n : Nat} (R : RollRep t α) (g g' : α → α → α) (e : α) {better : t.Val → t.Val → Bool} (L : RollLaw better (R.dec e))
    (hg : ∀ a b, R.dec (g a b) = RollLaw.best better (R.dec a) (R.dec b))
    (hg' : ∀ a b, R.dec (g' a b) = RollLaw.best better (R.dec a) (R.dec b)) (c : Column t n) (ok : Fin n → Bool) (hok : ∀ i, ok i = c.validAt i) (w m : Nat)
    (hw0 : 0 < w) (hn0 : 0 < n) (h32 : n + 1 < 2 ^ 32) (nU w1 : USize) (hn : nU.toNat = n) (hw1 : w1.toNat = min w n - 1)
    (hw : w1.toNat + 1 ≤ n) (h : n * 8 < USize.size) (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) :
    (bestBlk R g g' e c ok m nU w1 hn hw h q len hq).get j =
      ((rollList (rollBest better) w m ((List.finRange n).map c.get))[8 * q + j.val]?).join := by
  have hj := j.isLt
  have hwe : w1.toNat + 1 = min w n := by omega
  have hlo : (USize.ofNat (8 * q)).toNat = 8 * q := toNat_ofNat_lt (by omega)
  have hc : ∀ i, c.get i = if ok i then some (R.dec (R.val c.data i)) else none := fun i => by rw [hok, R.dec_val, Column.get_eq_validAt]
  rw [rollList_item _ c.get w m (8 * q) j.val ⟨8 * q + j.val, by omega⟩ rfl, ← hwe]
  have hv : vget (bestBlk R g g' e c ok m nU w1 hn hw h q len hq).valid j = _ :=
    Roll.vget_valid c.get c.valid false (fun i => by rw [Column.get_eq_vget]; cases vget c.valid i <;> rfl) w1 m q len nU hn h hq hw h32 j
  have hd : t.load (bestBlk R g g' e c ok m nU w1 hn hw h q len hq).data j = _ := (R.load_mk _ j).trans
    (Roll.get_bestWin R.dec _ _ g g' e L hg hg' w1 _ (by omega) (fun p => (Roll.item c.get (8 * q) (w1.toNat + 1) p).getD (R.dec e)) ?hb ?hf j)
  case hb =>
    intro k hk
    obtain ⟨b1, b2⟩ := Roll.back_toNat (n := n) k (USize.ofNat (8 * q)) w1 (by rw [hlo]; omega) (by omega) (by omega)
    rw [hlo] at b1 b2
    exact Roll.rowAt_eq nU hn _ ok e R.dec _ c.get hc (8 * q) (w1.toNat + 1) (k.toNat + 1) b1 b2
  case hf =>
    intro k hk
    have hr : (k + USize.ofNat (8 * q)).toNat = 8 * q + k.toNat := by rw [usize_toNat_add_lt _ _ (by rw [hlo]; omega), hlo, Nat.add_comm]
    exact Roll.rowAt_eq nU hn _ ok e R.dec _ c.get hc (8 * q) (w1.toNat + 1) (k.toNat + w1.toNat + 1) (by rw [hr, ite_eq_left (by omega)]; omega) (.inl (by omega))
  rw [Column.get_eq_vget, hv, hd, show (fun p => (Roll.item c.get (8 * q) (w1.toNat + 1) p).getD (R.dec e)) = (·.getD (R.dec e)) ∘ Roll.item c.get (8 * q) (w1.toNat + 1) from rfl,
    ← List.map_map, L.fold_getD]
  simp only
  rw [rollBest_eq L, List.reverse_reverse, List.length_reverse]
  generalize ((List.range' (j.val + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id = vs
  by_cases h0 : vs.length = 0
  · simp [h0]
  · by_cases h1 : m ≤ vs.length
    · simp [h0, h1, Nat.not_lt.mpr h1]
    · simp [h0, h1, Nat.lt_of_not_le h1]

/-- Uma janela rolante do frame todo, em blocos. O bloco recebe a validade de cada linha, `n`, `min w n - 1` e o trecho. É um macro, e não
uma função, para o compilador gerar um laço para cada conta: passado como argumento, o bloco seria chamado pela closure a cada linha. -/
local macro "janelaInteira% " n:term:max c:term:max w:term:max T:term:max blk:term:max : term => `(
  if hw : 0 < $w ∧ 0 < $n ∧ $n + 1 < 2 ^ 32 ∧ $n * 16 < USize.size then
    have hn : (USize.ofNat $n).toNat = $n := toNat_ofNat_lt (by omega)
    have hw1 : (USize.ofNat (min $w $n - 1)).toNat + 1 ≤ $n := by rw [toNat_ofNat_lt (by omega)]; omega
    let nU := USize.ofNat $n
    let w1 := USize.ofNat (min $w $n - 1)
    match Column.valid $c with
    | none => some (Column.blocks (fun q len hq => $blk (fun _ => true) nU w1 hn hw1 q len hq) $T fun _ => $blk (fun _ => true) nU w1 hn hw1 0 $n (by omega))
    | some v => some (Column.blocks (fun q len hq => $blk (Bitmap.get v) nU w1 hn hw1 q len hq) $T fun _ => $blk (Bitmap.get v) nU w1 hn hw1 0 $n (by omega))
  else none)

/-- A mesma conta, como função, para o enunciado. -/
def oneOf {u : DType} {n : Nat} (c : Column t n) (w : Nat) (blk : (Fin n → Bool) → (nU w1 : USize) → nU.toNat = n → w1.toNat + 1 ≤ n →
    (q len : Nat) → 8 * q + len ≤ n → Column u len) (T : Nat) : Option (Column u n) := janelaInteira% n c w T blk

theorem get_oneOf {u : DType} {n : Nat} (c : Column t n) (w : Nat) (blk) (T : Nat) (h : n * 8 < USize.size) (F : Nat → Option u.Val)
    (hb : ∀ ok : Fin n → Bool, (∀ i, ok i = c.validAt i) → 0 < w → 0 < n → n + 1 < 2 ^ 32 → n * 16 < USize.size → ∀ nU w1 hn hw1, w1.toNat = min w n - 1 →
      ∀ q len hq j, (blk ok nU w1 hn hw1 q len hq).get j = F (8 * q + j.val)) (out : Column u n) (ho : oneOf c w blk T = some out) (i : Fin n) :
    out.get i = F i.val := by
  unfold oneOf at ho
  split at ho
  case isFalse => cases ho
  rename_i hw
  have key : ∀ ok : Fin n → Bool, (∀ i, ok i = c.validAt i) → ∀ hn' hw1' h0,
      (Column.blocks (blk ok (USize.ofNat n) (USize.ofNat (min w n - 1)) hn' hw1') T
        fun _ => blk ok (USize.ofNat n) (USize.ofNat (min w n - 1)) hn' hw1' 0 n h0).get i = F i.val := by
    intro ok hok hn' hw1' h0
    have B := hb ok hok hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 _ _ hn' hw1' (toNat_ofNat_lt (by omega))
    rw [Column.get_blocks h _ T _ (fun q len hq j => by rw [B q len hq j, B 0 n h0]; simp), B 0 n h0]
    simp
  simp only at ho
  split at ho <;> cases ho <;> rename_i hc
  · exact key _ (fun i => by unfold Column.validAt; rw [hc]) _ _ _
  · exact key _ (fun i => by unfold Column.validAt; rw [hc]) _ _ _

/-- Um bloco de resultados: o valor é `some?` da contagem, e as janelas são as da especificação. -/
theorem get_rollBlk {u : DType} {n : Nat} (agg : List t.Val → Option u.Val) (c : Column t n) (z : Bool) (w m : Nat) (hn0 : 0 < n) (hw0 : 0 < w)
    (h32 : n + 1 < 2 ^ 32) (nU w1 : USize) (hn : nU.toNat = n) (hw1 : w1.toNat = min w n - 1) (hw : w1.toNat + 1 ≤ n) (h : n * 8 < USize.size)
    (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) (d : u.Store len)
    (hd : ∀ vs, vs = ((List.range' (j.val + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id →
      agg vs.reverse = if z || vs.length != 0 then some (u.load d j) else none) :
    ({ data := d, valid := Roll.valid c.valid z w1 m q len nU hn h hq hw } : Column u len).get j =
      ((rollList agg w m ((List.finRange n).map c.get))[8 * q + j.val]?).join := by
  have hj := j.isLt
  have hwe : w1.toNat + 1 = min w n := by omega
  rw [rollList_item _ c.get w m (8 * q) j.val ⟨8 * q + j.val, by omega⟩ rfl, ← hwe]
  have hv := Roll.vget_valid c.get c.valid z (fun i => by rw [Column.get_eq_vget]; cases vget c.valid i <;> rfl) w1 m q len nU hn h hq hw h32 j
  rw [Column.get_eq_vget, hv]
  simp only
  rw [hd _ rfl]
  generalize (((List.range' (j.val + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id).length = l
  by_cases h1 : m ≤ l
  · cases z || l != 0 <;> simp [h1, Nat.not_lt.mpr h1]
  · simp [h1, Nat.lt_of_not_le h1]

/-- O maior ou o menor de cada janela do frame todo. Com janela maior que um bloco, uma tarefa só: cada bloco relê a janela que o antecede. -/
@[inline] def bestOne {n : Nat} (R : RollRep t α) (g g' : α → α → α) (e : α) (w m : Nat) (c : Column t n) (h : n * 8 < USize.size) (T : Nat) : Option (Column t n) :=
  janelaInteira% n c w (if blockSize < w then 1 else tasks n T) (fun ok nU w1 hn hw q len hq => bestBlk R g g' e c ok m nU w1 hn hw h q len hq)

theorem get_bestOne {n : Nat} (R : RollRep t α) (g g' : α → α → α) (e : α) {better : t.Val → t.Val → Bool} (L : RollLaw better (R.dec e))
    (hg : ∀ a b, R.dec (g a b) = RollLaw.best better (R.dec a) (R.dec b))
    (hg' : ∀ a b, R.dec (g' a b) = RollLaw.best better (R.dec a) (R.dec b)) (w m : Nat) (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (out : Column t n)
    (ho : bestOne R g g' e w m c h T = some out) (i : Fin n) :
    out.get i = ((rollList (rollBest better) w m ((List.finRange n).map c.get))[i.val]?).join :=
  get_oneOf c w _ _ h (fun i => ((rollList (rollBest better) w m ((List.finRange n).map c.get))[i]?).join)
    (fun ok hok h1 h2 h3 _ nU w1 hn hw hw1 q len hq j => get_bestBlk R g g' e L hg hg' c ok hok w m h1 h2 h3 nU w1 hn hw1 hw h q len hq j) out ho i

/-! ### Somas de inteiros, por somas acumuladas -/

@[inline] def RollRep.int64 : RollRep .int64 UInt64 := ⟨UInt64.toInt64, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl 8⟩
@[inline] def RollRep.int32 : RollRep .int32 UInt32 := ⟨UInt32.toInt32, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 4 ≤ 8)⟩
@[inline] def RollRep.int8 : RollRep .int8 UInt8 := ⟨UInt8.toInt8, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 1 ≤ 8)⟩
@[inline] def RollRep.int16 : RollRep .int16 UInt16 := ⟨UInt16.toInt16, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 2 ≤ 8)⟩
@[inline] def RollRep.uint8 : RollRep .uint8 UInt8 := ⟨id, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 1 ≤ 8)⟩
@[inline] def RollRep.uint16 : RollRep .uint16 UInt16 := ⟨id, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 2 ≤ 8)⟩
@[inline] def RollRep.uint32 : RollRep .uint32 UInt32 := ⟨id, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 4 ≤ 8)⟩
@[inline] def RollRep.uint64 : RollRep .uint64 UInt64 := ⟨id, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 8 ≤ 8)⟩
@[inline] def RollRep.float64 : RollRep .float64 UInt64 := ⟨Float.ofBits, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl 8⟩
@[inline] def RollRep.float32 : RollRep .float32 UInt32 := ⟨Float32.ofBits, id, Buf.get, fun _ _ => rfl, fun _ _ => rfl, (by decide : 4 ≤ 8)⟩

/-- A soma em palavras faz a soma do tipo, e dá para desfazer. -/
structure SumLaw [NumT t] (R : RollRep t α) (add sub : α → α → α) (z : α) : Prop where
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  zero : ∀ a, add a z = a
  sub : ∀ a b, sub (add a b) a = b
  dec_add : ∀ a b, R.dec (add a b) = NumT.add (R.dec a) (R.dec b)
  dec_zero : R.dec z = NumT.zero

@[inline] def sumBlk {n : Nat} (R : RollRep t α) (add sub : α → α → α) (z : α) (c : Column t n) (ok : Fin n → Bool) (m : Nat) (h16 : n * 16 < USize.size)
    (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) : Column t len :=
  let dU := USize.ofNat (8 * q) - w1
  let cs := Roll.sums (len + (w1.toNat + 1)) add z (fun k => Roll.rowAt nU hn (R.val c.data) ok z (k + dU))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ R.width) (by omega))
  { data := R.ofBuf (Buf.ofFnIx len (fun k hk => sub (cs.getOff (w1.toNat + 1) (USize.ofNat (w1.toNat + 1)) rfl k (by omega)) (cs.getOff 0 (USize.ofNat 0) rfl k (by omega)))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ R.width) (by omega)))
    valid := Roll.valid c.valid true w1 m q len nU hn (by omega) hq hw }

theorem rollSum_dec [NumT t] (R : RollRep t α) {add sub : α → α → α} {z : α} (L : SumLaw R add sub z) (l : List (Option α)) :
    some (R.dec ((l.map (·.getD z)).foldl add z)) = rollSum (((l.map (·.map R.dec)).filterMap id).reverse) := by
  have e1 : ∀ (l : List (Option α)) (s : α), (l.map (·.getD z)).foldl add s = (l.filterMap id).foldl add s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons o l ih =>
      intro s
      cases o with
      | none => rw [List.map_cons, List.foldl_cons, Option.getD_none, L.zero, ih]; rfl
      | some x => rw [List.map_cons, List.foldl_cons, Option.getD_some, ih]; rfl
  have e2 : ∀ (l : List α) (s : α), R.dec (l.foldl add s) = (l.map R.dec).foldl NumT.add (R.dec s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons x l ih => intro s; rw [List.foldl_cons, ih, L.dec_add]; rfl
  have e3 : ((l.map (·.map R.dec)).filterMap id) = (l.filterMap id).map R.dec := by
    induction l with
    | nil => rfl
    | cons o l ih => cases o <;> simp_all
  have e4 : ∀ l : List α, l.reverse.foldl add z = l.foldl add z := fun l =>
    (List.reverse_perm l).foldl_eq' (fun x _ y _ s => by rw [L.assoc, L.comm x y, ← L.assoc]) z
  unfold rollSum
  rw [e3, ← List.map_reverse, ← L.dec_zero, ← e2, e4, e1]

theorem get_sumBlk [NumT t] {n : Nat} (R : RollRep t α) {add sub : α → α → α} {z : α} (L : SumLaw R add sub z) (c : Column t n) (ok : Fin n → Bool)
    (hok : ∀ i, ok i = c.validAt i) (w m : Nat) (hw0 : 0 < w) (hn0 : 0 < n) (h32 : n + 1 < 2 ^ 32) (h16 : n * 16 < USize.size) (nU w1 : USize)
    (hn : nU.toNat = n) (hw1 : w1.toNat = min w n - 1) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) :
    (sumBlk R add sub z c ok m h16 nU w1 hn hw q len hq).get j = ((rollList rollSum w m ((List.finRange n).map c.get))[8 * q + j.val]?).join := by
  have hj := j.isLt
  have hlo : (USize.ofNat (8 * q)).toNat = 8 * q := toNat_ofNat_lt (by omega)
  refine get_rollBlk _ c true w m hn0 hw0 h32 nU w1 hn hw1 hw (by omega) q len hq j _ fun vs hvs => ?_
  subst hvs
  let c' : Fin n → Option α := fun i => if ok i then some (R.val c.data i) else none
  have hc : ∀ i, c.get i = (c' i).map R.dec := fun i => by
    show _ = (if ok i then some (R.val c.data i) else none).map R.dec
    rw [hok, Column.get_eq_validAt]; cases c.validAt i <;> simp [R.dec_val]
  have hit : Roll.item c.get (8 * q) (w1.toNat + 1) = (·.map R.dec) ∘ Roll.item c' (8 * q) (w1.toNat + 1) := by
    funext p; unfold Roll.item; simp only [Function.comp]; split
    · exact hc _
    · rfl
  rw [hit, ← List.map_map, ← rollSum_dec R L]
  simp only [Bool.true_or, ite_true]
  rw [R.load_mk, Buf.ofFnIx_eq _ _ (fun k : Fin len => sub ((Roll.sums (len + (w1.toNat + 1)) add z (fun k => Roll.rowAt nU hn (R.val c.data) ok z (k + (USize.ofNat (8 * q) - w1)))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ R.width) (by omega))).get ⟨k.val + (w1.toNat + 1), by omega⟩) ((Roll.sums (len + (w1.toNat + 1)) add z (fun k => Roll.rowAt nU hn (R.val c.data) ok z (k + (USize.ofNat (8 * q) - w1)))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ R.width) (by omega))).get ⟨k.val, by omega⟩))
    (fun k hk => by rw [Buf.getOff_eq, Buf.getOff_eq]; simp only [Nat.add_comm (w1.toNat + 1), Nat.zero_add]), Buf.get_ofFn]
  have hY : ∀ k : USize, k.toNat < len + (w1.toNat + 1) → Roll.rowAt nU hn (R.val c.data) ok z (k + (USize.ofNat (8 * q) - w1)) =
      (fun p => (Roll.item c' (8 * q) (w1.toNat + 1) p).getD z) (k.toNat + 1) := by
    intro k hk
    obtain ⟨b1, b2⟩ := Roll.back_toNat (n := n) k (USize.ofNat (8 * q)) w1 (by rw [hlo]; omega) (by omega) (by omega)
    rw [hlo] at b1 b2
    exact Roll.rowAt_eq nU hn _ ok z id _ c' (fun _ => rfl) (8 * q) (w1.toNat + 1) (k.toNat + 1) b1 b2
  simp only [Roll.get_sums add z _ _ (fun p => (Roll.item c' (8 * q) (w1.toNat + 1) p).getD z) hY]
  rw [Roll.sums_sub add sub z L.assoc L.zero (fun a => by rw [L.comm, L.zero]) L.sub, List.map_map]; rfl

theorem RollRep.sumI64 : SumLaw RollRep.int64 (· + ·) (· - ·) 0 :=
  ⟨UInt64.add_assoc, UInt64.add_comm, UInt64.add_zero, fun a b => by rw [UInt64.add_comm, UInt64.add_sub_cancel], fun _ _ => rfl, rfl⟩
theorem RollRep.sumI32 : SumLaw RollRep.int32 (· + ·) (· - ·) 0 :=
  ⟨UInt32.add_assoc, UInt32.add_comm, UInt32.add_zero, fun a b => by rw [UInt32.add_comm, UInt32.add_sub_cancel], fun _ _ => rfl, rfl⟩
theorem RollRep.sumU32 : SumLaw RollRep.uint32 (· + ·) (· - ·) 0 :=
  ⟨UInt32.add_assoc, UInt32.add_comm, UInt32.add_zero, fun a b => by rw [UInt32.add_comm, UInt32.add_sub_cancel], fun _ _ => rfl, rfl⟩
theorem RollRep.sumU64 : SumLaw RollRep.uint64 (· + ·) (· - ·) 0 :=
  ⟨UInt64.add_assoc, UInt64.add_comm, UInt64.add_zero, fun a b => by rw [UInt64.add_comm, UInt64.add_sub_cancel], fun _ _ => rfl, rfl⟩

/-- O kernel da soma de inteiros. -/
@[inline] def rollSumK [NumT t] (R : RollRep t α) (add sub : α → α → α) (z : α) (L : SumLaw R add sub z) {A : Type} (K : RollAgg (rollSum (t := t)) A) (w m : Nat) :
    WinKern (t := t) (u := t) (fun vs => rollList rollSum w m (vs.map (·.1))) where
  run c p h T := rollRun K w m (c ()) p h T
  ok c p h T out e i := rollRun_ok K w m (c ()) p h T out e i
  one {n} c h T := if h16 : n * 16 < USize.size then
      let c := c ()
      janelaInteira% n c w (if blockSize < w then 1 else tasks n T) (fun ok nU w1 hn hw q len hq => sumBlk R add sub z c ok m h16 nU w1 hn hw q len hq) else none
  oneOk {n} c h T out ho i := by
    split at ho
    case isFalse => cases ho
    rename_i h16
    rw [get_oneOf (c ()) w _ _ h (fun i => ((rollList rollSum w m ((List.finRange n).map (c ()).get))[i]?).join)
      (fun ok hok h1 h2 h3 _ nU w1 hn hw hw1 q len hq j => get_sumBlk R L (c ()) ok hok w m h1 h2 h3 h16 nU w1 hn hw1 hw q len hq j) out ho i, List.map_map]; rfl

/-! ### Soma e média de `Float`, oito janelas por vez -/

/-- A soma da janela de cada linha. -/
@[inline] def fsums {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool)
    (h16 : n * 16 < USize.size) (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) : Buf UInt64 len :=
  let dU := USize.ofNat (8 * q) - w1
  Roll.winSums len (w1.toNat + 1) (fun k => Float.ofBits (Roll.rowAt nU hn (RollRep.float64.val c.data) ok 0x8000000000000000 (k + dU))) (w1 + 1)
    (by rw [usize_toNat_add_lt _ _ (by rw [Roll.one_toNat]; omega), Roll.one_toNat]) (by omega)

theorem get_fsums {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool) (hok : ∀ i, ok i = c.validAt i) (h16 : n * 16 < USize.size) (nU w1 : USize)
    (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) :
    Float.ofBits ((fsums c ok h16 nU w1 hn hw q len hq).get j) =
      (((List.range' (j.val + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id).reverse.foldl (fun a x : Float => a + x) (0 : Float) := by
  have hj := j.isLt
  have hlo : (USize.ofNat (8 * q)).toNat = 8 * q := toNat_ofNat_lt (by omega)
  have hc : ∀ i, c.get i = if ok i then some (RollRep.float64.dec (RollRep.float64.val c.data i)) else none := fun i => by
    rw [hok, RollRep.float64.dec_val, Column.get_eq_validAt]
  unfold fsums
  simp only
  rw [Roll.get_winSums _ _ _ _ (fun p => (Roll.item c.get (8 * q) (w1.toNat + 1) p).getD (Float.ofBits 0x8000000000000000)) (fun k hk => by
    obtain ⟨b1, b2⟩ := Roll.back_toNat (n := n) k (USize.ofNat (8 * q)) w1 (by rw [hlo]; omega) (by omega) (by omega)
    rw [hlo] at b1 b2
    exact Roll.rowAt_eq nU hn _ ok _ Float.ofBits _ c.get hc (8 * q) (w1.toNat + 1) (k.toNat + 1) b1 b2) j, Float.ofBits_toBits]
  unfold Roll.back
  rw [show (fun p => (Roll.item c.get (8 * q) (w1.toNat + 1) p).getD (Float.ofBits 0x8000000000000000)) = (·.getD (Float.ofBits 0x8000000000000000)) ∘ Roll.item c.get (8 * q) (w1.toNat + 1) from rfl,
    ← List.map_map]
  exact (Roll.foldl_getD_negZero _ _).trans (by rw [List.map_reverse, List.filterMap_reverse])

@[inline] def fsumBlk {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool) (m : Nat)
    (h16 : n * 16 < USize.size) (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) : Column .float64 len :=
  { data := fsums c ok h16 nU w1 hn hw q len hq
    valid := Roll.valid c.valid true w1 m q len nU hn (by omega) hq hw }

theorem get_fsumBlk {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool)
    (hok : ∀ i, ok i = c.validAt i) (w m : Nat) (hw0 : 0 < w) (hn0 : 0 < n) (h32 : n + 1 < 2 ^ 32) (h16 : n * 16 < USize.size) (nU w1 : USize)
    (hn : nU.toNat = n) (hw1 : w1.toNat = min w n - 1) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) :
    (fsumBlk c ok m h16 nU w1 hn hw q len hq).get j = ((rollList (rollSum (t := .float64)) w m ((List.finRange n).map c.get))[8 * q + j.val]?).join := by
  refine get_rollBlk (t := .float64) (u := .float64) _ c true w m hn0 hw0 h32 nU w1 hn hw1 hw (by omega) q len hq j _ fun vs hvs => ?_
  subst hvs
  exact congrArg some (get_fsums c ok hok h16 nU w1 hn hw q len hq j).symm

/-- A soma dividida pela contagem, que quase sempre é `w`. -/
@[inline] def divCount {len : Nat} (w : Nat) (s : Buf UInt64 len) (x : (k : USize) → k.toNat < len → Nat) : Buf UInt64 len :=
  let wF := w.toFloat
  let wU := USize.ofNat 0
  Buf.ofFnIx len (fun k hk =>
    let x := x k hk
    (Float.ofBits (s.getOff 0 wU rfl k (by omega)) / (if x = w then wF else x.toFloat)).toBits) (s.size_eq ▸ s.lt_usize)

theorem get_divCount {len : Nat} (w : Nat) (s : Buf UInt64 len) (x : (k : USize) → k.toNat < len → Nat) (X : Nat → Nat) (hx : ∀ k hk, x k hk = X k.toNat) (j : Fin len) :
    Float.ofBits ((divCount w s x).get j) = Float.ofBits (s.get j) / (X j.val).toFloat := by
  unfold divCount
  simp only
  rw [Buf.ofFnIx_eq _ _ (fun j : Fin len => (Float.ofBits (s.get j) / (X j.val).toFloat).toBits) (fun k hk => by
    rw [Buf.getOff_eq, hx]; simp only [Nat.zero_add]; split <;> simp_all), Buf.get_ofFn, Float.ofBits_toBits]

/-- As médias: a contagem só depende da posição sem nulos, e vem das contagens acumuladas com eles. -/
@[inline] def meanData {n : Nat} (v : Option (Bitmap n)) (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (h : n * 8 < USize.size) (q len : Nat)
    (hq : 8 * q + len ≤ n) (s : Buf UInt64 len) : Buf UInt64 len :=
  match v with
  | none => divCount (w1.toNat + 1) s (fun k _ => min (w1.toNat + 1) (8 * q + k.toNat + 1))
  | some v =>
    let cs := Roll.counts v w1 q len nU hn h hq hw
    divCount (w1.toNat + 1) s (fun k hk => (cs.get ⟨k.toNat + (w1.toNat + 1), by omega⟩ - cs.get ⟨k.toNat, by omega⟩).toNat)

theorem get_meanData {n : Nat} (c : Column .float64 n) (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (h : n * 8 < USize.size) (h32 : n + 1 < 2 ^ 32) (q len : Nat)
    (hq : 8 * q + len ≤ n) (s : Buf UInt64 len) (j : Fin len) :
    Float.ofBits ((meanData c.valid nU w1 hn hw h q len hq s).get j) = Float.ofBits (s.get j) /
      (((List.range' (j.val + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id).length.toFloat := by
  have hc : ∀ i, (c.get i).isSome = vget c.valid i := fun i => by rw [Column.get_eq_vget]; cases vget c.valid i <;> rfl
  unfold meanData
  revert hc
  generalize c.valid = v
  intro hc
  cases v with
  | none =>
    simp only
    rw [get_divCount _ _ _ (fun k => min (w1.toNat + 1) (8 * q + k + 1)) (fun _ _ => rfl), ← Roll.count_dense c.get (fun i => by rw [hc]; rfl) _ q len hq j]
  | some v =>
    simp only
    rw [get_divCount _ _ _ (fun k => (((List.range' (k + 1) (w1.toNat + 1)).map (Roll.item c.get (8 * q) (w1.toNat + 1))).filterMap id).length)
      (fun k hk => Roll.counts_sub c.get v hc w1 q len nU hn h hq hw h32 ⟨k.toNat, hk⟩ _ _)]

@[inline] def meanBlk {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool) (m : Nat)
    (h16 : n * 16 < USize.size) (nU w1 : USize) (hn : nU.toNat = n) (hw : w1.toNat + 1 ≤ n) (q len : Nat) (hq : 8 * q + len ≤ n) : Column .float64 len :=
  { data := meanData c.valid nU w1 hn hw (by omega) q len hq (fsums c ok h16 nU w1 hn hw q len hq)
    valid := Roll.valid c.valid false w1 m q len nU hn (by omega) hq hw }

theorem get_meanBlk {n : Nat} (c : Column .float64 n) (ok : Fin n → Bool) (hok : ∀ i, ok i = c.validAt i) (w m : Nat) (hw0 : 0 < w) (hn0 : 0 < n)
    (h32 : n + 1 < 2 ^ 32) (h16 : n * 16 < USize.size) (nU w1 : USize) (hn : nU.toNat = n) (hw1 : w1.toNat = min w n - 1) (hw : w1.toNat + 1 ≤ n)
    (q len : Nat) (hq : 8 * q + len ≤ n) (j : Fin len) :
    (meanBlk c ok m h16 nU w1 hn hw q len hq).get j =
      ((rollList (α := Float) (β := Float) rollMean w m ((List.finRange n).map c.get))[8 * q + j.val]?).join := by
  refine get_rollBlk (t := .float64) (u := .float64) _ c false w m hn0 hw0 h32 nU w1 hn hw1 hw (by omega) q len hq j _ fun vs hvs => ?_
  have e := (get_meanData c nU w1 hn hw (by omega) h32 q len hq (fsums c ok h16 nU w1 hn hw q len hq) j).trans
    (by rw [get_fsums c ok hok h16 nU w1 hn hw q len hq j])
  rw [← hvs] at e
  show _ = if (false || vs.length != 0) = true then some (Float.ofBits (Buf.get _ j)) else none
  rw [e]
  unfold rollMean
  rw [List.length_reverse]
  cases vs <;> simp

@[inline] def rollFSum (w m : Nat) {A : Type} (K : RollAgg (rollSum (t := .float64)) A) : WinKern (t := .float64) (u := .float64) (fun vs => rollList rollSum w m (vs.map (·.1))) where
  run c p h T := rollRun K w m (c ()) p h T
  ok c p h T out e i := rollRun_ok K w m (c ()) p h T out e i
  one {n} c h T := if h16 : n * 16 < USize.size then
      let c := c ()
      janelaInteira% n c w (tasks n T) (fun ok nU w1 hn hw q len hq => fsumBlk c ok m h16 nU w1 hn hw q len hq) else none
  oneOk {n} c h T out ho i := by
    split at ho
    case isFalse => cases ho
    rename_i h16
    rw [get_oneOf (c ()) w _ _ h (fun i => ((rollList rollSum w m ((List.finRange n).map (c ()).get))[i]?).join)
      (fun ok hok h1 h2 h3 _ nU w1 hn hw hw1 q len hq j => get_fsumBlk (c ()) ok hok w m h1 h2 h3 h16 nU w1 hn hw1 hw q len hq j) out ho i, List.map_map]; rfl

@[inline] def meanOne {n : Nat} (c : Column .float64 n) (w m : Nat) (h : n * 8 < USize.size) (h16 : n * 16 < USize.size) (T : Nat) : Option (Column .float64 n) :=
  janelaInteira% n c w (tasks n T) (fun ok nU w1 hn hw q len hq => meanBlk c ok m h16 nU w1 hn hw q len hq)

theorem get_meanOne {n : Nat} (c : Column .float64 n) (w m : Nat) (h : n * 8 < USize.size) (h16 : n * 16 < USize.size) (T : Nat) (out : Column .float64 n)
    (ho : meanOne c w m h h16 T = some out) (i : Fin n) :
    out.get i = ((rollList (α := Float) (β := Float) rollMean w m ((List.finRange n).map c.get))[i.val]?).join := by
  have ho' : oneOf c w (fun ok nU w1 hn hw q len hq => meanBlk c ok m h16 nU w1 hn hw q len hq) (tasks n T) = some out := by
    rw [← ho]; unfold oneOf meanOne; rfl
  exact get_oneOf c w _ _ h (fun i => ((rollList (α := Float) (β := Float) rollMean w m ((List.finRange n).map c.get))[i]?).join)
    (fun ok hok h1 h2 h3 _ nU w1 hn hw hw1 q len hq j => get_meanBlk c ok hok w m h1 h2 h3 h16 nU w1 hn hw1 hw q len hq j) out ho' i

@[inline] def rollFMean (w m : Nat) {A : Type} (K : RollAgg (α := DType.Val .float64) (β := DType.Val .float64) rollMean A) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (α := Float) (β := Float) rollMean w m (vs.map (·.1))) where
  run c p h T := rollRun (t := .float64) (u := .float64) K w m (c ()) p h T
  ok c p h T out e i := rollRun_ok (t := .float64) (u := .float64) K w m (c ()) p h T out e i
  one {n} c h T := if h16 : n * 16 < USize.size then meanOne (c ()) w m h h16 T else none
  oneOk {n} c h T out ho i := by
    split at ho
    case isFalse => cases ho
    rename_i h16
    have e : (((List.finRange n).map fun r => ((c ()).get r, r.val)).map (·.1)) = (List.finRange n).map (c ()).get := by rw [List.map_map]; rfl
    show _ = ((rollList (α := Float) (β := Float) rollMean w m (((List.finRange n).map fun r => ((c ()).get r, r.val)).map (·.1)))[i.val]?).join
    rw [get_meanOne (c ()) w m h h16 T out ho i, ← e]

/-- O kernel do maior ou do menor: com partições, anda para trás; no frame todo, `bestOne`. -/
@[inline] def rollBestK (R : RollRep t α) (g g' : α → α → α) (e : α) (ini : t.Val) {better : t.Val → t.Val → Bool} (L : RollLaw better (R.dec e))
    (hg : ∀ a b, R.dec (g a b) = RollLaw.best better (R.dec a) (R.dec b))
    (hg' : ∀ a b, R.dec (g' a b) = RollLaw.best better (R.dec a) (R.dec b)) (w m : Nat) :
    WinKern (t := t) (u := t) (fun vs => rollList (rollBest better) w m (vs.map (·.1))) where
  run c p h T := rollRun (.best better ini) w m (c ()) p h T
  ok c p h T out e i := rollRun_ok _ w m (c ()) p h T out e i
  one c h T := bestOne R g g' e w m (c ()) h T
  oneOk {n} c h T out ho i := by
    rw [get_bestOne R g g' e L hg hg' w m (c ()) h T out ho i, List.map_map]; rfl

/-- O melhor de duas palavras. -/
@[inline] def bestW {V : Type} (dec : α → V) (better : V → V → Bool) (a b : α) : α := if better (dec b) (dec a) then a else b

omit [Word α] in
theorem dec_bestW {V : Type} (dec : α → V) (better : V → V → Bool) (a b : α) : dec (bestW dec better a b) = RollLaw.best better (dec a) (dec b) := by
  unfold bestW RollLaw.best; split <;> rfl

/-- `a` se `c` é 1, `b` se é 0, sem salto. -/
@[inline] def sel64 (c a b : UInt64) : UInt64 := b ^^^ ((a ^^^ b) &&& (0 - c))

theorem sel64_eq (c : Bool) (a b : UInt64) : sel64 c.toUInt64 a b = if c then a else b := by
  unfold sel64
  cases c
  · show b ^^^ ((a ^^^ b) &&& 0) = b; simp
  · show b ^^^ ((a ^^^ b) &&& (-1 : UInt64)) = a
    rw [UInt64.and_neg_one, UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-! O melhor de dois `float64` ou `float32`, comparando as chaves `okey` em vez dos valores: ler um `Float` é uma chamada de função.
No máximo o `NaN` tem a maior chave; no mínimo tem a menor, e por isso ganha de todos. No empate fica `b`, como em `RollLaw.best`. -/

@[inline] def maxB (a b : UInt64) : UInt64 := if decide (Float64Key.okey 0xFFFFFFFFFFFFFFFF b < Float64Key.okey 0xFFFFFFFFFFFFFFFF a) then a else b
@[inline] def minB (a b : UInt64) : UInt64 := if decide (Float64Key.okey 0 a < Float64Key.okey 0 b) then a else b
@[inline] def maxB32 (a b : UInt32) : UInt32 := if decide (Float32Key.okey 0xFFFFFFFF b < Float32Key.okey 0xFFFFFFFF a) then a else b
@[inline] def minB32 (a b : UInt32) : UInt32 := if decide (Float32Key.okey 0 a < Float32Key.okey 0 b) then a else b

theorem dec_maxB (a b : UInt64) : Float.ofBits (maxB a b) = RollLaw.best (OrdT.rollMax (t := .float64)) (Float.ofBits a) (Float.ofBits b) := by
  rw [← dec_bestW Float.ofBits]; unfold maxB; rw [Float64Key.okey_lt]; rfl

theorem dec_minB (a b : UInt64) : Float.ofBits (minB a b) = RollLaw.best (OrdT.rollMin (t := .float64)) (Float.ofBits a) (Float.ofBits b) := by
  rw [← dec_bestW Float.ofBits]; unfold minB; rw [Float64Key.okey_gt]; rfl

theorem dec_maxB32 (a b : UInt32) : Float32.ofBits (maxB32 a b) = RollLaw.best (OrdT.rollMax (t := .float32)) (Float32.ofBits a) (Float32.ofBits b) := by
  rw [← dec_bestW Float32.ofBits]; unfold maxB32; rw [Float32Key.okey_lt]; rfl

theorem dec_minB32 (a b : UInt32) : Float32.ofBits (minB32 a b) = RollLaw.best (OrdT.rollMin (t := .float32)) (Float32.ofBits a) (Float32.ofBits b) := by
  rw [← dec_bestW Float32.ofBits]; unfold minB32; rw [Float32Key.okey_gt]; rfl

/-- `maxB` sem salto. -/
@[inline] def maxW (a b : UInt64) : UInt64 := sel64 (decide (Float64Key.okey 0xFFFFFFFFFFFFFFFF b < Float64Key.okey 0xFFFFFFFFFFFFFFFF a)).toUInt64 a b
/-- `minB` sem salto. -/
@[inline] def minW (a b : UInt64) : UInt64 := sel64 (decide (Float64Key.okey 0 a < Float64Key.okey 0 b)).toUInt64 a b

theorem dec_maxW (a b : UInt64) : Float.ofBits (maxW a b) = RollLaw.best (OrdT.rollMax (t := .float64)) (Float.ofBits a) (Float.ofBits b) := by
  rw [← dec_maxB]; unfold maxW maxB; rw [sel64_eq]

theorem dec_minW (a b : UInt64) : Float.ofBits (minW a b) = RollLaw.best (OrdT.rollMin (t := .float64)) (Float.ofBits a) (Float.ofBits b) := by
  rw [← dec_minB]; unfold minW minB; rw [sel64_eq]

end WinKern

/-! As ordens dos inteiros. -/

theorem RollLaw.maxI64 : RollLaw (OrdT.rollMax (t := .int64)) (UInt64.toInt64 0x8000000000000000) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide (Int64.minValue < x) = false := h
    exact Int64.le_antisymm (Int64.not_lt.mp (of_decide_eq_false h)) (Int64.minValue_le x)
  · exact decide_eq_false (Int64.not_lt.mpr (Int64.minValue_le a))

theorem RollLaw.maxI32 : RollLaw (OrdT.rollMax (t := .int32)) (UInt32.toInt32 0x80000000) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide (Int32.minValue < x) = false := h
    exact Int32.le_antisymm (Int32.not_lt.mp (of_decide_eq_false h)) (Int32.minValue_le x)
  · exact decide_eq_false (Int32.not_lt.mpr (Int32.minValue_le a))

theorem RollLaw.minI64 : RollLaw (OrdT.rollMin (t := .int64)) (UInt64.toInt64 0x7FFFFFFFFFFFFFFF) := by
  refine .minN (lt := OrdT.lt (t := .int64)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < Int64.maxValue) = false := h
    exact Int64.le_antisymm (Int64.le_maxValue x) (Int64.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (Int64.not_lt.mpr (Int64.le_maxValue a))

theorem RollLaw.minI32 : RollLaw (OrdT.rollMin (t := .int32)) (UInt32.toInt32 0x7FFFFFFF) := by
  refine .minN (lt := OrdT.lt (t := .int32)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < Int32.maxValue) = false := h
    exact Int32.le_antisymm (Int32.le_maxValue x) (Int32.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (Int32.not_lt.mpr (Int32.le_maxValue a))

/-! Os de 8 e 16 bits. -/

theorem RollLaw.maxInt8 : RollLaw (OrdT.rollMax (t := .int8)) (UInt8.toInt8 (0x80 : UInt8)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide (Int8.minValue < x) = false := h
    exact Int8.le_antisymm (Int8.not_lt.mp (of_decide_eq_false h)) (Int8.minValue_le x)
  · exact decide_eq_false (Int8.not_lt.mpr (Int8.minValue_le a))

theorem RollLaw.minInt8 : RollLaw (OrdT.rollMin (t := .int8)) (UInt8.toInt8 (0x7F : UInt8)) := by
  refine .minN (lt := OrdT.lt (t := .int8)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < Int8.maxValue) = false := h
    exact Int8.le_antisymm (Int8.le_maxValue x) (Int8.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (Int8.not_lt.mpr (Int8.le_maxValue a))

theorem RollLaw.maxInt16 : RollLaw (OrdT.rollMax (t := .int16)) (UInt16.toInt16 (0x8000 : UInt16)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide (Int16.minValue < x) = false := h
    exact Int16.le_antisymm (Int16.not_lt.mp (of_decide_eq_false h)) (Int16.minValue_le x)
  · exact decide_eq_false (Int16.not_lt.mpr (Int16.minValue_le a))

theorem RollLaw.minInt16 : RollLaw (OrdT.rollMin (t := .int16)) (UInt16.toInt16 (0x7FFF : UInt16)) := by
  refine .minN (lt := OrdT.lt (t := .int16)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < Int16.maxValue) = false := h
    exact Int16.le_antisymm (Int16.le_maxValue x) (Int16.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (Int16.not_lt.mpr (Int16.le_maxValue a))

theorem RollLaw.maxUInt8 : RollLaw (OrdT.rollMax (t := .uint8)) (id (0 : UInt8)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide ((0 : UInt8) < x) = false := h
    exact UInt8.le_antisymm (UInt8.not_lt.mp (of_decide_eq_false h)) (UInt8.le_iff_toNat_le.mpr (Nat.zero_le _))
  · exact decide_eq_false (UInt8.not_lt.mpr (UInt8.le_iff_toNat_le.mpr (Nat.zero_le _)))

theorem RollLaw.minUInt8 : RollLaw (OrdT.rollMin (t := .uint8)) (id (0xFF : UInt8)) := by
  refine .minN (lt := OrdT.lt (t := .uint8)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < (0xFF : UInt8)) = false := h
    exact UInt8.le_antisymm (UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt)) (UInt8.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (UInt8.not_lt.mpr (UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt_succ a.toNat_lt)))

theorem RollLaw.maxUInt16 : RollLaw (OrdT.rollMax (t := .uint16)) (id (0 : UInt16)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide ((0 : UInt16) < x) = false := h
    exact UInt16.le_antisymm (UInt16.not_lt.mp (of_decide_eq_false h)) (UInt16.le_iff_toNat_le.mpr (Nat.zero_le _))
  · exact decide_eq_false (UInt16.not_lt.mpr (UInt16.le_iff_toNat_le.mpr (Nat.zero_le _)))

theorem RollLaw.maxUInt32 : RollLaw (OrdT.rollMax (t := .uint32)) (id (0 : UInt32)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide ((0 : UInt32) < x) = false := h
    exact UInt32.le_antisymm (UInt32.not_lt.mp (of_decide_eq_false h)) (UInt32.le_iff_toNat_le.mpr (Nat.zero_le _))
  · exact decide_eq_false (UInt32.not_lt.mpr (UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)))

theorem RollLaw.maxUInt64 : RollLaw (OrdT.rollMax (t := .uint64)) (id (0 : UInt64)) := by
  refine .max (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) (fun x h => ?_) fun a => ?_
  · have h : decide ((0 : UInt64) < x) = false := h
    exact UInt64.le_antisymm (UInt64.not_lt.mp (of_decide_eq_false h)) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
  · exact decide_eq_false (UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)))

theorem RollLaw.minUInt16 : RollLaw (OrdT.rollMin (t := .uint16)) (id (0xFFFF : UInt16)) := by
  refine .minN (lt := OrdT.lt (t := .uint16)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < (0xFFFF : UInt16)) = false := h
    exact UInt16.le_antisymm (UInt16.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt)) (UInt16.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (UInt16.not_lt.mpr (UInt16.le_iff_toNat_le.mpr (Nat.le_of_lt_succ a.toNat_lt)))

theorem RollLaw.minUInt32 : RollLaw (OrdT.rollMin (t := .uint32)) (id (0xFFFFFFFF : UInt32)) := by
  refine .minN (lt := OrdT.lt (t := .uint32)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < (0xFFFFFFFF : UInt32)) = false := h
    exact UInt32.le_antisymm (UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt)) (UInt32.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (UInt32.not_lt.mpr (UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ a.toNat_lt)))

theorem RollLaw.minUInt64 : RollLaw (OrdT.rollMin (t := .uint64)) (id (0xFFFFFFFFFFFFFFFF : UInt64)) := by
  refine .minN (lt := OrdT.lt (t := .uint64)) (nan := fun _ => false) (fun _ _ => OrdT.asymm) (fun _ _ _ => OrdT.trans_false) rfl (fun x _ h => ?_) fun a _ => ?_
  · have h : decide (x < (0xFFFFFFFFFFFFFFFF : UInt64)) = false := h
    exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ x.toNat_lt)) (UInt64.not_lt.mp (of_decide_eq_false h))
  · exact decide_eq_false (UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ a.toNat_lt)))

/-! Um laço por tipo. Ficam fora das instâncias porque o compilador não especializa o código delas. -/

def RollK.mean (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (α := Float) (β := Float) rollMean w m (vs.map (·.1))) :=
  .rollFMean w m .mean

/-- Os kernels de cada tipo. -/
class RollSumT (t : DType) [NumT t] where
  sumK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList rollSum w m (vs.map (·.1)))

def RollK.sumKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList rollSum w m (vs.map (·.1))) :=
  .rollSumK .int64 (· + ·) (· - ·) 0 WinKern.RollRep.sumI64 (.sum (t := .int64) Int64 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .int64 := ⟨RollK.sumKInt64⟩
def RollK.sumKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList rollSum w m (vs.map (·.1))) :=
  .rollSumK .int32 (· + ·) (· - ·) 0 WinKern.RollRep.sumI32 (.sum (t := .int32) Int32 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .int32 := ⟨RollK.sumKInt32⟩
def RollK.sumKUInt32 (w m : Nat) : WinKern (t := .uint32) (u := .uint32) (fun vs => rollList rollSum w m (vs.map (·.1))) :=
  .rollSumK .uint32 (· + ·) (· - ·) 0 WinKern.RollRep.sumU32 (.sum (t := .uint32) UInt32 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .uint32 := ⟨RollK.sumKUInt32⟩
def RollK.sumKUInt64 (w m : Nat) : WinKern (t := .uint64) (u := .uint64) (fun vs => rollList rollSum w m (vs.map (·.1))) :=
  .rollSumK .uint64 (· + ·) (· - ·) 0 WinKern.RollRep.sumU64 (.sum (t := .uint64) UInt64 (fun a x => a + x) 0 id rfl fun _ _ => rfl) w m
instance : RollSumT .uint64 := ⟨RollK.sumKUInt64⟩
def RollK.sumKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList rollSum w m (vs.map (·.1))) :=
  .rollFSum w m (.sum (t := .float64) Float (fun a x => a + x) 0 id rfl fun _ _ => rfl)
instance : RollSumT .float64 := ⟨RollK.sumKFloat64⟩

class RollBestT (t : DType) [OrdT t] where
  maxK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1)))
  minK (w m : Nat) : WinKern (t := t) (u := t) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1)))

def RollK.maxKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .int64 (WinKern.bestW (WinKern.RollRep.dec .int64) (OrdT.rollMax (t := .int64))) (WinKern.bestW (WinKern.RollRep.dec .int64) (OrdT.rollMax (t := .int64))) 0x8000000000000000 (0 : Int64) RollLaw.maxI64 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKInt64 (w m : Nat) : WinKern (t := .int64) (u := .int64) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .int64 (WinKern.bestW (WinKern.RollRep.dec .int64) (OrdT.rollMin (t := .int64))) (WinKern.bestW (WinKern.RollRep.dec .int64) (OrdT.rollMin (t := .int64))) 0x7FFFFFFFFFFFFFFF (0 : Int64) RollLaw.minI64 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .int64 := ⟨RollK.maxKInt64, RollK.minKInt64⟩
def RollK.maxKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .int32 (WinKern.bestW (WinKern.RollRep.dec .int32) (OrdT.rollMax (t := .int32))) (WinKern.bestW (WinKern.RollRep.dec .int32) (OrdT.rollMax (t := .int32))) 0x80000000 (0 : Int32) RollLaw.maxI32 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKInt32 (w m : Nat) : WinKern (t := .int32) (u := .int32) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .int32 (WinKern.bestW (WinKern.RollRep.dec .int32) (OrdT.rollMin (t := .int32))) (WinKern.bestW (WinKern.RollRep.dec .int32) (OrdT.rollMin (t := .int32))) 0x7FFFFFFF (0 : Int32) RollLaw.minI32 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .int32 := ⟨RollK.maxKInt32, RollK.minKInt32⟩
def RollK.maxKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .float64 WinKern.maxB WinKern.maxW 0xFFF0000000000000 (0 : Float) RollLaw.maxF WinKern.dec_maxB WinKern.dec_maxW w m
def RollK.minKFloat64 (w m : Nat) : WinKern (t := .float64) (u := .float64) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .float64 WinKern.minB WinKern.minW 0x7FF0000000000000 (0 : Float) RollLaw.minF WinKern.dec_minB WinKern.dec_minW w m
instance : RollBestT .float64 := ⟨RollK.maxKFloat64, RollK.minKFloat64⟩
def RollK.maxKFloat32 (w m : Nat) : WinKern (t := .float32) (u := .float32) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .float32 WinKern.maxB32 WinKern.maxB32 0xFF800000 (0 : Float32) RollLaw.maxF32 WinKern.dec_maxB32 WinKern.dec_maxB32 w m
def RollK.minKFloat32 (w m : Nat) : WinKern (t := .float32) (u := .float32) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .float32 WinKern.minB32 WinKern.minB32 0x7F800000 (0 : Float32) RollLaw.minF32 WinKern.dec_minB32 WinKern.dec_minB32 w m
instance : RollBestT .float32 := ⟨RollK.maxKFloat32, RollK.minKFloat32⟩
def RollK.maxKInt8 (w m : Nat) : WinKern (t := .int8) (u := .int8) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .int8 (WinKern.bestW (WinKern.RollRep.dec .int8) (OrdT.rollMax (t := .int8))) (WinKern.bestW (WinKern.RollRep.dec .int8) (OrdT.rollMax (t := .int8))) 0x80 (0 : Int8) RollLaw.maxInt8 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKInt8 (w m : Nat) : WinKern (t := .int8) (u := .int8) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .int8 (WinKern.bestW (WinKern.RollRep.dec .int8) (OrdT.rollMin (t := .int8))) (WinKern.bestW (WinKern.RollRep.dec .int8) (OrdT.rollMin (t := .int8))) 0x7F (0 : Int8) RollLaw.minInt8 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .int8 := ⟨RollK.maxKInt8, RollK.minKInt8⟩
def RollK.maxKInt16 (w m : Nat) : WinKern (t := .int16) (u := .int16) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .int16 (WinKern.bestW (WinKern.RollRep.dec .int16) (OrdT.rollMax (t := .int16))) (WinKern.bestW (WinKern.RollRep.dec .int16) (OrdT.rollMax (t := .int16))) 0x8000 (0 : Int16) RollLaw.maxInt16 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKInt16 (w m : Nat) : WinKern (t := .int16) (u := .int16) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .int16 (WinKern.bestW (WinKern.RollRep.dec .int16) (OrdT.rollMin (t := .int16))) (WinKern.bestW (WinKern.RollRep.dec .int16) (OrdT.rollMin (t := .int16))) 0x7FFF (0 : Int16) RollLaw.minInt16 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .int16 := ⟨RollK.maxKInt16, RollK.minKInt16⟩
def RollK.maxKUInt8 (w m : Nat) : WinKern (t := .uint8) (u := .uint8) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .uint8 (WinKern.bestW (WinKern.RollRep.dec .uint8) (OrdT.rollMax (t := .uint8))) (WinKern.bestW (WinKern.RollRep.dec .uint8) (OrdT.rollMax (t := .uint8))) 0 (0 : UInt8) RollLaw.maxUInt8 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKUInt8 (w m : Nat) : WinKern (t := .uint8) (u := .uint8) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .uint8 (WinKern.bestW (WinKern.RollRep.dec .uint8) (OrdT.rollMin (t := .uint8))) (WinKern.bestW (WinKern.RollRep.dec .uint8) (OrdT.rollMin (t := .uint8))) 0xFF (0 : UInt8) RollLaw.minUInt8 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .uint8 := ⟨RollK.maxKUInt8, RollK.minKUInt8⟩
def RollK.maxKUInt16 (w m : Nat) : WinKern (t := .uint16) (u := .uint16) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .uint16 (WinKern.bestW (WinKern.RollRep.dec .uint16) (OrdT.rollMax (t := .uint16))) (WinKern.bestW (WinKern.RollRep.dec .uint16) (OrdT.rollMax (t := .uint16))) 0 (0 : UInt16) RollLaw.maxUInt16 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.maxKUInt32 (w m : Nat) : WinKern (t := .uint32) (u := .uint32) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .uint32 (WinKern.bestW (WinKern.RollRep.dec .uint32) (OrdT.rollMax (t := .uint32))) (WinKern.bestW (WinKern.RollRep.dec .uint32) (OrdT.rollMax (t := .uint32))) 0 (0 : UInt32) RollLaw.maxUInt32 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.maxKUInt64 (w m : Nat) : WinKern (t := .uint64) (u := .uint64) (fun vs => rollList (rollBest OrdT.rollMax) w m (vs.map (·.1))) :=
  .rollBestK .uint64 (WinKern.bestW (WinKern.RollRep.dec .uint64) (OrdT.rollMax (t := .uint64))) (WinKern.bestW (WinKern.RollRep.dec .uint64) (OrdT.rollMax (t := .uint64))) 0 (0 : UInt64) RollLaw.maxUInt64 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKUInt16 (w m : Nat) : WinKern (t := .uint16) (u := .uint16) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .uint16 (WinKern.bestW (WinKern.RollRep.dec .uint16) (OrdT.rollMin (t := .uint16))) (WinKern.bestW (WinKern.RollRep.dec .uint16) (OrdT.rollMin (t := .uint16))) 0xFFFF (0 : UInt16) RollLaw.minUInt16 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKUInt32 (w m : Nat) : WinKern (t := .uint32) (u := .uint32) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .uint32 (WinKern.bestW (WinKern.RollRep.dec .uint32) (OrdT.rollMin (t := .uint32))) (WinKern.bestW (WinKern.RollRep.dec .uint32) (OrdT.rollMin (t := .uint32))) 0xFFFFFFFF (0 : UInt32) RollLaw.minUInt32 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
def RollK.minKUInt64 (w m : Nat) : WinKern (t := .uint64) (u := .uint64) (fun vs => rollList (rollBest OrdT.rollMin) w m (vs.map (·.1))) :=
  .rollBestK .uint64 (WinKern.bestW (WinKern.RollRep.dec .uint64) (OrdT.rollMin (t := .uint64))) (WinKern.bestW (WinKern.RollRep.dec .uint64) (OrdT.rollMin (t := .uint64))) 0xFFFFFFFFFFFFFFFF (0 : UInt64) RollLaw.minUInt64 (WinKern.dec_bestW _ _) (WinKern.dec_bestW _ _) w m
instance : RollBestT .uint16 := ⟨RollK.maxKUInt16, RollK.minKUInt16⟩
instance : RollBestT .uint32 := ⟨RollK.maxKUInt32, RollK.minKUInt32⟩
instance : RollBestT .uint64 := ⟨RollK.maxKUInt64, RollK.minKUInt64⟩

namespace Expr
variable {σ : Schema} {t : DType}

/-- `.rolling_sum(window_size, min_samples)`: soma dos valores não nulos das últimas `windowSize` linhas, contando a própria; nula se
forem menos que `minSamples`. Inteiros de 8 e 16 bits somam em `int64`; os outros dão a volta no tipo. -/
def rollingSum {u : DType} [S : SumT t u] [NumT u] [R : RollSumT u] (e : Expr σ t) (windowSize : Nat) (minSamples : Nat := windowSize) : WinExpr σ u :=
  { name := s!"rolling_sum[{windowSize}, {minSamples}]", e := S.wide e, f := fun vs => rollList rollSum windowSize minSamples (vs.map (·.1)), P := .nil,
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
