import Tabulean.Api.Str
import Tabulean.Compute.TextPut

/-! # `.str.replace` e `.str.replace_all`

O padrão é literal, como em `contains`: não há expressões regulares. A definição é `replaceList`, da esquerda
para a direita e sem sobreposição. A execução procura o padrão nos bytes (`Utf8.repGo`) e copia os trechos. -/

namespace Tabulean

/-- Mais uma troca cabe no limite `n`? (`none`: sem limite.) -/
@[inline] def more : Option Nat → Bool
  | some 0 => false
  | _ => true

/-- O limite depois de uma troca. -/
@[inline] def less : Option Nat → Option Nat
  | some n => some (n - 1)
  | none => none

section
variable {α : Type} [DecidableEq α]

/-- Troca por `rep` as ocorrências de `pat`, que não é vazio, da esquerda para a direita. -/
def repL (pat rep : List α) (n : Option Nat) : List α → List α
  | [] => []
  | c :: l => if more n ∧ pat <+: c :: l then rep ++ repL pat rep (less n) (l.drop (pat.length - 1)) else c :: repL pat rep n l
termination_by l => l.length
decreasing_by all_goals simp <;> omega

/-- `rep` antes de cada elemento e no fim: o que é trocar o padrão vazio. -/
def insL (rep : List α) : Option Nat → List α → List α
  | n, [] => if more n then rep else []
  | n, c :: l => if more n then rep ++ c :: insL rep (less n) l else c :: l

theorem repL_stop (pat rep l : List α) : repL pat rep (some 0) l = l := by
  induction l with
  | nil => rw [repL]
  | cons c l ih => rw [repL, ite_eq_right (by simp [more]), ih]

theorem repL_short (pat rep : List α) (n : Option Nat) (l : List α) (h : l.length < pat.length) : repL pat rep n l = l := by
  induction l generalizing n with
  | nil => rw [repL]
  | cons c l ih =>
    rw [repL, ite_eq_right (fun k => by have := k.2.length_le; omega), ih _ (by simp at h; omega)]

end

/-- Os `n` primeiros `pat` de `l` viram `rep` (`none`: todos), sem sobreposição. O padrão vazio está antes de cada
caractere e no fim. -/
def replaceList (pat rep : List Char) (n : Option Nat) (l : List Char) : List Char :=
  if pat = [] then insL rep n l else repL pat rep n l

namespace Utf8

/-! ## Em bytes -/

/-- Os bytes que não iniciam caractere passam sem troca. -/
theorem repL_skip {pb rb : List UInt8} {z : UInt8} {u : List UInt8} (hp : pb = z :: u) (hz : first z = true) (n : Option Nat)
    (t r : List UInt8) (ht : ∀ y ∈ t, first y = false) : repL pb rb n (t ++ r) = t ++ repL pb rb n r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    rw [List.cons_append, repL, ite_eq_right, ih fun y hy => ht y (List.mem_cons_of_mem _ hy)]; rfl
    rintro ⟨_, k⟩
    rw [hp] at k
    obtain ⟨_, k⟩ := k
    have := (List.cons.inj k).1
    rw [this, ht y (List.mem_cons_self ..)] at hz; cases hz

/-- **Trocar nos bytes é trocar nos caracteres.** -/
theorem repL_enc (pat rep : List Char) (hpat : pat ≠ []) (n : Option Nat) (l : List Char) :
    repL (enc pat) (enc rep) n (enc l) = enc (repL pat rep n l) := by
  obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hpat
  obtain ⟨z, u, hz, hz1, _⟩ := char_bytes p0
  induction hl : l.length using Nat.strongRecOn generalizing n l with
  | ind k ih =>
    cases l with
    | nil => rw [show enc [] = [] from rfl, repL, repL]; rfl
    | cons c l =>
      obtain ⟨y, t, hy, _, ht⟩ := char_bytes c
      have he : enc (c :: l) = y :: (t ++ enc l) := by rw [enc_cons, hy]; rfl
      have hpre : enc (p0 :: ps) <+: y :: (t ++ enc l) ↔ p0 :: ps <+: c :: l := by rw [← he]; exact enc_prefix
      rw [he, repL, repL]
      by_cases h : more n = true ∧ p0 :: ps <+: c :: l
      · rw [ite_eq_left ⟨h.1, hpre.mpr h.2⟩, ite_eq_left h, enc_append]
        obtain ⟨m, hm⟩ := h.2
        obtain ⟨rfl, hm'⟩ := List.cons.inj hm
        have hm : ps ++ m = l := hm'
        have e1 : (t ++ enc l).drop ((enc (p0 :: ps)).length - 1) = enc m := by
          rw [← hm, enc_append, enc_cons, hy, ← List.append_assoc]
          simp only [List.length_append, List.length_cons]
          rw [show t.length + 1 + (enc ps).length - 1 = (t ++ enc ps).length by simp, List.drop_left]
        have e2 : l.drop ((p0 :: ps).length - 1) = m := by rw [← hm]; simp
        rw [e1, e2, ih m.length (by rw [← hl, ← hm]; simp; omega) _ m rfl]
      · rw [ite_eq_right (fun k => h ⟨k.1, hpre.mp k.2⟩), ite_eq_right h, enc_cons c, hy,
          repL_skip (show enc (p0 :: ps) = z :: (u ++ enc ps) by rw [enc_cons, hz]; rfl) hz1 _ _ _ ht,
          ih l.length (by rw [← hl]; simp) _ l rfl]
        rfl

/-- O limite em duas variáveis, `b` (há limite?) e `k`: um `Option` compartilhado entre tarefas custa caro na execução. -/
abbrev lim (b : Bool) (k : Nat) : Option Nat := if b then some k else none

theorem more_lim (b : Bool) (k : Nat) : more (lim b k) = !(b && k == 0) := by
  cases b <;> cases k <;> rfl

theorem less_lim (b : Bool) (k : Nat) : less (lim b k) = lim b (k - 1) := by cases b <;> rfl

/-- Troca em `d[p, e)`, com `[s, p)` já visto e ainda não copiado: procura `pb`, de primeiro byte `f`, até `q` (a última posição
em que ele cabe, mais um). -/
def repGo (d pb rb : ByteArray) (f : UInt8) (hpb : 0 < pb.size) (e : Nat) (q : USize) (hq : q.toNat + pb.size ≤ d.size + 1)
    (hs : q.toNat + pb.size ≤ 2 ^ 32) (p s : USize) (b : Bool) (n : Nat) (a : ByteArray) : ByteArray :=
  if h : p < q then
    have hp := USize.lt_iff_toNat_lt.mp h
    if d.uget p (by omega) == f && !(b && n == 0) && eqAt d pb p.toNat (by omega) (by omega) then
      let r := p + USize.ofNat pb.size
      repGo d pb rb f hpb e q hq hs r r b (n - 1) (putBytes (putBytes a d s.toNat p.toNat) rb 0 rb.size)
    else repGo d pb rb f hpb e q hq hs (p + 1) s b n a
  else putBytes a d s.toNat e
termination_by d.size + 1 - p.toNat
decreasing_by
  · have big := USize.le_size
    rw [USize.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)]; omega
  · rw [usize_toNat_succ p q h]; omega

theorem toList_repGo {d pb rb : ByteArray} {f : UInt8} {hpb : 0 < pb.size} (hf : pb[0] = f) {e : Nat} (he : e ≤ d.size) {q : USize} {hq hs}
    (hqe : q.toNat + pb.size = e + 1) (p s : USize) (b : Bool) (n : Nat) (a : ByteArray) (h1 : s.toNat ≤ p.toNat) (h2 : p.toNat ≤ e) :
    (repGo d pb rb f hpb e q hq hs p s b n a).data.toList =
      a.data.toList ++ bs d s.toNat p.toNat ++ repL pb.data.toList rb.data.toList (lim b n) (bs d p.toNat e) := by
  have hl : pb.data.toList.length = pb.size := by simp
  have all : ∀ b : ByteArray, bs b 0 b.size = b.data.toList := fun b => by rw [← bs_extract, ByteArray.extract_zero_size]
  induction p, s, n, a using repGo.induct (d := d) (pb := pb) (rb := rb) (f := f) (hpb := hpb) (q := q) (hq := hq) (hs := hs) (b := b) with
  | case1 p s n a h hp k r ih =>
    have big := USize.le_size
    have hr : r.toNat = p.toNat + pb.size := by
      show (p + USize.ofNat pb.size).toNat = _
      rw [USize.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by have := USize.size_eq_two_pow; omega)]
    rw [repGo, dite_eq_left h]
    simp only [k, ite_true]
    rw [ih (Nat.le_refl _) (by omega), ← less_lim]
    simp only [Bool.and_eq_true, ← more_lim] at k
    have k2 := eqAt_iff.mp k.2
    have c := bs_cons (b := d) (p := p.toNat) (e := e) (by omega) he
    have hpre : pb.data.toList <+: bs d p.toNat e := by
      rw [← k2, ← bs_split d (Nat.le_add_right _ pb.size) (by omega : _ ≤ e)]; exact List.prefix_append ..
    rw [c] at hpre ⊢
    conv => rhs; rw [repL, ite_eq_left ⟨k.1.2, hpre⟩]
    rw [toList_putBytes, toList_putBytes, all, bs_nil (Nat.le_refl _), hl, bs_drop, hr,
      show p.toNat + 1 + (pb.size - 1) = p.toNat + pb.size by omega]
    simp only [List.append_assoc, List.append_nil]
  | case2 p s n a h hp k ih =>
    have hs' := usize_toNat_succ p q h
    rw [repGo, dite_eq_left h]
    simp only [k]
    have c := bs_cons (b := d) (p := p.toNat) (e := e) (by omega) he
    have hn : ¬ (more (lim b n) = true ∧ pb.data.toList <+: bs d p.toNat e) := by
      rintro ⟨m1, m2⟩
      apply k
      have m3 := List.prefix_iff_eq_take.mp m2
      rw [hl, bs_take _ _ _ _ (by omega)] at m3
      have m4 := eqAt_iff (b := d) (pb := pb) (p := p.toNat) (h := by omega) (hs := by omega) |>.mpr m3.symm
      have hpl := bs_cons (b := pb) hpb (Nat.le_refl _)
      rw [all] at hpl
      rw [bs_cons (by omega) (by omega), hpl] at m3
      simp only [Bool.and_eq_true, ← more_lim, m1, m4, and_true, beq_iff_eq]
      rw [← hf]; exact (List.cons.inj m3).1.symm
    refine (ih (by omega) (by omega)).trans ?_
    rw [hs', ← bs_split d h1 (Nat.le_succ _), bs_cons (p := p.toNat) (by omega) (by omega), bs_nil (Nat.le_refl (p.toNat + 1))]
    conv => rhs; rw [c]
    rw [c] at hn
    conv => rhs; rw [repL, ite_eq_right hn]
    simp
  | case3 p s n a h =>
    have h := mt USize.lt_iff_toNat_lt.mpr h
    rw [repGo, dite_eq_right (mt USize.lt_iff_toNat_lt.mp h), toList_putBytes, repL_short _ _ _ _ (by rw [length_bs he, hl]; omega),
      List.append_assoc, bs_split d h1 h2]

end Utf8

namespace StrKern
open Utf8
variable {n : Nat}

theorem toList_ne_nil {x : String} (h : 0 < x.toByteArray.size) : x.toList ≠ [] := by
  intro h0
  have e : x.toByteArray.data.toList.length = 0 := by rw [← enc_toList, h0]; rfl
  have : x.toByteArray.data.toList.length = x.toByteArray.size := by simp
  omega

/-- `replace` de um padrão não vazio, por coluna. -/
@[inline] def replace? (pb rb : ByteArray) (b : Bool) (k : Nat) (hpb : 0 < pb.size) (s : StrBuf n) (h : n * 8 < USize.size) : Option (StrBuf n) :=
  if s.clean then
    if hk : allOk s = true then
      let f := pb[0]
      StrBuf.put? (fun i a =>
        have h2 := (StrBuf.rowOk_iff (allOk_spec hk i)).2.1
        have h3 := s.stop_lt i
        if k2 : s.start i + pb.size ≤ s.stop i then
          have big := USize.le_size
          have e : (USize.ofNat (s.stop i - pb.size + 1)).toNat = s.stop i - pb.size + 1 := toNat_ofNat_lt (by omega)
          let p := USize.ofNat (s.start i)
          repGo s.data pb rb f hpb (s.stop i) (USize.ofNat (s.stop i - pb.size + 1)) (by rw [e]; omega) (by rw [e]; omega) p p b k a
        else putBytes a s.data (s.start i) (s.stop i)) h
    else none
  else none

theorem load_replace? (pat rep : String) (b : Bool) (k : Nat) (hpb : 0 < pat.toByteArray.size) (s r : StrBuf n) (h : n * 8 < USize.size) (i : Fin n)
    (e : replace? pat.toByteArray rep.toByteArray b k hpb s h = some r) :
    r.load i = String.ofList (repL pat.toList rep.toList (lim b k) (s.load i).toList) := by
  unfold replace? at e
  split at e
  · rename_i hc
    split at e
    · rename_i hk
      refine StrBuf.load_put?_enc (fun i => repL pat.toList rep.toList (lim b k) (s.load i).toList) (fun j a => ?_) e i
      have hj := allOk_spec hk j
      obtain ⟨h1, h2, _⟩ := StrBuf.rowOk_iff hj
      have h3 := s.stop_lt j
      have hp := toList_ne_nil hpb
      rw [← repL_enc _ _ hp, StrBuf.enc_load hc hj, enc_toList, enc_toList]
      have hl : pat.toByteArray.data.toList.length = pat.toByteArray.size := by simp
      split
      · rename_i k2
        have big := USize.le_size
        have e1 : (USize.ofNat (s.stop j - pat.toByteArray.size + 1)).toNat = s.stop j - pat.toByteArray.size + 1 := toNat_ofNat_lt (by omega)
        have e2 : (USize.ofNat (s.start j)).toNat = s.start j := toNat_ofNat_lt (by omega)
        rw [toList_repGo rfl h2 (by rw [e1]; omega) _ _ _ _ _ (Nat.le_refl _) (by rw [e2]; exact h1), e2, bs_nil (Nat.le_refl _), List.append_nil]
      · rename_i k2
        rw [toList_putBytes, repL_short _ _ _ _ (by rw [length_bs h2, hl]; omega)]
    · cases e
  · cases e

/-- `replaceList` por coluna. -/
def replace (pat rep : String) (b : Bool) (k : Nat) :
    Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList (replaceList pat.toList rep.toList (lim b k) (x : String).toList))) :=
  let pb := pat.toByteArray
  let rb := rep.toByteArray
  if hpb : 0 < pb.size then
    .textCol (fun x => String.ofList (replaceList pat.toList rep.toList (lim b k) x.toList)) (replace? pb rb b k hpb) (fun s r h i e => by
      rw [load_replace? pat rep b k hpb s r h i e]
      unfold replaceList
      rw [ite_eq_right (toList_ne_nil hpb)])
  else .total (t := .utf8) (u := .utf8) (fun x => String.ofList (replaceList pat.toList rep.toList (lim b k) (x : String).toList))

end StrKern

namespace StrExpr
variable {σ : Schema}

/-- `.str.replace(pattern, value, literal=True, n=n)`: troca as `n` primeiras ocorrências de `pat` por `value`; com `n < 0`,
todas. O padrão e o valor são sempre literais. -/
def replace (s : StrExpr σ) (pat value : String) (n : Int := 1) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) s!"str.replace[{pat.quote}, {value.quote}, n={n}]"
    (fun x => some (String.ofList (replaceList pat.toList value.toList (Utf8.lim (decide (0 ≤ n)) n.toNat) (x : String).toList)))
    (StrKern.replace pat value (decide (0 ≤ n)) n.toNat) s.e

/-- `.str.replace_all(pattern, value, literal=True)`: troca todas as ocorrências. -/
def replaceAll (s : StrExpr σ) (pat value : String) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) s!"str.replace_all[{pat.quote}, {value.quote}]"
    (fun x => some (String.ofList (replaceList pat.toList value.toList none (x : String).toList))) (StrKern.replace pat value false 0) s.e

/-- **Especificação de `replace`**. -/
theorem eval_replace (s : StrExpr σ) (pat value : String) (n : Int) (r : Row σ) : (s.replace pat value n).eval r =
    (s.e.eval r).map (fun x : String =>
      String.ofList (replaceList pat.toList value.toList (if n < 0 then none else some n.toNat) x.toList)) := by
  have e : Utf8.lim (decide (0 ≤ n)) n.toNat = if n < 0 then none else some n.toNat := by
    by_cases h : n < 0
    · rw [ite_eq_left h, show decide (0 ≤ n) = false by simp; omega]; rfl
    · rw [ite_eq_right h, show decide (0 ≤ n) = true by simp; omega]; rfl
  simp only [replace, Expr.eval, e]; cases s.e.eval r <;> rfl

/-- **Especificação de `replaceAll`**. -/
theorem eval_replaceAll (s : StrExpr σ) (pat value : String) (r : Row σ) : (s.replaceAll pat value).eval r =
    (s.e.eval r).map (fun x : String => String.ofList (replaceList pat.toList value.toList none x.toList)) := by
  simp only [replaceAll, Expr.eval]; cases s.e.eval r <;> rfl

end StrExpr

/-- **Sem ocorrência, nada muda.** -/
theorem replaceList_of_not_infix (pat rep : List Char) (n : Option Nat) (l : List Char) (h : ¬ pat <:+: l) : replaceList pat rep n l = l := by
  unfold replaceList
  rw [ite_eq_right (by rintro rfl; exact h (List.nil_infix))]
  induction l with
  | nil => rw [repL]
  | cons c l ih =>
    rw [repL, ite_eq_right fun k => h k.2.isInfix, ih fun k => h (k.trans (List.suffix_cons c l).isInfix)]

/-- **Uma ocorrência**: a primeira troca é na primeira posição em que `pat` aparece (`a` é o que vem antes dela). -/
theorem replaceList_first (pat rep : List Char) (hp : pat ≠ []) (n : Option Nat) (hn : more n = true) (a b : List Char)
    (h : ∀ k, k < a.length → ¬ pat <+: (a ++ (pat ++ b)).drop k) :
    replaceList pat rep n (a ++ (pat ++ b)) = a ++ (rep ++ replaceList pat rep (less n) b) := by
  simp only [replaceList, ite_eq_right hp]
  induction a with
  | nil =>
    obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hp
    rw [List.nil_append, List.nil_append, List.cons_append, repL, ite_eq_left ⟨hn, by rw [← List.cons_append]; exact List.prefix_append ..⟩]
    simp
  | cons c a ih =>
    rw [List.cons_append, repL, ite_eq_right fun k => h 0 (by simp) k.2, ih fun k hk => by simpa using h (k + 1) (by simpa using hk)]; rfl

end Tabulean
