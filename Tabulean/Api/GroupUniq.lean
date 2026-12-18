import Tabulean.Proof.Chain
import Tabulean.Api.PartUnique
import Tabulean.Api.GroupCode
import Std.Data.HashSet.Lemmas

/-! # Distintos de cada grupo, pela cadeia das linhas da chave

Com muitos grupos pequenos, guardar todos os pares (chave, valor) numa tabela custa uma espera de memória por linha. Aqui só a chave entra
na tabela encadeada (`Chain.build`): as linhas de um grupo ficam numa cadeia, em ordem, e os distintos são contados dentro dela.

`Chain.uniq` dá um número por linha: na 1ª linha de cada chave, quantos valores distintos há no grupo; nas outras, zero. Num grupo pequeno,
conta as linhas cujo valor não apareceu antes na cadeia; num grande, que faria essa busca ser quadrática, usa um conjunto. -/

namespace Tabulean
open Raw

section
variable {n : Nat}

/-- Linhas de um filtro que respeita a igualdade: os valores distintos são os das 1ªs ocorrências. -/
theorem distinct_map_filter {α : Type} [BEq α] (f : Fin n → α) (P : Fin n → Bool) (same : Fin n → Fin n → Bool)
    {hash : Fin n → UInt64} (S : Chain.Equiv hash same) (hf : ∀ i j, P i = true → P j = true → same i j = (f i == f j))
    (hP : ∀ i j, same i j = true → P j = true → P i = true) :
    distinct (((List.finRange n).filter P).map f) = (((List.finRange n).filter P).filter (Chain.isFirst same)).map f := by
  have key : ∀ m, m ≤ n → distinct ((((List.finRange n).take m).filter P).map f) =
      ((((List.finRange n).take m).filter P).filter (Chain.isFirst same)).map f := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hmn : m < n := hm
      have ht : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hmn⟩] := by
        rw [List.take_add_one]; simp [hmn]
      have ds : ∀ (l : List α) (a : α), distinct (l ++ [a]) = if (distinct l).contains a then distinct l else distinct l ++ [a] := by
        intro l a; unfold distinct; rw [List.foldl_append]; rfl
      rw [ht, List.filter_append]
      cases hp : P ⟨m, hmn⟩ with
      | false => simpa [hp] using ih (by omega)
      | true =>
        rw [show List.filter P [(⟨m, hmn⟩ : Fin n)] = [⟨m, hmn⟩] by simp [hp], List.map_append, List.filter_append, List.map_append,
          List.map_singleton, ds, ih (by omega)]
        have hmem : ∀ r : Fin n, r ∈ (List.finRange n).take m ↔ r.val < m := by
          intro r
          rw [List.mem_take_iff_getElem]
          constructor
          · rintro ⟨i, hi, rfl⟩; simp at hi ⊢; omega
          · intro h; exact ⟨r.val, by simp; omega, by simp⟩
        have hc : ((((List.finRange n).take m).filter P).filter (Chain.isFirst same) |>.map f).contains (f ⟨m, hmn⟩) =
            !(Chain.isFirst same ⟨m, hmn⟩) := by
          rw [Bool.eq_iff_iff, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_true]
          constructor
          · rintro ⟨x, hx, e⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            obtain ⟨hr, _⟩ := List.mem_filter.mp hr
            obtain ⟨hr, hpr⟩ := List.mem_filter.mp hr
            cases hq : Chain.isFirst same ⟨m, hmn⟩ with
            | false => rfl
            | true =>
              have := (Chain.isFirst_iff _ _).mp hq r ((hmem r).mp hr)
              rw [S.symm _ _ ((hf _ _ hp hpr).trans e)] at this; cases this
          · intro hq
            obtain ⟨r, h1, h2, h3⟩ := S.exists_first ⟨m, hmn⟩
            have hne : r.val ≠ m := fun e => by
              have : r = ⟨m, hmn⟩ := Fin.ext e
              rw [this, hq] at h3; cases h3
            have h1 : r.val ≤ m := h1
            have hpr := hP _ _ h2 hp
            exact ⟨f r, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(hmem r).mpr (by omega), hpr⟩, h3⟩, rfl⟩,
              (hf _ _ hp hpr).symm.trans (S.symm _ _ h2)⟩
        rw [hc]
        cases hq : Chain.isFirst same ⟨m, hmn⟩ <;> simp [hq]
  have := key n (Nat.le_refl n)
  rwa [List.take_of_length_le (by simp)] at this

end

namespace Chain
variable {nr : Nat}

/-- `f` em todas as linhas da cadeia `s`, em ordem. -/
@[specialize] def foldGo {α : Type} (R : Right) (f : α → Fin nr → α) (nU : USize) (hn : nU.toNat ≤ nr) (s : USize) (a : α) : α :=
  let r := nU - s
  if hr : r < nU then foldGo R f nU hn (R.step r s) (f a ⟨r.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn⟩)
  else a
termination_by s.toNat
decreasing_by exact R.step_lt _ _ (pos_of_sub_lt nU s hr)

/-- A primeira linha da cadeia `s` que satisfaz `p` é a linha `i`? -/
@[specialize] def headGo (R : Right) (p : Fin nr → Bool) (i : USize) (nU : USize) (hn : nU.toNat ≤ nr) (s : USize) : Bool :=
  let r := nU - s
  if hr : r < nU then
    if p ⟨r.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn⟩ then r == i
    else headGo R p i nU hn (R.step r s)
  else false
termination_by s.toNat
decreasing_by exact R.step_lt _ _ (pos_of_sub_lt nU s hr)

theorem foldGo_spec {α : Type} (R : Right) (f : α → Fin nr → α) (nU : USize) (hn : nU.toNat = nr) (hn' : nU.toNat ≤ nr) (hns : nr < USize.size)
    (s : USize) (hs : s.toNat ≤ nr) (a : α) : foldGo R f nU hn' s a = (R.rows nr s.toNat).foldl f a := by
  induction e : s.toNat using Nat.strongRecOn generalizing s a with
  | _ m ih =>
    subst e
    rw [foldGo]
    by_cases h : nU - s < nU
    · have hr : (nU - s).toNat < nr := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn'
      have hlt := R.step_lt (nU - s) s (pos_of_sub_lt nU s h)
      rw [rows_step R nU s hn hns hs h hr]
      simp only [h, dite_true, List.foldl_cons]
      exact ih _ hlt _ (by omega) _ rfl
    · rw [rows_end R nU s hn hs h]; simp [h]

theorem headGo_spec (R : Right) (p : Fin nr → Bool) (i : Fin nr) (nU : USize) (hn : nU.toNat = nr) (hn' : nU.toNat ≤ nr) (hns : nr < USize.size)
    (s : USize) (hs : s.toNat ≤ nr) : headGo R p (USize.ofNat i.val) nU hn' s = ((R.rows nr s.toNat).find? p == some i) := by
  induction e : s.toNat using Nat.strongRecOn generalizing s with
  | _ m ih =>
    subst e
    rw [headGo]
    by_cases h : nU - s < nU
    · have hr : (nU - s).toNat < nr := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn'
      have hlt := R.step_lt (nU - s) s (pos_of_sub_lt nU s h)
      rw [rows_step R nU s hn hns hs h hr]
      simp only [h, dite_true, List.find?_cons]
      cases hp : p ⟨(nU - s).toNat, hr⟩ with
      | false => exact ih _ hlt _ (by omega) rfl
      | true =>
        simp only [ite_true]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq, Fin.ext_iff, ← USize.toNat_inj,
          toNat_ofNat_lt (by have := i.isLt; omega)]
    · rw [rows_end R nU s hn hs h]; simp [h]

theorem find_finRange {n : Nat} (p : Fin n → Bool) (i : Fin n) (hi : p i = true) :
    ((List.finRange n).find? p == some i) = !(List.finRange n).any fun r => decide (r.val < i.val) && p r := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.find?_eq_some_iff_getElem]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, not_and, true_implies]
  constructor
  · rintro ⟨_, j, hj, e, H⟩ r hr
    have e : i = ⟨j, by simpa using hj⟩ := by rw [← e]; simp
    have hr' : r.val < j := by rw [e] at hr; exact hr
    have := H r.val hr'
    simpa using this
  · intro H
    exact ⟨hi, i.val, by simp, by simp, fun j hj => by simpa using H ⟨j, by omega⟩ hj⟩

theorem foldl_count {β : Type} (P : β → Bool) (l : List β) (c : Nat) :
    l.foldl (fun (a : UInt64) x => if P x then a + 1 else a) (UInt64.ofNat c) = UInt64.ofNat (c + l.countP P) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.countP_cons]
    cases P x
    · exact ih c
    · simp only [ite_true]
      rw [show UInt64.ofNat c + 1 = UInt64.ofNat (c + 1) from (UInt64.ofNat_add c 1).symm, ih]
      congr 1; omega

/-- O tamanho do conjunto dos valores é o número de distintos. -/
theorem size_hashSet {γ : Type} [BEq γ] [LawfulBEq γ] [Hashable γ] [LawfulHashable γ] (l : List γ) :
    (l.foldl (fun (s : Std.HashSet γ) x => s.insert x) ∅).size = (distinct l).length := by
  have key : ∀ (l : List γ) (s : Std.HashSet γ) (acc : List γ), s.size = acc.length → (∀ x, x ∈ s ↔ x ∈ acc) →
      (l.foldl (fun (s : Std.HashSet γ) x => s.insert x) s).size =
        (l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).length := by
    intro l
    induction l with
    | nil => intro s acc h _; exact h
    | cons x l ih =>
      intro s acc h hm
      rw [List.foldl_cons, List.foldl_cons]
      by_cases hx : x ∈ acc
      · have hs := (hm x).mpr hx
        rw [if_pos (List.contains_iff_mem.mpr hx)]
        refine ih _ _ (by rw [Std.HashSet.size_insert, if_pos hs]; exact h) fun y => ?_
        rw [Std.HashSet.mem_insert, hm, beq_iff_eq]
        exact ⟨fun h => h.elim (fun e => e ▸ hx) id, .inr⟩
      · have hs := fun h => hx ((hm x).mp h)
        rw [if_neg (fun h => hx (List.contains_iff_mem.mp h))]
        refine ih _ _ (by rw [Std.HashSet.size_insert, if_neg hs, h, List.length_append]; rfl) fun y => ?_
        rw [Std.HashSet.mem_insert, hm, beq_iff_eq, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  exact key l ∅ [] (by simp) (by simp)

/-- Até este tamanho, o grupo é contado por busca na própria cadeia. -/
def uniqMax : UInt64 := 32

/-- Distintos do grupo da linha `i`, que começa na entrada `s`. `eqK r i`: mesma chave; `eqV r q`: mesmo valor; `code`: o valor, para o conjunto. -/
@[inline] def uniqAt {γ : Type} [BEq γ] [Hashable γ] (R : Right) (eqK eqV : Fin nr → Fin nr → Bool) (code : Fin nr → γ) (nU : USize)
    (hn : nU.toNat ≤ nr) (s : USize) (i : Fin nr) : UInt64 :=
  if foldGo R (fun (a : UInt64) r => if eqK r i then a + 1 else a) nU hn s 0 ≤ uniqMax then
    foldGo R (fun (a : UInt64) r => if eqK r i && headGo R (fun q => eqK q i && eqV q r) (USize.ofNat r.val) nU hn s then a + 1 else a) nU hn s 0
  else UInt64.ofNat (foldGo R (fun (s : Std.HashSet γ) r => if eqK r i then s.insert (code r) else s) nU hn s ∅).size

/-- Na 1ª linha de cada chave, os distintos do grupo; nas outras, zero. -/
@[inline] def uniq {γ : Type} [BEq γ] [Hashable γ] (hash : Fin nr → UInt64) (eqK eqV : Fin nr → Fin nr → Bool) (code : Fin nr → γ)
    (h : nr * 8 < USize.size) (T : Nat) : Buf UInt64 nr :=
  have hr : nr < USize.size := by omega
  let R := build (fun _ => true) hash (buckets nr) hr
  let nU := USize.ofNat nr
  have hn : nU.toNat ≤ nr := Nat.le_of_eq (toNat_ofNat_lt hr)
  Buf.ofFnT nr (fun i =>
    let s := R.start true (hash i)
    if headGo R (fun r => eqK r i) (USize.ofNat i.val) nU hn s then uniqAt R eqK eqV code nU hn s i else 0) h T

theorem filter_foldl_if {α β : Type} (P : β → Bool) (f : α → β → α) (l : List β) (a : α) :
    l.foldl (fun a x => if P x then f a x else a) a = (l.filter P).foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, List.filter_cons]; cases P x <;> rfl

/-- **Na 1ª linha de uma chave, `uniq` é o número de valores distintos do grupo dela.** -/
theorem get_uniq {β γ : Type} [BEq β] [BEq γ] [LawfulBEq γ] [Hashable γ] [LawfulHashable γ] {hash : Fin nr → UInt64} {eqK eqV : Fin nr → Fin nr → Bool}
    {code : Fin nr → γ} (val : Fin nr → β) (SK : Equiv hash eqK) (hv : ∀ i j, eqV i j = (val i == val j)) (hc : ∀ i j, eqV i j = (code i == code j))
    (h : nr * 8 < USize.size) (h32 : nr < 2 ^ 32) (T : Nat) (i : Fin nr) (hi : isFirst eqK i = true) :
    (uniq hash eqK eqV code h T).get i = UInt64.ofNat (distinct (((List.finRange nr).filter fun r => eqK r i).map val)).length := by
  have hr : nr < USize.size := by omega
  have S : Sides (fun _ => true) hash hash (fun k r => eqK r k) := ⟨h32, by omega, fun k r e => SK.hash_eq r k e⟩
  obtain ⟨h1, h2⟩ := start_spec S hr (buckets nr) (buckets_pos _) (buckets_lt _) true i
  have hU := toNat_ofNat_lt hr
  unfold uniq
  simp only [Buf.get_ofFnT]
  generalize hR : build (fun _ => true) hash (buckets nr) hr = R at h1 h2 ⊢
  generalize R.start true (hash i) = s at h1 h2 ⊢
  simp only [ite_true, Bool.true_and] at h2
  rw [headGo_spec R _ i _ hU _ hr s h1]
  have hf : ((R.rows nr s.toNat).find? fun r => eqK r i) = (List.finRange nr).find? fun r => eqK r i := by
    rw [← List.head?_filter, h2, List.head?_filter]
  rw [hf, find_finRange (fun r => eqK r i) i (SK.refl i)]
  rw [if_pos (show (!(List.finRange nr).any fun r => decide (r.val < i.val) && eqK r i) = true from hi)]
  have hvv : ∀ x y, (code x == code y) = (val x == val y) := fun x y => (hc x y).symm.trans (hv x y)
  unfold uniqAt
  split
  · -- pela cadeia
    let same : Fin nr → Fin nr → Bool := fun a b => eqK a b && eqV a b
    have E : Equiv (fun _ : Fin nr => 0) same := by
      refine ⟨fun a => ?_, fun a b => ?_, fun a b d => ?_, fun _ _ _ => rfl⟩ <;> simp only [same, hc, Bool.and_eq_true, beq_iff_eq]
      · exact ⟨SK.refl a, trivial⟩
      · exact fun h => ⟨SK.symm _ _ h.1, h.2.symm⟩
      · exact fun h g => ⟨SK.trans _ _ _ h.1 g.1, h.2.trans g.2⟩
    have hd := distinct_map_filter (f := code) (fun r => eqK r i) same E
      (fun a b ha hb => by
        have : eqK a b = true := SK.trans _ _ _ ha (SK.symm _ _ hb)
        simp only [same, this, Bool.true_and, hc])
      (fun a b hab hb => SK.trans _ _ _ (Bool.and_eq_true_iff.mp hab).1 hb)
    rw [← length_distinct_congr code val hvv, hd, List.length_map, foldGo_spec R _ _ hU _ hr s h1]
    refine (foldl_count _ _ 0).trans ?_
    rw [Nat.zero_add, ← h2, List.countP_eq_length_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro r _
    cases hri : eqK r i with
    | false => simp
    | true =>
    rw [Bool.true_and, Bool.and_true]
    rw [headGo_spec R _ r _ hU _ hr s h1]
    have : ((R.rows nr s.toNat).find? fun q => eqK q i && eqV q r) = (List.finRange nr).find? fun q => eqK q i && eqV q r := by
      have := congrArg (List.find? fun q => eqV q r) h2
      simpa only [List.find?_filter, Bool.decide_and, Bool.decide_eq_true] using this
    rw [this, find_finRange (fun q => eqK q i && eqV q r) r (by simp [hri, hc])]
    unfold isFirst
    congr 2; funext q
    have : eqK q i = eqK q r := by
      rw [Bool.eq_iff_iff]; exact ⟨fun h => SK.trans _ _ _ h (SK.symm _ _ hri), fun h => SK.trans _ _ _ h hri⟩
    simp only [same, this]
  · rw [foldGo_spec R _ _ hU _ hr s h1, filter_foldl_if, h2, ← length_distinct_congr code val hvv, ← size_hashSet, List.foldl_map]

end Chain

/-! ## Para colunas -/

section
variable {k t : DType} {n : Nat}

/-- Duas linhas iguais, pelos códigos. -/
@[inline] def eqCode (b : Buf UInt64 n) (v : Option (Bitmap n)) (i j : Fin n) : Bool :=
  let x := validOf v i
  x == validOf v j && (!x || b.get i == b.get j)

/-- O código da linha, com um valor fixo para nulo. -/
@[inline] def codeOr (b : Buf UInt64 n) (v : Option (Bitmap n)) (i : Fin n) : UInt64 := if validOf v i then b.get i else KeyView.nullCode

theorem eqCode_eq (hk : k ≠ .utf8) (hk128 : k.prim ≠ .int128) (c : Column k n) (h : n * 8 < USize.size) (i j : Fin n) :
    eqCode (c.codes h) c.valid i j = (c.get i == c.get j) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro e
    simp only [eqCode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at e
    exact c.code_same hk hk128 h i j ⟨e.1, fun hv => e.2.resolve_left (by rw [hv]; simp)⟩
  · intro e
    obtain ⟨h1, h2⟩ := c.same_code hk h i j e
    simp only [eqCode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨h1, ?_⟩
    cases hv : validOf c.valid i with
    | false => exact .inl rfl
    | true => exact .inr (h2 hv)

/-- Distintos de `v` no grupo de cada linha, escritos na 1ª linha do grupo. -/
def uniqCol (c : Column k n) (v : Column t n) (h : n * 8 < USize.size) (T : Nat) : Column .int64 n :=
  let kb := c.codes h
  let vb := v.codes h
  let kv := c.valid
  let vv := v.valid
  ⟨(Chain.uniq (codeOr kb kv) (eqCode kb kv) (eqCode vb vv) (fun i => if validOf vv i then some (vb.get i) else none) h T : Buf UInt64 n), none⟩

theorem get_uniqCol (hk : k ≠ .utf8) (ht : t ≠ .utf8) (hk128 : k.prim ≠ .int128) (ht128 : t.prim ≠ .int128) (c : Column k n) (v : Column t n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) (i : Fin n)
    (hi : ∀ r : Fin n, r.val < i.val → (c.get r == c.get i) = false) :
    (uniqCol c v h T).get i = some (Int64.ofNat (distinct (((List.finRange n).filter fun r => c.get r == c.get i).map v.get)).length) := by
  have ek := eqCode_eq hk hk128 c h
  have SK : Chain.Equiv (codeOr (c.codes h) c.valid) (eqCode (c.codes h) c.valid) := by
    refine ⟨fun a => ?_, fun a b => ?_, fun a b d => ?_, fun a b e => ?_⟩
    · simp [eqCode]
    · simp only [eqCode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
      exact fun h => ⟨h.1.symm, by rw [← h.1]; exact h.2.imp id Eq.symm⟩
    · simp only [eqCode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro h g
      refine ⟨h.1.trans g.1, ?_⟩
      rcases h.2 with h2 | h2
      · exact .inl h2
      · rcases g.2 with g2 | g2
        · exact .inl (h.1.trans g2)
        · exact .inr (h2.trans g2)
    · simp only [eqCode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at e
      unfold codeOr
      rw [← e.1]
      cases hv : validOf c.valid a with
      | false => rfl
      | true => rw [hv] at e; simpa using e.2
  have := Chain.get_uniq (code := fun i => if validOf v.valid i then some ((v.codes h).get i) else none) v.get SK (eqCode_eq ht ht128 v h)
    (fun a b => by
      unfold eqCode
      cases validOf v.valid a <;> cases validOf v.valid b <;> simp) h h32 T i
    ((Chain.isFirst_iff _ _).mpr fun r hr => by rw [ek]; exact hi r hr)
  show some (Buf.get (Chain.uniq _ _ _ _ h T) i).toInt64 = _
  rw [this]
  simp only [ek]; rfl

end
end Tabulean
