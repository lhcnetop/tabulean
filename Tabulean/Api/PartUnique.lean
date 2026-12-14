import Tabulean.Api.PartFold
import Tabulean.Api.AggCore

/-! # Distintos por partição, com uma tabela de presença

Se a coluna de valores é inteira e de faixa pequena, cada valor tem um número (`Parts.ofCol?`), e o par (partição, valor) é uma célula
de uma tabela de bytes. Cada linha marca a sua (`Cells.fold`), e os distintos de uma partição são as células marcadas dela. -/

namespace Tabulean

/-! ## Contar distintos -/

section
variable {β γ δ : Type} [BEq γ] [BEq δ]

theorem foldl_distinct_map (r : β → β → Bool) (f : β → γ) (hf : ∀ x y, (f x == f y) = r x y) (l acc : List β) :
    (l.map f).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) (acc.map f) =
      (l.foldl (fun acc x => if acc.any (r x) then acc else acc ++ [x]) acc).map f := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    have : (acc.map f).contains (f x) = acc.any (r x) := by
      rw [List.contains_eq_any_beq, List.any_map]; congr 1; funext y; exact hf x y
    rw [this]
    split <;> simp

/-- Trocar os valores por outros que se distinguem do mesmo jeito não muda quantos são os distintos. -/
theorem length_distinct_congr (f : β → γ) (g : β → δ) (h : ∀ x y, (f x == f y) = (g x == g y)) (l : List β) :
    (distinct (l.map f)).length = (distinct (l.map g)).length := by
  have a := foldl_distinct_map (fun x y => f x == f y) f (fun _ _ => rfl) l []
  have b := foldl_distinct_map (fun x y => f x == f y) g (fun x y => (h x y).symm) l []
  exact (congrArg List.length a).trans ((List.length_map ..).trans ((List.length_map ..).symm.trans (congrArg List.length b).symm))
end

theorem distinct_nat (ys : List Nat) : (distinct ys).Nodup ∧ ∀ k, k ∈ distinct ys ↔ k ∈ ys := by
  have key : ∀ (ys acc : List Nat), acc.Nodup → (ys.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc).Nodup ∧
      ∀ k, k ∈ ys.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc ↔ k ∈ acc ∨ k ∈ ys := by
    intro ys
    induction ys with
    | nil => intro acc h; exact ⟨h, fun k => by simp⟩
    | cons x ys ih =>
      intro acc h
      rw [List.foldl_cons]
      by_cases hc : x ∈ acc
      · rw [ite_eq_left (by simpa using hc)]
        obtain ⟨a, b⟩ := ih acc h
        refine ⟨a, fun k => (b k).trans ?_⟩
        rw [List.mem_cons]
        constructor
        · rintro (h | h) <;> simp [h]
        · rintro (h | rfl | h) <;> simp [*]
      · rw [ite_eq_right (by simpa using hc)]
        obtain ⟨a, b⟩ := ih (acc ++ [x]) (by
          rw [List.nodup_append]
          exact ⟨h, by simp, fun a ha b hb e => by simp at hb; rw [e, hb] at ha; exact hc ha⟩)
        refine ⟨a, fun k => (b k).trans ?_⟩
        simp [or_assoc]
  obtain ⟨a, b⟩ := key ys [] List.nodup_nil
  exact ⟨a, fun k => (b k).trans (by simp)⟩

/-- Distintos de números menores que `m`: quantos números até `m` aparecem. -/
theorem length_distinct_nat (ys : List Nat) (m : Nat) (h : ∀ y ∈ ys, y < m) :
    (distinct ys).length = (List.finRange m).countP fun k => ys.contains k.val := by
  obtain ⟨a, b⟩ := distinct_nat ys
  have hp : (distinct ys).Perm (((List.finRange m).filter fun k => ys.contains k.val).map (·.val)) := by
    refine (List.perm_ext_iff_of_nodup a ?_).mpr fun k => ?_
    · have := (List.pairwise_lt_finRange m).filter fun k => ys.contains k.val
      exact List.Pairwise.map _ (fun a b h => Nat.ne_of_lt h) this
    · rw [b, List.mem_map]
      constructor
      · intro hk; exact ⟨⟨k, h k hk⟩, by simp [hk], rfl⟩
      · rintro ⟨x, hx, rfl⟩; simpa using (List.mem_filter.mp hx).2
  rw [hp.length_eq, List.length_map, List.countP_eq_length_filter]

namespace Parts
variable {n : Nat}

theorem foldl_or1 {β : Type} (l : List β) (a : UInt8) : l.foldl (fun a _ => a ||| 1) a = if l.isEmpty then a else a ||| 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    split
    · rfl
    · show a ||| 1 ||| 1 = a ||| 1
      rw [UInt8.or_assoc, UInt8.or_self]

theorem foldl_add01 {β : Type} (P : β → Bool) (l : List β) (c : Nat) :
    l.foldl (fun (a : UInt64) x => a + (if P x then (1 : UInt8) else 0).toUInt64) (UInt64.ofNat c) = UInt64.ofNat (c + l.countP P) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.countP_cons]
    cases P x
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [← ih c]; congr 1; exact UInt64.add_zero _
    · simp only [ite_true]
      rw [show UInt64.ofNat c + (1 : UInt8).toUInt64 = UInt64.ofNat (c + 1) from (UInt64.ofNat_add c 1).symm, ih]
      congr 1; omega

/-- **Quantos valores distintos há em cada partição** (nulo conta como um), dada a numeração `q` dos valores. `none` se a tabela seria grande
demais. -/
def nUniq (p : Parts n) {t : DType} (v : Column t n) (q : { q : Parts n // ∀ i j, (q.g i == q.g j) = (v.get i == v.get j) }) (h : n * 8 < USize.size) (T : Nat) :
    Option { r : Buf UInt64 p.ng // ∀ x, r.get x = UInt64.ofNat (distinct ((p.rowsOf x.val).map v.get)).length } :=
  match q with
  | ⟨q, hq⟩ =>
    let m := p.ng * q.ng
    if hm : m ≤ 4 * n ∧ m < USize.size then
      have hc : ∀ i, ((p.gid.get i).toUSize * USize.ofNat q.ng + (q.gid.get i).toUSize).toNat = p.g i * q.ng + q.g i ∧ p.g i * q.ng + q.g i < m := fun i => by
        have h1 := p.lt i
        have h2 := q.lt i
        have h3 : (p.g i + 1) * q.ng ≤ m := Nat.mul_le_mul_right _ h1
        rw [Nat.succ_mul] at h3
        have h4 : p.g i * q.ng + q.g i < m := by unfold g at *; omega
        have e : (USize.ofNat q.ng).toNat = q.ng := toNat_ofNat_lt (by have := q.small; omega)
        refine ⟨?_, h4⟩
        rw [USize.toNat_add, USize.toNat_mul, e, UInt32.toNat_toUSize, UInt32.toNat_toUSize]
        show (p.g i * q.ng % USize.size + q.g i) % USize.size = _
        rw [Nat.mod_eq_of_lt (by omega : p.g i * q.ng < USize.size), Nat.mod_eq_of_lt (by omega)]
      let nvU := USize.ofNat q.ng
      let tab : Buf UInt8 m := Cells.fold (fun i => (p.gid.get i).toUSize * nvU + (q.gid.get i).toUSize) (fun i => by rw [(hc i).1]; exact (hc i).2)
        (· ||| ·) 0 (fun _ => 1) (by show m * 1 < _; omega) (by omega) (min T (n / m))
      have hi : ∀ (x : Fin p.ng) (k : Fin q.ng), x.val * q.ng + k.val < m := fun x k => by
        have h3 : (x.val + 1) * q.ng ≤ m := Nat.mul_le_mul_right _ x.isLt
        rw [Nat.succ_mul] at h3; omega
      some ⟨Buf.ofFn p.ng (fun x => foldR (fun (a : UInt64) (k : Fin q.ng) => a + (tab.get ⟨x.val * q.ng + k.val, hi x k⟩).toUInt64) 0 q.ng 0) p.small, fun x => by
        rw [Buf.get_ofFn, foldR_full]
        have ht : ∀ k : Fin q.ng, tab.get ⟨x.val * q.ng + k.val, hi x k⟩ = if ((p.rowsOf x.val).map q.g).contains k.val then 1 else 0 := fun k => by
          simp only [tab]
          rw [Cells.get_fold _ _ _ _ _ _ _ _ UInt8.or_assoc (fun a => UInt8.zero_or) (fun a => UInt8.or_zero), foldl_or1]
          have e : (((List.finRange n).filter fun i => ((p.gid.get i).toUSize * nvU + (q.gid.get i).toUSize).toNat == x.val * q.ng + k.val).isEmpty) =
              !((p.rowsOf x.val).map q.g).contains k.val := by
            rw [Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.eq_false_iff]
            simp only [nvU, (hc _).1, beq_iff_eq, List.contains_iff_mem, List.mem_map, rowsOf, List.mem_filter, ne_eq, not_exists]
            constructor
            · rintro H i ⟨⟨_, h1⟩, h2⟩
              exact H i (List.mem_finRange i) (by rw [h1, h2])
            · intro H i _ e
              have h2 := q.lt i
              have h2 : q.g i < q.ng := h2
              have h3 := k.isLt
              have e1 := congrArg (· % q.ng) e
              simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at e1
              have e2 : p.g i * q.ng = x.val * q.ng := by omega
              exact H i ⟨⟨List.mem_finRange i, Nat.eq_of_mul_eq_mul_right (by omega) e2⟩, e1⟩
          rw [e]
          cases ((p.rowsOf x.val).map q.g).contains k.val <;> rfl
        simp only [ht]
        rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, foldl_add01, Nat.zero_add, length_distinct_congr v.get q.g (fun i j => (hq i j).symm),
          length_distinct_nat _ q.ng (fun y hy => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact q.lt i)]⟩
    else none

end Parts
end Tabulean
