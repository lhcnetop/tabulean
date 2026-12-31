import Tabulean.Buf

/-! # Ordenação estável, em listas

`Stable key L L'`: `L'` são os elementos de `L` em ordem de `key`, e os empatados ficam na ordem em que estavam. Isso é dito com uma relação
qualquer: se `L` está em ordem de `R`, então `L'` está em ordem de `key` e, nos empates, de `R`. É o que se compõe no radix, de um dígito
para o seguinte e de uma chave para a seguinte.

* `Stable.buckets`: separar por faixas, ordenar cada uma e colar ordena tudo;
* `Scat`: o laço que leva cada elemento à próxima posição livre do seu dígito produz as faixas coladas (`Scat.done`). -/

namespace Tabulean
variable {α : Type}

structure Stable (key : α → Nat) (L L' : List α) : Prop where
  perm : L'.Perm L
  ord : ∀ R : α → α → Prop, L.Pairwise R → L'.Pairwise fun x y => key x < key y ∨ key x = key y ∧ R x y

namespace Stable

/-- Com as chaves todas iguais, não há o que fazer. -/
theorem const {key : α → Nat} {L : List α} (h : ∀ x ∈ L, ∀ y ∈ L, key x = key y) : Stable key L L where
  perm := .refl _
  ord R hR := by
    refine List.Pairwise.imp_of_mem ?_ hR
    intro x y hx hy hxy
    exact .inr ⟨h x hx y hy, hxy⟩

theorem mono {k k' : α → Nat} {L L' : List α} (S : Stable k L L') (h1 : ∀ x ∈ L, ∀ y ∈ L, k x < k y → k' x < k' y)
    (h2 : ∀ x ∈ L, ∀ y ∈ L, k x = k y → k' x = k' y) : Stable k' L L' where
  perm := S.perm
  ord R hR := by
    refine List.Pairwise.imp_of_mem ?_ (S.ord R hR)
    intro x y hx hy hxy
    have hx := S.perm.mem_iff.mp hx
    have hy := S.perm.mem_iff.mp hy
    rcases hxy with h | ⟨h, r⟩
    · exact .inl (h1 x hx y hy h)
    · exact .inr ⟨h2 x hx y hy h, r⟩

/-- Primeiro por `k1`, depois por `k2`: a ordem é a de `k2`, com `k1` no desempate. -/
theorem comp {k1 k2 key : α → Nat} {L L1 L2 : List α} (S1 : Stable k1 L L1) (S2 : Stable k2 L1 L2)
    (h1 : ∀ x ∈ L, ∀ y ∈ L, k2 x < k2 y → key x < key y) (h2 : ∀ x ∈ L, ∀ y ∈ L, k2 x = k2 y → k1 x < k1 y → key x < key y)
    (h3 : ∀ x ∈ L, ∀ y ∈ L, k2 x = k2 y → k1 x = k1 y → key x = key y) : Stable key L L2 where
  perm := S2.perm.trans S1.perm
  ord R hR := by
    refine List.Pairwise.imp_of_mem ?_ (S2.ord _ (S1.ord R hR))
    intro x y hx hy hxy
    have hx := (S2.perm.trans S1.perm).mem_iff.mp hx
    have hy := (S2.perm.trans S1.perm).mem_iff.mp hy
    rcases hxy with h | ⟨h, h' | ⟨h', r⟩⟩
    · exact .inl (h1 x hx y hy h)
    · exact .inl (h2 x hx y hy h h')
    · exact .inr ⟨h3 x hx y hy h h', r⟩

/-- As faixas `b < D` de `L`, uma depois da outra. -/
def bkt (d : α → Nat) (D : Nat) (L : List α) : List α := (List.range D).flatMap fun b => L.filter (d · == b)

theorem bkt_succ (d : α → Nat) (D : Nat) (L : List α) : bkt d (D + 1) L = bkt d D L ++ L.filter (d · == D) := by
  unfold bkt; rw [List.range_succ, List.flatMap_append]; simp

theorem bkt_perm (d : α → Nat) (D : Nat) (L : List α) : (bkt d D L).Perm (L.filter fun x => d x < D) := by
  induction D with
  | zero => simp [bkt]
  | succ D ih =>
    rw [bkt_succ]
    refine (ih.append_right _).trans ?_
    have := List.filter_append_perm (fun x => decide (d x < D)) (L.filter fun x => d x < D + 1)
    rw [List.filter_filter, List.filter_filter] at this
    refine List.Perm.trans (.of_eq ?_) this
    congr 1 <;> apply List.filter_congr <;> intro x _ <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem bkt_perm_all {d : α → Nat} {D : Nat} {L : List α} (h : ∀ x ∈ L, d x < D) : (bkt d D L).Perm L := by
  have := bkt_perm d D L
  rwa [List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)] at this

theorem perm_flatMap {β : Type} (l : List β) {f g : β → List α} (h : ∀ b ∈ l, (f b).Perm (g b)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h b (List.mem_cons_self ..)).append (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **Separar por faixas, ordenar cada uma e colar.** Quem está numa faixa menor tem chave menor. -/
theorem buckets {key d : α → Nat} {D : Nat} {L : List α} {S : Nat → List α} (hd : ∀ x ∈ L, d x < D)
    (hm : ∀ x ∈ L, ∀ y ∈ L, d x < d y → key x < key y) (hS : ∀ b < D, Stable key (L.filter (d · == b)) (S b)) :
    Stable key L ((List.range D).flatMap S) where
  perm := (perm_flatMap _ fun b hb => (hS b (List.mem_range.mp hb)).perm).trans (bkt_perm_all hd)
  ord R hR := by
    rw [List.pairwise_flatMap]
    constructor
    · intro b hb
      exact (hS b (List.mem_range.mp hb)).ord R (hR.filter _)
    · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := D))
      intro a b ha hb hab x hx y hy
      have hx := List.mem_filter.mp ((hS a (List.mem_range.mp ha)).perm.mem_iff.mp hx)
      have hy := List.mem_filter.mp ((hS b (List.mem_range.mp hb)).perm.mem_iff.mp hy)
      have e1 := beq_iff_eq.mp hx.2
      have e2 := beq_iff_eq.mp hy.2
      exact .inl (hm x hx.1 y hy.1 (by omega))

/-- Uma passada do radix ordena pelo dígito. -/
theorem pass {d : α → Nat} {D : Nat} {L : List α} (hd : ∀ x ∈ L, d x < D) : Stable d L (bkt d D L) :=
  buckets hd (fun _ _ _ _ h => h) fun b _ => const fun x hx y hy => by
    have e1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have e2 := beq_iff_eq.mp (List.mem_filter.mp hy).2
    omega

/-- Se todos têm o mesmo dígito, a passada não muda nada. -/
theorem bkt_const {d : α → Nat} {D c : Nat} {L : List α} (h : ∀ x ∈ L, d x = c) (hc : c < D) : bkt d D L = L := by
  have key : ∀ D, bkt d D L = if c < D then L else [] := by
    intro D
    induction D with
    | zero => simp [bkt]
    | succ D ih =>
      rw [bkt_succ, ih]
      by_cases e : c = D
      · subst e
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), List.filter_eq_self.mpr fun x hx => beq_iff_eq.mpr (h x hx)]; rfl
      · rw [List.filter_eq_nil_iff.mpr fun x hx => by rw [h x hx]; simpa using e, List.append_nil]
        by_cases e2 : c < D
        · rw [ite_eq_left e2, ite_eq_left (by omega)]
        · rw [ite_eq_right e2, ite_eq_right (by omega)]
  rw [key, ite_eq_left hc]

end Stable

/-! ## O laço que espalha -/

/-- Onde começa a faixa `b`. -/
def startOf (d : α → Nat) (L : List α) (b : Nat) : Nat := L.countP fun x => d x < b

theorem startOf_succ (d : α → Nat) (L : List α) (b : Nat) : startOf d L (b + 1) = startOf d L b + L.countP (d · == b) := by
  unfold startOf
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : d x < b
    · have : ¬ d x = b := by omega
      simp [h1, this, show d x < b + 1 by omega]; omega
    · by_cases h2 : d x = b
      · simp [h2]; omega
      · simp [h1, h2, show ¬ d x < b + 1 by omega]

theorem startOf_mono (d : α → Nat) (L : List α) {a b : Nat} (h : a ≤ b) : startOf d L a ≤ startOf d L b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [startOf_succ]; omega

theorem startOf_le (d : α → Nat) (L : List α) (b : Nat) : startOf d L b ≤ L.length := List.countP_le_length

/-- Depois de espalhar os `i` primeiros: `pos b` é a próxima posição livre da faixa `b`, e `out` tem os que já foram. -/
structure Scat (d : α → Nat) (D : Nat) (L : List α) (i : Nat) (pos : Nat → Nat) (out : Nat → α) : Prop where
  pos : ∀ b < D, pos b = startOf d L b + (L.take i).countP (d · == b)
  out : ∀ b < D, ∀ r (h : r < ((L.take i).filter (d · == b)).length), out (startOf d L b + r) = ((L.take i).filter (d · == b))[r]

namespace Scat
variable {d : α → Nat} {D : Nat} {L : List α} {i : Nat} {pos pos' : Nat → Nat} {out out' : Nat → α}

theorem init (h : ∀ b < D, pos b = startOf d L b) : Scat d D L 0 pos out where
  pos b hb := by simp [h b hb]
  out b _ r h := by simp at h

theorem count_lt (hi : i < L.length) : (L.take i).countP (d · == d L[i]) < L.countP (d · == d L[i]) := by
  have : (L.take (i + 1)).countP (d · == d L[i]) ≤ L.countP (d · == d L[i]) := (List.take_sublist _ _).countP_le
  rw [List.take_succ_eq_append_getElem hi, List.countP_append] at this
  simp at this; omega

theorem pos_lt (S : Scat d D L i pos out) (hi : i < L.length) (hd : d L[i] < D) : pos (d L[i]) < L.length := by
  rw [S.pos _ hd]
  have := count_lt (d := d) hi
  have := startOf_succ d L (d L[i])
  have := startOf_le d L (d L[i] + 1)
  omega

theorem step (S : Scat d D L i pos out) (hi : i < L.length) (hd : d L[i] < D)
    (hp : ∀ b < D, pos' b = if b = d L[i] then pos b + 1 else pos b)
    (ho : ∀ q < L.length, out' q = if q = pos (d L[i]) then L[i] else out q) : Scat d D L (i + 1) pos' out' where
  pos b hb := by
    rw [hp b hb, S.pos b hb, List.take_succ_eq_append_getElem hi, List.countP_append]
    by_cases e : b = d L[i]
    · subst e; simp; omega
    · have : (d L[i] == b) = false := by simpa using fun h => e h.symm
      simp [e, this]
  out b hb r h := by
    have hlen : ((L.take i).filter (d · == b)).length = (L.take i).countP (d · == b) := List.countP_eq_length_filter.symm
    have hcnt : (L.take (i + 1)).countP (d · == b) ≤ L.countP (d · == b) := (List.take_sublist _ _).countP_le
    have h' : r < (L.take (i + 1)).countP (d · == b) := by rwa [List.countP_eq_length_filter]
    have s1 := startOf_succ d L b
    have s2 := startOf_le d L (b + 1)
    have hpos := S.pos _ hd
    have hlt := count_lt (d := d) hi
    rw [ho _ (by omega)]
    have ef : (L.take (i + 1)).filter (d · == b) = (L.take i).filter (d · == b) ++ if d L[i] == b then [L[i]] else [] := by
      rw [List.take_succ_eq_append_getElem hi, List.filter_append]
      congr 1; simp only [List.filter_cons, List.filter_nil]
    by_cases e : b = d L[i]
    · have hb' : (d L[i] == b) = true := by simp [e]
      simp only [hb', ite_true] at ef
      have hr : r < ((L.take i).filter (d · == b)).length + 1 := by rw [ef] at h; simpa using h
      simp only [ef]
      by_cases e2 : r = ((L.take i).filter (d · == b)).length
      · have : startOf d L b + r = pos (d L[i]) := by rw [hpos, ← e, e2, hlen]
        rw [ite_eq_left this, List.getElem_append_right (by omega)]; simp [e2]
      · have : ¬ startOf d L b + r = pos (d L[i]) := by rw [hpos, ← e]; omega
        rw [ite_eq_right this, List.getElem_append_left (by omega)]
        exact S.out b hb r (by omega)
    · have hb' : (d L[i] == b) = false := by simpa using fun h => e h.symm
      simp only [hb', Bool.false_eq_true, ite_false, List.append_nil] at ef
      have hr : r < ((L.take i).filter (d · == b)).length := by rw [ef] at h; exact h
      simp only [ef]
      have s3 := startOf_succ d L (d L[i])
      have : ¬ startOf d L b + r = pos (d L[i]) := by
        rcases Nat.lt_or_gt_of_ne e with h | h
        · have := startOf_mono d L (show b + 1 ≤ d L[i] by omega); omega
        · have := startOf_mono d L (show d L[i] + 1 ≤ b by omega); omega
      rw [ite_eq_right this]
      exact S.out b hb r hr

theorem done (S : Scat d D L L.length pos out) (hd : ∀ x ∈ L, d x < D) : (List.range L.length).map out = Stable.bkt d D L := by
  have key : ∀ b ≤ D, (List.range (startOf d L b)).map out = Stable.bkt d b L := by
    intro b
    induction b with
    | zero => intro _; simp [startOf, Stable.bkt]
    | succ b ih =>
      intro hb
      rw [Stable.bkt_succ, ← ih (by omega), startOf_succ, List.range_add, List.map_append, List.map_map]
      congr 1
      have := S.out b (by omega)
      rw [List.take_length] at this
      apply List.ext_getElem
      · simp [List.countP_eq_length_filter]
      · intro r h1 h2
        simp only [List.getElem_map, List.getElem_range, Function.comp]
        exact this r h2
  have e : startOf d L D = L.length := List.countP_eq_length.mpr fun x hx => decide_eq_true (hd x hx)
  rw [← key D (Nat.le_refl _), e]

end Scat
end Tabulean
