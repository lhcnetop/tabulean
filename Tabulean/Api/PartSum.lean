import Tabulean.Api.PartFold
import Tabulean.Compute.GroupOp
import Tabulean.Proof.SumFloat
import Tabulean.Compute.FloatZeros

/-! # Soma em blocos por partição

A soma de `float64` de um grupo é definida por blocos de `blockSize` linhas (`Op.blocks`): cada bloco soma a partir do zero, e os blocos se
juntam em ordem. Com as linhas já numeradas (`Parts`), há dois jeitos de calcular a mesma soma:

* `sumB`: uma tabela por bloco de linhas, se elas forem pequenas;
* `sumP`: cada tarefa cuida de uma parte das partições e lê o número de todas as linhas.

As duas dão a primeira palavra de `Op.sumF.blocks` (`get_sumF`), para qualquer número de tarefas. -/

namespace Tabulean
open Raw GAgg
namespace Parts
variable {n : Nat}

@[inline] def addF (s x : UInt64) : UInt64 := (Float.ofBits s + Float.ofBits x).toBits

theorem addF_zero : addF 0 0 = 0 := by decide +kernel

/-- O que a linha `i` põe na soma, com a posição dela. -/
def ent (vv : Fin n → Bool) (vx : Fin n → UInt64) (i : Fin n) : Option UInt64 × Nat := (if vv i then some (vx i) else none, i.val)

/-- As linhas da partição `x` em `[lo, m)`. -/
def seg (p : Parts n) (lo m x : Nat) : List (Fin n) := (((List.finRange n).take m).drop lo).filter (p.g · == x)

theorem seg_succ (p : Parts n) (lo x : Nat) (i : Fin n) (h : lo ≤ i.val) :
    p.seg lo (i.val + 1) x = p.seg lo i.val x ++ if p.g i = x then [i] else [] := by
  unfold seg
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length), List.drop_append_of_le_length (by simp; omega),
    List.filter_append]
  by_cases e : p.g i = x <;> simp [e]

theorem seg_self (p : Parts n) (lo x : Nat) : p.seg lo lo x = [] := by
  unfold seg; rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl

theorem seg_split (p : Parts n) (lo hi x : Nat) (h : lo ≤ hi) : p.seg 0 hi x = p.seg 0 lo x ++ p.seg lo hi x := by
  unfold seg
  simp only [List.drop_zero]
  rw [← List.filter_append]
  congr 1
  have := List.take_append_drop lo ((List.finRange n).take hi)
  rwa [List.take_take, Nat.min_eq_left h, eq_comm] at this

theorem seg_all (p : Parts n) (m x : Nat) (h : n ≤ m) : p.seg 0 m x = p.rowsOf x := by
  unfold seg rowsOf; rw [List.take_of_length_le (by simpa using h)]; rfl

theorem mem_seg (p : Parts n) (lo m x : Nat) (i : Fin n) (h : i ∈ p.seg lo m x) : lo ≤ i.val ∧ i.val < m := by
  unfold seg at h
  have h := (List.mem_filter.mp h).1
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange] at e
  simp only [List.length_drop, List.length_take, List.length_finRange] at hk
  rw [← e]; simp only [Fin.val_cast]; omega

/-! ## Uma tabela por bloco -/

theorem off2 (p : Parts n) (i : Fin n) (hs : p.ng * 2 < USize.size) :
    ((p.gid.get i).toUSize * 2).toNat = p.g i * 2 ∧ ((p.gid.get i).toUSize * 2 + 1).toNat = p.g i * 2 + 1 := by
  have hg : (p.gid.get i).toNat < p.ng := p.lt i
  have ho : ((p.gid.get i).toUSize * 2).toNat = p.g i * 2 := by
    rw [usize_toNat_mul_lt _ _ (by simp only [UInt32.toNat_toUSize, show (2 : USize).toNat = 2 by simp]; omega), UInt32.toNat_toUSize]; simp [Parts.g]
  refine ⟨ho, ?_⟩
  rw [usize_toNat_add_lt _ _ (by rw [ho, show (1 : USize).toNat = 1 by simp]; unfold Parts.g; omega), ho]; simp

/-- As linhas `[k, hi)`, em pares `[soma, tocada]` por partição. As duas ficam em `Float`, e nenhuma linha passa por bits. -/
@[specialize] def sumBGo (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (hi : USize) (hhi : hi.toNat ≤ n) (k : USize) (st : FloatArray)
    (hs : st.size = p.ng * 2) (hs' : p.ng * 2 < USize.size) : FloatArray :=
  if h : k < hi then
    let i : Fin n := ⟨k.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    let o := (p.gid.get i).toUSize * 2
    have ho := p.off2 i hs'
    if vv i then
      let s := st.uget o (by have := p.lt i; rw [hs, ho.1]; unfold Parts.g; omega)
      sumBGo p vv vx hi hhi (k + 1) ((st.uset o (s + FloatDecode.decode (vx i)) (by have := p.lt i; rw [hs, ho.1]; unfold Parts.g; omega)).uset (o + 1) 1
        (by have := p.lt i; rw [GAgg.size_uset, hs, ho.2]; unfold Parts.g; omega)) (by rw [GAgg.size_uset, GAgg.size_uset, hs]) hs'
    else sumBGo p vv vx hi hhi (k + 1) (st.uset (o + 1) 1 (by have := p.lt i; rw [hs, ho.2]; unfold Parts.g; omega)) (by rw [GAgg.size_uset, hs]) hs'
  else st
termination_by hi.toNat - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

theorem size_sumBGo (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (hi : USize) (hhi) (k : USize) (st : FloatArray) (hs hs') :
    (sumBGo p vv vx hi hhi k st hs hs').size = p.ng * 2 := by
  induction k, st, hs using sumBGo.induct (p := p) (vv := vv) (vx := vx) (hi := hi) (hhi := hhi) (hs' := hs') with
  | case1 k st hs h i o ho hv s ih => rw [sumBGo, dite_eq_left h, ite_eq_left (show vv ⟨k.toNat, _⟩ = true from hv)]; exact ih
  | case2 k st hs h i o ho hv ih => rw [sumBGo, dite_eq_left h, ite_eq_right (show ¬ vv ⟨k.toNat, _⟩ = true from hv)]; exact ih
  | case3 k st hs h => rw [sumBGo, dite_eq_right h]; exact hs

/-- O que a tabela de um bloco diz da partição `x`, com as linhas `l`. -/
def RepB (st : FloatArray) (x : Nat) (l : List (Option UInt64 × Nat)) : Prop :=
  (fat st (x * 2)).toBits = (Op.sumF.run l).1 ∧ fat st (x * 2 + 1) = if l = [] then 0 else 1

theorem run_snoc (op : Op) (l : List (Option UInt64 × Nat)) (e) : op.run (l ++ [e]) = op.addO (op.run l) e := by
  unfold Op.run; rw [List.foldl_append]; rfl

theorem rw64 (a : ByteArray) (i j : Nat) (v : UInt64) (hs : a.size < USize.size) (hi : i * 8 + 8 ≤ a.size) :
    W64.read (W64.write a i v) j = if i = j then v else W64.read a j := by
  split
  · rename_i h; subst h; exact W64.read_write_self a _ v (by omega) hs
  · rename_i h; exact W64.read_write_ne a _ _ v h

theorem sumBGo_spec (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (hi : USize) (hhi) (lo : Nat) (k : USize) (st : FloatArray)
    (hs hs') (hk : lo ≤ k.toNat) (hkh : k.toNat ≤ hi.toNat) (H : ∀ x < p.ng, RepB st x ((p.seg lo k.toNat x).map (ent vv vx))) :
    ∀ x < p.ng, RepB (sumBGo p vv vx hi hhi k st hs hs') x ((p.seg lo hi.toNat x).map (ent vv vx)) := by
  induction k, st, hs using sumBGo.induct (p := p) (vv := vv) (vx := vx) (hi := hi) (hhi := hhi) (hs' := hs') with
  | case1 k st hs h i o ho hv s ih =>
    rw [sumBGo, dite_eq_left h, ite_eq_left (show vv ⟨k.toNat, _⟩ = true from hv)]
    have e1 := usize_toNat_succ k hi h
    have hkl := USize.lt_iff_toNat_lt.mp h
    refine ih (by omega) (by omega) fun x hx => ?_
    have e2 := p.seg_succ lo x i hk
    rw [e1, show k.toNat = i.val from rfl, e2]
    have H := H x hx
    unfold RepB at H ⊢
    have o1 : o.toNat = p.g i * 2 := ho.1
    have o2 : (o + 1).toNat = p.g i * 2 + 1 := ho.2
    have es : s = fat st (p.g i * 2) := (uget_fat ..).trans (congrArg _ o1)
    simp only [fat_uset, FloatDecode.decode_eq, o1, o2, es]
    by_cases e : p.g i = x
    · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), List.map_append, List.map_singleton, run_snoc]
      refine ⟨?_, by simp⟩
      simp only [ent, Op.addO, hv, ite_true, Op.add, Op.addS, e]
      rw [← H.1, Float.ofBits_toBits]
    · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), List.append_nil]
      exact H
  | case2 k st hs h i o ho hv ih =>
    rw [sumBGo, dite_eq_left h, ite_eq_right (show ¬ vv ⟨k.toNat, _⟩ = true from hv)]
    have e1 := usize_toNat_succ k hi h
    have hkl := USize.lt_iff_toNat_lt.mp h
    refine ih (by omega) (by omega) fun x hx => ?_
    have e2 := p.seg_succ lo x i hk
    rw [e1, show k.toNat = i.val from rfl, e2]
    have H := H x hx
    unfold RepB at H ⊢
    have o2 : (o + 1).toNat = p.g i * 2 + 1 := ho.2
    simp only [fat_uset, o2]
    by_cases e : p.g i = x
    · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_left (by omega), List.map_append, List.map_singleton, run_snoc]
      refine ⟨?_, by simp⟩
      rw [H.1]; simp only [ent, Op.addO, hv, ite_false, Bool.false_eq_true]; rfl
    · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega), List.append_nil]
      exact H
  | case3 k st hs h =>
    rw [sumBGo, dite_eq_right h]
    have : k.toNat = hi.toNat := by have : ¬ k.toNat < hi.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h'); omega
    rw [← this]; exact H

/-- Junta à soma `a` a da partição `g` num bloco, se ele tiver alguma linha dela. -/
@[inline] def juntaB (p : Parts n) (a : UInt64) (t : FloatArray) (g : Fin p.ng) : UInt64 :=
  let o := USize.ofNat (g.val * 2)
  if fatU t (o + 1) == 0 then a else (Float.ofBits a + fatU t o).toBits

/-- A soma, com uma tabela por bloco. -/
@[specialize] def sumB (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (hs : p.ng * 2 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  parCombine (nBlocks n) (fun b =>
    let hi := USize.ofNat (min ((b.val + 1) * blockSize) n)
    if hhi : hi.toNat ≤ n then sumBGo p vv vx hi hhi (USize.ofNat (b.val * blockSize)) (fzeros (p.ng * 2)) (size_fzeros _) hs else .empty)
    (fun (a : Buf UInt64 p.ng) t => Buf.ofFn p.ng (fun g => juntaB p (a.get g) t g) p.small) (Buf.ofFn p.ng (fun _ => 0) p.small) T

theorem read_zeros64 (k i : Nat) (hs : k * 8 < USize.size) : W64.read (zeros64 k) i = 0 := by
  by_cases h : i * 8 + 8 ≤ k * 8
  · have := rd64_zeros k (USize.ofNat i) hs
    rwa [rd64_eq _ _ (by simpa using hs), toNat_ofNat_lt (by omega)] at this
  · unfold W64.read; rw [dite_eq_right (by simp; omega)]

theorem get_sumB (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (hs : p.ng * 2 < USize.size) (hn : n < USize.size) (T : Nat) (x : Fin p.ng) :
    (p.sumB vv vx hs T).get x = (Op.sumF.blocks ((p.rowsOf x.val).map (ent vv vx))).1 := by
  unfold sumB
  rw [parCombine_eq]
  have key : ∀ b, b ≤ nBlocks n → (foldR (n := nBlocks n) (fun (acc : Buf UInt64 p.ng) b => Buf.ofFn p.ng (fun g => juntaB p (acc.get g)
      (let hi := USize.ofNat (min ((b.val + 1) * blockSize) n)
        if hhi : hi.toNat ≤ n then sumBGo p vv vx hi hhi (USize.ofNat (b.val * blockSize)) (fzeros (p.ng * 2)) (size_fzeros _) hs else .empty) g) p.small) 0 b (Buf.ofFn p.ng (fun _ => 0) p.small)).get x =
      (Op.sumF.blocks ((p.seg 0 (b * blockSize) x.val).map (ent vv vx))).1 := by
    intro b hb
    induction b with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), Buf.get_ofFn, Nat.zero_mul, seg_self]; rfl
    | succ b ih =>
      have hb1 : b * blockSize < n := by unfold nBlocks blockSize at *; omega
      rw [foldR_split _ 0 b (b + 1) _ (by omega) (by omega), foldR_step _ b (b + 1) _ (by omega) (by omega), foldR_stop_of_ge _ (b + 1) (b + 1) _ (by omega),
        Buf.get_ofFn, ih (by omega)]
      have hh : (USize.ofNat (min ((b + 1) * blockSize) n)).toNat = min ((b + 1) * blockSize) n := toNat_ofNat_lt (by omega)
      have hl : (USize.ofNat (b * blockSize)).toNat = b * blockSize := toNat_ofNat_lt (by omega)
      have hhi : (USize.ofNat (min ((b + 1) * blockSize) n)).toNat ≤ n := by omega
      simp only [dite_eq_left hhi]
      have hle : b * blockSize ≤ min ((b + 1) * blockSize) n := by rw [Nat.succ_mul]; omega
      have R := p.sumBGo_spec vv vx _ hhi (b * blockSize) (USize.ofNat (b * blockSize)) (fzeros (p.ng * 2)) (size_fzeros _) hs (by omega) (by omega)
        (fun x hx => by rw [hl, seg_self]; exact ⟨by rw [fat_fzeros]; exact GAggRep.zeroBits, fat_fzeros _ _⟩) x.val x.isLt
      have hz := p.size_sumBGo vv vx _ hhi (USize.ofNat (b * blockSize)) (fzeros (p.ng * 2)) (size_fzeros _) hs
      have hx := x.isLt
      have ho : (USize.ofNat (x.val * 2)).toNat = x.val * 2 := toNat_ofNat_lt (by omega)
      have ho1 : (USize.ofNat (x.val * 2) + 1).toNat = x.val * 2 + 1 := by
        rw [usize_toNat_add_lt _ _ (by rw [ho, show (1 : USize).toNat = 1 by simp]; omega), ho]; simp
      unfold juntaB
      simp only
      rw [fatU_eq _ _ (by omega), fatU_eq _ _ (by omega), ho, ho1, R.2, ← Float.ofBits_toBits (fat _ (x.val * 2)), R.1, hh]
      have es : p.seg 0 ((b + 1) * blockSize) x.val = p.seg 0 (min ((b + 1) * blockSize) n) x.val := by
        rcases Nat.le_total ((b + 1) * blockSize) n with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, seg_all _ _ _ h, seg_all _ _ _ (Nat.le_refl _)]
      rw [es, p.seg_split _ _ _ hle, List.map_append]
      by_cases e : p.seg (b * blockSize) (min ((b + 1) * blockSize) n) x.val = []
      · rw [e]; simp [zeroEq]
      · rw [Op.blocks_append _ _ _ b _ _ (by simpa using e)]
        · simp only [List.map_eq_nil_iff, e, ite_false, oneNe, Bool.false_eq_true]; rfl
        · intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          have := p.mem_seg _ _ _ i hi
          show i.val / blockSize ≠ b
          unfold blockSize at *; omega
        · intro a ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          have := p.mem_seg _ _ _ i hi
          show i.val / blockSize = b
          unfold blockSize at *; omega
  rw [← p.seg_all (nBlocks n * blockSize) x.val (by unfold nBlocks blockSize; omega)]
  exact key _ (Nat.le_refl _)

/-! ## Uma parte das partições por tarefa -/

/-- As linhas das partições `g` com `g % 2^sh = t`. Cada uma guarda quatro palavras na posição `g / 2^sh`: a soma dos blocos fechados, a do
bloco aberto, o número dele (mais um) e uma sem uso, para a posição sair de um deslocamento. -/
@[specialize] def sumPGo (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (mask t sh : UInt32) (nU : USize) (hn : nU.toNat = n)
    (k : USize) (st : ByteArray) : ByteArray :=
  if h : k < nU then
    let i : Fin n := ⟨k.toNat, hn ▸ USize.lt_iff_toNat_lt.mp h⟩
    let g := p.gid.get i
    if g &&& mask == t then
      let o := (g >>> sh).toUSize * 4
      let b := (k >>> 16).toUInt64 + 1
      if rd64 st (o + 2) == b then
        if vv i then
          let s := rd64 st (o + 1)
          sumPGo p vv vx mask t sh nU hn (k + 1) (wr64 st (o + 1) (addF s (vx i)))
        else sumPGo p vv vx mask t sh nU hn (k + 1) st
      else
        let a := rd64 st o
        let s := rd64 st (o + 1)
        let y := if vv i then addF 0 (vx i) else 0
        sumPGo p vv vx mask t sh nU hn (k + 1) (wr64 (wr64 (wr64 st o (addF a s)) (o + 1) y) (o + 2) b)
    else sumPGo p vv vx mask t sh nU hn (k + 1) st
  else st
termination_by n - k.toNat
decreasing_by all_goals (rw [usize_toNat_succ k nU h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- As três palavras `a`, `s`, `b` representam um estado de `Op.step`. -/
def RepP (a s b : UInt64) (S : Op.St × Option (Nat × Op.St)) : Prop :=
  match S.2 with
  | none => a = 0 ∧ s = 0 ∧ b = 0 ∧ S.1 = (0, 0)
  | some (b', q) => a = S.1.1 ∧ s = q.1 ∧ b = UInt64.ofNat (b' + 1) ∧ b' < 2 ^ 62

theorem RepP.fin {a s b : UInt64} {S} (R : RepP a s b S) : addF a s = (Op.sumF.fin S).1 := by
  obtain ⟨S1, S2⟩ := S
  cases S2 with
  | none => obtain ⟨rfl, rfl, _, e⟩ := R; simp only at e; subst e; exact addF_zero
  | some q => obtain ⟨rfl, rfl, _, _⟩ := R; rfl

theorem addO_fst (q : Op.St) (v : Bool) (x : UInt64) (i : Nat) :
    (Op.sumF.addO q (if v then some x else none, i)).1 = if v then addF q.1 x else q.1 := by cases v <;> rfl

/-- Uma linha do bloco aberto. -/
theorem RepP.same {a s b : UInt64} {S} (R : RepP a s b S) (v : Bool) (x : UInt64) (i : Nat) (hi : i < 2 ^ 64) (e : b = UInt64.ofNat (i / blockSize + 1)) :
    RepP a (if v then addF s x else s) b (Op.sumF.step S (if v then some x else none, i)) := by
  have hb : i / blockSize < 2 ^ 62 := by unfold blockSize; omega
  obtain ⟨S1, S2⟩ := S
  cases S2 with
  | none =>
    obtain ⟨_, _, e0, _⟩ := R
    have := congrArg UInt64.toNat (e0.symm.trans e)
    rw [UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at this
    simp at this
  | some q =>
    obtain ⟨b', q⟩ := q
    obtain ⟨ea, es, eb, hb'⟩ := R
    have := congrArg UInt64.toNat (eb.symm.trans e)
    rw [UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega), UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at this
    have hbb : b' = i / blockSize := by omega
    simp only [Op.step, hbb, beq_self_eq_true, ite_true]
    exact ⟨ea, by rw [addO_fst, es], e, hb⟩

/-- Uma linha de outro bloco. -/
theorem RepP.next {a s b : UInt64} {S} (R : RepP a s b S) (v : Bool) (x : UInt64) (i : Nat) (hi : i < 2 ^ 64) (e : b ≠ UInt64.ofNat (i / blockSize + 1)) :
    RepP (addF a s) (if v then addF 0 x else 0) (UInt64.ofNat (i / blockSize + 1)) (Op.sumF.step S (if v then some x else none, i)) := by
  have hb : i / blockSize < 2 ^ 62 := by unfold blockSize; omega
  obtain ⟨S1, S2⟩ := S
  cases S2 with
  | none =>
    obtain ⟨rfl, rfl, _, e1⟩ := R
    simp only at e1; subst e1
    exact ⟨addF_zero, by rw [addO_fst], rfl, hb⟩
  | some q =>
    obtain ⟨b', q⟩ := q
    obtain ⟨rfl, rfl, eb, hb'⟩ := R
    have hbb : (b' == i / blockSize) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact e eb
    simp only [Op.step, hbb, Bool.false_eq_true, ite_false]
    exact ⟨rfl, by rw [addO_fst], rfl, hb⟩

/-- O estado da partição `x` depois de `m` linhas. -/
def stP (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (m x : Nat) : Op.St × Option (Nat × Op.St) :=
  ((p.seg 0 m x).map (ent vv vx)).foldl Op.sumF.step ((0, 0), none)

theorem stP_succ (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (i : Fin n) (x : Nat) :
    p.stP vv vx (i.val + 1) x = if p.g i = x then Op.sumF.step (p.stP vv vx i.val x) (ent vv vx i) else p.stP vv vx i.val x := by
  unfold stP
  rw [p.seg_succ 0 x i (Nat.zero_le _)]
  by_cases e : p.g i = x <;> simp [e, List.foldl_append]

def RepT (st : ByteArray) (q : Nat) (S : Op.St × Option (Nat × Op.St)) : Prop :=
  RepP (W64.read st (q * 4)) (W64.read st (q * 4 + 1)) (W64.read st (q * 4 + 2)) S

theorem sumPGo_spec (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (mask t sh : UInt32) (P : Nat) (hP : 0 < P) (ht : t.toNat < P)
    (hmask : ∀ g : UInt32, (g &&& mask).toNat = g.toNat % P) (hsh : ∀ g : UInt32, (g >>> sh).toNat = g.toNat / P) (m : Nat)
    (hm : ∀ i, (p.gid.get i >>> sh).toNat < m) (hm' : m * 32 < USize.size) (nU : USize) (hn : nU.toNat = n) (k : USize) (st : ByteArray)
    (hs : st.size = m * 4 * 8) (hk : k.toNat ≤ n) (H : ∀ q < m, RepT st q (p.stP vv vx k.toNat (q * P + t.toNat))) :
    (p.sumPGo vv vx mask t sh nU hn k st).size = m * 4 * 8 ∧
      ∀ q < m, RepT (p.sumPGo vv vx mask t sh nU hn k st) q (p.stP vv vx n (q * P + t.toNat)) := by
  have off : ∀ i : Fin n, ((p.gid.get i >>> sh).toUSize * 4).toNat = p.g i / P * 4 ∧ p.g i / P < m := fun i => by
    have h1 := hm i
    rw [hsh] at h1
    refine ⟨?_, h1⟩
    rw [usize_toNat_mul_lt _ _ (by simp only [UInt32.toNat_toUSize, hsh, show (4 : USize).toNat = 4 by simp]; omega), UInt32.toNat_toUSize, hsh]
    simp [Parts.g]
  have offs : ∀ (o : USize) (q f : Nat), o.toNat = q * 4 → q < m → f < 4 → (o + USize.ofNat f).toNat = q * 4 + f := fun o q f ho hq hf => by
    have : (USize.ofNat f).toNat = f := toNat_ofNat_lt (by omega)
    rw [usize_toNat_add_lt _ _ (by omega), this, ho]
  have other : ∀ (i : Fin n) (q : Nat), p.g i % P = t.toNat → p.g i / P ≠ q → p.g i ≠ q * P + t.toNat := fun i q _ h2 e => by
    apply h2; rw [e, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt ht, Nat.add_zero]
  have same : ∀ (i : Fin n) (q : Nat), p.g i % P = t.toNat → p.g i / P = q → p.g i = q * P + t.toNat := fun i q h1 h2 => by
    rw [← h1, ← h2, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have blk : ∀ k : USize, (k >>> 16).toUInt64 + 1 = UInt64.ofNat (k.toNat / blockSize + 1) := fun k => by
    have e16 : (k >>> 16).toNat = k.toNat / 65536 := by
      rw [USize.toNat_shiftRight, show (16 : USize).toNat = 16 by simp]
      have : 16 % System.Platform.numBits = 16 := by rcases System.Platform.numBits_eq with h | h <;> rw [h]
      rw [this, Nat.shiftRight_eq_div_pow]
    apply UInt64.toNat_inj.mp
    have hk : k.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le k.toNat_lt_size (by rcases USize.size_eq with h | h <;> rw [h] <;> decide)
    rw [UInt64.toNat_add, USize.toNat_toUInt64, e16, UInt64.toNat_ofNat_of_lt' (by unfold blockSize; show _ < 2 ^ 64; omega)]
    unfold blockSize
    exact Nat.mod_eq_of_lt (by show k.toNat / 65536 + 1 < _; omega)
  have hkl : ∀ k : USize, k.toNat < 2 ^ 64 := fun k => Nat.lt_of_lt_of_le k.toNat_lt_size (by rcases USize.size_eq with h | h <;> rw [h] <;> decide)
  induction k, st using sumPGo.induct (p := p) (vv := vv) (vx := vx) (mask := mask) (t := t) (sh := sh) (hn := hn) with
  | case1 k st h i g hg o b hb hv s ih =>
    rw [sumPGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    obtain ⟨ho, hq⟩ := off i
    have h1 : (o + 1).toNat = p.g i / P * 4 + 1 := offs o _ 1 ho hq (by omega)
    have h2 : (o + 2).toNat = p.g i / P * 4 + 2 := offs o _ 2 ho hq (by omega)
    have hg : p.g i % P = t.toNat := by rw [Parts.g, ← hmask, beq_iff_eq.mp hg]
    simp only [show (p.gid.get ⟨k.toNat, _⟩ &&& mask == t) = true from ‹_›, show (rd64 st ((p.gid.get ⟨k.toNat, _⟩ >>> sh).toUSize * 4 + 2) == (k >>> 16).toUInt64 + 1) = true from hb,
      show vv ⟨k.toNat, _⟩ = true from hv, ite_true]
    refine ih (by simp [hs]) (by omega) fun q hq' => ?_
    rw [e1, show k.toNat = i.val from rfl, p.stP_succ]
    have H := H q hq'
    unfold RepT at H ⊢
    rw [wr64_eq _ _ _ (by omega), h1, rw64 _ _ _ _ (by omega) (by omega), rw64 _ _ _ _ (by omega) (by omega), rw64 _ _ _ _ (by omega) (by omega)]
    by_cases e : p.g i / P = q
    · rw [ite_eq_left (same i q hg e), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      have hb := beq_iff_eq.mp hb
      rw [rd64_eq _ _ (by omega), h2, e] at hb
      have hb := hb.trans (blk k)
      have := H.same (vv i) (vx i) i.val (hkl k) hb
      rw [hv] at this
      show RepP _ (addF (rd64 st (o + 1)) (vx i)) _ _
      rw [rd64_eq _ _ (by omega), h1, e]
      simpa only [ent, hv, ite_true] using this
    · rw [ite_eq_right (other i q hg e), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact H
  | case2 k st h i g hg o b hb hv ih =>
    rw [sumPGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    obtain ⟨ho, hq⟩ := off i
    have h2 : (o + 2).toNat = p.g i / P * 4 + 2 := offs o _ 2 ho hq (by omega)
    have hg : p.g i % P = t.toNat := by rw [Parts.g, ← hmask, beq_iff_eq.mp hg]
    have hv : vv i = false := by simpa using hv
    simp only [show (p.gid.get ⟨k.toNat, _⟩ &&& mask == t) = true from ‹_›, show (rd64 st ((p.gid.get ⟨k.toNat, _⟩ >>> sh).toUSize * 4 + 2) == (k >>> 16).toUInt64 + 1) = true from hb,
      show vv ⟨k.toNat, _⟩ = false from hv, ite_true, Bool.false_eq_true, ite_false]
    refine ih hs (by omega) fun q hq' => ?_
    rw [e1, show k.toNat = i.val from rfl, p.stP_succ]
    have H := H q hq'
    by_cases e : p.g i / P = q
    · rw [ite_eq_left (same i q hg e)]
      have hb := beq_iff_eq.mp hb
      rw [rd64_eq _ _ (by omega), h2, e] at hb
      have hb := hb.trans (blk k)
      have := H.same (vv i) (vx i) i.val (hkl k) hb
      rw [hv] at this
      unfold RepT
      simpa only [ent, hv, Bool.false_eq_true, ite_false] using this
    · rw [ite_eq_right (other i q hg e)]; exact H
  | case3 k st h i g hg o b hb a s y ih =>
    rw [sumPGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    obtain ⟨ho, hq⟩ := off i
    have h1 : (o + 1).toNat = p.g i / P * 4 + 1 := offs o _ 1 ho hq (by omega)
    have h2 : (o + 2).toNat = p.g i / P * 4 + 2 := offs o _ 2 ho hq (by omega)
    have hg : p.g i % P = t.toNat := by rw [Parts.g, ← hmask, beq_iff_eq.mp hg]
    have hb' : (rd64 st (o + 2) == b) = false := by simpa using hb
    simp only [show (p.gid.get ⟨k.toNat, _⟩ &&& mask == t) = true from ‹_›, show (rd64 st ((p.gid.get ⟨k.toNat, _⟩ >>> sh).toUSize * 4 + 2) == (k >>> 16).toUInt64 + 1) = false from hb',
      ite_true, Bool.false_eq_true, ite_false]
    refine ih (by simp [hs]) (by omega) fun q hq' => ?_
    rw [e1, show k.toNat = i.val from rfl, p.stP_succ]
    have H := H q hq'
    unfold RepT at H ⊢
    rw [wr64_eq _ _ _ (by simp; omega), wr64_eq _ _ _ (by simp; omega), wr64_eq _ _ _ (by omega), h1, h2, ho]
    have z1 := W64.size_write st (p.g i / P * 4) (addF a s)
    have z2 := W64.size_write (W64.write st (p.g i / P * 4) (addF a s)) (p.g i / P * 4 + 1) y
    simp only [rw64 _ _ _ _ (show (W64.write (W64.write st (p.g i / P * 4) (addF a s)) (p.g i / P * 4 + 1) y).size < USize.size by omega)
      (show (p.g i / P * 4 + 2) * 8 + 8 ≤ _ by omega), rw64 _ _ _ _ (show (W64.write st (p.g i / P * 4) (addF a s)).size < USize.size by omega)
      (show (p.g i / P * 4 + 1) * 8 + 8 ≤ _ by omega), rw64 st _ _ _ (by omega) (show (p.g i / P * 4) * 8 + 8 ≤ _ by omega)]
    by_cases e : p.g i / P = q
    · rw [ite_eq_left (same i q hg e)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hb := beq_eq_false_iff_ne.mp hb'
      rw [rd64_eq _ _ (by omega), h2, e, show b = _ from blk k] at hb
      have := H.next (vv i) (vx i) i.val (hkl k) hb
      show RepP (addF (rd64 st o) (rd64 st (o + 1))) _ ((k >>> 16).toUInt64 + 1) _
      rw [rd64_eq _ _ (by omega), rd64_eq _ _ (by omega), ho, h1, e, blk]
      exact this
    · rw [ite_eq_right (other i q hg e), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact H
  | case4 k st h i g hg ih =>
    rw [sumPGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have hlt := USize.lt_iff_toNat_lt.mp h
    rw [ite_eq_right (show ¬ (p.gid.get ⟨k.toNat, _⟩ &&& mask == t) = true from hg)]
    refine ih hs (by omega) fun q hq' => ?_
    rw [e1, show k.toNat = i.val from rfl, p.stP_succ, ite_eq_right]
    · exact H q hq'
    · intro e
      apply hg
      rw [beq_iff_eq, ← UInt32.toNat_inj, hmask]
      show p.g i % P = _
      rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  | case5 k st h =>
    rw [sumPGo, dite_eq_right h]
    have : k.toNat = n := by have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h'); omega
    rw [this] at H; exact ⟨hs, H⟩

/-- A soma, com `2^b` tarefas. -/
@[specialize] def sumP (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (b T : Nat) : Buf UInt64 p.ng :=
  let P := 2 ^ b
  let ts : Array ByteArray := (Array.ofFn (n := P) fun t => Task.spawn fun _ =>
    sumPGo p vv vx (UInt32.ofNat (P - 1)) (UInt32.ofNat t.val) (UInt32.ofNat b) (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0
      (zeros64 ((p.ng / P + 1) * 4))).map (·.get)
  Buf.ofFnT p.ng (fun g =>
    let t := ts.getD (g.val % P) .empty
    let o := USize.ofNat (g.val / P * 4)
    addF (rd64 t o) (rd64 t (o + 1))) p.small T

theorem get_sumP (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (b T : Nat) (hb : b ≤ 10) (hs : (p.ng + 1) * 32 < USize.size)
    (x : Fin p.ng) : (p.sumP vv vx h b T).get x = (Op.sumF.blocks ((p.rowsOf x.val).map (ent vv vx))).1 := by
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have hP' : 2 ^ b ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hb
  have ht : x.val % 2 ^ b < 2 ^ b := Nat.mod_lt _ hP
  have et : (UInt32.ofNat (x.val % 2 ^ b)).toNat = x.val % 2 ^ b := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
  have hd : p.ng / 2 ^ b ≤ p.ng := Nat.div_le_self ..
  have hd' : x.val / 2 ^ b ≤ p.ng / 2 ^ b := Nat.div_le_div_right (Nat.le_of_lt x.isLt)
  unfold sumP
  simp only
  rw [Buf.get_ofFnT, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using ht)]
  simp only [Array.getElem_map, Array.getElem_ofFn, Option.getD_some, show ∀ f : Unit → ByteArray, (Task.spawn f).get = f () from fun _ => rfl]
  obtain ⟨z, R⟩ := p.sumPGo_spec vv vx (UInt32.ofNat (2 ^ b - 1)) (UInt32.ofNat (x.val % 2 ^ b)) (UInt32.ofNat b) (2 ^ b) hP (by rw [et]; exact ht)
    (fun g => by rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega), Nat.and_two_pow_sub_one_eq_mod])
    (fun g => toNat_shift g b (by omega)) (p.ng / 2 ^ b + 1) (shift_lt p b hb) (by omega) (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0
    (zeros64 ((p.ng / 2 ^ b + 1) * 4)) (by simp) (by simp)
    (fun q hq => by
      unfold RepT
      rw [read_zeros64 _ _ (by omega), read_zeros64 _ _ (by omega), read_zeros64 _ _ (by omega), show ((0 : USize).toNat) = 0 by simp]
      unfold stP; rw [seg_self]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have R := R (x.val / 2 ^ b) (by omega)
  have ho : (USize.ofNat (x.val / 2 ^ b * 4)).toNat = x.val / 2 ^ b * 4 := toNat_ofNat_lt (by omega)
  rw [rd64_eq _ _ (by rw [z]; omega), rd64_eq _ _ (by rw [z]; omega), usize_toNat_add_lt _ _ (by rw [ho, show (1 : USize).toNat = 1 by simp]; omega), ho,
    show (1 : USize).toNat = 1 by simp, R.fin, et, Nat.mul_comm, Nat.div_add_mod]
  unfold stP; rw [seg_all _ _ _ (Nat.le_refl _)]; rfl

/-! ## A escolha -/

/-- A soma em blocos: por blocos de linhas, se as tabelas deles ocuparem até 4 bytes por linha; senão, por partição. Cada tarefa a mais relê o
número de todas as linhas, e com mais de 8 não se ganha. -/
@[inline] def sumF (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  if 4 * p.ng ≤ blockSize then p.sumB vv vx (by have := p.small; omega) T else p.sumP vv vx h (min (foldBits T) 3) T

/-- **É a soma por blocos de linhas da definição.** -/
theorem get_sumF (p : Parts n) (vv : Fin n → Bool) (vx : Fin n → UInt64) (h : n * 8 < USize.size) (hs : (p.ng + 1) * 32 < USize.size) (T : Nat) (x : Fin p.ng) :
    (p.sumF vv vx h T).get x = (Op.sumF.blocks ((p.rowsOf x.val).map (ent vv vx))).1 := by
  unfold sumF
  split
  · exact p.get_sumB vv vx (by omega) (by omega) T x
  · exact p.get_sumP vv vx h _ T (by omega) hs x

end Parts
end Tabulean
