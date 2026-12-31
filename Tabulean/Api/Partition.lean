import Tabulean.Api.GroupCode
import Tabulean.Compute.Cells
import Tabulean.Compute.SortPar
import Tabulean.Proof.RadixSeq

/-! # A partição de cada linha

`partsOf cs` numera as linhas: duas têm o mesmo número exatamente quando são iguais em `cs`
(`Parts.For`). Os números são os de `Cols.gidCol`. Aqui entram o
limite `ng`, para guardar um estado por partição num buffer, e o caso sem chaves, em que há uma
partição só. Chaves inteiras de faixa pequena são numeradas por tabelas, sem hash (`Parts.ofCols?`), e a numeração não é conferida: `dense_spec` a prova. -/

namespace Tabulean

/-- Número da partição de cada linha, de `0` a `ng - 1`. -/
structure Parts (n : Nat) where
  ng : Nat
  small : ng * 8 < USize.size
  gid : Buf UInt32 n
  lt : ∀ i, (gid.get i).toNat < ng

namespace Parts
variable {n : Nat}

@[inline] def g (p : Parts n) (i : Fin n) : Nat := (p.gid.get i).toNat

/-- Mesmo número, mesma linha. -/
def For {κ : Schema} (p : Parts n) (cs : Cols κ n) : Prop := ∀ i j, (p.g i == p.g j) = (cs.row i == cs.row j)

/-- Uma partição só. -/
def one (n : Nat) (h : n * 8 < USize.size) : Parts n :=
  { ng := 1, small := Nat.lt_of_lt_of_le (by decide) USize.le_size
    gid := Buf.ofFn n (fun _ => 0) (by show n * 4 < _; omega), lt := fun i => by simp }

/-- O maior número. -/
def maxId (gid : Buf UInt32 n) (T : Nat) : UInt32 :=
  parCombine (nBlocks n) (fun b => foldR (fun (a : UInt32) i => let x := gid.get i; if a < x then x else a)
    (b.val * blockSize) ((b.val + 1) * blockSize) 0) (fun a b => if a < b then b else a) 0 T

theorem le_maxId (gid : Buf UInt32 n) (T : Nat) (i : Fin n) : (gid.get i).toNat ≤ (maxId gid T).toNat := by
  have e : maxId gid T = foldR (fun (a : UInt32) i => let x := gid.get i; if a < x then x else a) 0 n 0 := by
    unfold maxId
    rw [parCombine_eq]
    refine foldR_blocks (n := n) (fun (a : UInt32) i => let x := gid.get i; if a < x then x else a) 0 blockSize (nBlocks n) (nBlocks_cover n)
      (fun a b => if a < b then b else a) (fun acc lo hi => ?_) 0
    have M : ∀ a b : UInt32, (if a < b then b else a).toNat = max a.toNat b.toNat := fun a b => by
      simp only [UInt32.lt_iff_toNat_lt]; split <;> omega
    refine (foldR_hom (fun a b : UInt32 => if a < b then b else a) 0 gid.get (fun a b c => ?_) (fun a => ?_) (fun a => ?_) lo hi acc).symm <;>
      (apply UInt32.toNat_inj.mp; simp only [M]; first | omega | simp)
  rw [e]
  refine foldR_all _ (fun (a : UInt32) i => (gid.get i).toNat ≤ a.toNat) (fun a i => ?_) (fun a i j h => ?_) 0 i <;>
    simp only [UInt32.lt_iff_toNat_lt] <;> split <;> omega

/-- A partir dos números: o limite é o maior deles mais um. Sem linhas não há o que numerar. -/
def ofGid (gid : Buf UInt32 n) (T : Nat) : Option (Parts n) :=
  let m := (maxId gid T).toNat
  if hs : (m + 1) * 8 < USize.size ∧ 0 < n then some { ng := m + 1, small := hs.1, gid, lt := fun i => Nat.lt_succ_of_le (le_maxId gid T i) } else none

theorem gid_ofGid {gid : Buf UInt32 n} {T : Nat} {p : Parts n} (e : ofGid gid T = some p) : p.gid = gid := by
  unfold ofGid at e
  simp only at e
  split at e
  · cases e; rfl
  · cases e

end Parts

/-! ## Uma chave inteira de faixa pequena

Cada linha tem uma posição `slot` numa tabela do tamanho da faixa. Uma passada acha a primeira linha de cada posição, as posições
usadas são numeradas na ordem dessas linhas, e outra passada lê o número de cada linha na tabela. -/

namespace Parts
open Raw

/-- O primeiro que não é zero. -/
@[inline] def firstNZ (a b : UInt32) : UInt32 := if a == 0 then b else a

theorem foldl_firstNZ {β : Type} (f : β → UInt32) (l : List β) (a : UInt32) (h : a ≠ 0 ∨ ∃ x ∈ l, f x ≠ 0) :
    l.foldl (fun a x => firstNZ a (f x)) a ≠ 0 := by
  induction l generalizing a with
  | nil => rcases h with h | ⟨_, h, _⟩; exact h; cases h
  | cons x l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases ha : a = 0
    · rcases h with h | ⟨y, hy, hf⟩
      · exact absurd ha h
      · rcases List.mem_cons.mp hy with rfl | hy
        · left; rw [ha]; exact hf
        · exact .inr ⟨y, hy, hf⟩
    · left; unfold firstNZ; rw [beq_eq_false_iff_ne.mpr ha]; exact ha

/-- As posições usadas e a linha (mais um) em que cada uma aparece. -/
def usadas (first : ByteArray) (s R : USize) (keys idx : ByteArray) (k : USize) : ByteArray × ByteArray × USize :=
  if h : s < R then
    let f := rd32 first s
    if f == 0 then usadas first (s + 1) R keys idx k
    else usadas first (s + 1) R (wr64 keys k f.toUInt64) (wr32 idx k s.toUInt32) (k + 1)
  else (keys, idx, k)
termination_by R.toNat - s.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ s R h]; omega)

/-- O número de cada posição de `inv`. -/
def inverte (inv : ByteArray) (j k : USize) (lut : ByteArray) : ByteArray :=
  if h : j < k then inverte inv (j + 1) k (wr32 lut (rd32 inv j).toUSize j.toUInt32) else lut
termination_by k.toNat - j.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ j k h]; omega

section
open Radix

/-- `idx[0..k)` guarda, em ordem crescente, as posições usadas menores que `s`. -/
structure Usadas (first idx : ByteArray) (s k : Nat) : Prop where
  lt : ∀ j, j < k → (g32 idx j).toNat < s
  mono : ∀ i j, i < j → j < k → (g32 idx i).toNat < (g32 idx j).toNat
  cov : ∀ t, t < s → g32 first t ≠ 0 → ∃ j, j < k ∧ (g32 idx j).toNat = t

theorem usadas_spec {first : ByteArray} {R : USize} (hR : R.toNat < 2 ^ 32) :
    ∀ (s : USize) (keys idx : ByteArray) (k : USize), s.toNat ≤ R.toNat → k.toNat ≤ s.toNat →
      (R.toNat * 8 ≤ keys.size ∧ keys.size < USize.size) → (R.toNat * 4 ≤ idx.size ∧ idx.size < USize.size) → Usadas first idx s.toNat k.toNat →
      (let r := usadas first s R keys idx k
       r.1.size = keys.size ∧ r.2.1.size = idx.size ∧ r.2.2.toNat ≤ R.toNat ∧ Usadas first r.2.1 R.toNat r.2.2.toNat) := by
  intro s keys idx k
  induction s, keys, idx, k using usadas.induct (first := first) (R := R) with
  | case1 s keys idx k h f hf ih =>
    intro h1 h2 h3 h4 U
    have hl := USize.lt_iff_toNat_lt.mp h
    have hs := usize_toNat_succ s R h
    rw [usadas]
    simp only [h, dite_true]
    rw [ite_eq_left hf]
    refine ih (by omega) (by omega) h3 h4 ⟨fun j hj => ?_, U.mono, fun t ht hu => ?_⟩
    · have := U.lt j hj; omega
    · rcases Nat.lt_or_ge t s.toNat with h5 | h5
      · exact U.cov t h5 hu
      · have e : t = s.toNat := by omega
        subst e
        rw [← rd32_g] at hu
        exact absurd (beq_iff_eq.mp hf) hu
  | case2 s keys idx k h f hf ih =>
    intro h1 h2 h3 h4 U
    have hl := USize.lt_iff_toNat_lt.mp h
    have hs := usize_toNat_succ s R h
    have hk : (k + 1).toNat = k.toNat + 1 := usize_toNat_succ k R (USize.lt_iff_toNat_lt.mpr (by omega))
    have hv : s.toUInt32.toNat = s.toNat := by
      rw [USize.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have G : ∀ j, j ≤ k.toNat → g32 (wr32 idx k s.toUInt32) j = if j = k.toNat then s.toUInt32 else g32 idx j := fun j hj =>
      g32_wr h4.2 (by omega) (by have := k.toNat_lt_size; omega)
    rw [usadas]
    simp only [h, dite_true]
    rw [ite_eq_right hf]
    have := ih (by omega) (by omega) (by rw [size_wr64]; exact h3) (by rw [size_wr32]; exact h4) ⟨fun j hj => ?_, fun i j hij hj => ?_, fun t ht hu => ?_⟩
    · simpa only [size_wr64, size_wr32] using this
    · rw [hk] at hj
      rw [G j (by omega)]
      split
      · omega
      · have := U.lt j (by omega); omega
    · rw [hk] at hj
      rw [G i (by omega), G j (by omega), ite_eq_right (by omega : ¬ i = k.toNat)]
      split
      · have := U.lt i (by omega); omega
      · exact U.mono i j hij (by omega)
    · rcases Nat.lt_or_ge t s.toNat with h5 | h5
      · obtain ⟨j, hj, e⟩ := U.cov t h5 hu
        exact ⟨j, by omega, by rw [G j (by omega), ite_eq_right (by omega)]; exact e⟩
      · exact ⟨k.toNat, by omega, by rw [G _ (Nat.le_refl _), ite_eq_left rfl]; omega⟩
  | case3 s keys idx k h =>
    intro h1 h2 h3 h4 U
    have hl : R.toNat ≤ s.toNat := Nat.not_lt.mp fun x => h (USize.lt_iff_toNat_lt.mpr x)
    rw [usadas]
    simp only [h, dite_false]
    have e : s.toNat = R.toNat := by omega
    rw [e] at U h2
    exact ⟨trivial, trivial, h2, U⟩

theorem inverte_spec {inv : ByteArray} {k : USize} {R : Nat} (hk : k.toNat < 2 ^ 32) (hR : R < USize.size)
    (hlt : ∀ j, j < k.toNat → (g32 inv j).toNat < R) (hinj : ∀ i j, i < k.toNat → j < k.toNat → g32 inv i = g32 inv j → i = j) :
    ∀ (j : USize) (lut : ByteArray), j.toNat ≤ k.toNat → R * 4 ≤ lut.size → lut.size < USize.size →
      (∀ i, i < j.toNat → (g32 lut (g32 inv i).toNat).toNat = i) →
      ∀ i, i < k.toNat → (g32 (inverte inv j k lut) (g32 inv i).toNat).toNat = i := by
  intro j lut
  induction j, lut using inverte.induct (inv := inv) (k := k) with
  | case1 j lut h ih =>
    intro h1 h2 h3 H
    have hl := USize.lt_iff_toNat_lt.mp h
    have hs := usize_toNat_succ j k h
    have hv : j.toUInt32.toNat = j.toNat := by
      rw [USize.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    rw [inverte]
    simp only [h, dite_true]
    refine ih (by omega) (by rw [size_wr32]; exact h2) (by rw [size_wr32]; exact h3) fun i hi => ?_
    have a := hlt j.toNat hl
    have b := hlt i (by omega)
    rw [g32_wr h3 (by rw [UInt32.toNat_toUSize, rd32_g]; omega) (by omega), UInt32.toNat_toUSize, rd32_g]
    split
    · rename_i e
      have := hinj i j.toNat (by omega) hl (UInt32.toNat_inj.mp e)
      omega
    · rename_i e
      refine H i ?_
      rcases Nat.lt_or_ge i j.toNat with x | x
      · exact x
      · exact absurd (by rw [show i = j.toNat by omega]) e
  | case2 j lut h =>
    intro h1 h2 h3 H
    have hl : k.toNat ≤ j.toNat := Nat.not_lt.mp fun x => h (USize.lt_iff_toNat_lt.mpr x)
    rw [inverte]
    simp only [h, dite_false]
    exact fun i hi => H i (by omega)

/-- **Toda posição usada tem um número menor que `k`, e o número leva de volta a ela.** -/
theorem dense_spec {first : ByteArray} {R : Nat} (hR : R < 2 ^ 32) (hR8 : R * 8 < USize.size) :
    let u := usadas first 0 (USize.ofNat R) (zeros64 R) (zeros32 R) 0
    let inv := sortPairsSeq u.1 u.2.1 u.2.2
    let lut := inverte inv 0 u.2.2 (zeros32 R)
    u.2.2.toNat ≤ R ∧ ∀ s, s < R → g32 first s ≠ 0 → (g32 lut s).toNat < u.2.2.toNat ∧ (g32 inv (g32 lut s).toNat).toNat = s := by
  have eR : (USize.ofNat R).toNat = R := toNat_ofNat_lt (by omega)
  have z : (0 : USize).toNat = 0 := by simp
  have U := usadas_spec (first := first) (R := USize.ofNat R) (by omega) 0 (zeros64 R) (zeros32 R) 0 (by omega) (by omega)
    (by rw [size_zeros64]; omega) (by rw [size_zeros32]; omega) ⟨fun j hj => by omega, fun i j _ hj => by omega, fun t ht => by omega⟩
  dsimp only at U ⊢
  generalize usadas first 0 (USize.ofNat R) (zeros64 R) (zeros32 R) 0 = u at U ⊢
  obtain ⟨keys, idx, k⟩ := u
  rw [eR, size_zeros64, size_zeros32] at U
  obtain ⟨s1, s2, hk, U⟩ := U
  dsimp only at s1 s2 hk U ⊢
  obtain ⟨-, L', S, I⟩ := sortPairsSeq_spec (keys := keys) (idx := idx) k (by omega) (by omega) (by omega) (by omega)
  generalize sortPairsSeq keys idx k = inv at I ⊢
  have P : ((List.range k.toNat).map (g32 inv)).Perm ((List.range k.toNat).map (g32 idx)) := by
    rw [I, idxIs_prs keys idx k.toNat]; exact S.perm.map _
  have nd : ((List.range k.toNat).map (g32 inv)).Nodup := by
    refine P.nodup_iff.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj hij e => ?_)
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range] at e
    have := U.mono i j hij hj
    rw [e] at this; omega
  have hlt : ∀ j, j < k.toNat → (g32 inv j).toNat < R := fun j hj => by
    obtain ⟨i, hi, e⟩ := List.mem_map.mp (P.mem_iff.mp (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    rw [← e]; exact U.lt i (List.mem_range.mp hi)
  have hinj : ∀ i j, i < k.toNat → j < k.toNat → g32 inv i = g32 inv j → i = j := fun i j hi hj e => by
    have := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (this i j (by simpa using hi) (by simpa using hj) h (by simp only [List.getElem_map, List.getElem_range]; exact e)).elim
    · exact h
    · exact (this j i (by simpa using hj) (by simpa using hi) h (by simp only [List.getElem_map, List.getElem_range]; exact e.symm)).elim
  have V := inverte_spec (by omega) (by omega) hlt hinj 0 (zeros32 R) (by omega) (by rw [size_zeros32]; omega) (by rw [size_zeros32]; omega)
    (fun i hi => by omega)
  refine ⟨hk, fun s hs hu => ?_⟩
  obtain ⟨j, hj, e⟩ := U.cov s hs hu
  obtain ⟨i, hi, e'⟩ := List.mem_map.mp (P.mem_iff.mpr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hi := List.mem_range.mp hi
  have es : (g32 inv i).toNat = s := by rw [e']; exact e
  have v := V i hi
  rw [es] at v
  rw [v]; exact ⟨hi, es⟩

end

/-- A numeração das linhas pela posição `slot`, com a primeira linha de cada número em ordem crescente. -/
@[inline] def dense {n : Nat} (slot : Fin n → UInt64) (R : Nat) (hs : ∀ i, (slot i).toNat < R) (h : n * 8 < USize.size) (hn : n < 2 ^ 32)
    (hR : R * 8 < USize.size) (hR' : R < 2 ^ 32) (T : Nat) : { p : Parts n // ∀ i j, (p.g i == p.g j) = (slot i == slot j) } :=
  have hc : ∀ i, (slot i).toUSize.toNat = (slot i).toNat := fun i => by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by have := hs i; show _ < USize.size; omega)
  let first : Buf UInt32 R := Cells.fold (fun i => (slot i).toUSize) (fun i => by rw [hc]; exact hs i) firstNZ 0 (fun i => UInt32.ofNat (i.val + 1))
    (by show R * 4 < _; omega) (by omega) T
  let u := usadas first.bytes 0 (USize.ofNat R) (zeros64 R) (zeros32 R) 0
  let inv := Radix.sortPairsSeq u.1 u.2.1 u.2.2
  let lut := inverte inv 0 u.2.2 (zeros32 R)
  let ng := u.2.2.toNat
  have D := dense_spec (first := first.bytes) hR' hR
  have small : ng * 8 < USize.size := by have : ng ≤ R := D.1; omega
  have key : ∀ i, (rd32 lut (slot i).toUSize).toNat < ng ∧ rd32 inv (rd32 lut (slot i).toUSize).toUSize = UInt32.ofNat (slot i).toNat := fun i => by
    have hne : first.get ⟨(slot i).toNat, hs i⟩ ≠ 0 := by
      rw [Cells.get_fold _ _ _ _ _ _ _ _ (fun a b c => by unfold firstNZ; by_cases h : a == 0 <;> simp [h]) (fun a => rfl)
        (fun a => by unfold firstNZ; split <;> simp_all)]
      refine foldl_firstNZ _ _ _ (.inr ⟨i, by simp [hc], fun e => ?_⟩)
      have := congrArg UInt32.toNat e
      rw [UInt32.toNat_ofNat_of_lt' (by have := i.isLt; show _ < 2 ^ 32; omega)] at this
      simp at this
    have d := D.2 (slot i).toNat (hs i) (by
      unfold Radix.g32
      rw [rd32_eq _ _ (by rw [first.size_eq]; show R * 4 < _; omega), toNat_ofNat_lt (by have := hs i; omega)]
      exact hne)
    rw [Radix.rd32_g inv, Radix.rd32_g lut, hc, UInt32.toNat_toUSize]
    refine ⟨d.1, UInt32.toNat_inj.mp (d.2.trans ?_)⟩
    rw [UInt32.toNat_ofNat_of_lt' (by have := hs i; show _ < 2 ^ 32; omega)]
  ⟨{ ng, small
     gid := Buf.ofFnT n (fun i => rd32 lut (slot i).toUSize) (by show n * 4 < _; omega) T
     lt := fun i => by rw [Buf.get_ofFnT]; exact (key i).1 }, fun i j => by
    unfold g
    simp only [Buf.get_ofFnT]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro e
      have e' := (key i).2.symm.trans ((congrArg (fun x => rd32 inv x.toUSize) (UInt32.toNat_inj.mp e)).trans (key j).2)
      have e' := congrArg UInt32.toNat e'
      have := hs i; have := hs j
      rw [UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega), UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)] at e'
      exact UInt64.toNat_inj.mp e'
    · intro e; rw [e]⟩

/-- A própria posição como número, sem guardar só as usadas. -/
@[inline] def direta {n : Nat} (slot : Fin n → UInt64) (R : Nat) (hs : ∀ i, (slot i).toNat < R) (h : n * 8 < USize.size)
    (hR : R * 8 < USize.size) (hR' : R < 2 ^ 32) (T : Nat) : { p : Parts n // ∀ i j, (p.g i == p.g j) = (slot i == slot j) } :=
  have key : ∀ i, (slot i).toUInt32.toNat = (slot i).toNat := fun i => by
    rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by have := hs i; omega)
  ⟨{ ng := R, small := hR
     gid := Buf.ofFnT n (fun i => (slot i).toUInt32) (by show n * 4 < _; omega) T
     lt := fun i => by rw [Buf.get_ofFnT, key]; exact hs i }, fun i j => by
    unfold g
    simp only [Buf.get_ofFnT, key]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact UInt64.toNat_inj⟩

/-- `dense`, ou `direta` se quem chama aceita números sem uso (`cru`) e a faixa é pequena: o quadrado dela cabe num quarto das linhas. -/
@[inline] def numera (cru : Bool) {n : Nat} (slot : Fin n → UInt64) (R : Nat) (hs : ∀ i, (slot i).toNat < R) (h : n * 8 < USize.size) (hn : n < 2 ^ 32)
    (hR : R * 8 < USize.size) (hR' : R < 2 ^ 32) (T : Nat) : { p : Parts n // ∀ i j, (p.g i == p.g j) = (slot i == slot j) } :=
  if cru && decide (4 * (R * R) ≤ n) then direta slot R hs h hR hR' T else dense slot R hs h hn hR hR' T

/-- A numeração de uma coluna de inteiros, se a faixa dos valores for pequena perto do número de linhas. Os nulos ficam numa posição só. -/
def ofInts {t : DType} (ht : t ≠ .utf8) {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (cru : Bool := false) :
    Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  let b := c.codes h
  let q := KeyTab.range b c.valid (max 1 T)
  let r := (if q.1 ≤ q.2 then q.2 - q.1 else 0) + 1
  let mn := q.1 + 0x8000000000000000
  let R := r.toNat + 1
  if hR : n < 2 ^ 32 ∧ 16 * R ≤ n ∧ 0 < r.toNat then
    have hb : ∀ i, validOf c.valid i = true → (b.get i - mn).toNat < r.toNat := fun i hi => by
      have ⟨h1, h2⟩ := KeyTab.range_sub_le b c.valid (T := max 1 T) (by omega) i hi
      have h2 : (b.get i - mn).toNat ≤ (q.2 - q.1).toNat := h2
      have hr : r = q.2 - q.1 + 1 := by simp only [r, q, h1, ite_true]
      have h3 : 0 < r.toNat := hR.2.2
      rw [hr, UInt64.toNat_add] at h3 ⊢
      have := (q.2 - q.1).toNat_lt
      simp only [UInt64.reduceToNat] at h3 ⊢
      omega
    have hcode : ∀ i j, c.validAt i = true → c.validAt j = true → (b.get i == b.get j) = (c.get i == c.get j) := fun i j hi hj => by
      simp only [b, Column.get_codes]
      rw [t.code_eq ht, c.get_eq_validAt, c.get_eq_validAt, hi, hj]; rfl
    match hv : c.valid with
    | none =>
        let p := numera cru (fun i => b.get i - mn) R (fun i => by
          have := hb i (by rw [hv]; rfl); omega) h hR.1 (by omega) (by omega) T
        some ⟨p.1, fun i j => by
            have hva : ∀ i, c.validAt i = true := fun i => by simp [Column.validAt, hv]
            rw [p.2, ← hcode i j (hva i) (hva j), Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            exact UInt64.sub_left_inj _⟩
    | some v =>
        have hb : ∀ i, v.get i = true → (b.get i - mn).toNat < r.toNat := fun i hi => hb i (by rw [hv]; exact hi)
        let p := numera cru (fun i => if v.get i then b.get i - mn else r) R (fun i => by
          split
          · rename_i hi; have := hb i hi; omega
          · omega) h hR.1 (by omega) (by omega) T
        some ⟨p.1, fun i j => by
            have hva : ∀ i, c.validAt i = v.get i := fun i => by simp [Column.validAt, hv]
            rw [p.2]
            cases hi : v.get i <;> cases hj : v.get j
            · rw [c.get_eq_validAt, c.get_eq_validAt, hva, hva, hi, hj]; simp
            · have := hb j hj
              rw [c.get_eq_validAt, c.get_eq_validAt, hva, hva, hi, hj]
              simp only [Bool.false_eq_true, ite_false, ite_true]
              exact beq_eq_false_iff_ne.mpr fun e => by rw [← e] at this; omega
            · have := hb i hi
              rw [c.get_eq_validAt, c.get_eq_validAt, hva, hva, hi, hj]
              simp only [Bool.false_eq_true, ite_false, ite_true]
              exact beq_eq_false_iff_ne.mpr fun e => by rw [e] at this; omega
            · simp only [ite_true]
              rw [← hcode i j (by rw [hva, hi]) (by rw [hva, hj]), Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
              exact UInt64.sub_left_inj _⟩
  else none

/-- `ofInts`, para os tipos inteiros. -/
def ofCol? {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (cru : Bool := false) :
    Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  match t, c with
  | .int64, c => ofInts (by decide) c h T cru
  | .int32, c => ofInts (by decide) c h T cru
  | .int8, c => ofInts (by decide) c h T cru
  | .int16, c => ofInts (by decide) c h T cru
  | .uint8, c => ofInts (by decide) c h T cru
  | .uint16, c => ofInts (by decide) c h T cru
  | .uint32, c => ofInts (by decide) c h T cru
  | .uint64, c => ofInts (by decide) c h T cru
  | .timestamp, c => ofInts (by decide) c h T cru
  | .date, c => ofInts (by decide) c h T cru
  | .timestampMs, c => ofInts (by decide) c h T cru
  | .timestampNs, c => ofInts (by decide) c h T cru
  | .time, c => ofInts (by decide) c h T cru
  | .decimal p s ok, c => ofInts (t := .decimal p s ok) (by intro h; cases h) c h T cru
  | .bool, c => ofInts (by decide) c h T cru
  | _, _ => none

/-- Uma partição para cada par de partições: só os pares usados (`dense`), ou todos, se `cru`. `none` se os pares possíveis passarem
de um quarto das linhas. -/
def prod {n : Nat} (p q : Parts n) (cru : Bool) (h : n * 8 < USize.size) (T : Nat) :
    Option { r : Parts n // ∀ i j, (r.g i == r.g j) = ((p.g i == p.g j) && (q.g i == q.g j)) } :=
  if hR : n < 2 ^ 32 ∧ 4 * (p.ng * q.ng) ≤ n then
    let m := UInt32.ofNat q.ng
    have key : ∀ i, (p.gid.get i * m + q.gid.get i).toUInt64.toNat = p.g i * q.ng + q.g i ∧ p.g i * q.ng + q.g i < p.ng * q.ng := fun i => by
      have h1 := p.lt i
      have h2 := q.lt i
      have h3 : p.g i * q.ng + q.g i < p.ng * q.ng := by
        have : (p.g i + 1) * q.ng ≤ p.ng * q.ng := Nat.mul_le_mul_right _ h1
        rw [Nat.succ_mul] at this
        have h2 : q.g i < q.ng := h2
        omega
      have h4 : q.ng ≤ p.ng * q.ng := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : m.toNat = q.ng := UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
      refine ⟨?_, h3⟩
      rw [UInt32.toNat_toUInt64, UInt32.toNat_add, UInt32.toNat_mul, h5, Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (by show p.g i * q.ng + q.g i < _; omega)
    have hs : ∀ i, (p.gid.get i * m + q.gid.get i).toUInt64.toNat < p.ng * q.ng := fun i => by rw [(key i).1]; exact (key i).2
    let r := if cru then direta (fun i => (p.gid.get i * m + q.gid.get i).toUInt64) (p.ng * q.ng) hs h (by omega) (by omega) T
      else dense (fun i => (p.gid.get i * m + q.gid.get i).toUInt64) (p.ng * q.ng) hs h hR.1 (by omega) (by omega) T
    some ⟨r.1, fun i j => by
      rw [r.2, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, (key i).1, (key j).1]
      have hi : q.g i < q.ng := q.lt i
      have hj : q.g j < q.ng := q.lt j
      constructor
      · intro e
        have e1 := congrArg (· % q.ng) e
        have e2 := congrArg (· / q.ng) e
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e1
        have hp : 0 < q.ng := by omega
        simp only [Nat.mul_comm _ q.ng, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at e2
        exact ⟨e2, e1⟩
      · rintro ⟨e1, e2⟩; rw [e1, e2]⟩
  else none

/-- As colunas de `cs` numeradas uma a uma e combinadas. Com `cru`, pode haver números sem uso. -/
def ofCols (cru : Bool) : {κ : Schema} → {n : Nat} → (cs : Cols κ n) → n * 8 < USize.size → Nat → Option { p : Parts n // p.For cs }
  | _, _, .nil, _, _ => none
  | _, _, .cons _ c .nil, h, T => (ofCol? c h T cru).map fun p => ⟨p.1, fun i j => (p.2 i j).trans (Bool.and_true _).symm⟩
  | _, _, .cons _ c (.cons nm d rest), h, T =>
    match ofCol? c h T true with
    | none => none
    | some p => match ofCols true (.cons nm d rest) h T with
      | none => none
      | some q => (p.1.prod q.1 cru h T).map fun r => ⟨r.1, fun i j => by rw [r.2, p.2, q.2]; rfl⟩

/-- A numeração das linhas de `cs` por tabelas, sem hash, se todas as colunas são de inteiros. -/
def ofCols? {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) (cru : Bool := false) : Option { p : Parts n // p.For cs } :=
  if κ.all (fun s => s.2 matches .int64 | .int32 | .int16 | .int8 | .uint16 | .uint32 | .uint64 | .uint8 | .timestamp | .timestampMs | .timestampNs | .time | .decimal _ _ _ | .date | .bool) then ofCols cru cs h T else none

end Parts

/-- Numera as partições de `cs`, com até `T` tarefas. `none` se `gidCol` não serve, por exemplo em textos que não são UTF-8 válido. -/
def partsOf {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) : Option (Parts n) :=
  match κ with
  | [] => some (Parts.one n h)
  | _ :: _ =>
    let T := if n < GroupBy.minParRows then 1 else T
    match Parts.ofCols? cs h T with
    | some p => some p.1
    | none => match cs.gidCol h T with
      | some ⟨⟨gid, none⟩, _⟩ => Parts.ofGid gid T
      | _ => none

/-- **A numeração separa as linhas pela chave.** -/
theorem partsOf_spec {κ : Schema} {n : Nat} {cs : Cols κ n} {h : n * 8 < USize.size} {T : Nat} {p : Parts n}
    (e : partsOf cs h T = some p) : p.For cs := by
  cases κ with
  | nil =>
    cases e; intro i j
    have h0 : ∀ i, (Parts.one n h).g i = 0 := fun i => by simp [Parts.one, Parts.g]
    rw [h0, h0]; rfl
  | cons _ _ =>
    unfold partsOf at e
    simp only at e
    generalize (if n < GroupBy.minParRows then 1 else T) = T at e
    split at e
    · rename_i p' _
      cases e
      exact p'.2
    split at e
    · rename_i gid hg _
      intro i j
      rw [← hg i j]
      show ((p.gid.get i).toNat == (p.gid.get j).toNat) = ((gid.get i).toInt32 == (gid.get j).toInt32)
      rw [Parts.gid_ofGid e, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun e => by rw [UInt32.toNat_inj.mp e], fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e⟩
    · cases e

end Tabulean
