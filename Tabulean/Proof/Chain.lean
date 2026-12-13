import Tabulean.Compute.Chain
import Tabulean.Proof.RawWords

/-! # A tabela encadeada de `Compute/Chain.lean` faz o que diz

* `chainL nx s`: a cadeia que começa na entrada `s`, como lista (a entrada `s` aparece como `s-1`).
* `Tbl M hd nx k P`: com `k` entradas, a cadeia do balde `b` são as entradas `p < k` com `P b p`,
  da mais nova para a mais velha. Vale na tabela vazia e se mantém ao inserir (`Tbl.insert`).
* `build_rchain`: no join, a cadeia do balde `b` são as linhas válidas com hash em `b`, em ordem.
* `pairs_spec`: os pares do join, sem depender do número de tarefas. `anyGo_matches`: semi join. -/

namespace Tabulean
namespace Chain
open Raw

/-! ## Cadeias como listas -/

def chainL (nx : Nat → Nat) (s : Nat) : List Nat :=
  if _h : 0 < s then (s - 1) :: (if _h' : nx (s - 1) < s then chainL nx (nx (s - 1)) else []) else []
termination_by s

theorem chainL_zero (nx : Nat → Nat) : chainL nx 0 = [] := by rw [chainL]; simp

theorem chainL_congr {nx nx' : Nat → Nat} (s : Nat) (h : ∀ p < s, nx' p = nx p) : chainL nx' s = chainL nx s := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    rw [chainL.eq_def nx' s, chainL.eq_def nx s]
    by_cases h0 : 0 < s
    · rw [h (s - 1) (by omega)]
      by_cases h1 : nx (s - 1) < s
      · simp only [h0, h1, dite_true]
        rw [ih _ h1 fun p hp => h p (by omega)]
      · simp [h0, h1]
    · simp [h0]

theorem chainL_succ (nx : Nat → Nat) (k : Nat) (h : nx k ≤ k) : chainL nx (k + 1) = k :: chainL nx (nx k) := by
  rw [chainL]; simp [show nx k < k + 1 by omega]

/-- A tabela com `k` entradas; `P b p`: a entrada `p` é do balde `b`. -/
def Tbl (M : Nat) (hd nx : Nat → Nat) (k : Nat) (P : Nat → Nat → Bool) : Prop :=
  ∀ b < M, hd b ≤ k ∧ chainL nx (hd b) = ((List.range k).filter (P b)).reverse

theorem Tbl.empty (M : Nat) (hd nx : Nat → Nat) (P : Nat → Nat → Bool) (h : ∀ b < M, hd b = 0) : Tbl M hd nx 0 P := by
  intro b hb; rw [h b hb]; simp [chainL_zero]

theorem Tbl.congr {M : Nat} {hd nx : Nat → Nat} {k : Nat} {P P' : Nat → Nat → Bool} (H : Tbl M hd nx k P)
    (h : ∀ b, ∀ p < k, P' b p = P b p) : Tbl M hd nx k P' := by
  intro b hb
  refine ⟨(H b hb).1, (H b hb).2.trans ?_⟩
  congr 1; apply List.filter_congr; intro p hp; exact (h b p (List.mem_range.mp hp)).symm

theorem Tbl.skip {M : Nat} {hd nx : Nat → Nat} {k : Nat} {P : Nat → Nat → Bool} (H : Tbl M hd nx k P)
    (h : ∀ b, P b k = false) : Tbl M hd nx (k + 1) P := by
  intro b hb
  refine ⟨by have := (H b hb).1; omega, (H b hb).2.trans ?_⟩
  rw [List.range_succ, List.filter_append]; simp [h b]

theorem Tbl.insert {M : Nat} {hd nx hd' nx' : Nat → Nat} {k : Nat} {P : Nat → Nat → Bool} (H : Tbl M hd nx k P)
    (b0 : Nat) (hb0 : b0 < M) (hP : ∀ b, P b k = decide (b = b0)) (hnx : ∀ p < k, nx' p = nx p) (hk : nx' k = hd b0)
    (hhd : ∀ b < M, hd' b = if b = b0 then k + 1 else hd b) : Tbl M hd' nx' (k + 1) P := by
  intro b hb
  rw [hhd b hb, List.range_succ, List.filter_append]
  by_cases e : b = b0
  · subst e
    obtain ⟨h1, h2⟩ := H b hb
    refine ⟨by simp, ?_⟩
    rw [ite_eq_left rfl, chainL_succ _ _ (by rw [hk]; exact h1), hk, chainL_congr _ fun p hp => hnx p (by omega), h2]
    simp [hP]
  · obtain ⟨h1, h2⟩ := H b hb
    refine ⟨by simp [e]; omega, ?_⟩
    rw [ite_eq_right e, chainL_congr _ fun p hp => hnx p (by omega), h2]
    simp [hP, e]

theorem slot_lt (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size) (h : UInt64) :
    (slot (USize.ofNat (M - 1)) h).toNat < M := by
  unfold slot
  rw [USize.toNat_and, toNat_ofNat_lt (by omega)]
  have := Nat.and_le_right (n := (mix h).toUSize.toNat) (m := M - 1)
  omega

theorem toNat_toUSize32 (x : UInt32) : x.toUSize.toNat = x.toNat := by simp

/-! ## Join: construção do lado direito -/

section
variable {n : Nat}

/-- A entrada `p` é a linha `n - 1 - p`. -/
def rowAt (n p : Nat) : Option (Fin n) := if h : p < n then some ⟨n - 1 - p, by omega⟩ else none

def hdF (head : ByteArray) (b : Nat) : Nat := (rd32 head (USize.ofNat b)).toNat
def nxF (n : Nat) (next : ByteArray) (p : Nat) : Nat := (rd32 next (USize.ofNat (n - 1 - p))).toNat

/-- A linha `r` está no balde `b`. -/
def inB (valid : Fin n → Bool) (hash : Fin n → UInt64) (mask : USize) (b : Nat) (r : Fin n) : Bool :=
  valid r && (slot mask (hash r)).toNat == b

def entB (valid : Fin n → Bool) (hash : Fin n → UInt64) (mask : USize) (b p : Nat) : Bool :=
  (rowAt n p).any (inB valid hash mask b)

theorem insertGo_spec (valid : Fin n → Bool) (hash : Fin n → UInt64) (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size)
    (hn32 : n < 2 ^ 32) (hns : n * 4 < USize.size) (nU : USize) (hnU : nU.toNat = n) (hn : nU.toNat ≤ n)
    (k : USize) (hk : k.toNat ≤ n) (head next : ByteArray)
    (hh : head.size = M * 4) (hx : next.size = n * 4)
    (H : Tbl M (hdF head) (nxF n next) (n - k.toNat) (entB valid hash (USize.ofNat (M - 1)))) :
    let R := insertGo valid hash (USize.ofNat (M - 1)) nU hn k head next
    Tbl M (hdF R.1) (nxF n R.2) n (entB valid hash (USize.ofNat (M - 1))) := by
  induction e : k.toNat generalizing k head next with
  | zero =>
    have : ¬ (0 < k ∧ k ≤ nU) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h.1; simp at this; omega
    rw [insertGo]; simp only [this, dite_false]
    rw [e] at H; exact H
  | succ m ih =>
    have hc : 0 < k ∧ k ≤ nU :=
      ⟨USize.lt_iff_toNat_lt.mpr (by simp; omega), USize.le_iff_toNat_le.mpr (by omega)⟩
    have hk1 : (k - 1).toNat = m := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
    have hro : rowAt n (n - (m + 1)) = some ⟨(k - 1).toNat, by omega⟩ := by
      unfold rowAt; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; apply Fin.ext; show n - 1 - (n - (m + 1)) = (k - 1).toNat; omega
    rw [e] at H
    have hkk : n - m = n - (m + 1) + 1 := by omega
    rw [insertGo]; simp only [hc, and_self, dite_true]
    split
    · rename_i hv
      have hsl := slot_lt M hM hMs (hash ⟨(k - 1).toNat, by omega⟩)
      generalize hb : slot (USize.ofNat (M - 1)) (hash ⟨(k - 1).toNat, by omega⟩) = b at hsl ⊢
      refine ih (k - 1) (by omega) _ _ (by simpa using hh) (by simpa using hx) ?_ hk1
      rw [hk1, hkk]
      have hsub : (nU - (k - 1)).toNat = n - (m + 1) + 1 := by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega
      refine H.insert b.toNat hsl ?_ ?_ ?_ ?_
      · intro b'
        unfold entB inB
        rw [hro]; simp only [Option.any_some, hv, hb, Bool.true_and]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm
      · intro p hp
        unfold nxF
        rw [rd32_wr32_ne _ _ _ _ (by omega)]
        intro e'
        have := congrArg USize.toNat e'
        rw [hk1, toNat_ofNat_lt (by omega)] at this; omega
      · unfold nxF hdF
        have : USize.ofNat (n - 1 - (n - (m + 1))) = k - 1 := by
          apply USize.toNat_inj.mp; rw [hk1, toNat_ofNat_lt (by omega)]; omega
        rw [this, rd32_wr32_self _ _ _ (by omega) (by omega)]
        have : USize.ofNat b.toNat = b := USize.toNat_inj.mp (toNat_ofNat_lt b.toNat_lt_size)
        rw [this]
      · intro b' hb'
        unfold hdF
        rw [rd32_wr32 _ _ _ _ (by omega) (by omega)]
        have : b = USize.ofNat b' ↔ b' = b.toNat := by
          constructor
          · intro h; rw [h, toNat_ofNat_lt (by omega)]
          · intro h; rw [h]; exact (USize.toNat_inj.mp (toNat_ofNat_lt b.toNat_lt_size)).symm
        simp only [this]
        split
        · have : (nU - (k - 1)).toUInt32.toNat = (nU - (k - 1)).toNat := by
            rw [USize.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
          rw [this, hsub]
        · rfl
    · rename_i hv
      refine ih (k - 1) (by omega) _ _ hh hx ?_ hk1
      rw [hk1, hkk]
      refine H.skip ?_
      intro b; unfold entB inB; rw [hro]; simp [hv]

/-- Linhas direitas da cadeia `s`, em ordem. -/
def Right.rows (R : Right) (n : Nat) (s : Nat) : List (Fin n) := (chainL (nxF n R.next) s).filterMap (rowAt n)

theorem filterMap_filter_comm {α β : Type} (f : α → Option β) (P : α → Bool) (Q : β → Bool) (l : List α)
    (h : ∀ a ∈ l, P a = (f a).any Q) : (l.filter P).filterMap f = (l.filterMap f).filter Q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ha := h a List.mem_cons_self
    cases hf : f a with
    | none => rw [hf] at ha; simp at ha; simp [ha, hf, ih]
    | some b =>
      rw [hf] at ha; simp at ha
      cases hq : Q b <;> simp [ha, hf, hq, ih]

theorem rowAt_range (n : Nat) : (List.range n).reverse.filterMap (rowAt n) = List.finRange n := by
  have : (List.range n).reverse.map (rowAt n) = (List.finRange n).map some := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp at h1 h2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range, List.getElem_finRange]
      unfold rowAt; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; apply Fin.ext; simp; omega
  have := congrArg (List.filterMap id) this
  simpa [List.filterMap_map, Function.comp_def] using this

/-- **A cadeia de um balde são as linhas válidas dele, em ordem crescente.** -/
theorem build_rows (valid : Fin n → Bool) (hash : Fin n → UInt64) (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size)
    (hn32 : n < 2 ^ 32) (hns : n * 4 < USize.size) (h : n < USize.size) (b : Nat) (hb : b < M) :
    let R := build valid hash M h
    hdF R.head b ≤ n ∧ R.rows n (hdF R.head b) = (List.finRange n).filter (inB valid hash (USize.ofNat (M - 1)) b) := by
  have hnU : (USize.ofNat n).toNat = n := toNat_ofNat_lt h
  have T := insertGo_spec valid hash M hM hMs hn32 hns (USize.ofNat n) hnU (Nat.le_of_eq hnU) (USize.ofNat n) (by omega)
    (zeros32 M) (zeros32 n) (by simp) (by simp)
    (by rw [hnU, Nat.sub_self]; exact Tbl.empty _ _ _ _ fun b hb => by unfold hdF; rw [rd32_zeros _ _ hMs]; rfl)
  obtain ⟨h1, h2⟩ := T b hb
  refine ⟨h1, ?_⟩
  unfold Right.rows
  show List.filterMap (rowAt n) (chainL (nxF n (insertGo valid hash _ _ _ _ _ _).2) _) = _
  rw [← List.filter_reverse] at h2
  refine (congrArg (List.filterMap (rowAt n)) h2).trans ?_
  exact (filterMap_filter_comm (rowAt n) (entB valid hash (USize.ofNat (M - 1)) b) (inB valid hash (USize.ofNat (M - 1)) b) _
    fun p _ => rfl).trans (by rw [rowAt_range])

end

/-! ## Join: sondagem -/

section
variable {nr : Nat}

theorem nU_sub (nU s : USize) (hn : nU.toNat = nr) (hs : s.toNat ≤ nr) : (nU - s).toNat = nr - s.toNat := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), hn]

theorem step_eq (R : Right) (nU s : USize) (hn : nU.toNat = nr) (hns : nr < USize.size) (hs : s.toNat ≤ nr) (h0 : 0 < s.toNat) :
    (R.step (nU - s) s).toNat = if nxF nr R.next (s.toNat - 1) < s.toNat then nxF nr R.next (s.toNat - 1) else 0 := by
  have : nxF nr R.next (s.toNat - 1) = (rd32 R.next (nU - s)).toUSize.toNat := by
    unfold nxF
    rw [toNat_toUSize32]
    congr 2
    apply USize.toNat_inj.mp
    rw [nU_sub nU s hn hs, toNat_ofNat_lt (by omega)]; omega
  unfold Right.step
  simp only [this, USize.lt_iff_toNat_lt]
  split <;> simp

/-- Um passo da cadeia: a linha `nr - s` e o resto. -/
theorem rows_step (R : Right) (nU s : USize) (hn : nU.toNat = nr) (hns : nr < USize.size) (hs : s.toNat ≤ nr)
    (h : nU - s < nU) (hr : (nU - s).toNat < nr) :
    R.rows nr s.toNat = ⟨(nU - s).toNat, hr⟩ :: R.rows nr (R.step (nU - s) s).toNat := by
  have h0 := pos_of_sub_lt nU s h
  have hro : rowAt nr (s.toNat - 1) = some ⟨(nU - s).toNat, hr⟩ := by
    unfold rowAt; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    congr 1; apply Fin.ext; show nr - 1 - (s.toNat - 1) = (nU - s).toNat
    rw [nU_sub nU s hn hs]; omega
  rw [step_eq R nU s hn hns hs h0]
  unfold Right.rows
  rw [chainL.eq_def _ s.toNat]
  simp only [h0, dite_true, List.filterMap_cons, hro]
  congr 1
  split <;> simp [chainL_zero]

theorem rows_end (R : Right) (nU s : USize) (hn : nU.toNat = nr) (hs : s.toNat ≤ nr) (h : ¬ nU - s < nU) :
    R.rows nr s.toNat = [] := by
  have : s.toNat = 0 := by
    have h1 : ¬ (nU - s).toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    rw [nU_sub nU s hn hs, hn] at h1
    omega
  rw [this]; unfold Right.rows; rw [chainL_zero]; rfl

theorem anyGo_spec (R : Right) (p : Fin nr → Bool) (nU : USize) (hn : nU.toNat = nr) (hn' : nU.toNat ≤ nr) (hns : nr < USize.size)
    (s : USize) (hs : s.toNat ≤ nr) : anyGo R p nU hn' s = (R.rows nr s.toNat).any p := by
  induction e : s.toNat using Nat.strongRecOn generalizing s with
  | _ m ih =>
    subst e
    rw [anyGo]
    by_cases h : nU - s < nU
    · have hr : (nU - s).toNat < nr := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn'
      have hlt := R.step_lt (nU - s) s (pos_of_sub_lt nU s h)
      rw [rows_step R nU s hn hns hs h hr]
      simp only [h, dite_true, List.any_cons]
      rw [ih _ hlt _ (by omega) rfl]
      cases p ⟨(nU - s).toNat, hr⟩ <;> simp
    · rw [rows_end R nU s hn hs h]; simp [h]

variable {K E : Type} {nl : Nat}

/-- Saída da linha `i`: um par por linha direita igual; se não houve nenhum, `miss`. -/
def rowOut (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E) (i : Fin nl) (k : K) (hit : Bool)
    (rs : List (Fin nr)) : List (Fin nl × E) :=
  (rs.filter (same k)).map (fun r => (i, inj r)) ++ if hit || rs.any (same k) then [] else miss.toList.map fun e => (i, e)

def fullOut (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E) (j : Fin nl) : List (Fin nl × E) :=
  rowOut same inj miss j (key j) false (R.rows nr (R.start (valid j) (hash (key j))).toNat)

/-- Dois vetores que guardam uma lista de pares. -/
def Rep (x : Array (Fin nl) × Array E) (l : List (Fin nl × E)) : Prop :=
  x.1.toList = l.map (·.1) ∧ x.2.toList = l.map (·.2)

theorem Rep.push {li : Array (Fin nl)} {ri : Array E} {l : List (Fin nl × E)} (H : Rep (li, ri) l) (i : Fin nl) (e : E) :
    Rep (li.push i, ri.push e) (l ++ [(i, e)]) := by
  obtain ⟨h1, h2⟩ := H
  exact ⟨by simpa using h1, by simpa using h2⟩

theorem pairsGo_spec (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (nU : USize) (hn : nU.toNat ≤ nr) (hnU : nU.toNat = nr) (hns : nr < USize.size) (hi : USize) (hhi : hi.toNat ≤ nl)
    (hst : ∀ j, (R.start (valid j) (hash (key j))).toNat ≤ nr) :
    ∀ (i : USize) (h : i < hi) (hi' : i.toNat < nl) (k : K) (s : USize) (_ : s.toNat ≤ nr) (hit : Bool)
      (li : Array (Fin nl)) (ri : Array E) (l : List (Fin nl × E)) (_ : Rep (li, ri) l),
      Rep (pairsGo R valid key hash same inj miss nU hn hi hhi i h k s hit li ri)
        (foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) (i.toNat + 1) hi.toNat
          (l ++ rowOut same inj miss ⟨i.toNat, hi'⟩ k hit (R.rows nr s.toNat))) := by
  intro i
  induction ei : nl - i.toNat using Nat.strongRecOn generalizing i with
  | _ m ihi =>
    intro h hi' k s
    induction es : s.toNat using Nat.strongRecOn generalizing s with
    | _ q ihs =>
      intro hs hit li ri l H
      subst es
      rw [pairsGo.eq_def]
      by_cases hr : nU - s < nU
      · have hr' : (nU - s).toNat < nr := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn
        have hlt := R.step_lt (nU - s) s (pos_of_sub_lt nU s hr)
        rw [rows_step R nU s hnU hns hs hr hr']
        simp only [hr, dite_true]
        split
        · rename_i hsm
          have := ihs _ hlt _ rfl (by omega) true _ _ _ (H.push ⟨i.toNat, hi'⟩ (inj ⟨(nU - s).toNat, hr'⟩))
          simpa [rowOut, hsm] using this
        · rename_i hsm
          have := ihs _ hlt _ rfl (by omega) hit _ _ _ H
          simpa [rowOut, hsm] using this
      · rw [rows_end R nU s hnU hs hr]
        have hih := USize.lt_iff_toNat_lt.mp h
        have hsucc := usize_toNat_succ i hi h
        -- avança para a linha seguinte
        have next : ∀ (li : Array (Fin nl)) (ri : Array E) (l : List (Fin nl × E)), Rep (li, ri) l →
            Rep (if hj : i + 1 < hi then
                pairsGo R valid key hash same inj miss nU hn hi hhi (i + 1) hj
                  (key ⟨(i + 1).toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) hhi⟩)
                  (R.start (valid ⟨(i + 1).toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) hhi⟩)
                    (hash (key ⟨(i + 1).toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) hhi⟩))) false li ri
              else (li, ri))
              (foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) (i.toNat + 1) hi.toNat l) := by
          intro li ri l H
          split
          · rename_i hj
            have hj1 := USize.lt_iff_toNat_lt.mp hj
            have hj' : (i + 1).toNat < nl := by omega
            rw [foldR_step _ _ _ _ (by omega) (by omega)]
            have := ihi (nl - (i + 1).toNat) (by omega) (i + 1) rfl hj hj' (key ⟨(i + 1).toNat, hj'⟩) _
              (hst ⟨(i + 1).toNat, hj'⟩) false li ri l H
            simp only [hsucc] at this ⊢
            exact this
          · rename_i hj
            have hj1 : ¬ (i + 1).toNat < hi.toNat := fun h => hj (USize.lt_iff_toNat_lt.mpr h)
            rw [foldR_stop _ _ _ _ (by omega)]; exact H
        simp only [hr, dite_false]
        cases miss with
        | none => simpa [rowOut] using next li ri l H
        | some e =>
          cases hit with
          | true => simpa [rowOut] using next li ri l H
          | false =>
            have := next _ _ _ (H.push ⟨i.toNat, hi'⟩ e)
            simpa [rowOut] using this

theorem pairsRange_spec (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (hr : nr < USize.size) (hl : nl < USize.size)
    (hst : ∀ j, (R.start (valid j) (hash (key j))).toNat ≤ nr) (lo hi : Nat) :
    Rep (pairsRange R valid key hash same inj miss hr hl lo hi)
      (foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) lo hi []) := by
  have hcap : foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) lo hi [] =
      foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) lo (min hi nl) [] := by
    by_cases h : hi ≤ nl
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), foldR_cap _ _ _ _ (by omega)]
  rw [hcap]
  unfold pairsRange
  simp only
  split
  · rename_i h
    have hhi : (USize.ofNat (min hi nl)).toNat = min hi nl := toNat_ofNat_lt (by omega)
    have hlo : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
    have := pairsGo_spec R valid key hash same inj miss (USize.ofNat nr) (Nat.le_of_eq (toNat_ofNat_lt hr)) (toNat_ofNat_lt hr) hr
      (USize.ofNat (min hi nl)) (by omega) hst (USize.ofNat lo) (USize.lt_iff_toNat_lt.mpr (by omega)) (by omega)
      (key ⟨lo, by omega⟩) _ (hst ⟨lo, by omega⟩) false (Array.emptyWithCapacity (min hi nl - lo))
      (Array.emptyWithCapacity (min hi nl - lo)) [] ⟨by simp, by simp⟩
    rw [foldR_step _ _ _ _ h (by omega)]
    simp only [hlo, hhi] at this
    exact this
  · rename_i h
    rw [foldR_stop _ _ _ _ (by omega)]; exact ⟨rfl, rfl⟩

theorem foldR_append_hom {α : Type} {n : Nat} (f : Fin n → List α) (lo hi : Nat) (acc : List α) :
    foldR (fun a i => a ++ f i) lo hi acc = acc ++ foldR (fun a i => a ++ f i) lo hi [] :=
  foldR_hom (· ++ ·) [] f (fun _ _ _ => List.append_assoc ..) (fun _ => rfl) (fun _ => List.append_nil _) lo hi acc

theorem foldl_append_flatMap {α β : Type} (f : α → List β) (l : List α) (acc : List β) :
    l.foldl (fun a i => a ++ f i) acc = acc ++ l.flatMap f := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp [ih, List.append_assoc]

theorem foldR_rep {nb : Nat} (g : Fin nb → Array (Fin nl) × Array E) (G : Fin nb → List (Fin nl × E))
    (h : ∀ b, Rep (g b) (G b)) (lo hi : Nat) (x : Array (Fin nl) × Array E) (l : List (Fin nl × E)) (H : Rep x l) :
    Rep (foldR (fun a b => (a.1 ++ (g b).1, a.2 ++ (g b).2)) lo hi x) (foldR (fun a b => a ++ G b) lo hi l) := by
  induction e : hi - lo generalizing lo x l with
  | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]; exact H
  | succ k ih =>
    by_cases hn : lo < nb
    · rw [foldR_step _ lo hi _ (by omega) hn, foldR_step _ lo hi _ (by omega) hn]
      refine ih (lo + 1) _ _ ?_ (by omega)
      obtain ⟨h1, h2⟩ := H; obtain ⟨h3, h4⟩ := h ⟨lo, hn⟩
      exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
    · rw [foldR_stop _ lo hi _ (by omega), foldR_stop _ lo hi _ (by omega)]; exact H

/-- Os pares do kernel, em termos das cadeias. -/
theorem pairs_chain (R : Right) (valid : Fin nl → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (hr : nr < USize.size) (hl : nl < USize.size)
    (hst : ∀ j, (R.start (valid j) (hash (key j))).toNat ≤ nr) (T : Nat) :
    Rep (pairs R valid key hash same inj miss hr hl T)
      ((List.finRange nl).flatMap (fullOut R valid key hash same inj miss)) := by
  have full : (List.finRange nl).flatMap (fullOut R valid key hash same inj miss) =
      foldR (fun acc j => acc ++ fullOut R valid key hash same inj miss j) 0 nl [] := by
    rw [foldR_full, foldl_append_flatMap]; rfl
  rw [full]
  unfold pairs
  split
  · exact pairsRange_spec R valid key hash same inj miss hr hl hst 0 nl
  · rw [parCombine_eq, ← foldR_blocks _ [] blockSize (nBlocks nl) (nBlocks_cover nl) (· ++ ·)
      (fun acc lo hi => (foldR_append_hom _ lo hi acc).symm)]
    exact foldR_rep _ _ (fun b => pairsRange_spec R valid key hash same inj miss hr hl hst _ _) _ _ _ _ ⟨rfl, rfl⟩

/-- O que o chamador garante sobre os dois lados do join. -/
structure Sides (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (hash : K → UInt64) (same : K → Fin nr → Bool) : Prop where
  small : nr < 2 ^ 32
  bytes : nr * 4 < USize.size
  /-- Chaves iguais têm o mesmo hash. -/
  hash_eq : ∀ k r, same k r = true → hashR r = hash k

theorem start_spec {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (h : nr < USize.size) (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size) (v : Bool) (k : K) :
    let R := build validR hashR M h
    (R.start v (hash k)).toNat ≤ nr ∧
      (R.rows nr (R.start v (hash k)).toNat).filter (same k) = if v then (List.finRange nr).filter (fun r => validR r && same k r) else [] := by
  cases v with
  | false => exact ⟨by simp [Right.start], by simp [Right.start, Right.rows, chainL_zero]⟩
  | true =>
    have hb := slot_lt M hM hMs (hash k)
    obtain ⟨h1, h2⟩ := build_rows validR hashR M hM hMs S.small S.bytes h _ hb
    have e : ((build validR hashR M h).start true (hash k)).toNat =
        hdF (build validR hashR M h).head (slot (USize.ofNat (M - 1)) (hash k)).toNat := by
      unfold Right.start hdF
      simp only [ite_true, toNat_toUSize32]
      congr 2
      exact (USize.toNat_inj.mp (toNat_ofNat_lt (USize.toNat_lt_size _))).symm
    simp only [e]
    refine ⟨h1, ?_⟩
    rw [h2, List.filter_filter]
    simp only [ite_true]
    apply List.filter_congr
    intro r _
    unfold inB
    cases hs : same k r with
    | false => simp
    | true => rw [S.hash_eq k r hs]; simp

/-- Linhas direitas que casam com a linha esquerda `i`. -/
def matchesOf (validL : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (same : K → Fin nr → Bool) (i : Fin nl) :
    List (Fin nr) :=
  if validL i then (List.finRange nr).filter (fun r => validR r && same (key i) r) else []

/-- **Pares do join**: para cada linha esquerda, em ordem, as linhas direitas que casam, em ordem
(ou `miss`, se não há nenhuma). Vale para todo número de tarefas. -/
theorem pairs_spec {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (validL : Fin nl → Bool) (key : Fin nl → K) (inj : Fin nr → E) (miss : Option E)
    (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size) (hr : nr < USize.size) (hl : nl < USize.size) (T : Nat) :
    Rep (pairs (build validR hashR M hr) validL key hash same inj miss hr hl T)
      ((List.finRange nl).flatMap fun i =>
        let ms := matchesOf validL key validR same i
        if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  have := pairs_chain (build validR hashR M hr) validL key hash same inj miss hr hl
    (fun j => (start_spec S hr M hM hMs (validL j) (key j)).1) T
  have e : fullOut (build validR hashR M hr) validL key hash same inj miss = fun i =>
        let ms := matchesOf validL key validR same i
        if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r) := by
    funext i
    have h2 := (start_spec S hr M hM hMs (validL i) (key i)).2
    unfold fullOut rowOut
    have ha : ∀ l : List (Fin nr), l.any (same (key i)) = !(l.filter (same (key i))).isEmpty := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => cases h : same (key i) a <;> simp [h, ih]
    rw [ha, h2]
    show _ = (let ms := matchesOf validL key validR same i; _)
    unfold matchesOf
    generalize (if validL i = true then _ else _ : List (Fin nr)) = ms
    cases ms <;> simp
  rw [← e]; exact this

/-- **Semi join**: a linha `i` tem par? -/
theorem anyGo_matches {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (validL : Fin nl → Bool) (key : Fin nl → K)
    (M : Nat) (hM : 0 < M) (hMs : M * 4 < USize.size) (hr : nr < USize.size) (i : Fin nl) :
    let R := build validR hashR M hr
    anyGo R (same (key i)) (USize.ofNat nr) (Nat.le_of_eq (toNat_ofNat_lt hr)) (R.start (validL i) (hash (key i))) =
      !(matchesOf validL key validR same i).isEmpty := by
  obtain ⟨h1, h2⟩ := start_spec S hr M hM hMs (validL i) (key i)
  simp only
  rw [anyGo_spec _ _ _ (toNat_ofNat_lt hr) _ hr _ h1]
  unfold matchesOf
  rw [← h2]
  generalize Right.rows _ _ _ = l
  induction l with
  | nil => rfl
  | cons a l ih => cases h : same (key i) a <;> simp [h, ih]

end

end Chain
end Tabulean
