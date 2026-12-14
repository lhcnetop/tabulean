import Tabulean.Api.GroupChain
import Tabulean.Api.Take

/-! # Partir as linhas pela chave

`partsOf cs` numera os grupos de linhas iguais de `cs`: duas linhas têm o mesmo número exatamente quando
são iguais (`Parts.For`). Quem numera é `GroupIdx.build`, em paralelo e sem prova. O resultado é
conferido numa passada, e é a conferência que sustenta o teorema:

* cada linha é igual à primeira linha do seu grupo;
* as primeiras linhas são todas diferentes (`firstRows`, que tem prova).

Se a conferência falhar, por exemplo numa colisão do hash de várias colunas, `partsOf` devolve `none` e
quem chama usa outro caminho. -/

set_option linter.deprecated false

namespace Tabulean

/-- Número do grupo de cada linha, de `0` a `ng - 1`. -/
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

/-- `q i` vale em todas as linhas? Em `T` tarefas. -/
@[specialize] def allRows (n : Nat) (q : Fin n → Bool) (T : Nat) : Bool :=
  parCombine (nBlocks n) (fun b => foldR (fun a i => a && q i) (b.val * blockSize) ((b.val + 1) * blockSize) true) (· && ·) true T

theorem allRows_spec {q : Fin n → Bool} {T : Nat} (h : allRows n q T = true) (i : Fin n) : q i = true := by
  unfold allRows at h
  rw [parCombine_eq, foldR_blocks _ true blockSize (nBlocks n) (nBlocks_cover n) (· && ·)
    (fun acc lo hi => (foldR_hom (· && ·) true q Bool.and_assoc Bool.true_and Bool.and_true lo hi acc).symm), foldR_full] at h
  have : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun a i => a && q i) a = true → ∀ i ∈ l, q i = true := by
    intro l
    induction l with
    | nil => intro _ _ i hi; cases hi
    | cons x l ih =>
      intro a ha i hi
      have hax : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun a i => a && q i) a = true → a = true := by
        intro l
        induction l with
        | nil => intro a h; exact h
        | cons y l ih => intro a h; exact (Bool.and_eq_true_iff.mp (ih _ h)).1
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (Bool.and_eq_true_iff.mp (hax l _ ha)).2
      · exact ih _ ha i hi
  exact this _ _ h i (List.mem_finRange i)

/-- Confere uma numeração: `first` tem uma linha de cada grupo. `same` só pode dizer sim a linhas iguais. -/
@[specialize] def check {κ : Schema} (cs : Cols κ n) (same : Fin n → Fin n → Bool) (gids : ByteArray)
    (first : Array (Fin n)) (T : Nat) : Option (Parts n) :=
  if hb : gids.size = n * Word.width UInt32 ∧ gids.size < USize.size then
    let gid : Buf UInt32 n := ⟨gids, hb.1, hb.2⟩
    if hs : first.size * 8 < USize.size ∧ first.size < 2 ^ 32 then
      if h : allRows n (fun i => let k := (gid.get i).toNat; if hk : k < first.size then same i first[k] else false) T = true then
        if (firstRows (cs.takeIx first rfl hs.1 1) hs.1 1).size == first.size then
          some { ng := first.size, small := hs.1, gid, lt := fun i => by
                  have := allRows_spec h i
                  simp only at this
                  split at this
                  · assumption
                  · cases this }
        else none
      else none
    else none
  else none

theorem check_spec {κ : Schema} {cs : Cols κ n} {same : Fin n → Fin n → Bool} (hsame : ∀ i j, same i j = true → (cs.row i == cs.row j) = true)
    {gids : ByteArray} {first : Array (Fin n)} {T : Nat} {p : Parts n} (e : check cs same gids first T = some p) :
    p.For cs := by
  unfold check at e
  split at e
  case isFalse => cases e
  rename_i hb
  simp only at e
  split at e
  case isFalse => cases e
  rename_i hs
  split at e
  case isFalse => cases e
  rename_i h
  split at e
  case isFalse => cases e
  rename_i hf
  cases e
  have hf := beq_iff_eq.mp hf
  -- cada linha é igual à primeira do seu grupo
  have H : ∀ i, ∃ hk : (Buf.get ⟨gids, hb.1, hb.2⟩ i : UInt32).toNat < first.size, (cs.row i == cs.row first[(Buf.get ⟨gids, hb.1, hb.2⟩ i : UInt32).toNat]) = true := by
    intro i
    have := allRows_spec h i
    split at this
    · rename_i hk; exact ⟨hk, hsame _ _ this⟩
    · cases this
  have symm : ∀ i j, (cs.row i == cs.row j) = true → (cs.row j == cs.row i) = true := fun i j => by
    simp only [cs.enc_spec, beq_iff_eq]; exact Eq.symm
  have trans : ∀ i j k, (cs.row i == cs.row j) = true → (cs.row j == cs.row k) = true → (cs.row i == cs.row k) = true := fun i j k => by
    simp only [cs.enc_spec, beq_iff_eq]; exact Eq.trans
  -- as primeiras são distintas
  have D : ∀ a b (ha : a < first.size) (hb : b < first.size), (cs.row first[a] == cs.row first[b]) = true → a = b := by
    rw [firstRows_eq _ _ hs.2] at hf
    have all : ∀ k : Fin first.size, Chain.isFirst (fun i j => (cs.takeIx first rfl hs.1 1).row i == (cs.takeIx first rfl hs.1 1).row j) k = true := by
      intro k
      rw [DataFrame.selIdx, ← Array.length_toList, Array.toList_filter] at hf
      have : ((Array.finRange first.size).toList.filter _).length = (Array.finRange first.size).toList.length := hf.trans (by simp)
      exact List.length_filter_eq_length_iff.mp this k (by simp [Array.finRange])
    have lt : ∀ a b (ha : a < first.size) (hb : b < first.size), (cs.row first[a] == cs.row first[b]) = true → ¬ a < b := by
      intro a b ha hb e hab
      have := (Chain.isFirst_iff _ _).mp (all ⟨b, hb⟩) ⟨a, ha⟩ hab
      simp only [Cols.row_takeIx] at this
      rw [e] at this; cases this
    intro a b ha hb e
    have h1 := lt a b ha hb e
    have h2 := lt b a hb ha (symm _ _ e)
    omega
  intro i j
  obtain ⟨hi, ei⟩ := H i
  obtain ⟨hj, ej⟩ := H j
  show ((Buf.get ⟨gids, hb.1, hb.2⟩ i : UInt32).toNat == (Buf.get ⟨gids, hb.1, hb.2⟩ j : UInt32).toNat) = _
  rw [Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro e
    simp only [e] at ei
    exact trans _ _ _ ei (symm _ _ ej)
  · intro e
    exact D _ _ hi hj (trans _ _ _ (trans _ _ _ (symm _ _ ei) e) ej)

end Parts

/-! ## Textos com os mesmos bytes -/

/-- `b` tem os mesmos `k` bytes a partir de `i` e de `j`? -/
def bytesEqGo (b : ByteArray) (i j k : Nat) : Bool :=
  match k with
  | 0 => true
  | k + 1 => if Utf8.byteAt b i == Utf8.byteAt b j then bytesEqGo b (i + 1) (j + 1) k else false

theorem bytesEqGo_spec {b : ByteArray} {i j k : Nat} (h : bytesEqGo b i j k = true) (m : Nat) (hm : m < k) :
    Utf8.byteAt b (i + m) = Utf8.byteAt b (j + m) := by
  induction k generalizing i j m with
  | zero => omega
  | succ k ih =>
    unfold bytesEqGo at h
    split at h
    · rename_i e
      cases m with
      | zero => exact beq_iff_eq.mp e
      | succ m => have := ih h m (by omega); rwa [Nat.add_right_comm, Nat.add_right_comm j] at this
    · cases h

/-- Os textos `i` e `j` têm os mesmos bytes? -/
def StrBuf.sameBytes {n : Nat} (s : StrBuf n) (i j : Fin n) : Bool :=
  match s.boxed with
  | some a => a.getD i.val "" == a.getD j.val ""
  | none =>
    let a := s.start i; let a' := s.stop i
    let b := s.start j; let b' := s.stop j
    a' ≤ s.data.size && b' ≤ s.data.size && a' - a == b' - b && bytesEqGo s.data a b (a' - a)

theorem StrBuf.load_of_sameBytes {n : Nat} {s : StrBuf n} {i j : Fin n} (h : s.sameBytes i j = true) : s.load i = s.load j := by
  unfold sameBytes at h
  unfold load
  split at h
  · rename_i a e; simp only [e]; exact beq_iff_eq.mp h
  · rename_i e
    simp only [e]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    unfold loadArrow
    rw [Utf8.decode_extract s.data (s.start i), Utf8.decode_extract s.data (s.start j)]
    have : s.data.extract (s.start i) (s.stop i) = s.data.extract (s.start j) (s.stop j) := by
      apply ByteArray.ext_getElem
      · simp only [ByteArray.size_extract]; omega
      · intro m hm hm'
        simp only [ByteArray.size_extract] at hm hm'
        have := bytesEqGo_spec h4 m (by omega)
        unfold Utf8.byteAt at this
        rw [dif_pos (by omega), dif_pos (by omega)] at this
        simpa only [ByteArray.getElem_extract] using this
    rw [this]

/-! ## A numeração -/

/-- Linhas iguais, por coluna: texto pelos bytes, o resto pelo código. Pode negar linhas iguais. -/
def Column.same {t : DType} {n : Nat} (c : Column t n) (i j : Fin n) : Bool :=
  match t, c with
  | .utf8, c => if c.validAt i then c.validAt j && StrBuf.sameBytes c.data i j else !c.validAt j
  | _, c => c.eqRow i j

theorem Column.same_spec {t : DType} {n : Nat} {c : Column t n} {i j : Fin n} (h : c.same i j = true) : (c.get i == c.get j) = true := by
  cases t with
  | utf8 =>
    unfold same at h
    simp only at h
    rw [Column.get_eq_validAt, Column.get_eq_validAt]
    cases hi : c.validAt i <;> cases hj : c.validAt j <;> simp only [hi, hj] at h ⊢
    · rfl
    · cases h
    · cases h
    · exact beq_iff_eq.mpr (congrArg some (StrBuf.load_of_sameBytes (by simpa using h)))
  | _ => exact (c.eqRow_eq i j).symm.trans h

def Cols.same : {κ : Schema} → {n : Nat} → Cols κ n → Fin n → Fin n → Bool
  | [], _, .nil, _, _ => true
  | _ :: _, _, .cons _ c rest, i, j => c.same i j && rest.same i j

theorem Cols.same_spec {κ : Schema} {n : Nat} {cs : Cols κ n} {i j : Fin n} (h : cs.same i j = true) : (cs.row i == cs.row j) = true := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    show (c.get i == c.get j && (rest.row i == rest.row j)) = true
    rw [Column.same_spec h1, ih h2]; rfl

namespace Parts
variable {n : Nat}

@[inline] def firsts (g : GroupIdx n) : Array (Fin n) := Array.ofFn g.firstRow

/-- Por uma coluna de largura fixa: o código é a chave, e decide a igualdade. -/
def ofFixed {nm : String} {t : DType} (c : Column t n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) : Option (Parts n) :=
  let b := c.codes h
  match c.valid with
  | none =>
    let g := GroupIdx.build (fun i => b.get i) (fun _ => true) T h32
    check (.cons nm c .nil) (fun i j => b.get i == b.get j) g.gids (firsts g) T
  | some v =>
    let g := GroupIdx.build (fun i => b.get i) (fun i => v.get i) T h32
    check (.cons nm c .nil) (fun i j => if v.get i then v.get j && b.get i == b.get j else !v.get j) g.gids (firsts g) T

theorem ofFixed_spec {nm : String} {t : DType} (ht : t ≠ .utf8) {c : Column t n} {h : n * 8 < USize.size} {h32 : n < 2 ^ 32} {T : Nat}
    {p : Parts n} (e : ofFixed (nm := nm) c h h32 T = some p) : p.For (.cons nm c .nil) := by
  have hr : ∀ i j, ((Cols.cons nm c .nil).row i == (Cols.cons nm c .nil).row j) = (c.get i == c.get j) := fun i j => by
    show (c.get i == c.get j && true) = _; exact Bool.and_true _
  have hcode : ∀ i j, ((c.codes h).get i == (c.codes h).get j) = (t.load c.data i == t.load c.data j) := fun i j => by
    rw [c.get_codes, c.get_codes, t.code_eq ht]
  unfold ofFixed at e
  obtain ⟨d, v⟩ := c
  cases v with
  | none =>
    refine check_spec (fun i j hs => ?_) e
    rw [hr, ← hs]; exact (hcode i j).symm
  | some v =>
    refine check_spec (fun i j hs => ?_) e
    have he : ∀ (a b : Bool) (x y : t.Val), ((if a = true then some x else none) == (if b = true then some y else none))
        = (if a = true then b && x == y else !b) := fun a b _ _ => by cases a <;> cases b <;> rfl
    rw [hr, Column.get_eq_validAt, Column.get_eq_validAt, he]
    simp only [hcode] at hs
    exact hs

/-- Por colunas quaisquer: a chave é um hash, e as linhas são comparadas valor a valor. -/
def ofHash {κ : Schema} (cs : Cols κ n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) : Option (Parts n) :=
  let a := cs.mixCodes h (Buf.ofFn n (fun _ => 0) h)
  let g := GroupIdx.build (fun i => a.get i) (fun _ => true) T h32
  check cs (fun i j => cs.same i j) g.gids (firsts g) T

end Parts

/-- Numera os grupos de linhas iguais, com até `T` tarefas. `none` se a conferência falhar. -/
def partsOf {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) : Option (Parts n) :=
  if h32 : n < 2 ^ 32 then
    let T := if n < GroupBy.minParRows then 1 else T
    match cs with
    | .nil => Parts.check .nil (fun _ _ => true) (ByteArray.replicate (n * 4) 0) (if hn : 0 < n then #[⟨0, hn⟩] else #[]) 1
    | .cons (t := t) nm c .nil => if t = .utf8 then Parts.ofHash (.cons nm c .nil) h h32 T else Parts.ofFixed (nm := nm) c h h32 T
    | cs => Parts.ofHash cs h h32 T
  else none

/-- **A numeração separa as linhas pela chave.** -/
theorem partsOf_spec {κ : Schema} {n : Nat} {cs : Cols κ n} {h : n * 8 < USize.size} {T : Nat} {p : Parts n}
    (e : partsOf cs h T = some p) : p.For cs := by
  have hh : ∀ {h32 T}, Parts.ofHash cs h h32 T = some p → p.For cs := fun e => Parts.check_spec (fun _ _ => Cols.same_spec) e
  unfold partsOf at e
  split at e
  case isFalse => cases e
  cases cs with
  | nil => exact Parts.check_spec (fun _ _ _ => rfl) e
  | cons nm c rest =>
    cases rest with
    | nil =>
      simp only at e
      split at e
      · exact hh e
      · rename_i ht; exact Parts.ofFixed_spec ht e
    | cons nm' c' rest => exact hh e

end Tabulean
