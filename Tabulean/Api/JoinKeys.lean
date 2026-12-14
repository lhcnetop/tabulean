import Tabulean.Api.Agg
import Tabulean.Api.GroupChain

/-! # As chaves de um join

Os joins aceitam `on := "id"` ou `on := ["a", "b"]`, como no polars, e `on := leftRight "a" "k"` se os nomes
mudam de um lado para o outro. `JoinOn σ τ on`
diz que linhas casam (`rel`) e como achar os pares por hash; `DropOn τ on τ₁` tira as chaves do lado direito.

* **Uma chave** (`JoinOn.one`): a tabela de `Api/GroupChain.lean`.
* **Várias** (`JoinOn.many`): a mesma tabela (`Compute/Chain.lean`), com o hash das chaves e a comparação
  coluna a coluna. Números, datas e `bool` são comparados por códigos de 64 bits, e texto, pelas strings.
  Uma colisão de hash custa uma comparação, nunca o resultado. Uma linha com nulo em alguma chave não casa.

Cada instância traz a prova de que os pares são os da definição. -/

namespace Tabulean

/-! ## Os pares, sobre colunas -/

namespace JoinKeys
variable {nl nr : Nat}

/-- Uma coluna-chave nos dois lados: códigos que decidem a igualdade, ou textos. -/
inductive Pair (nl nr : Nat) where
  | code (a : Buf UInt64 nl) (b : Buf UInt64 nr)
  | text (a : StrBuf nl) (b : StrBuf nr)

namespace Pair

@[inline] def eq (p : Pair nl nr) (i : Fin nl) (r : Fin nr) : Bool :=
  match p with
  | code a b => b.get r == a.get i
  | text a b => b.load r == a.load i

def left (p : Pair nl nr) (h : nl * 8 < USize.size) : Buf UInt64 nl :=
  match p with
  | code a _ => a
  | text a _ => Buf.ofFn nl (fun i => (a.load i).hash) h

def right (p : Pair nl nr) (h : nr * 8 < USize.size) : Buf UInt64 nr :=
  match p with
  | code _ b => b
  | text _ b => Buf.ofFn nr (fun i => (b.load i).hash) h

theorem codes_eq (p : Pair nl nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (i : Fin nl) (r : Fin nr)
    (h : p.eq i r = true) : (p.right hr).get r = (p.left hl).get i := by
  cases p with
  | code a b => exact beq_iff_eq.mp h
  | text a b =>
    have : b.load r = a.load i := beq_iff_eq.mp h
    simp only [left, right, Buf.get_ofFn, this]

end Pair

/-- Junta mais uma coluna ao hash. -/
def mixBuf {n : Nat} (a b : Buf UInt64 n) (h : n * 8 < USize.size) : Buf UInt64 n :=
  Buf.ofFn n (fun i => Chain.mix (a.get i) + b.get i) h

def hashL (h : nl * 8 < USize.size) (a : Buf UInt64 nl) (ps : List (Pair nl nr)) : Buf UInt64 nl :=
  ps.foldl (fun a p => mixBuf a (p.left h) h) a
def hashR (h : nr * 8 < USize.size) (a : Buf UInt64 nr) (ps : List (Pair nl nr)) : Buf UInt64 nr :=
  ps.foldl (fun a p => mixBuf a (p.right h) h) a

theorem hash_congr (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (i : Fin nl) (r : Fin nr) (ps : List (Pair nl nr))
    (a : Buf UInt64 nl) (b : Buf UInt64 nr) (hab : b.get r = a.get i) (h : ps.all (·.eq i r) = true) :
    (hashR hr b ps).get r = (hashL hl a ps).get i := by
  induction ps generalizing a b with
  | nil => exact hab
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    refine ih _ _ ?_ h.2
    simp only [mixBuf, Buf.get_ofFn, hab, p.codes_eq hl hr i r h.1]

/-- `ha`, `hb` e `eq` decidem a igualdade das chaves `ps`, e linhas iguais têm o mesmo hash. -/
structure Sound (ps : List (Pair nl nr)) (ha : Fin nl → UInt64) (hb : Fin nr → UInt64) (eq : Fin nl → Fin nr → Bool) : Prop where
  hash : ∀ i r, eq i r = true → hb r = ha i
  eq_all : ∀ i r, eq i r = ps.all (·.eq i r)

/-- Dá a `f` o hash dos dois lados e a igualdade das chaves. Duas chaves, e três sem texto, têm laço próprio: nele
o hash da esquerda sai dentro das tarefas e a comparação não passa por listas, cujos contadores de referência
anulariam o paralelismo. `f` deve ser a aplicação de uma função `@[specialize]`. -/
@[inline] def withEq {β : Type} (p : Pair nl nr) (ps : List (Pair nl nr)) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (f : (Fin nl → UInt64) → (Fin nr → UInt64) → (Fin nl → Fin nr → Bool) → β) : β :=
  match p, ps with
  | .code a b, [.code c d] =>
    f (fun i => Chain.mix (a.get i) + c.get i) (fun r => Chain.mix (b.get r) + d.get r)
      (fun i r => b.get r == a.get i && d.get r == c.get i)
  | .code a b, [.text c d] =>
    f (fun i => Chain.mix (a.get i) + (c.load i).hash) (fun r => Chain.mix (b.get r) + (d.load r).hash)
      (fun i r => b.get r == a.get i && d.load r == c.load i)
  | .text c d, [.code a b] =>
    f (fun i => Chain.mix (a.get i) + (c.load i).hash) (fun r => Chain.mix (b.get r) + (d.load r).hash)
      (fun i r => b.get r == a.get i && d.load r == c.load i)
  | .text a b, [.text c d] =>
    f (fun i => Chain.mix (a.load i).hash + (c.load i).hash) (fun r => Chain.mix (b.load r).hash + (d.load r).hash)
      (fun i r => b.load r == a.load i && d.load r == c.load i)
  | .code a b, [.code c d, .code e g] =>
    f (fun i => Chain.mix (Chain.mix (a.get i) + c.get i) + e.get i) (fun r => Chain.mix (Chain.mix (b.get r) + d.get r) + g.get r)
      (fun i r => b.get r == a.get i && (d.get r == c.get i && g.get r == e.get i))
  | p, ps =>
    let a := hashL hl (p.left hl) ps
    let b := hashR hr (p.right hr) ps
    f (fun i => a.get i) (fun r => b.get r) (fun i r => b.get r == a.get i && (p.eq i r && ps.all (·.eq i r)))

theorem withEq_spec {β : Type} (p : Pair nl nr) (ps : List (Pair nl nr)) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (f : (Fin nl → UInt64) → (Fin nr → UInt64) → (Fin nl → Fin nr → Bool) → β) :
    ∃ ha hb eq, Sound (p :: ps) ha hb eq ∧ withEq p ps hl hr f = f ha hb eq := by
  unfold withEq
  split
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2]
    · simp [Pair.eq]
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2]
    · simp [Pair.eq]
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2]
    · simp [Pair.eq, Bool.and_comm]
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2]
    · simp [Pair.eq]
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2.1, h.2.2]
    · simp [Pair.eq]
  · refine ⟨_, _, _, ⟨fun i r h => ?_, fun i r => ?_⟩, rfl⟩
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    · show _ = (p.eq i r && ps.all (·.eq i r))
      cases e : (p.eq i r && ps.all (·.eq i r)) with
      | false => simp
      | true =>
        rw [Bool.and_eq_true] at e
        rw [hash_congr hl hr i r ps _ _ (Pair.codes_eq p hl hr i r e.1) e.2]; simp

/-- Linhas sem nulo em nenhuma coluna; `none` se não há nulos. -/
def nonNull {n : Nat} (h : n * 8 < USize.size) : {κ : Schema} → Cols κ n → Option (Bitmap n)
  | [], .nil => none
  | _ :: _, .cons _ c rest => match c.valid, nonNull h rest with
    | none, v => v
    | v, none => v
    | some a, some b => some (Bitmap.ofFn n (fun i => a.get i && b.get i) h)

theorem nonNull_eq {n : Nat} (h : n * 8 < USize.size) {κ : Schema} (cs : Cols κ n) (i : Fin n) :
    validOf (nonNull h cs) i = cs.noNullsAt i := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    show _ = (c.validAt i && rest.noNullsAt i)
    rw [← ih h, ← validOf_eq, nonNull]
    cases c.valid <;> cases nonNull h rest <;> simp [validOf]

/-- As colunas-chave aos pares. -/
def pairOf {t : DType} (cl : Column t nl) (cr : Column t nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) : Pair nl nr :=
  if ht : t = .utf8 then .text (ht ▸ cl.data : DType.Store .utf8 nl) (ht ▸ cr.data : DType.Store .utf8 nr)
  else .code (cl.codes hl) (cr.codes hr)

theorem pairOf_eq {t : DType} (cl : Column t nl) (cr : Column t nr) (hl hr) (i : Fin nl) (r : Fin nr) :
    (pairOf cl cr hl hr).eq i r = (t.load cr.data r == t.load cl.data i) := by
  unfold pairOf
  split
  · rename_i ht; subst ht; rfl
  · rename_i ht
    show ((cr.codes hr).get r == (cl.codes hl).get i) = _
    rw [Column.get_codes, Column.get_codes, t.code_eq ht]

def pairsOf (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) : {κ : Schema} → Cols κ nl → Cols κ nr → List (Pair nl nr)
  | [], .nil, .nil => []
  | _ :: _, .cons _ c cs, .cons _ d ds => pairOf c d hl hr :: pairsOf hl hr cs ds

theorem pairsOf_eq (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) {κ : Schema} (cl : Cols κ nl) (cr : Cols κ nr)
    (i : Fin nl) (r : Fin nr) (h1 : cl.noNullsAt i = true) (h2 : cr.noNullsAt r = true) :
    (pairsOf hl hr cl cr).all (·.eq i r) = (cr.row r == cl.row i) := by
  induction κ with
  | nil => cases cl; cases cr; rfl
  | cons p κ ih =>
    cases cl with | cons nm c cs =>
    cases cr with | cons nm' d ds =>
    have h1 : (c.validAt i && cs.noNullsAt i) = true := h1
    have h2 : (d.validAt r && ds.noNullsAt r) = true := h2
    rw [Bool.and_eq_true] at h1 h2
    show ((pairOf c d hl hr).eq i r && (pairsOf hl hr cs ds).all (·.eq i r)) = (d.get r == c.get i && (ds.row r == cs.row i))
    rw [ih cs ds h1.2 h2.2, pairOf_eq, Column.get_eq_validAt, Column.get_eq_validAt, h1.1, h2.1]
    rfl

/-- As linhas `r` e `l` casam: chaves iguais e nenhuma nula. -/
def rel {κ : Schema} (l r : Row κ) : Bool := l.noNulls && (r == l)

theorem noNulls_congr {κ : Schema} (l r : Row κ) (h : (r == l) = true) : r.noNulls = l.noNulls := by
  induction κ with
  | nil => rfl
  | cons p κ ih =>
    obtain ⟨nm, t⟩ := p
    have h : (r.1 == l.1 && (r.2 == l.2)) = true := h
    rw [Bool.and_eq_true] at h
    show (r.1.isSome && Row.noNulls r.2) = (l.1.isSome && Row.noNulls l.2)
    rw [ih _ _ h.2]
    have := h.1
    revert this
    cases r.1 <;> cases l.1 <;> intro this <;> first | rfl | exact Bool.noConfusion this

section Run
variable {κ : Schema} {k : String} {t : DType}

/-- Chama `f` com o que a tabela precisa: validade, hash e igualdade dos dois lados. -/
@[inline] def withKeys {β : Type} (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (f : Option (Bitmap nl) → Option (Bitmap nr) → (Fin nl → UInt64) → (Fin nr → UInt64) → (Fin nl → Fin nr → Bool) → β) : β :=
  match cl, cr with
  | .cons _ c cs, .cons _ d ds =>
    withEq (pairOf c d hl hr) (pairsOf hl hr cs ds) hl hr (f (nonNull hl (.cons k c cs)) (nonNull hr (.cons k d ds)))

/-- O que `withKeys` garante. -/
structure Keys (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (vl : Option (Bitmap nl)) (vr : Option (Bitmap nr))
    (ha : Fin nl → UInt64) (hb : Fin nr → UInt64) (eq : Fin nl → Fin nr → Bool) : Prop where
  hash : ∀ i r, eq i r = true → hb r = ha i
  matches_ : ∀ i, Chain.matchesOf (validOf vl) (fun i => i) (validOf vr) eq i =
    (List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)

theorem withKeys_spec {β : Type} (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (f : Option (Bitmap nl) → Option (Bitmap nr) → (Fin nl → UInt64) → (Fin nr → UInt64) → (Fin nl → Fin nr → Bool) → β) :
    ∃ vl vr ha hb eq, Keys cl cr vl vr ha hb eq ∧ withKeys cl cr hl hr f = f vl vr ha hb eq := by
  cases cl with | cons _ c cs =>
  cases cr with | cons _ d ds =>
  obtain ⟨ha, hb, eq, K, e⟩ := withEq_spec (pairOf c d hl hr) (pairsOf hl hr cs ds) hl hr
    (f (nonNull hl (.cons k c cs)) (nonNull hr (.cons k d ds)))
  refine ⟨nonNull hl (.cons k c cs), nonNull hr (.cons k d ds), ha, hb, eq, ⟨K.hash, fun i => ?_⟩, e⟩
  unfold Chain.matchesOf
  rw [nonNull_eq]
  unfold rel
  rw [← Cols.noNullsAt_eq]
  cases hi : (Cols.cons k c cs).noNullsAt i with
  | false => simp
  | true =>
    simp only [ite_true, Bool.true_and]
    apply List.filter_congr
    intro r _
    rw [nonNull_eq]
    cases h2 : (Cols.cons k d ds).noNullsAt r with
    | false =>
      rw [Bool.false_and]
      refine (Bool.eq_false_iff.mpr fun e => ?_).symm
      have := noNulls_congr _ _ e
      rw [← Cols.noNullsAt_eq, ← Cols.noNullsAt_eq, hi, h2] at this; cases this
    | true => rw [Bool.true_and, ← pairsOf_eq hl hr _ _ i r hi h2, K.eq_all]; rfl

@[specialize] def pairsRun {E : Type} (inj : Fin nr → E) (miss : Option E) (hl : nl < USize.size) (hr : nr < USize.size) (T : Nat)
    (vl : Option (Bitmap nl)) (vr : Option (Bitmap nr)) (ha : Fin nl → UInt64) (hb : Fin nr → UInt64) (eq : Fin nl → Fin nr → Bool) :
    Array (Fin nl) × Array E :=
  let R := Chain.build (validOf vr) hb (Chain.buckets nr) hr
  Chain.pairs R (validOf vl) (fun i => i) ha eq inj miss hr hl T

/-- Pares `(linha esquerda, linha direita)`, como `joinPairsOf`. -/
@[specialize] def pairs {E : Type} (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E) (miss : Option E)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  withKeys cl cr hl hr (pairsRun inj miss (by omega) (by omega) T)

theorem pairs_spec {E : Type} (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E) (miss : Option E)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    Chain.Rep (pairs cl cr inj miss hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)
      if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  unfold pairs
  obtain ⟨vl, vr, ha, hb, eq, K, e⟩ := withKeys_spec cl cr hl hr (pairsRun inj miss (by omega) (by omega) T)
  rw [e]
  have S : Chain.Sides (validOf vr) hb ha eq := ⟨hr32, by omega, K.hash⟩
  have := Chain.pairs_spec S (validOf vl) (fun i => i) inj miss (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) (by omega) T
  simp only [K.matches_] at this
  exact this

@[specialize] def idxRun (keep : Bool) (hr : nr < USize.size) (T : Nat)
    (vl : Option (Bitmap nl)) (vr : Option (Bitmap nr)) (ha : Fin nl → UInt64) (hb : Fin nr → UInt64) (eq : Fin nl → Fin nr → Bool) :
    Array (Fin nl) :=
  let R := Chain.build (validOf vr) hb (Chain.buckets nr) hr
  let nU := USize.ofNat nr
  DataFrame.selIdxT nl (fun i =>
    Chain.anyGo R (fun r => eq i r) nU (Nat.le_of_eq (toNat_ofNat_lt hr)) (R.start (validOf vl i) (ha i)) == keep) T

@[specialize] def lookRun (hl : nl * 8 < USize.size) (hr : nr < USize.size) (all : Bool) (T : Nat)
    (vl : Option (Bitmap nl)) (vr : Option (Bitmap nr)) (ha : Fin nl → UInt64) (hb : Fin nr → UInt64) (eq : Fin nl → Fin nr → Bool) :
    Option (Buf UInt32 nl) :=
  let R := Chain.build (validOf vr) hb (Chain.buckets nr) hr
  Chain.look? R (validOf vl) (fun i => i) ha eq hr hl all T

/-- O par de cada linha esquerda, como `lookOf?`. -/
def look? (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (all : Bool) (T : Nat) :
    Option (Buf UInt32 nl) :=
  withKeys cl cr hl hr (lookRun hl (by omega) all T)

theorem look?_spec (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (all : Bool) (T : Nat) (hr32 : nr < 2 ^ 32 - 1) {b : Buf UInt32 nl} (h : look? cl cr hl hr all T = some b) (i : Fin nl) :
    ((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)) = Chain.rowsOf nr (b.get i) := by
  unfold look? at h
  obtain ⟨vl, vr, ha, hb, eq, K, e⟩ := withKeys_spec cl cr hl hr (lookRun hl (by omega) all T)
  rw [e] at h
  have S : Chain.Sides (validOf vr) hb ha eq := ⟨by omega, by omega, K.hash⟩
  have := Chain.look?_spec S hr32 (validOf vl) (fun i => i) (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) hl all T h i
  rwa [K.matches_] at this

/-- Linhas com par (`keep = true`) ou sem par, como `matchIdx`. -/
def idx (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) :=
  withKeys cl cr hl hr (idxRun keep (by omega) T)

theorem idx_eq (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (keep : Bool)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    idx cl cr keep hl hr T = DataFrame.selIdx nl fun i =>
      (!((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)).isEmpty) == keep := by
  unfold idx
  obtain ⟨vl, vr, ha, hb, eq, K, e⟩ := withKeys_spec cl cr hl hr (idxRun keep (by omega) T)
  rw [e]
  have S : Chain.Sides (validOf vr) hb ha eq := ⟨hr32, by omega, K.hash⟩
  unfold idxRun
  simp only [DataFrame.selIdxT_eq]
  congr 1; funext i
  have := Chain.anyGo_matches S (validOf vl) (fun i => i) (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) i
  simp only [K.matches_] at this
  exact congrArg (· == keep) this

end Run
end JoinKeys

/-! ## As classes -/

/-- Chaves com nomes diferentes nos dois lados, o `left_on`/`right_on` do polars:
`df.join other (leftRight (leftOn := "a") (rightOn := "k"))`. Os dois são nomes, ou duas listas de mesmo tamanho. -/
structure LeftRight (K₁ K₂ : Type) where
  leftRight ::
  leftOn : K₁
  rightOn : K₂

export LeftRight (leftRight)

/-- `on` é uma chave de join entre `σ` e `τ`: um nome, uma lista de nomes, ou `leftRight`. -/
class JoinOn (σ τ : Schema) {K : Type} (on : K) where
  /-- As duas linhas casam? -/
  rel : Row σ → Row τ → Bool
  /-- Pares de linhas, e o inner join. -/
  inner : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl) × Array (Fin nr)
  inner_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (T : Nat), nr < 2 ^ 32 →
    Chain.Rep (inner cl cr hl hr T) ((List.finRange nl).flatMap fun i =>
      ((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)).map fun r => (i, r))
  /-- Como `inner`, e a linha sem par sai com `nr`. -/
  left : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl) × Array Nat
  left_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (T : Nat), nr < 2 ^ 32 →
    Chain.Rep (left cl cr hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)
      if ms.isEmpty then [(i, nr)] else ms.map fun r => (i, r.val))
  /-- O par de cada linha da esquerda (`Compute/ChainOne.lean`), se nenhuma tiver mais de um. `true`: também desiste
  se alguma da amostra não tiver par. -/
  one? : {nl nr : Nat} → Cols σ nl → Cols τ nr → nl * 8 < USize.size → nr * 8 < USize.size → Bool → Nat → Option (Buf UInt32 nl) :=
    fun _ _ _ _ _ _ => none
  one?_spec : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (hl hr) (all : Bool) (T : Nat), nr < 2 ^ 32 - 1 → ∀ {b}, one? cl cr hl hr all T = some b →
    ∀ i, ((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)) = Chain.rowsOf nr (b.get i) := by
      intros; contradiction
  /-- Linhas da esquerda com par (`true`) ou sem. -/
  idx : {nl nr : Nat} → Cols σ nl → Cols τ nr → Bool → nl * 8 < USize.size → nr * 8 < USize.size → Nat → Array (Fin nl)
  idx_eq : ∀ {nl nr : Nat} (cl : Cols σ nl) (cr : Cols τ nr) (keep : Bool) (hl hr) (T : Nat), nr < 2 ^ 32 →
    idx cl cr keep hl hr T = DataFrame.selIdx nl fun i =>
      (!((List.finRange nr).filter fun r => rel (cl.row i) (cr.row r)).isEmpty) == keep

/-- Sem par, o inner join não escreve nada. -/
theorem flatMap_miss_none {nl : Nat} {E : Type} {ms : Fin nl → List E} :
    ((List.finRange nl).flatMap fun i => if (ms i).isEmpty then (none : Option E).toList.map (fun e => (i, e)) else (ms i).map fun r => (i, r)) =
      (List.finRange nl).flatMap fun i => (ms i).map fun r => (i, r) := by
  congr 1; funext i
  cases ms i <;> simp

/-- Uma chave casa se os dois valores são iguais e não nulos. -/
def relOne {σ τ : Schema} {t : DType} (ixl : Idx σ t) (ixr : Idx τ t) (l : Row σ) (r : Row τ) : Bool :=
  match l.getIdx ixl with
  | none => false
  | some k => r.getIdx ixr == some k

theorem matchRows_eq_rel {σ τ : Schema} {t : DType} {nl nr : Nat} (ixl : Idx σ t) (ixr : Idx τ t) (cl : Cols σ nl) (cr : Cols τ nr) (i : Fin nl) :
    matchRows (cl.getIdx ixl) (cr.getIdx ixr) i = (List.finRange nr).filter fun r => relOne ixl ixr (cl.row i) (cr.row r) := by
  unfold matchRows relOne
  rw [Cols.row_getIdx]
  cases (cl.getIdx ixl).get i with
  | none => simp
  | some k => simp only [Cols.row_getIdx]

/-- A execução com uma chave: a coluna `a` da esquerda e a `b` da direita. -/
@[reducible] def JoinOn.ofOne {σ τ : Schema} {K : Type} (on : K) {a b : String} {t : DType} (hl : HasIdx σ a t) (hr : HasIdx τ b t) :
    JoinOn σ τ on where
  rel := relOne hl.idx hr.idx
  inner cl cr h h' T := joinPairsOf (cl.getIdx hl.idx) (cr.getIdx hr.idx) (fun r => r) none h h' T
  inner_spec cl cr h h' T h32 := by
    have := joinPairsOf_spec (cl.getIdx hl.idx) (cr.getIdx hr.idx) (fun r => r) none h h' h32 T
    simp only [matchRows_eq_rel] at this
    rw [flatMap_miss_none] at this
    exact this
  left {_ nr} cl cr h h' T := joinPairsOf (cl.getIdx hl.idx) (cr.getIdx hr.idx) (fun r => r.val) (some nr) h h' T
  left_spec {_ nr} cl cr h h' T h32 := by
    have := joinPairsOf_spec (cl.getIdx hl.idx) (cr.getIdx hr.idx) (fun r => r.val) (some nr) h h' h32 T
    simp only [matchRows_eq_rel] at this
    exact this
  one? cl cr h h' all T := lookOf? (cl.getIdx hl.idx) (cr.getIdx hr.idx) h h' all T
  one?_spec cl cr h h' all T h32 b e i := by rw [← matchRows_eq_rel]; exact lookOf?_spec _ _ h h' h32 all T e i
  idx cl cr keep h h' T := matchIdx (cl.getIdx hl.idx) (cr.getIdx hr.idx) keep h h' T
  idx_eq cl cr keep h h' T h32 := by
    rw [matchIdx_eq _ _ _ _ _ h32]; simp only [matchRows_eq_rel]

instance JoinOn.one {σ τ : Schema} {on : String} {t : DType} [hl : HasIdx σ on t] [hr : HasIdx τ on t] : JoinOn σ τ on :=
  .ofOne on hl hr

instance JoinOn.oneLR {σ τ : Schema} {a b : String} {t : DType} [hl : HasIdx σ a t] [hr : HasIdx τ b t] :
    JoinOn σ τ (leftRight a b) := .ofOne _ hl hr

/-- A execução com várias chaves: as colunas `as` da esquerda e `bs` da direita. -/
@[reducible] def JoinOn.ofMany {σ τ κ : Schema} {K : Type} (on : K) {as bs : List String} {k : String} {t : DType}
    (L : Project σ as ((k, t) :: κ)) (R : Project τ bs ((k, t) :: κ)) : JoinOn σ τ on where
  rel l r := JoinKeys.rel (L.row l) (R.row r)
  inner cl cr h h' T := JoinKeys.pairs (L.cols cl) (R.cols cr) (fun r => r) none h h' T
  inner_spec cl cr h h' T h32 := by
    have := JoinKeys.pairs_spec (L.cols cl) (R.cols cr) (fun r => r) none h h' h32 T
    simp only [L.row_cols, R.row_cols] at this
    rw [flatMap_miss_none] at this
    exact this
  left {_ nr} cl cr h h' T := JoinKeys.pairs (L.cols cl) (R.cols cr) (fun r => r.val) (some nr) h h' T
  left_spec {_ nr} cl cr h h' T h32 := by
    have := JoinKeys.pairs_spec (L.cols cl) (R.cols cr) (fun r => r.val) (some nr) h h' h32 T
    simp only [L.row_cols, R.row_cols] at this
    exact this
  one? cl cr h h' all T := JoinKeys.look? (L.cols cl) (R.cols cr) h h' all T
  one?_spec cl cr h h' all T h32 b e i := by simp only [← L.row_cols, ← R.row_cols]; exact JoinKeys.look?_spec _ _ h h' all T h32 e i
  idx cl cr keep h h' T := JoinKeys.idx (L.cols cl) (R.cols cr) keep h h' T
  idx_eq cl cr keep h h' T h32 := by
    rw [JoinKeys.idx_eq _ _ _ _ _ h32]; simp only [L.row_cols, R.row_cols]

instance JoinOn.many {σ τ κ : Schema} {k : String} {ks : List String} {t : DType} [L : Project σ (k :: ks) ((k, t) :: κ)]
    [R : Project τ (k :: ks) ((k, t) :: κ)] : JoinOn σ τ (k :: ks) := .ofMany _ L R

/-- `κ` e `κ'` têm os mesmos tipos, na mesma ordem; os nomes podem mudar. -/
class SameTypes (κ κ' : Schema) where
  cols : {n : Nat} → Cols κ n → Cols κ' n
  row : Row κ → Row κ'
  row_cols : ∀ {n : Nat} (cs : Cols κ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance SameTypes.nil : SameTypes [] [] := ⟨id, id, fun _ _ => rfl⟩
instance SameTypes.cons {a b : String} {t : DType} {κ κ' : Schema} [S : SameTypes κ κ'] : SameTypes ((a, t) :: κ) ((b, t) :: κ') where
  cols := fun | .cons _ c rest => .cons b c (S.cols rest)
  row r := (r.1, S.row r.2)
  row_cols cs i := by cases cs with | cons _ c rest => exact congrArg (Prod.mk _) (S.row_cols rest i)

instance JoinOn.manyLR {σ τ κ κ' : Schema} {a : String} {as bs : List String} {t : DType} [L : Project σ (a :: as) ((a, t) :: κ)]
    [R : Project τ bs κ'] [S : SameTypes κ' ((a, t) :: κ)] : JoinOn σ τ (leftRight (a :: as) bs) :=
  .ofMany (bs := bs) _ L ⟨fun cs => S.cols (R.cols cs), fun r => S.row (R.row r), fun cs i => by rw [S.row_cols, R.row_cols]⟩

/-- As colunas de `τ` sem as chaves `on`. -/
class DropOn (τ : Schema) {K : Type} (on : K) (τ₁ : outParam Schema) where
  cols : {n : Nat} → Cols τ n → Cols τ₁ n
  row : Row τ → Row τ₁
  row_cols : ∀ {n : Nat} (cs : Cols τ n) (i : Fin n), (cols cs).row i = row (cs.row i)

instance DropOn.one {τ τ₁ : Schema} {on : String} [D : DropCol τ on τ₁] : DropOn τ on τ₁ := ⟨D.cols, D.row, D.row_cols⟩
instance DropOn.many {τ τ₁ : Schema} {on : List String} [D : DropCols τ on τ₁] : DropOn τ on τ₁ := ⟨D.cols, D.row, D.row_cols⟩
/-- Saem as chaves da direita; as da esquerda ficam, com o nome delas. -/
instance DropOn.leftRight {τ τ₁ : Schema} {K₁ K₂ : Type} {a : K₁} {b : K₂} [D : DropOn τ b τ₁] : DropOn τ (leftRight a b) τ₁ :=
  ⟨D.cols, D.row, D.row_cols⟩

end Tabulean
