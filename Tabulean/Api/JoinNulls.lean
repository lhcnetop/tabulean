import Tabulean.Api.JoinFull

/-! # Chaves de join em que nulo casa com nulo

`JoinKeys.keyPairs` acha os pares de linhas com chaves iguais para uma ou mais colunas, com ou sem
`nullsEqual`. Se um dos lados não tem nulos nas chaves, `nullsEqual` não muda nada e roda a tabela de
sempre. Se os dois têm, cada coluna-chave vira duas, sem nulos: o valor (0 ou `""` onde é nulo) e se ele
existe. A tabela é a mesma (`withEq`). -/

namespace Tabulean

/-! ## Igualdade é simétrica -/

theorem DType.beq_comm (t : DType) (a b : t.Val) : (a == b) = (b == a) := by
  rw [t.beq_eq_ordLt, t.beq_eq_ordLt, Bool.and_comm]

theorem Row.beq_comm {κ : Schema} (l r : Row κ) : (l == r) = (r == l) := by
  induction κ with
  | nil => rfl
  | cons p κ ih =>
    obtain ⟨_, t⟩ := p
    show (l.1 == r.1 && (l.2 == r.2)) = (r.1 == l.1 && (r.2 == l.2))
    rw [ih]
    congr 1
    cases l.1 <;> cases r.1 <;> first | rfl | exact t.beq_comm _ _

/-! ## Colunas sem nulos -/

theorem Utf8.decode_zero (d : ByteArray) : Utf8.decode d 0 0 = "" := by
  have e : d.extract 0 0 = .empty := by apply ByteArray.ext_getElem <;> simp
  unfold Utf8.decode
  rw [e]; rfl

/-- Os textos, com `""` onde `v` é falso. -/
def StrBuf.fill {n : Nat} (s : StrBuf n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) : StrBuf n :=
  match v with
  | none => s
  | some b =>
    let aVoltas := fun (_ : Unit) => build n (fun i => if b.get i then s.load i else "") h
    match s.boxed with
    | some _ => aVoltas ()
    | none =>
      match slices? s.data (fun i => if b.get i then s.start i else 0) (fun i => if b.get i then s.stop i else 0) h 1 with
      | some r => r
      | none => aVoltas ()

theorem StrBuf.load_fill {n : Nat} (s : StrBuf n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) (i : Fin n) :
    (s.fill v h).load i = if validOf v i then s.load i else "" := by
  unfold fill
  split
  · rfl
  · rename_i b
    simp only
    split
    · exact load_build _ _ h i
    · rename_i hb
      split
      · rename_i r e
        rw [load_slices? e i]
        show _ = if b.get i then s.load i else ""
        cases b.get i with
        | true => simp only [ite_true, load, hb, loadArrow]
        | false => exact Utf8.decode_zero _
      · exact load_build _ _ h i

namespace JoinKeys
variable {nl nr : Nat}

/-- Os códigos, com 0 onde `v` é falso. -/
def fillCodes {n : Nat} (a : Buf UInt64 n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) : Buf UInt64 n :=
  match v with
  | none => a
  | some b => Buf.ofFn n (fun i => if b.get i then a.get i else 0) h

theorem get_fillCodes {n : Nat} (a : Buf UInt64 n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) (i : Fin n) :
    (fillCodes a v h).get i = if validOf v i then a.get i else 0 := by
  cases v with
  | none => rfl
  | some b => simp only [fillCodes, Buf.get_ofFn]; rfl

/-- 1 onde há valor, 0 onde é nulo. -/
def flags {n : Nat} (v : Option (Bitmap n)) (h : n * 8 < USize.size) : Buf UInt64 n :=
  Buf.ofFn n (fun i => if validOf v i then 1 else 0) h

/-- O valor da chave, sem nulos. -/
def fillOf {t : DType} (cl : Column t nl) (cr : Column t nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) : Pair nl nr :=
  if ht : t = .utf8 then .text (StrBuf.fill (ht ▸ cl.data : DType.Store .utf8 nl) cl.valid hl) (StrBuf.fill (ht ▸ cr.data : DType.Store .utf8 nr) cr.valid hr)
  else if t.prim = .int128 then .text (StrBuf.fill (cl.encStrs hl) cl.valid hl) (StrBuf.fill (cr.encStrs hr) cr.valid hr)
  else .code (fillCodes (cl.codes hl) cl.valid hl) (fillCodes (cr.codes hr) cr.valid hr)

/-- Se a chave existe. -/
def flagOf {t : DType} (cl : Column t nl) (cr : Column t nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) : Pair nl nr :=
  .code (flags cl.valid hl) (flags cr.valid hr)

theorem fill_flag {t : DType} (cl : Column t nl) (cr : Column t nr) (hl hr) (i : Fin nl) (r : Fin nr) :
    ((fillOf cl cr hl hr).eq i r && (flagOf cl cr hl hr).eq i r) = (cr.get r == cl.get i) := by
  have hf : (flagOf cl cr hl hr).eq i r = (validOf cr.valid r == validOf cl.valid i) := by
    show ((flags cr.valid hr).get r == (flags cl.valid hl).get i) = _
    simp only [flags, Buf.get_ofFn]
    cases validOf cr.valid r <;> cases validOf cl.valid i <;> rfl
  have hv : (fillOf cl cr hl hr).eq i r = if validOf cl.valid i && validOf cr.valid r then t.load cr.data r == t.load cl.data i
      else (fillOf cl cr hl hr).eq i r := by
    split
    · rename_i h
      have h := Bool.and_eq_true_iff.mp h
      unfold fillOf
      split
      · rename_i ht; subst ht
        show (StrBuf.load _ r == StrBuf.load _ i) = _
        rw [StrBuf.load_fill, StrBuf.load_fill, h.1, h.2]; rfl
      · rename_i ht
        split
        · rename_i h128
          show (StrBuf.load _ r == StrBuf.load _ i) = _
          rw [StrBuf.load_fill, StrBuf.load_fill, h.1, h.2]
          exact Column.encStrs_beq h128 cl cr hl hr i r
        rename_i h128
        show (Buf.get _ r == Buf.get _ i) = _
        rw [get_fillCodes, get_fillCodes, h.1, h.2, ite_eq_left rfl, ite_eq_left rfl, Column.get_codes, Column.get_codes, t.code_eq ht h128]
    · rfl
  have hn : validOf cl.valid i = false → validOf cr.valid r = false → (fillOf cl cr hl hr).eq i r = true := by
    intro h1 h2
    unfold fillOf
    split
    · rename_i ht; subst ht
      show (StrBuf.load _ r == StrBuf.load _ i) = _
      rw [StrBuf.load_fill, StrBuf.load_fill, h1, h2]; rfl
    · split
      · show (StrBuf.load _ r == StrBuf.load _ i) = _
        rw [StrBuf.load_fill, StrBuf.load_fill, h1, h2]; rfl
      show (Buf.get _ r == Buf.get _ i) = _
      rw [get_fillCodes, get_fillCodes, h1, h2]; rfl
  rw [hf, Column.get_eq_validAt, Column.get_eq_validAt, ← validOf_eq, ← validOf_eq]
  cases h1 : validOf cl.valid i <;> cases h2 : validOf cr.valid r
  · rw [hn h1 h2]; rfl
  · simp
  · simp
  · rw [hv, h1, h2]; simp

def pairsOfN (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) : {κ : Schema} → Cols κ nl → Cols κ nr → List (Pair nl nr)
  | [], .nil, .nil => []
  | _ :: _, .cons _ c cs, .cons _ d ds => fillOf c d hl hr :: flagOf c d hl hr :: pairsOfN hl hr cs ds

theorem pairsOfN_eq (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) {κ : Schema} (cl : Cols κ nl) (cr : Cols κ nr)
    (i : Fin nl) (r : Fin nr) : (pairsOfN hl hr cl cr).all (·.eq i r) = (cr.row r == cl.row i) := by
  induction κ with
  | nil => cases cl; cases cr; rfl
  | cons p κ ih =>
    cases cl with | cons nm c cs =>
    cases cr with | cons nm' d ds =>
    show ((fillOf c d hl hr).eq i r && ((flagOf c d hl hr).eq i r && (pairsOfN hl hr cs ds).all (·.eq i r))) =
      (d.get r == c.get i && (ds.row r == cs.row i))
    rw [ih cs ds, ← Bool.and_assoc, fill_flag]

/-! ## Os pares -/

section
variable {κ : Schema} {k : String} {t : DType} {E : Type}

/-- Pares de linhas com chaves iguais, em que nulo é igual a nulo. -/
@[specialize] def pairsN (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E) (miss : Option E)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  match cl, cr with
  | .cons _ c cs, .cons _ d ds =>
    withEq (fillOf c d hl hr) (flagOf c d hl hr :: pairsOfN hl hr cs ds) hl hr (pairsRun inj miss (by omega) (by omega) T none none)

theorem pairsN_spec (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E) (miss : Option E)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    Chain.Rep (pairsN cl cr inj miss hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter fun r => cr.row r == cl.row i
      if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  cases cl with | cons _ c cs =>
  cases cr with | cons _ d ds =>
  unfold pairsN
  obtain ⟨ha, hb, eq, K, e⟩ := withEq_spec (fillOf c d hl hr) (flagOf c d hl hr :: pairsOfN hl hr cs ds) hl hr
    (pairsRun inj miss (by omega) (by omega) T none none)
  simp only
  rw [e]
  have S : Chain.Sides (validOf (none : Option (Bitmap nr))) hb ha eq := ⟨hr32, by omega, K.hash⟩
  have := Chain.pairsS_spec S (validOf (none : Option (Bitmap nl))) (fun i => i) inj miss (by omega) (by omega) T
  have hm : ∀ i, Chain.matchesOf (validOf (none : Option (Bitmap nl))) (fun i => i) (validOf (none : Option (Bitmap nr))) eq i =
      (List.finRange nr).filter fun r => (Cols.cons k d ds).row r == (Cols.cons k c cs).row i := by
    intro i
    unfold Chain.matchesOf
    simp only [validOf, Bool.true_and, ite_true]
    apply List.filter_congr
    intro r _
    rw [← pairsOfN_eq hl hr (.cons k c cs) (.cons k d ds) i r, K.eq_all]; rfl
  simp only [hm] at this
  exact this

/-- As linhas casam? Com `nullsEqual`, nulo é igual a nulo; sem, uma chave com nulo não casa. -/
def relN {κ : Schema} (nullsEqual : Bool) (l r : Row κ) : Bool := if nullsEqual then l == r else l.noNulls && l == r

theorem relN_false {κ : Schema} (l r : Row κ) : relN false l r = rel l r := by
  unfold relN rel; rw [Row.beq_comm l r]; rfl

theorem relN_comm {κ : Schema} (e : Bool) (l r : Row κ) : relN e l r = relN e r l := by
  cases e with
  | true => exact Row.beq_comm l r
  | false =>
    show (l.noNulls && l == r) = (r.noNulls && r == l)
    rw [Row.beq_comm r l]
    cases h : (l == r) with
    | false => simp
    | true => rw [noNulls_congr r l h]

/-- Alguma coluna tem bitmap de nulos? -/
def hasNulls {n : Nat} : {κ : Schema} → Cols κ n → Bool
  | [], .nil => false
  | _ :: _, .cons _ c rest => c.valid.isSome || hasNulls rest

theorem noNulls_of {n : Nat} {κ : Schema} (cs : Cols κ n) (h : hasNulls cs = false) (i : Fin n) : (cs.row i).noNulls = true := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    have h : (c.valid.isSome || hasNulls rest) = false := h
    rw [Bool.or_eq_false_iff] at h
    show ((c.get i).isSome && (rest.row i).noNulls) = true
    have hv : c.valid = none := by simpa using h.1
    rw [ih h.2, Column.get_eq_validAt, ← validOf_eq, hv]; rfl

/-- **Pares `(linha esquerda, linha direita)` com chaves iguais**, em até `T` tarefas. -/
@[specialize] def keyPairs (nullsEqual : Bool) (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E)
    (miss : Option E) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  if nullsEqual && (hasNulls cl && hasNulls cr) then pairsN cl cr inj miss hl hr T
  else match κ, cl, cr with
    | [], .cons _ c _, .cons _ d _ => joinPairsOf c d inj miss hl hr T
    | _ :: _, cl, cr => pairs cl cr inj miss hl hr T

theorem keyPairs_spec (nullsEqual : Bool) (cl : Cols ((k, t) :: κ) nl) (cr : Cols ((k, t) :: κ) nr) (inj : Fin nr → E) (miss : Option E)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    Chain.Rep (keyPairs nullsEqual cl cr inj miss hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := (List.finRange nr).filter fun r => relN nullsEqual (cl.row i) (cr.row r)
      if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  unfold keyPairs
  split
  · rename_i h
    rw [(Bool.and_eq_true_iff.mp h).1]
    have := pairsN_spec cl cr inj miss hl hr hr32 T
    simp only [Row.beq_comm (cr.row _)] at this
    exact this
  · rename_i h
    have hrel : ∀ i r, relN nullsEqual (cl.row i) (cr.row r) = rel (cl.row i) (cr.row r) := by
      intro i r
      rw [← relN_false]
      cases nullsEqual with
      | false => rfl
      | true =>
        simp only [Bool.true_and, Bool.and_eq_true, not_and, Bool.not_eq_true] at h
        show (cl.row i == cr.row r) = ((cl.row i).noNulls && cl.row i == cr.row r)
        cases hc : hasNulls cl with
        | false => rw [noNulls_of cl hc]; rfl
        | true =>
          cases e : (cl.row i == cr.row r) with
          | false => simp
          | true => rw [noNulls_congr _ _ e, noNulls_of cr (h hc)]; rfl
    simp only [hrel]
    split
    · rename_i c x d y
      have := joinPairsOf_spec c d inj miss hl hr hr32 T
      have hm : ∀ i, matchRows c d i = (List.finRange nr).filter fun r => rel ((Cols.cons k c .nil).row i) ((Cols.cons k d .nil).row r) := by
        intro i
        unfold matchRows
        show _ = (List.finRange nr).filter fun r => (((c.get i).isSome && true) && (d.get r == c.get i && true))
        cases c.get i <;> simp
      simp only [hm] at this
      cases x; cases y
      exact this
    · exact pairs_spec _ _ inj miss hl hr hr32 T

end
end JoinKeys
end Tabulean
