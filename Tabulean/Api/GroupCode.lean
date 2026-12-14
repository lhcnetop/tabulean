import Tabulean.Api.GroupChain
import Tabulean.IO.Bytes

/-! # Número de grupo por linha, conferido

O kernel `groupAgg` agrupa por **uma** coluna de largura fixa. Para várias chaves, ou texto, aqui
cada linha recebe o número do seu grupo (`Cols.gidCol`), e o kernel agrupa por esse número.

Os números saem de um hash de 64 bits da linha e de `GroupIdx.build`, e **nada se supõe** sobre os
dois. Três conferências, todas em paralelo, bastam (`decides_of`):

1. cada linha é igual à linha representante do seu grupo;
2. todo número de grupo é menor que o número de grupos;
3. as representantes são diferentes entre si (`firstRows`, que é provado, não acha repetição).

Se alguma falha, por exemplo por colisão de hash, a API agrupa como antes (`GroupBy.aggHash`). -/

namespace Tabulean

/-- Abaixo disto, uma tarefa só. -/
def GroupBy.minParRows : Nat := 65536

/-- Todas as agregações têm como sair de tabelas e de cálculos por grupo, sem listas? -/
def Aggs.allKern {σ : Schema} : {α : Schema} → Aggs σ α → Bool
  | [], .nil => true
  | _ :: _, .cons _ a rest => (a.kern.isSome || a.group.isSome) && rest.allKern

/-! ## `∀ linha, p linha`, em paralelo -/

/-- `p` vale em todas as linhas, por blocos em `T` tarefas. -/
@[specialize] def allRows {n : Nat} (p : Fin n → Bool) (T : Nat) : Bool :=
  parCombine (nBlocks n) (fun b => foldR (fun acc i => acc && p i) (b.val * blockSize) ((b.val + 1) * blockSize) true)
    (fun a b => a && b) true T

theorem allRows_spec {n : Nat} (p : Fin n → Bool) (T : Nat) (h : allRows p T = true) (i : Fin n) : p i = true := by
  unfold allRows at h
  rw [parCombine_eq, foldR_blocks (fun acc i => acc && p i) true blockSize (nBlocks n) (nBlocks_cover n) (fun a b => a && b)
    (fun acc lo hi => (foldR_hom (fun a b => a && b) true p Bool.and_assoc Bool.true_and Bool.and_true lo hi acc).symm),
    foldR_full] at h
  have key : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun acc i => acc && p i) a = true → ∀ i ∈ l, p i = true := by
    intro l
    induction l with
    | nil => intro _ _ i hi; cases hi
    | cons x l ih =>
      intro a ha i hi
      have hx : ∀ (l : List (Fin n)) (a : Bool), l.foldl (fun acc i => acc && p i) a = true → a = true := by
        intro l; induction l with
        | nil => intro a h; exact h
        | cons y l ih => intro a h; exact (Bool.and_eq_true_iff.mp (ih _ h)).1
      rcases List.mem_cons.mp hi with rfl | hi
      · exact (Bool.and_eq_true_iff.mp (hx l _ ha)).2
      · exact ih _ ha i hi
  exact key _ _ h i (List.mem_finRange i)

/-! ## Igualdade de textos pelos bytes -/

namespace StrBuf
variable {n : Nat}

/-- `b[p + k, p + len) = b[q + k, q + len)`? -/
def eqBytes (b : ByteArray) (p q len k : Nat) : Bool :=
  if k < len then (if Utf8.byteAt b (p + k) == Utf8.byteAt b (q + k) then eqBytes b p q len (k + 1) else false) else true
termination_by len - k

theorem eqBytes_spec (b : ByteArray) (p q len k : Nat) (h : eqBytes b p q len k = true) (i : Nat) (h1 : k ≤ i) (h2 : i < len) :
    Utf8.byteAt b (p + i) = Utf8.byteAt b (q + i) := by
  induction k using eqBytes.induct (b := b) (p := p) (q := q) (len := len) with
  | case1 k hk he ih =>
    rw [eqBytes, if_pos hk, if_pos he] at h
    by_cases e : k = i
    · subst e; exact beq_iff_eq.mp he
    · exact ih h (by omega)
  | case2 k hk he => rw [eqBytes, if_pos hk, if_neg he] at h; cases h
  | case3 k hk => omega

/-- Bytes da linha `i`. -/
def slice (s : StrBuf n) (i : Fin n) : ByteArray := s.data.extract (s.start i) (s.stop i)

/-- Mesmos bytes nas linhas `i` e `j`, sem alocar. -/
@[inline] def sameBytes (s : StrBuf n) (i j : Fin n) : Bool :=
  let a := s.start i
  let a' := s.stop i
  let b := s.start j
  let b' := s.stop j
  a' ≤ s.data.size && b' ≤ s.data.size && a' - a == b' - b && eqBytes s.data a b (a' - a) 0

theorem sameBytes_spec (s : StrBuf n) (i j : Fin n) (h : s.sameBytes i j = true) : s.slice i = s.slice j := by
  unfold sameBytes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  apply ByteArray.ext_getElem
  · simp only [slice, ByteArray.size_extract]; omega
  · intro k hk hk'
    simp only [slice, ByteArray.size_extract] at hk hk'
    have := eqBytes_spec _ _ _ _ _ h4 k (Nat.zero_le _) (by omega)
    unfold Utf8.byteAt at this
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    simp only [slice, ByteArray.getElem_extract]
    exact this

/-- Bytes iguais e UTF-8 válido: o mesmo texto. -/
theorem load_eq_of (s : StrBuf n) (hb : s.boxed.isNone = true) (i j : Fin n) (h : s.slice i = s.slice j)
    (hv : (String.fromUTF8? (s.slice j)).isSome = true) : s.load i = s.load j := by
  have hb : s.boxed = none := by simpa using hb
  unfold load
  rw [hb]
  show Utf8.decode _ _ _ = Utf8.decode _ _ _
  unfold Utf8.decode
  rw [show s.data.extract (s.start i) (s.stop i) = s.data.extract (s.start j) (s.stop j) from h]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  rw [show String.fromUTF8? (s.data.extract (s.start j) (s.stop j)) = some x from hx]

end StrBuf

/-! ## As colunas-chave, como os laços as leem -/

/-- Uma coluna-chave: códigos de 64 bits que decidem a igualdade, ou texto. -/
inductive KeyView (n : Nat) where
  | code (b : Buf UInt64 n) (v : Option (Bitmap n))
  | text (s : StrBuf n) (v : Option (Bitmap n))

/-- Hash de `data[i, stop)`, 8 bytes por vez. -/
def hashBytes (data : ByteArray) (i stop : USize) (h : UInt64) : Nat → UInt64
  | 0 => h
  | fuel + 1 =>
    if i < stop then
      let w := IO.rdu64 data i
      let r := stop - i
      if r ≥ 8 then hashBytes data (i + 8) stop (Chain.mix (h ^^^ w)) fuel
      else Chain.mix (h ^^^ (w &&& ((1 <<< (r.toUInt64 * 8)) - 1)))
    else h

namespace KeyView
variable {n : Nat}

/-- Posição `g` da lista de representantes; fora de faixa vira 0. -/
@[inline] def rep (first : ByteArray) (h0 : 0 < n) (g : UInt32) : Fin n :=
  let r := (Raw.rd32 first g.toUSize).toNat
  if h : r < n then ⟨r, h⟩ else ⟨0, h0⟩

@[inline] def nullCode : UInt64 := 0x9E3779B97F4A7C15

@[inline] def textHash (s : StrBuf n) (i : Fin n) : UInt64 :=
  let a := s.start i
  let b := s.stop i
  hashBytes s.data a.toUSize b.toUSize (UInt64.ofNat (b - a) * nullCode) (b - a)

/-- Junta a coluna ao hash das linhas. -/
def addHash (h : n * 8 < USize.size) (acc : Option (Buf UInt64 n)) (w : KeyView n) : Buf UInt64 n :=
  match acc, w with
  | none, .code b none => b
  | none, .code b (some v) => Buf.ofFn n (fun i => if v.get i then b.get i else nullCode) h
  | none, .text s none => Buf.ofFn n (fun i => textHash s i) h
  | none, .text s (some v) => Buf.ofFn n (fun i => if v.get i then textHash s i else nullCode) h
  | some a, .code b none => Buf.ofFn n (fun i => Chain.mix (a.get i) + b.get i) h
  | some a, .code b (some v) => Buf.ofFn n (fun i => Chain.mix (a.get i) + if v.get i then b.get i else nullCode) h
  | some a, .text s none => Buf.ofFn n (fun i => Chain.mix (a.get i) + textHash s i) h
  | some a, .text s (some v) => Buf.ofFn n (fun i => Chain.mix (a.get i) + if v.get i then textHash s i else nullCode) h

/-- As linhas `i` e `j` têm o mesmo valor nesta coluna. -/
def Same (w : KeyView n) (i j : Fin n) : Prop :=
  match w with
  | .code b v => validOf v i = validOf v j ∧ (validOf v i = true → b.get i = b.get j)
  | .text s v => validOf v i = validOf v j ∧ (validOf v i = true → s.load i = s.load j)

/-- Cada linha é igual à representante do seu grupo, nesta coluna? `ng` é o número de grupos. -/
def check (w : KeyView n) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (T : Nat) : Bool :=
  match w with
  | .code b none => allRows (fun i => b.get i == b.get (rep first h0 (gid.get i))) T
  | .code b (some v) => allRows (fun i =>
      let r := rep first h0 (gid.get i)
      if v.get i then v.get r && b.get i == b.get r else !v.get r) T
  | .text s none => s.boxed.isNone && allRows (n := ng) (fun g => okText s (rep first h0 (UInt32.ofNat g.val))) T &&
      allRows (fun i => (gid.get i).toNat < ng && s.sameBytes i (rep first h0 (gid.get i))) T
  | .text s (some v) => s.boxed.isNone && allRows (n := ng) (fun g => okText s (rep first h0 (UInt32.ofNat g.val))) T &&
      allRows (fun i =>
        let r := rep first h0 (gid.get i)
        if v.get i then (gid.get i).toNat < ng && v.get r && s.sameBytes i r else !v.get r) T
where
  okText (s : StrBuf n) (r : Fin n) : Bool := (String.fromUTF8? (s.slice r)).isSome

theorem check_spec (w : KeyView n) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (T : Nat)
    (h : w.check gid first h0 ng T = true) (i : Fin n) : w.Same i (rep first h0 (gid.get i)) := by
  have hu : ∀ {ng : Nat} (g : UInt32) (hg : g.toNat < ng) (s : StrBuf n),
      allRows (n := ng) (fun g => check.okText s (rep first h0 (UInt32.ofNat g.val))) T = true →
      (String.fromUTF8? (s.slice (rep first h0 g))).isSome = true := by
    intro ng g hg s hs
    have := allRows_spec _ _ hs ⟨g.toNat, hg⟩
    rwa [show UInt32.ofNat g.toNat = g from by simp] at this
  match w, h with
  | .code b none, h => exact ⟨rfl, fun _ => beq_iff_eq.mp (allRows_spec _ _ h i)⟩
  | .code b (some v), h =>
    have := allRows_spec _ _ h i
    simp only at this
    show v.get i = v.get _ ∧ (v.get i = true → _)
    split at this
    · rename_i hv
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp this
      exact ⟨by rw [hv, h1], fun _ => beq_iff_eq.mp h2⟩
    · rename_i hv
      have hv : v.get i = false := by simpa using hv
      exact ⟨by rw [hv]; simpa using this.symm, fun h => by rw [hv] at h; cases h⟩
  | .text s none, h =>
    simp only [check, Bool.and_eq_true] at h
    have := allRows_spec _ _ h.2 i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨rfl, fun _ => s.load_eq_of h.1.1 _ _ (s.sameBytes_spec _ _ this.2) (hu _ this.1 s h.1.2)⟩
  | .text s (some v), h =>
    simp only [check, Bool.and_eq_true] at h
    have := allRows_spec _ _ h.2 i
    show v.get i = v.get _ ∧ (v.get i = true → _)
    split at this
    · rename_i hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨by rw [hv, this.1.2], fun _ => s.load_eq_of h.1.1 _ _ (s.sameBytes_spec _ _ this.2) (hu _ this.1.1 s h.1.2)⟩
    · rename_i hv
      have hv : v.get i = false := by simpa using hv
      exact ⟨by rw [hv]; simpa using this.symm, fun h => by rw [hv] at h; cases h⟩

end KeyView

def Column.view {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) : KeyView n :=
  if ht : t = .utf8 then .text (ht ▸ c.data : DType.Store .utf8 n) c.valid else .code (c.codes h) c.valid

theorem Column.view_same {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i j : Fin n)
    (hs : (c.view h).Same i j) : (c.get i == c.get j) = true := by
  rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq]
  unfold Column.view at hs
  split at hs
  · rename_i ht
    subst ht
    obtain ⟨h1, h2⟩ := hs
    rw [← h1]
    cases hv : validOf c.valid i with
    | false => rfl
    | true =>
      have : DType.load .utf8 c.data i = DType.load .utf8 c.data j := h2 hv
      simp only [ite_true, this]
      show (_ == _) = true
      exact beq_iff_eq (α := String).mpr rfl
  · rename_i ht
    obtain ⟨h1, h2⟩ := hs
    rw [← h1]
    cases hv : validOf c.valid i with
    | false => rfl
    | true =>
      have := h2 hv
      rw [c.get_codes, c.get_codes] at this
      show (t.load c.data i == t.load c.data j) = true
      rw [← t.code_eq ht, this]; simp

def Cols.views {n : Nat} (h : n * 8 < USize.size) : {κ : Schema} → Cols κ n → List (KeyView n)
  | [], .nil => []
  | _ :: _, .cons _ c rest => c.view h :: rest.views h

theorem Cols.views_same {n : Nat} (h : n * 8 < USize.size) {κ : Schema} (cs : Cols κ n) (i j : Fin n)
    (hs : ∀ w ∈ cs.views h, w.Same i j) : (cs.row i == cs.row j) = true := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    show (c.get i == c.get j && (rest.row i == rest.row j)) = true
    rw [c.view_same h i j (hs _ (List.mem_cons_self ..)), ih h i j fun w hw => hs w (List.mem_cons_of_mem _ hw)]; rfl

/-! ## Os números de grupo -/

/-- **As três conferências bastam**: dois números de grupo são iguais se e só se as linhas são iguais. -/
theorem decides_of {κ : Schema} {n : Nat} (cs : Cols κ n) (gid : Fin n → Nat) (ng : Nat) (r : Nat → Fin n)
    (h1 : ∀ i, (cs.row i == cs.row (r (gid i))) = true) (h2 : ∀ i, gid i < ng)
    (h3 : ∀ a b, a < b → b < ng → (cs.row (r a) == cs.row (r b)) = false) (i j : Fin n) :
    (gid i == gid j) = (cs.row i == cs.row j) := by
  simp only [cs.enc_spec, beq_iff_eq, beq_eq_false_iff_ne] at h1 h3 ⊢
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; rw [h1 i, h1 j, e]
  · intro e
    rw [h1 i, h1 j] at e
    rcases Nat.lt_trichotomy (gid i) (gid j) with hl | he | hl
    · exact absurd e (h3 _ _ hl (h2 j))
    · exact he
    · exact absurd e.symm (h3 _ _ hl (h2 i))

/-- Se `firstRows` devolve todas as linhas, elas são diferentes entre si. -/
theorem distinct_of_firstRows {κ : Schema} {m : Nat} (cs : Cols κ m) (h : m * 8 < USize.size) (h32 : m < 2 ^ 32) (T : Nat)
    (hs : (firstRows cs h T).size = m) (a b : Fin m) (hab : a.val < b.val) : (cs.row a == cs.row b) = false := by
  rw [firstRows_eq cs h h32] at hs
  have hall : ∀ x : Fin m, Chain.isFirst (fun i j => cs.row i == cs.row j) x = true := by
    unfold DataFrame.selIdx at hs
    rw [← Array.length_toList, Array.toList_filter] at hs
    have hl : (Array.finRange m).toList = List.finRange m := by simp [Array.finRange, List.finRange]
    rw [hl] at hs
    have := List.length_filter_eq_length_iff.mp (hs.trans (List.length_finRange (n := m)).symm)
    exact fun x => this x (List.mem_finRange x)
  exact (Chain.isFirst_iff _ _).mp (hall b) a hab

/-- Coluna com o número do grupo de cada linha: igual em duas linhas se e só se as chaves são iguais.
`none` se alguma conferência falhar. -/
def Cols.gidCol {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) :
    Option { c : Column .int32 n // ∀ i j, (c.get i == c.get j) = (cs.row i == cs.row j) } :=
  if hn : 0 < n ∧ n < 2 ^ 32 then
    let ws := cs.views h
    match ws.foldl (fun a w => some (w.addHash h a)) (none : Option (Buf UInt64 n)) with
    | none => none
    | some a =>
      let g := GroupIdx.build (fun i => a.get i) (fun _ => true) T hn.2
      if hb : g.gids.size = n * Word.width UInt32 ∧ g.gids.size < USize.size then
        let gid : Buf UInt32 n := ⟨g.gids, hb.1, hb.2⟩
        if hc : allRows (fun i => (gid.get i).toNat < g.ng) T = true ∧ ws.all (fun w => w.check gid g.first hn.1 g.ng T) = true ∧
            (firstRows (cs.pick (fun j : Fin g.ng => KeyView.rep g.first hn.1 (UInt32.ofNat j.val)) g.small) g.small T).size = g.ng then
          some ⟨⟨gid, none⟩, fun i j => by
            have hng := g.ng_le
            have := decides_of cs (fun i => (gid.get i).toNat) g.ng (fun k => KeyView.rep g.first hn.1 (UInt32.ofNat k))
              (fun i => cs.views_same h _ _ fun w hw => by
                have := w.check_spec gid g.first hn.1 g.ng T (List.all_eq_true.mp hc.2.1 w hw) i
                simpa using this)
              (fun i => by simpa using allRows_spec _ _ hc.1 i)
              (fun a b hab hb => by
                have := distinct_of_firstRows _ g.small (by omega) T hc.2.2 ⟨a, by omega⟩ ⟨b, hb⟩ hab
                simpa only [Cols.row_pick] using this) i j
            rw [← this]
            show ((gid.get i).toInt32 == (gid.get j).toInt32) = _
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            exact ⟨fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e, fun e => by rw [UInt32.toNat_inj.mp e]⟩⟩
        else none
      else none
  else none

end Tabulean
