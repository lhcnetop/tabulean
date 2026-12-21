import Tabulean.Api.SortFast
import Tabulean.Compute.TwoCols

/-! # `sort` de linhas que já estão em ordem

Se nenhuma linha vem depois da seguinte na ordem das chaves, a permutação do `sort` é a identidade (`inOrder_spec`), e a tabela sai como
entrou, sem cópia. Empates não atrapalham: a ordenação é estável, e as linhas empatadas ficam onde estão. A conferência olha primeiro as
64 primeiras linhas e, se passarem, o resto, em blocos: em dados fora de ordem ela para no primeiro bloco com um par trocado. -/

namespace Tabulean
variable {n : Nat}

/-- Compara as linhas `lo + k` e `lo + k + 1` pelos códigos. -/
@[inline] def Prim.withNext {β : Type} (p : Prim) (s : p.layout.Store n) (v : Option (Bitmap n)) (d l : Bool) (lo m : Nat) (h : lo + m < n)
    (f : ((k : USize) → k.toNat < m → Ordering) → β) : β :=
  let a := USize.ofNat lo
  let b := USize.ofNat (lo + 1)
  match v with
  | none => f fun k hk => ccmp d l true true (p.ordCode (p.layout.loadOff s lo a rfl k (by omega))) (p.ordCode (p.layout.loadOff s (lo + 1) b rfl k (by omega)))
  | some v => f fun k hk => ccmp d l (v.get ⟨lo + k.toNat, by omega⟩) (v.get ⟨lo + 1 + k.toNat, by omega⟩)
    (p.ordCode (p.layout.loadOff s lo a rfl k (by omega))) (p.ordCode (p.layout.loadOff s (lo + 1) b rfl k (by omega)))

/-- Um ramo por tipo, para que cada um tenha o seu laço. -/
@[inline] def Prim.eachNext {β : Type} : (p : Prim) → p.layout.Store n → Option (Bitmap n) → Bool → Bool → (lo m : Nat) → lo + m < n →
    (((k : USize) → k.toNat < m → Ordering) → β) → β
  | .bool, s, v, d, l, lo, m, h, f => Prim.withNext .bool s v d l lo m h f
  | .int8, s, v, d, l, lo, m, h, f => Prim.withNext .int8 s v d l lo m h f
  | .int16, s, v, d, l, lo, m, h, f => Prim.withNext .int16 s v d l lo m h f
  | .int32, s, v, d, l, lo, m, h, f => Prim.withNext .int32 s v d l lo m h f
  | .int64, s, v, d, l, lo, m, h, f => Prim.withNext .int64 s v d l lo m h f
  | .uint8, s, v, d, l, lo, m, h, f => Prim.withNext .uint8 s v d l lo m h f
  | .uint16, s, v, d, l, lo, m, h, f => Prim.withNext .uint16 s v d l lo m h f
  | .uint32, s, v, d, l, lo, m, h, f => Prim.withNext .uint32 s v d l lo m h f
  | .uint64, s, v, d, l, lo, m, h, f => Prim.withNext .uint64 s v d l lo m h f
  | .float32, s, v, d, l, lo, m, h, f => Prim.withNext .float32 s v d l lo m h f
  | .float64, s, v, d, l, lo, m, h, f => Prim.withNext .float64 s v d l lo m h f
  | .utf8, _, _, _, _, _, _, _, f => f fun _ _ => .eq

theorem Prim.eachNext_eq {β : Type} (p : Prim) (hp : p ≠ .utf8) (s : p.layout.Store n) (v : Option (Bitmap n)) (d l : Bool) (lo m : Nat) (h : lo + m < n)
    (f : ((k : USize) → k.toNat < m → Ordering) → β) : p.eachNext s v d l lo m h f = p.withNext s v d l lo m h f := by
  cases p <;> first | rfl | exact absurd rfl hp

/-- A mesma chave, com o texto sem dicionário: assim ele é desfeito uma vez só, e não a cada bloco de linhas. -/
def SortCol.plain (k : SortCol n) : SortCol n :=
  match k.t, k.col with
  | .utf8, c => { t := .utf8, col := ⟨StrBuf.toPlain c.data, c.valid⟩, descending := k.descending, nullsLast := k.nullsLast }
  | _, _ => k

theorem SortCol.cmp_plain (k : SortCol n) : k.plain.cmp = k.cmp := by
  obtain ⟨⟨s, v⟩, d, l⟩ := k
  rename_i t
  cases t with
  | utf8 =>
    funext i j
    have g : ∀ i, Column.get (t := .utf8) ⟨StrBuf.toPlain s, v⟩ i = Column.get (t := .utf8) ⟨s, v⟩ i := fun i => by
      rw [Column.get_eq_validAt, Column.get_eq_validAt]
      exact congrArg (fun x : String => if (⟨s, v⟩ : Column .utf8 n).validAt i then some x else none) (StrBuf.load_toPlain s i)
    rw [cmp_eq, cmp_eq]
    show cmpOpt .utf8 d l _ _ = cmpOpt .utf8 d l _ _
    exact congr (congrArg _ (g i)) (g j)
  | _ => rfl

theorem SortCol.map_plain (ks : List (SortCol n)) : (ks.map plain).map (·.cmp) = ks.map (·.cmp) := by
  rw [List.map_map]; exact List.map_congr_left fun k _ => k.cmp_plain

/-- Aplica `f` à comparação das linhas `lo + k` e `lo + k + 1`: pelos códigos (`code`) ou, em textos, pelos bytes se `cl`. -/
@[inline] def SortCol.withNext {β : Type} (k : SortCol n) (cl : Bool) (lo m : Nat) (h : lo + m < n)
    (f : ((k : USize) → k.toNat < m → Ordering) → β) : β :=
  let d := k.descending
  let l := k.nullsLast
  match k.t, k.col.data, k.col.valid with
  | .utf8, s, v => match if cl then StrBuf.text? s else none, v with
    | some b, none => f fun k hk => cmpText b (fun _ => true) d l ⟨lo + k.toNat, by omega⟩ ⟨lo + 1 + k.toNat, by omega⟩
    | some b, some v => f fun k hk => cmpText b (fun i => v.get i) d l ⟨lo + k.toNat, by omega⟩ ⟨lo + 1 + k.toNat, by omega⟩
    | none, none => f fun k hk => cmpAt .utf8 s (fun _ => true) d l ⟨lo + k.toNat, by omega⟩ ⟨lo + 1 + k.toNat, by omega⟩
    | none, some v => f fun k hk => cmpAt .utf8 s (fun i => v.get i) d l ⟨lo + k.toNat, by omega⟩ ⟨lo + 1 + k.toNat, by omega⟩
  | t, s, v => t.prim.eachNext s v d l lo m h f

theorem SortCol.withNext_eq {β : Type} (k : SortCol n) (cl : Bool) (hc : cl = true → k.clean = true) (lo m : Nat) (h : lo + m < n)
    (f : ((k : USize) → k.toNat < m → Ordering) → β) :
    k.withNext cl lo m h f = f fun q hq => k.cmp ⟨lo + q.toNat, by omega⟩ ⟨lo + 1 + q.toNat, by omega⟩ := by
  by_cases ht : k.t = .utf8
  · obtain ⟨⟨s, v⟩, d, l⟩ := k
    cases ht
    have e := withCmpT_eq ⟨⟨s, v⟩, d, l⟩ cl hc fun c => f fun q hq => c ⟨lo + q.toNat, by omega⟩ ⟨lo + 1 + q.toNat, by omega⟩
    rw [← e]
    cases cl with
    | false => cases v <;> rfl
    | true =>
      simp only [withNext, withCmpT, ite_true]
      cases v <;> cases StrBuf.text? s <;> rfl
  · have key := k.ccmp_eq ht
    have e : k.withNext cl lo m h f = k.t.prim.eachNext k.col.data k.col.valid k.descending k.nullsLast lo m h f := by
      obtain ⟨⟨s, v⟩, d, l⟩ := k
      rename_i t
      cases t <;> first | exact absurd rfl ht | rfl
    rw [e, Prim.eachNext_eq _ (DType.prim_utf8 ht)]
    obtain ⟨⟨s, v⟩, d, l⟩ := k
    cases v <;> (refine congrArg f (funext fun q => funext fun hq => ?_); simp only [Layout.loadOff_eq]; exact key _ _)

/-- Última chave: nenhum par ainda empatado está fora de ordem. -/
@[specialize] def lastOk (m : Nat) (hm : m * 8 < USize.size) (tie : Option (Bitmap m)) (c : (k : USize) → k.toNat < m → Ordering) : Bool :=
  match tie with
  | none => noneFrom (USize.ofNat m) (toNat_ofNat_lt (by omega)) (fun k hk => (c k hk).isGT) 0
  | some b => noneFrom (USize.ofNat m) (toNat_ofNat_lt (by omega)) (fun k hk => b.get ⟨k.toNat, hk⟩ && (c k hk).isGT) 0

/-- Outra chave: `none` se algum par empatado está fora de ordem; senão, os que continuam empatados. -/
@[specialize] def midOk (m : Nat) (hm : m * 8 < USize.size) (tie : Option (Bitmap m)) (c : (k : USize) → k.toNat < m → Ordering) : Option (Bitmap m) :=
  if lastOk m hm tie c then
    some (Bitmap.ofFnB m (fun j => tied tie j && (c (USize.ofNat j.val) (by rw [toNat_ofNat_lt (by omega)]; exact j.isLt)).isEq) hm)
  else none

theorem lastOk_spec {m : Nat} {hm : m * 8 < USize.size} {tie : Option (Bitmap m)} {c : (k : USize) → k.toNat < m → Ordering} (g : Fin m → Ordering)
    (e : ∀ k h, c k h = g ⟨k.toNat, h⟩) (h : lastOk m hm tie c = true) (j : Fin m) (hj : tied tie j = true) : g j ≠ .gt := by
  cases tie with
  | none =>
    have := noneFrom_spec (fun j => (g j).isGT) (fun k h => by rw [e]) 0 h j (Nat.zero_le _)
    intro e; rw [e] at this; cases this
  | some b =>
    have := noneFrom_spec (fun j => b.get j && (g j).isGT) (fun k h => by rw [e]) 0 h j (Nat.zero_le _)
    have hj : b.get j = true := hj
    intro e; rw [e, hj] at this; cases this

/-- Nas linhas `lo`, …, `lo + m`, nenhum par vizinho ainda empatado em `tie` está fora de ordem? Uma chave por vez. -/
def nextRange (cl : Bool) (lo m : Nat) (h : lo + m < n) (hm : m * 8 < USize.size) : List (SortCol n) → Option (Bitmap m) → Bool
  | [], _ => true
  | [k], tie => k.withNext cl lo m h (lastOk m hm tie)
  | k :: ks, tie => match k.withNext cl lo m h (midOk m hm tie) with
    | none => false
    | some b => nextRange cl lo m h hm ks (some b)

theorem nextRange_spec (cl : Bool) (lo m : Nat) (h : lo + m < n) (hm : m * 8 < USize.size) (ks : List (SortCol n)) (tie : Option (Bitmap m))
    (hcl : cl = true → ∀ k ∈ ks, k.clean = true) (hr : nextRange cl lo m h hm ks tie = true) (j : Fin m) (hj : tied tie j = true) :
    lexCmp (ks.map (·.cmp)) ⟨lo + j.val, by omega⟩ ⟨lo + 1 + j.val, by omega⟩ ≠ .gt := by
  fun_induction nextRange cl lo m h hm ks tie with
  | case1 => simp [lexCmp]
  | case2 k tie =>
    rw [SortCol.withNext_eq _ _ fun e => hcl e k List.mem_cons_self] at hr
    have h1 := lastOk_spec (fun j : Fin m => k.cmp ⟨lo + j.val, by omega⟩ ⟨lo + 1 + j.val, by omega⟩) (fun _ _ => rfl) hr j hj
    simp only [List.map_cons, List.map_nil, lexCmp]
    split
    · intro e; cases e
    · exact h1
  | case3 => cases hr
  | case4 k ks tie _ b hb ih =>
    rw [SortCol.withNext_eq _ _ fun e => hcl e k List.mem_cons_self] at hb
    unfold midOk at hb
    split at hb
    · rename_i hall
      have h1 := lastOk_spec (fun j : Fin m => k.cmp ⟨lo + j.val, by omega⟩ ⟨lo + 1 + j.val, by omega⟩) (fun _ _ => rfl) hall j hj
      have hU : (USize.ofNat j.val).toNat = j.val := toNat_ofNat_lt (by omega)
      cases hb
      simp only [List.map_cons, lexCmp]
      split
      · rename_i hc
        exact ih (fun e k hk => hcl e k (List.mem_cons_of_mem _ hk)) hr
          (by show Bitmap.get _ j = true; rw [Bitmap.ofFnB_eq, Bitmap.get_ofFn, hj]; simp only [hU, hc]; rfl)
      · exact h1
    · cases hb

/-- `nextRange` nos pares de `[lo, hi)`, em blocos de até 4096. -/
def nextBlocks (cl : Bool) (ks : List (SortCol n)) (hi lo : Nat) : Bool :=
  if h : lo < hi then
    if h' : lo + min 4096 (hi - lo) < n then
      if nextRange cl lo (min 4096 (hi - lo)) h' (by have := USize.le_size; omega) ks none then nextBlocks cl ks hi (lo + min 4096 (hi - lo))
      else false
    else false
  else true
termination_by hi - lo

theorem nextBlocks_spec (cl : Bool) (ks : List (SortCol n)) (hi lo : Nat) (hcl : cl = true → ∀ k ∈ ks, k.clean = true)
    (h : nextBlocks cl ks hi lo = true) (j : Nat) (hj : j + 1 < n) (h1 : lo ≤ j) (h2 : j < hi) :
    lexCmp (ks.map (·.cmp)) ⟨j, by omega⟩ ⟨j + 1, hj⟩ ≠ .gt := by
  fun_induction nextBlocks cl ks hi lo with
  | case1 lo h' h'' hr ih =>
    by_cases e : j < lo + min 4096 (hi - lo)
    · have := nextRange_spec cl lo _ h'' _ ks none hcl hr ⟨j - lo, by omega⟩ rfl
      simpa only [Nat.add_sub_cancel' h1, show lo + 1 + (j - lo) = j + 1 by omega] using this
    · exact ih h (by omega)
  | case2 => cases h
  | case3 => cases h
  | case4 => omega

/-- Nenhuma linha vem depois da seguinte na ordem das chaves? Conferido por `T` tarefas. -/
def inOrder (ks : List (SortCol n)) (T : Nat) : Bool :=
  nextBlocks false ks (min 64 (n - 1)) 0 &&
    let cl := ks.all (·.clean)
    allT (n - 1) T fun lo hi => nextBlocks cl ks hi lo

/-- **Linhas em ordem: a permutação do merge sort é a identidade.** -/
theorem inOrder_spec (ks : List (SortCol n)) [Std.TransCmp (lexCmp (ks.map (·.cmp)))] (T : Nat) (h : inOrder ks T = true) :
    List.finRange n = (List.finRange n).mergeSort fun i j => lexCmp (ks.map (·.cmp)) i j != .gt := by
  rw [← ofFn_eq_mergeSort (lexCmp (ks.map (·.cmp))) id]
  · rfl
  intro j hj
  rw [inOrder, Bool.and_eq_true] at h
  obtain ⟨lo, hi, h, h1, h2⟩ := allT_spec _ _ _ h.2 j (by omega)
  have := nextBlocks_spec _ ks hi lo (fun e => List.all_eq_true.mp e) h j hj h1 h2
  rw [before_iff]
  show lexCmp _ (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩ = .lt ∨ lexCmp _ (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩ = .eq ∧ j < j + 1
  cases e : lexCmp (ks.map (·.cmp)) (⟨j, by omega⟩ : Fin n) ⟨j + 1, hj⟩ with
  | lt => exact .inl rfl
  | eq => exact .inr ⟨rfl, by omega⟩
  | gt => exact absurd e this

end Tabulean
