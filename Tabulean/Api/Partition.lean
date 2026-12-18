import Tabulean.Api.GroupCode
import Tabulean.Compute.Cells
import Tabulean.Compute.SortPar

/-! # A partição de cada linha

`partsOf cs` numera as linhas: duas têm o mesmo número exatamente quando são iguais em `cs`
(`Parts.For`). Os números são os de `Cols.gidCol`, que confere a numeração numa passada. Aqui entram o
limite `ng`, para guardar um estado por partição num buffer, e o caso sem chaves, em que há uma
partição só. Chaves inteiras de faixa pequena são numeradas por tabelas, sem hash (`Parts.ofCols?`). -/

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

/-- A partir dos números, com o limite conferido. -/
def ofGid (gid : Buf UInt32 n) (T : Nat) : Option (Parts n) :=
  let ng := (maxId gid T).toNat + 1
  if hs : ng * 8 < USize.size then
    if h : allRows (fun i => (gid.get i).toNat < ng) T = true then
      some { ng, small := hs, gid, lt := fun i => by simpa using allRows_spec _ _ h i }
    else none
  else none

theorem gid_ofGid {gid : Buf UInt32 n} {T : Nat} {p : Parts n} (e : ofGid gid T = some p) : p.gid = gid := by
  unfold ofGid at e
  simp only at e
  split at e
  · split at e
    · cases e; rfl
    · cases e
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

/-- A numeração das linhas pela posição `slot`, com a primeira linha de cada número em ordem crescente. -/
@[inline] def dense {n : Nat} (slot : Fin n → UInt64) (R : Nat) (hs : ∀ i, (slot i).toNat < R) (h : n * 8 < USize.size) (hn : n < 2 ^ 32)
    (hR : R * 8 < USize.size) (hR' : R < 2 ^ 32) (T : Nat) : Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (slot i == slot j) } :=
  have hc : ∀ i, (slot i).toUSize.toNat = (slot i).toNat := fun i => by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by have := hs i; show _ < USize.size; omega)
  let first : Buf UInt32 R := Cells.fold (fun i => (slot i).toUSize) (fun i => by rw [hc]; exact hs i) firstNZ 0 (fun i => UInt32.ofNat (i.val + 1))
    (by show R * 4 < _; omega) (by omega) T
  let (keys, idx, k) := usadas first.bytes 0 (USize.ofNat R) (zeros64 R) (zeros32 R) 0
  let inv := Radix.sortPairsSeq keys idx k
  let lut := inverte inv 0 k (zeros32 R)
  let ng := k.toNat
  if hng : ng * 8 < USize.size ∧ allRows (n := R) (fun s => first.get s == 0 ||
      ((rd32 lut (USize.ofNat s.val)).toNat < ng && rd32 inv (rd32 lut (USize.ofNat s.val)).toUSize == UInt32.ofNat s.val)) 1 = true then
    have key : ∀ i, (rd32 lut (slot i).toUSize).toNat < ng ∧ rd32 inv (rd32 lut (slot i).toUSize).toUSize = UInt32.ofNat (slot i).toNat := fun i => by
      have hne : first.get ⟨(slot i).toNat, hs i⟩ ≠ 0 := by
        rw [Cells.get_fold _ _ _ _ _ _ _ _ (fun a b c => by unfold firstNZ; by_cases h : a == 0 <;> simp [h]) (fun a => rfl)
          (fun a => by unfold firstNZ; split <;> simp_all)]
        refine foldl_firstNZ _ _ _ (.inr ⟨i, by simp [hc], fun e => ?_⟩)
        have := congrArg UInt32.toNat e
        rw [UInt32.toNat_ofNat_of_lt' (by have := i.isLt; show _ < 2 ^ 32; omega)] at this
        simp at this
      have e : USize.ofNat (slot i).toNat = (slot i).toUSize := by
        apply USize.toNat_inj.mp
        rw [hc, toNat_ofNat_lt (by have := hs i; omega)]
      have := allRows_spec _ _ hng.2 ⟨(slot i).toNat, hs i⟩
      simpa only [beq_eq_false_iff_ne.mpr hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, e] using this
    some ⟨{ ng, small := hng.1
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
  else none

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
    (hR : R * 8 < USize.size) (hR' : R < 2 ^ 32) (T : Nat) : Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (slot i == slot j) } :=
  if cru && decide (4 * (R * R) ≤ n) then some (direta slot R hs h hR hR' T) else dense slot R hs h hn hR hR' T

/-- O menor e o maior código das linhas válidas, na ordem dos inteiros com sinal. -/
def range {n : Nat} (b : Buf UInt64 n) (v : Option (Bitmap n)) (T : Nat) : UInt64 × UInt64 :=
  let bloco (f : (hi : USize) → hi.toNat ≤ n → USize → UInt64 × UInt64) (q : Fin T) : UInt64 × UInt64 :=
    let hi := USize.ofNat (cut n T (q.val + 1))
    if hhi : hi.toNat ≤ n then f hi hhi (USize.ofNat (cut n T q.val)) else (0xFFFFFFFFFFFFFFFF, 0)
  let junta (a r : UInt64 × UInt64) : UInt64 × UInt64 := (if r.1 < a.1 then r.1 else a.1, if a.2 < r.2 then r.2 else a.2)
  match v with
  | none => parCombine T (bloco fun hi hhi lo => Hash.keyRange (fun i => b.get i ^^^ 0x8000000000000000) (fun _ => true) lo hi hhi 0xFFFFFFFFFFFFFFFF 0)
      junta (0xFFFFFFFFFFFFFFFF, 0) T
  | some v => parCombine T (bloco fun hi hhi lo => Hash.keyRange (fun i => b.get i ^^^ 0x8000000000000000) v.get lo hi hhi 0xFFFFFFFFFFFFFFFF 0)
      junta (0xFFFFFFFFFFFFFFFF, 0) T

/-- A numeração de uma coluna de inteiros, se a faixa dos valores for pequena perto do número de linhas. Os nulos ficam numa posição só. -/
def ofInts {t : DType} (ht : t ≠ .utf8) (h128 : t.prim ≠ .int128) {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (cru : Bool := false) :
    Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  let b := c.codes h
  let (mn, mx) := range b c.valid T
  let r := mx - mn + 1
  let mn := mn ^^^ 0x8000000000000000
  let R := r.toNat + 1
  if hR : n < 2 ^ 32 ∧ 16 * R ≤ n ∧ r.toNat < 2 ^ 32 then
    have hcode : ∀ i j, c.validAt i = true → c.validAt j = true → (b.get i == b.get j) = (c.get i == c.get j) := fun i j hi hj => by
      simp only [b, Column.get_codes]
      rw [t.code_eq ht h128, c.get_eq_validAt, c.get_eq_validAt, hi, hj]; rfl
    match hv : c.valid with
    | none =>
      if hb : allRows (fun i => b.get i - mn < r) T = true then
        (numera cru (fun i => b.get i - mn) R (fun i => by
          have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (allRows_spec _ _ hb i)); omega) h hR.1 (by omega) (by omega) T).map fun p => ⟨p.1, fun i j => by
            have hva : ∀ i, c.validAt i = true := fun i => by simp [Column.validAt, hv]
            rw [p.2, ← hcode i j (hva i) (hva j), Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            exact UInt64.sub_left_inj _⟩
      else none
    | some v =>
      if hb : allRows (fun i => !v.get i || b.get i - mn < r) T = true then
        have hb : ∀ i, v.get i = true → (b.get i - mn).toNat < r.toNat := fun i hi => by
          have := allRows_spec _ _ hb i
          rw [hi] at this
          exact UInt64.lt_iff_toNat_lt.mp (by simpa using this)
        (numera cru (fun i => if v.get i then b.get i - mn else r) R (fun i => by
          split
          · rename_i hi; have := hb i hi; omega
          · omega) h hR.1 (by omega) (by omega) T).map fun p => ⟨p.1, fun i j => by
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
  else none

/-- `ofInts`, para os tipos inteiros. -/
def ofCol? {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (cru : Bool := false) :
    Option { p : Parts n // ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) } :=
  match t, c with
  | .int64, c => ofInts (by decide) (by decide) c h T cru
  | .int32, c => ofInts (by decide) (by decide) c h T cru
  | .int8, c => ofInts (by decide) (by decide) c h T cru
  | .int16, c => ofInts (by decide) (by decide) c h T cru
  | .uint8, c => ofInts (by decide) (by decide) c h T cru
  | .uint16, c => ofInts (by decide) (by decide) c h T cru
  | .uint32, c => ofInts (by decide) (by decide) c h T cru
  | .uint64, c => ofInts (by decide) (by decide) c h T cru
  | .timestamp, c => ofInts (by decide) (by decide) c h T cru
  | .date, c => ofInts (by decide) (by decide) c h T cru
  | .timestampMs, c => ofInts (by decide) (by decide) c h T cru
  | .timestampNs, c => ofInts (by decide) (by decide) c h T cru
  | .time, c => ofInts (by decide) (by decide) c h T cru
  | .decimal p s ok, c => ofInts (t := .decimal p s ok) (by intro h; cases h) (by intro h; cases h) c h T cru
  | .bool, c => ofInts (by decide) (by decide) c h T cru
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
    let r := if cru then some (direta (fun i => (p.gid.get i * m + q.gid.get i).toUInt64) (p.ng * q.ng) hs h (by omega) (by omega) T)
      else dense (fun i => (p.gid.get i * m + q.gid.get i).toUInt64) (p.ng * q.ng) hs h hR.1 (by omega) (by omega) T
    r.map fun r => ⟨r.1, fun i j => by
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

/-- Numera as partições de `cs`, com até `T` tarefas. `none` se alguma conferência falhar. -/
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
