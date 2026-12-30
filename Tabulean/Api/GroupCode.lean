import Tabulean.Api.GroupChain
import Tabulean.IO.Bytes
import Tabulean.Compute.TextCode
import Tabulean.Compute.KeyMax
import Tabulean.Compute.TextHash
import Tabulean.Compute.GroupFind
import Tabulean.Proof.FindJoin

/-! # Número de grupo por linha

O kernel `groupAgg` agrupa por **uma** coluna de largura fixa. Para várias chaves, ou texto, aqui
cada linha recebe o número do seu grupo (`Cols.gidCol`), e o kernel agrupa por esse número.

O número é uma função (`GroupFind.find`) de uma palavra de 64 bits por linha, e está provado que números iguais têm palavras iguais
(`GroupFind.build_spec`). Há dois casos:

* As chaves cabem inteiras em 64 bits (`exact?`): uma coluna de números, ou várias cujas faixas multiplicadas cabem (`Pack`). Palavras iguais são
  linhas iguais, e não há o que conferir.
* Não cabem: a palavra é um hash, e duas chaves diferentes podem ter o mesmo. Cada linha é comparada **uma vez**, com a primeira do seu grupo
  (`KeyView.check`): isto faz parte de agrupar por hash. Se alguma for diferente, a API usa outra semente e, por fim, agrupa como antes
  (`GroupBy.aggHash`). -/

namespace Tabulean

/-- Abaixo disto, uma tarefa só. -/
def GroupBy.minParRows : Nat := 65536

/-- Todas as agregações têm como sair de tabelas e de cálculos por grupo, sem listas? -/
def Aggs.allKern {σ : Schema} : {α : Schema} → Aggs σ α → Bool
  | [], .nil => true
  | _ :: _, .cons _ a rest => (a.kern.isSome || a.group.isSome) && rest.allKern

/-! ## Igualdade de textos pelos bytes -/

namespace TextBuf
variable {n : Nat}

/-- As palavras de 8 bytes inteiras de `b[p, pe)` e `b[q, qe)` são iguais? -/
def eqWords (b : ByteArray) (p pe q qe : USize) (hp : pe.toNat ≤ b.size) (hq : qe.toNat ≤ b.size) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : p.toNat + 8 ≤ pe.toNat ∧ q.toNat + 8 ≤ qe.toNat then
      b.ugetUInt64LE p (by omega) == b.ugetUInt64LE q (by omega) && eqWords b (p + 8) pe (q + 8) qe hp hq k
    else true

theorem eqWords_spec (b : ByteArray) (pe qe : USize) (hp : pe.toNat ≤ b.size) (hq : qe.toNat ≤ b.size) (k : Nat) :
    ∀ (p q : USize), pe.toNat - p.toNat = qe.toNat - q.toNat → eqWords b p pe q qe hp hq k = true → ∀ i, p.toNat + i / 8 * 8 + 8 ≤ pe.toNat →
      Utf8.byteAt b (p.toNat + i) = Utf8.byteAt b (q.toNat + i) := by
  induction k with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro p q he h i hi
    unfold eqWords at h
    rw [dite_eq_left (by omega), Bool.and_eq_true] at h
    have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
    have hp8 : (p + 8).toNat = p.toNat + 8 := by
      have := pe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
    have hq8 : (q + 8).toNat = q.toNat + 8 := by
      have := qe.toNat_lt_size; rw [usize_toNat_add_lt _ _ (by rw [e8]; omega), e8]
    by_cases h8 : i < 8
    · have := Utf8.bytes_of_word (by omega) (by omega) (beq_iff_eq.mp h.1) i h8
      unfold Utf8.byteAt
      rw [dif_pos (by omega), dif_pos (by omega)]; exact this
    · have := ih (p + 8) (q + 8) (by omega) h.2 (i - 8) (by omega)
      rwa [hp8, hq8, show p.toNat + 8 + (i - 8) = p.toNat + i by omega, show q.toNat + 8 + (i - 8) = q.toNat + i by omega] at this

/-- `b[p, pe) = b[q, qe)`, para trechos do mesmo tamanho? De 8 em 8 bytes; a última palavra pode repetir bytes da
anterior. -/
def eqBytes (b : ByteArray) (p pe q qe : USize) (hp : pe.toNat ≤ b.size) (hq : qe.toNat ≤ b.size) : Bool :=
  if h : 8 ≤ pe.toNat - p.toNat ∧ 8 ≤ qe.toNat - q.toNat then
    have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
    have hp8 : (pe - 8).toNat = pe.toNat - 8 := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8]
    have hq8 : (qe - 8).toNat = qe.toNat - 8 := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8]
    b.ugetUInt64LE (pe - 8) (by omega) == b.ugetUInt64LE (qe - 8) (by omega) && eqWords b p pe q qe hp hq (pe.toNat - p.toNat)
  else Utf8.cmpU b b p pe q qe hp hq == .eq

theorem eqBytes_spec (b : ByteArray) (p pe q qe : USize) (hp hq) (he : pe.toNat - p.toNat = qe.toNat - q.toNat) (hpe : p.toNat ≤ pe.toNat)
    (hqe : q.toNat ≤ qe.toNat) (h : eqBytes b p pe q qe hp hq = true) (i : Nat) (hi : i < pe.toNat - p.toNat) :
    Utf8.byteAt b (p.toNat + i) = Utf8.byteAt b (q.toNat + i) := by
  unfold eqBytes at h
  split at h
  · rename_i h8
    have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
    have hp8 : (pe - 8).toNat = pe.toNat - 8 := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8]
    have hq8 : (qe - 8).toNat = qe.toNat - 8 := by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8]
    simp only [Bool.and_eq_true] at h
    by_cases hw : p.toNat + i / 8 * 8 + 8 ≤ pe.toNat
    · exact eqWords_spec b pe qe hp hq _ p q he h.2 i hw
    · have := Utf8.bytes_of_word (by omega) (by omega) (beq_iff_eq.mp h.1) (i - (pe.toNat - p.toNat - 8)) (by omega)
      unfold Utf8.byteAt
      rw [dif_pos (by omega), dif_pos (by omega)]
      simpa only [hp8, hq8, show pe.toNat - 8 + (i - (pe.toNat - p.toNat - 8)) = p.toNat + i by omega,
        show qe.toNat - 8 + (i - (pe.toNat - p.toNat - 8)) = q.toNat + i by omega] using this
  · rw [Utf8.cmpU_eq, Utf8.cmpGo_eq] at h
    have e : b.extract p.toNat pe.toNat = b.extract q.toNat qe.toNat := Std.LawfulEqCmp.eq_of_compare (beq_iff_eq.mp h)
    have h1 : i < (b.extract p.toNat pe.toNat).size := by rw [ByteArray.size_extract]; omega
    have h2 : i < (b.extract q.toNat qe.toNat).size := by rw [ByteArray.size_extract]; omega
    have : (b.extract p.toNat pe.toNat)[i] = (b.extract q.toNat qe.toNat)[i] := by congr 1
    simp only [ByteArray.getElem_extract] at this
    unfold Utf8.byteAt
    rw [dif_pos (by omega), dif_pos (by omega)]; exact this

/-- Bytes da linha `i`. -/
def slice (s : TextBuf n) (i : Fin n) : ByteArray := s.data.extract (s.start i) (s.stop i)

/-- Mesmos bytes nas linhas `i` e `j`, sem alocar. -/
@[inline] def sameBytes (s : TextBuf n) (i j : Fin n) : Bool :=
  let a := s.start i
  let a' := s.stop i
  let b := s.start j
  let b' := s.stop j
  if h : (a ≤ a' ∧ a' ≤ s.data.size) ∧ b ≤ b' ∧ b' ≤ s.data.size then
    a' - a == b' - b && eqBytes s.data (USize.ofNat a) (USize.ofNat a') (USize.ofNat b) (USize.ofNat b')
      (by rw [toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.stop_lt i) USize.le_size)]; exact h.1.2)
      (by rw [toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.stop_lt j) USize.le_size)]; exact h.2.2)
  else false

theorem sameBytes_spec (s : TextBuf n) (i j : Fin n) (h : s.sameBytes i j = true) : s.slice i = s.slice j := by
  unfold sameBytes at h
  simp only at h
  split at h
  · rename_i hb
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h3, h4⟩ := h
    have e1 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.start_lt i) USize.le_size)
    have e2 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.stop_lt i) USize.le_size)
    have e3 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.start_lt j) USize.le_size)
    have e4 := toNat_ofNat_lt (Nat.lt_of_lt_of_le (s.stop_lt j) USize.le_size)
    apply ByteArray.ext_getElem
    · simp only [slice, ByteArray.size_extract]; omega
    · intro k hk hk'
      simp only [slice, ByteArray.size_extract] at hk hk'
      have := eqBytes_spec _ _ _ _ _ _ _ (by omega) (by omega) (by omega) h4 k (by omega)
      rw [e1, e3] at this
      unfold Utf8.byteAt at this
      rw [dif_pos (by omega), dif_pos (by omega)] at this
      simp only [slice, ByteArray.getElem_extract]
      exact this
  · cases h

/-- Bytes iguais e UTF-8 válido: o mesmo texto. -/
theorem load_eq_of (s : TextBuf n) (i j : Fin n) (h : s.slice i = s.slice j)
    (hv : (String.fromUTF8? (s.slice j)).isSome = true) : s.load i = s.load j := by
  unfold load Utf8.decode
  rw [show s.data.extract (s.start i) (s.stop i) = s.data.extract (s.start j) (s.stop j) from h]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  rw [show String.fromUTF8? (s.data.extract (s.start j) (s.stop j)) = some x from hx]

end TextBuf

/-! ## Textos curtos -/

/-- Uma coluna de inteiros que separa as linhas como a coluna de texto `c`. -/
structure ShortKey {n : Nat} (c : Column .utf8 n) where
  t : DType
  ne : t ≠ .utf8
  k : Column t n
  eq : ∀ i j, (k.get i == k.get j) = (c.get i == c.get j)

/-- O código de cada linha, `0` nas nulas: assim a coluna de inteiros não precisa de nulos. `mx` é o limite de bytes. -/
@[inline] def Column.codeOf {n : Nat} (s : TextBuf n) (valid : Fin n → Bool) (hd : (USize.ofNat s.data.size).toNat = s.data.size) (mx : USize)
    (h : n * 8 < USize.size) (i : Fin n) : UInt64 :=
  if valid i then
    TextCode.rowCode s (USize.ofNat s.data.size) hd mx (USize.ofNat i.val) (by rw [toNat_ofNat_lt (by have := i.isLt; omega)]; exact i.isLt)
  else 0

theorem Column.codeOf_spec {n : Nat} (c : Column .utf8 n) (s : TextBuf n) (hl : StrBuf.text? c.data = some s) (hs : s.clean = true) (hd) (mx : USize) (hmx : mx.toNat ≤ 7)
    (h : n * 8 < USize.size) (ok : ∀ i, codeOf s (validOf c.valid) hd mx h i ≠ TextCode.badCode) :
    (∀ i, (codeOf s (validOf c.valid) hd mx h i).toNat < 2 * 256 ^ mx.toNat + 1) ∧
    ∀ i j, (codeOf s (validOf c.valid) hd mx h i).toNat = (codeOf s (validOf c.valid) hd mx h j).toNat ↔ c.get i = c.get j := by
  have e : ∀ i : Fin n, (⟨(USize.ofNat i.val).toNat, by rw [toNat_ofNat_lt (by have := i.isLt; omega)]; exact i.isLt⟩ : Fin n) = i :=
    fun i => Fin.ext (toNat_ofNat_lt (by have := i.isLt; omega))
  have key : ∀ i : Fin n, (validOf c.valid i = true ∧ s.rowOk i = true ∧ s.stop i - s.start i ≤ mx.toNat ∧
      (codeOf s (validOf c.valid) hd mx h i).toNat = TextCode.codeNat s.data (s.start i) (s.stop i - s.start i) + 1) ∨
      (validOf c.valid i = false ∧ (codeOf s (validOf c.valid) hd mx h i).toNat = 0) := by
    intro i
    have hb := ok i
    unfold codeOf at hb ⊢
    cases hv : validOf c.valid i with
    | false => right; exact ⟨rfl, by simp⟩
    | true =>
      left
      simp only [hv, ite_true] at hb ⊢
      have := TextCode.rowCode_spec s _ hd mx hmx _ (by rw [toNat_ofNat_lt (by have := i.isLt; omega)]; exact i.isLt) hb
      rw [e i] at this
      exact ⟨trivial, this⟩
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rcases key i with ⟨_, _, h1, h2⟩ | ⟨_, h2⟩
    · have := TextCode.codeNat_lt s.data (s.stop i - s.start i) (s.start i)
      have := Nat.pow_le_pow_right (n := 256) (by decide) h1
      omega
    · omega
  · rw [Column.get_eq_validAt, Column.get_eq_validAt, ← validOf_eq,
      show DType.load .utf8 c.data = s.load from funext fun i => (StrBuf.load_text? hl i).symm]
    rcases key i with ⟨v1, o1, _, h1⟩ | ⟨v1, h1⟩ <;> rcases key j with ⟨v2, o2, _, h2⟩ | ⟨v2, h2⟩ <;> rw [h1, h2, v1, v2]
    · simp only [ite_true, Option.some.injEq, Nat.add_right_cancel_iff]
      exact TextCode.code_load hs o1 o2
    · simp
    · simp
    · simp

/-- Textos de até 3 bytes, em 32 bits. -/
def Column.shortKey32? {n : Nat} (c : Column .utf8 n) (s : TextBuf n) (hl : StrBuf.text? c.data = some s) (hs : s.clean = true) (h : n * 8 < USize.size) (T : Nat) : Option (ShortKey c) :=
  if hd : (USize.ofNat s.data.size).toNat = s.data.size ∧ n < 2 ^ 31 then
    let b : Buf UInt32 n := match c.valid with
      | none => Buf.ofFnT n (fun i => (codeOf s (fun _ => true) hd.1 3 h i).toUInt32) (by show _ * 4 < _; omega) T
      | some v => Buf.ofFnT n (fun i => (codeOf s (fun i => v.get i) hd.1 3 h i).toUInt32) (by show _ * 4 < _; omega) T
    if hb : (KeyMax.keyMax (fun k h => b.getOff 0 (USize.ofNat 0) rfl k (by omega)) hd.2 T).1 < 0xFFFFFFFF then
      some ⟨.int32, by decide, ⟨b, none⟩, fun i j => by
        have e3 : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
        have gb : ∀ i, b.get i = (codeOf s (validOf c.valid) hd.1 3 h i).toUInt32 := by
          intro i
          show Buf.get (match c.valid with | none => _ | some v => _) i = _
          cases c.valid <;> simp only [Buf.get_ofFnT] <;> rfl
        have lt : ∀ i, b.get i < 0xFFFFFFFF := fun i =>
          UInt32.lt_of_le_of_lt ((KeyMax.keyMax_spec _ (fun i => b.get i) (fun k h => by rw [Buf.getOff_eq]; congr 1; exact Fin.ext (Nat.zero_add _)) hd.2 T).1 i) hb
        have S := c.codeOf_spec s hl hs hd.1 3 (by rw [e3]; decide) h (fun i hbad => by
          have := lt i
          rw [gb i, show codeOf s (validOf c.valid) hd.1 3 h i = _ from hbad] at this
          exact absurd this (by decide))
        have small : ∀ i, (b.get i).toNat = (codeOf s (validOf c.valid) hd.1 3 h i).toNat := fun i => by
          have : (codeOf s (validOf c.valid) hd.1 3 h i).toNat < 2 * 256 ^ 3 + 1 := by have := S.1 i; rwa [e3] at this
          rw [gb i, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
        show (some (b.get i).toInt32 == some (b.get j).toInt32) = _
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq (α := Option String)]
        refine Iff.trans ?_ (S.2 i j)
        rw [← small, ← small]
        constructor
        · intro e; rw [show b.get i = b.get j by simpa using congrArg Int32.toUInt32 (Option.some.inj e)]
        · intro e; rw [UInt32.toNat_inj.mp e]⟩
    else none
  else none

/-- Textos de até 7 bytes, em 64 bits. -/
def Column.shortKey64? {n : Nat} (c : Column .utf8 n) (s : TextBuf n) (hl : StrBuf.text? c.data = some s) (hs : s.clean = true) (h : n * 8 < USize.size) (T : Nat) : Option (ShortKey c) :=
  if hd : (USize.ofNat s.data.size).toNat = s.data.size then
    let b : Buf UInt64 n := match c.valid with
      | none => Buf.ofFnT n (fun i => codeOf s (fun _ => true) hd 7 h i) h T
      | some v => Buf.ofFnT n (fun i => codeOf s (fun i => v.get i) hd 7 h i) h T
    if hb : allRows (fun i => b.get i != TextCode.badCode) T = true then
      some ⟨.int64, by decide, ⟨b, none⟩, fun i j => by
        have e7 : (7 : USize).toNat = 7 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
        have gb : ∀ i, b.get i = codeOf s (validOf c.valid) hd 7 h i := by
          intro i
          show Buf.get (match c.valid with | none => _ | some v => _) i = _
          cases c.valid <;> simp only [Buf.get_ofFnT] <;> rfl
        have S := c.codeOf_spec s hl hs hd 7 (by rw [e7]; decide) h (fun i hbad => by
          have := allRows_spec _ _ hb i
          rw [gb i, show codeOf s (validOf c.valid) hd 7 h i = _ from hbad] at this
          simp at this)
        show (some (b.get i).toInt64 == some (b.get j).toInt64) = _
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq (α := Option String)]
        refine Iff.trans ?_ (S.2 i j)
        rw [gb i, gb j, UInt64.toNat_inj]
        exact ⟨fun e => by simpa using congrArg Int64.toUInt64 (Option.some.inj e), fun e => by rw [e]⟩⟩
    else none
  else none

/-- A coluna de textos curtos como coluna de inteiros. `none` se algum tiver mais de 7 bytes, ou se o texto não for UTF-8 válido.
As primeiras linhas são vistas antes, para desistir cedo e escolher o tamanho do código (sempre 64 bits se `estreito` for falso). -/
def Column.shortKey? {n : Nat} (c : Column .utf8 n) (h : n * 8 < USize.size) (T : Nat) (estreito : Bool := true) : Option (ShortKey c) :=
  match hl : StrBuf.text? c.data with
  | none => none
  | some s =>
  let maior := (List.range 64).foldl (fun m k => if hk : k < n then if validOf c.valid ⟨k, hk⟩ then max m (s.stop ⟨k, hk⟩ - s.start ⟨k, hk⟩) else m else m) 0
  if 7 < maior then none
  else if hs : s.clean = true then
    match if estreito && decide (maior ≤ 3) then c.shortKey32? s hl hs h T else none with
    | some r => some r
    | none => c.shortKey64? s hl hs h T
  else none

/-! ## As colunas-chave, como os laços as leem -/

/-- Uma coluna-chave: códigos de 64 bits que decidem a igualdade, ou texto. `boxes` é o texto fora do layout Arrow: `check` o recusa. -/
inductive KeyView (n : Nat) where
  | code (b : Buf UInt64 n) (v : Option (Bitmap n))
  | text (s : TextBuf n) (v : Option (Bitmap n))
  | boxes (s : StrBuf n) (v : Option (Bitmap n))

namespace KeyView
variable {n : Nat}

/-- Posição `g` da lista de representantes; fora de faixa vira 0. -/
@[inline] def rep (first : ByteArray) (h0 : 0 < n) (g : UInt32) : Fin n :=
  let r := (Raw.rd32 first g.toUSize).toNat
  if h : r < n then ⟨r, h⟩ else ⟨0, h0⟩

@[inline] def nullCode : UInt64 := 0x9E3779B97F4A7C15

/-- Hash dos bytes da linha `i`. Só depende deles (`textHash_congr`). -/
@[inline] def textHash (z : UInt64) (s : TextBuf n) (i : Fin n) : UInt64 :=
  if h : s.start i ≤ s.stop i ∧ s.stop i ≤ s.data.size then Utf8.hashAt s.data (s.start i) (s.stop i) h.1 h.2 (s.stop_lt i) z else 0

theorem textHash_congr (z : UInt64) (s : TextBuf n) (i j : Fin n) (hi : s.start i ≤ s.stop i ∧ s.stop i ≤ s.data.size)
    (hj : s.start j ≤ s.stop j ∧ s.stop j ≤ s.data.size) (h : s.slice i = s.slice j) : textHash z s i = textHash z s j := by
  unfold textHash
  rw [dif_pos hi, dif_pos hj]
  exact Utf8.hashAt_congr _ _ _ _ _ _ hi.1 hj.1 _ _ _ _ h z

/-- Junta a coluna ao hash das linhas. `z` é a semente. -/
def addHash (z : UInt64) (h : n * 8 < USize.size) (acc : Option (Buf UInt64 n)) (w : KeyView n) (T : Nat) : Buf UInt64 n :=
  match acc, w with
  | none, .boxes .. => Buf.ofFnT n (fun _ => 0) h T
  | some a, .boxes .. => Buf.ofFnT n (fun i => Chain.mix (a.get i ^^^ z) + 0) h T
  | none, .code b none => b
  | none, .code b (some v) => Buf.ofFnT n (fun i => if v.get i then b.get i else nullCode ^^^ z) h T
  | none, .text s none => Buf.ofFnT n (fun i => textHash z s i) h T
  | none, .text s (some v) => Buf.ofFnT n (fun i => if v.get i then textHash z s i else nullCode ^^^ z) h T
  | some a, .code b none => Buf.ofFnT n (fun i => Chain.mix (a.get i ^^^ z) + b.get i) h T
  | some a, .code b (some v) => Buf.ofFnT n (fun i => Chain.mix (a.get i ^^^ z) + if v.get i then b.get i else nullCode ^^^ z) h T
  | some a, .text s none => Buf.ofFnT n (fun i => Chain.mix (a.get i ^^^ z) + textHash z s i) h T
  | some a, .text s (some v) => Buf.ofFnT n (fun i => Chain.mix (a.get i ^^^ z) + if v.get i then textHash z s i else nullCode ^^^ z) h T

/-- As linhas `i` e `j` têm o mesmo valor nesta coluna. -/
def Same (w : KeyView n) (i j : Fin n) : Prop :=
  match w with
  | .code b v => validOf v i = validOf v j ∧ (validOf v i = true → b.get i = b.get j)
  | .text s v => validOf v i = validOf v j ∧ (validOf v i = true → s.load i = s.load j)
  | .boxes s v => validOf v i = validOf v j ∧ (validOf v i = true → s.load i = s.load j)

/-- O texto da linha `r` é UTF-8 válido? Se os bytes da coluna já são conhecidos, basta ver onde a linha começa e termina. -/
def okText (s : TextBuf n) (r : Fin n) : Bool :=
  match s.facts with
  | .unknown => (String.fromUTF8? (s.slice r)).isSome
  | _ => s.rowOk r || (String.fromUTF8? (s.slice r)).isSome

theorem okText_spec {s : TextBuf n} {r : Fin n} (h : okText s r = true) : (String.fromUTF8? (s.slice r)).isSome = true := by
  have key : s.clean = true → (s.rowOk r || (String.fromUTF8? (s.slice r)).isSome) = true → (String.fromUTF8? (s.slice r)).isSome = true := fun hc h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := TextBuf.rowOk_iff h
      have hv := Utf8.extract_valid (TextBuf.valid_of_clean hc) h1 h2 h3 h4
      unfold TextBuf.slice String.fromUTF8?
      rw [dite_eq_left hv]; rfl
    · exact h
  unfold okText at h
  cases hf : s.facts with
  | unknown => rw [hf] at h; exact h
  | utf8 k => rw [hf] at h; exact key (by unfold TextBuf.clean; rw [hf]) h
  | ascii k => rw [hf] at h; exact key (by unfold TextBuf.clean; rw [hf]) h

/-- A linha `i` tem os bytes da representante `r`? Se ela é a própria, não há o que comparar. -/
@[inline] def sameText (s : TextBuf n) (i r : Fin n) : Bool :=
  if i.val == r.val then decide (s.start i ≤ s.stop i) && decide (s.stop i ≤ s.data.size) else s.sameBytes i r

theorem sameText_spec {s : TextBuf n} {i r : Fin n} (h : sameText s i r = true) : (s.start i ≤ s.stop i ∧ s.stop i ≤ s.data.size) ∧ s.slice i = s.slice r := by
  unfold sameText at h
  split at h
  · rename_i e
    have e : i = r := Fin.ext (by simpa using e)
    exact ⟨by simpa using h, by rw [e]⟩
  · refine ⟨?_, s.sameBytes_spec _ _ h⟩
    unfold TextBuf.sameBytes at h
    simp only at h
    split at h
    · rename_i hb; exact hb.1
    · cases h

/-- Cada linha é igual à representante do seu grupo, nesta coluna? `ng` é o número de grupos. -/
def check (w : KeyView n) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (T : Nat) : Bool :=
  match w with
  | .code b none => allRows (fun i => b.get i == b.get (rep first h0 (gid.get i))) T
  | .code b (some v) => allRows (fun i =>
      let r := rep first h0 (gid.get i)
      if v.get i then v.get r && b.get i == b.get r else !v.get r) T
  | .text s none => allRows (n := ng) (fun g => okText s (rep first h0 (UInt32.ofNat g.val))) T &&
      allRows (fun i => sameText s i (rep first h0 (gid.get i))) T
  | .text s (some v) => allRows (n := ng) (fun g => let r := rep first h0 (UInt32.ofNat g.val); !v.get r || okText s r) T &&
      allRows (fun i =>
        let r := rep first h0 (gid.get i)
        if v.get i then v.get r && sameText s i r else !v.get r) T
  | .boxes .. => false

/-- O que `check` diz de um texto. -/
theorem check_text (s : TextBuf n) (v : Option (Bitmap n)) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (hg : ∀ i, (gid.get i).toNat < ng) (T : Nat)
    (h : (KeyView.text s v).check gid first h0 ng T = true) (i : Fin n) : validOf v i = validOf v (rep first h0 (gid.get i)) ∧ (validOf v i = true →
      (s.start i ≤ s.stop i ∧ s.stop i ≤ s.data.size) ∧ s.slice i = s.slice (rep first h0 (gid.get i)) ∧
        (String.fromUTF8? (s.slice (rep first h0 (gid.get i)))).isSome = true) := by
  have eg : UInt32.ofNat (gid.get i).toNat = gid.get i := by simp
  cases v with
  | none =>
    simp only [check, Bool.and_eq_true] at h
    have h1 := allRows_spec _ _ h.1 ⟨_, hg i⟩
    have h2 := sameText_spec (allRows_spec _ _ h.2 i)
    simp only [eg] at h1
    exact ⟨rfl, fun _ => ⟨h2.1, h2.2, okText_spec h1⟩⟩
  | some v =>
    simp only [check, Bool.and_eq_true] at h
    have h1 := allRows_spec _ _ h.1 ⟨_, hg i⟩
    have h2 := allRows_spec _ _ h.2 i
    simp only [eg] at h1
    show v.get i = v.get _ ∧ (v.get i = true → _)
    split at h2
    · rename_i hv
      rw [Bool.and_eq_true] at h2
      have h3 := sameText_spec h2.2
      rw [h2.1] at h1
      exact ⟨by rw [hv, h2.1], fun _ => ⟨h3.1, h3.2, okText_spec (by simpa using h1)⟩⟩
    · rename_i hv
      have hv : v.get i = false := by simpa using hv
      exact ⟨by rw [hv]; simpa using h2.symm, fun h => by rw [hv] at h; cases h⟩

theorem check_spec (w : KeyView n) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (hg : ∀ i, (gid.get i).toNat < ng) (T : Nat)
    (h : w.check gid first h0 ng T = true) (i : Fin n) : w.Same i (rep first h0 (gid.get i)) := by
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
  | .text s v, h =>
    obtain ⟨h1, h2⟩ := check_text s v gid first h0 ng hg T h i
    exact ⟨h1, fun hv => s.load_eq_of _ _ (h2 hv).2.1 (h2 hv).2.2⟩

/-- O que a coluna põe no hash da linha `i`. -/
def val (z : UInt64) (w : KeyView n) (i : Fin n) : UInt64 :=
  match w with
  | .code b v => if validOf v i then b.get i else nullCode ^^^ z
  | .text s v => if validOf v i then textHash z s i else nullCode ^^^ z
  | .boxes .. => 0

theorem get_addHash (z : UInt64) (h : n * 8 < USize.size) (acc : Option (Buf UInt64 n)) (w : KeyView n) (T : Nat) (i : Fin n) :
    (w.addHash z h acc T).get i = match acc with | none => w.val z i | some a => Chain.mix (a.get i ^^^ z) + w.val z i := by
  cases acc <;> cases w <;> rename_i v <;> cases v <;> simp only [addHash, val, validOf, Buf.get_ofFnT, ite_true] <;> rfl

/-- Linhas que somam o mesmo ao mesmo hash continuam iguais. -/
theorem addHash_congr (z : UInt64) (h : n * 8 < USize.size) (acc : Option (Buf UInt64 n)) (w : KeyView n) (T : Nat) (i j : Fin n)
    (ha : ∀ a, acc = some a → a.get i = a.get j) (hw : w.val z i = w.val z j) : (w.addHash z h acc T).get i = (w.addHash z h acc T).get j := by
  rw [get_addHash, get_addHash, hw]
  cases acc with
  | none => rfl
  | some a => simp only [ha a rfl]

/-- Os bytes da linha `i` são os do texto dela. -/
theorem load_bytes (s : TextBuf n) (i : Fin n) (hv : (String.fromUTF8? (s.slice i)).isSome = true) :
    (s.load i).toByteArray = s.slice i := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
  unfold TextBuf.load Utf8.decode
  rw [show String.fromUTF8? (s.data.extract (s.start i) (s.stop i)) = some x from hx]
  unfold String.fromUTF8? at hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- **Depois de `check`, linhas iguais têm o mesmo hash.** Num texto, porque os bytes de cada linha são os da representante, que é UTF-8
válido. -/
theorem val_of_check (z : UInt64) (w : KeyView n) (gid : Buf UInt32 n) (first : ByteArray) (h0 : 0 < n) (ng : Nat) (hg : ∀ i, (gid.get i).toNat < ng) (T : Nat)
    (h : w.check gid first h0 ng T = true) (i j : Fin n) (e : w.Same i j) : w.val z i = w.val z j := by
  match w, h, e with
  | .code b v, _, e =>
    show (if validOf v i then b.get i else nullCode ^^^ z) = if validOf v j then b.get j else nullCode ^^^ z
    rw [← e.1]
    split
    · rename_i hv; exact e.2 hv
    · rfl
  | .text s v, h, e =>
    have key : ∀ k, validOf v k = true → (s.start k ≤ s.stop k ∧ s.stop k ≤ s.data.size) ∧
        (String.fromUTF8? (s.slice k)).isSome = true := by
      intro k hk
      obtain ⟨_, h2⟩ := check_text s v gid first h0 ng hg T h k
      exact ⟨(h2 hk).1, by rw [(h2 hk).2.1]; exact (h2 hk).2.2⟩
    show (if validOf v i then textHash z s i else nullCode ^^^ z) = if validOf v j then textHash z s j else nullCode ^^^ z
    rw [← e.1]
    split
    · rename_i hv
      obtain ⟨b2, b3⟩ := key i hv
      obtain ⟨c2, c3⟩ := key j (e.1 ▸ hv)
      exact textHash_congr z s i j b2 c2 (by rw [← load_bytes s i b3, ← load_bytes s j c3, e.2 hv])
    · rfl

end KeyView

/-- Um texto curto entra como código. -/
def Column.view {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) : KeyView n :=
  match t, c with
  | .utf8, c => match c.shortKey? h T false with
    | some r => .code (r.k.codes h) r.k.valid
    | none => match StrBuf.text? c.data with
      | some s => .text s c.valid
      | none => .boxes c.data c.valid
  | _, c => .code (c.codes h) c.valid

theorem Column.code_same {t : DType} (ht : t ≠ .utf8) {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i j : Fin n)
    (hs : (KeyView.code (c.codes h) c.valid).Same i j) : (c.get i == c.get j) = true := by
  rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq]
  obtain ⟨h1, h2⟩ := hs
  rw [← h1]
  cases hv : validOf c.valid i with
  | false => rfl
  | true =>
    have := h2 hv
    rw [c.get_codes, c.get_codes] at this
    show (t.load c.data i == t.load c.data j) = true
    rw [← t.code_eq ht, this]; simp

theorem Column.view_same {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (i j : Fin n)
    (hs : (c.view h T).Same i j) : (c.get i == c.get j) = true := by
  by_cases ht : t = .utf8
  · subst ht
    unfold Column.view at hs
    simp only at hs
    split at hs
    · rename_i r _
      rw [← r.eq]; exact Column.code_same r.ne r.k h i j hs
    · have hs : (KeyView.boxes c.data c.valid).Same i j := by
        split at hs
        · rename_i s hl
          have e : s.load = StrBuf.load c.data := funext (StrBuf.load_text? hl)
          change _ ∧ (_ → s.load i = s.load j) at hs
          rwa [e] at hs
        · exact hs
      rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq]
      obtain ⟨h1, h2⟩ := hs
      rw [← h1]
      cases hv : validOf c.valid i with
      | false => rfl
      | true =>
        have : DType.load .utf8 c.data i = DType.load .utf8 c.data j := h2 hv
        simp only [ite_true, this]
        show (_ == _) = true
        exact beq_iff_eq (α := String).mpr rfl
  · exact Column.code_same ht c h i j (by cases t <;> first | exact absurd rfl ht | exact hs)

theorem Column.same_code {t : DType} (ht : t ≠ .utf8) {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i j : Fin n)
    (e : (c.get i == c.get j) = true) : (KeyView.code (c.codes h) c.valid).Same i j := by
  rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq] at e
  show validOf c.valid i = validOf c.valid j ∧ _
  cases hi : validOf c.valid i <;> cases hj : validOf c.valid j <;> simp only [hi, hj] at e
  · exact ⟨rfl, fun h => by cases h⟩
  · cases e
  · cases e
  · refine ⟨rfl, fun _ => ?_⟩
    rw [c.get_codes, c.get_codes]
    exact t.code_of_eq _ _ e

/-- Linhas iguais na coluna são iguais em `view`. -/
theorem Column.same_view {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (i j : Fin n)
    (e : (c.get i == c.get j) = true) : (c.view h T).Same i j := by
  by_cases ht : t = .utf8
  · subst ht
    unfold Column.view
    simp only
    split
    · rename_i r _
      exact Column.same_code r.ne r.k h i j (by rw [r.eq]; exact e)
    · rw [c.get_eq_validAt, c.get_eq_validAt, ← validOf_eq] at e
      suffices h : (KeyView.boxes c.data c.valid).Same i j by
        split
        · rename_i s hl
          have e : s.load = StrBuf.load c.data := funext (StrBuf.load_text? hl)
          show _ ∧ (_ → s.load i = s.load j)
          rwa [e]
        · exact h
      show validOf c.valid i = validOf c.valid j ∧ _
      cases hi : validOf c.valid i <;> cases hj : validOf c.valid j <;> simp only [hi, hj] at e
      · exact ⟨rfl, fun h => by cases h⟩
      · cases e
      · cases e
      · exact ⟨rfl, fun _ => beq_iff_eq (α := String).mp e⟩
  · have := Column.same_code ht c h i j e
    cases t <;> first | exact absurd rfl ht | exact this

def Cols.views {n : Nat} (h : n * 8 < USize.size) (T : Nat) : {κ : Schema} → Cols κ n → List (KeyView n)
  | [], .nil => []
  | _ :: _, .cons _ c rest => c.view h T :: rest.views h T

theorem Cols.views_same {n : Nat} (h : n * 8 < USize.size) (T : Nat) {κ : Schema} (cs : Cols κ n) (i j : Fin n)
    (hs : ∀ w ∈ cs.views h T, w.Same i j) : (cs.row i == cs.row j) = true := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    show (c.get i == c.get j && (rest.row i == rest.row j)) = true
    rw [c.view_same h T i j (hs _ (List.mem_cons_self ..)), ih h i j fun w hw => hs w (List.mem_cons_of_mem _ hw)]; rfl

theorem Cols.same_views {n : Nat} (h : n * 8 < USize.size) (T : Nat) {κ : Schema} (cs : Cols κ n) (i j : Fin n)
    (e : (cs.row i == cs.row j) = true) : ∀ w ∈ cs.views h T, w.Same i j := by
  induction cs with
  | nil => intro w hw; cases hw
  | cons nm c rest ih =>
    have e : (c.get i == c.get j && (rest.row i == rest.row j)) = true := e
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp e
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact c.same_view h T i j e1
    · exact ih h i j e2 w hw

/-- O hash das linhas, coluna a coluna. -/
def hashViews (z : UInt64) {n : Nat} (h : n * 8 < USize.size) (T : Nat) (ws : List (KeyView n)) : Option (Buf UInt64 n) :=
  ws.foldl (fun a w => some (w.addHash z h a T)) none

theorem hashViews_congr (z : UInt64) {n : Nat} (h : n * 8 < USize.size) (T : Nat) (ws : List (KeyView n)) (i j : Fin n) (hw : ∀ w ∈ ws, w.val z i = w.val z j)
    {a : Buf UInt64 n} (e : hashViews z h T ws = some a) : a.get i = a.get j := by
  have key : ∀ (ws : List (KeyView n)) (acc : Option (Buf UInt64 n)), (∀ w ∈ ws, w.val z i = w.val z j) → (∀ a, acc = some a → a.get i = a.get j) →
      ∀ a, ws.foldl (fun a w => some (w.addHash z h a T)) acc = some a → a.get i = a.get j := by
    intro ws
    induction ws with
    | nil => intro acc _ ha a e; exact ha a e
    | cons w ws ih =>
      intro acc hw ha a e
      refine ih _ (fun w h => hw w (List.mem_cons_of_mem _ h)) (fun b hb => ?_) a e
      cases hb
      exact w.addHash_congr z h acc T i j ha (hw w (List.mem_cons_self ..))
  exact key ws none hw (fun _ h => by cases h) a e

/-! ## Chaves que cabem em 64 bits -/

namespace KeyView
variable {n : Nat}

/-- As colunas de `ws` numa palavra menor que `S`: palavras iguais são linhas iguais. -/
structure Pack (ws : List (KeyView n)) where
  a : Buf UInt64 n
  S : Nat
  lt : ∀ i, (a.get i).toNat < S
  same : ∀ i j, a.get i = a.get j ↔ ∀ w ∈ ws, w.Same i j

/-- Quantas palavras há até aqui; `1` antes da primeira coluna. -/
def Pack.size {ws : List (KeyView n)} : Option (Pack ws) → Nat
  | none => 1
  | some p => p.S

/-- O código da linha na sua faixa, que começa em `lo`; o do nulo é `nul`. -/
@[inline] def digit (b : Buf UInt64 n) (v : Option (Bitmap n)) (lo nul : UInt64) (i : Fin n) : UInt64 := if validOf v i then b.get i - lo else nul

/-- `a * m + digit`. -/
def packCol (acc : Option (Buf UInt64 n)) (b : Buf UInt64 n) (v : Option (Bitmap n)) (m lo nul : UInt64) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 n :=
  match acc, v with
  | none, none => Buf.ofFnT n (fun i => b.get i - lo) h T
  | none, some v => Buf.ofFnT n (fun i => if v.get i then b.get i - lo else nul) h T
  | some a, none => Buf.ofFnT n (fun i => a.get i * m + (b.get i - lo)) h T
  | some a, some v => Buf.ofFnT n (fun i => a.get i * m + if v.get i then b.get i - lo else nul) h T

theorem get_packCol (acc : Option (Buf UInt64 n)) (b : Buf UInt64 n) (v : Option (Bitmap n)) (m lo nul : UInt64) (h : n * 8 < USize.size) (T : Nat) (i : Fin n) :
    (packCol acc b v m lo nul h T).get i = match acc with | none => digit b v lo nul i | some a => a.get i * m + digit b v lo nul i := by
  cases acc <;> cases v <;> simp only [packCol, digit, validOf, Buf.get_ofFnT, ite_true] <;> rfl

/-- Junta uma coluna de códigos às outras, se a palavra ainda couber em 64 bits. -/
def packStep {ws : List (KeyView n)} (acc : Option (Pack ws)) (h0 : acc = none → ws = []) (b : Buf UInt64 n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) (T : Nat) :
    Option (Pack (ws ++ [.code b v])) :=
  let q := KeyTab.range b v (max 1 T)
  let d := if q.1 ≤ q.2 then q.2 - q.1 else 0
  let lo := q.1 + 0x8000000000000000
  let R := d.toNat + 1 + if v.isSome then 1 else 0
  let S := Pack.size acc
  if hS : S * R < 2 ^ 64 then
    some { a := packCol (acc.map (·.a)) b v (UInt64.ofNat R) lo (d + 1) h T, S := S * R,
           lt := (go acc h0 b v h T hS).1, same := (go acc h0 b v h T hS).2 }
  else none
where
  go {ws : List (KeyView n)} (acc : Option (Pack ws)) (h0 : acc = none → ws = []) (b : Buf UInt64 n) (v : Option (Bitmap n)) (h : n * 8 < USize.size) (T : Nat)
      (hS : Pack.size acc * ((if (KeyTab.range b v (max 1 T)).1 ≤ (KeyTab.range b v (max 1 T)).2 then
        (KeyTab.range b v (max 1 T)).2 - (KeyTab.range b v (max 1 T)).1 else 0).toNat + 1 + if v.isSome then 1 else 0) < 2 ^ 64) :
      let q := KeyTab.range b v (max 1 T)
      let d := if q.1 ≤ q.2 then q.2 - q.1 else 0
      let R := d.toNat + 1 + if v.isSome then 1 else 0
      let a := packCol (acc.map (·.a)) b v (UInt64.ofNat R) (q.1 + 0x8000000000000000) (d + 1) h T
      (∀ i, (a.get i).toNat < Pack.size acc * R) ∧ ∀ i j, a.get i = a.get j ↔ ∀ w ∈ ws ++ [.code b v], w.Same i j := by
    intro q d R a
    have hq : ∀ i, validOf v i = true → (b.get i - (q.1 + 0x8000000000000000)).toNat ≤ d.toNat := fun i hi => by
      have ⟨h1, h2⟩ := KeyTab.range_sub_le b v (T := max 1 T) (by omega) i hi
      simp only [d, q, h1, ite_true]; exact h2
    change Pack.size acc * R < 2 ^ 64 at hS
    let lo := q.1 + 0x8000000000000000
    change ∀ i, validOf v i = true → (b.get i - lo).toNat ≤ d.toNat at hq
    -- o dígito cabe em `R` e decide a coluna
    have hR : ∀ i, 0 < Pack.size acc → (digit b v lo (d + 1) i).toNat < R := fun i hp => by
      have hR2 : R < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left R hp) hS
      unfold digit
      split
      · rename_i hv; have := hq i hv; simp only [R]; omega
      · rename_i hv
        cases v with
        | none => exact absurd rfl hv
        | some v =>
          simp only [R, Option.isSome_some, ite_true] at hR2 ⊢
          rw [UInt64.toNat_add]; simp; omega
    have hD : 0 < Pack.size acc → ∀ i j, digit b v lo (d + 1) i = digit b v lo (d + 1) j ↔ (KeyView.code b v).Same i j := fun hp i j => by
      have hR2 : R < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left R hp) hS
      have nul : ∀ k, v.isSome = true → validOf v k = true → b.get k - lo ≠ d + 1 := fun k hs hk e => by
        have h1 := hq k hk
        have e := congrArg UInt64.toNat e
        simp only [R, hs, ite_true] at hR2
        rw [UInt64.toNat_add] at e
        simp at e; omega
      have some_ : ∀ k, validOf v k = false → v.isSome = true := fun k hk => by cases v with | none => cases hk | some _ => rfl
      show _ ↔ validOf v i = validOf v j ∧ (validOf v i = true → b.get i = b.get j)
      unfold digit
      cases hi : validOf v i <;> cases hj : validOf v j <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · simp
      · exact ⟨fun e => absurd e.symm (nul j (some_ i hi) hj), fun h => by cases h.1⟩
      · exact ⟨fun e => absurd e (nul i (some_ j hj) hi), fun h => by cases h.1⟩
      · rw [UInt64.sub_left_inj]; simp
    have hget := fun i => get_packCol (acc.map (·.a)) b v (UInt64.ofNat R) lo (d + 1) h T i
    cases acc with
    | none =>
      cases h0 rfl
      simp only [Option.map_none] at hget
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · show ((packCol _ _ _ _ _ _ _ _).get i).toNat < _
        rw [show (packCol (Option.map (·.a) (none : Option (Pack ([] : List (KeyView n))))) b v (UInt64.ofNat R) lo (d + 1) h T).get i = _ from hget i, show Pack.size (none : Option (Pack ([] : List (KeyView n)))) = 1 from rfl, Nat.one_mul]; exact hR i Nat.one_pos
      · show (packCol _ _ _ _ _ _ _ _).get i = (packCol _ _ _ _ _ _ _ _).get j ↔ _
        rw [show (packCol (Option.map (·.a) (none : Option (Pack ([] : List (KeyView n))))) b v (UInt64.ofNat R) lo (d + 1) h T).get i = _ from hget i,
          show (packCol (Option.map (·.a) (none : Option (Pack ([] : List (KeyView n))))) b v (UInt64.ofNat R) lo (d + 1) h T).get j = _ from hget j, hD Nat.one_pos]
        simp
    | some p =>
      simp only [Option.map_some] at hget
      have hp : ∀ i : Fin n, 0 < p.S := fun i => Nat.lt_of_le_of_lt (Nat.zero_le _) (p.lt i)
      change p.S * R < 2 ^ 64 at hS
      change ∀ i, 0 < p.S → _ at hR
      change 0 < p.S → _ at hD
      -- a conta não passa de 64 bits
      have val : ∀ i, (p.a.get i * UInt64.ofNat R + digit b v lo (d + 1) i).toNat = (p.a.get i).toNat * R + (digit b v lo (d + 1) i).toNat ∧
          (p.a.get i).toNat * R + (digit b v lo (d + 1) i).toNat < p.S * R := fun i => by
        have h1 := p.lt i
        have h2 := hR i (hp i)
        have hR2 : R < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left R (hp i)) hS
        have h3 : (p.a.get i).toNat * R + (digit b v lo (d + 1) i).toNat < p.S * R := by
          have := Nat.mul_le_mul_right R (show (p.a.get i).toNat + 1 ≤ p.S from h1)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        refine ⟨?_, h3⟩
        rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hR2]
        rw [Nat.mod_eq_of_lt (show (p.a.get i).toNat * R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · show ((packCol (some p.a) _ _ _ _ _ _ _).get i).toNat < _
        rw [hget i, (val i).1]; exact (val i).2
      · show (packCol (some p.a) _ _ _ _ _ _ _).get i = (packCol (some p.a) _ _ _ _ _ _ _).get j ↔ _
        rw [hget i, hget j, ← UInt64.toNat_inj, (val i).1, (val j).1]
        have a1 := hR i (hp i)
        have a2 := hR j (hp i)
        have hd := hD (hp i) i j
        rw [← UInt64.toNat_inj] at hd
        have split : (p.a.get i).toNat * R + (digit b v lo (d + 1) i).toNat = (p.a.get j).toNat * R + (digit b v lo (d + 1) j).toNat ↔
            (p.a.get i).toNat = (p.a.get j).toNat ∧ (digit b v lo (d + 1) i).toNat = (digit b v lo (d + 1) j).toNat := by
          constructor
          · intro e
            have e1 := congrArg (· / R) e
            have hR0 : 0 < R := by omega
            simp only [Nat.mul_comm _ R, Nat.mul_add_div hR0, Nat.div_eq_of_lt a1, Nat.div_eq_of_lt a2, Nat.add_zero] at e1
            rw [e1] at e; exact ⟨e1, by omega⟩
          · rintro ⟨e1, e2⟩; rw [e1, e2]
        rw [split, hd, UInt64.toNat_inj, p.same i j]
        constructor
        · rintro ⟨h1, h2⟩ w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact h1 w hw
          · rw [List.mem_singleton.mp hw]; exact h2
        · intro h; exact ⟨fun w hw => h w (List.mem_append_left _ hw), h _ (by simp)⟩

/-- Uma parte da faixa da coluna, vista em até 1024 linhas espalhadas. -/
def peek (b : Buf UInt64 n) (v : Option (Bitmap n)) : Nat :=
  let step := n / 1024
  let q := foldR (n := 1024) (fun (a : UInt64 × UInt64) j =>
    if h : j.val * step < n then
      if validOf v ⟨_, h⟩ then
        let x := b.get ⟨_, h⟩ + 0x8000000000000000
        (if x < a.1 then x else a.1, if a.2 < x then x else a.2)
      else a
    else a) 0 1024 (0xFFFFFFFFFFFFFFFF, 0)
  if q.1 ≤ q.2 then (q.2 - q.1).toNat + 1 else 1

/-- As colunas de `ws` depois das de `vs`. -/
def packAll (h : n * 8 < USize.size) (T : Nat) {vs : List (KeyView n)} (acc : Option (Pack vs)) (h0 : acc = none → vs = []) :
    (ws : List (KeyView n)) → Option (Pack (vs ++ ws))
  | [] => acc.map fun p => { p with same := by rw [List.append_nil]; exact p.same }
  | .code b v :: ws => match packStep acc h0 b v h T with
    | none => none
    | some p => (packAll h T (some p) (fun e => by cases e) ws).map fun q => { q with same := fun i j => ⟨fun e w hw => (q.same i j).mp e w (by simpa using hw), fun h => (q.same i j).mpr fun w hw => h w (by simpa using hw)⟩ }
  | _ :: _ => none

/-- Uma palavra por linha que decide a igualdade em todas as colunas, se as chaves cabem em 64 bits. Uma amostra evita ler as colunas quando não. -/
def exact? (ws : List (KeyView n)) (h : n * 8 < USize.size) (T : Nat) : Option { a : Buf UInt64 n // ∀ i j, a.get i = a.get j ↔ ∀ w ∈ ws, w.Same i j } :=
  match ws with
  | [.code b none] => some ⟨b, fun i j => by simp [Same, validOf]⟩
  | ws =>
    if ws.foldl (fun s w => match w with | .code b v => s * peek b v | _ => 2 ^ 64) 1 < 2 ^ 64 && ws.all (fun w => w matches .code ..) then
      (packAll (vs := []) h T none (fun _ => rfl) ws).map fun p => ⟨p.a, p.same⟩
    else none

end KeyView

/-! ## Os números de grupo -/

/-- O número de grupo de cada linha, por uma palavra `a` que decide a igualdade das linhas. **Nada a conferir**: `GroupFind.build_spec`. -/
def Cols.gidExact {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) (hF : GroupFind.Fits n) (a : Buf UInt64 n)
    (ha : ∀ i j, a.get i = a.get j ↔ (cs.row i == cs.row j) = true) : { c : Column .int32 n // ∀ i j, (c.get i == c.get j) = (cs.row i == cs.row j) } :=
  let F := GroupFind.build (fun i => a.get i) T
  let gid : Buf UInt32 n := Buf.ofFnT n (fun i => F.find (a.get i)) (by show n * 4 < _; omega) T
  ⟨⟨gid, none⟩, fun i j => by
    show ((gid.get i).toInt32 == (gid.get j).toInt32) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, ← ha i j]
    simp only [gid, Buf.get_ofFnT]
    constructor
    · intro e
      have e : F.find (a.get i) = F.find (a.get j) := by simpa using congrArg Int32.toUInt32 e
      have G := (GroupFind.build_spec (fun i => a.get i) hF T).2.2
      obtain ⟨r, r1, r2⟩ := (G i).2
      obtain ⟨q, q1, q2⟩ := (G j).2
      have : r = q := Fin.ext (by rw [← r1, ← q1]; exact congrArg (fun x : UInt32 => (W32.read F.first x.toNat).toNat) e)
      exact r2.symm.trans ((congrArg _ this).trans q2)
    · intro e; rw [e]⟩

/-- Os números de grupo a partir do hash de semente `z`; `ws` são as colunas-chave. `none` se duas chaves diferentes tiverem o mesmo hash, ou
se algum texto não for UTF-8 válido. -/
def Cols.gidHash (z : UInt64) {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) (hF : GroupFind.Fits n) (ws : List (KeyView n))
    (hw : ws = cs.views h T) : Option { c : Column .int32 n // ∀ i j, (c.get i == c.get j) = (cs.row i == cs.row j) } :=
  if hn : 0 < n then
    match ha : hashViews z h T ws with
    | none => none
    | some a =>
      let F := GroupFind.build (fun i => a.get i) T
      let gid : Buf UInt32 n := Buf.ofFnT n (fun i => F.find (a.get i)) (by show n * 4 < _; omega) T
      if hc : ws.all (fun w => w.check gid F.first hn F.ng T) = true then
        some ⟨⟨gid, none⟩, fun i j => by
          show ((gid.get i).toInt32 == (gid.get j).toInt32) = _
          have hg : ∀ i, (gid.get i).toNat < F.ng := fun i => by
            simp only [gid, Buf.get_ofFnT]; exact ((GroupFind.build_spec (fun i => a.get i) hF T).2.2 i).1
          have hc := fun w hw => List.all_eq_true.mp hc w hw
          subst hw
          rw [Bool.eq_iff_iff, beq_iff_eq]
          constructor
          · intro e
            have e : gid.get i = gid.get j := by simpa using congrArg Int32.toUInt32 e
            have r := fun k => cs.views_same h T k _ fun w hw => w.check_spec gid F.first hn F.ng hg T (hc w hw) k
            have ri := r i
            have rj := r j
            rw [← e] at rj
            simp only [cs.enc_spec, beq_iff_eq] at ri rj ⊢
            rw [ri, rj]
          · intro e
            have := hashViews_congr z h T _ i j (fun w hw => w.val_of_check z gid F.first hn F.ng hg T (hc w hw) i j (cs.same_views h T i j e w hw)) ha
            simp only [gid, Buf.get_ofFnT, this]⟩
      else none
  else none

/-- `gidHash`, com as colunas-chave de `cs`. -/
def Cols.gidWith (z : UInt64) {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) :
    Option { c : Column .int32 n // ∀ i j, (c.get i == c.get j) = (cs.row i == cs.row j) } :=
  if hF : GroupFind.Fits n then cs.gidHash z h T hF _ rfl else none

/-- Os textos da coluna estão em bytes, e são UTF-8 válido? -/
def KeyView.clean {n : Nat} : KeyView n → Bool
  | .code .. => true
  | .text s _ => s.clean
  | .boxes .. => false

/-- Coluna com o número do grupo de cada linha: igual em duas linhas se e só se as chaves são iguais.
Se duas chaves diferentes têm o mesmo hash, tenta de novo com outra semente: agrupar sem os números custa dez vezes mais.
`none` se isso acontecer outra vez, ou se algum texto não for UTF-8 válido. -/
def Cols.gidCol {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) :
    Option { c : Column .int32 n // ∀ i j, (c.get i == c.get j) = (cs.row i == cs.row j) } :=
  if hF : GroupFind.Fits n then
    match hw : cs.views h T with
    | ws => match KeyView.exact? ws h T with
      | some ⟨a, ha⟩ => some (cs.gidExact h T hF a fun i j => (ha i j).trans
          ⟨fun e => cs.views_same h T i j (by rw [hw]; exact e), fun e => by rw [← hw]; exact cs.same_views h T i j e⟩)
      | none => match cs.gidHash 0 h T hF ws hw.symm with
        | some r => some r
        | none => if ws.all (·.clean) then cs.gidHash 0xD1B54A32D192ED03 h T hF ws hw.symm else none
  else none

end Tabulean
