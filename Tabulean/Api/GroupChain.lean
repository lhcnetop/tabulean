import Tabulean.Proof.ChainBlocks
import Tabulean.Compute.ChainSide
import Tabulean.Api.AggFast
import Tabulean.Compute.TextHash

/-! # Linhas iguais por hash: pares do join e 1ª ocorrência, sobre colunas

Liga `Compute/Chain.lean` às colunas da API, para todo tipo de chave:

* tipos de largura fixa: cada valor vira um código `u64` (`DType.code`) que **decide** a igualdade
  da API (`-0.0 = 0.0`, `NaN = NaN`); a tabela compara códigos;
* `utf8`: hash da string e, se o hash bate, comparação das strings.

`joinPairsOf_spec`, `matchIdx_eq` e `distinct_firstRows` dizem o resultado pela definição, sem tabela,
hash nem número de tarefas. -/

namespace Tabulean

/-- Código de um valor como está no buffer: valores iguais na API têm o mesmo código. Fora de `utf8`, o código decide a
igualdade (`DType.code_eq`). -/
@[inline] def Prim.code : (p : Prim) → p.layout.Raw → UInt64
  | .bool, x => if x then 1 else 0
  | .int32, x => x.toInt32.toInt64.toUInt64
  | .int8, x => x.toInt8.toInt64.toUInt64
  | .int16, x => x.toInt16.toInt64.toUInt64
  | .uint8, x => x.toUInt64
  | .uint16, x => x.toUInt64
  | .uint32, x => x.toUInt64
  | .uint64, x => x
  | .int64, x => x
  | .float64, x => FloatKey.bkey64 x
  | .float32, x => (FloatKey.bkey32 x).toUInt64
  | .utf8, x => x.hash
  | .int128, x => hash x

theorem Prim.code_eq (p : Prim) (hp : p ≠ .utf8) (h128 : p ≠ .int128) (a b : p.layout.Raw) : (p.code a == p.code b) = p.beq a b := by
  have e : ∀ x y : UInt64, ((Sum.inl x : UInt64 ⊕ String) == Sum.inl y) = (x == y) := fun x y => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Sum.inl.injEq]
  rw [p.enc_spec]
  cases p with
  | utf8 => exact absurd rfl hp
  | int128 => exact absurd rfl h128
  | _ => exact (e _ _).symm

theorem Prim.code_of_beq (p : Prim) {a b : p.layout.Raw} (h : p.beq a b = true) : p.code a = p.code b := by
  by_cases hp : p = .utf8
  · subst hp
    have : a = b := (beq_iff_eq (α := String)).mp h
    rw [this]
  · by_cases h128 : p = .int128
    · subst h128
      have : a = b := (beq_iff_eq (α := I128)).mp h
      rw [this]
    · exact beq_iff_eq.mp ((p.code_eq hp h128 a b).trans h)

@[inline] def DType.code (t : DType) (x : t.Val) : UInt64 := t.prim.code (t.toRaw x)

theorem DType.prim_ne {t : DType} (h : t ≠ .utf8) : t.prim ≠ .utf8 := by cases t <;> simp_all

theorem DType.code_eq (t : DType) (ht : t ≠ .utf8) (h128 : t.prim ≠ .int128) (a b : t.Val) : (t.code a == t.code b) = (a == b) := by
  rw [t.beq_eq_prim]; exact t.prim.code_eq (DType.prim_ne ht) h128 _ _

theorem DType.code_of_eq (t : DType) (a b : t.Val) (h : (a == b) = true) : t.code a = t.code b :=
  t.prim.code_of_beq ((t.beq_eq_prim a b).symm.trans h)

/-- O texto de `Prim.enc`: nos tipos sem código exato de 64 bits (128 bits), um texto que decide a igualdade (`encStr_beq`). -/
@[inline] def encStr : UInt64 ⊕ String → String
  | .inl _ => ""
  | .inr s => s

/-- Os valores de 128 bits como textos (`I128.encode`, 32 bytes): assim as chaves deles usam o caminho dos textos. -/
def Column.encStrs {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) : StrBuf n :=
  StrBuf.build n (fun i => encStr (t.prim.enc (t.layout.load c.data i))) h

theorem Column.load_encStrs {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i : Fin n) :
    (c.encStrs h).load i = encStr (t.prim.enc (t.layout.load c.data i)) := StrBuf.load_build _ _ h _

theorem encStr_beq {t : DType} (h128 : t.prim = .int128) {nl nr : Nat} (cl : t.Store nl) (cr : t.Store nr) (i : Fin nl) (r : Fin nr) :
    (encStr (t.prim.enc (t.layout.load cr r)) == encStr (t.prim.enc (t.layout.load cl i))) = (t.load cr r == t.load cl i) := by
  rw [t.load_eq, t.load_eq, t.beq_ofRaw, Prim.enc_spec]
  cases t <;> cases h128
  show (encStr (.inr _) == encStr (.inr _)) = ((Sum.inr _ : UInt64 ⊕ String) == Sum.inr _)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Sum.inr.injEq]
  rfl

theorem Column.encStrs_beq {t : DType} (h128 : t.prim = .int128) {nl nr : Nat} (cl : Column t nl) (cr : Column t nr)
    (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (i : Fin nl) (r : Fin nr) :
    ((cr.encStrs hr).load r == (cl.encStrs hl).load i) = (t.load cr.data r == t.load cl.data i) := by
  rw [Column.load_encStrs, Column.load_encStrs]; exact encStr_beq h128 cl.data cr.data i r

/-- `Prim.code` de todos os valores. Um inteiro de 64 bits é o próprio código: devolve o buffer. Um caso por representação: com um só,
para `p` qualquer, o laço testaria `p` e criaria um objeto em cada linha. -/
def Prim.codes : (p : Prim) → {n : Nat} → p.layout.Store n → n * 8 < USize.size → Buf UInt64 n
  | .int64, _, d, _ => d
  | .uint64, _, d, _ => d
  | .bool, n, d, h => Buf.ofFn n (fun i => Prim.code .bool (Bitmap.get d i)) h
  | .int32, n, d, h => Buf.ofFn n (fun i => Prim.code .int32 (Buf.get d i)) h
  | .int8, n, d, h => Buf.ofFn n (fun i => Prim.code .int8 (Buf.get d i)) h
  | .int16, n, d, h => Buf.ofFn n (fun i => Prim.code .int16 (Buf.get d i)) h
  | .uint8, n, d, h => Buf.ofFn n (fun i => Prim.code .uint8 (Buf.get d i)) h
  | .uint16, n, d, h => Buf.ofFn n (fun i => Prim.code .uint16 (Buf.get d i)) h
  | .uint32, n, d, h => Buf.ofFn n (fun i => Prim.code .uint32 (Buf.get d i)) h
  | .float64, n, d, h => Buf.ofFn n (fun i => Prim.code .float64 (Buf.get d i)) h
  | .float32, n, d, h => Buf.ofFn n (fun i => Prim.code .float32 (Buf.get d i)) h
  | .utf8, n, d, h => Buf.ofFn n (fun i => Prim.code .utf8 (StrBuf.load d i)) h
  | .int128, n, d, h => Buf.ofFn n (fun i => Prim.code .int128 (Buf128.get d i)) h

theorem Prim.get_codes (p : Prim) {n : Nat} (d : p.layout.Store n) (h : n * 8 < USize.size) (i : Fin n) :
    (p.codes d h).get i = p.code (p.layout.load d i) := by
  cases p with
  | int64 | uint64 => rfl
  | _ => exact Buf.get_ofFn n _ h i

/-- `DType.code` de todas as linhas (o valor sob um nulo não importa). -/
def Column.codes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) : Buf UInt64 n := t.prim.codes c.data h

theorem Column.get_codes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i : Fin n) :
    (c.codes h).get i = t.code (t.load c.data i) := by
  refine (t.prim.get_codes c.data h i).trans ?_
  have := (t.prim.code_of_beq (a := t.layout.load c.data i) (b := t.toRaw (t.load c.data i)))
  refine this ?_
  rw [← t.beq_ofRaw, t.ofRaw_toRaw', t.load_eq]
  exact t.beq_self _

/-- Validade sem `Column` (um objeto a menos nos laços). -/
@[inline] def validOf {n : Nat} (v : Option (Bitmap n)) (i : Fin n) : Bool :=
  match v with
  | none => true
  | some b => b.get i

theorem validOf_eq {t : DType} {n : Nat} (c : Column t n) : validOf c.valid = c.validAt := rfl

/-! ## Join -/

/-- Linhas de `cr` com a mesma chave (não nula) que a linha `i` de `cl`, em ordem: a definição. -/
def matchRows {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (i : Fin nl) : List (Fin nr) :=
  match cl.get i with
  | none => []
  | some k => (List.finRange nr).filter fun r => cr.get r == some k

theorem matchesOf_eq {t : DType} {nl nr : Nat} {K : Type} (cl : Column t nl) (cr : Column t nr) (key : Fin nl → K)
    (same : K → Fin nr → Bool) (h : ∀ i r, same (key i) r = (t.load cr.data r == t.load cl.data i)) (i : Fin nl) :
    Chain.matchesOf cl.validAt key cr.validAt same i = matchRows cl cr i := by
  unfold Chain.matchesOf matchRows
  rw [Column.get_eq_validAt]
  cases cl.validAt i with
  | false => rfl
  | true =>
    simp only [ite_true]
    apply List.filter_congr
    intro r _
    rw [Column.get_eq_validAt, h]
    cases cr.validAt r <;> rfl

@[inline] def pairsU64 {E : Type} {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl) (vr : Option (Bitmap nr)) (cr : Buf UInt64 nr)
    (inj : Fin nr → E) (miss : Option E) (hl : nl < USize.size) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  Chain.pairsS (validOf vl) (fun i => cl.get i) (validOf vr) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) inj miss hr hl T

@[inline] def pairsStr {E : Type} {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (inj : Fin nr → E) (miss : Option E) (hl : nl < USize.size) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  Chain.pairsS (validOf vl) (fun i => cl.load i) (validOf vr) (fun r => (cr.load r).hash) (fun k => k.hash) (fun k r => cr.load r == k) inj miss hr hl T

/-- Pares `(linha esquerda, linha direita)` com chaves iguais. A linha direita `r` sai como `inj r`;
uma linha esquerda sem par sai com `miss`, se houver. -/
@[specialize] def joinPairsOf {E : Type} {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (inj : Fin nr → E)
    (miss : Option E) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  if ht : t = .utf8 then
    pairsStr cl.valid (ht ▸ cl.data : DType.Store .utf8 nl) cr.valid (ht ▸ cr.data : DType.Store .utf8 nr) inj miss (by omega) (by omega) T
  else if t.prim = .int128 then pairsStr cl.valid (cl.encStrs hl) cr.valid (cr.encStrs hr) inj miss (by omega) (by omega) T
  else pairsU64 cl.valid (cl.codes hl) cr.valid (cr.codes hr) inj miss (by omega) (by omega) T

theorem sidesU64 {t : DType} {nr : Nat} (cr : Column t nr) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) :
    Chain.Sides (validOf cr.valid) (fun r => (cr.codes hr).get r) (fun k : UInt64 => k) (fun k r => (cr.codes hr).get r == k) :=
  ⟨hr32, by omega, fun _ _ h => beq_iff_eq.mp h⟩

theorem sidesStr {nr : Nat} (vr : Option (Bitmap nr)) (cr : StrBuf nr) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) :
    Chain.Sides (validOf vr) (fun r => (cr.load r).hash) (fun k : String => k.hash) (fun k r => cr.load r == k) :=
  ⟨hr32, by omega, fun _ _ h => by rw [beq_iff_eq.mp h]⟩

/-- **Os pares do join são os da definição** (`matchRows`), na mesma ordem, com qualquer `T`. -/
theorem joinPairsOf_spec {E : Type} {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (inj : Fin nr → E)
    (miss : Option E) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    Chain.Rep (joinPairsOf cl cr inj miss hl hr T) ((List.finRange nl).flatMap fun i =>
      let ms := matchRows cl cr i
      if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  unfold joinPairsOf
  split
  · rename_i ht
    subst ht
    have := Chain.pairsS_spec (sidesStr cr.valid cr.data hr hr32) (validOf cl.valid) (fun i => StrBuf.load cl.data i) inj miss
      (by omega) (by omega) T
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => StrBuf.load cl.data i) (fun k r => StrBuf.load cr.data r == k)
      (fun _ _ => rfl)] at this
    exact this
  · rename_i ht
    split
    · rename_i h128
      have := Chain.pairsS_spec (sidesStr cr.valid (cr.encStrs hr) hr hr32) (validOf cl.valid) (fun i => (cl.encStrs hl).load i) inj miss
        (by omega) (by omega) T
      simp only [validOf_eq, matchesOf_eq cl cr (fun i => (cl.encStrs hl).load i) (fun k r => (cr.encStrs hr).load r == k)
        (fun i r => Column.encStrs_beq h128 cl cr hl hr i r)] at this
      exact this
    rename_i h128
    have := Chain.pairsS_spec (sidesU64 cr hr hr32) (validOf cl.valid) (fun i => (cl.codes hl).get i) inj miss
      (by omega) (by omega) T
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => (cl.codes hl).get i) (fun k r => (cr.codes hr).get r == k)
      (fun i r => by simp only [Column.get_codes]; exact t.code_eq ht h128 _ _)] at this
    exact this

@[inline] def lookU64 {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl) (vr : Option (Bitmap nr)) (cr : Buf UInt64 nr)
    (hl : nl * 8 < USize.size) (hr : nr < USize.size) (T : Nat) : Option (Buf UInt32 nl) :=
  Chain.lookS? (validOf vl) (fun i => cl.get i) (validOf vr) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) hr hl T

@[inline] def lookStr {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (hl : nl * 8 < USize.size) (hr : nr < USize.size) (T : Nat) : Option (Buf UInt32 nl) :=
  Chain.lookS? (validOf vl) (fun i => cl.load i) (validOf vr) (fun r => (cr.load r).hash) (fun k => k.hash) (fun k r => cr.load r == k) hr hl T

/-- O par de cada linha esquerda, se nenhuma tiver mais de um (`Compute/ChainOne.lean`). -/
def lookOf? {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (T : Nat) : Option (Buf UInt32 nl) :=
  if ht : t = .utf8 then
    lookStr cl.valid (ht ▸ cl.data : DType.Store .utf8 nl) cr.valid (ht ▸ cr.data : DType.Store .utf8 nr) hl (by omega) T
  else if t.prim = .int128 then lookStr cl.valid (cl.encStrs hl) cr.valid (cr.encStrs hr) hl (by omega) T
  else lookU64 cl.valid (cl.codes hl) cr.valid (cr.codes hr) hl (by omega) T

theorem lookOf?_spec {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size)
    (hr32 : nr < 2 ^ 32 - 1) (T : Nat) {b : Buf UInt32 nl} (h : lookOf? cl cr hl hr T = some b) (i : Fin nl) :
    matchRows cl cr i = Chain.rowsOf nr (b.get i) := by
  unfold lookOf? at h
  split at h
  · rename_i ht
    subst ht
    have := Chain.lookS?_spec (sidesStr cr.valid cr.data hr (by omega)) hr32 (validOf cl.valid) (fun i => StrBuf.load cl.data i)
      (by omega) hl T h i
    rwa [validOf_eq, validOf_eq, matchesOf_eq cl cr (fun i => StrBuf.load cl.data i) (fun k r => StrBuf.load cr.data r == k)
      (fun _ _ => rfl)] at this
  · rename_i ht
    split at h
    · rename_i h128
      have := Chain.lookS?_spec (sidesStr cr.valid (cr.encStrs hr) hr (by omega)) hr32 (validOf cl.valid) (fun i => (cl.encStrs hl).load i)
        (by omega) hl T h i
      rwa [validOf_eq, validOf_eq, matchesOf_eq cl cr (fun i => (cl.encStrs hl).load i) (fun k r => (cr.encStrs hr).load r == k)
        (fun i r => Column.encStrs_beq h128 cl cr hl hr i r)] at this
    rename_i h128
    have := Chain.lookS?_spec (sidesU64 cr hr (by omega)) hr32 (validOf cl.valid) (fun i => (cl.codes hl).get i)
      (by omega) hl T h i
    rwa [validOf_eq, validOf_eq, matchesOf_eq cl cr (fun i => (cl.codes hl).get i) (fun k r => (cr.codes hr).get r == k)
      (fun i r => by simp only [Column.get_codes]; exact t.code_eq ht h128 _ _)] at this

/-! ## Semi e anti join

Uma linha esquerda nula vale `nul`: `false` se nulo não casa, e se há nulo à direita quando nulo casa com nulo. -/

@[inline] def matchIdxU64 {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl) (vr : Option (Bitmap nr)) (cr : Buf UInt64 nr)
    (nul keep : Bool) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  Chain.selS (validOf vl) (fun i => cl.get i) (validOf vr) (fun r => cr.get r) (fun k => k) (fun k r => cr.get r == k) hr T fun i b =>
    (b || (nul && !validOf vl i)) == keep

/-- Os textos são comparados pelos bytes, sem criar `String`. -/
@[inline] def matchIdxBytes {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (nul keep : Bool) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  Chain.selS (validOf vl) (fun i => i) (validOf vr) (fun r => cr.hashRow r) (fun i => cl.hashRow i) (fun i r => cl.eqRow cr i r) hr T fun i b =>
    (b || (nul && !validOf vl i)) == keep

@[inline] def matchIdxStr {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (nul keep : Bool) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  Chain.selS (validOf vl) (fun i => cl.load i) (validOf vr) (fun r => (cr.load r).hash) (fun k => k.hash) (fun k r => cr.load r == k) hr T fun i b =>
    (b || (nul && !validOf vl i)) == keep

/-- Linhas de `cl` que têm par em `cr` (`keep = true`) ou que não têm (`keep = false`); as nulas valem `nul`. -/
def matchIdxN {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (nul keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) :=
  if ht : t = .utf8 then
    let a : StrBuf nl := (ht ▸ cl.data : DType.Store .utf8 nl)
    let b : StrBuf nr := (ht ▸ cr.data : DType.Store .utf8 nr)
    if a.clean && b.clean then matchIdxBytes cl.valid a cr.valid b nul keep (by omega) T
    else matchIdxStr cl.valid a cr.valid b nul keep (by omega) T
  else if t.prim = .int128 then matchIdxStr cl.valid (cl.encStrs hl) cr.valid (cr.encStrs hr) nul keep (by omega) T
  else matchIdxU64 cl.valid (cl.codes hl) cr.valid (cr.codes hr) nul keep (by omega) T

theorem has_matchRows {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (nul : Bool) (i : Fin nl) :
    (!(matchRows cl cr i).isEmpty || (nul && !validOf cl.valid i)) = (if validOf cl.valid i then !(matchRows cl cr i).isEmpty else nul) := by
  by_cases hv : validOf cl.valid i = true
  · rw [ite_eq_left hv, hv]; simp
  · have hv' : cl.validAt i = false := by simpa [validOf_eq] using hv
    have hm : matchRows cl cr i = [] := by unfold matchRows; rw [cl.get_eq_validAt, hv']; rfl
    rw [ite_eq_right hv, hm, validOf_eq, hv']; simp

/-- **As linhas com (ou sem) par são as da definição.** -/
theorem matchIdxN_eq {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (nul keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    matchIdxN cl cr nul keep hl hr T =
      DataFrame.selIdx nl fun i => (if validOf cl.valid i then !(matchRows cl cr i).isEmpty else nul) == keep := by
  unfold matchIdxN
  split
  · rename_i ht
    subst ht
    simp only
    split
    · rename_i hc
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
      unfold matchIdxBytes
      rw [Chain.selS_eq ⟨hr32, by omega, fun k r h => StrBuf.hashRow_congr ha hb k r h⟩]
      congr 1; funext i
      simp only [validOf_eq cr, validOf_eq cl]
      rw [matchesOf_eq cl cr (fun i => i) _ (fun i r => StrBuf.eqRow_eq ha hb i r)]; exact congrArg (· == keep) (has_matchRows cl cr nul i)
    · unfold matchIdxStr
      rw [Chain.selS_eq (sidesStr cr.valid cr.data hr hr32)]
      congr 1; funext i
      simp only [validOf_eq cr, validOf_eq cl]
      rw [matchesOf_eq cl cr (fun i => StrBuf.load cl.data i) (fun k r => StrBuf.load cr.data r == k) (fun _ _ => rfl)]; exact congrArg (· == keep) (has_matchRows cl cr nul i)
  · rename_i ht
    split
    · rename_i h128
      unfold matchIdxStr
      rw [Chain.selS_eq (sidesStr cr.valid (cr.encStrs hr) hr hr32)]
      congr 1; funext i
      simp only [validOf_eq cr, validOf_eq cl]
      rw [matchesOf_eq cl cr (fun i => (cl.encStrs hl).load i) (fun k r => (cr.encStrs hr).load r == k)
        (fun i r => Column.encStrs_beq h128 cl cr hl hr i r)]; exact congrArg (· == keep) (has_matchRows cl cr nul i)
    rename_i h128
    unfold matchIdxU64
    rw [Chain.selS_eq (sidesU64 cr hr hr32)]
    congr 1; funext i
    simp only [validOf_eq cr, validOf_eq cl]
    rw [matchesOf_eq cl cr (fun i => (cl.codes hl).get i) (fun k r => (cr.codes hr).get r == k)
      (fun i r => by simp only [Column.get_codes]; exact t.code_eq ht h128 _ _)]; exact congrArg (· == keep) (has_matchRows cl cr nul i)

/-- Linhas de `cl` que têm par em `cr` (`keep = true`) ou que não têm (`keep = false`). Nulo não casa. -/
def matchIdx {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) := matchIdxN cl cr false keep hl hr T

theorem matchIdx_eq {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    matchIdx cl cr keep hl hr T = DataFrame.selIdx nl fun i => (!(matchRows cl cr i).isEmpty) == keep := by
  unfold matchIdx
  rw [matchIdxN_eq _ _ _ _ _ _ hr32]
  congr 1; funext i
  congr 1
  unfold matchRows
  rw [Column.get_eq_validAt, validOf_eq]
  cases cl.validAt i <;> rfl

/-! ## 1ª ocorrência de cada linha -/

/-- A igualdade da API, pelos códigos fora de textos. -/
@[inline] def Prim.same : (p : Prim) → p.layout.Raw → p.layout.Raw → Bool
  | .utf8, a, b => a == b
  | .int128, a, b => a == b
  | p, a, b => p.code a == p.code b

theorem Prim.same_eq (p : Prim) (a b : p.layout.Raw) : p.same a b = p.beq a b := by
  cases p with
  | utf8 => rfl
  | int128 => rfl
  | _ => exact Prim.code_eq _ (by decide) (by decide) a b

/-- Igualdade das linhas `i` e `j` (nulo = nulo), sem montar valores `Option`. -/
def Column.eqRow {t : DType} {n : Nat} (c : Column t n) (i j : Fin n) : Bool :=
  if c.validAt i then
    c.validAt j && t.prim.split (C := fun p => p.layout.Store n → Bool) (fun p d => p.same (p.layout.load d i) (p.layout.load d j)) c.data
  else !c.validAt j

theorem Column.eqRow_eq {t : DType} {n : Nat} (c : Column t n) (i j : Fin n) : c.eqRow i j = (c.get i == c.get j) := by
  rw [Column.get_eq_validAt, Column.get_eq_validAt, Column.eqRow, Prim.split_eq, Prim.same_eq]
  cases hi : c.validAt i <;> cases hj : c.validAt j
  · rfl
  · rfl
  · rfl
  · simp only [ite_true, Bool.true_and]
    show _ = (t.load c.data i == t.load c.data j)
    rw [t.load_eq, t.load_eq, t.beq_ofRaw]

def Cols.eqRow : {κ : Schema} → {n : Nat} → Cols κ n → Fin n → Fin n → Bool
  | [], _, .nil, _, _ => true
  | _ :: _, _, .cons _ c rest, i, j => c.eqRow i j && rest.eqRow i j

theorem Cols.eqRow_eq {κ : Schema} {n : Nat} (cs : Cols κ n) (i j : Fin n) : cs.eqRow i j = (cs.row i == cs.row j) := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    show (c.eqRow i j && rest.eqRow i j) = (c.get i == c.get j && (rest.row i == rest.row j))
    rw [c.eqRow_eq, ih]

/-- Acrescenta uma coluna ao hash das linhas. -/
def Column.mixCodes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (a : Buf UInt64 n) : Buf UInt64 n :=
  let b := c.codes h
  match c.valid with
  | none => Buf.ofFnT n (fun i => Hash.mix (a.get i) ^^^ b.get i) h T
  | some v => Buf.ofFnT n (fun i => Hash.mix (a.get i) ^^^ (if v.get i then b.get i else 0x9E3779B97F4A7C15)) h T

def Cols.mixCodes : {κ : Schema} → {n : Nat} → Cols κ n → n * 8 < USize.size → Nat → Buf UInt64 n → Buf UInt64 n
  | [], _, .nil, _, _, a => a
  | _ :: _, _, .cons _ c rest, h, T, a => rest.mixCodes h T (c.mixCodes h T a)

theorem Column.get_mixCodes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (T : Nat) (a : Buf UInt64 n) (i : Fin n) :
    (c.mixCodes h T a).get i =
      Hash.mix (a.get i) ^^^ (match c.get i with | some x => t.code x | none => 0x9E3779B97F4A7C15) := by
  unfold Column.mixCodes
  simp only
  cases hv : c.valid with
  | none => simp only; rw [Buf.get_ofFnT, Column.get_codes, Column.get_eq_validAt, show c.validAt i = true by simp [Column.validAt, hv]]; rfl
  | some v =>
    simp only
    rw [Buf.get_ofFnT, Column.get_codes, Column.get_eq_validAt, show c.validAt i = v.get i by simp [Column.validAt, hv]]
    cases v.get i <;> rfl

/-- Linhas iguais têm o mesmo hash. -/
theorem Cols.mixCodes_congr {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) (a : Buf UInt64 n) (i j : Fin n)
    (ha : a.get i = a.get j) (e : (cs.row i == cs.row j) = true) : (cs.mixCodes h T a).get i = (cs.mixCodes h T a).get j := by
  induction cs with
  | nil => exact ha
  | @cons n σ nm t c rest ih =>
    have e' : (c.get i == c.get j && (rest.row i == rest.row j)) = true := e
    obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp e'
    refine ih h (c.mixCodes h T a) i j ?_ e2
    rw [Column.get_mixCodes, Column.get_mixCodes, ha]
    congr 1
    revert e1
    cases c.get i <;> cases c.get j <;> intro e1
    · rfl
    · cases e1
    · cases e1
    · exact t.code_of_eq _ _ e1

/-- Linhas que são a 1ª ocorrência de seu valor, em ordem, com até `T` tarefas. -/
def firstRows {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (T : Nat) : Array (Fin n) :=
  let a := cs.mixCodes h T (Buf.ofFn n (fun _ => 0) h)
  Chain.firstsB (fun i => a.get i) (fun i j => a.get i == a.get j && cs.eqRow i j) (by omega) T

theorem firstRows_eq {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) :
    firstRows cs h T = DataFrame.selIdx n (Chain.isFirst fun i j => cs.row i == cs.row j) := by
  unfold firstRows
  simp only
  have hz : ∀ i j : Fin n, (Buf.ofFn (α := UInt64) n (fun _ => 0) h).get i = (Buf.ofFn (α := UInt64) n (fun _ => 0) h).get j :=
    fun i j => (Buf.get_ofFn n (fun _ => (0 : UInt64)) h i).trans (Buf.get_ofFn n (fun _ => (0 : UInt64)) h j).symm
  generalize Buf.ofFn (α := UInt64) n (fun _ => 0) h = a0 at hz
  have hs : (fun i j => (cs.mixCodes h T a0).get i == (cs.mixCodes h T a0).get j && cs.eqRow i j) =
      fun i j => cs.row i == cs.row j := by
    funext i j
    rw [cs.eqRow_eq]
    cases e : (cs.row i == cs.row j) with
    | false => simp
    | true => rw [cs.mixCodes_congr h T a0 i j (hz i j) e]; simp
  rw [hs]
  refine Chain.firstsB_spec ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_, fun i j e => cs.mixCodes_congr h T a0 i j (hz i j) e⟩ h32 _ T
  · rw [cs.enc_spec]; simp
  · simp only [cs.enc_spec, beq_iff_eq]; exact Eq.symm
  · simp only [cs.enc_spec, beq_iff_eq]; exact Eq.trans

/-- `distinct` guarda as posições que são 1ª ocorrência. -/
theorem distinct_map_finRange {α : Type} [BEq α] {n : Nat} (f : Fin n → α)
    (refl : ∀ i, (f i == f i) = true) (symm : ∀ i j, (f i == f j) = true → (f j == f i) = true)
    (trans : ∀ i j k, (f i == f j) = true → (f j == f k) = true → (f i == f k) = true) :
    distinct ((List.finRange n).map f) = ((List.finRange n).filter (Chain.isFirst fun i j => f i == f j)).map f := by
  have S : Chain.Equiv (fun _ : Fin n => 0) (fun i j => f i == f j) := ⟨refl, symm, trans, fun _ _ _ => rfl⟩
  have key : ∀ k, k ≤ n → distinct (((List.finRange n).take k).map f) =
      (((List.finRange n).take k).filter (Chain.isFirst fun i j => f i == f j)).map f := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkn : k < n := hk
      have ht : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hkn⟩] := by
        rw [List.take_add_one]; simp [hkn]
      have ds : ∀ (l : List α) (a : α), distinct (l ++ [a]) = if (distinct l).contains a then distinct l else distinct l ++ [a] := by
        intro l a; unfold distinct; rw [List.foldl_append]; rfl
      rw [ht, List.map_append, List.filter_append, List.map_append, List.map_singleton, ds, ih (by omega)]
      have hc : (((List.finRange n).take k).filter (Chain.isFirst fun i j => f i == f j) |>.map f).contains (f ⟨k, hkn⟩) =
          !(Chain.isFirst (fun i j => f i == f j) ⟨k, hkn⟩) := by
        rw [Bool.eq_iff_iff, Bool.not_eq_true']
        rw [List.contains_eq_any_beq, List.any_eq_true]
        have hmem : ∀ r : Fin n, r ∈ (List.finRange n).take k ↔ r.val < k := by
          intro r
          rw [List.mem_take_iff_getElem]
          constructor
          · rintro ⟨i, hi, rfl⟩; simp at hi ⊢; omega
          · intro h; exact ⟨r.val, by simp; omega, by simp⟩
        constructor
        · rintro ⟨x, hx, e⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          have hr := (hmem r).mp (List.mem_filter.mp hr).1
          cases hf : Chain.isFirst (fun i j => f i == f j) ⟨k, hkn⟩ with
          | false => rfl
          | true =>
            have := (Chain.isFirst_iff _ _).mp hf r hr
            rw [symm _ _ e] at this; cases this
        · intro hf
          obtain ⟨r, h1, h2, h3⟩ := S.exists_first ⟨k, hkn⟩
          have hne : r.val ≠ k := fun e => by
            have : r = ⟨k, hkn⟩ := Fin.ext e
            rw [this, hf] at h3; cases h3
          have h1 : r.val ≤ k := h1
          exact ⟨f r, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨(hmem r).mpr (by omega), h3⟩, rfl⟩, symm _ _ h2⟩
      rw [hc]
      cases hf : Chain.isFirst (fun i j => f i == f j) ⟨k, hkn⟩ <;> simp [hf]
  have := key n (Nat.le_refl n)
  rwa [List.take_of_length_le (by simp)] at this

/-- **As linhas de `firstRows` são o `distinct` das linhas**, com qualquer número de tarefas. -/
theorem distinct_firstRows {κ : Schema} {n : Nat} (cs : Cols κ n) (h : n * 8 < USize.size) (h32 : n < 2 ^ 32) (T : Nat) :
    (firstRows cs h T).toList.map cs.row = distinct ((List.finRange n).map cs.row) := by
  rw [firstRows_eq cs h h32, distinct_map_finRange cs.row (fun i => by rw [cs.enc_spec]; simp)
    (fun i j => by simp only [cs.enc_spec, beq_iff_eq]; exact Eq.symm)
    (fun i j k => by simp only [cs.enc_spec, beq_iff_eq]; exact Eq.trans), DataFrame.selIdx, Array.toList_filter]
  simp [Array.finRange, List.finRange]

end Tabulean
