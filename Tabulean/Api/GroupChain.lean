import Tabulean.Proof.Chain
import Tabulean.Api.AggFast

/-! # Chaves iguais por hash: pares do join, sobre colunas

Liga `Compute/Chain.lean` às colunas da API, para todo tipo de chave:

* tipos de largura fixa: cada valor vira um código `u64` (`DType.code`) que **decide** a igualdade
  da API (`-0.0 = 0.0`, `NaN = NaN`); a tabela compara códigos;
* `utf8`: hash da string e, se o hash bate, comparação das strings.

`joinPairsOf_spec` e `matchIdx_eq` dizem o resultado pela definição, sem tabela, hash nem número de
tarefas. -/

namespace Tabulean

/-- Código de um valor: valores iguais na API têm o mesmo código. Fora de `utf8`, o código decide a
igualdade (`DType.code_eq`). -/
@[inline] def DType.code : (t : DType) → t.Val → UInt64
  | .bool, x => if x then 1 else 0
  | .int32, x => x.toInt64.toUInt64
  | .int64, x => x.toUInt64
  | .float64, x => FloatKey.bkey64 x.toBits
  | .float32, x => (FloatKey.bkey32 x.toBits).toUInt64
  | .timestamp, x => x.micros.toUInt64
  | .utf8, x => x.hash

theorem DType.code_eq (t : DType) (ht : t ≠ .utf8) (a b : t.Val) : (t.code a == t.code b) = (a == b) := by
  have e : ∀ x y : UInt64, ((Sum.inl x : UInt64 ⊕ String) == Sum.inl y) = (x == y) := fun x y => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Sum.inl.injEq]
  rw [t.enc_spec]
  cases t with
  | utf8 => exact absurd rfl ht
  | _ => exact (e _ _).symm

theorem DType.code_of_eq (t : DType) (a b : t.Val) (h : (a == b) = true) : t.code a = t.code b := by
  by_cases ht : t = .utf8
  · subst ht
    have : a = b := (beq_iff_eq (α := String)).mp h
    rw [this]
  · exact beq_iff_eq.mp ((t.code_eq ht a b).trans h)

/-- `DType.code` de todas as linhas (o valor sob um nulo não importa). `int64` e `timestamp` usam
o próprio buffer da coluna. -/
def Column.codes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) : Buf UInt64 n :=
  match t, c.data with
  | .int64, d => d
  | .timestamp, d => d
  | .bool, d => Buf.ofFn n (fun i => DType.code .bool (DType.load .bool d i)) h
  | .int32, d => Buf.ofFn n (fun i => DType.code .int32 (DType.load .int32 d i)) h
  | .float64, d => Buf.ofFn n (fun i => DType.code .float64 (DType.load .float64 d i)) h
  | .float32, d => Buf.ofFn n (fun i => DType.code .float32 (DType.load .float32 d i)) h
  | .utf8, d => Buf.ofFn n (fun i => DType.code .utf8 (DType.load .utf8 d i)) h

theorem Column.get_codes {t : DType} {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i : Fin n) :
    (c.codes h).get i = t.code (t.load c.data i) := by
  obtain ⟨d, v⟩ := c
  cases t with
  | int64 => show Buf.get d i = (Buf.get d i).toInt64.toUInt64; simp
  | timestamp => show Buf.get d i = (Buf.get d i).toInt64.toUInt64; simp
  | _ => exact Buf.get_ofFn n _ h i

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
  let R := Chain.build (validOf vr) (fun r => cr.get r) (Chain.buckets nr) hr
  Chain.pairs R (validOf vl) (fun i => cl.get i) (fun k => k) (fun k r => cr.get r == k) inj miss hr hl T

@[inline] def pairsStr {E : Type} {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (inj : Fin nr → E) (miss : Option E) (hl : nl < USize.size) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  let R := Chain.build (validOf vr) (fun r => (cr.load r).hash) (Chain.buckets nr) hr
  Chain.pairs R (validOf vl) (fun i => cl.load i) (fun k => k.hash) (fun k r => cr.load r == k) inj miss hr hl T

/-- Pares `(linha esquerda, linha direita)` com chaves iguais. A linha direita `r` sai como `inj r`;
uma linha esquerda sem par sai com `miss`, se houver. -/
@[specialize] def joinPairsOf {E : Type} {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (inj : Fin nr → E)
    (miss : Option E) (hl : nl * 8 < USize.size) (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  if ht : t = .utf8 then
    pairsStr cl.valid (ht ▸ cl.data : DType.Store .utf8 nl) cr.valid (ht ▸ cr.data : DType.Store .utf8 nr) inj miss (by omega) (by omega) T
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
    have := Chain.pairs_spec (sidesStr cr.valid cr.data hr hr32) (validOf cl.valid) (fun i => StrBuf.load cl.data i) inj miss
      (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) (by omega) T
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => StrBuf.load cl.data i) (fun k r => StrBuf.load cr.data r == k)
      (fun _ _ => rfl)] at this
    exact this
  · rename_i ht
    have := Chain.pairs_spec (sidesU64 cr hr hr32) (validOf cl.valid) (fun i => (cl.codes hl).get i) inj miss
      (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) (by omega) T
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => (cl.codes hl).get i) (fun k r => (cr.codes hr).get r == k)
      (fun i r => by simp only [Column.get_codes]; exact t.code_eq ht _ _)] at this
    exact this

/-! ## Semi e anti join -/

@[inline] def matchIdxU64 {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : Buf UInt64 nl) (vr : Option (Bitmap nr)) (cr : Buf UInt64 nr)
    (keep : Bool) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  let R := Chain.build (validOf vr) (fun r => cr.get r) (Chain.buckets nr) hr
  let nU := USize.ofNat nr
  DataFrame.selIdxT nl (fun i =>
    let k := cl.get i
    Chain.anyGo R (fun r => cr.get r == k) nU (Nat.le_of_eq (toNat_ofNat_lt hr)) (R.start (validOf vl i) k) == keep) T

@[inline] def matchIdxStr {nl nr : Nat} (vl : Option (Bitmap nl)) (cl : StrBuf nl) (vr : Option (Bitmap nr)) (cr : StrBuf nr)
    (keep : Bool) (hr : nr < USize.size) (T : Nat) : Array (Fin nl) :=
  let R := Chain.build (validOf vr) (fun r => (cr.load r).hash) (Chain.buckets nr) hr
  let nU := USize.ofNat nr
  DataFrame.selIdxT nl (fun i =>
    let k := cl.load i
    Chain.anyGo R (fun r => cr.load r == k) nU (Nat.le_of_eq (toNat_ofNat_lt hr)) (R.start (validOf vl i) k.hash) == keep) T

/-- Linhas de `cl` que têm par em `cr` (`keep = true`) ou que não têm (`keep = false`). -/
def matchIdx {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (T : Nat) : Array (Fin nl) :=
  if ht : t = .utf8 then
    matchIdxStr cl.valid (ht ▸ cl.data : DType.Store .utf8 nl) cr.valid (ht ▸ cr.data : DType.Store .utf8 nr) keep (by omega) T
  else matchIdxU64 cl.valid (cl.codes hl) cr.valid (cr.codes hr) keep (by omega) T

/-- **As linhas com (ou sem) par são as da definição.** -/
theorem matchIdx_eq {t : DType} {nl nr : Nat} (cl : Column t nl) (cr : Column t nr) (keep : Bool) (hl : nl * 8 < USize.size)
    (hr : nr * 8 < USize.size) (hr32 : nr < 2 ^ 32) (T : Nat) :
    matchIdx cl cr keep hl hr T = DataFrame.selIdx nl fun i => (!(matchRows cl cr i).isEmpty) == keep := by
  unfold matchIdx
  split
  · rename_i ht
    subst ht
    unfold matchIdxStr
    simp only [DataFrame.selIdxT_eq]
    congr 1; funext i
    have := Chain.anyGo_matches (sidesStr cr.valid cr.data hr hr32) (validOf cl.valid) (fun i => StrBuf.load cl.data i)
      (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) i
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => StrBuf.load cl.data i) (fun k r => StrBuf.load cr.data r == k)
      (fun _ _ => rfl)] at this
    exact congrArg (· == keep) this
  · rename_i ht
    unfold matchIdxU64
    simp only [DataFrame.selIdxT_eq]
    congr 1; funext i
    have := Chain.anyGo_matches (sidesU64 cr hr hr32) (validOf cl.valid) (fun i => (cl.codes hl).get i)
      (Chain.buckets nr) (Chain.buckets_pos _) (Chain.buckets_lt _) (by omega) i
    simp only [validOf_eq, matchesOf_eq cl cr (fun i => (cl.codes hl).get i) (fun k r => (cr.codes hr).get r == k)
      (fun i r => by simp only [Column.get_codes]; exact t.code_eq ht _ _)] at this
    exact congrArg (· == keep) this

end Tabulean
