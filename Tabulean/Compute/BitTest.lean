import Tabulean.Proof.Float32Key
import Tabulean.Proof.Float64Key
import Tabulean.Compute.VecOps

/-! # Testes feitos nos bits guardados

Ler um `Float` do buffer é uma chamada de função por valor (`Float.ofBits` é `LEAN_EXPORT` em `lean.h`, não `static inline`): custa
tempo e impede o compilador de juntar os valores. Aqui um teste entre valores é feito nas palavras guardadas.

Um núcleo diz três coisas: a chave de um valor (`key`), como lê-la direto do buffer (`KeyRd`, com a prova de que dá a mesma) e
o teste entre chaves (`cmp`), com a prova `hg` de que é o teste entre valores. A chave de um literal é calculada uma vez, fora do laço.

* `Kern2.testKey`: a forma geral, com um laço por forma dos operandos, sem copiar o trecho da coluna;
* `Kern2.testIx`: a chave é o próprio valor (inteiros, datas, `decimal`);
* `Kern2.test64` e `Kern2.test32`: `float64` e `float32`, com a chave `okey`, que põe `NaN` acima de tudo e junta os dois zeros;
* `Kern1.test64`: teste de um `float64` só (`is_nan`, `is_finite`). -/

namespace Tabulean

/-- A leitura da chave da linha `o + k` direto do buffer. É uma classe porque o laço lê os dois lados: o compilador abre a leitura de
uma instância em cada uso, mas não abre uma função usada duas vezes, e cada linha faria duas chamadas com argumentos em caixa. -/
class KeyRd (t : DType) {κ : Type} (key : t.Val → κ) where
  rd : {N : Nat} → t.Store N → (o : Nat) → (oU : USize) → oU = USize.ofNat o → (k : USize) → o + k.toNat < N → κ
  ok : ∀ {N : Nat} (s : t.Store N) (o : Nat) (oU : USize) (ho : oU = USize.ofNat o) (k : USize) (h : o + k.toNat < N),
    rd s o oU ho k h = key (t.load s ⟨o + k.toNat, h⟩)

/-- Teste de dois operandos por chaves. -/
@[inline] def Kern2.testKey {t : DType} {κ : Type} (key : t.Val → κ) [A : KeyRd t key]
    (cmp : κ → κ → Bool) (g : t.Val → t.Val → Bool) (hg : ∀ x y, cmp (key x) (key y) = g x y) :
    Kern2 (t := t) (u := t) (v := .bool) (fun x y => some (g x y)) where
  run {n} h a b := match a, b with
    | .win a qa ha, .win b qb hb =>
      let oa := USize.ofNat (8 * qa)
      let ob := USize.ofNat (8 * qb)
      { data := Bitmap.ofFnIx n (fun k hk => cmp (A.rd a.data (8 * qa) oa rfl k (by omega)) (A.rd b.data (8 * qb) ob rfl k (by omega))) h
        valid := andValid h (winValid a.valid qa n ha) (winValid b.valid qb n hb) }
    | .win a qa ha, .lit (some y) =>
      let oa := USize.ofNat (8 * qa)
      let y := key y
      { data := Bitmap.ofFnIx n (fun k hk => cmp (A.rd a.data (8 * qa) oa rfl k (by omega)) y) h, valid := winValid a.valid qa n ha }
    | .lit (some x), .win b qb hb =>
      let ob := USize.ofNat (8 * qb)
      let x := key x
      { data := Bitmap.ofFnIx n (fun k hk => cmp x (A.rd b.data (8 * qb) ob rfl k (by omega))) h, valid := winValid b.valid qb n hb }
    | .lit (some x), .lit (some y) => Column.ofFnDense (t := .bool) _ (fun _ => g x y) h
    | .lit none, _ => Opd.nulls .bool _ h
    | _, .lit none => Opd.nulls .bool _ h
  ok {n} h a b i := by
    have col : ∀ (v : Option (Bitmap n)) (p : (k : USize) → k.toNat < n → Bool) (q : Fin n → Bool), (∀ k hk, p k hk = q ⟨k.toNat, hk⟩) →
        (⟨Bitmap.ofFnIx n p h, v⟩ : Column .bool n).get i = if vget v i then some (q i) else none := by
      intro v p q e
      rw [Column.get_eq_vget]
      show (if vget v i then some (Bitmap.get (Bitmap.ofFnIx n p h) i) else none) = _
      rw [Bitmap.get_ofFnIx n p q e]
    match a, b with
    | .win a qa ha, .win b qb hb =>
      refine (col _ _ (fun i => g (t.load a.data ⟨8 * qa + i.val, by omega⟩) (t.load b.data ⟨8 * qb + i.val, by omega⟩))
        fun k hk => by rw [A.ok, A.ok, hg]).trans ?_
      rw [Opd.get_win, Opd.get_win, vget_andValid]
      cases vget (winValid a.valid qa n ha) i <;> cases vget (winValid b.valid qb n hb) i <;> rfl
    | .win a qa ha, .lit (some y) =>
      refine (col _ _ (fun i => g (t.load a.data ⟨8 * qa + i.val, by omega⟩) y) fun k hk => by rw [A.ok, hg]).trans ?_
      rw [Opd.get_win]
      cases vget (winValid a.valid qa n ha) i <;> rfl
    | .lit (some x), .win b qb hb =>
      refine (col _ _ (fun i => g x (t.load b.data ⟨8 * qb + i.val, by omega⟩)) fun k hk => by rw [A.ok, hg]).trans ?_
      rw [Opd.get_win]
      cases vget (winValid b.valid qb n hb) i <;> rfl
    | .lit (some x), .lit (some y) => simp [Opd.get, DType.canon_id]
    | .lit none, _ => simp only [Opd.get, Opd.get_nulls]
    | .win a qa ha, .lit none => simp only [Opd.get, Opd.get_nulls]; cases a.get _ <;> rfl
    | .lit (some x), .lit none => simp only [Opd.get, Opd.get_nulls]

@[inline] instance KeyRd.val (t : DType) : KeyRd t (fun x => x) := ⟨fun s o oU ho k h => t.loadOff s o oU ho k h, fun _ _ _ _ _ _ => DType.loadOff_eq ..⟩

/-- Teste cuja chave é o próprio valor. -/
@[inline] def Kern2.testIx {t : DType} (g : t.Val → t.Val → Bool) : Kern2 (t := t) (u := t) (v := .bool) (fun x y => some (g x y)) :=
  .testKey (fun x => x) g g (A := KeyRd.val t) fun _ _ => rfl

/-! ## `float64` e `float32` -/

theorem Float64Key.okey_toBits (nan b : UInt64) : okey nan (Float.ofBits b).toBits = okey nan b := by
  classical
  rw [FloatKey.bits_ofBits64 b]
  split
  · rename_i h; rw [okey_nan _ h]; rfl
  · rfl

theorem Float32Key.okey_toBits (nan b : UInt32) : okey nan (Float32.ofBits b).toBits = okey nan b := by
  classical
  rw [FloatKey.bits_ofBits32 b]
  split
  · rename_i h; rw [okey_nan _ h]; rfl
  · rfl

/-- **`==` pelas chaves**: os `NaN` são iguais entre si, e `-0.0 = 0.0`. -/
theorem Float64Key.okey_eq (a b : UInt64) :
    (okey 0xFFFFFFFFFFFFFFFF a == okey 0xFFFFFFFFFFFFFFFF b) = DType.floatEq (Float.ofBits a) (Float.ofBits b) := by
  rw [DType.floatEq_eq, ← okey_lt, ← okey_lt, Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
  omega

theorem Float32Key.okey_eq (a b : UInt32) :
    (okey 0xFFFFFFFF a == okey 0xFFFFFFFF b) = DType.float32Eq (Float32.ofBits a) (Float32.ofBits b) := by
  rw [DType.float32Eq_eq, ← okey_lt, ← okey_lt, Bool.eq_iff_iff, beq_iff_eq, ← UInt32.toNat_inj]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt]
  omega

@[inline] instance KeyRd.f64 : KeyRd .float64 (fun x => Float64Key.okey 0xFFFFFFFFFFFFFFFF (Float.toBits x)) :=
  ⟨fun s o oU ho k h => Float64Key.okey 0xFFFFFFFFFFFFFFFF (Buf.getOff s o oU ho k h),
    fun s o oU ho k h => by rw [Buf.getOff_eq]; exact (Float64Key.okey_toBits _ _).symm⟩

/-- Teste entre dois `float64` pelas chaves. -/
@[inline] def Kern2.test64 (cmp : UInt64 → UInt64 → Bool) (g : Float → Float → Bool)
    (hg : ∀ a b, cmp (Float64Key.okey 0xFFFFFFFFFFFFFFFF a) (Float64Key.okey 0xFFFFFFFFFFFFFFFF b) = g (Float.ofBits a) (Float.ofBits b)) :
    Kern2 (t := .float64) (u := .float64) (v := .bool) (fun x y => some (g x y)) :=
  .testKey (t := .float64) (fun x => Float64Key.okey 0xFFFFFFFFFFFFFFFF (Float.toBits x))
    (A := KeyRd.f64) cmp g fun x y => by rw [hg, Float.ofBits_toBits, Float.ofBits_toBits]

@[inline] instance KeyRd.f32 : KeyRd .float32 (fun x => Float32Key.okey 0xFFFFFFFF (Float32.toBits x)) :=
  ⟨fun s o oU ho k h => Float32Key.okey 0xFFFFFFFF (Buf.getOff s o oU ho k h),
    fun s o oU ho k h => by rw [Buf.getOff_eq]; exact (Float32Key.okey_toBits _ _).symm⟩

/-- Teste entre dois `float32` pelas chaves. -/
@[inline] def Kern2.test32 (cmp : UInt32 → UInt32 → Bool) (g : Float32 → Float32 → Bool)
    (hg : ∀ a b, cmp (Float32Key.okey 0xFFFFFFFF a) (Float32Key.okey 0xFFFFFFFF b) = g (Float32.ofBits a) (Float32.ofBits b)) :
    Kern2 (t := .float32) (u := .float32) (v := .bool) (fun x y => some (g x y)) :=
  .testKey (t := .float32) (fun x => Float32Key.okey 0xFFFFFFFF (Float32.toBits x))
    (A := KeyRd.f32) cmp g fun x y => by rw [hg, Float32Key.ofBits_toBits, Float32Key.ofBits_toBits]

/-- Teste de um `float64` nos bits. -/
@[inline] def Kern1.test64 (w : UInt64 → Bool) (g : Float → Bool) (e : ∀ b, w b = g (Float.ofBits b)) :
    Kern1 (t := .float64) (u := .bool) (fun x => some (g x)) where
  run {n} h c := { data := Bitmap.ofFnIx n (fun k hk => w (Buf.getOff c.data 0 0 rfl k (by omega))) h, valid := c.valid }
  ok {n} h c i := by
    have hb := Bitmap.get_ofFnIx n (fun k hk => w (Buf.getOff c.data 0 0 rfl k (by omega))) (fun i => w (Buf.get c.data i))
      (fun k hk => by simp only [Buf.getOff_eq, Nat.zero_add]) h i
    rw [Column.get_eq_vget, Column.get_eq_vget]
    have hd : ∀ b : Bitmap n, DType.load .bool b i = b.get i := fun _ => rfl
    have hc : DType.load .float64 c.data i = Float.ofBits (Buf.get c.data i) := rfl
    rw [e] at hb
    simp only [hd, hb, hc]
    cases vget c.valid i <;> rfl

/-- `is_nan` nos bits. -/
@[inline] def nanB (b : UInt64) : Bool := decide (b &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000)

theorem nanB_eq (b : UInt64) : nanB b = (Float.ofBits b).isNaN := by
  rw [nanB, Bool.eq_iff_iff, decide_eq_true_eq, Float64Key.isNaN_ofBits, FloatKey.nanTest64]

/-- `is_finite` nos bits: o módulo é menor que o do infinito. -/
@[inline] def finB (b : UInt64) : Bool := decide (b &&& 0x7FFFFFFFFFFFFFFF < 0x7FF0000000000000)

theorem finB_eq (b : UInt64) : finB b = (Float.ofBits b).isFinite := by
  classical
  have hm := Float64Key.toNat_mag b
  have e : (0x7FF0000000000000 : UInt64).toNat = 2047 * 2 ^ 52 := rfl
  rw [finB, Bool.eq_iff_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hm, e]
  show _ ↔ (Float.ofBits b).toModel.unpack.isFinite = true
  by_cases h : FloatKey.isNan64 b
  · have hn : (Float.ofBits b).toModel.unpack.isNaN = true := (Float64Key.isNaN_ofBits b).mpr h
    unfold FloatKey.isNan64 at h
    cases x : (Float.ofBits b).toModel.unpack <;> rw [x] at hn <;>
      simp [Float.Model.UnpackedFloat.isNaN, Float.Model.UnpackedFloat.isFinite] at hn ⊢ <;> omega
  · rw [Float64Key.unpack_ofBits h]
    obtain ⟨c, e, m, hk, E, M, hE, hM, s, hs, hc⟩ := Float64Key.tkey_bits b h
    have hl := b.toNat_lt
    have hb : b.toNat % 2 ^ 63 = E * 2 ^ 52 + M := by omega
    have hM' : M < 2 ^ 52 := by omega
    cases x : Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64 b.toBitVec with
    | notANumber => 
      rw [x] at hk
      have := congrArg Prod.fst hk
      simp [FloatLt.tkey, Float.Model.UnpackedFloat.isNaN] at this
      split at hs <;> omega
    | infinity g =>
      rw [x] at hk
      have := congrArg Prod.fst hk
      simp only [Float.Model.UnpackedFloat.isFinite, Bool.false_eq_true, iff_false]
      cases g <;> simp [FloatLt.tkey, FloatLt.key, Float.Model.UnpackedFloat.isNaN] at this <;> split at hs <;> omega
    | zero g =>
      rw [x] at hk
      have := congrArg Prod.fst hk
      simp only [Float.Model.UnpackedFloat.isFinite, iff_true]
      cases g <;> simp [FloatLt.tkey, FloatLt.key, Float.Model.UnpackedFloat.isNaN] at this <;> split at hs <;> omega
    | finite g =>
      rw [x] at hk
      have := congrArg Prod.fst hk
      simp only [Float.Model.UnpackedFloat.isFinite, iff_true]
      cases g <;> simp [FloatLt.tkey, FloatLt.key, Float.Model.UnpackedFloat.isNaN] at this <;> split at hs <;> omega

/-- `is_infinite` nos bits. -/
@[inline] def infB (b : UInt64) : Bool := b &&& 0x7FFFFFFFFFFFFFFF == 0x7FF0000000000000

theorem infB_eq (b : UInt64) : infB b = (Float.ofBits b).isInf := by
  have h : (Float.ofBits b).isInf = (!(Float.ofBits b).isFinite && !(Float.ofBits b).isNaN) := by
    show (Float.ofBits b).toModel.unpack.isInf = (!(Float.ofBits b).toModel.unpack.isFinite && !(Float.ofBits b).toModel.unpack.isNaN)
    cases (Float.ofBits b).toModel.unpack <;> rfl
  rw [h, ← finB_eq, ← nanB_eq, Bool.eq_iff_iff]
  simp only [infB, finB, nanB, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← UInt64.toNat_inj, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  omega

end Tabulean
