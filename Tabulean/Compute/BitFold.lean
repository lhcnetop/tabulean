import Tabulean.Compute.WholeIx
import Tabulean.Proof.ParquetBits

/-! # Percorrer só as linhas ligadas de um bitmap

`bitFold m f lo hi a` acumula, em ordem, as linhas de `[lo, hi)` com o bit ligado em `m`. O bitmap é lido em palavras de 64 bits:
uma palavra zerada é pulada, uma cheia dispensa os testes, e nas outras cada passo vai direto ao próximo bit ligado (`tz`). Testar
linha a linha custaria um salto por linha, que num filtro o processador erra muito.

**Prova:** `bitFold_eq`, o mesmo que testar linha a linha. -/

set_option linter.deprecated false

namespace Tabulean
open IO.K (bitAt)

theorem Bitmap.get_bitAt {n : Nat} (b : Bitmap n) (i : Fin n) : b.get i = bitAt b.bytes i.val := by
  have h : b.bytes.size = (n + 7) / 8 := b.size_eq.trans (Nat.mul_one _)
  unfold Bitmap.get bitAt bit8
  congr 3

namespace BitWord

/-- Posição de um bit, pelos seis bits de cima do produto da potência de dois por uma constante de De Bruijn. -/
def tzTable : ByteArray := ⟨#[0, 1, 2, 53, 3, 7, 54, 27, 4, 38, 41, 8, 34, 55, 48, 28, 62, 5, 39, 46, 44, 42, 22, 9, 24, 35, 59, 56, 49, 18,
  29, 11, 63, 52, 6, 26, 37, 40, 33, 47, 61, 45, 43, 21, 23, 58, 17, 10, 51, 25, 36, 32, 60, 20, 57, 16, 50, 31, 19, 15, 30, 14, 13, 12]⟩

/-- `k`, dado `2 ^ k`. -/
@[inline] def tz (p : UInt64) : USize := (IO.gbu tzTable ((p * 0x022fdd63cc95386d) >>> 58).toUSize).toUSize

theorem table_lt : ∀ i : Fin 64, (IO.gb tzTable i.val).toNat < 64 := by decide +kernel
theorem table_pow : ∀ k : Fin 64, (IO.gb tzTable ((UInt64.ofNat (2 ^ k.val) * 0x022fdd63cc95386d) >>> 58).toNat).toNat = k.val := by decide +kernel

theorem tz_eq (p : UInt64) : (tz p).toNat = (IO.gb tzTable ((p * 0x022fdd63cc95386d) >>> 58).toNat).toNat := by
  have hu := USize.le_size
  have h : ((p * 0x022fdd63cc95386d) >>> 58).toNat < 64 := by
    generalize p * 0x022fdd63cc95386d = z
    have := z.toNat_lt
    rw [UInt64.toNat_shiftRight, show (58 : UInt64).toNat % 64 = 58 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have hs : tzTable.size < USize.size := by show 64 < _; omega
  have e : ((p * 0x022fdd63cc95386d) >>> 58).toUSize.toNat = ((p * 0x022fdd63cc95386d) >>> 58).toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  unfold tz
  rw [Parquet.gbu_eq _ hs, e, UInt8.toNat_toUSize]

theorem tz_lt (p : UInt64) : (tz p).toNat < 64 := by
  rw [tz_eq]
  generalize ((p * 0x022fdd63cc95386d) >>> 58).toNat = j
  by_cases h : j < 64
  · exact table_lt ⟨j, h⟩
  · have : IO.gb tzTable j = 0 := by unfold IO.gb; rw [dif_neg (show ¬ j < tzTable.size from h)]
    rw [this]; decide

theorem tz_pow {p : UInt64} {k : Nat} (hk : k < 64) (h : p.toNat = 2 ^ k) : (tz p).toNat = k := by
  have : p = UInt64.ofNat (2 ^ k) := by rw [← h]; simp
  rw [tz_eq, this]; exact table_pow ⟨k, hk⟩

/-- Um número positivo é uma potência de dois vezes um ímpar. -/
theorem exists_odd : ∀ x : Nat, 0 < x → ∃ k m, x = 2 ^ k * (2 * m + 1) := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro hx
    by_cases h : x % 2 = 1
    · exact ⟨0, x / 2, by omega⟩
    · obtain ⟨k, m, e⟩ := ih (x / 2) (by omega) (by omega)
      exact ⟨k + 1, m, by rw [Nat.pow_succ, Nat.mul_right_comm, ← e]; omega⟩

theorem and_pred (k m : Nat) : 2 ^ k * (2 * m + 1) &&& (2 ^ k * (2 * m + 1) - 1) = 2 ^ k * (2 * m) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have e1 : 2 ^ k * (2 * m + 1) - 1 = 2 ^ k * (2 * m) + (2 ^ k - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  have h0 : 2 ^ k * (2 * m + 1) = 2 ^ k * (2 * m + 1) + 0 := rfl
  rw [Nat.testBit_and, e1, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases h : i < k
  · simp [h, show ¬ k ≤ i by omega]
  · simp only [h, ite_false, show k ≤ i by omega, decide_true, Bool.true_and]
    cases hj : i - k with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, Bool.and_self]

/-- Tirar de `x` o bit ligado mais baixo: a posição `k` dele, e o que sobra. -/
theorem lowest (x : UInt64) (hx : x ≠ 0) : ∃ k, k < 64 ∧ (x - (x &&& (x - 1))).toNat = 2 ^ k ∧ (x &&& (x - 1)).toNat < x.toNat ∧
    x.toNat.testBit k = true ∧ (∀ i, i < k → x.toNat.testBit i = false) ∧ (∀ i, i ≤ k → (x &&& (x - 1)).toNat.testBit i = false) ∧
    ∀ i, k < i → (x &&& (x - 1)).toNat.testBit i = x.toNat.testBit i := by
  have h0 : 0 < x.toNat := Nat.pos_of_ne_zero fun h => hx (UInt64.toNat_inj.mp h)
  obtain ⟨k, m, e⟩ := exists_odd x.toNat h0
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (x - 1).toNat = x.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h0)
  have ey : (x &&& (x - 1)).toNat = 2 ^ k * (2 * m) := by rw [UInt64.toNat_and, h1, e, and_pred]
  have e' : x.toNat = 2 ^ k * (2 * m) + 2 ^ k := by rw [e, Nat.mul_add, Nat.mul_one]
  have hle : x &&& (x - 1) ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
  refine ⟨k, ?_, ?_, by omega, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := x.toNat_lt
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  · rw [UInt64.toNat_sub_of_le _ _ hle]; omega
  · rw [e, Nat.testBit_two_pow_mul]; simp [Nat.testBit_zero]
  · rw [e, Nat.testBit_two_pow_mul]; simp [show ¬ k ≤ i by omega]
  · rw [ey, Nat.testBit_two_pow_mul]
    by_cases c : k ≤ i
    · rw [show i - k = 0 by omega]; simp [Nat.testBit_zero]
    · simp [c]
  · rw [ey, e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, show i - k = (i - k - 1) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]

end BitWord
open BitWord

variable {β : Type} {n : Nat}

/-- Acumular só onde `p` vale. -/
@[inline] def onlyIf (p : Nat → Bool) (g : β → Fin n → β) (a : β) (i : Fin n) : β := if p i.val then g a i else a

theorem foldR_none (p : Nat → Bool) (g : β → Fin n → β) (hi : Nat) : ∀ (d lo : Nat) (a : β), hi - lo = d → (∀ i, lo ≤ i → i < hi → p i = false) →
    foldR (onlyIf p g) lo hi a = a := by
  intro d
  induction d with
  | zero => intro lo a h _; exact foldR_stop_of_ge _ _ _ _ (by omega)
  | succ d ih =>
    intro lo a h hp
    by_cases hn : lo < n
    · rw [foldR_step _ lo hi a (by omega) hn, ih (lo + 1) _ (by omega) fun i h1 h2 => hp i (by omega) h2, onlyIf, hp lo (Nat.le_refl _) (by omega)]; rfl
    · exact foldR_stop _ _ _ _ (by omega)

theorem foldR_congr' {f g : β → Fin n → β} (hi : Nat) : ∀ (d lo : Nat) (a : β), hi - lo = d → (∀ (i : Fin n) a, lo ≤ i.val → i.val < hi → f a i = g a i) →
    foldR f lo hi a = foldR g lo hi a := by
  intro d
  induction d with
  | zero => intro lo a h _; rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ d ih =>
    intro lo a h hp
    by_cases hn : lo < n
    · rw [foldR_step f lo hi a (by omega) hn, foldR_step g lo hi a (by omega) hn, hp ⟨lo, hn⟩ a (Nat.le_refl _) (by show lo < hi; omega),
        ih (lo + 1) _ (by omega) fun i a h1 h2 => hp i a (by omega) h2]
    · rw [foldR_stop f _ _ _ (by omega), foldR_stop g _ _ _ (by omega)]

/-- As linhas `o + r` com o bit `r` ligado em `x`. -/
@[specialize] def wordFold (f : β → (k : USize) → k.toNat < n → β) (o : USize) (ho : o.toNat + 64 ≤ n) (hn : n < USize.size) (x : UInt64) (a : β) : β :=
  if h : x = 0 then a
  else
    let y := x &&& (x - 1)
    let r := tz (x - y)
    have hr : r.toNat < 64 := tz_lt _
    wordFold f o ho hn y (f a (o + r) (by rw [usize_toNat_add_lt _ _ (by omega)]; omega))
termination_by x.toNat
decreasing_by obtain ⟨_, _, _, h, _⟩ := lowest x h; exact h

theorem wordFold_eq (f : β → (k : USize) → k.toNat < n → β) (g : β → Fin n → β) (e : ∀ a k h, f a k h = g a ⟨k.toNat, h⟩)
    (o : USize) (ho : o.toNat + 64 ≤ n) (hn : n < USize.size) (x : UInt64) (a : β) :
    wordFold f o ho hn x a = foldR (onlyIf (fun i => x.toNat.testBit (i - o.toNat)) g) o.toNat (o.toNat + 64) a := by
  fun_induction wordFold f o ho hn x a with
  | case1 a => exact (foldR_none _ _ _ _ _ _ rfl fun i _ _ => by simp).symm
  | case2 x a h y r _ ih =>
    obtain ⟨k, hk, h1, _, h3, h4, h5, h6⟩ := lowest x h
    have hr : r.toNat = k := tz_pow hk h1
    have hor : (o + r).toNat = o.toNat + k := by rw [usize_toNat_add_lt _ _ (by omega), hr]
    rw [ih, foldR_split _ o.toNat (o.toNat + k + 1) _ _ (by omega) (by omega),
      foldR_split (onlyIf (fun i => x.toNat.testBit (i - o.toNat)) g) o.toNat (o.toNat + k + 1) _ _ (by omega) (by omega),
      foldR_split (onlyIf (fun i => x.toNat.testBit (i - o.toNat)) g) o.toNat (o.toNat + k) (o.toNat + k + 1) a (by omega) (by omega)]
    rw [foldR_none (fun i => y.toNat.testBit (i - o.toNat)) g (o.toNat + k + 1) _ o.toNat _ rfl fun i h7 h8 => h5 _ (by omega),
      foldR_none (fun i => x.toNat.testBit (i - o.toNat)) g (o.toNat + k) _ o.toNat _ rfl fun i h7 h8 => h4 _ (by omega),
      foldR_step _ (o.toNat + k) _ _ (by omega) (by omega), foldR_stop_of_ge _ (o.toNat + k + 1) (o.toNat + k + 1) _ (by omega)]
    have e2 : onlyIf (fun i => x.toNat.testBit (i - o.toNat)) g a ⟨o.toNat + k, by omega⟩ = f a (o + r) (by rw [hor]; omega) := by
      rw [e, onlyIf]
      simp only [Nat.add_sub_cancel_left, h3, ite_true]
      congr 1; exact Fin.ext hor.symm
    rw [e2]
    refine foldR_congr' _ _ _ _ rfl fun i a h7 h8 => ?_
    have : y.toNat.testBit (i.val - o.toNat) = x.toNat.testBit (i.val - o.toNat) := h6 _ (by omega)
    simp only [onlyIf, this]

/-- As palavras inteiras de `[i, hi)`. -/
@[specialize] def wordsFold (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (i hi : USize) (hhi : hi.toNat ≤ n) (h64 : hi.toNat % 64 = 0)
    (hi64 : i.toNat % 64 = 0) (hn : n < USize.size) (a : β) : β :=
  if h : i < hi then
    have hl := USize.lt_iff_toNat_lt.mp h
    have e : (i + 64).toNat = i.toNat + 64 := by
      have := USize.le_size
      have e64 : (64 : USize).toNat = 64 := by rw [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show 64 < USize.size; omega)
      rw [usize_toNat_add_lt _ _ (by omega), e64]
    let x := IO.rdu64 m.bytes (i >>> 3)
    let a := if x == 0 then a
      else if x == 0xFFFFFFFFFFFFFFFF then foldIx f i (i + 64) (by omega) a
      else wordFold f i (by omega) hn x a
    wordsFold m f (i + 64) hi hhi h64 (by omega) hn a
  else a
termination_by hi.toNat - i.toNat
decreasing_by omega

theorem shr3_toNat (i : USize) : (i >>> 3).toNat = i.toNat / 8 := Parquet.shr3 i

theorem wordsFold_eq (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (g : β → Fin n → β) (e : ∀ a k h, f a k h = g a ⟨k.toNat, h⟩)
    (i hi : USize) (hhi : hi.toNat ≤ n) (h64 : hi.toNat % 64 = 0) (hi64 : i.toNat % 64 = 0) (hn : n < USize.size) (a : β) :
    wordsFold m f i hi hhi h64 hi64 hn a = foldR (onlyIf (bitAt m.bytes) g) i.toNat hi.toNat a := by
  fun_induction wordsFold m f i hi hhi h64 hi64 hn a with
  | case1 i hi64 a h hl e' x a' ih =>
    rw [ih, foldR_split _ i.toNat (i.toNat + 64) _ _ (by omega) (by omega), e']
    congr 1
    have hb : ∀ k, k < 64 → x.toNat.testBit k = bitAt m.bytes (i.toNat + k) := fun k hk => by
      show (IO.rdu64 m.bytes (i >>> 3)).toNat.testBit k = _
      rw [Parquet.rdu64_eq, Parquet.rd64_testBit _ _ _ hk, shr3_toNat]
      congr 1; omega
    show (if x == 0 then a else if x == 0xFFFFFFFFFFFFFFFF then _ else _) = _
    split
    · rename_i h0
      have h0 := eq_of_beq h0
      exact (foldR_none _ _ _ _ _ _ rfl fun j h1 h2 => by
        have := hb (j - i.toNat) (by omega)
        rw [h0, show i.toNat + (j - i.toNat) = j by omega] at this
        rw [← this]; simp).symm
    · split
      · rename_i h1
        have h1 := eq_of_beq h1
        rw [foldIx_eq f g e, e']
        refine foldR_congr' _ _ _ _ rfl fun j a h2 h3 => ?_
        have := hb (j.val - i.toNat) (by omega)
        rw [h1, show i.toNat + (j.val - i.toNat) = j.val by omega] at this
        have ones : ∀ k : Fin 64, (0xFFFFFFFFFFFFFFFF : UInt64).toNat.testBit k.val = true := by decide +kernel
        rw [onlyIf, ← this, ones ⟨j.val - i.toNat, by omega⟩]; rfl
      · rw [wordFold_eq f g e]
        refine foldR_congr' _ _ _ _ rfl fun j a h2 h3 => ?_
        have := hb (j.val - i.toNat) (by omega)
        rw [show i.toNat + (j.val - i.toNat) = j.val by omega] at this
        simp only [onlyIf, this]
  | case2 i hi64 a h => rw [foldR_stop_of_ge _ _ _ _ (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]

/-- `bitFold` com os cortes dados: linhas até `c`, palavras até `d` e linhas até `hi`. -/
@[inline] def bitFoldAt (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (lo c d hi : Nat) (hc : c ≤ n) (hd : d ≤ n) (hhi : hi ≤ n)
    (hn : n < USize.size) (a : β) : β :=
  let row := fun a (k : USize) (h : k.toNat < n) => if m.get ⟨k.toNat, h⟩ then f a k h else a
  let a := foldIx row (USize.ofNat lo) (USize.ofNat c) (by rw [toNat_ofNat_lt (by omega)]; exact hc) a
  let a := if h : c % 64 = 0 ∧ d % 64 = 0 then
      wordsFold m f (USize.ofNat c) (USize.ofNat d) (by rw [toNat_ofNat_lt (by omega)]; exact hd) (by rw [toNat_ofNat_lt (by omega)]; exact h.2)
        (by rw [toNat_ofNat_lt (by omega)]; exact h.1) hn a
    else foldIx row (USize.ofNat c) (USize.ofNat d) (by rw [toNat_ofNat_lt (by omega)]; exact hd) a
  foldIx row (USize.ofNat d) (USize.ofNat hi) (by rw [toNat_ofNat_lt (by omega)]; exact hhi) a

theorem bitFoldAt_eq (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (g : β → Fin n → β) (e : ∀ a k h, f a k h = g a ⟨k.toNat, h⟩)
    (lo c d hi : Nat) (h1 : lo ≤ c) (h2 : c ≤ d) (h3 : d ≤ hi) (hc : c ≤ n) (hd : d ≤ n) (hhi : hi ≤ n) (hn : n < USize.size) (a : β) :
    bitFoldAt m f lo c d hi hc hd hhi hn a = foldR (fun a i => if m.get i then g a i else a) lo hi a := by
  have hrow : ∀ (lo hi : Nat) (hhi : hi ≤ n) (h2) (a : β), lo ≤ hi →
      foldIx (fun a (k : USize) (h : k.toNat < n) => if m.get ⟨k.toNat, h⟩ then f a k h else a) (USize.ofNat lo) (USize.ofNat hi) h2 a =
        foldR (fun a i => if m.get i then g a i else a) lo hi a := fun lo hi hhi h2 a h => by
    rw [foldIx_eq _ (fun a i => if m.get i then g a i else a) (fun a k h => by rw [e]), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have hfun : (fun a (i : Fin n) => if m.get i then g a i else a) = onlyIf (bitAt m.bytes) g := by
    funext a i; unfold onlyIf; rw [m.get_bitAt]
  unfold bitFoldAt
  simp only
  rw [hrow lo c hc _ _ h1, hrow d hi hhi _ _ h3, foldR_split _ lo c hi _ h1 (by omega), foldR_split _ c d hi _ h2 h3]
  congr 1
  split
  · rw [wordsFold_eq m f g e, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), hfun]
  · exact hrow c d hd _ _ h2

/-- Acumula, em ordem, as linhas de `[lo, hi)` com o bit ligado em `m`. -/
@[inline] def bitFold (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (lo hi : Nat) (hhi : hi ≤ n) (hn : n < USize.size) (a : β) : β :=
  let c := max (min lo hi) (min hi ((lo + 63) / 64 * 64))
  bitFoldAt m f (min lo hi) c (max c (hi / 64 * 64)) hi (by omega) (by omega) hhi hn a

/-- **Especificação de `bitFold`**: o mesmo que testar o bit de cada linha. -/
theorem bitFold_eq (m : Bitmap n) (f : β → (k : USize) → k.toNat < n → β) (g : β → Fin n → β) (e : ∀ a k h, f a k h = g a ⟨k.toNat, h⟩)
    (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : n < USize.size) (a : β) :
    bitFold m f lo hi hhi hn a = foldR (fun a i => if m.get i then g a i else a) lo hi a := by
  unfold bitFold
  simp only
  rw [bitFoldAt_eq m f g e _ _ _ _ (by omega) (by omega) (by omega), Nat.min_eq_left hlo]

end Tabulean
