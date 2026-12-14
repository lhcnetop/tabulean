import Tabulean.Compute.VecOps

/-! # Datas em inteiros de máquina

As funções de `.dt` são definidas em `Int`, que fora de 32 bits usa aritmética de precisão
arbitrária. Aqui estão as mesmas contas em `Int64` e `UInt32`, com a prova de que dão o mesmo valor.

* `fdivI` e `fmodI`: divisão que arredonda para baixo e resto não negativo;
* `doe`, `yoe`, `doy`, `mp`: os passos de `Timestamp.civil`. Os dias entram somados a 1000 eras de 400
  anos, o que deixa tudo não negativo para qualquer `Int64` de microssegundos. -/

namespace Tabulean
namespace DateInt

/-! ## `Int64` sem estouro -/

theorem toInt_add {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_sub {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_mul {a b : Int64} (h1 : -2 ^ 63 ≤ a.toInt * b.toInt) (h2 : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [Int64.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `toInt_mul` com uma constante à direita, para `omega` ver uma conta linear. -/
theorem toInt_mulR {a b : Int64} {n : Int} (hb : b.toInt = n) (h1 : -2 ^ 63 ≤ a.toInt * n) (h2 : a.toInt * n < 2 ^ 63) :
    (a * b).toInt = a.toInt * n := by subst hb; exact toInt_mul h1 h2

theorem toInt_mulL {a b : Int64} {n : Int} (ha : a.toInt = n) (h1 : -2 ^ 63 ≤ n * b.toInt) (h2 : n * b.toInt < 2 ^ 63) :
    (a * b).toInt = n * b.toInt := by subst ha; exact toInt_mul h1 h2

theorem toInt32_eq (a : Int64) : a.toInt32 = Int32.ofInt a.toInt := by
  rw [← Int64.toInt32_ofInt, Int64.ofInt_toInt]

theorem neg_iff (a : Int64) : a < 0 ↔ a.toInt < 0 := Int64.lt_iff_toInt_lt

/-- Resto não negativo, para `k > 0`. -/
@[inline] def fmodI (x k : Int64) : Int64 := let r := x % k; if r < 0 then r + k else r

theorem toInt_fmodI (x k : Int64) (hk : 0 < k.toInt) : (fmodI x k).toInt = x.toInt % k.toInt := by
  have h1 := Int.emod_nonneg x.toInt (show k.toInt ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x.toInt hk
  have h3 := k.toInt_lt
  have e : (x % k).toInt = x.toInt % k.toInt - if 0 ≤ x.toInt ∨ k.toInt ∣ x.toInt then 0 else k.toInt := by
    rw [Int64.toInt_mod, Int.tmod_eq_emod]; split <;> omega
  unfold fmodI
  simp only
  split at e
  · rw [ite_eq_right (by rw [neg_iff]; omega)]; omega
  · rw [ite_eq_left (by rw [neg_iff]; omega), toInt_add (by omega) (by omega)]; omega

/-- Divisão que arredonda para baixo, para `k > 0`. -/
@[inline] def fdivI (x k : Int64) : Int64 := let q := x / k; if x % k < 0 then q - 1 else q

theorem toInt_fdivI (x k : Int64) (hk : 0 < k.toInt) : (fdivI x k).toInt = x.toInt / k.toInt := by
  have h1 := Int.emod_nonneg x.toInt (show k.toInt ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x.toInt hk
  have e : (x % k).toInt = x.toInt % k.toInt - if 0 ≤ x.toInt ∨ k.toInt ∣ x.toInt then 0 else k.toInt := by
    rw [Int64.toInt_mod, Int.tmod_eq_emod]; split <;> omega
  have q : (x / k).toInt = x.toInt / k.toInt + if 0 ≤ x.toInt ∨ k.toInt ∣ x.toInt then 0 else 1 := by
    rw [Int64.toInt_div_of_ne_right _ _ (by rintro rfl; revert hk; decide), Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos hk]
  have l := (x / k).le_toInt
  have hq : -2 ^ 63 ≤ x.toInt / k.toInt := Int.le_ediv_of_mul_le hk (by
    have := x.le_toInt
    omega)
  unfold fdivI
  simp only
  split at e
  · rename_i c
    rw [ite_eq_left c] at q
    rw [ite_eq_right (by rw [neg_iff]; omega)]; omega
  · rename_i c
    rw [ite_eq_right c] at q
    have one : (1 : Int64).toInt = 1 := rfl
    have u := (x / k).toInt_lt
    rw [ite_eq_left (by rw [neg_iff]; omega), toInt_sub (by omega) (by omega)]; omega

/-! ## Dia e hora -/

@[inline] def daysI (x : Int64) : Int64 := fdivI x 86400000000

theorem toInt_daysI (x : Int64) : (daysI x).toInt = x.toInt / 86400000000 := toInt_fdivI _ _ (by decide)

@[inline] def hourI (x : Int64) : Int32 := (fmodI (fdivI x 3600000000) 24).toInt32

theorem hourI_eq (x : Int64) : hourI x = Int32.ofInt (x.toInt / 3600000000 % 24) := by
  unfold hourI
  rw [toInt32_eq, toInt_fmodI _ _ (by decide), toInt_fdivI _ _ (by decide)]; rfl

@[inline] def weekdayI (x : Int64) : Int32 := (fmodI (daysI x + 3) 7 + 1).toInt32

theorem weekdayI_eq (x : Int64) : weekdayI x = Int32.ofInt ((x.toInt / 86400000000 + 3) % 7 + 1) := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  have three : (3 : Int64).toInt = 3 := rfl
  have seven : (7 : Int64).toInt = 7 := rfl
  have one : (1 : Int64).toInt = 1 := rfl
  have e := toInt_daysI x
  have a : (daysI x + 3).toInt = x.toInt / 86400000000 + 3 := by rw [toInt_add (by omega) (by omega), e, three]
  have m := toInt_fmodI (daysI x + 3) 7 (by decide)
  rw [a, seven] at m
  unfold weekdayI
  rw [toInt32_eq, toInt_add (by omega) (by omega), m, one]

/-! ## Ano, mês e dia -/

/-- Subtração que para em zero, como em `Nat`. -/
@[inline] def subU (a b : UInt32) : UInt32 := if b ≤ a then a - b else 0

theorem toNat_subU (a b : UInt32) : (subU a b).toNat = a.toNat - b.toNat := by
  unfold subU
  split
  · rename_i h; exact UInt32.toNat_sub_of_le _ _ h
  · rename_i h
    have := mt UInt32.le_iff_toNat_le.mpr h
    show 0 = _; omega

/-- Dias desde 1970-01-01, mais 719468 e 1000 eras de 146097 dias. -/
@[inline] def shifted (d : Int64) : UInt32 := (d + 146816468).toUInt64.toUInt32

/-- Os dias de qualquer `Int64` de microssegundos. -/
def Small (d : Int64) : Prop := -106751992 ≤ d.toInt ∧ d.toInt ≤ 106751992

theorem small_daysI (x : Int64) : Small (daysI x) := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  unfold Small; rw [toInt_daysI]; omega

theorem toNat_shifted {d : Int64} (h : Small d) : ((shifted d).toNat : Int) = d.toInt + 146816468 := by
  unfold Small at h
  have k : (146816468 : Int64).toInt = 146816468 := rfl
  have e : (d + 146816468).toInt = d.toInt + 146816468 := by rw [toInt_add (by omega) (by omega), k]
  have n : ((d + 146816468).toUInt64.toNat : Int) = d.toInt + 146816468 := by
    rw [← e, Int64.toNat_toUInt64_of_le (by rw [Int64.le_iff_toInt_le]; show 0 ≤ _; omega)]
    exact Int.toNat_of_nonneg (by omega)
  unfold shifted
  rw [UInt64.toNat_toUInt32]; omega

@[inline] def doe (u : UInt32) : UInt32 := u % 146097
@[inline] def yoe (doe : UInt32) : UInt32 := subU (subU doe (doe / 1460) + doe / 36524) (doe / 146096) / 365
@[inline] def doy (doe yoe : UInt32) : UInt32 := subU doe (subU (365 * yoe + yoe / 4) (yoe / 100))
@[inline] def mp (doy : UInt32) : UInt32 := (5 * doy + 2) / 153

theorem doe_lt (u : UInt32) : (doe u).toNat < 146097 := by
  unfold doe; rw [UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)

theorem toNat_yoe {e : UInt32} (h : e.toNat < 146097) :
    (yoe e).toNat = (e.toNat - e.toNat / 1460 + e.toNat / 36524 - e.toNat / 146096) / 365 := by
  unfold yoe
  simp only [UInt32.toNat_div, toNat_subU, UInt32.toNat_add, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem yoe_lt {e : UInt32} (h : e.toNat < 146097) : (yoe e).toNat < 401 := by rw [toNat_yoe h]; omega

theorem toNat_doy {e y : UInt32} (h : y.toNat < 401) :
    (doy e y).toNat = e.toNat - (365 * y.toNat + y.toNat / 4 - y.toNat / 100) := by
  unfold doy
  simp only [UInt32.toNat_div, toNat_subU, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : 365 * y.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]

theorem toNat_mp {d : UInt32} (h : d.toNat < 146097) : (mp d).toNat = (5 * d.toNat + 2) / 153 := by
  unfold mp
  simp only [UInt32.toNat_div, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : 5 * d.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]

/-- Mês a partir de `mp`. -/
@[inline] def monthOf (mp : UInt32) : UInt32 := if mp < 10 then mp + 3 else mp - 9

theorem toNat_monthOf {p : UInt32} (h : p.toNat < 10000) :
    (monthOf p).toNat = if p.toNat < 10 then p.toNat + 3 else p.toNat - 9 := by
  unfold monthOf
  by_cases c : p.toNat < 10
  · rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr c), ite_eq_left c, UInt32.toNat_add]
    show (p.toNat + 3) % 2 ^ 32 = _; omega
  · rw [ite_eq_right (mt UInt32.lt_iff_toNat_lt.mp c), ite_eq_right c, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 9 ≤ _; omega))]
    rfl

/-- Dia do mês. -/
@[inline] def dayOf (doy mp : UInt32) : UInt32 := subU doy ((153 * mp + 2) / 5) + 1

theorem toNat_dayOf {d p : UInt32} (hd : d.toNat < 146097) (h : p.toNat < 10000) :
    (dayOf d p).toNat = d.toNat - (153 * p.toNat + 2) / 5 + 1 := by
  unfold dayOf
  simp only [UInt32.toNat_div, toNat_subU, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : 153 * p.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 153 * p.toNat + 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega)]

/-- Ano mais 400000. -/
@[inline] def yearOf (u yoe m : UInt32) : UInt32 := u / 146097 * 400 + yoe + (if m ≤ 2 then 1 else 0)

theorem toNat_yearOf {u y m : UInt32} (hu : u.toNat < 300000000) (hy : y.toNat < 401) :
    (yearOf u y m).toNat = u.toNat / 146097 * 400 + y.toNat + if m.toNat ≤ 2 then 1 else 0 := by
  unfold yearOf
  have c : (m ≤ 2) = (m.toNat ≤ 2) := propext UInt32.le_iff_toNat_le
  simp only [UInt32.toNat_div, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat, c]
  split <;> simp only [UInt32.reduceToNat] <;> omega

/-- **`civil` em `UInt32`.** -/
theorem civil_eq {d : Int64} (h : Small d) :
    let u := shifted d
    let e := doe u
    let y := yoe e
    let o := doy e y
    let p := mp o
    Timestamp.civil d.toInt = (((yearOf u y (monthOf p)).toNat : Int) - 400000, (monthOf p).toNat, (dayOf o p).toNat) ∧
      (shifted d).toNat < 300000000 := by
  intro u e y o p
  have hu : (u.toNat : Int) = d.toInt + 146816468 := toNat_shifted h
  unfold Small at h
  have hul : u.toNat < 300000000 := by omega
  have he : e.toNat = u.toNat % 146097 := UInt32.toNat_mod ..
  have hel := doe_lt u
  have hyl : y.toNat < 401 := yoe_lt hel
  have hol : o.toNat < 146097 := by have := toNat_doy (e := e) hyl; show (doy e y).toNat < _; omega
  have hpl : p.toNat < 10000 := by have := toNat_mp hol; show (mp o).toNat < _; omega
  refine ⟨?_, hul⟩
  have hera : (d.toInt + 719468) / 146097 = (u.toNat / 146097 : Nat) - 1000 := by omega
  have hdoe : (d.toInt + 719468 - (d.toInt + 719468) / 146097 * 146097).toNat = e.toNat := by omega
  unfold Timestamp.civil
  simp only
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), hdoe, ← toNat_yoe hel, ← toNat_doy hyl, ← toNat_mp hol, ← toNat_dayOf hol hpl,
    ← toNat_monthOf hpl, toNat_yearOf hul hyl, hera]
  refine Prod.ext ?_ rfl
  show ((y.toNat : Int) + _ + _) = _
  show (y.toNat : Int) + ((u.toNat / 146097 : Nat) - 1000) * 400 + (if (monthOf p).toNat ≤ 2 then 1 else 0) =
    ((u.toNat / 146097 * 400 + y.toNat + if (monthOf p).toNat ≤ 2 then 1 else 0 : Nat) : Int) - 400000
  split <;> omega

@[inline] def yearI (x : Int64) : Int32 :=
  let u := shifted (daysI x)
  let e := doe u
  let y := yoe e
  (yearOf u y (monthOf (mp (doy e y)))).toInt32 - 400000

@[inline] def monthI (x : Int64) : Int32 :=
  let e := doe (shifted (daysI x))
  (monthOf (mp (doy e (yoe e)))).toInt32

@[inline] def dayI (x : Int64) : Int32 :=
  let e := doe (shifted (daysI x))
  let o := doy e (yoe e)
  (dayOf o (mp o)).toInt32

theorem toInt32_nat (u : UInt32) : u.toInt32 = Int32.ofInt u.toNat := by
  apply Int32.toBitVec_inj.mp; show u.toBitVec = BitVec.ofInt 32 _; simp

theorem yearI_eq (x : Int64) : yearI x = Int32.ofInt (Timestamp.civil (x.toInt / 86400000000)).1 := by
  rw [← toInt_daysI, (civil_eq (small_daysI x)).1]
  simp only [yearI]
  rw [toInt32_nat, Int32.ofInt_sub]; rfl

theorem monthI_eq (x : Int64) : monthI x = Int32.ofInt (Timestamp.civil (x.toInt / 86400000000)).2.1 := by
  rw [← toInt_daysI, (civil_eq (small_daysI x)).1]
  exact toInt32_nat _

theorem dayI_eq (x : Int64) : dayI x = Int32.ofInt (Timestamp.civil (x.toInt / 86400000000)).2.2 := by
  rw [← toInt_daysI, (civil_eq (small_daysI x)).1]
  exact toInt32_nat _

end DateInt

namespace Timestamp

/-- Dias desde 1970-01-01 do dia `d/m/y` (algoritmo `days_from_civil` de H. Hinnant; inverso de `civil`). -/
def daysOf (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let doy : Int := ((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat)
  era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 + doy) - 719468

/-- Maior múltiplo de `len` (a partir de `origin`) que não passa de `x`; `len = 0` devolve `x`. -/
def floorTo (x len origin : Int) : Int := if len = 0 then x else x - (x - origin) % len

end Timestamp

namespace DateInt

/-! ## `truncate` -/

/-- Começo do intervalo de tamanho `len` que contém `x`. -/
@[inline] def floorI (len origin x : Int64) : Int64 := x - fmodI (x - origin) len

theorem toInt_floorI {len origin x : Int64} (h1 : 0 < len.toInt) (h2 : len.toInt ≤ 2 ^ 61) (h3 : 0 ≤ origin.toInt)
    (h4 : origin.toInt ≤ 2 ^ 61) (hx : -2 ^ 62 ≤ x.toInt) :
    (floorI len origin x).toInt = Timestamp.floorTo x.toInt len.toInt origin.toInt := by
  have u := x.toInt_lt
  have e : (x - origin).toInt = x.toInt - origin.toInt := toInt_sub (by omega) (by omega)
  have m := toInt_fmodI (x - origin) len h1
  have m1 := Int.emod_nonneg (x - origin).toInt (show len.toInt ≠ 0 by omega)
  have m2 := Int.emod_lt_of_pos (x - origin).toInt h1
  unfold floorI Timestamp.floorTo
  rw [toInt_sub (by omega) (by omega), m, e, ite_eq_right (by omega)]

/-- Dia do primeiro dia do mês `m0 + 1` do ano `y`. -/
@[inline] def firstI (y m0 : Int64) : Int64 :=
  let y := if m0 < 2 then y - 1 else y
  let era := fdivI y 400
  let yoe := y - era * 400
  let doy := fdivI (153 * fmodI (m0 + 10) 12 + 2) 5
  era * 146097 + (yoe * 365 + fdivI yoe 4 - fdivI yoe 100 + doy) - 719468

theorem toInt_firstI {y m0 : Int64} (hy : -1000000 ≤ y.toInt ∧ y.toInt ≤ 1000000) (hm : 0 ≤ m0.toInt ∧ m0.toInt < 12) :
    (firstI y m0).toInt = Timestamp.daysOf y.toInt (m0.toInt.toNat + 1) 1 := by
  have c1 : (1 : Int64).toInt = 1 := rfl
  have c2 : (2 : Int64).toInt = 2 := rfl
  have c3 : (400 : Int64).toInt = 400 := rfl
  have c4 : (153 : Int64).toInt = 153 := rfl
  have c5 : (10 : Int64).toInt = 10 := rfl
  have c6 : (12 : Int64).toInt = 12 := rfl
  have c7 : (5 : Int64).toInt = 5 := rfl
  have c8 : (146097 : Int64).toInt = 146097 := rfl
  have c9 : (365 : Int64).toInt = 365 := rfl
  have c10 : (4 : Int64).toInt = 4 := rfl
  have c11 : (100 : Int64).toInt = 100 := rfl
  have c12 : (719468 : Int64).toInt = 719468 := rfl
  have hy' : (if m0 < 2 then y - 1 else y).toInt = if m0.toInt + 1 ≤ 2 then y.toInt - 1 else y.toInt := by
    by_cases c : m0.toInt < 2
    · rw [ite_eq_left (Int64.lt_iff_toInt_lt.mpr c), ite_eq_left (by omega), toInt_sub (by omega) (by omega), c1]
    · rw [ite_eq_right (mt Int64.lt_iff_toInt_lt.mp c), ite_eq_right (by omega)]
  unfold firstI Timestamp.daysOf
  simp only
  have hy2 : (if m0.toInt.toNat + 1 ≤ 2 then y.toInt - 1 else y.toInt) = (if m0 < 2 then y - 1 else y).toInt := by
    rw [hy']; split <;> split <;> omega
  rw [hy2]
  have b : -1000001 ≤ (if m0 < 2 then y - 1 else y).toInt ∧ (if m0 < 2 then y - 1 else y).toInt ≤ 1000000 := by
    rw [hy']; split <;> omega
  generalize (if m0 < 2 then y - 1 else y) = z at b ⊢
  have e1 := toInt_fdivI z 400 (by decide)
  rw [c3] at e1
  have e2 : (fdivI z 400 * 400).toInt = z.toInt / 400 * 400 := by rw [toInt_mulR c3 (by omega) (by omega), e1]
  have e3 : (z - fdivI z 400 * 400).toInt = z.toInt - z.toInt / 400 * 400 := by rw [toInt_sub (by omega) (by omega), e2]
  generalize z - fdivI z 400 * 400 = q at e3 ⊢
  have e4 := toInt_fdivI q 4 (by decide)
  have e5 := toInt_fdivI q 100 (by decide)
  rw [c10] at e4; rw [c11] at e5
  have e6 : (m0 + 10).toInt = m0.toInt + 10 := by rw [toInt_add (by omega) (by omega), c5]
  have e7 := toInt_fmodI (m0 + 10) 12 (by decide)
  rw [c6, e6] at e7
  have e8 : (153 * fmodI (m0 + 10) 12).toInt = 153 * ((m0.toInt + 10) % 12) := by rw [toInt_mulL c4 (by omega) (by omega), e7]
  have e9 : (153 * fmodI (m0 + 10) 12 + 2).toInt = 153 * ((m0.toInt + 10) % 12) + 2 := by rw [toInt_add (by omega) (by omega), e8, c2]
  have e10 := toInt_fdivI (153 * fmodI (m0 + 10) 12 + 2) 5 (by decide)
  rw [c7, e9] at e10
  have e11 : (q * 365).toInt = q.toInt * 365 := by rw [toInt_mulR c9 (by omega) (by omega)]
  have e12 : (q * 365 + fdivI q 4).toInt = q.toInt * 365 + q.toInt / 4 := by rw [toInt_add (by omega) (by omega), e11, e4]
  have e13 : (q * 365 + fdivI q 4 - fdivI q 100).toInt = q.toInt * 365 + q.toInt / 4 - q.toInt / 100 := by
    rw [toInt_sub (by omega) (by omega), e12, e5]
  have e14 : (fdivI z 400 * 146097).toInt = z.toInt / 400 * 146097 := by rw [toInt_mulR c8 (by omega) (by omega), e1]
  have e15 := toInt_add (a := q * 365 + fdivI q 4 - fdivI q 100) (b := fdivI (153 * fmodI (m0 + 10) 12 + 2) 5) (by omega) (by omega)
  have e16 := toInt_add (a := fdivI z 400 * 146097) (b := q * 365 + fdivI q 4 - fdivI q 100 + fdivI (153 * fmodI (m0 + 10) 12 + 2) 5)
    (by omega) (by omega)
  rw [toInt_sub (by omega) (by omega), e16, e15, e14, e13, e10, c12, ← e3]
  have n0 : (((m0.toInt.toNat + 1 + 9) % 12 : Nat) : Int) = (m0.toInt + 10) % 12 := by omega
  have n1 : (((153 * ((m0.toInt.toNat + 1 + 9) % 12) + 2) / 5 + 1 - 1 : Nat) : Int) = (153 * ((m0.toInt + 10) % 12) + 2) / 5 := by
    rw [← n0]; omega
  rw [n1]

/-- Começo do intervalo de `m` meses que contém `x`. -/
@[inline] def monthsI (m x : Int64) : Int64 :=
  let u := shifted (daysI x)
  let e := doe u
  let y := yoe e
  let mo := monthOf (mp (doy e y))
  let k := ((yearOf u y mo).toUInt64.toInt64 - 401970) * 12 + (mo.toUInt64.toInt64 - 1)
  let k := k - fmodI k m
  firstI (1970 + fdivI k 12) (fmodI k 12) * 86400000000

theorem toInt_u32 (u : UInt32) : u.toUInt64.toInt64.toInt = u.toNat := by
  have h := u.toNat_lt
  show (BitVec.toInt _) = _
  rw [BitVec.toInt_eq_toNat_of_lt]
  · show ((u.toUInt64.toNat : Nat) : Int) = _; simp
  · show 2 * u.toUInt64.toNat < _; simp; omega

theorem toInt_monthsI {m x : Int64} (h1 : 0 < m.toInt) (h2 : m.toInt ≤ 12000) (hx : -8640000000000000000 ≤ x.toInt)
    (hx' : x.toInt ≤ 8640000000000000000) :
    let c := Timestamp.civil (x.toInt / 86400000000)
    let k := Timestamp.floorTo ((c.1 - 1970) * 12 + ((c.2.1 : Int) - 1)) m.toInt 0
    (monthsI m x).toInt = Timestamp.daysOf (1970 + k / 12) ((k % 12).toNat + 1) 1 * 86400000000 ∧
      -9223372036854775808 ≤ (monthsI m x).toInt ∧ (monthsI m x).toInt ≤ 9223372036854775807 := by
  have hc := (civil_eq (small_daysI x)).1
  have hs := toNat_shifted (small_daysI x)
  rw [toInt_daysI] at hc hs
  simp only [hc, monthsI]
  have hel := doe_lt (shifted (daysI x))
  have hyl := yoe_lt hel
  have hol := toNat_doy (e := doe (shifted (daysI x))) hyl
  have hml := toNat_mp (d := doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x))))) (by omega)
  have hmo := toNat_monthOf (p := mp (doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x)))))) (by omega)
  have hY := toNat_yearOf (u := shifted (daysI x)) (m := monthOf (mp (doy (doe (shifted (daysI x))) (yoe (doe (shifted (daysI x))))))) (by omega) hyl
  generalize yoe (doe (shifted (daysI x))) = y at *
  generalize mp (doy (doe (shifted (daysI x))) y) = p at *
  generalize monthOf p = mo at *
  generalize yearOf (shifted (daysI x)) y mo = Y at *
  have hmb : 1 ≤ mo.toNat ∧ mo.toNat ≤ 5000 := by split at hmo <;> omega
  have hYb : 127000 ≤ Y.toNat ∧ Y.toNat ≤ 677000 := by split at hY <;> omega
  have c1 : (1 : Int64).toInt = 1 := rfl
  have c12 : (12 : Int64).toInt = 12 := rfl
  have c3 : (401970 : Int64).toInt = 401970 := rfl
  have c4 : (1970 : Int64).toInt = 1970 := rfl
  have c5 : (86400000000 : Int64).toInt = 86400000000 := rfl
  have y1 := toInt_u32 Y
  have m1 := toInt_u32 mo
  have e1 : (Y.toUInt64.toInt64 - 401970).toInt = Y.toNat - 401970 := by rw [toInt_sub (by omega) (by omega), y1, c3]
  have e2 : (mo.toUInt64.toInt64 - 1).toInt = mo.toNat - 1 := by rw [toInt_sub (by omega) (by omega), m1, c1]
  have e3 : ((Y.toUInt64.toInt64 - 401970) * 12).toInt = (Y.toNat - 401970) * 12 := by rw [toInt_mulR c12 (by omega) (by omega), e1]
  have e4 : ((Y.toUInt64.toInt64 - 401970) * 12 + (mo.toUInt64.toInt64 - 1)).toInt = (Y.toNat - 401970) * 12 + (mo.toNat - 1) := by
    rw [toInt_add (by omega) (by omega), e3, e2]
  have e5 : ((Y.toNat : Int) - 400000 - 1970) * 12 + ((mo.toNat : Int) - 1) = (Y.toNat - 401970) * 12 + (mo.toNat - 1) := by omega
  rw [e5, ← e4]
  have kb : -3300000 ≤ ((Y.toUInt64.toInt64 - 401970) * 12 + (mo.toUInt64.toInt64 - 1)).toInt ∧
      ((Y.toUInt64.toInt64 - 401970) * 12 + (mo.toUInt64.toInt64 - 1)).toInt ≤ 3306000 := by rw [e4]; omega
  generalize (Y.toUInt64.toInt64 - 401970) * 12 + (mo.toUInt64.toInt64 - 1) = k at kb ⊢
  have f1 := toInt_fmodI k m h1
  have f2 := Int.emod_nonneg k.toInt (show m.toInt ≠ 0 by omega)
  have f3 := Int.emod_lt_of_pos k.toInt h1
  have f4 : (k - fmodI k m).toInt = Timestamp.floorTo k.toInt m.toInt 0 := by
    unfold Timestamp.floorTo
    rw [toInt_sub (by omega) (by omega), f1, ite_eq_right (by omega), Int.sub_zero]
  have f5 : (k - fmodI k m).toInt = k.toInt - k.toInt % m.toInt := by rw [toInt_sub (by omega) (by omega), f1]
  rw [← f4]
  generalize k - fmodI k m = j at f5 ⊢
  have g1 := toInt_fdivI j 12 (by decide)
  have g2 := toInt_fmodI j 12 (by decide)
  rw [c12] at g1 g2
  have g3 : (1970 + fdivI j 12).toInt = 1970 + j.toInt / 12 := by rw [toInt_add (by omega) (by omega), g1, c4]
  have g4 := toInt_firstI (y := 1970 + fdivI j 12) (m0 := fmodI j 12) (by omega) (by omega)
  rw [g3, g2] at g4
  have g5 : -106000000 ≤ Timestamp.daysOf (1970 + j.toInt / 12) ((j.toInt % 12).toNat + 1) 1 ∧
      Timestamp.daysOf (1970 + j.toInt / 12) ((j.toInt % 12).toNat + 1) 1 ≤ 106000000 := by
    unfold Timestamp.daysOf; dsimp only; split <;> omega
  rw [toInt_mulR c5 (by omega) (by omega), g4]
  exact ⟨rfl, by omega, by omega⟩

end DateInt
end Tabulean
