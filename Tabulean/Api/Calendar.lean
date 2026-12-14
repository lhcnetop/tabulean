import Tabulean.Api.Dt

/-! # O calendário está certo

`Timestamp.civil` (do número do dia para ano, mês e dia) e `Timestamp.daysOf` (o contrário) usam
fórmulas inteiras curtas e pouco óbvias, as de H. Hinnant. Aqui está a prova de que uma desfaz a
outra, para **qualquer** ano, e de que `civil` só dá datas que existem (`daysInMonth`):

* `civil_spec`: `civil z` é uma data válida, e `daysOf` dela é `z`;
* `civil_daysOf`: `civil (daysOf y m d) = (y, m, d)` para toda data válida;
* `date_datetime`: `year`, `month`, `day` e `hour` de `datetime y m d h …` são os que foram dados.

O dia 0 é 1º de janeiro de 1970 (`civil_zero`), o que fixa a contagem. -/

namespace Tabulean.Timestamp

/-- Ano dentro do ciclo de 400 anos (que começa em 1º de março): o dia `doe` cai no ano `yoe`, e
só um ano bissexto tem o dia 365. -/
theorem yoe_spec (doe : Nat) (h : doe < 146097) (yoe : Nat)
    (hy : yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365) :
    yoe ≤ 399 ∧ 365 * yoe + yoe / 4 - yoe / 100 ≤ doe ∧ doe - (365 * yoe + yoe / 4 - yoe / 100) ≤ 365 ∧
    (doe - (365 * yoe + yoe / 4 - yoe / 100) = 365 → (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ (yoe + 1) % 400 = 0)) := by
  by_cases h4 : doe = 146096
  · subst h4; subst hy; decide
  obtain ⟨c, q, s, hd, hc, hq, hs, hr⟩ : ∃ c q s, doe = 36524 * c + 1461 * q + s ∧ c ≤ 3 ∧ q ≤ 24 ∧ s < 1461 ∧
      1461 * q + s < 36524 := ⟨doe / 36524, doe % 36524 / 1461, doe % 36524 % 1461, by omega⟩
  have e1 : doe / 36524 = c := by omega
  have e2 : doe / 146096 = 0 := by omega
  obtain ⟨u, hu, hu1⟩ : ∃ u, doe / 1460 = 25 * c + q + u ∧ (u = 0 ∧ s < 1460 ∨ u = 1 ∧ 1300 < s) := by
    by_cases hh : 24 * c + q + s < 1460
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  have ey : yoe = 100 * c + 4 * q + (s - u) / 365 := by rw [hy, hu, e1, e2]; omega
  have hk : (s - u) / 365 ≤ 3 := by omega
  generalize hkk : (s - u) / 365 = k at ey hk
  have e3 : yoe / 4 = 25 * c + q := by omega
  have e4 : yoe / 100 = c := by omega
  rw [e3, e4]
  refine ⟨by omega, by omega, by omega, fun h5 => ?_⟩
  have : k = 3 ∧ s = 1460 := by omega
  omega

/-- Mês e dia a partir do dia do ano, contado de 1º de março. -/
theorem md_spec : ∀ doy < 366,
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    (1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d ∧ d ≤ (if m = 2 then (if doy = 365 then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) ∧
     (153 * ((m + 9) % 12) + 2) / 5 + d - 1 = doy := by decide +kernel

/-- **`civil` dá uma data que existe, e ela é a do dia `z`**, para qualquer `z`. -/
theorem civil_spec (z : Int) : ∃ y m d, civil z = (y, m, d) ∧ (1 ≤ m ∧ m ≤ 12) ∧ (1 ≤ d ∧ d ≤ daysInMonth y m) ∧
    daysOf y m d = z := by
  refine ⟨_, _, _, rfl, ?_⟩
  obtain ⟨era, he⟩ : ∃ era, era = Int.fdiv (z + 719468) 146097 := ⟨_, rfl⟩
  have he' : era = (z + 719468) / 146097 := by rw [he, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  obtain ⟨doe, hdoe⟩ : ∃ doe, doe = (z + 719468 - era * 146097).toNat := ⟨_, rfl⟩
  obtain ⟨yoe, hyoe⟩ : ∃ yoe, yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := ⟨_, rfl⟩
  obtain ⟨doy, hdoy⟩ : ∃ doy, doy = doe - (365 * yoe + yoe / 4 - yoe / 100) := ⟨_, rfl⟩
  have hb : doe < 146097 := by omega
  obtain ⟨y1, y2, y3, y4⟩ := yoe_spec doe hb yoe hyoe
  rw [← hdoy] at y3 y4
  have hm := md_spec doy (by omega)
  simp only [← he, ← hdoe, ← hyoe, ← hdoy]
  dsimp only at hm
  generalize (5 * doy + 2) / 153 = mp at hm ⊢
  generalize doy - (153 * mp + 2) / 5 + 1 = d at hm ⊢
  generalize (if mp < 10 then mp + 3 else mp - 9) = m at hm ⊢
  obtain ⟨hm1, hd1, hd2, hdy⟩ := hm
  refine ⟨hm1, ⟨hd1, Nat.le_trans hd2 ?_⟩, ?_⟩
  · clear hyoe hdoy
    unfold daysInMonth
    by_cases h2 : m = 2
    · rw [ite_eq_left h2, ite_eq_left h2, show (if m ≤ 2 then (1 : Int) else 0) = 1 from ite_eq_left (by omega)]
      by_cases h5 : doy = 365
      · have := y4 h5
        rw [ite_eq_left h5, ite_eq_left (by omega)]
        exact Nat.le_refl _
      · rw [ite_eq_right h5]; split <;> omega
    · rw [ite_eq_right h2, ite_eq_right h2]; exact Nat.le_refl _
  · unfold daysOf
    dsimp only
    rw [hdy]
    have hy : (if m ≤ 2 then ((yoe : Int) + era * 400 + if m ≤ 2 then 1 else 0) - 1
        else (yoe : Int) + era * 400 + if m ≤ 2 then 1 else 0) = yoe + era * 400 := by split <;> omega
    rw [hy]
    have h1 : ((yoe : Int) + era * 400) / 400 = era := by omega
    rw [h1, show (yoe : Int) + era * 400 - era * 400 = yoe by omega]
    clear hyoe
    omega

/-- Dias antes do ano `y` (que começa em março). -/
def yearStart (y : Int) : Int := 365 * y + y / 4 - y / 100 + y / 400

theorem yearStart_lt {a b : Int} (h : a < b) : yearStart a + 365 ≤ yearStart b := by
  unfold yearStart; omega

theorem yearStart_lt_leap {a b : Int} (h : a < b) (hl : (a + 1) % 4 = 0 ∧ ((a + 1) % 100 ≠ 0 ∨ (a + 1) % 400 = 0)) :
    yearStart a + 366 ≤ yearStart b := by
  have : yearStart (a + 1) = yearStart a + 366 := by unfold yearStart; omega
  by_cases h1 : b = a + 1
  · subst h1; omega
  · have := yearStart_lt (a := a + 1) (b := b) (by omega); omega

/-- Dia do ano, contado de 1º de março. -/
def marchDay (m d : Nat) : Nat := (153 * ((m + 9) % 12) + 2) / 5 + d - 1

/-- Ano que começa em março. -/
def marchYear (y : Int) (m : Nat) : Int := if m ≤ 2 then y - 1 else y

theorem daysOf_eq (y : Int) (m d : Nat) : daysOf y m d = yearStart (marchYear y m) + marchDay m d - 719468 := by
  unfold daysOf
  dsimp only
  show _ = yearStart (if m ≤ 2 then y - 1 else y) + (((153 * ((m + 9) % 12) + 2) / 5 + d - 1 : Nat) : Int) - 719468
  generalize (if m ≤ 2 then y - 1 else y) = a
  generalize (153 * ((m + 9) % 12) + 2) / 5 + d - 1 = b
  unfold yearStart; omega

/-- Mês e dia de volta a partir do dia do ano. -/
def ofMarchDay (doy : Nat) : Nat × Nat :=
  let mp := (5 * doy + 2) / 153
  (if mp < 10 then mp + 3 else mp - 9, doy - (153 * mp + 2) / 5 + 1)

theorem ofMarchDay_marchDay : ∀ m : Fin 13, ∀ d : Fin 32, 1 ≤ m.val → 1 ≤ d.val →
    d.val ≤ (if m.val = 2 then 29 else if m.val = 4 ∨ m.val = 6 ∨ m.val = 9 ∨ m.val = 11 then 30 else 31) →
    ofMarchDay (marchDay m d) = (m.val, d.val) ∧ marchDay m d ≤ 365 ∧
      (marchDay m d = 365 → m.val = 2 ∧ d.val = 29) := by decide +kernel

theorem marchDay_spec {y : Int} {m d : Nat} (hm : 1 ≤ m ∧ m ≤ 12) (hd : 1 ≤ d ∧ d ≤ daysInMonth y m) :
    ofMarchDay (marchDay m d) = (m, d) ∧ marchDay m d ≤ 365 ∧
      (marchDay m d = 365 → (marchYear y m + 1) % 4 = 0 ∧ ((marchYear y m + 1) % 100 ≠ 0 ∨ (marchYear y m + 1) % 400 = 0)) := by
  have hb : d ≤ (if m = 2 then 29 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31) := by
    refine Nat.le_trans hd.2 ?_
    unfold daysInMonth
    by_cases h2 : m = 2
    · rw [ite_eq_left h2, ite_eq_left h2]; split <;> omega
    · rw [ite_eq_right h2, ite_eq_right h2]; exact Nat.le_refl _
  have hd32 : d < 32 := by
    have := hb; split at this
    · omega
    · split at this <;> omega
  obtain ⟨h1, h2, h3⟩ := ofMarchDay_marchDay ⟨m, by omega⟩ ⟨d, hd32⟩ hm.1 hd.1 hb
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨e1, e2⟩ := h3 h
  have e1 : m = 2 := e1
  have e2 : d = 29 := e2
  subst e1; subst e2
  have := hd.2
  unfold daysInMonth at this
  rw [ite_eq_left rfl] at this
  unfold marchYear
  rw [ite_eq_left (by decide)]
  split at this
  · simpa using ‹_›
  · omega

theorem yearStart_mono {a b : Int} (h : a < b) {k : Nat} (hk : k ≤ 365)
    (hl : k = 365 → (a + 1) % 4 = 0 ∧ ((a + 1) % 100 ≠ 0 ∨ (a + 1) % 400 = 0)) :
    yearStart a + k < yearStart b := by
  by_cases h5 : k = 365
  · have := yearStart_lt_leap h (hl h5); omega
  · have := yearStart_lt h; omega

/-- **`civil` desfaz `daysOf`** em toda data que existe: ano, mês e dia voltam iguais. -/
theorem civil_daysOf {y : Int} {m d : Nat} (hm : 1 ≤ m ∧ m ≤ 12) (hd : 1 ≤ d ∧ d ≤ daysInMonth y m) :
    civil (daysOf y m d) = (y, m, d) := by
  obtain ⟨y', m', d', e, hm', hd', h⟩ := civil_spec (daysOf y m d)
  rw [e]
  rw [daysOf_eq, daysOf_eq] at h
  obtain ⟨a1, a2, a3⟩ := marchDay_spec hm hd
  obtain ⟨b1, b2, b3⟩ := marchDay_spec hm' hd'
  have hy : marchYear y' m' = marchYear y m := by
    rcases Int.lt_trichotomy (marchYear y' m') (marchYear y m) with hl | hl | hl
    · have := yearStart_mono hl b2 b3; omega
    · exact hl
    · have := yearStart_mono hl a2 a3; omega
  have hk : marchDay m' d' = marchDay m d := by rw [hy] at h; omega
  rw [hk, a1] at b1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj b1
  unfold marchYear at hy
  have : y' = y := by split at hy <;> omega
  rw [this]

theorem civil_zero : civil 0 = (1970, 1, 1) := by decide

/-- O mês vai de 1 a 12, e o dia existe nele. -/
theorem month_day_spec (t : Timestamp) : ∃ y m d, civil t.days = (y, m, d) ∧
    t.month.toInt = (m : Int) ∧ t.day.toInt = (d : Int) ∧ (1 ≤ m ∧ m ≤ 12) ∧ 1 ≤ d ∧ d ≤ daysInMonth y m := by
  obtain ⟨y, m, d, e, hm, hd, _⟩ := civil_spec t.days
  have hd31 : d ≤ 31 := by
    have := hd.2; unfold daysInMonth at this; split at this <;> split at this <;> omega
  refine ⟨y, m, d, e, ?_, ?_, hm, hd⟩
  · unfold month; rw [e]; show (Int32.ofInt (m : Int)).toInt = m; exact Int32.toInt_ofInt_of_le (by omega) (by omega)
  · unfold day; rw [e]; show (Int32.ofInt (d : Int)).toInt = d; exact Int32.toInt_ofInt_of_le (by omega) (by omega)

/-- **As partes de `datetime` são as que foram dadas.** -/
theorem date_datetime (y : Int) (m d h mi s us : Nat) (v : ValidDatetime y m d h mi s us) :
    let t := datetime y m d h mi s us v
    t.year.toInt = y ∧ t.month.toInt = m ∧ t.day.toInt = d ∧ t.hour.toInt = h := by
  dsimp only
  obtain ⟨e, hh⟩ := days_hour_datetime y m d h mi s us v
  have c := civil_daysOf v.2.1 v.2.2.1
  rw [← e] at c
  obtain ⟨y', m', d', e', hm, hd, _⟩ := month_day_spec (datetime y m d h mi s us v)
  rw [c] at e'
  obtain ⟨rfl, e''⟩ := Prod.mk.inj e'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
  have hy := v.1
  refine ⟨?_, hm, hd, hh⟩
  unfold year; rw [c]; exact Int32.toInt_ofInt_of_le (by omega) (by omega)

end Tabulean.Timestamp
