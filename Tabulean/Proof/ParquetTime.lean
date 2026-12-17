import Tabulean.Parquet

/-! # As horas em microssegundos de um arquivo

`microsToNanos_exact`: toda hora do dia em microssegundos é lida sem perda, e o que não é hora do dia continua a não ser
(`microsToNanos_inDay`). `nanosCols_row`: converter as colunas é converter cada valor. -/

namespace Tabulean.Parquet

/-- **A leitura é exata**: um número de microssegundos que cabe em nanossegundos é multiplicado por mil, sem estouro. -/
theorem microsToNanos_exact (x : Int64) (h1 : -9223372036854775 ≤ x.toInt) (h2 : x.toInt ≤ 9223372036854775) :
    (microsToNanos x).toInt = x.toInt * 1000 := by
  have e1 : (-9223372036854775 : Int64).toInt = -9223372036854775 := by decide
  have e2 : (9223372036854775 : Int64).toInt = 9223372036854775 := by decide
  have e3 : (1000 : Int64).toInt = 1000 := by decide
  unfold microsToNanos
  rw [if_neg (by rw [Int64.lt_iff_toInt_lt, e1]; omega), if_neg (by rw [Int64.lt_iff_toInt_lt, e2]; omega), Int64.toInt_mul, e3]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Um número de microssegundos é hora do dia se e só se o valor lido é. -/
theorem microsToNanos_inDay (x : Int64) : Time.InDay ⟨microsToNanos x⟩ ↔ 0 ≤ x.toInt ∧ x.toInt < 86400000000 := by
  have e1 : (-9223372036854775 : Int64).toInt = -9223372036854775 := by decide
  have e2 : (9223372036854775 : Int64).toInt = 9223372036854775 := by decide
  unfold Time.InDay
  by_cases h1 : x < -9223372036854775
  · have : (microsToNanos x).toInt = -9223372036854775808 := by unfold microsToNanos; rw [if_pos h1]; decide
    rw [Int64.lt_iff_toInt_lt, e1] at h1
    simp only [this]; omega
  · by_cases h2 : 9223372036854775 < x
    · have : (microsToNanos x).toInt = 9223372036854775807 := by unfold microsToNanos; rw [if_neg h1, if_pos h2]; decide
      rw [Int64.lt_iff_toInt_lt, e2] at h2
      simp only [this]; omega
    · rw [Int64.lt_iff_toInt_lt, e1] at h1
      rw [Int64.lt_iff_toInt_lt, e2] at h2
      have := microsToNanos_exact x (by omega) (by omega)
      simp only [this]; omega

theorem nanosCol_get (m : Bool) {n : Nat} (h : n * 8 < USize.size) (t : DType) (c : Column t n) (i : Fin n) :
    (nanosCol m h t c).get i = (c.get i).map (nanosVal m t) := by
  cases t
  case time =>
    obtain ⟨d, v⟩ := c
    cases m
    · cases hc : Column.get (t := .time) ⟨d, v⟩ i <;> simp [nanosCol, nanosVal, hc]
    · cases v with
      | none => simp [nanosCol, nanosVal, Column.get, DType.load]
      | some v => by_cases hv : v.get i <;> simp [nanosCol, nanosVal, Column.get, DType.load, hv]
  all_goals exact (Option.map_id' ..).symm

/-- `nanosVal` em cada valor de uma linha. -/
def nanosRow (fm : FileMeta) : {σ : Schema} → Row σ → Row σ
  | [], _ => ()
  | (nm, t) :: _, r => (r.1.map (nanosVal (isMicros fm nm) t), nanosRow fm r.2)

theorem nanosVal_false (t : DType) (x : t.Val) : nanosVal false t x = x := by cases t <;> rfl

theorem isMicros_false {fm : FileMeta} (h : fm.leaves.any (·.annot == .timeMicros) = false) (nm : String) : isMicros fm nm = false := by
  unfold isMicros
  cases hf : fm.leaves.find? (·.name == nm) with
  | none => rfl
  | some l =>
    have := Array.mem_of_find?_eq_some hf
    rw [Array.any_eq_false'] at h
    simpa using h l this

theorem nanosRow_id {fm : FileMeta} (h : fm.leaves.any (·.annot == .timeMicros) = false) : ∀ {σ : Schema} (r : Row σ), nanosRow fm r = r
  | [], _ => rfl
  | (nm, t) :: _, (a, r) => by
    show (a.map (nanosVal (isMicros fm nm) t), nanosRow fm r) = (a, r)
    rw [nanosRow_id h r, isMicros_false h]
    cases a with
    | none => rfl
    | some a => rw [Option.map_some, nanosVal_false]

theorem nanosCols_go_row (fm : FileMeta) {n : Nat} (h : n * 8 < USize.size) (i : Fin n) : ∀ {σ : Schema} (cs : Cols σ n),
    (nanosCols.go fm h cs).row i = nanosRow fm (cs.row i)
  | [], .nil => rfl
  | _ :: _, .cons _ _ rest => Prod.ext (nanosCol_get ..) (nanosCols_go_row fm h i rest)

/-- **Converter as colunas é converter cada valor de cada linha.** -/
theorem nanosCols_row (fm : FileMeta) {n : Nat} (h : n * 8 < USize.size) {σ : Schema} (cs : Cols σ n) (i : Fin n) :
    (nanosCols fm h cs).row i = nanosRow fm (cs.row i) := by
  unfold nanosCols
  split
  · exact nanosCols_go_row fm h i cs
  · rename_i hm
    exact (nanosRow_id (by simpa using hm) _).symm

/-- Um arquivo sem horas em microssegundos é lido como está. -/
theorem nanosCols_id {fm : FileMeta} (hm : fm.leaves.any (·.annot == .timeMicros) = false) {n : Nat} (h : n * 8 < USize.size) {σ : Schema}
    (cs : Cols σ n) : nanosCols fm h cs = cs := by
  unfold nanosCols; rw [hm]; rfl

end Tabulean.Parquet
