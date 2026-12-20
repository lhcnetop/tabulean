import Tabulean.Proof.ParquetShiftPage
import Tabulean.Proof.ParquetColumn

/-! # Um row group dentro da coluna inteira

As páginas de um row group, decodificadas no buffer da coluna inteira ou num buffer só delas, deixam as mesmas linhas. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-! ## Um buffer -/

/-- `r` linhas escritas em `S` a partir da linha `B`, e em `s` a partir de `b`: são as mesmas, o que havia antes (`S0`, `s0`)
continua lá, e dali em diante não há nada. -/
structure Side (t : DType) (n m B b r : Nat) (S0 S s0 s : ByteArray) : Prop where
  zS : VSize t S n
  zs : VSize t s m
  oldS : ∀ i < B, RowEq t S i S0 i
  olds : ∀ i < b, RowEq t s i s0 i
  new : ∀ i < r, RowEq t S (B + i) s (b + i)
  blankS : Blank t S (B + r)
  blanks : Blank t s (b + r)

theorem Side.start {t : DType} {n m B b : Nat} {S s : ByteArray} (hS : VSize t S n) (hs : VSize t s m) (bS : Blank t S B) (bs : Blank t s b) :
    Side t n m B b 0 S S s s :=
  ⟨hS, hs, fun _ _ => RowEq.refl .., fun _ _ => RowEq.refl .., fun _ h => absurd h (by omega), bS, bs⟩

theorem Side.step {t : DType} {n m B b r nv : Nat} {S0 S S' s0 s s' : ByteArray} (h : Side t n m B b r S0 S s0 s)
    (g : PageEq t n m (B + r) (b + r) nv S S' s s') : Side t n m B b (r + nv) S0 S' s0 s' := by
  refine ⟨g.zS, g.zs, fun i hi => (g.oldS i (by omega)).trans (h.oldS i hi), fun i hi => (g.olds i (by omega)).trans (h.olds i hi),
    fun i hi => ?_, by rw [← Nat.add_assoc]; exact g.blankS, by rw [← Nat.add_assoc]; exact g.blanks⟩
  by_cases c : i < r
  · exact ((g.oldS _ (by omega)).trans (h.new i c)).trans (g.olds _ (by omega)).symm
  · have := g.new (i - r) (by omega)
    rwa [show B + r + (i - r) = B + i by omega, show b + r + (i - r) = b + i by omega] at this

/-! ## O estado da coluna -/

/-- O mesmo para o estado inteiro; `k` é o número de nulos nas `r` linhas. -/
structure Pair (t : DType) (opt : Bool) (n m B b r k : Nat) (S0 S s0 s : ColState) : Prop where
  vals : Side t n m B b r S0.vals S.vals s0.vals s.vals
  valid : opt = true → Side .bool n m B b r S0.valid S.valid s0.valid s.valid
  nS : S.nulls = S0.nulls + k
  ns : s.nulls = s0.nulls + k
  full : opt = true → k = 0 → ∀ i < r, bitAt s.valid (b + i) = true
  req : opt = false → k = 0

/-- Um estado em que nada foi escrito da linha `B` em diante. -/
structure Ready (t : DType) (opt : Bool) (n B : Nat) (S : ColState) : Prop where
  z : VSize t S.vals n
  blank : Blank t S.vals B
  vz : opt = true → VSize .bool S.valid n
  vblank : opt = true → Blank .bool S.valid B

theorem Ready.pair {t : DType} {opt : Bool} {n m B b : Nat} {S s : ColState} (h : Ready t opt n B S) (g : Ready t opt m b s) :
    Pair t opt n m B b 0 0 S S s s :=
  ⟨.start h.z g.z h.blank g.blank, fun o => .start (h.vz o) (g.vz o) (h.vblank o) (g.vblank o), rfl, rfl,
    fun _ _ _ h => absurd h (by omega), fun _ => rfl⟩

theorem Pair.readyS {t : DType} {opt : Bool} {n m B b r k : Nat} {S0 S s0 s : ColState} (h : Pair t opt n m B b r k S0 S s0 s) :
    Ready t opt n (B + r) S := ⟨h.vals.zS, h.vals.blankS, fun o => (h.valid o).zS, fun o => (h.valid o).blankS⟩

theorem PageEq.of_range {n m R r nv : Nat} {S s : ByteArray} (hn : n * 8 < USize.size) (hm : m * 8 < USize.size)
    (hS : VSize .bool S n) (hs : VSize .bool s m) (bS : Blank .bool S R) (bs : Blank .bool s r) (h1 : R + nv ≤ n) (h2 : r + nv ≤ m) :
    PageEq .bool n m R r nv S (setRange S R (R + nv)) s (setRange s r (r + nv)) ∧ ∀ i < nv, bitAt (setRange s r (r + nv)) (r + i) = true := by
  simp only [VSize, Blank, ↓reduceIte] at hS hs bS bs
  obtain ⟨a1, a2⟩ := setRange_bits S R (R + nv) (by omega) (by omega)
  obtain ⟨b1, b2⟩ := setRange_bits s r (r + nv) (by omega) (by omega)
  refine ⟨?_, fun i hi => by rw [b2]; simp; omega⟩
  constructor <;> simp only [VSize, Blank, RowEq, ↓reduceIte]
  · omega
  · omega
  · intro i hi; rw [a2]; simp [show ¬ R ≤ i by omega]
  · intro i hi; rw [b2]; simp [show ¬ r ≤ i by omega]
  · intro i hi; rw [a2, b2, bS _ (by omega), bs _ (by omega)]; simp [hi]
  · intro i hi; rw [a2, bS _ (by omega)]; simp; omega
  · intro i hi; rw [b2, bs _ (by omega)]; simp; omega

theorem decodeInto_pair {t : DType} (ht : t ≠ .utf8) {opt : Bool} {d : Option Dict} {pg pg' : Page} {pb : PageBuf} {n m B b r k : Nat}
    {S0 S S' s0 s : ColState} (hn : n * 8 < USize.size) (hm : m * 8 < USize.size) (hnw : n * width t < USize.size) (hmw : m * width t < USize.size) (h1 : B + r + pg.nv ≤ n) (h2 : b + r + pg.nv ≤ m)
    (hpg : pg'.nv = pg.nv ∧ pg'.enc = pg.enc) (h : Pair t opt n m B b r k S0 S s0 s)
    (hd : decodeInto t opt d pg pb (B + r) S = .ok S') :
    ∃ s' k', decodeInto t opt d pg' pb (b + r) s = .ok s' ∧ Pair t opt n m B b (r + pg.nv) k' S0 S' s0 s' := by
  have hL := usize_le
  rw [decodeInto_eq] at hd ⊢
  rw [hpg.1, hpg.2]
  cases hl : pageLevels opt pb pg.nv with
  | error e => rw [hl] at hd; cases hd
  | ok l =>
  obtain ⟨pv, pres⟩ := l
  obtain ⟨p1, p2⟩ := pageLevels_le hl
  rw [hl] at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd ⊢
  cases hv : decodeVals t d pg.enc pg.nv pv pres pb.vb pb.vs pb.ve (B + r) S.vals with
  | error e => rw [hv] at hd; cases hd
  | ok V =>
  rw [hv] at hd
  cases hd
  obtain ⟨v, v1, v2⟩ := decodeVals_pair ht hn hm hnw hmw p1 h1 h2 h.vals.zS h.vals.zs h.vals.blankS h.vals.blanks hv
  rw [v1]
  -- os bits de validade
  have hval : opt = true → PageEq .bool n m (B + r) (b + r) pg.nv S.valid (stepValid opt pv pres pg.nv (B + r) S.valid)
      s.valid (stepValid opt pv pres pg.nv (b + r) s.valid) ∧
      (pres = pg.nv → ∀ i < pg.nv, bitAt (stepValid opt pv pres pg.nv (b + r) s.valid) (b + r + i) = true) := by
    intro o
    have hs := h.valid o
    subst o
    unfold stepValid
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases c : pres = pg.nv
    · subst c
      simp only [beq_self_eq_true, ↓reduceIte]
      have := PageEq.of_range (by omega) (by omega) hs.zS hs.zs hs.blankS hs.blanks h1 h2
      exact ⟨this.1, fun _ => this.2⟩
    · rw [ite_eq_right (by simpa using c), ite_eq_right (by simpa using c)]
      exact ⟨PageEq.of_bits (by omega) (by omega) hs.zS hs.zs hs.blankS hs.blanks h1 h2 (by omega) (by omega), fun e => absurd e c⟩
  refine ⟨_, k + (pg.nv - pres), rfl, h.vals.step v2, fun o => (h.valid o).step (hval o).1, ?_, ?_, fun o hk i hi => ?_, fun o => ?_⟩
  · dsimp only; rw [h.nS]; omega
  · dsimp only; rw [h.ns]; omega
  · dsimp only
    by_cases c : i < r
    · have := (hval o).1.olds (b + i) (by omega)
      simp only [RowEq, ↓reduceIte] at this
      rw [this]; exact h.full o (by omega) i c
    · have := (hval o).2 (by omega) (i - r) (by omega)
      rwa [show b + r + (i - r) = b + i by omega] at this
  · subst o; unfold pageLevels at hl; cases hl; have := h.req rfl; omega

/-! ## As páginas de um chunk -/

/-- Páginas seguidas, da linha `r` à linha `e`. -/
inductive RowsFrom : Nat → List Page → Nat → Prop where
  | nil (r : Nat) : RowsFrom r [] r
  | cons {r e : Nat} {p : Page} {ps : List Page} (h : p.row = r) (hs : RowsFrom (r + p.nv) ps e) : RowsFrom r (p :: ps) e

theorem RowsFrom.le {r e : Nat} {ps : List Page} (h : RowsFrom r ps e) : r ≤ e := by
  induction h with
  | nil => omega
  | cons _ _ ih => omega

theorem RowsFrom.snoc {r e : Nat} {ps : List Page} (h : RowsFrom r ps e) (p : Page) (hp : p.row = e) : RowsFrom r (ps ++ [p]) (e + p.nv) := by
  induction h with
  | nil => exact .cons hp (.nil _)
  | cons h _ ih => exact .cons h (ih hp)

/-- A página, com as linhas contadas a partir de `B`. -/
def Page.shift (B : Nat) (p : Page) : Page := { p with row := B + p.row }

/-- Decodifica as páginas `ps`, com o dicionário `d`; `buf` descomprime uma página. -/
def runPages (t : DType) (opt : Bool) (d : Except String (Option Dict)) (buf : Page → Except String PageBuf) (B : Nat) :
    List Page → ColState → Except String ColState
  | [], st => .ok st
  | p :: ps, st => do
    let d' ← d
    let pb ← buf p
    runPages t opt d buf B ps (← decodeInto t opt d' p pb (B + p.row) st)

theorem runPages_pair {t : DType} (ht : t ≠ .utf8) {opt : Bool} {d : Except String (Option Dict)} {buf : Page → Except String PageBuf}
    {n m B b e : Nat} (hn : n * 8 < USize.size) (hm : m * 8 < USize.size) (hnw : n * width t < USize.size) (hmw : m * width t < USize.size) (h1 : B + e ≤ n) (h2 : b + e ≤ m) {ps : List Page} {r : Nat}
    (hr : RowsFrom r ps e) : ∀ {k : Nat} {S0 S S' s0 s : ColState}, Pair t opt n m B b r k S0 S s0 s → runPages t opt d buf B ps S = .ok S' →
      ∃ s' k', runPages t opt d buf b ps s = .ok s' ∧ Pair t opt n m B b e k' S0 S' s0 s' := by
  induction hr with
  | nil r => intro k S0 S S' s0 s h hS; cases hS; exact ⟨s, k, rfl, h⟩
  | @cons r e p ps hp hs ih =>
    intro k S0 S S' s0 s h hS
    have hle := hs.le
    unfold runPages at hS ⊢
    cases hd : d with
    | error x => rw [hd] at hS; cases hS
    | ok d' =>
    cases hb : buf p with
    | error x => rw [hd, hb] at hS; cases hS
    | ok pb =>
    rw [hd, hb] at hS
    simp only [bind, Except.bind] at hS ⊢
    rw [hp] at hS ⊢
    cases hi : decodeInto t opt d' p pb (B + r) S with
    | error x => rw [hi] at hS; cases hS
    | ok S1 =>
    rw [hi] at hS
    obtain ⟨s1, k1, j1, j2⟩ := decodeInto_pair ht (pg := p) (pg' := p) hn hm hnw hmw (by omega) (by omega) ⟨rfl, rfl⟩ h hi
    rw [j1]
    rw [← hd] at hS ⊢
    exact ih (by omega) (by omega) j2 hS

end Tabulean.Parquet
