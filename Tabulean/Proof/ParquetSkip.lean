import Tabulean.IO.ParquetScan
import Tabulean.Proof.FloatKey

/-! # Pular row groups não perde linhas

Teorema principal, `readChunksWhere_filter`: se ler tudo dá certo, a decisão `keep` é segura para o
filtro `p` e as estatísticas do arquivo são corretas, então ler só os blocos escolhidos também dá
certo e, depois de filtrar, as linhas são as mesmas, na mesma ordem.

**As hipóteses, e quem responde por elas:**

* `Safe keep p`: propriedade de duas funções Lean. Prova-se uma vez por tipo de filtro, sem falar
  de arquivo. As peças prontas (`safe_lt`, `safe_eq`, `Safe.and`, …) estão abaixo.
* `StatsSound σ bs dfs`: as estatísticas no rodapé **deste arquivo** descrevem as linhas dele. É uma
  afirmação sobre quem gravou o arquivo. Não se prova para um arquivo externo: é hipótese. Se ela
  for falsa, pular blocos pode perder linhas, aqui e em qualquer leitor de Parquet. Ela entra num
  ponto só, `filter_skip`, para concluir que o bloco pulado não tinha linha que passasse no filtro.
  Quem quiser pagar uma leitura completa pode conferi-la: `statsCheck_sound`. -/

namespace Tabulean
open DType

/-! ## Ordem: transitividade, inclusive em floats -/

namespace FloatOrd
open Float.Model

/-- Chave de ordem de um float que não é NaN (ordem lexicográfica). -/
def key : UnpackedFloat → Int × Int × Int
  | .infinity .negative => (-2, 0, 0)
  | .finite .negative m e _ => (-1, -e, -(m : Int))
  | .zero _ => (0, 0, 0)
  | .notANumber => (0, 0, 0)
  | .finite .positive m e _ => (1, e, m)
  | .infinity .positive => (2, 0, 0)

def keyLt (a b : Int × Int × Int) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

def keyLe (a b : Int × Int × Int) : Prop := ¬ keyLt b a

theorem cmp_lt (a b : UnpackedFloat) :
    a.compare b = some .lt ↔ a.isNaN = false ∧ b.isNaN = false ∧ keyLt (key a) (key b) := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    first
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt]; done)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt]; decide)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt, Ordering.then_eq_lt,
        Ordering.swap_eq_lt, Ordering.then_eq_gt, Int.compare_eq_lt, Int.compare_eq_gt,
        Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega)

theorem cmp_gt (a b : UnpackedFloat) :
    a.compare b = some .gt ↔ a.isNaN = false ∧ b.isNaN = false ∧ keyLt (key b) (key a) := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    first
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt]; done)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt]; decide)
    | (simp [UnpackedFloat.compare, UnpackedFloat.isNaN, key, keyLt, Ordering.then_eq_lt,
        Ordering.swap_eq_gt, Ordering.then_eq_gt, Int.compare_eq_lt, Int.compare_eq_gt,
        Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega)

theorem cmp_none (a b : UnpackedFloat) : a.compare b = none ↔ a.isNaN = true ∨ b.isNaN = true := by
  rcases a with (_ | _) | _ | (_ | _) | ⟨_ | _, m, e, h⟩ <;>
  rcases b with (_ | _) | _ | (_ | _) | ⟨_ | _, m', e', h'⟩ <;>
    simp [UnpackedFloat.compare, UnpackedFloat.isNaN]

theorem lt_iff (a b : UnpackedFloat) :
    a.lt b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ keyLt (key a) (key b) := by
  rw [← cmp_lt]; simp [UnpackedFloat.lt]

theorem le_iff (a b : UnpackedFloat) :
    a.le b = true ↔ a.isNaN = false ∧ b.isNaN = false ∧ ¬ keyLt (key b) (key a) := by
  have hg := cmp_gt a b
  have hn := cmp_none a b
  have e : a.le b = true ↔ ¬ a.compare b = none ∧ ¬ a.compare b = some .gt := by
    unfold UnpackedFloat.le
    rcases a.compare b with _ | _ | _ | _ <;> simp
  rw [e, hg, hn]
  cases a.isNaN <;> cases b.isNaN <;> simp

theorem le_trans {a b c : UnpackedFloat} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  rw [le_iff] at *; unfold keyLt at *; refine ⟨h1.1, h2.2.1, ?_⟩; have := h1.2.2; have := h2.2.2; omega
theorem lt_of_le_of_lt {a b c : UnpackedFloat} (h1 : a.le b = true) (h2 : b.lt c = true) : a.lt c = true := by
  rw [le_iff] at h1; rw [lt_iff] at *; unfold keyLt at *
  refine ⟨h1.1, h2.2.1, ?_⟩; have := h1.2.2; have := h2.2.2; omega
theorem lt_of_lt_of_le {a b c : UnpackedFloat} (h1 : a.lt b = true) (h2 : b.le c = true) : a.lt c = true := by
  rw [le_iff] at h2; rw [lt_iff] at *; unfold keyLt at *
  refine ⟨h1.1, h2.2.1, ?_⟩; have := h1.2.2; have := h2.2.2; omega

/-- Igualdade da API (`NaN == NaN`) entre não NaN implica `≤` nos dois sentidos. -/
theorem le_of_beq {a b : UnpackedFloat} (h : ((a.isNaN && b.isNaN) || a.beq b) = true) (hb : b.isNaN = false) :
    a.le b = true ∧ b.le a = true := by
  have e : a.compare b = some .eq := by simpa [hb, UnpackedFloat.beq] using h
  have hg := cmp_gt a b; have hl := cmp_lt a b; have hn := cmp_none a b
  rw [e] at hg hl hn
  rw [le_iff, le_iff]
  cases ha : a.isNaN <;> simp [ha, hb] at hg hl hn ⊢
  exact ⟨hg, hl⟩

end FloatOrd

namespace DType

theorem statLe_trans : (t : DType) → {a b c : t.Val} → t.statLe a b = true → t.statLe b c = true →
    t.statLe a c = true
  | .bool, a, b, c, h1, h2 => by revert a b c; decide
  | .int32, _, _, _, h1, h2 => by simp only [statLe, decide_eq_true_eq] at *; exact Int32.le_trans h1 h2
  | .int64, _, _, _, h1, h2 => by simp only [statLe, decide_eq_true_eq] at *; exact Int64.le_trans h1 h2
  | .float64, _, _, _, h1, h2 => by
    simp only [statLe, decide_eq_true_eq] at *; exact FloatOrd.le_trans h1 h2
  | .utf8, _, _, _, h1, h2 => by simp only [statLe, decide_eq_true_eq] at *; exact Std.le_trans (α := String) h1 h2
  | .float32, _, _, _, h1, h2 => by
    simp only [statLe, decide_eq_true_eq] at *; exact FloatOrd.le_trans h1 h2
  | .timestamp, _, _, _, h1, h2 => by simp only [statLe, decide_eq_true_eq] at *; exact Int64.le_trans h1 h2

theorem statLt_of_le_of_lt : (t : DType) → {a b c : t.Val} → t.statLe a b = true → t.statLt b c = true →
    t.statLt a c = true
  | .bool, a, b, c, h1, h2 => by revert a b c; decide
  | .int32, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int32.lt_of_le_of_lt h1 h2
  | .int64, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int64.lt_of_le_of_lt h1 h2
  | .float64, _, _, _, h1, h2 => by
    simp only [statLe, statLt, decide_eq_true_eq] at *; exact FloatOrd.lt_of_le_of_lt h1 h2
  | .utf8, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Std.lt_of_le_of_lt (α := String) h1 h2
  | .float32, _, _, _, h1, h2 => by
    simp only [statLe, statLt, decide_eq_true_eq] at *; exact FloatOrd.lt_of_le_of_lt h1 h2
  | .timestamp, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int64.lt_of_le_of_lt h1 h2

theorem statLt_of_lt_of_le : (t : DType) → {a b c : t.Val} → t.statLt a b = true → t.statLe b c = true →
    t.statLt a c = true
  | .bool, a, b, c, h1, h2 => by revert a b c; decide
  | .int32, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int32.lt_of_lt_of_le h1 h2
  | .int64, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int64.lt_of_lt_of_le h1 h2
  | .float64, _, _, _, h1, h2 => by
    simp only [statLe, statLt, decide_eq_true_eq] at *; exact FloatOrd.lt_of_lt_of_le h1 h2
  | .utf8, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Std.lt_of_lt_of_le (α := String) h1 h2
  | .float32, _, _, _, h1, h2 => by
    simp only [statLe, statLt, decide_eq_true_eq] at *; exact FloatOrd.lt_of_lt_of_le h1 h2
  | .timestamp, _, _, _, h1, h2 => by simp only [statLe, statLt, decide_eq_true_eq] at *; exact Int64.lt_of_lt_of_le h1 h2

/-- Igualdade da API implica `≤` nos dois sentidos, fora NaN. -/
theorem statLe_of_beq : (t : DType) → {a b : t.Val} → (a == b) = true → t.isNaNV b = false →
    t.statLe a b = true ∧ t.statLe b a = true
  | .bool, a, b, h, _ => by revert a b; decide
  | .int32, _, _, h, _ => by obtain rfl := eq_of_beq (α := Int32) h; simp [statLe]
  | .int64, _, _, h, _ => by obtain rfl := eq_of_beq (α := Int64) h; simp [statLe]
  | .float64, _, _, h, hb => by simp only [statLe, decide_eq_true_eq]; exact FloatOrd.le_of_beq h hb
  | .utf8, _, _, h, _ => by obtain rfl := eq_of_beq (α := String) h; simp [statLe]
  | .float32, _, _, h, hb => by simp only [statLe, decide_eq_true_eq]; exact FloatOrd.le_of_beq h hb
  | .timestamp, _, _, h, _ => by obtain rfl := eq_of_beq (α := Timestamp) h; simp [statLe]; exact Int64.le_refl _

/-- Comparar com NaN é sempre falso. -/
theorem isNaNV_of_le : (t : DType) → {a b : t.Val} → t.statLe a b = true → t.isNaNV a = false ∧ t.isNaNV b = false
  | .float64, _, _, h => by
    simp only [statLe, decide_eq_true_eq] at h; have := (FloatOrd.le_iff _ _).mp h; exact ⟨this.1, this.2.1⟩
  | .float32, _, _, h => by
    simp only [statLe, decide_eq_true_eq] at h; have := (FloatOrd.le_iff _ _).mp h; exact ⟨this.1, this.2.1⟩
  | .bool, _, _, _ | .int32, _, _, _ | .int64, _, _, _ | .utf8, _, _, _ | .timestamp, _, _, _ => ⟨rfl, rfl⟩

theorem isNaNV_of_lt : (t : DType) → {a b : t.Val} → t.statLt a b = true → t.isNaNV a = false ∧ t.isNaNV b = false
  | .float64, _, _, h => by
    simp only [statLt, decide_eq_true_eq] at h; have := (FloatOrd.lt_iff _ _).mp h; exact ⟨this.1, this.2.1⟩
  | .float32, _, _, h => by
    simp only [statLt, decide_eq_true_eq] at h; have := (FloatOrd.lt_iff _ _).mp h; exact ⟨this.1, this.2.1⟩
  | .bool, _, _, _ | .int32, _, _, _ | .int64, _, _, _ | .utf8, _, _, _ | .timestamp, _, _, _ => ⟨rfl, rfl⟩

end DType

namespace Parquet

/-! ## Estatística correta -/

/-- `s` descreve a coluna `vs`: a contagem de nulos, se conhecida, é exata, e os valores que não são
NaN ficam dentro dos limites conhecidos. -/
structure ColStats.Sound {t : DType} (s : ColStats t) (vs : List (Option t.Val)) : Prop where
  nulls : ∀ k, s.nulls = some k → vs.countP (·.isNone) = k
  lo : ∀ l, s.lo = some l → ∀ v, some v ∈ vs → t.isNaNV v = false → t.statLe l v = true
  hi : ∀ h, s.hi = some h → ∀ v, some v ∈ vs → t.isNaNV v = false → t.statLe v h = true

/-- As estatísticas de todas as colunas descrevem as linhas `rows`. -/
def StatsRow.Sound : {σ : Schema} → StatsRow σ → List (Row σ) → Prop
  | [], _, _ => True
  | _ :: _, s, rows => ColStats.Sound s.1 (rows.map (·.1)) ∧ StatsRow.Sound s.2 (rows.map (·.2))

theorem StatsRow.Sound.getIdx {σ : Schema} {t : DType} (ix : Idx σ t) {s : StatsRow σ} {rows : List (Row σ)}
    (h : s.Sound rows) : (s.getIdx ix).Sound (rows.map (·.getIdx ix)) := by
  induction ix with
  | here => exact h.1
  | there i ih => simpa [List.map_map, Function.comp_def, Row.getIdx, StatsRow.getIdx] using ih h.2

/-! ## Decisão segura -/

/-- `keep` só manda pular blocos em que **nenhuma** linha satisfaz `p`, seja qual for o bloco
compatível com as estatísticas. É uma propriedade de `keep` e `p`, sem arquivo nenhum. -/
def Safe {σ : Schema} (keep : GroupStats σ → Bool) (p : Row σ → Bool) : Prop :=
  ∀ (g : GroupStats σ) (rows : List (Row σ)), g.rows = rows.length → g.cols.Sound rows → keep g = false →
    ∀ r ∈ rows, p r = false

section
variable {σ : Schema} {t : DType}

/-- Ler tudo é sempre seguro. -/
theorem Safe.all (p : Row σ → Bool) : Safe (fun _ => true) p := fun _ _ _ _ h => by cases h

/-- Enfraquecer a decisão ou fortalecer o filtro mantém a segurança. -/
theorem Safe.mono {k k' : GroupStats σ → Bool} {p p' : Row σ → Bool} (h : Safe k p)
    (hk : ∀ g, k g = true → k' g = true) (hp : ∀ r, p' r = true → p r = true) : Safe k' p' := by
  intro g rows hn hs hf r hr
  have hk0 : k g = false := by
    cases e : k g with
    | false => rfl
    | true => rw [hk g e] at hf; cases hf
  have := h g rows hn hs hk0 r hr
  cases e : p' r with
  | false => rfl
  | true => rw [hp r e] at this; cases this

theorem Safe.and {k1 k2 : GroupStats σ → Bool} {p1 p2 : Row σ → Bool} (h1 : Safe k1 p1) (h2 : Safe k2 p2) :
    Safe (fun g => k1 g && k2 g) (fun r => p1 r && p2 r) := by
  intro g rows hn hs hf r hr
  rcases Bool.and_eq_false_iff.mp hf with h | h
  · simp [h1 g rows hn hs h r hr]
  · simp [h2 g rows hn hs h r hr]

theorem Safe.or {k1 k2 : GroupStats σ → Bool} {p1 p2 : Row σ → Bool} (h1 : Safe k1 p1) (h2 : Safe k2 p2) :
    Safe (fun g => k1 g || k2 g) (fun r => p1 r || p2 r) := by
  intro g rows hn hs hf r hr
  obtain ⟨a, b⟩ := Bool.or_eq_false_iff.mp hf
  simp [h1 g rows hn hs a r hr, h2 g rows hn hs b r hr]

/-- Duas decisões seguras para o mesmo filtro: basta uma mandar pular. -/
theorem Safe.both {k1 k2 : GroupStats σ → Bool} {p : Row σ → Bool} (h1 : Safe k1 p) (h2 : Safe k2 p) :
    Safe (fun g => k1 g && k2 g) p := by
  simpa using h1.and h2

/-- Esquema comum das comparações `coluna ∘ constante` (nulo não passa). -/
theorem safe_of_col (ix : Idx σ t) (may : ColStats t → Bool) (q : t.Val → Bool)
    (h : ∀ (s : ColStats t) (vs : List (Option t.Val)), s.Sound vs → ∀ v, some v ∈ vs → q v = true → may s = true) :
    Safe (fun g => may (g.cols.getIdx ix)) (fun r => (r.getIdx ix).any q) := by
  intro g rows _ hs hf r hr
  cases e : r.getIdx ix with
  | none => simp [e]
  | some v =>
    cases hq : q v with
    | false => simp [e, hq]
    | true =>
      have := h _ _ (hs.getIdx ix) v (by rw [← e]; exact List.mem_map_of_mem hr) hq
      exact absurd (this.symm.trans hf) (by decide)

theorem safe_lt (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => (g.cols.getIdx ix).mayLt x) (fun r => (r.getIdx ix).any fun v => t.statLt v x) :=
  safe_of_col ix (·.mayLt x) _ fun s vs hs v hv hq => by
    unfold ColStats.mayLt
    cases e : s.lo with
    | none => rfl
    | some l => exact t.statLt_of_le_of_lt (hs.lo l e v hv (t.isNaNV_of_lt hq).1) hq

theorem safe_le (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => (g.cols.getIdx ix).mayLe x) (fun r => (r.getIdx ix).any fun v => t.statLe v x) :=
  safe_of_col ix (·.mayLe x) _ fun s vs hs v hv hq => by
    unfold ColStats.mayLe
    cases e : s.lo with
    | none => rfl
    | some l => exact t.statLe_trans (hs.lo l e v hv (t.isNaNV_of_le hq).1) hq

theorem safe_gt (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => (g.cols.getIdx ix).mayGt x) (fun r => (r.getIdx ix).any fun v => t.statLt x v) :=
  safe_of_col ix (·.mayGt x) _ fun s vs hs v hv hq => by
    unfold ColStats.mayGt
    cases e : s.hi with
    | none => rfl
    | some h => exact t.statLt_of_lt_of_le hq (hs.hi h e v hv (t.isNaNV_of_lt hq).2)

theorem safe_ge (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => (g.cols.getIdx ix).mayGe x) (fun r => (r.getIdx ix).any fun v => t.statLe x v) :=
  safe_of_col ix (·.mayGe x) _ fun s vs hs v hv hq => by
    unfold ColStats.mayGe
    cases e : s.hi with
    | none => rfl
    | some h => exact t.statLe_trans hq (hs.hi h e v hv (t.isNaNV_of_le hq).2)

theorem safe_eq (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => (g.cols.getIdx ix).mayEq x) (fun r => (r.getIdx ix).any fun v => v == x) :=
  safe_of_col ix (·.mayEq x) _ fun s vs hs v hv hq => by
    unfold ColStats.mayEq ColStats.mayLe ColStats.mayGe
    cases hx : t.isNaNV x with
    | true => rfl
    | false =>
      obtain ⟨a, b⟩ := t.statLe_of_beq hq hx
      have hv0 := (t.isNaNV_of_le a).1
      have h1 : (s.lo.all fun l => t.statLe l x) = true := by
        cases e : s.lo with
        | none => rfl
        | some l => exact t.statLe_trans (hs.lo l e v hv hv0) a
      have h2 : (s.hi.all fun h => t.statLe x h) = true := by
        cases e : s.hi with
        | none => rfl
        | some h => exact t.statLe_trans b (hs.hi h e v hv hv0)
      simp [h1, h2]

theorem safe_isNull (ix : Idx σ t) :
    Safe (fun g => (g.cols.getIdx ix).mayNull) (fun r => (r.getIdx ix).isNone) := by
  intro g rows _ hs hf r hr
  have hk : (g.cols.getIdx ix).nulls = some 0 := by simpa [ColStats.mayNull] using hf
  have h0 := (hs.getIdx ix).nulls 0 hk
  have := List.countP_eq_zero.mp h0 _ (List.mem_map_of_mem hr)
  simpa [Option.isSome_iff_ne_none] using this

/-- Qualquer filtro que rejeite nulo em `ix` pode pular blocos em que a coluna é toda nula. -/
theorem safe_notNull (ix : Idx σ t) (p : Row σ → Bool) (hp : ∀ r, r.getIdx ix = none → p r = false) :
    Safe (fun g => (g.cols.getIdx ix).mayValue g.rows) p := by
  intro g rows hn hs hf r hr
  have hk : (g.cols.getIdx ix).nulls = some g.rows := by simpa [ColStats.mayValue] using hf
  have h0 := (hs.getIdx ix).nulls _ hk
  apply hp
  have : (rows.map (·.getIdx ix)).countP (·.isNone) = (rows.map (·.getIdx ix)).length := by
    rw [h0, hn, List.length_map]
  have := List.countP_eq_length.mp this _ (List.mem_map_of_mem hr)
  simpa using this

end

/-! ## O teorema, sobre blocos quaisquer

É aqui, e só aqui, que a correção das estatísticas (`hs`) é usada. -/

/-- Filtrar depois de pular blocos dá as mesmas linhas, na mesma ordem, que filtrar tudo. -/
theorem filter_skip {σ : Schema} {keep : GroupStats σ → Bool} {p : Row σ → Bool} (hsafe : Safe keep p)
    (blocks : List (GroupStats σ × List (Row σ))) (hn : ∀ b ∈ blocks, b.1.rows = b.2.length)
    (hs : ∀ b ∈ blocks, b.1.cols.Sound b.2) :
    ((blocks.filter (keep ·.1)).flatMap (·.2)).filter p = (blocks.flatMap (·.2)).filter p := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have ih := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    cases hk : keep b.1 with
    | true => simp only [List.filter_cons, hk, ite_true, List.flatMap_cons, List.filter_append, ih]
    | false =>
      have h0 : b.2.filter p = [] := List.filter_eq_nil_iff.mpr fun r hr => by
        simp [hsafe b.1 b.2 (hn b List.mem_cons_self) (hs b List.mem_cons_self) hk r hr]
      simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false, List.flatMap_cons, List.filter_append, ih, h0,
        List.nil_append]

/-! ## O teorema, sobre o leitor -/

/-- Linhas de uma leitura em pedaços, em ordem. -/
def chunkRows {σ : Schema} (dfs : Array (DataFrame σ)) : List (Row σ) := dfs.toList.flatMap (·.toRows)

/-- **Hipótese sobre o arquivo**: as estatísticas do rodapé de cada row group descrevem as linhas
que o leitor obtém dele (`dfs`, da leitura completa). Verdadeira se quem gravou o arquivo calculou
as estatísticas direito; conferível com `statsCheck`. -/
def StatsSound (σ : Schema) (bs : ByteArray) (dfs : Array (DataFrame σ)) : Prop :=
  ∀ fm, readFooter bs = .ok fm → ∀ x ∈ fm.rowGroups.toList.zip dfs.toList,
    (statsRow fm x.1 σ).Sound x.2.toRows

/-- Um bloco lido tem tantas linhas quanto o rodapé diz. Isto é provado, não suposto. -/
theorem group_nrows {σ : Schema} {bs : ByteArray} {fm : FileMeta} {par : Bool} {rg : Nat × Array ColMeta}
    {q : Nat × List (Task (Except String ColBufs))} {d : DataFrame σ}
    (h1 : startGroup σ bs fm par rg = .ok q) (h2 : finishGroup σ q = .ok d) : d.nrows = rg.1 := by
  have e1 : q.1 = rg.1 := by
    unfold startGroup at h1
    simp only [bind, Except.bind] at h1
    split at h1
    · cases h1
    · cases h1; rfl
  have e2 : d.nrows = q.1 := by
    unfold finishGroup at h2
    split at h2
    · simp only [bind, Except.bind] at h2
      split at h2
      · cases h2
      · cases h2; rfl
    · cases h2
  rw [e2, e1]

/-- Duas passadas (`f` dispara, `g` espera) sobre a lista filtrada dão os resultados filtrados. -/
theorem mapM_filter {ε α β γ : Type} (f : α → Except ε β) (g : β → Except ε γ) (k : α → Bool) (P : α → γ → Prop)
    (hP : ∀ a b c, f a = .ok b → g b = .ok c → P a c) :
    ∀ (l : List α) (ps : List β) (ds : List γ), l.mapM f = .ok ps → ps.mapM g = .ok ds →
      (∃ ps', (l.filter k).mapM f = .ok ps' ∧ ps'.mapM g = .ok (((l.zip ds).filter (k ·.1)).map (·.2))) ∧
      ds = (l.zip ds).map (·.2) ∧ ∀ x ∈ l.zip ds, P x.1 x.2 := by
  intro l
  induction l with
  | nil =>
    intro ps ds h1 h2
    cases h1; cases h2
    exact ⟨⟨[], rfl, rfl⟩, rfl, by simp⟩
  | cons a l ih =>
    intro ps ds h1 h2
    rw [List.mapM_cons] at h1
    cases ha : f a with
    | error e => rw [ha] at h1; cases h1
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [ha, hl] at h1; cases h1
      | ok ps0 =>
        rw [ha, hl] at h1; cases h1
        rw [List.mapM_cons] at h2
        cases hb : g b with
        | error e => rw [hb] at h2; cases h2
        | ok c =>
          cases hl2 : ps0.mapM g with
          | error e => rw [hb, hl2] at h2; cases h2
          | ok ds0 =>
            rw [hb, hl2] at h2; cases h2
            obtain ⟨⟨ps', e1, e2⟩, e3, e4⟩ := ih ps0 ds0 hl hl2
            refine ⟨?_, ?_, ?_⟩
            · cases hk : k a with
              | true =>
                refine ⟨b :: ps', ?_, ?_⟩
                · rw [List.filter_cons_of_pos hk, List.mapM_cons, ha, e1]; rfl
                · rw [List.mapM_cons, hb, e2, List.zip_cons_cons, List.filter_cons_of_pos (by exact hk)]; rfl
              | false =>
                refine ⟨ps', ?_, ?_⟩
                · rw [List.filter_cons_of_neg (by simp [hk]), e1]
                · rw [e2, List.zip_cons_cons, List.filter_cons_of_neg (by simp [hk])]
            · rw [List.zip_cons_cons, List.map_cons, ← e3]
            · intro x hx
              rw [List.zip_cons_cons, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hP a b c ha hb
              · exact e4 x hx

/-- **Pular row groups não perde linhas.** Se a leitura completa dá certo, `keep` é segura para `p`
e as estatísticas do arquivo são corretas, a leitura seletiva dá certo e, filtradas por `p`, as
duas têm exatamente as mesmas linhas, na mesma ordem. -/
theorem readChunksWhere_filter (σ : Schema) (bs : ByteArray) (par : Bool) (keep : GroupStats σ → Bool)
    (p : Row σ → Bool) (dfs : Array (DataFrame σ)) (hread : readChunksBytes σ bs par = .ok dfs)
    (hsafe : Safe keep p) (hstats : StatsSound σ bs dfs) :
    ∃ dfs', readChunksWhereBytes σ bs keep par = .ok dfs' ∧
      (chunkRows dfs').filter p = (chunkRows dfs).filter p := by
  unfold readChunksBytes at hread
  unfold readChunksWhereBytes
  cases hf : readFooter bs with
  | error e => rw [hf] at hread; cases hread
  | ok fm =>
    rw [hf] at hread
    simp only [bind, Except.bind, readGroups] at hread ⊢
    cases hc : (σ.forM fun (nm, t) => discard (checkColumn fm nm t) : Except String PUnit) with
    | error e => rw [hc] at hread; cases hread
    | ok u =>
      rw [hc] at hread
      simp only at hread ⊢
      cases h1 : fm.rowGroups.toList.mapM (startGroup σ bs fm par) with
      | error e => rw [h1] at hread; cases hread
      | ok ps =>
        rw [h1] at hread
        simp only at hread
        cases h2 : ps.mapM (finishGroup σ) with
        | error e => rw [h2] at hread; cases hread
        | ok ds =>
          rw [h2] at hread
          cases hread
          obtain ⟨⟨ps', e1, e2⟩, e3, e4⟩ := mapM_filter (startGroup σ bs fm par) (finishGroup σ)
            (fun rg => keep (groupStats σ fm rg)) (fun rg d => d.nrows = rg.1) (fun _ _ _ => group_nrows) _ _ _ h1 h2
          refine ⟨_, by rw [e1]; simp only; rw [e2]; rfl, ?_⟩
          have hs := hstats fm hf
          simp only at hs
          have key := filter_skip hsafe
            ((fm.rowGroups.toList.zip ds).map fun x => (groupStats σ fm x.1, x.2.toRows))
            (by
              intro b hb
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
              simp [groupStats, DataFrame.toRows, e4 x hx])
            (by
              intro b hb
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
              exact hs x hx)
          unfold chunkRows
          simp only
          conv => rhs; rw [e3]
          simpa [List.filter_map, List.flatMap_map, Function.comp_def] using key

/-! ## Conferindo a hipótese -/

theorem ColStats.sound_of_check {t : DType} (s : ColStats t) (vs : List (Option t.Val)) (h : s.check vs = true) :
    s.Sound vs := by
  unfold ColStats.check at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; simpa [hk] using h1
  · intro l hl v hv hn
    have := h2 _ hv
    simp [hn, hl] at this; exact this.1
  · intro l hl v hv hn
    have := h2 _ hv
    simp [hn, hl] at this; exact this.2

theorem StatsRow.sound_of_check : {σ : Schema} → (s : StatsRow σ) → (rows : List (Row σ)) → s.check rows = true →
    s.Sound rows
  | [], _, _, _ => trivial
  | _ :: _, s, rows, h => by
    unfold StatsRow.check at h
    rw [Bool.and_eq_true] at h
    exact ⟨s.1.sound_of_check _ h.1, StatsRow.sound_of_check s.2 _ h.2⟩

/-- Conferir as estatísticas contra uma leitura completa prova a hipótese de `readChunksWhere_filter`. -/
theorem statsCheck_sound (σ : Schema) (bs : ByteArray) (dfs : Array (DataFrame σ)) (h : statsCheck σ bs dfs = true) :
    StatsSound σ bs dfs := by
  intro fm hfm x hx
  unfold statsCheck at h
  rw [hfm] at h
  exact StatsRow.sound_of_check _ _ (List.all_eq_true.mp h x hx)

end Parquet
end Tabulean
