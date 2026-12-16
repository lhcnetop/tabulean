import Tabulean.Guarantees.Cases

/-! # The engine of missing cases

`CaseEngine` says what an engine must prove; `caseEngine` is ours. -/

namespace Tabulean.Guarantees

variable {σ : Schema}

inductive Coverage (σ : Schema) where
  | complete
  | missing (example_ : Row σ)
  | possiblyMissing (region : String)

structure CaseEngine where
  check : {σ : Schema} → (assumptions cases : List (Pred σ)) → Coverage σ
  /-- `complete`: no row that meets the assumptions is left out. -/
  complete_sound : ∀ {σ : Schema} (as cs : List (Pred σ)), check as cs = .complete → ∀ r, Meets as r → Covered cs r
  /-- `missing`: the example is a real one. -/
  missing_sound : ∀ {σ : Schema} (as cs : List (Pred σ)) (r : Row σ), check as cs = .missing r → Meets as r ∧ ¬ Covered cs r
  /-- The conditions for which the answer is always exact. -/
  Exact : {σ : Schema} → Pred σ → Prop
  exact_decides : ∀ {σ : Schema} (as cs : List (Pred σ)), (∀ e ∈ as ++ cs, Exact e) → ∀ s, check as cs ≠ .possiblyMissing s
  /-- `true`: after the cases `before`, the case `c` never happens. -/
  unreachable : {σ : Schema} → (assumptions before : List (Pred σ)) → Pred σ → Bool
  unreachable_sound : ∀ {σ : Schema} (as before : List (Pred σ)) (c : Pred σ), unreachable as before c = true →
    ∀ r, Meets as r → ¬ Covered before r → c.holds r = false
  /-- `true`: no row at all meets the assumptions. -/
  contradictory : {σ : Schema} → List (Pred σ) → Bool
  contradictory_sound : ∀ {σ : Schema} (as : List (Pred σ)), contradictory as = true → ∀ r, ¬ Meets as r

def Found.isClosed {S R : Type} : Found S R → Bool
  | .closed => true
  | _ => false

theorem Found.eq_closed {S R : Type} {f : Found S R} (h : f.isClosed = true) : f = .closed := by cases f <;> first | rfl | cases h

/-- No row meets `as` and stays out of all of `cs`. -/
def allCovered (as cs : List (Pred σ)) : Bool := (findGap as cs).isClosed

theorem allCovered_ok {as cs : List (Pred σ)} (h : allCovered as cs = true) (r : Row σ) (m : Meets as r) : Covered cs r :=
  findGap_closed (Found.eq_closed h) r m

/-- Compares the cases with the assumptions. `describe` writes the suspicious region when nothing could be shown. -/
def checkWith (describe : (σ : Schema) → List (Pred σ) → List (Pred σ) → String) (as cs : List (Pred σ)) : Coverage σ :=
  match findGap as cs with
  | .closed => .complete
  | .hit r => .missing r
  | .maybe _ => .possiblyMissing (describe σ as cs)

def unreachable (as before : List (Pred σ)) (c : Pred σ) : Bool := allCovered (c :: as) before

theorem unreachable_ok {as before : List (Pred σ)} {c : Pred σ} (h : unreachable as before c = true) (r : Row σ) (m : Meets as r)
    (n : ¬ Covered before r) : c.holds r = false := by
  rw [← Bool.not_eq_true]
  exact fun hc => n (allCovered_ok h r fun e he => (List.mem_cons.mp he).elim (fun k => k ▸ hc) (m e))

def contradictory (as : List (Pred σ)) : Bool := allCovered as []

theorem contradictory_ok {as : List (Pred σ)} (h : contradictory as = true) (r : Row σ) : ¬ Meets as r := fun m => by
  obtain ⟨_, hc, _⟩ := allCovered_ok h r m; cases hc

def caseEngineWith (describe : (σ : Schema) → List (Pred σ) → List (Pred σ) → String) : CaseEngine where
  check := checkWith describe
  complete_sound as cs h := by
    unfold checkWith at h; split at h
    · next e => exact findGap_closed e
    · cases h
    · cases h
  missing_sound as cs r h := by
    unfold checkWith at h; split at h
    · cases h
    · next e => cases h; exact findGap_hit e
    · cases h
  Exact := Exact
  exact_decides as cs he s h := by
    unfold checkWith at h; split at h
    · cases h
    · cases h
    · next e => exact findGap_exact he _ e
  unreachable := unreachable
  unreachable_sound _ _ _ h := unreachable_ok h
  contradictory := contradictory
  contradictory_sound _ h := contradictory_ok h

end Tabulean.Guarantees
