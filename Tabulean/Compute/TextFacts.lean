import Tabulean.Compute.TextFn
import Tabulean.Compute.Par

/-! # Conferir o texto uma vez

`TextFacts.scan` diz se os bytes de um texto são ASCII ou UTF-8 válido, com a prova, em paralelo. O resultado fica em `TextBuf.facts`: as
funções de texto não leem os bytes de novo para conferir. A leitura de um Parquet não precisa disto: ela confere cada página e cada dicionário,
e o fato da coluna sai daí (`Proof/TextPages.lean`, `Parquet.joinFacts`). `orScan` fica para as colunas que chegam sem fato. -/

namespace Tabulean

namespace Utf8

/-- Bytes por bloco da validação. -/
def bloco : Nat := 262144

theorem all_foldl {β : Type} (l : List β) (f : β → Bool) (a : Bool) (h : l.foldl (fun a b => a && f b) a = true) : a = true ∧ ∀ b ∈ l, f b = true := by
  induction l generalizing a with
  | nil => exact ⟨h, fun _ h => by cases h⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    rw [Bool.and_eq_true] at h1
    exact ⟨h1.1, fun b hb => by rcases List.mem_cons.1 hb with rfl | hb; exact h1.2; exact h2 b hb⟩

/-- Todo byte é ASCII? Em blocos, com até `T` tarefas. -/
def asciiT (d : ByteArray) (h : d.size < 2 ^ 32) (T : Nat) : Bool :=
  parCombine ((d.size + bloco - 1) / bloco) (fun b =>
    asciiGo d (USize.ofNat (b.val * bloco)) (USize.ofNat (min ((b.val + 1) * bloco) d.size))
      (by have := USize.le_size; rw [toNat_ofNat_lt (by omega)]; omega) (bloco / 8 + 9)) (fun a b => a && b) true T

theorem asciiT_spec {d : ByteArray} {h : d.size < 2 ^ 32} {T : Nat} (ha : asciiT d h T = true) : Ascii d := by
  intro j hj
  have big := USize.le_size
  unfold asciiT at ha
  rw [parCombine_eq, foldR_full] at ha
  have hb : j / bloco < (d.size + bloco - 1) / bloco := by unfold bloco; omega
  have k := (all_foldl _ _ _ ha).2 ⟨j / bloco, hb⟩ (List.mem_finRange _)
  refine asciiGo_spec d _ _ _ _ k j ?_ ?_
  · rw [toNat_ofNat_lt (by unfold bloco; show j / 262144 * 262144 < _; omega)]
    unfold bloco; show j / 262144 * 262144 ≤ j; omega
  · rw [toNat_ofNat_lt (by omega)]
    unfold bloco; show j < min ((j / 262144 + 1) * 262144) d.size; omega

/-- Corte `b` do texto em blocos: `b * bloco`, ou até três bytes depois, para não partir um caractere. -/
def corte (d : ByteArray) (b : Nat) : Nat :=
  if b = 0 then 0 else
  let p := b * bloco
  if d.size ≤ p then d.size
  else if edge d p then p else if edge d (p + 1) then p + 1 else if edge d (p + 2) then p + 2 else p + 3

/-- UTF-8 válido? Em blocos, com até `T` tarefas. -/
def validT (d : ByteArray) (T : Nat) : Bool :=
  parCombine ((d.size + bloco - 1) / bloco) (fun b =>
    decide (corte d b.val ≤ corte d (b.val + 1)) && validate (d.extract (corte d b.val) (corte d (b.val + 1)))) (fun a b => a && b) true T

theorem validT_spec {d : ByteArray} {T : Nat} (hv : validT d T = true) : d.IsValidUTF8 := by
  unfold validT at hv
  rw [parCombine_eq, foldR_full] at hv
  have all := (all_foldl _ _ _ hv).2
  have key : ∀ b, b ≤ (d.size + bloco - 1) / bloco → (d.extract 0 (corte d b)).IsValidUTF8 := by
    intro b
    induction b with
    | zero => intro _; rw [show corte d 0 = 0 from rfl, ByteArray.extract_eq_empty_iff.mpr (by omega)]; exact ByteArray.isValidUTF8_empty
    | succ b ih =>
      intro hb
      have k := all ⟨b, hb⟩ (List.mem_finRange _)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      rw [extract_cut d (Nat.zero_le _) k.1]
      exact (ih (by omega)).append (ByteArray.validateUTF8_eq_true_iff.mp (validate_eq _ ▸ k.2))
  have e : corte d ((d.size + bloco - 1) / bloco) = d.size := by
    unfold corte bloco
    split
    · omega
    · simp only; rw [ite_eq_left (by omega)]
  have := key _ (Nat.le_refl _)
  rwa [e, ByteArray.extract_zero_size] at this

end Utf8

/-- **Confere os bytes de um texto**, com até `T` tarefas. A partir de 4 GiB, não confere. -/
def TextFacts.scan (d : ByteArray) (T : Nat) : TextFacts d :=
  if h : d.size < 2 ^ 32 then
    if ha : Utf8.asciiT d h T = true then .ascii (Utf8.asciiT_spec ha)
    else if hv : Utf8.validT d T = true then .utf8 (Utf8.validT_spec hv)
    else .unknown
  else .unknown

/-- O fato que já se tem; sem nenhum, confere os bytes. -/
@[inline] def TextFacts.orScan {d : ByteArray} (T : Nat) : TextFacts d → TextFacts d
  | .unknown => .scan d T
  | f => f

/-! ## Validação do texto em paralelo -/

/-- `TextBuf.clean`, com até `T` tarefas. -/
def TextBuf.cleanT {n : Nat} (s : TextBuf n) (T : Nat) : Bool :=
  match s.facts with
  | .unknown => match TextFacts.scan s.data T with
    | .unknown => if s.data.size < 2 ^ 32 then false else s.clean
    | _ => true
  | _ => true

theorem TextBuf.clean_of_cleanT {n : Nat} {s : TextBuf n} {T : Nat} (h : s.cleanT T = true) : s.clean = true := by
  unfold TextBuf.cleanT at h
  cases hf : s.facts with
  | utf8 k => unfold TextBuf.clean; rw [hf]
  | ascii k => unfold TextBuf.clean; rw [hf]
  | unknown =>
    rw [hf] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · exact h
    · rename_i hn
      unfold TextBuf.clean
      rw [hf]
      refine Utf8.valid_of_utf8 ?_
      cases hs : TextFacts.scan s.data T with
      | unknown => exact absurd hs hn
      | utf8 k => exact k
      | ascii k => exact k.valid

end Tabulean
