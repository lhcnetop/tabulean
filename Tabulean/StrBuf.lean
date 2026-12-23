import Tabulean.Compute.TextSlices

/-! # A coluna de textos e as formas dela

`StrBuf` é a coluna, em uma das formas: `plain`, o layout Arrow (`TextBuf`); `dict`, um código de 32 bits por linha mais os textos; `boxed`, um
`String` por linha. `load` dá o valor de uma linha em qualquer uma.

Os laços sobre bytes são escritos para `TextBuf` e começam por `StrBuf.text?`, que dá os buffers no layout Arrow. A forma `dict` é desfeita ali: um
laço que ainda não conhece códigos funciona, pagando a cópia do texto. No `none`, o código vai linha a linha, por `load`.

**Nada produz a forma `dict` ainda**: ela só existe em quem a monta à mão. -/

namespace Tabulean

/-- Os textos são todos diferentes. -/
def TextBuf.AllDistinct {d : Nat} (vals : TextBuf d) : Prop := ∀ i j, vals.load i = vals.load j → i = j

/-- Uma coluna de textos. -/
inductive StrBuf (n : Nat) where
  | plain (b : TextBuf n)
  /-- Um dicionário: a linha `i` é o texto `codes[i]` de `vals`. Um código fora de `vals` vale `""`. Com `uniq`, os textos de `vals` são
  todos diferentes, e comparar códigos é comparar textos (`load_dict_eq_iff`). -/
  | dict {d : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) (uniq : Option (PLift vals.AllDistinct))
  /-- Um `String` por linha (ver doc do módulo); não aparece em nada que o leitor produz. -/
  | boxed (a : Array String)

namespace StrBuf
variable {n : Nat}

/-- Início e fim, em `vals.data`, do texto do código `c`; vazio se `c` está fora. -/
@[inline] def codeSpan {d : Nat} (vals : TextBuf d) (c : UInt32) : Nat × Nat :=
  if h : c.toNat < d then (vals.start ⟨c.toNat, h⟩, vals.stop ⟨c.toNat, h⟩) else (0, 0)

/-- O texto do código `c`; `""` se `c` está fora. -/
@[inline] def codeText {d : Nat} (vals : TextBuf d) (c : UInt32) : String :=
  if h : c.toNat < d then vals.load ⟨c.toNat, h⟩ else ""

theorem decode_codeSpan {d : Nat} (vals : TextBuf d) (c : UInt32) :
    Utf8.decode vals.data (codeSpan vals c).1 (codeSpan vals c).2 = codeText vals c := by
  unfold codeSpan codeText
  split
  · rfl
  · rw [Utf8.decode_extract, show vals.data.extract (0, 0).1 (0, 0).2 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp)]
    decide +kernel

/-- Bytes que o texto ocupa no layout Arrow. -/
def dictBytes {d : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) : Nat :=
  foldR (fun a i => let p := codeSpan vals (codes.get i); a + (p.2 - p.1)) 0 n 0

/-- O dicionário no layout Arrow, copiado em bytes. `none` se não couber em posições `int32`; a conta vem antes da cópia. -/
def dictText? {d : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) : Option (TextBuf n) :=
  if h : n * 8 < USize.size then
    if dictBytes codes vals < 2 ^ 31 then
      match hs : TextBuf.slices? vals.data (fun i => (codeSpan vals (codes.get i)).1) (fun i => (codeSpan vals (codes.get i)).2) h 8 with
      | some r => some (r.carry vals.facts (TextBuf.ascii_slices hs))
      | none => none
    else none
  else none

theorem dictText?_eq {d : Nat} {codes : Buf UInt32 n} {vals : TextBuf d} {b : TextBuf n} (e : dictText? codes vals = some b) :
    ∃ h r f, TextBuf.slices? vals.data (fun i => (codeSpan vals (codes.get i)).1) (fun i => (codeSpan vals (codes.get i)).2) h 8 = some r ∧
      b = r.withFacts f := by
  unfold dictText? at e
  split at e
  · rename_i h
    split at e
    · split at e
      · rename_i r hs; cases e; exact ⟨h, r, _, hs, rfl⟩
      · cases e
    · cases e
  · cases e

theorem load_dictText? {d : Nat} {codes : Buf UInt32 n} {vals : TextBuf d} {b : TextBuf n} (e : dictText? codes vals = some b) (i : Fin n) :
    b.load i = codeText vals (codes.get i) := by
  obtain ⟨h, r, f, hs, rfl⟩ := dictText?_eq e
  exact (TextBuf.load_slices? hs i).trans (decode_codeSpan ..)

@[inline] def load (s : StrBuf n) (i : Fin n) : String :=
  match s with
  | .plain b => b.load i
  | .dict codes vals _ => codeText vals (codes.get i)
  | .boxed a => a.getD i.val ""

/-- O texto no layout Arrow. Um laço sobre os bytes começa por aqui; no `none`, vale `load`, linha a linha. -/
@[inline] def text? (s : StrBuf n) : Option (TextBuf n) :=
  match s with
  | .plain b => some b
  | .dict codes vals _ => dictText? codes vals
  | .boxed _ => none

theorem load_text? {s : StrBuf n} {b : TextBuf n} (h : s.text? = some b) (i : Fin n) : b.load i = s.load i := by
  cases s with
  | plain _ => cases h; rfl
  | dict codes vals u => exact load_dictText? h i
  | boxed _ => cases h

/-- Os mesmos textos sem dicionário: no layout Arrow, ou um `String` por linha se passarem de 2 GiB. -/
def toPlain (s : StrBuf n) : StrBuf n :=
  match s with
  | .dict codes vals _ => match dictText? codes vals with
    | some b => .plain b
    | none => .boxed (Array.ofFn fun i => codeText vals (codes.get i))
  | s => s

/-- **Tirar o dicionário não muda nenhuma linha.** -/
theorem load_toPlain (s : StrBuf n) (i : Fin n) : s.toPlain.load i = s.load i := by
  cases s with
  | plain _ => rfl
  | boxed _ => rfl
  | dict codes vals u =>
    unfold toPlain
    dsimp only
    split
    · rename_i b hb; exact load_dictText? hb i
    · simp [load]

/-- **`text?` e `toPlain` dão os mesmos buffers.** -/
theorem text?_toPlain (s : StrBuf n) : s.toPlain.text? = s.text? := by
  cases s with
  | plain _ => rfl
  | boxed _ => rfl
  | dict codes vals u =>
    unfold toPlain text?
    dsimp only
    cases dictText? codes vals <;> rfl

/-! ### Trabalhar nos códigos -/

section Dict
variable {d : Nat}

theorem load_dict (codes : Buf UInt32 n) (vals : TextBuf d) (u) (i : Fin n) (h : (codes.get i).toNat < d) :
    (dict codes vals u).load i = vals.load ⟨(codes.get i).toNat, h⟩ := by
  show codeText vals _ = _
  unfold codeText; rw [dif_pos h]

/-- **Escolher linhas é escolher códigos**: os textos ficam onde estão. -/
theorem load_dict_gather {m : Nat} (codes : Buf UInt32 n) (vals : TextBuf d) (u) (idx : Fin m → Fin n) (h) (j : Fin m) :
    (dict (codes.gather idx h) vals u).load j = (dict codes vals u).load (idx j) := by
  show codeText vals _ = codeText vals _
  rw [Buf.get_gather]

/-- **Uma função do texto é calculada uma vez por texto do dicionário.** Nas linhas nulas o código pode estar fora: ali nada se afirma. -/
theorem load_dict_map (f : String → String) (codes : Buf UInt32 n) (vals vals' : TextBuf d) (u u') (hv : ∀ k, vals'.load k = f (vals.load k))
    (i : Fin n) (h : (codes.get i).toNat < d) : (dict codes vals' u').load i = f ((dict codes vals u).load i) := by
  rw [load_dict _ _ _ _ h, load_dict _ _ _ _ h, hv]

/-- **Com textos todos diferentes, comparar códigos é comparar textos.** -/
theorem load_dict_eq_iff (codes : Buf UInt32 n) (vals : TextBuf d) (u : PLift vals.AllDistinct) (i j : Fin n) (hi : (codes.get i).toNat < d)
    (hj : (codes.get j).toNat < d) : (dict codes vals (some u)).load i = (dict codes vals (some u)).load j ↔ codes.get i = codes.get j := by
  rw [load_dict _ _ _ _ hi, load_dict _ _ _ _ hj]
  constructor
  · intro e; exact UInt32.toNat_inj.mp (Fin.mk.inj (u.down _ _ e))
  · intro e; exact congrArg vals.load (Fin.ext (congrArg UInt32.toNat e))

end Dict

def build (n : Nat) (f : Fin n → String) (_h : n * 8 < USize.size) : StrBuf n :=
  match TextBuf.build? n f with
  | some b => if Utf8.allFin n (fun i => b.load i == f i) 0 then .plain b else .boxed (Array.ofFn f)
  | none => .boxed (Array.ofFn f)

theorem load_build (n : Nat) (f : Fin n → String) (h) (i : Fin n) : (build n f h).load i = f i := by
  unfold build
  split
  · split
    · rename_i hall
      have := Utf8.allFin_spec n _ 0 hall i (Nat.zero_le _)
      simp only [beq_iff_eq] at this; exact this
    · simp [load]
  · simp [load]

end StrBuf
end Tabulean
