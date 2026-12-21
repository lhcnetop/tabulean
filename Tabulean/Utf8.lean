import Tabulean.Buf

/-! Coluna de strings. A forma de sempre é a do layout Arrow (`utf8`), `TextBuf`: offsets `int32`
(`Buf UInt32 (n+1)`) + buffer de bytes. Denotação: `String`.

**Formas.** `StrBuf` é a coluna, em uma das formas (`plain` ou `boxed`). `load` dá o valor de uma linha em
qualquer uma; os laços sobre bytes são escritos para `TextBuf` e começam por `StrBuf.text?`, que dá os buffers
quando eles existem. No `none`, o código vai linha a linha, por `load`. Assim uma forma nova só muda este módulo.

**UTF-8 inválido.** A denotação é total: um trecho de bytes inválido é decodificado com
substituição (cada byte que não inicia uma sequência válida vira U+FFFD), como o
`String::from_utf8_lossy` do Rust. O leitor Parquet, porém, *valida* cada valor e devolve
erro em UTF-8 inválido (dado corrompido não vira resultado silenciosamente diferente);
assim, colunas vindas do leitor nunca passam pelo caminho de substituição.

**Construção a partir de funções (`build`).** Calcula offsets por somas prefixadas e
confere em tempo de execução que cada valor relido é igual ao original; se o total de
bytes não couber em offsets `int32` (≥ 2³¹) ou a conferência falhar, cai na forma
`boxed` (um `Array String`). Na prática a forma `boxed` nunca aparece, mas é ela que
torna `load_build` um teorema sem hipóteses extras (o tamanho de um `ByteArray` não é
limitado na lógica). -/

namespace Tabulean

namespace Utf8

@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
@[inline] def isCont (x : UInt8) : Bool := x &&& 0xC0 == 0x80

/-- Decodificação com substituição de `b[i, stop)`. -/
def lossyGo (b : ByteArray) (stop : Nat) (i : Nat) (acc : String) : String :=
  if i < stop then
    let c0 := byteAt b i
    let c1 := byteAt b (i + 1)
    let c2 := byteAt b (i + 2)
    let c3 := byteAt b (i + 3)
    if c0 < 0x80 then lossyGo b stop (i + 1) (acc.push (Char.ofNat c0.toNat))
    else if c0 ≥ 0xC2 && c0 ≤ 0xDF && i + 1 < stop && isCont c1 then
      lossyGo b stop (i + 2) (acc.push (Char.ofNat (((c0 &&& 0x1F).toNat <<< 6) ||| (c1 &&& 0x3F).toNat)))
    else if c0 ≥ 0xE0 && c0 ≤ 0xEF && i + 2 < stop && isCont c1 && isCont c2 &&
        (let cp := ((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat
         cp ≥ 0x800 && (cp < 0xD800 || cp > 0xDFFF)) then
      lossyGo b stop (i + 3) (acc.push (Char.ofNat
        (((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat)))
    else if c0 ≥ 0xF0 && c0 ≤ 0xF4 && i + 3 < stop && isCont c1 && isCont c2 && isCont c3 &&
        (let cp := ((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) |||
                   ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat
         cp ≥ 0x10000 && cp ≤ 0x10FFFF) then
      lossyGo b stop (i + 4) (acc.push (Char.ofNat (((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) |||
                   ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat)))
    else lossyGo b stop (i + 1) (acc.push '\uFFFD')
  else acc
termination_by stop - i

/-- Texto de `b[start, stop)`; UTF-8 inválido é substituído por U+FFFD. Irredutível: um `rfl` entre textos não deve decodificar bytes. -/
@[irreducible] def decode (b : ByteArray) (start stop : Nat) : String :=
  match String.fromUTF8? (b.extract start stop) with
  | some s => s
  | none => lossyGo b (min stop b.size) start ""

/-- Laço `∀ i < n, p i` por recursão de cauda. -/
def allFin (n : Nat) (p : Fin n → Bool) (k : Nat) : Bool :=
  if h : k < n then (if p ⟨k, h⟩ then allFin n p (k + 1) else false) else true
termination_by n - k

theorem allFin_spec (n : Nat) (p : Fin n → Bool) (k : Nat) (h : allFin n p k = true) :
    ∀ i : Fin n, k ≤ i.val → p i = true := by
  induction k using allFin.induct (n := n) (p := p) with
  | case1 k hk hp ih =>
    intro i hi
    rw [allFin, dif_pos hk, if_pos hp] at h
    by_cases e : k = i.val
    · subst e; exact hp
    · exact ih h i (by omega)
  | case2 k hk hp =>
    rw [allFin, dif_pos hk, if_neg hp] at h; cases h
  | case3 k hk =>
    intro i hi; exact absurd (Nat.lt_of_le_of_lt hi i.isLt) hk

end Utf8

/-- Offsets e bytes no layout Arrow. -/
structure TextBuf (n : Nat) where
  offsets : Buf UInt32 (n + 1)
  data : ByteArray

namespace TextBuf
variable {n : Nat}

@[inline] def start (s : TextBuf n) (i : Fin n) : Nat := (s.offsets.get ⟨i.val, by omega⟩).toNat
@[inline] def stop (s : TextBuf n) (i : Fin n) : Nat := (s.offsets.get ⟨i.val + 1, by omega⟩).toNat

@[inline] def load (s : TextBuf n) (i : Fin n) : String := Utf8.decode s.data (s.start i) (s.stop i)

/-- Offsets por somas prefixadas + bytes concatenados; `none` se não couber em int32. -/
def build? (n : Nat) (f : Fin n → String) : Option (TextBuf n) :=
  let total := (List.finRange n).foldl (fun a i => a + (f i).utf8ByteSize) 0
  if total ≥ 2 ^ 31 then none else
  let (data, offs, _) := (List.finRange n).foldl (fun (d, o, pos) i =>
      let b := (f i).toUTF8
      (b.copySlice 0 d pos b.size false, W32.write o (i.val + 1) (pos + b.size).toUInt32, pos + b.size))
    (ByteArray.replicate total 0, ByteArray.replicate ((n + 1) * 4) 0, 0)
  if h : offs.size = (n + 1) * Word.width UInt32 ∧ offs.size < USize.size then
    some { offsets := ⟨offs, h.1, h.2⟩, data }
  else none

theorem offs_small (n : Nat) (h : n * 8 < USize.size) : (n + 1) * Word.width UInt32 < USize.size := by
  have := USize.le_size; show (n + 1) * 4 < USize.size; omega

end TextBuf

/-- Uma coluna de textos. -/
inductive StrBuf (n : Nat) where
  | plain (b : TextBuf n)
  /-- Um `String` por linha (ver doc do módulo); não aparece em nada que o leitor produz. -/
  | boxed (a : Array String)

namespace StrBuf
variable {n : Nat}

@[inline] def load (s : StrBuf n) (i : Fin n) : String :=
  match s with
  | .plain b => b.load i
  | .boxed a => a.getD i.val ""

/-- O texto no layout Arrow. Um laço sobre os bytes começa por aqui; no `none`, vale `load`, linha a linha. -/
@[inline] def text? (s : StrBuf n) : Option (TextBuf n) :=
  match s with
  | .plain b => some b
  | .boxed _ => none

theorem load_text? {s : StrBuf n} {b : TextBuf n} (h : s.text? = some b) (i : Fin n) : b.load i = s.load i := by
  cases s <;> cases h
  rfl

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
