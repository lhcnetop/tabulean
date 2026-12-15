import Tabulean.Api.Syntax
import Tabulean.Api.StrKern

/-! # Texto: `e.str.…` (o `.str` do polars)

`(col "nome").str.contains "ana"`. Todas as operações são elemento a elemento e propagam nulo.

**Padrão para acrescentar uma operação** (veja `docs/interfaces.md`):
1. a função, com `Expr.map` e o nome que o polars usa (aparece no `explain`);
2. o teorema `eval_…`, que diz o resultado em termos de `String.toList` (a lista de caracteres),
   e não da função que a implementa;
3. os testes em `Tests/Interfaces.lean`, com valores do polars (acentos, vazio e nulo incluídos).

Como `Expr.map` já tem denotação, execução vetorizada (`evalCol`) e transporte no otimizador
(`lower`) provados, não há mais nada a provar. -/

namespace Tabulean

/-- O espaço de nomes `.str` de uma expressão de texto. -/
structure StrExpr (σ : Schema) where
  e : Expr σ .utf8

/-- `pl.col(x).str`. -/
def Expr.str {σ : Schema} (e : Expr σ .utf8) : StrExpr σ := ⟨e⟩

namespace StrExpr
variable {σ : Schema}

/-- `.str.len_chars()`: número de caracteres (code points), não de bytes. -/
def lenChars (s : StrExpr σ) : Expr σ .int64 :=
  .mapK (t := .utf8) (u := .int64) "str.len_chars" (fun (x : String) => some (Int64.ofNat x.length)) (StrKern.lenChars.tagged .lenChars) s.e

/-- **Especificação de `lenChars`**. -/
theorem eval_lenChars (s : StrExpr σ) (r : Row σ) :
    s.lenChars.eval r = (s.e.eval r).map (fun x : String => Int64.ofNat x.toList.length) := by
  simp only [lenChars, Expr.eval, String.length_toList]
  cases s.e.eval r <;> rfl

/-- `.str.len_bytes()`: número de bytes em UTF-8. -/
def lenBytes (s : StrExpr σ) : Expr σ .int64 :=
  .mapK (t := .utf8) (u := .int64) "str.len_bytes" (fun (x : String) => some (Int64.ofNat x.utf8ByteSize)) StrKern.lenBytes s.e

/-- **Especificação de `lenBytes`**. -/
theorem eval_lenBytes (s : StrExpr σ) (r : Row σ) :
    s.lenBytes.eval r = (s.e.eval r).map (fun x : String => Int64.ofNat x.utf8ByteSize) := by
  simp only [lenBytes, Expr.eval]
  cases s.e.eval r <;> rfl

/-- `.str.starts_with(p)`: o texto começa com `p`. -/
def startsWith (s : StrExpr σ) (p : String) : Expr σ .bool :=
  .mapK (t := .utf8) (u := .bool) s!"str.starts_with[{p.quote}]" (fun (x : String) => some (x.startsWith p)) ((StrKern.startsWith p).tagged (.startsWith p)) s.e

/-- **Especificação de `startsWith`**: os caracteres de `p` são o começo do texto. -/
theorem eval_startsWith (s : StrExpr σ) (p : String) (r : Row σ) :
    (s.startsWith p).eval r = (s.e.eval r).map (fun x : String => decide (p.toList <+: x.toList)) := by
  have h : ∀ x : String, x.startsWith p = decide (p.toList <+: x.toList) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact String.startsWith_string_iff
  simp only [startsWith, Expr.eval, h]
  cases s.e.eval r <;> rfl

/-- `.str.ends_with(p)`: o texto termina com `p`. -/
def endsWith (s : StrExpr σ) (p : String) : Expr σ .bool :=
  .mapK (t := .utf8) (u := .bool) s!"str.ends_with[{p.quote}]" (fun (x : String) => some (x.endsWith p)) ((StrKern.endsWith p).tagged (.endsWith p)) s.e

/-- **Especificação de `endsWith`**: os caracteres de `p` são o fim do texto. -/
theorem eval_endsWith (s : StrExpr σ) (p : String) (r : Row σ) :
    (s.endsWith p).eval r = (s.e.eval r).map (fun x : String => decide (p.toList <:+ x.toList)) := by
  have h : ∀ x : String, x.endsWith p = decide (p.toList <:+ x.toList) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have := String.Slice.endsWith_string_iff (pat := p) (s := x.toSlice)
    rwa [String.copy_toSlice] at this
  simp only [endsWith, Expr.eval, h]
  cases s.e.eval r <;> rfl

/-- `.str.slice(offset, length)`: um trecho, contado em caracteres. `offset` negativo conta do fim.
Como no polars, o que cai antes do início some, mas conta em `length`: `"abc"` com `(-10, 8)` dá
`"a"`. -/
def slice (s : StrExpr σ) (offset : Int) (length : Option Nat := none) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) s!"str.slice[{offset}{(length.map (s!", {·}")).getD ""}]"
    (fun (x : String) => some (sliceStr offset length x)) (StrKern.slice offset length) s.e

/-- **Especificação de `slice`**: os caracteres são os de `sliceList`. -/
theorem eval_slice (s : StrExpr σ) (offset : Int) (length : Option Nat) (r : Row σ) :
    (s.slice offset length).eval r =
      (s.e.eval r).map (fun x : String => String.ofList (sliceList offset length x.toList)) := by
  simp only [slice, Expr.eval, sliceStr_eq]
  cases s.e.eval r <;> rfl

/-- **Posição a posição**: o caractere `k` de `slice` é o caractere `i + k` do texto (com `i ≥ 0`). -/
theorem getElem?_sliceList {α : Type} (offset : Int) (n : Nat) (xs : List α)
    (hi : 0 ≤ if offset < 0 then (xs.length : Int) + offset else offset) (k : Nat) :
    (sliceList offset (some n) xs)[k]? =
      if k < n then xs[(if offset < 0 then (xs.length : Int) + offset else offset).toNat + k]? else none := by
  unfold sliceList
  dsimp only
  generalize (if offset < 0 then (xs.length : Int) + offset else offset) = i at hi ⊢
  rw [List.getElem?_take, List.getElem?_drop, show (i + n).toNat - i.toNat = n by omega]

/-- `.str.contains(pat, literal=True)`: `pat` aparece no texto. É sempre literal: não há
expressões regulares. -/
def contains (s : StrExpr σ) (pat : String) : Expr σ .bool :=
  .mapK (t := .utf8) (u := .bool) s!"str.contains[{pat.quote}]" (fun (x : String) => some (x.contains pat)) ((StrKern.contains pat).tagged (.contains pat)) s.e

/-- **Especificação de `contains`**: os caracteres de `pat` são um trecho contíguo do texto. -/
theorem eval_contains (s : StrExpr σ) (pat : String) (r : Row σ) :
    (s.contains pat).eval r = (s.e.eval r).map (fun x : String => decide (pat.toList <:+: x.toList)) := by
  have h : ∀ x : String, x.contains pat = decide (pat.toList <:+: x.toList) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact String.contains_string_iff
  simp only [contains, Expr.eval, h]
  cases s.e.eval r <;> rfl

/-- `.str.to_lowercase()`: minúsculas do Unicode, caractere a caractere (`lowerChar`). O número de
caracteres não muda. Difere do polars em dois casos: `Σ` no fim da palavra vira `σ` (lá, `ς`) e
`İ` vira `i` (lá, `i` e um ponto combinante). -/
def toLowercase (s : StrExpr σ) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) "str.to_lowercase" (fun (x : String) => some (x.map lowerChar)) StrKern.toLowercase s.e

/-- **Especificação de `toLowercase`**: cada caractere vira a sua minúscula simples. -/
theorem eval_toLowercase (s : StrExpr σ) (r : Row σ) :
    s.toLowercase.eval r = (s.e.eval r).map (fun x : String => String.ofList (x.toList.map lowerSpec)) := by
  have h : ∀ x : String, x.map lowerChar = String.ofList (x.toList.map lowerSpec) := fun x => by
    rw [← String.toList_inj, String.toList_map, String.toList_ofList, funext lowerChar_eq]
  simp only [toLowercase, Expr.eval, h]
  cases s.e.eval r <;> rfl

/-- `.str.to_uppercase()`: maiúsculas do Unicode, caractere a caractere (`upperChars`). Um caractere pode virar dois ou três:
`ß` vira `SS`. -/
def toUppercase (s : StrExpr σ) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) "str.to_uppercase" (fun (x : String) => some (String.ofList (x.toList.flatMap upperChars))) StrKern.toUppercase s.e

/-- **Especificação de `toUppercase`**: cada caractere vira a sua maiúscula completa. -/
theorem eval_toUppercase (s : StrExpr σ) (r : Row σ) :
    s.toUppercase.eval r = (s.e.eval r).map (fun x : String => String.ofList (x.toList.flatMap upperSpec)) := by
  simp only [toUppercase, Expr.eval, funext upperChars_eq]
  cases s.e.eval r <;> rfl

end StrExpr
end Tabulean
